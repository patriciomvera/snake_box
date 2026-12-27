import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit112466
namespace Q7.Orbit112466
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit112466
namespace Cert112466
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert112466
namespace Q7.Orbit112466
open Cert112466
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s36749 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359007) (lf 6789122476433113088020) (lf 90117)) (node (lf 99517413499043) (lf 139646903238710) (lf 122058542907486) (lf 99517413499043)) (node (lf 1630279) (lf 918833285802065972) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1022425977802244128) (lf 1908841) (lf 1908841))) (node (node (lf 1646745) (lf 3424599) (lf 104466222333974) (lf 1646745)) (node (lf 12550758539) (lf 1135020364855738446) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323589) (lf 1144050653250650166) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927727) (lf 124809469476958) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456909) (lf 3473791) (lf 1153049058291286042) (lf 11879456909)) (node (lf 97318524526761) (lf 1144052852877934716) (lf 97318524526761) (lf 97318524526761)) (node (lf 1794259) (lf 1135020364117229646) (lf 1794259) (lf 1794259)) (node (lf 8121131061) (lf 855771899526119436) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 1116988374025961518) (lf 1153043561404153892) (lf 1269787)) (node (lf 1116994424494424216) (lf 9371972904725949218860) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6376087639) (lf 1022413881966198798) (lf 6376087639) (lf 6376087639)) (node (lf 1153060609606975676) (lf 8191048001141289992206) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1597575) (lf 3440943) (lf 140750106034196) (lf 1597575)) (node (lf 56628540203047) (lf 1035930177937129530) (lf 140751448555600) (lf 56628540203047)) (node (lf 5436416071) (lf 9150566944242804670516) (lf 5436416071) (lf 5436416071)) (node (lf 136904835899561) (lf 140752723410980) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624270987) (lf 3244381) (lf 891795195766030358) (lf 13624270987)) (node (lf 97318390243469) (lf 139646433148933) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465414) (lf 9371873833230728282170) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040927409) (lf 140752723689542) (lf 16040927409) (lf 16040927409))) (node (node (lf 14161207443) (lf 810742499852582956) (lf 8191183119025716002848) (lf 14161207443)) (node (lf 3959840787) (lf 8486313016404165951532) (lf 3959840787) (lf 3959840787)) (node (lf 134154915709076) (lf 1144039658134208598) (lf 134154915709076) (lf 134154915709076)) (node (lf 8121147447) (lf 7231952416195958210572) (lf 8121147447) (lf 8121147447))) (node (node (lf 12684894363) (lf 98964972683316) (lf 1153035864956862502) (lf 12684894363)) (node (lf 9224218816401005428890) (lf 7527109347266800336942) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17248805073) (lf 1022408384810631188) (lf 17248805073) (lf 17248805073)) (node (lf 9445881521099734106302) (lf 747675609643401230) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1613957) (lf 3522871) (lf 693636812161368086) (lf 1613957)) (node (lf 3825541159) (lf 981896874993221637) (lf 8191327255104513048646) (lf 3825541159)) (node (lf 14564335817) (lf 1026922976333217846) (lf 14564335817) (lf 14564335817)) (node (lf 1941731) (lf 1022431476434206768) (lf 1941731) (lf 1941731))) (node (node (lf 13758505101) (lf 3309929) (lf 7231844337501482516506) (lf 13758505101)) (node (lf 25841409253391) (lf 1144034161180262490) (lf 25841409253391) (lf 25841409253391)) (node (lf 131406606491791) (lf 9150620990736868098106) (lf 131406606491791) (lf 131406606491791)) (node (lf 1071986469257216176) (lf 140754334498910) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1482901) (lf 1026915281966759980) (lf 8191246169420499304480) (lf 1482901)) (node (lf 103916265447589) (lf 8043618180232095678508) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691900403601495359512) (lf 9371981942711529554020) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872496543862660726840) (lf 8191291194421656813580) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6375612443) (lf 1135006071070359604) (lf 140749300269104) (lf 6375612443)) (node (lf 139650796044462) (lf 1026916379263680558) (lf 139650796044462) (lf 139650796044462)) (node (lf 1876195) (lf 1022418280549646358) (lf 1876195) (lf 1876195)) (node (lf 3260675) (lf 140750105985038) (lf 3260675) (lf 3260675)))) (node (node (node (lf 598033) (lf 3227973) (lf 6789149499130388987926) (lf 598033)) (node (lf 15637815465) (lf 1144026464464650316) (lf 15637815465) (lf 15637815465)) (node (lf 14698504387) (lf 125351037157430) (lf 14698504387) (lf 14698504387)) (node (lf 8389501005) (lf 124806918537272) (lf 8389501005) (lf 8389501005))) (node (node (lf 1187857) (lf 3449251) (lf 1153022670011826202) (lf 1187857)) (node (lf 105015105872015) (lf 1135033558256893957) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448525) (lf 1117004865827684428) (lf 14027448525) (lf 14027448525)) (node (lf 2056437) (lf 8191020978444014092300) (lf 2056437) (lf 2056437))) (node (node (lf 2214797333) (lf 95666437537838) (lf 846773497975144484) (lf 2214797333)) (node (lf 1515577) (lf 9298086849239174463532) (lf 1515577) (lf 1515577)) (node (lf 104576584825607806998102042) (lf 1022418279878557708) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1024123) (lf 7231799294908138962958) (lf 1024123) (lf 1024123))) (node (node (lf 1319057) (lf 9060401206) (lf 1153029269094957112) (lf 1319057)) (node (lf 14161600707) (lf 98961818304564) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 1022418280818081818) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244301) (lf 1153035863346249742) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548871) (lf 3260709) (lf 8191102047635353419796) (lf 548871)) (node (lf 125905692598437) (lf 918836587625283642) (lf 140750643232836) (lf 125905692598437)) (node (lf 56630687883331) (lf 9298077846437966217268) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500738633) (lf 1022439171941974048) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1006739467) (lf 3227993) (lf 999902481436360726) (lf 1006739467)) (node (lf 59926403915789) (lf 119852807929861) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062963875027697860) (lf 8043699252721969889338) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1958119) (lf 17181925566) (lf 1958119) (lf 1958119))) (node (node (lf 14027202705) (lf 98965106622469) (lf 8191102054232423186464) (lf 14027202705)) (node (lf 11879702673) (lf 783720898934194220) (lf 11879702673) (lf 11879702673)) (node (lf 14698569875) (lf 9298140911126400680014) (lf 14698569875) (lf 14698569875)) (node (lf 16980582645) (lf 1153009474932572172) (lf 16980582645) (lf 16980582645))) (node (node (lf 6107127819) (lf 1135002772669693998) (lf 8560081975002093977638) (lf 6107127819)) (node (lf 1414197357163397146) (lf 9372062976718496792620) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 69825364418639) (lf 124807321600014) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544902529118) (lf 855771899660337166) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1335443) (lf 3244337) (lf 891794096254402580) (lf 1335443)) (node (lf 96218610196643) (lf 1135009369605242938) (lf 17181425756) (lf 96218610196643)) (node (lf 5973286981) (lf 9298185932829023305780) (lf 5973286981) (lf 5973286981)) (node (lf 909421) (lf 124807321796646) (lf 909421) (lf 909421))) (node (node (lf 1155085) (lf 3514795) (lf 8191291199919214952470) (lf 1155085)) (node (lf 103915460010125) (lf 1026940570734198874) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609573945547) (lf 1116994970223034426) (lf 122609573945547) (lf 122609573945547)) (node (lf 17248919785) (lf 1022439175163199568) (lf 17248919785) (lf 17248919785))) (node (node (lf 1220629) (lf 918828887084204037) (lf 103364831182880) (lf 1220629)) (node (lf 12550824099) (lf 837764092583657516) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 1135043453861691478) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 828739303424589836) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805747853) (lf 981883683873701940) (lf 8560118009296671146032) (lf 10805747853)) (node (lf 139100906021045) (lf 8412553062806469427246) (lf 139100906021045) (lf 139100906021045)) (node (lf 14564335777) (lf 1022424877485293588) (lf 14564335777) (lf 14564335777)) (node (lf 17249067261) (lf 846777894545326094) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 319495) (lf 3473723) (lf 846764700942467094) (lf 319495)) (node (lf 7046766629) (lf 1026932874152804428) (lf 1153049061244076102) (lf 7046766629)) (node (lf 5302231115) (lf 1144016568389681206) (lf 5302231115) (lf 5302231115)) (node (lf 1958115) (lf 140749300326448) (lf 1958115) (lf 1958115))) (node (node (lf 5301739535) (lf 3506539) (lf 8191075029336124031002) (lf 5301739535)) (node (lf 11142328842871013425166) (lf 1117018059967332357) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8781650092566125297806) (lf 9372062984415078187066) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974965) (lf 5534662810227242549260) (lf 974965) (lf 974965))) (node (node (lf 3691175955) (lf 1035922481221517356) (lf 8560226086891635212320) (lf 3691175955)) (node (lf 6936804533563976614036) (lf 9297996777246626889772) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777817) (lf 9298276032309361573990) (lf 1777817) (lf 1777817)) (node (lf 136905775325369) (lf 1153043559793541132) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1812127759) (lf 1144013270325116980) (lf 936852088934760504) (lf 1812127759)) (node (lf 175925618933792) (lf 1144009971320143918) (lf 175925618933792) (lf 175925618933792)) (node (lf 1876069) (lf 1022425977131155478) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 999903580411117582) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1187975) (lf 3342663) (lf 846773497035620374) (lf 1187975)) (node (lf 3154485291) (lf 113258758062158) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 139646433148982) (lf 42336231399437) (lf 42336231399437)) (node (lf 2072813) (lf 15235268796) (lf 2072813) (lf 2072813))) (node (node (lf 5435957263) (lf 3219847) (lf 972881983452151834) (lf 5435957263)) (node (lf 8781505959783715651750) (lf 1144040758115811430) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432137) (lf 9150566957436944203852) (lf 14027432137) (lf 14027432137)) (node (lf 2023651) (lf 7231799293808627335180) (lf 2023651) (lf 2023651))) (node (node (lf 5972959257) (lf 918829990555516974) (lf 828752497564123172) (lf 5972959257)) (node (lf 8120639543) (lf 1035922479141011500) (lf 8120639543) (lf 8120639543)) (node (lf 1126021967331868874) (lf 1022431474018287628) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2072827) (lf 675618015605342222) (lf 2072827) (lf 2072827))) (node (node (lf 11476967587) (lf 125353251864630) (lf 1153030368606601272) (lf 11476967587)) (node (lf 11953832472922519257092) (lf 1135006070465806388) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798918) (lf 1022424877887946778) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162383) (lf 999877188910809102) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286739) (lf 3309863) (lf 7674674278363839266836) (lf 286739)) (node (lf 8412490009117514285188) (lf 102260353220615) (lf 140751985410136) (lf 8412490009117514285188)) (node (lf 98531217821735768226848774) (lf 9150512901047276126260) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257893) (lf 1022413883442593828) (lf 15638257893) (lf 15638257893))) (node (node (lf 1812062219) (lf 3359067) (lf 972881983183716374) (lf 1812062219)) (node (lf 11068532857727317475340) (lf 125353386082390) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062962225558880396) (lf 9298077849736501100602) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718439) (lf 1044959921273897028) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812111379) (lf 113258757996549) (lf 855780696961450016) (lf 1812111379)) (node (lf 1466419) (lf 9297942734051098345516) (lf 1466419) (lf 1466419)) (node (lf 14564237461) (lf 9372062995410194464846) (lf 14564237461) (lf 14564237461)) (node (lf 2072821) (lf 738667310877016076) (lf 2072821) (lf 2072821))) (node (node (lf 12550627467) (lf 98964972421172) (lf 8560118003799113007142) (lf 12550627467)) (node (lf 105016045559979) (lf 8043591159733843034158) (lf 105016045559979) (lf 105016045559979)) (node (lf 14967070927) (lf 1022435872199081998) (lf 14967070927) (lf 14967070927)) (node (lf 14093884496544902529118) (lf 7969714093854136991758) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1089541) (lf 3391797) (lf 140747421220884) (lf 1089541)) (node (lf 783718705347707014) (lf 1144016568994218042) (lf 891820484533469252) (lf 783718705347707014)) (node (lf 7047159881) (lf 9371981916323250487348) (lf 7047159881) (lf 7047159881)) (node (lf 892971) (lf 124805710577702) (lf 892971) (lf 892971))) (node (node (lf 81000834017446539126980612) (lf 3457381) (lf 1153040261929697302) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 1117012562409111557) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858267791) (lf 8486484160886587736122) (lf 114912858267791) (lf 114912858267791)) (node (lf 17248919729) (lf 1044959922616074328) (lf 17248919729) (lf 17248919729))) (node (node (lf 1243022086067363844) (lf 927836090164428844) (lf 936853186835775520) (lf 1243022086067363844)) (node (lf 31339638464533) (lf 981879282806997036) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641372183) (lf 9150612001129799385178) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 999903580276899852) (lf 16712130791) (lf 16712130791))) (node (node (lf 846764701211852940) (lf 1035926877187244037) (lf 140750106263600) (lf 846764701211852940)) (node (lf 12685058221) (lf 9371783754641110941742) (lf 12685058221) (lf 12685058221)) (node (lf 122060287901856) (lf 1044959918052671508) (lf 122060287901856) (lf 122060287901856)) (node (lf 2105599) (lf 7969822180245194080270) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1368199) (lf 3375425) (lf 7674566193072293806102) (lf 1368199)) (node (lf 11342766245) (lf 1035940073541779532) (lf 1153043564356943952) (lf 11342766245)) (node (lf 6107521035) (lf 1117004865827602486) (lf 6107521035) (lf 6107521035)) (node (lf 1859755) (lf 124807187726392) (lf 1859755) (lf 1859755))) (node (node (lf 96216999387275) (lf 3359091) (lf 855780696558796826) (lf 96216999387275)) (node (lf 97318524510351) (lf 1135032458745249797) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523156041) (lf 8412643151291691417676) (lf 44535523156041) (lf 44535523156041)) (node (lf 974947) (lf 7674485122781442850828) (lf 974947) (lf 974947))) (node (node (lf 83573018345606) (lf 1116987273641295879) (lf 999887084515459104) (lf 83573018345606)) (node (lf 9002857884217955877012) (lf 8043699245025388494892) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 1022395190134030348) (lf 1794139) (lf 1794139)) (node (lf 141303956054201) (lf 7674512145478718750734) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1288081172622163990) (lf 102263507337270) (lf 936853188446388280) (lf 1288081172622163990)) (node (lf 175925618933792) (lf 9150611976940543574062) (lf 175925618933792) (lf 175925618933792)) (node (lf 107598382910851810972958756) (lf 1022439171270885398) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178761) (lf 8191237152325639897102) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1187973) (lf 3408207) (lf 846777895082197014) (lf 1187973)) (node (lf 11745468587) (lf 1026933973798649934) (lf 11745468587) (lf 11745468587)) (node (lf 51132727140365) (lf 1144034160575987766) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906676941) (lf 124809066807384) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288604689) (lf 3441021) (lf 7969885237237047148570) (lf 3288604689)) (node (lf 8781505959233624260750) (lf 1135043454599921784) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712329) (lf 9371972922318135263308) (lf 1712329) (lf 1712329)) (node (lf 2056371) (lf 675616916093714444) (lf 2056371) (lf 2056371))) (node (node (lf 14563877015) (lf 95666572017710) (lf 882795693092667428) (lf 14563877015)) (node (lf 8120639513) (lf 8412697176895033917484) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956382669815962) (lf 140752723214348) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 5903651735997144842254) (lf 2072701) (lf 2072701))) (node (node (lf 8338730055520019054755) (lf 126452897726518) (lf 972878680756518968) (lf 8338730055520019054755)) (node (lf 13758931139) (lf 837768492509249588) (lf 13758931139) (lf 13758931139)) (node (lf 128108608413863) (lf 1044959918455324698) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195157) (lf 1153049057485979662) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 882808890990297108) (lf 1335429)) (node (lf 1368103) (lf 981886982408585274) (lf 140750643249220) (lf 1368103)) (node (lf 1035941177416278150) (lf 1116991671688151092) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16712016101) (lf 1022431475628900388) (lf 16712016101) (lf 16712016101))) (node (node (lf 11476770955) (lf 3490139) (lf 7674728322658879438870) (lf 11476770955)) (node (lf 103915460059301) (lf 136348502523990) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232238784583) (lf 8412643141396086767674) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718383) (lf 124807858061382) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 136348502523909) (lf 855785095008026656) (lf 10134659219)) (node (lf 3557187603) (lf 7600869300864496861228) (lf 3557187603) (lf 3557187603)) (node (lf 118761350267028) (lf 1135026961187029078) (lf 118761350267028) (lf 118761350267028)) (node (lf 2023543) (lf 7674638245168773726220) (lf 2023543) (lf 2023543))) (node (node (lf 120409073868939) (lf 918833288956182580) (lf 999903582021730342) (lf 120409073868939)) (node (lf 105015911211163) (lf 837765192095285294) (lf 105015911211163) (lf 105015911211163)) (node (lf 139652943790286) (lf 1022399588717477908) (lf 139652943790286) (lf 139652943790286)) (node (lf 140204310388927) (lf 1153009475066789902) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 565253) (lf 3359031) (lf 855768601662275606) (lf 565253)) (node (lf 1035923583015338118) (lf 112155958018053) (lf 140750642446404) (lf 1035923583015338118)) (node (lf 15638012103) (lf 918836583665713206) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 1022418282294476848) (lf 811051) (lf 811051))) (node (node (lf 11610988683) (lf 3457383) (lf 1153043560464629782) (lf 11610988683)) (node (lf 8707709974640019669132) (lf 1135026961791287386) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 113813078204559) (lf 8486529196882861523002) (lf 113813078204559) (lf 113813078204559)) (node (lf 15638077617) (lf 17181728860) (lf 15638077617) (lf 15638077617))) (node (node (lf 12147925139) (lf 981879282806915077) (lf 140750240350240) (lf 12147925139)) (node (lf 93091568007182266614972436) (lf 1135001672419295276) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1777753) (lf 9298276025712291807322) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 1153029266142167052) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 103364428988556) (lf 1116991672560844852) (lf 1153029268558086192) (lf 103364428988556)) (node (lf 140200551866543) (lf 927837186521940014) (lf 140200551866543) (lf 140200551866543)) (node (lf 140751985574048) (lf 1022407285433204758) (lf 140751985574048) (lf 140751985574048)) (node (lf 2105593) (lf 1153022669206519822) (lf 2105593) (lf 2105593)))) (node (node (node (lf 335879) (lf 3547567) (lf 8560009908611962896406) (lf 335879)) (node (lf 11879653541) (lf 1135019264605519877) (lf 1153043564893814872) (lf 11879653541)) (node (lf 13758980235) (lf 1026933971449659446) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 138001461477432) (lf 1941613) (lf 1941613))) (node (node (lf 927820697673220230) (lf 3252619) (lf 7674674281662374150170) (lf 927820697673220230)) (node (lf 131404458762415) (lf 1144039658738401380) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396576851988690042896) (lf 9371873843126332932172) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811059) (lf 1152999579327774732) (lf 811059) (lf 811059))) (node (node (lf 1677910037) (lf 1144008871808172037) (lf 7674593222366639472676) (lf 1677910037)) (node (lf 11437512781245968695318) (lf 9371864818334892130348) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 104576584825608357357961290) (lf 1022405085738827788) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445854497302812229816) (lf 5903633721598635327502) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1318945) (lf 112159246352438) (lf 1044939579503476792) (lf 1318945)) (node (lf 13356277955) (lf 9372062977818008420398) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 140752723296278) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293449) (lf 1153030365788028942) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253521) (lf 3244369) (lf 7969822184643240591382) (lf 1253521)) (node (lf 11745452195) (lf 1117005966212005966) (lf 11745452195) (lf 11745452195)) (node (lf 100344827885064449117683724) (lf 1144039658134208566) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906480301) (lf 17181728956) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715087) (lf 3359103) (lf 1153035864151556122) (lf 10805715087)) (node (lf 3288719377) (lf 1144050653854679160) (lf 3288719377) (lf 3288719377)) (node (lf 5839151171) (lf 981897974504931406) (lf 5839151171) (lf 5839151171)) (node (lf 9224480056518695862450) (lf 6789095450437302304780) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416458905) (lf 1026916381612605486) (lf 936838888621211684) (lf 12416458905)) (node (lf 136351858458792) (lf 9371927868729675431980) (lf 136351858458792) (lf 136351858458792)) (node (lf 191323345494092) (lf 1022401787338113038) (lf 191323345494092) (lf 191323345494092)) (node (lf 1711436586065690716) (lf 7305604285601620901902) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 88253503491431971867082756) (lf 138547391594550) (lf 140749837140024) (lf 88253503491431971867082756)) (node (lf 125907840344261) (lf 9150422829054728552500) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394278) (lf 1022418281220735008) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326229) (lf 855766402504769556) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 855771900062990356) (lf 90119)) (node (lf 125905692565667) (lf 139646432886791) (lf 17181425852) (lf 125905692565667)) (node (lf 56630151028807) (lf 8043699249423435006004) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755045) (lf 1022431475360464928) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1646761) (lf 3473751) (lf 891816090379272214) (lf 1646761)) (node (lf 6862972516324592599178) (lf 1144027563506122757) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724033677) (lf 1144052852273938486) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 138003609010270) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940557) (lf 3506559) (lf 6125057710773940551712) (lf 14026940557)) (node (lf 97318524526737) (lf 6641611587432091074604) (lf 97318524526737) (lf 97318524526737)) (node (lf 1728707) (lf 1144027563506188366) (lf 1728707) (lf 1728707)) (node (lf 8389566565) (lf 7231844329804901122060) (lf 8389566565) (lf 8389566565))) (node (node (lf 3959644179) (lf 1116988374160179246) (lf 1153049058962374692) (lf 3959644179)) (node (lf 1531963) (lf 9150620983040286703660) (lf 1531963) (lf 1531963)) (node (lf 69825364451407) (lf 1022418280012775438) (lf 69825364451407) (lf 69825364451407)) (node (lf 1153060609606910140) (lf 1153006176531857422) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1204363) (lf 3457327) (lf 999903580813770772) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 1116994970222804997) (lf 999917877283504216) (lf 88858040197222780681601030)) (node (lf 5973286983) (lf 9298140896832749518900) (lf 5973286983) (lf 5973286983)) (node (lf 16712016073) (lf 1022413883576811558) (lf 16712016073) (lf 16712016073))) (node (node (lf 11476885643) (lf 3277149) (lf 8191246163922941165590) (lf 11476885643)) (node (lf 103915728511117) (lf 139646903238742) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465358) (lf 981886979388653626) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248936145) (lf 140754334302278) (lf 17248936145) (lf 17248936145))) (node (node (lf 12013756563) (lf 94566925910060) (lf 1153022670414479392) (lf 12013756563)) (node (lf 12550840499) (lf 9150395803058917769260) (lf 12550840499) (lf 12550840499)) (node (lf 48934106587207) (lf 1117019159478976598) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800679) (lf 7305739392490930634764) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094669) (lf 98965106901044) (lf 999890383050342438) (lf 10403094669)) (node (lf 9224227823600260169882) (lf 7600896323561772761134) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14966988961) (lf 1022413882368851988) (lf 14966988961) (lf 14966988961)) (node (lf 9445881521099733975230) (lf 1153012773601722382) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1105927) (lf 3359035) (lf 8191048005539336503318) (lf 1105927)) (node (lf 7046766631) (lf 981896877879017548) (lf 999907975236386886) (lf 7046766631)) (node (lf 15638077641) (lf 1035930175722176566) (lf 15638077641) (lf 15638077641)) (node (lf 2056429) (lf 1022435874480783408) (lf 2056429) (lf 2056429))) (node (node (lf 13758734477) (lf 3359083) (lf 7305631313796454940698) (lf 13758734477)) (node (lf 11142049619144025096206) (lf 1035953265466703877) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 8781650092566125297862) (lf 9298194943326812946490) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153052362329948336) (lf 140753059471464) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1237015) (lf 1026915279751708679) (lf 1153030366995988512) (lf 1237015)) (node (lf 103916265447573) (lf 8412553061706957799468) (lf 103916265447573) (lf 103916265447573)) (node (lf 1549304248486395928) (lf 9298276031209849946212) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 13872496542763149099064) (lf 1153035863212032012) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2214780943) (lf 1135006070465789959) (lf 1153043562209460272) (lf 2214780943)) (node (lf 17047216302) (lf 1035923578652639278) (lf 17047216302) (lf 17047216302)) (node (lf 1892579) (lf 124807187447830) (lf 1892579) (lf 1892579)) (node (lf 3326211) (lf 936853185627815950) (lf 3326211) (lf 3326211)))) (node (node (node (lf 598041) (lf 3260741) (lf 8191102048734865047574) (lf 598041)) (node (lf 15637881001) (lf 1144026463994478599) (lf 15637881001) (lf 15637881001)) (node (lf 14698504331) (lf 126450683002934) (lf 14698504331) (lf 14698504331)) (node (lf 8389500973) (lf 1044959920468590648) (lf 8389500973) (lf 8389500973))) (node (node (lf 1140973581) (lf 3473785) (lf 999902481704796186) (lf 1140973581)) (node (lf 131403384938639) (lf 1135033558861054054) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448525) (lf 1135019264605601868) (lf 14027448525) (lf 14027448525)) (node (lf 2007267) (lf 6124994649384040972300) (lf 2007267) (lf 2007267))) (node (node (lf 3825410069) (lf 95666571755566) (lf 855780697229885476) (lf 3825410069)) (node (lf 3825655861) (lf 9371873825534146887724) (lf 3825655861) (lf 3825655861)) (node (lf 122610245066907) (lf 124807187365900) (lf 122610245066907) (lf 122610245066907)) (node (lf 1040507) (lf 7305586271203111387150) (lf 1040507) (lf 1040507))) (node (node (lf 2617548835) (lf 119852807667717) (lf 7674737348549831868472) (lf 2617548835)) (node (lf 14161633475) (lf 981883680853508148) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 124807187480602) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260685) (lf 8191327224318187470862) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155659) (lf 3309861) (lf 1153018271562596372) (lf 155659)) (node (lf 125906229469349) (lf 927843786745823290) (lf 999907981544636486) (lf 125906229469349)) (node (lf 56630687948871) (lf 9371864822732938641460) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738601) (lf 1044959918857977888) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812045835) (lf 3277145) (lf 140750106050582) (lf 1812045835)) (node (lf 11068532859376786292772) (lf 119855693643862) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 936861435992506508) (lf 8412634134196832010298) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2089199) (lf 1022425980218163268) (lf 2089199) (lf 2089199))) (node (node (lf 7674638256168252850316) (lf 9060139013) (lf 8560036935707285307424) (lf 7674638256168252850316)) (node (lf 11879686313) (lf 8043564137036567134252) (lf 11879686313) (lf 11879686313)) (node (lf 14564352197) (lf 9371927887421373104206) (lf 14564352197) (lf 14564352197)) (node (lf 16712114405) (lf 6789140486433576091660) (lf 16712114405) (lf 16712114405))) (node (node (lf 6107389979) (lf 1144009971319816197) (lf 1153018272770555942) (lf 6107389979)) (node (lf 11585104749883086422042) (lf 9372080991117006307372) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6376054863) (lf 1022424877082640398) (lf 6376054863) (lf 6376054863)) (node (lf 1720444884832141422) (lf 7231844330904412749838) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1597587) (lf 3260721) (lf 8191246162823429537812) (lf 1597587)) (node (lf 127004935774371) (lf 1135009369739460666) (lf 140752388079710) (lf 127004935774371)) (node (lf 7047028805) (lf 9371972909123995729972) (lf 7047028805) (lf 7047028805)) (node (lf 893027) (lf 1022425978204897318) (lf 893027) (lf 893027))) (node (node (lf 42334217707533) (lf 3375461) (lf 8560226081394077073430) (lf 42334217707533)) (node (lf 130304812884133) (lf 1026940570868416602) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858300559) (lf 1135009369000951866) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906709713) (lf 1044959922079203408) (lf 15906709713) (lf 15906709713))) (node (node (lf 1243006692703223812) (lf 918828890909671468) (lf 999902482107449376) (lf 1243006692703223812)) (node (lf 12550824083) (lf 918828887084285996) (lf 12550824083) (lf 12550824083)) (node (lf 65426915254343) (lf 1144050653250650198) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986798647) (lf 8191183108030599725068) (lf 7986798647) (lf 7986798647))) (node (node (lf 12684894357) (lf 1026919680013271092) (lf 1153022671488221232) (lf 12684894357)) (node (lf 12685107373) (lf 8486340039101441851438) (lf 12685107373) (lf 12685107373)) (node (lf 17248755873) (lf 1022425976996937748) (lf 17248755873) (lf 17248755873)) (node (lf 17249067261) (lf 855785093800067086) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 581639) (lf 3506491) (lf 855771900197208086) (lf 581639)) (node (lf 3825606697) (lf 1026932871938015239) (lf 8191327260602071187536) (lf 3825606697)) (node (lf 6107537483) (lf 112155958018102) (lf 6107537483) (lf 6107537483)) (node (lf 1958091) (lf 140752723509296) (lf 1958091) (lf 1958091))) (node (node (lf 5301723147) (lf 3539307) (lf 1153009475872096282) (lf 5301723147)) (node (lf 11142328842320922066958) (lf 1117018060839911524) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8781650092566125265038) (lf 9372080998813587701818) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 958563) (lf 5903597691702104670220) (lf 958563) (lf 958563))) (node (node (lf 5838921751) (lf 1035922481355735084) (lf 1153035864554209312) (lf 5838921751)) (node (lf 9002857885867424759972) (lf 9371783753541599313964) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711885001) (lf 9372063008604333998182) (lf 16711885001) (lf 16711885001)) (node (lf 136905641107641) (lf 1153049057351761932) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6375563287) (lf 1144013269854748679) (lf 103366441795640) (lf 6375563287)) (node (lf 21475295280) (lf 8412697177994545545262) (lf 21475295280) (lf 21475295280)) (node (lf 57731139018789) (lf 1022431474689376278) (lf 57731139018789) (lf 57731139018789)) (node (lf 3514795) (lf 140750240202766) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253511) (lf 3375437) (lf 855780696290361366) (lf 1253511)) (node (lf 3959791659) (lf 981897974504865797) (lf 3959791659) (lf 3959791659)) (node (lf 51132458688525) (lf 1026940568519524406) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941709) (lf 124807724630084) (lf 1941709) (lf 1941709))) (node (node (lf 2214731789) (lf 3375485) (lf 104463940157466) (lf 2214731789)) (node (lf 8781442908838841073806) (lf 1144040758250029158) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712333) (lf 9298140910026889052236) (lf 1712333) (lf 1712333)) (node (lf 2023635) (lf 7305586270103599759372) (lf 2023635) (lf 2023635))) (node (node (lf 5973155865) (lf 927837189676056622) (lf 1153022670682914852) (lf 5973155865)) (node (lf 66524279136281) (lf 1116987273641639980) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126021967331868826) (lf 1022435872064864268) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2089211) (lf 8191029986742780477454) (lf 2089211) (lf 2089211))) (node (node (lf 12013838499) (lf 125353386082358) (lf 936849883737489464) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 1144013269854765108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 1022425977399590938) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211535) (lf 140747018567694) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 828743701471100948) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 102263641784378) (lf 17181409372) (lf 8412526037914533249156)) (node (lf 927851487757353094) (lf 9298086853637220974644) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16712016103) (lf 1022418281489170468) (lf 16712016103) (lf 16712016103))) (node (node (lf 2885902347) (lf 3391835) (lf 104463671722006) (lf 2885902347)) (node (lf 11068532859376786243596) (lf 126452897726550) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1062963875027648652) (lf 9371864826031473524794) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16040911055) (lf 140752723673156) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 9060401157) (lf 7674638256163890004000) (lf 1812127763)) (node (lf 3691421747) (lf 9371729710346070769708) (lf 3691421747) (lf 3691421747)) (node (lf 16443449493) (lf 9372081009808703979598) (lf 16443449493) (lf 16443449493)) (node (lf 2007269) (lf 8191093036038052151308) (lf 2007269) (lf 2007269))) (node (node (lf 14698111115) (lf 98965106638900) (lf 1153022670817132582) (lf 14698111115)) (node (lf 105016045559963) (lf 9150395804158429397038) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114587355) (lf 1044959917650018318) (lf 17114587355) (lf 17114587355)) (node (lf 141304358953183) (lf 720654011879129102) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 106501) (lf 3424565) (lf 1153043560330412052) (lf 106501)) (node (lf 8486285992611741450374) (lf 927853678659469317) (lf 8560181070686570725444) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 9298276004821570879540) (lf 13490512069) (lf 13490512069)) (node (lf 909411) (lf 1044959919260631078) (lf 909411) (lf 909411))) (node (node (lf 9887797121270128132100) (lf 3359079) (lf 999881586957320214) (lf 9887797121270128132100)) (node (lf 8707709976289488486564) (lf 1117012563281772634) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609573945487) (lf 9150566947541339553850) (lf 122609573945487) (lf 122609573945487)) (node (lf 15906513073) (lf 140752723837016) (lf 15906513073) (lf 15906513073))) (node (node (lf 10268876947) (lf 927836090298646572) (lf 972881983854805024) (lf 10268876947)) (node (lf 11363446580124630417428) (lf 1026915279751790636) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 103367511432038939215151174) (lf 9298185953719744233562) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783975) (lf 140750240186380) (lf 17114783975) (lf 17114783975))) (node (node (lf 87971266199692) (lf 1035926879268028468) (lf 999903582692818992) (lf 87971266199692)) (node (lf 16980091061) (lf 918829987267182638) (lf 16980091061) (lf 16980091061)) (node (lf 140752388292768) (lf 140752723279892) (lf 140752388292768) (lf 140752388292768)) (node (lf 17249050873) (lf 828740402936217614) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1630343) (lf 3408193) (lf 7969714098252183502870) (lf 1630343)) (node (lf 11879653543) (lf 1117004865827602437) (lf 1153049061915164752) (lf 11879653543)) (node (lf 13893214411) (lf 1135019264605519926) (lf 13893214411) (lf 13893214411)) (node (lf 2056363) (lf 138001327259704) (lf 2056363) (lf 2056363))) (node (node (lf 113811198713999) (lf 3391859) (lf 1153018271965249562) (lf 113811198713999)) (node (lf 105015240155303) (lf 1135032459349426276) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523155985) (lf 8486430127586663841868) (lf 44535523155985) (lf 44535523155985)) (node (lf 974931) (lf 7969633027961332547596) (lf 974931) (lf 974931))) (node (node (lf 10201784454) (lf 1116987274648551468) (lf 140748226527264) (lf 10201784454)) (node (lf 9002857885867424645268) (lf 8412634126500250615852) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52233044189211) (lf 1022398488668962828) (lf 52233044189211) (lf 52233044189211)) (node (lf 136904835801273) (lf 8191020979543525720078) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1288081172622163982) (lf 102263641554998) (lf 972881985465417784) (lf 1288081172622163982)) (node (lf 175925618933792) (lf 9298185929530488422446) (lf 175925618933792) (lf 175925618933792)) (node (lf 107598678076771388835266596) (lf 1130525562327777302) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211529) (lf 1153029266276384782) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1253509) (lf 3457359) (lf 855785094336938006) (lf 1253509)) (node (lf 11611234467) (lf 1035941170838618117) (lf 11611234467) (lf 11611234467)) (node (lf 51132458639373) (lf 1035953265466703926) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676909) (lf 15235252316) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436088337) (lf 3473789) (lf 891797394789285914) (lf 5436088337)) (node (lf 1450033) (lf 1144050653250650117) (lf 1450033) (lf 1450033)) (node (lf 1712273) (lf 9298276018015710412876) (lf 1712273) (lf 1712273)) (node (lf 1859795) (lf 8191029985643268849676) (lf 1859795) (lf 1859795))) (node (node (lf 10805780629) (lf 981880385204600878) (lf 8191237164420267802660) (lf 10805780629)) (node (lf 136901614280873) (lf 8486484153190006341676) (lf 136901614280873) (lf 136901614280873)) (node (lf 68725718605901) (lf 1022398488803180558) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020088513050675347548) (lf 6789095451536813932558) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1351717) (lf 136348368306230) (lf 8191327247407931654200) (lf 1351717)) (node (lf 125907840311491) (lf 8043618184630142189620) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 1022407286104293408) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227925) (lf 5903633724897170210836) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138823) (lf 3522861) (lf 891816090245054484) (lf 1138823)) (node (lf 56627600613411) (lf 1026922978548154426) (lf 999907981678854214) (lf 56627600613411)) (node (lf 1035941177349128326) (lf 1135006070466068532) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638241481) (lf 1022435873675477028) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624254603) (lf 3539291) (lf 882787996511272982) (lf 13624254603)) (node (lf 95119232770189) (lf 138546787303429) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 8486430117691059191866) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040714415) (lf 1022439174492110918) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403094675) (lf 138547525812229) (lf 7305739403486046912544) (lf 10403094675)) (node (lf 3959873587) (lf 810742496698466348) (lf 3959873587) (lf 3959873587)) (node (lf 134154915823764) (lf 1144034160575987798) (lf 134154915823764) (lf 134154915823764)) (node (lf 8523817079) (lf 1153018271025725452) (lf 8523817079) (lf 8523817079))) (node (node (lf 981886983751221386) (lf 918833289090400308) (lf 8191246172719034187814) (lf 981886983751221386)) (node (lf 9224227824150620029098) (lf 1026916379263418414) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967054545) (lf 1022401787740766228) (lf 14967054545) (lf 14967054545)) (node (lf 140204310257855) (lf 1153011674090078222) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1155205) (lf 3408183) (lf 7231817313704694988822) (lf 1155205)) (node (lf 1384489) (lf 112159112216652) (lf 936857580318883910) (lf 1384489)) (node (lf 14027399365) (lf 927843783054671926) (lf 14027399365) (lf 14027399365)) (node (lf 614443) (lf 124807187660848) (lf 614443) (lf 614443))) (node (node (lf 13758472331) (lf 3506535) (lf 1153049058022850582) (lf 13758472331)) (node (lf 8707709976289488437388) (lf 1135026961925505114) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439694991) (lf 9150611983537613340730) (lf 122609439694991) (lf 122609439694991)) (node (lf 17248690353) (lf 1044959923018727518) (lf 17248690353) (lf 17248690353))) (node (node (lf 12147957909) (lf 981879285692973100) (lf 7674728328156437577760) (lf 12147957909)) (node (lf 11363716796102272647188) (lf 1144008871808253996) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426882121) (lf 9372063002007264231514) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872496543863466164312) (lf 891789698207891468) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 103364831641740) (lf 1116991671687872519) (lf 1153030368069730352) (lf 103364831641740)) (node (lf 12819316910) (lf 8043708253324154880046) (lf 12819316910) (lf 12819316910)) (node (lf 827491) (lf 1022408384944848918) (lf 827491) (lf 827491)) (node (lf 3162371) (lf 104466222268430) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598023) (lf 3424579) (lf 1153009475603660822) (lf 598023)) (node (lf 12416524453) (lf 1135019265209892940) (lf 140752387293276) (lf 12416524453)) (node (lf 13893198019) (lf 1117005965339246646) (lf 13893198019) (lf 13893198019)) (node (lf 8389501029) (lf 1022425979412856888) (lf 8389501029) (lf 8389501029))) (node (node (lf 7600842263877932630150) (lf 3375481) (lf 828747000005984282) (lf 7600842263877932630150)) (node (lf 131403519221903) (lf 1117019159478976517) (lf 131403519221903) (lf 131403519221903)) (node (lf 1513254010252525584) (lf 981896874993303628) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 679987) (lf 5534689831825006821388) (lf 679987) (lf 679987))) (node (node (lf 2214797335) (lf 1144008872278605868) (lf 8191102056431446442020) (lf 2214797335)) (node (lf 93696104703966975552176150) (lf 927836087010312236) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 104576584825608357357961242) (lf 1022407284762116108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9187586568371679461560) (lf 6789077437138304417806) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 270361) (lf 113258623778870) (lf 140750240546872) (lf 270361)) (node (lf 13624713411) (lf 9372080992216517935150) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 1022405086678351898) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326217) (lf 936826793993306126) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384593) (lf 3260753) (lf 828744800982728726) (lf 1384593)) (node (lf 12550791339) (lf 1117005966346223694) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939107644646129676) (lf 1117019159478976566) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 17181925564) (lf 1957999) (lf 1957999))) (node (node (lf 11879456911) (lf 3383707) (lf 8191327230915257237530) (lf 11879456911)) (node (lf 3288703017) (lf 1144052852273938437) (lf 3288703017) (lf 3288703017)) (node (lf 5839151123) (lf 1026933971449725006) (lf 5839151123) (lf 5839151123)) (node (lf 2007157) (lf 7969687071156861091852) (lf 2007157) (lf 2007157))) (node (node (lf 14563942553) (lf 1035923578652311557) (lf 8191291207615796346916) (lf 14563942553)) (node (lf 136351858458776) (lf 8486529189186280128556) (lf 136351858458776) (lf 136351858458776)) (node (lf 1826911) (lf 1022405085873045518) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675347548) (lf 7674539167076483022862) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88255274378863047984037892) (lf 138546787041287) (lf 8560289150480558047288) (lf 88255274378863047984037892)) (node (lf 15369576645) (lf 9297996781644673400884) (lf 15369576645) (lf 15369576645)) (node (lf 8781695141208057757862) (lf 124807187529760) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162391) (lf 7674521155976508391444) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 155655) (lf 3522847) (lf 7674566191972782178324) (lf 155655)) (node (lf 125906229436579) (lf 139647037456438) (lf 107764756742212) (lf 125906229436579)) (node (lf 47834057990211) (lf 8412634130898297126964) (lf 47834057990211) (lf 47834057990211)) (node (lf 66527500755017) (lf 1022435873407041568) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7379454317793767374980) (lf 3490135) (lf 936852086653059094) (lf 7379454317793767374980)) (node (lf 1417261) (lf 1144027563976278094) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 7600977394952135344186) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735087) (lf 127558584090728) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879587985) (lf 3539327) (lf 8560027928508030550048) (lf 11879587985)) (node (lf 11879702701) (lf 783720896786710572) (lf 11879702701) (lf 11879702701)) (node (lf 1728659) (lf 8486484171881704013902) (lf 1728659) (lf 1728659)) (node (lf 8389566517) (lf 7674566187574735667212) (lf 8389566517) (lf 8389566517))) (node (node (lf 6107127827) (lf 1135002771930857477) (lf 6789194543922755797030) (lf 6107127827)) (node (lf 1414197357163462698) (lf 9371981911925203976236) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 6376087631) (lf 124807187382286) (lf 6376087631) (lf 6376087631)) (node (lf 1139548161054703804) (lf 6789122473134578204686) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1335435) (lf 3522863) (lf 140750240251924) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1116994971095728186) (lf 140751985426520) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 9371927873127721943092) (lf 7047028807) (lf 7047028807)) (node (lf 16712016041) (lf 1022418281623388198) (lf 16712016041) (lf 16712016041))) (node (node (lf 13624369291) (lf 3342685) (lf 1153030366324899862) (lf 13624369291)) (node (lf 130304812916909) (lf 139647037456470) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644899552838074382) (lf 1026922976333447226) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17248936113) (lf 1022435876628267088) (lf 17248936113) (lf 17248936113))) (node (node (lf 14161240211) (lf 837764097616855084) (lf 104466222415904) (lf 14161240211)) (node (lf 12148170915) (lf 9297969755648862617644) (lf 12148170915) (lf 12148170915)) (node (lf 48934106587159) (lf 1135033558256894038) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800663) (lf 7674674273965792755724) (lf 8523800663) (lf 8523800663))) (node (node (lf 12684845205) (lf 981883680853491717) (lf 1153043561538371622) (lf 12684845205)) (node (lf 103916399665325) (lf 837765193974366254) (lf 103916399665325) (lf 103916399665325)) (node (lf 17248805025) (lf 1022418280415428628) (lf 17248805025) (lf 17248805025)) (node (lf 9445881521099197104318) (lf 6789194530728616263694) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 122887) (lf 3391803) (lf 1153006177068728342) (lf 122887)) (node (lf 3288670245) (lf 981896878013235276) (lf 140750776664134) (lf 3288670245)) (node (lf 15638143177) (lf 1116994970222805046) (lf 15638143177) (lf 15638143177)) (node (lf 1941707) (lf 124806381666352) (lf 1941707) (lf 1941707))) (node (node (lf 7527046280383705464964) (lf 3391851) (lf 7674566195271317061658) (lf 7527046280383705464964)) (node (lf 11142328842871013457958) (lf 1035953267547095140) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 8191291231262545068174) (lf 9371981919621785370682) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153052362061512880) (lf 140754334580840) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 3691192343) (lf 1026915282100977708) (lf 936836689597956128) (lf 3691192343)) (node (lf 101716973625493) (lf 8486340038001930223660) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777865) (lf 9372063007504822370404) (lf 1777865) (lf 1777865)) (node (lf 141303956299993) (lf 1153040261258608652) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 6375612439) (lf 1135006071204577332) (lf 1153049059767681072) (lf 6375612439)) (node (lf 139650796044462) (lf 1116988373153267758) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859779) (lf 124807321665558) (lf 1859779) (lf 1859779)) (node (lf 3416479) (lf 972881982646845454) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598057) (lf 3342661) (lf 1153012774138593302) (lf 598057)) (node (lf 8560118009301034123428) (lf 1144026464598868044) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8043708269824413548682) (lf 136347495612470) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315497005) (lf 140749837197368) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731791) (lf 3539321) (lf 140750106083354) (lf 2214731791)) (node (lf 131404458745999) (lf 1135033558995271782) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712335) (lf 1144026463994560588) (lf 1712335) (lf 1712335)) (node (lf 2007251) (lf 6789077436038792790028) (lf 2007251) (lf 2007251))) (node (node (lf 5972893717) (lf 837765197128482862) (lf 1153018272636338212) (lf 5972893717)) (node (lf 66524279136309) (lf 981879282807259180) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245001371) (lf 124807321583628) (lf 122610245001371) (lf 122610245001371)) (node (lf 1007707) (lf 7674521152677973508110) (lf 1007707) (lf 1007707))) (node (node (lf 2886000675) (lf 119855693643830) (lf 7969885253729721565240) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 1026919677798301748) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 124807321698330) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 8560262105793049591822) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286731) (lf 3162407) (lf 846777894947979284) (lf 286731)) (node (lf 125906229502117) (lf 927843786880041018) (lf 140750777450566) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 8043708256622689763380) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282128667113555558440) (lf 140752723378208) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2885787659) (lf 3293529) (lf 891817189890899990) (lf 2885787659)) (node (lf 90673421184014633310388236) (lf 119855827861590) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707800064226900869260) (lf 8486421110491804434490) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958095) (lf 1022431477776384068) (lf 1958095) (lf 1958095))) (node (node (lf 1204243) (lf 102263641554949) (lf 1153012774809681952) (lf 1204243)) (node (lf 11879686289) (lf 8412499018511429255212) (lf 11879686289) (lf 11879686289)) (node (lf 14161584277) (lf 9298194954321929224270) (lf 14161584277) (lf 14161584277)) (node (lf 2040053) (lf 7231862344203410636812) (lf 2040053) (lf 2040053))) (node (node (lf 12550627475) (lf 1144009971790233646) (lf 855785095410679846) (lf 12550627475)) (node (lf 11585104749883086422042) (lf 810743594062610478) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8523604055) (lf 1022425976594284558) (lf 8523604055) (lf 8523604055)) (node (lf 1720444884832141406) (lf 7305631307199385174030) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 1597603) (lf 3309873) (lf 8191291198819703324692) (lf 1597603)) (node (lf 127005338443943) (lf 1144016568389681157) (lf 140753059168360) (lf 127005338443943)) (node (lf 5973352521) (lf 9150620987438333214772) (lf 5973352521) (lf 5973352521)) (node (lf 1007725) (lf 1022431475763118118) (lf 1007725) (lf 1007725))) (node (node (lf 9887652990688889487364) (lf 3391845) (lf 1153035863883120662) (lf 9887652990688889487364)) (node (lf 130303739076749) (lf 1035947767908483077) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609573945543) (lf 1144016568389910586) (lf 122609573945543) (lf 122609573945543)) (node (lf 15906709681) (lf 140752723771472) (lf 15906709681) (lf 15906709681))) (node (node (lf 10182836929063844724740) (lf 918828887084204039) (lf 140750106132512) (lf 10182836929063844724740)) (node (lf 837768498751226002) (lf 927836086473244716) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106488855) (lf 1144052852273938518) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 1153022669072302092) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684894349) (lf 1026919677798285319) (lf 936852088397889584) (lf 12684894349)) (node (lf 139100906021037) (lf 9150422825756193669166) (lf 139100906021037) (lf 139100906021037)) (node (lf 17248690337) (lf 1022431474555158548) (lf 17248690337) (lf 17248690337)) (node (lf 17249067257) (lf 7305739393590442262542) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1171591) (lf 3522875) (lf 7231844335302459260950) (lf 1171591)) (node (lf 7046832169) (lf 1026932874287022156) (lf 999913472794525776) (lf 7046832169)) (node (lf 6107553867) (lf 981896874993221686) (lf 6107553867) (lf 6107553867)) (node (lf 1958059) (lf 140754334122032) (lf 1958059) (lf 1958059))) (node (node (lf 5301985295) (lf 3285391) (lf 8191102050933888303130) (lf 5301985295)) (node (lf 97318524510375) (lf 1117018059967332359) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092016033906830) (lf 927853679196356684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958547) (lf 6051171644292049518604) (lf 958547) (lf 958547))) (node (node (lf 84023517546404981246148614) (lf 1116987273641295877) (lf 8191327234213792120864) (lf 84023517546404981246148614)) (node (lf 9002857885867424759956) (lf 7600977387255553949740) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711885001) (lf 9372081023002843512934) (lf 16711885001) (lf 16711885001)) (node (lf 141303956185305) (lf 6789068429939049660430) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 6375563279) (lf 1144013270459334708) (lf 999902483718062136) (lf 6375563279)) (node (lf 21475295264) (lf 9298140893534214635566) (lf 21475295264) (lf 21475295264)) (node (lf 107598678076773038304280644) (lf 1022435872735952918) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 7674728318260832927758) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384583) (lf 3440973) (lf 8191147084731138834454) (lf 1384583)) (node (lf 3959808043) (lf 981897977524863054) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140421) (lf 1117012562409111606) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941677) (lf 124807858847814) (lf 1941677) (lf 1941677))) (node (node (lf 3288473613) (lf 3391869) (lf 999903581216423962) (lf 3288473613)) (node (lf 8781505959783715651726) (lf 1135043453861691397) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432081) (lf 9371927886321861476428) (lf 14027432081) (lf 14027432081)) (node (lf 2023603) (lf 7674521151578461880332) (lf 2023603) (lf 2023603))) (node (node (lf 10805780631) (lf 927837189810274350) (lf 140750106165284) (lf 10805780631)) (node (lf 3825639449) (lf 1135001672419557420) (lf 3825639449) (lf 3825639449)) (node (lf 1126021967331803290) (lf 1022439170599796748) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2056411) (lf 8559964868217642598414) (lf 2056411) (lf 2056411))) (node (node (lf 11476983971) (lf 126450682740741) (lf 8191291218610912624696) (lf 11476983971)) (node (lf 11953940559313576148996) (lf 7527109350565335220276) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563297027211302) (lf 1022431474957811738) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3490067) (lf 8560289127390813863950) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 1153022669609173012) (lf 1138821)) (node (lf 8412526040113556504708) (lf 981886979388424197) (lf 140752388063326) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 9371873829932193398836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257865) (lf 124807187562532) (lf 15638257865) (lf 15638257865))) (node (node (lf 9597722763) (lf 3440987) (lf 999903580947988502) (lf 9597722763)) (node (lf 103915728511147) (lf 136347495612421) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 927843783591706682) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 1022431477910601798) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422773267) (lf 119855827861509) (lf 1153018272367902752) (lf 3422773267)) (node (lf 3959857203) (lf 810742494550982700) (lf 3959857203) (lf 3959857203)) (node (lf 16443285653) (lf 1026940568519524438) (lf 16443285653) (lf 16443285653)) (node (lf 16443547829) (lf 8191102043237306908684) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698373275) (lf 837768490630152197) (lf 999902482510102566) (lf 14698373275)) (node (lf 103916399648923) (lf 9297969756748374245422) (lf 103916399648923) (lf 103916399648923)) (node (lf 17114587343) (lf 140752723230734) (lf 17114587343) (lf 17114587343)) (node (lf 141304358953151) (lf 8191075022739054264334) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 172037) (lf 3473717) (lf 5903651740395191353366) (lf 172037)) (node (lf 1035920284480454790) (lf 927853682350473292) (lf 1153030369411907652) (lf 1035920284480454790)) (node (lf 14027399367) (lf 9372062981116543303732) (lf 14027399367) (lf 14027399367)) (node (lf 909387) (lf 140752723427366) (lf 909387) (lf 909387))) (node (node (lf 9887797121270329483268) (lf 3408231) (lf 140747555438614) (lf 9887797121270329483268)) (node (lf 8707655931444491223180) (lf 1117012563415990362) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967695) (lf 9298140900131284402234) (lf 131405666967695) (lf 131405666967695)) (node (lf 17248886993) (lf 124809468690524) (lf 17248886993) (lf 17248886993))) (node (node (lf 12147925139) (lf 94566926172204) (lf 104464342810656) (lf 12147925139)) (node (lf 11363716797751741530148) (lf 1035922479140749356) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 103367511432038939215151126) (lf 9371972930014716657754) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139654621749478) (lf 7305793435686459179020) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 103364831690900) (lf 1035926879402246196) (lf 140750240481328) (lf 103364831690900)) (node (lf 16980091053) (lf 9298077843139431333934) (lf 16980091053) (lf 16980091053)) (node (lf 140752388227232) (lf 1022401787874983958) (lf 140752388227232) (lf 140752388227232)) (node (lf 17249050873) (lf 8191183109130111352846) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 139271) (lf 3440961) (lf 720658409925640214) (lf 139271)) (node (lf 12416524455) (lf 1117004866700378188) (lf 999917870841036888) (lf 12416524455)) (node (lf 13758980291) (lf 1144026463994478646) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 104465953480760) (lf 1663147) (lf 1663147))) (node (node (lf 113811198697611) (lf 3424627) (lf 846777895350632474) (lf 113811198697611)) (node (lf 97318524477583) (lf 1135032459483644004) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513254010252525640) (lf 9150512914241415659596) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 974899) (lf 8190993956846249820172) (lf 974899) (lf 974899))) (node (node (lf 10134634630) (lf 1135001672419213317) (lf 8560289137286418513952) (lf 10134634630)) (node (lf 31339772698647) (lf 9150503889449974857772) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398278171) (lf 1022399588180606988) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445854497302812360920) (lf 1153002877996924942) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1288081172622131214) (lf 112155286749189) (lf 104465953423416) (lf 1288081172622131214)) (node (lf 4765294659) (lf 9371972905825460846638) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 1044959918186889238) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227913) (lf 891790797719519246) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384581) (lf 3490127) (lf 7305739397988488773654) (lf 1384581)) (node (lf 12550774955) (lf 1035941173053407310) (lf 12550774955) (lf 12550774955)) (node (lf 59929625468941) (lf 1117018059967332406) (lf 59929625468941) (lf 59929625468941)) (node (lf 16980484301) (lf 124809469460574) (lf 16980484301) (lf 16980484301))) (node (node (lf 5436219409) (lf 3506557) (lf 1153030366593335322) (lf 5436219409)) (node (lf 3288719405) (lf 1144050653720461432) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 9372062994310682837068) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 8559964867118130970636) (lf 1859763) (lf 1859763))) (node (node (lf 12416393365) (lf 981880385338818606) (lf 8191246171619522560036) (lf 12416393365)) (node (lf 136901614280857) (lf 9150566939844758159404) (lf 136901614280857) (lf 136901614280857)) (node (lf 191321265094732) (lf 675618016075104270) (lf 191321265094732) (lf 191321265094732)) (node (lf 1711436586065756268) (lf 855768601125404686) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 55528894308389) (lf 136348502523958) (lf 1153040264211398712) (lf 55528894308389)) (node (lf 15369543875) (lf 8412553066105004310580) (lf 15369543875) (lf 15369543875)) (node (lf 135805189808295) (lf 1022408385615937568) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277077) (lf 6789077440436839301140) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 972880883537870868) (lf 1204359)) (node (lf 56628540153895) (lf 1026922978682372154) (lf 140750777466950) (lf 56628540153895)) (node (lf 1646665) (lf 1144013269855027252) (lf 1646665) (lf 1646665)) (node (lf 15638241449) (lf 1022439172210409508) (lf 15638241449) (lf 15638241449))) (node (node (lf 10403045515) (lf 3178845) (lf 8191237156723686408214) (lf 10403045515)) (node (lf 103915460059277) (lf 138547391594582) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232238784527) (lf 9150512904345811009594) (lf 52232238784527) (lf 52232238784527)) (node (lf 17248936169) (lf 1044959921408114758) (lf 17248936169) (lf 17248936169))) (node (node (lf 10403111059) (lf 139647037456389) (lf 7674674284960909033504) (lf 10403111059)) (node (lf 3691405347) (lf 8043591158634331406380) (lf 3691405347) (lf 3691405347)) (node (lf 1098997070428668052) (lf 1117018059967332438) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8121147495) (lf 846777894411108364) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805797013) (lf 927840484519739397) (lf 1153030367398641702) (lf 10805797013)) (node (lf 9224227824150620029082) (lf 1116988373153005614) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248805081) (lf 1022405086275698708) (lf 17248805081) (lf 17248805081)) (node (lf 140203773386943) (lf 6789149494732342476814) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1220741) (lf 3424567) (lf 7305604289999667413014) (lf 1220741)) (node (lf 2751782949) (lf 112155958018055) (lf 8191291226307494019142) (lf 2751782949)) (node (lf 14564270277) (lf 102260353220662) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133264657432618) (lf 124807321878576) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 112711552835723) (lf 3539303) (lf 6789122479731647971354) (lf 112711552835723)) (node (lf 1433647) (lf 1144034160575987717) (lf 1433647) (lf 1433647)) (node (lf 122609439662223) (lf 9298185936127558189114) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153052362330144976) (lf 140752387334238) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1253525) (lf 981879282806915079) (lf 882793494069411872) (lf 1253525)) (node (lf 11363716797751741415444) (lf 7527109346167288709164) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 66526426882073) (lf 9372081016405773746266) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872496543863466164280) (lf 8191246158425383026700) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214813719) (lf 1116991672695062580) (lf 1153035865627951152) (lf 2214813719)) (node (lf 139650796044462) (lf 9298086850338686091310) (lf 139650796044462) (lf 139650796044462)) (node (lf 843875) (lf 1022413882503069718) (lf 843875) (lf 843875)) (node (lf 3227907) (lf 936852086116188174) (lf 3227907) (lf 3227907)))) (node (node (node (lf 204805) (lf 3178821) (lf 6789140491931134230550) (lf 204805)) (node (lf 15637749925) (lf 1135019265344110668) (lf 140753058463836) (lf 15637749925)) (node (lf 14698537163) (lf 1135020364117164086) (lf 14698537163) (lf 14698537163)) (node (lf 7315693645) (lf 1022431476971077688) (lf 7315693645) (lf 7315693645))) (node (node (lf 927837190414786694) (lf 3408249) (lf 8191183115727181119514) (lf 927837190414786694)) (node (lf 96218744414351) (lf 1117019160351539302) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513254010252492816) (lf 1026932871938097228) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 111830139851395718072385586) (lf 6051198665889813790732) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410071) (lf 1144008872412823596) (lf 1153012775078117412) (lf 3825410071)) (node (lf 11437512781245968597014) (lf 8412643133699505373228) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 104576584825608357357895706) (lf 1022408384273760268) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302006923448) (lf 846759202847375374) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270353) (lf 113258757996598) (lf 7674728341350577111096) (lf 270353)) (node (lf 14161584323) (lf 918833285130797108) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 1022407285701640218) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178765) (lf 8191291195521168441358) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1646737) (lf 3342673) (lf 8191183113528157863958) (lf 1646737)) (node (lf 11745452171) (lf 1135020364117164037) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082829) (lf 1144040757645852726) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 124807858864198) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940559) (lf 3408255) (lf 140747823874074) (lf 14026940559)) (node (lf 3288702993) (lf 1144052852743716988) (lf 3288702993) (lf 3288702993)) (node (lf 6107586627) (lf 1035941170838683726) (lf 6107586627) (lf 6107586627)) (node (lf 8389599349) (lf 6493974566855176880140) (lf 8389599349) (lf 8389599349))) (node (node (lf 14564139161) (lf 1035923580733145134) (lf 1153035864822644772) (lf 14564139161)) (node (lf 1116994424494424216) (lf 9150611975841031946284) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 52232909938767) (lf 1022407284896333838) (lf 52232909938767) (lf 52232909938767)) (node (lf 1153060609606975724) (lf 7969687072256372719630) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88255274414891845003001860) (lf 138547525812278) (lf 1153043562746331192) (lf 88255274414891845003001860)) (node (lf 15369609413) (lf 9371783757939645825076) (lf 15369609413) (lf 15369609413)) (node (lf 9076843046387410583718) (lf 124807321747488) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211543) (lf 1153003977911222292) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 286727) (lf 3178789) (lf 8191075026037589147668) (lf 286727)) (node (lf 99517413531813) (lf 918836587491065914) (lf 999906882033008708) (lf 99517413531813)) (node (lf 56630151012419) (lf 9150503893848021368884) (lf 56630151012419) (lf 56630151012419)) (node (lf 66527500754985) (lf 124805307924512) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1138699) (lf 3211609) (lf 972880883672088598) (lf 1138699)) (node (lf 26941055082509) (lf 1144027564110495822) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 918836584336949306) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 17181728958) (lf 7449731119) (lf 7449731119))) (node (node (lf 14027071633) (lf 94566925828103) (lf 6789149504627947126816) (lf 14027071633)) (node (lf 11879702697) (lf 6862972516317008347180) (lf 11879702697) (lf 11879702697)) (node (lf 14698569923) (lf 9150566958536455831630) (lf 14698569923) (lf 14698569923)) (node (lf 7852564533) (lf 720652912367501324) (lf 7852564533) (lf 7852564533))) (node (node (lf 3959644171) (lf 1135002772535476270) (lf 8191147093527231856678) (lf 3959644171)) (node (lf 1414197357163462682) (lf 9298276000423524368428) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 8523604059) (lf 104463134908430) (lf 8523604059) (lf 8523604059)) (node (lf 2089087) (lf 846764700405596174) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597579) (lf 3211569) (lf 882786896999645204) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 1116994971229945914) (lf 122058542137436) (lf 88859811120685952419553286)) (node (lf 5436416069) (lf 9150611980239078457396) (lf 5436416069) (lf 5436416069)) (node (lf 9150634525732254580904) (lf 124807187578918) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 936831192039817238) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 1026940568519524357) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300615) (lf 1035930175722405946) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040730801) (lf 124808529150032) (lf 16040730801) (lf 16040730801))) (node (node (lf 7748434236364146507923) (lf 837764097751072812) (lf 936852087324147744) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 9371756731943835041836) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 1144040757645852758) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800631) (lf 7969822179145682452492) (lf 8523800631) (lf 8523800631))) (node (node (lf 12684845197) (lf 981883683739484212) (lf 828759094633889840) (lf 12684845197)) (node (lf 12685107381) (lf 8043618181331607306286) (lf 12685107381) (lf 12685107381)) (node (lf 17248755921) (lf 124807187431444) (lf 17248755921) (lf 17248755921)) (node (lf 9408965512754617893054) (lf 1153018271159943182) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 188423) (lf 3440955) (lf 6789122477532624715798) (lf 188423)) (node (lf 3825541157) (lf 1026932871938015237) (lf 1153043563685855302) (lf 3825541157)) (node (lf 1663051) (lf 1135009369000722486) (lf 1663051) (lf 1663051)) (node (lf 1941675) (lf 1044959919931719728) (lf 1941675) (lf 1941675))) (node (node (lf 1171471) (lf 3457387) (lf 720660608948895770) (lf 1171471)) (node (lf 11142328842871013457934) (lf 1035953267681312868) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8781587041621250719886) (lf 9298276008120105762874) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1153051262549885104) (lf 5460875833932270125068) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 5838675991) (lf 1035922479140667397) (lf 8191291205416773091360) (lf 5838675991)) (node (lf 103915996881045) (lf 9150422824656682041388) (lf 103915996881045) (lf 103915996881045)) (node (lf 2040025) (lf 9372081021903331885156) (lf 2040025) (lf 2040025)) (node (lf 141303956299961) (lf 140746884349964) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 6375612431) (lf 1144013269854748677) (lf 104466222612536) (lf 6375612431)) (node (lf 3825606689) (lf 1135002771931185198) (lf 3825606689) (lf 3825606689)) (node (lf 1859747) (lf 1022424877619511318) (lf 1859747) (lf 1859747)) (node (lf 3449251) (lf 104463134851086) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760605869320014184452) (lf 3227975) (lf 6789194535126662774806) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 113258623844430) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 138546787303478) (lf 1679437) (lf 1679437)) (node (lf 1941733) (lf 140752723574840) (lf 1941733) (lf 1941733))) (node (node (lf 3288473615) (lf 3187075) (lf 936853186433122330) (lf 3288473615)) (node (lf 7010555477762724118670) (lf 1144040757645852677) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432137) (lf 8412697194487219961932) (lf 14027432137) (lf 14027432137)) (node (lf 2007219) (lf 855766401967898636) (lf 2007219) (lf 2007219))) (node (node (lf 3825475609) (lf 918829990421299246) (lf 7231952429390097743908) (lf 3825475609)) (node (lf 3825655849) (lf 1026915279752052780) (lf 3825655849) (lf 3825655849)) (node (lf 120410684874907) (lf 1022425976460066828) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007675) (lf 7969669057857863204878) (lf 1007675) (lf 1007675))) (node (node (lf 11208532131) (lf 119855827861558) (lf 8191246182614638837816) (lf 11208532131)) (node (lf 1613893) (lf 1116991671687888948) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 138001461231642) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326221) (lf 1153040261392826382) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548875) (lf 3227943) (lf 855785094202720276) (lf 548875)) (node (lf 6641602578041397330052) (lf 102263507566650) (lf 140751448539216) (lf 6641602578041397330052)) (node (lf 98531217785703672605851654) (lf 8486430114392524308532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 1022408385884373028) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5033271307) (lf 3342681) (lf 936853186164686870) (lf 5033271307)) (node (lf 11068532859376786292748) (lf 125353251864662) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1062963875027697804) (lf 9150503897146556252218) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1958063) (lf 1022439174357893188) (lf 1958063) (lf 1958063))) (node (node (lf 1543675923) (lf 112159246352389) (lf 846773497706709024) (lf 1543675923)) (node (lf 797232803100295312) (lf 9150368781461153497132) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16443449541) (lf 9298276019115222040654) (lf 16443449541) (lf 16443449541)) (node (lf 16980549861) (lf 7674584201973245181964) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111123) (lf 1144009971924451374) (lf 8191183122324250886182) (lf 14698111123)) (node (lf 105016045559987) (lf 6862999539014284247086) (lf 105016045559987) (lf 105016045559987)) (node (lf 8523604047) (lf 1022431474152505358) (lf 8523604047) (lf 8523604047)) (node (lf 1720444884832075870) (lf 7674566188674247294990) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 999880487445692436) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 1144016568860000314) (lf 7674737355146901635140) (lf 127005338427555)) (node (lf 7047094345) (lf 9298194940028278063156) (lf 7047094345) (lf 7047094345)) (node (lf 893003) (lf 1022435873809694758) (lf 893003) (lf 893003))) (node (node (lf 9887797105876965343236) (lf 3424613) (lf 8191327228716233981974) (lf 9887797105876965343236)) (node (lf 130304812884109) (lf 1035947770123173978) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967751) (lf 8412697184591615311930) (lf 131405666967751) (lf 131405666967751)) (node (lf 17248919761) (lf 1022439175700070488) (lf 17248919761) (lf 17248919761))) (node (node (lf 1243022085866012676) (lf 918828891043889196) (lf 891817190561988640) (lf 1243022085866012676)) (node (lf 1482805) (lf 94563771793452) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 8486529214475047567450) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114800375) (lf 140750105968652) (lf 17114800375) (lf 17114800375))) (node (node (lf 12684796045) (lf 1026919680147488820) (lf 999902483181191216) (lf 12684796045)) (node (lf 16980091067) (lf 9297996778346138517550) (lf 16980091067) (lf 16980091067)) (node (lf 140752388292816) (lf 1022435872601735188) (lf 140752388292816) (lf 140752388292816)) (node (lf 17249067257) (lf 7674674275065304383502) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1237127) (lf 3350935) (lf 7305631311597431685142) (lf 1237127)) (node (lf 7046897705) (lf 1035940071326973957) (lf 140751447752784) (lf 7046897705)) (node (lf 6107521091) (lf 1026932871938015286) (lf 6107521091) (lf 6107521091)) (node (lf 1859787) (lf 103366441852984) (lf 1859787) (lf 1859787))) (node (node (lf 81605370723237347941498886) (lf 3482023) (lf 1153012774407028762) (lf 81605370723237347941498886)) (node (lf 105015240155307) (lf 1117018060974129252) (lf 105015240155307) (lf 105015240155307)) (node (lf 1712209) (lf 8043708269816829296716) (lf 1712209) (lf 1712209)) (node (lf 958515) (lf 855762003921321996) (lf 958515) (lf 958515))) (node (node (lf 83573018345606) (lf 1116987274514333740) (lf 1153040262600785952) (lf 83573018345606)) (node (lf 9002839869819446395028) (lf 918828887755554860) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711884953) (lf 9372081032898448162936) (lf 16711884953) (lf 16711884953)) (node (lf 141303956185273) (lf 855765302590472206) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6375530511) (lf 102258474139653) (lf 140750106329144) (lf 6375530511)) (node (lf 21475229728) (lf 9371927869829187059758) (lf 21475229728) (lf 21475229728)) (node (lf 107598678076773038304280612) (lf 124804636835862) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3383707) (lf 882783598464761870) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646727) (lf 3457357) (lf 1153018271696814102) (lf 1646727)) (node (lf 3959775267) (lf 1026933973664432206) (lf 3959775267) (lf 3959775267)) (node (lf 44535388872717) (lf 1135026961187029046) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484325) (lf 124808529936464) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957261) (lf 3416479) (lf 140750240301082) (lf 5435957261)) (node (lf 8781505959783715618958) (lf 1135043454465704056) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432081) (lf 8486529206778466173004) (lf 14027432081) (lf 14027432081)) (node (lf 2056403) (lf 7969669056758351577100) (lf 2056403) (lf 2056403))) (node (node (lf 12416393367) (lf 95666437799982) (lf 7674728330355460833316) (lf 12416393367)) (node (lf 8120639541) (lf 1144008871808516140) (lf 8120639541) (lf 8120639541)) (node (lf 1126020317460381850) (lf 1044959917515800588) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056379) (lf 1153003977508569102) (lf 2056379) (lf 2056379))) (node (node (lf 12013854883) (lf 126452763508790) (lf 1153035866164822072) (lf 12013854883)) (node (lf 11953940561512800755716) (lf 7600896326860307644468) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 131407277777095) (lf 1022435873004388378) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178773) (lf 1153043559927758862) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 104466222317588) (lf 1204357)) (node (lf 8412526040113757855876) (lf 981886982274367546) (lf 140753059151976) (lf 8412526040113757855876)) (node (lf 1035937878814244998) (lf 981883680853770292) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257833) (lf 1022425978070679588) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403029131) (lf 3473755) (lf 140750240268310) (lf 10403029131)) (node (lf 97318390292621) (lf 136348368306262) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523139599) (lf 8043708259921224646714) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718415) (lf 1022435875957178438) (lf 17114718415) (lf 17114718415))) (node (node (lf 82814444134824463330082835) (lf 126452897726469) (lf 846777895753285664) (lf 82814444134824463330082835)) (node (lf 3557187619) (lf 7527082324569524437036) (lf 3557187619) (lf 3557187619)) (node (lf 134154915823812) (lf 1117012562409111638) (lf 134154915823812) (lf 134154915823812)) (node (lf 2007221) (lf 846773496364531724) (lf 2007221) (lf 2007221))) (node (node (lf 120409073868947) (lf 918833285130780677) (lf 140750106181670) (lf 120409073868947)) (node (lf 105015911276699) (lf 9371756733043346669614) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699612367) (lf 140754333843470) (lf 140202699612367) (lf 140202699612367)) (node (lf 141304358756543) (lf 8560009904213916385294) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 303109) (lf 3522869) (lf 6789095455934860443670) (lf 303109)) (node (lf 1035923583082487942) (lf 927853682484691020) (lf 1153035866970128452) (lf 1035923583082487942)) (node (lf 14564270279) (lf 9372080995515052818484) (lf 14564270279) (lf 14564270279)) (node (lf 909355) (lf 140754334040102) (lf 909355) (lf 909355))) (node (node (lf 9731940491) (lf 3424615) (lf 8560289131788860375062) (lf 9731940491)) (node (lf 8707709976289488486540) (lf 1135026961187028997) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609439695047) (lf 9371927876426256826426) (lf 122609439695047) (lf 122609439695047)) (node (lf 17248886961) (lf 127558583386204) (lf 17248886961) (lf 17248886961))) (node (node (lf 1220755) (lf 94567060389932) (lf 999903581619077152) (lf 1220755)) (node (lf 11363716797751741530132) (lf 1116987273641377836) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 103367511432038389123694614) (lf 9298194960918998990938) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2039929) (lf 882782498953134092) (lf 2039929) (lf 2039929))) (node (node (lf 103364831690892) (lf 1116991671687872517) (lf 882802290162434096) (lf 103364831690892)) (node (lf 1135011022429913260) (lf 9371864819434403758126) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1153043564894748832) (lf 1022405086409916438) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 2105597) (lf 8560117990604973473806) (lf 2105597) (lf 2105597)))) (node (node (node (lf 204807) (lf 3522881) (lf 8191075027137100775446) (lf 204807)) (node (lf 15637749927) (lf 1117004866834595916) (lf 140751984623704) (lf 15637749927)) (node (lf 14698520779) (lf 981897974504865846) (lf 14698520779) (lf 14698520779)) (node (lf 9224444023323630321834) (lf 124807321944120) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 783705509597364358) (lf 3539315) (lf 855785094605373466) (lf 783705509597364358)) (node (lf 105015240155279) (lf 1144039658604183652) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396576851988690042896) (lf 9298086866831360507980) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811091) (lf 8559928838321111941132) (lf 811091) (lf 811091))) (node (node (lf 1253401) (lf 1135001673023848492) (lf 1153043561135718432) (lf 1253401)) (node (lf 11437512781245968695334) (lf 9298077842039919706156) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 51133398212635) (lf 1022401787203895308) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445854497302812360888) (lf 5682272792713718054926) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1288081172219478030) (lf 112159112134710) (lf 999903583229689912) (lf 1288081172219478030)) (node (lf 97322144410151951708749891) (lf 9298276001523035996206) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 130307766132901) (lf 140747555495958) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260681) (lf 8191246159524894654478) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646725) (lf 3211601) (lf 7674674279463350894614) (lf 1646725)) (node (lf 11611234443) (lf 1117005965339246597) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 1135032458745249846) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484269) (lf 127558584074344) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731956877) (lf 3539325) (lf 8191291202118238208026) (lf 9731956877)) (node (lf 3288719401) (lf 1144050653250650119) (lf 3288719401) (lf 3288719401)) (node (lf 6107619411) (lf 9372081008709192351820) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 1153003977374351372) (lf 1728691) (lf 1728691))) (node (node (lf 14563877013) (lf 1026916381478387758) (lf 1153030367264423972) (lf 14563877013)) (node (lf 101716906541208) (lf 9298140892434703007788) (lf 101716906541208) (lf 101716906541208)) (node (lf 191323345494106) (lf 1022399588314824718) (lf 191323345494106) (lf 191323345494106)) (node (lf 1711436586065756252) (lf 7231817309306648477710) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 55528894341157) (lf 138546787041285) (lf 999900278654992440) (lf 55528894341157)) (node (lf 13758963909) (lf 8486340042399976734772) (lf 13758963909) (lf 13758963909)) (node (lf 9076870068535266394310) (lf 1022413883174158368) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293461) (lf 846759203250028564) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335431) (lf 3408175) (lf 103364025876500) (lf 1335431)) (node (lf 56628540137507) (lf 1035930177802911802) (lf 999913479236993104) (lf 56628540137507)) (node (lf 4899528773) (lf 8412697181293080428596) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899593) (lf 1044959919126413348) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476787339) (lf 3195229) (lf 7969885235038023893014) (lf 11476787339)) (node (lf 103915728511141) (lf 138547525812310) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232104501263) (lf 9298086856935755857978) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040927441) (lf 140750776721478) (lf 16040927441) (lf 16040927441))) (node (node (lf 12013723795) (lf 783720902088310828) (lf 828750298540867616) (lf 12013723795)) (node (lf 3959840803) (lf 8412526040109193527340) (lf 3959840803) (lf 3959840803)) (node (lf 134154513055892) (lf 1135032458745249878) (lf 134154513055892) (lf 134154513055892)) (node (lf 8121147479) (lf 855785093665849356) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805797005) (lf 98961818288133) (lf 8191291208715307974694) (lf 10805797005)) (node (lf 9224227824150619963546) (lf 1135002771930923054) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14967054497) (lf 1022407285298987028) (lf 14967054497) (lf 14967054497)) (node (lf 9445881521099734106334) (lf 7969741115451901263886) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1351813) (lf 3473719) (lf 7674539171474529533974) (lf 1351813)) (node (lf 3288670247) (lf 112159246434380) (lf 1153035867104346182) (lf 3288670247)) (node (lf 15638012101) (lf 981886979388424246) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 1022425978875985968) (lf 1958125) (lf 1958125))) (node (node (lf 11611021453) (lf 3260777) (lf 855771900465643546) (lf 11611021453)) (node (lf 26941189316623) (lf 1144034161046044762) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532684431) (lf 9371972912422530613306) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153052362330144944) (lf 140752723886174) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 12147957909) (lf 981879285827190828) (lf 891800693324169248) (lf 12147957909)) (node (lf 103916265447603) (lf 837764094462738476) (lf 103916265447603) (lf 103916265447603)) (node (lf 1549287205854838808) (lf 9150621013826612281444) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 13872496543863466033208) (lf 1153030365653811212) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214813711) (lf 1135006070465789957) (lf 1153040263674527792) (lf 2214813711)) (node (lf 17047216314) (lf 981880382318886958) (lf 17047216314) (lf 17047216314)) (node (lf 811075) (lf 828744801452490774) (lf 811075) (lf 811075)) (node (lf 3252619) (lf 999902480899489806) (lf 3252619) (lf 3252619)))) (node (node (node (lf 598021) (lf 3195205) (lf 8191093041535610290198) (lf 598021)) (node (lf 12416589993) (lf 1144026463994478597) (lf 1153049062854688862) (lf 12416589993)) (node (lf 13893197963) (lf 119852807929910) (lf 13893197963) (lf 13893197963)) (node (lf 7315693613) (lf 1022435875017654328) (lf 7315693613) (lf 7315693613))) (node (node (lf 927837190347636870) (lf 3424633) (lf 8560117997202043240474) (lf 927837190347636870)) (node (lf 105015105904783) (lf 1117019160485757030) (lf 105015105904783) (lf 105015105904783)) (node (lf 1513254010118275088) (lf 1035940071327055948) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2023669) (lf 7231790286609372577804) (lf 2023669) (lf 2023669))) (node (node (lf 5972893719) (lf 810743599364210734) (lf 6789194542823244169252) (lf 5972893719)) (node (lf 11437512780695877238806) (lf 9150512896649229615148) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584816600607743361050) (lf 1022413881831981068) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9445854496202495295672) (lf 855766402102116366) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319065) (lf 8926183478) (lf 882806688208945208) (lf 1319065)) (node (lf 13624729795) (lf 927840484519755828) (lf 13624729795) (lf 13624729795)) (node (lf 8707908163813707907236) (lf 1022408385213284378) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195149) (lf 8560226076996030562318) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384601) (lf 3359063) (lf 1153022669743390742) (lf 1384601)) (node (lf 12550758563) (lf 1135020364721520718) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 1135043453861691446) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927759) (lf 124808529952848) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715085) (lf 3441023) (lf 1153043560733065242) (lf 10805715085)) (node (lf 11215841098488869093392) (lf 1144052852273938439) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107586579) (lf 1117005965339312206) (lf 6107586579) (lf 6107586579)) (node (lf 8121131109) (lf 846764700271378444) (lf 8121131109) (lf 8121131109))) (node (node (lf 7969822190145161576596) (lf 1035923580867362862) (lf 999889283538714660) (lf 7969822190145161576596)) (node (lf 136351858360472) (lf 9298185928430976794668) (lf 136351858360472) (lf 136351858360472)) (node (lf 69825364451415) (lf 1022408384407977998) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445872513900345131196) (lf 693632414114856974) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 95119098552483) (lf 139646432886789) (lf 1153049060304551992) (lf 95119098552483)) (node (lf 8412634141899923931268) (lf 7600977391653600460852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 1022424878290599968) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277079) (lf 1153006176934510612) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p36749 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23bc429537b8d1a44129bcc7270f194b3e3b088f911fa1f3c3e288eb11264b3a9bbc11d02a94dd62818505005d4dc6130830ea6df30649b89373184211749b753738b0230629b8cc1926e2160461053718af606543b7856ca6df162c608536d832a30829b5c68526d31d8c393878aa6cf238447f536588be116c01753638ec61dcc9b0d32f26bf1d8c391867d0f1517b62de85eca6bb114c99e535ba65e1de29abc7a90f414d561dc87a0a66f095c12885dca643170c2e38232a62b49f43c452ed8dae18f2461c7cf118618f2412c63d058a2314477881e904718f447588fb11850eb6610876f045626f41d6932110462c8c13a93150cda4bb41a986570566170c2e383050465208e3b7822b1046209461986690cae1b8c99b48238b061a0c41148998f96226299cc54901094c862c1868307562c8c990882384ce09ec5c9821910464d12990c825075e30ca412c76f045626f44dc935926aa301c3358657268e13ac05d848e875b30842c1844d0d0612543b182190c8a193c32a9357004a00b40f381ef264211943c488f911fa23fc3e787c50f8e23ac44988b7267230cc94983ab16460eb43318b930eea08bc3658825185a18042f552938ede0e840c085610d9a4c6c9498b22a6af19143b79357180e4d6461987858e221e129acc6610ae64a9a9abc655137a26e49a6935716464d54619832b0caa1dbc0c683af07414d563319354a6af0cac3b783ab031a0e829aac32b0b061a0c3b18219031a04dc282812702861e3c5f388f911fe1c9c3e787c711d620f43ba86cf06bd4a9e2c1876326aa1dcc47587cf112223e495353558b06113434187630d921b343c492bd0ab14d4e4778892a6a3118c9a7c461005d4d3622c8455005d4af695e8892a69702941f18125005d4cae99588fea6931b4c3c453478b8a171c017533f8cea19c4619933f184d4d169908788a6871c942c48788a68323cc437c8cf10dd4cfe3818774a67b19e4882533b8b22132299cc711266f1dbc3c2c3af0f094cd647e87c5112623e43e788eb0ae61dcc3668558a6671d8c3c55331832a301c2b98c20a65b09ec17653158b8219cc882422b8c7e4c54128822b1866094c326932d0cc619845918c0701860ad2997d30d11f14cb631f8649262a095c128822b186620943458c3526421d8433d878b263b23e4989c7cf11d61dd2412c6fb0e06177461347cd8f9a2092422c69b18210eb63b1931c84574ca411589bd057a1a2411c422ba6261a2c61a8763262a08a45c98be7045630b4395867b0c9a18fc10c884517f20eb498e8b22875b0eb497648458ec61e4447e87c5108a09b498c48218bd62084995c8e1116d4ca63478b9286f70dec31e5327881617b2992c8b9119e220a991c68d18214c863938be6a63b09a498e531f8c7a225c46788c6a63b1e44411c9010f92208c17a82c4a637030c15c5315a62a1a24616531986360e1298bc171029d4c562f289bd0d1e08da989c68d18221a2c61a858918311e263b18788a6231c443be486b912223ec435511182fa0e02835c0df01ba027407c80fb222241ac0de90d0a61f2244986c8fb11d54c2e3b18791260e0b22984c8cf10454c1e41188cf12014c1606f80dd004601e40a853038f9224043c75301919a1f5a97fc3d908290d4e01f825103ce084a1a4c3490dce0d4a97ec05104a60b4c11847478e8e0dfa97dc32307354be62d285a30d854bde01e817501094bd62e185f30cad4bce0f38210a5e31c5c1a652ef80a60f7c2298412a5db094c12882b2a5d738042108e02896f12dc1ef8412a21710cc21a8488a20b1dbc13a86568003003c00083e8a207440c885823d2209440e121824922054b8602892e0a5d3014412a8084a5cf159432b52e584e219e4971c4570cad4b8611a802d082d4b7e029843901094b762e1876b0e661be296dc19d03420d4296cc25100a2079c11a52d780a2094c11b52d58b6616bc0ef81e109cf139c04252d38ec24b442ae838711221b3c3e788eb0ef54b463b0884310961f3c3e588eb11324b3e2ad855d0d9a18bc3bd455f8db6157a966c7630e4e1e42965c44301094b2647587cf108623441c286390db94b1e31586310dba0e14962c8d511c2211a961c5470b654b06280929b8eda164494d52bf91f6210a95ec7c511f9498e9318570a50f16ec383865f250d4aee1b183cca5730c8c1a852b78ed21e1295ac769076a1e12959c5c10bb54ac60f982f305154abe179828ea55b14042b552ab8eda115c2b752a9828206d2953c7630d0611343c486d30ab14a9648283cf10af1f3442b52a3887a1d521c6c18b07194a860a581d0a53f19dc3c2529d8ef218c41c2529b88ba15a294cc20d252f17041fe85e2a52b1c14949c6630ee94a463b19290a5171d8c94587cf11d64a1442287c511fa4a463c6878f0d9218a43ba5285870e1b3c942528f91fa4a364778844a5171d8c42188f9070e1b543c65289862a0e12943c1f70ba54a161c486310ee94a0e3b1889111261f3c3e288eb11fa1dcc3148788a50309d41cf527f8ec61a14134878b24fb18f447e837b91de23121bcc37b00fe0de293dc6fd0cc21dd293cc70106de1cfa93bc76503160e2293ac2f50d0a0f2c3c5927390a249c647d88f8a4df198c3bc526d8e221e12935c7cb120549a62b786f70741499e280856ea4cb15bc931c5070a1200ba930c3df0835) (ReplayFast.packedGroup 6 0x1e1c3b1822b26de1dbc4de89b907421bd4194832b17ce4de49328c21266a301c9a686570d3616623c2c76f0cd21e1240bc447089a211432b477384be0e0236bc76326de1a1487b86d70d0a1d8c40b88c511da0ebc1d58c33164609a433182f526b60a3c3ba80a90d961c0c31e8c27088e11ac603933f07fa124236bc77326da1a143b1876f0dae30cc75e87c5118a4e2275ec6850ec64dbc75e478f89c6131a36bc6d70ee60604342936f0ec64b3c3c746d78d0a1d8c9b786d70cb24a4c6198573180e19c46138703263a1e3a949c6d70d0a1d8c9b79351118a43de3e28ebd91fa1e3a36bc76f0dae49b461946d7a6de1dcc2b98c0721ee26e44de818d03224d1c75e81810d0a1d8c3b7878f11f223f43e787c5115623ac44988c50dae030c59182690cc64a4c223844d2646195a949d2ed0ac11b5e2b98c0726de26f44dc848f0926111c9a683e707fa15841948c270d9a1b5c949865b03e6174a87bc6850ec64efc98188729d7b1dcc11589bd1372191c32a827f05023af46198573180e4dd40c6802f07e2124424481a30b36146275ec64721ed1dce3b993b718651dce3b992d518421a1415e87870ec608ac9b7876f0ae6301c3c788f912021f3c3e4885111d621cc9df939d277a076475e93c185ea0f3a9dec7870ec606d49de8659267d4e769b7868525aa30843b98573180e1d8c3c789010f9221cc9df88f90f9e08ac4de89b90b4a19ac0db81b5273a030c05d813716464d1c14953bf899e1384608844d019a128a9dec5b90a2216649ddc45309114ee621f80848ee74b546108685057a1e1c3b1936f0ede1e3c47c87cf11d64edc6199335180e1dcc75ecb2304ea0f0c1cf47738ec6198c953877318221c0c2298ebd184d4ede9b786850ec61e3c47e87c5118a4b54610876f271349b49a8c6590cea19dc3378c071646309c22582690b7618f29a2c7790cc2301c994c45724cd4b564de89b924cb1dbc2aa83a124d20ca419593508f970ebc3e54ebd8ce20ff427184888f971dbc33a926c8aaf4c0403345558ede195413f828124c90eb63b1938e84570eb4325863f271230cc94f8c2102a24dbc4de925b0ae6301c1158c350d321a5c5c98c110aaa033405d8fef091e13b406e422ba6de0eb433d934526de054490a88fd0f8a231494f8c2126de054492d822b21fe155c9c48c331d7a0eb433d876507562c8c331863d04d24ca2115d36f02a20eb40c88555045630d22aac9bd0d321a5c5c98c1101be03347f7422ba6de05440c68181075a08ac8d2867b268a240c3e5880317ce26f42aa835506f247f22aad0b903a2053c0ec85490b650eb60a8936f27760eb41c99214875b4dbc94f8c2102a2496c87f8555242a4dbc94f8c210eca4edc61a93b917ce4de447f87c7110223e43e788eb02a20de48fe8727271230cc92d8573180e3afc13d876f137a26e41d58b230cc61dd499f86fb0e06195c613845307fa30442f185db075a09748d292d506aa14e429a8c18a7734ee49ddc15126de48aa9dcc3c3276f05449b7876f0f3e4ed460c8b93137a1ccc6168be70296088485c91a502aa00a411c53b58ede0ee43d253b38f9e20529d8c66b0d794ebe376839aa7130ebc9c448c7918e18f29d6c68b0f3d4e260a89388a53f065494f53ab8816491a9d4c7610e4a1e329a7c76f0dee0ca4195934f0ae14e8e3b7856b0dee0e8a0a8c151184206540a8929f18414ab63e288eca53f1dbc95641518f6230d40a881810eca4dbc3b793a304ea0eac1d086e706520cac5f39379253e26f44dc8c33266a301c061934d0cda4e9e275848ea66b1d94225866126694e8e3db8b232746301c332844b0eca4dbc6198573274b1de447587cf11224e169c28558a7471d940a881810f6230d459193130cd64e8a989d36f0ede17042e186510dea309c61683a10cbe1c8c33e83af0f1230cc47c870326254e8e9d18b22a6b7198c9ad938ea7471edc61986630f6230d49d08765137a26e4275938f11f21f3c47582930eea0bcc9ce87031726309c34783fd0d82124c30e861b018202142a481df0b614e863b7867b0d061a146088b9308a64e4613d86568527198c40a88eb0eea1bec3818c2707fa124c2f180a903e60a4a0a8c15126cf1ec461a415182a21e1c9c8415182a21d949b787b7186615cc60383ab09d619ac591866318321c9427b878d0eca23e447e87cf0f8a23ac44987750ac21c0c2238c2721c70ff424447bfa6ce22020a8d3970f7e1ec49c881d926de26f42b98c0709d616c42a48c1921c606340a8908902962f9a3dfc7b10f7d4e7e37386f70a354e6633c93988f7f1efc9cbc7b718654e562b0938589ee306287dc5390a3543de3b7926c8f7f30d49ca876526de26f44dc8573180e1efc0c8818d268e4e1433587650aa24dbc3b782f3273a2e4c13d868f0cae114c6089383075a240c17587cb018e4e5a3dfd36f272a15cc60384eb137626dc86490f70b5643ec216939f01ea137c43c83790f7e43743ea824b02d6019a9cfd36f0eca4e169529384a73b0bcc17a8b23273709d41d5939981860ada9cbc80303a54e563d89390a72723ec4485391a6de1edc61992cf0eca30d49a488910f9e23ac9c786290ef14d263b2855d0ab618d49a4538fa6de1e3a9c6c7630f1d4e2e1d793898ede4e1e3888780a70b4de45f353838d061e3a9c0c68b0f494dfe1e7937d91da)) (q (ReplayFast.packedGroup 6 0x1d843ba54198b865062a18c72f27d150be30082f30d7d50b6397884c906b20d440cc8cf103150ae01e80412853151c28c5427807601042758492a84b20f44785423807a00fc70acda71c2a0cc472854218d1a1394265541fa4e60f32a0ec03d007606caa0dc26d21ed1dde3b08776a51309b494454198c261cc49f34295852a195aa0bc68d09ca1b0aa0ac61328271a2435f530d89ee15fc2ad48f98eea4c3447c4873919e21caa08c57f0f11503e47b940d90ae0f2aa05c76126c21dd2a04c3150669501e3a98518a80b4b3c9fb53d7807600fc9eb54038dee147aa00c03d007e4ffe19183a706a14ff601e80410a314fee13590f6a7f300ec01f830504e20ad29efc2f527bd4fde189836306ad4fd632686c2a7e74c2442452c5a58a1b72410c6810e56088441082c8903b23ec40e53f1847a38ca9f7c2d105ae0e8a9e2c067278a02d29f6c3ab14514f5e13a93d6a7d701c403a830ea7d31a2c3d053e78d1217e29f2d1ff22d6172c8f053e3a57e21429f0c68d09ca1af29efc26905894f76280851ea7b7151c3aa53d98b821c2c30c85daa7af0eac15c48b1919e22c29eac5470a394f4e33e85e88fab23643ea8066a6db4db403353c38e06196c2dd834f03e64f0c2e753d1915e238447853cf85a608ca9e6cec51d461d623fdc8e70ff5153e2a780849d4705e475148d391de234c36e47d78fae019a9e5c8870fe323a43f853c98852150a9e3c067015a4f163ef87d2a78722bc47088f10ee94efe298849f14d14ef62798084a76f0d6447f883d91c220f29d7c70711ab238446a86dc906323bc418488991b222223f4c8e70fd14e961df82e8a67f4e9499f8d18a74b15fc2c48d08a64b1ca429993250bd14e8643b87df91d21f7a762c17b1d4704140424e379d8a38dc2f38ea2a73b041c0425395817e0ada9c7caab155202129c5c57f0b0633ea370c6ef0dc2146a3ebc7d7025623343fa53898a864c06033930111154db69b687d4a70b10b40b4854309be4dbe444936d91b221e29b1c30d01094d6e744876b0ede0efa9aacad715b202129a8c0fd01094d2693983caa68b05f4042533f8b063402998c26b07114c9e18293118d1e0bb2936c15d02d614d23e2c76924d914861c487c50ac1146628c86e50a414b561f083d90a2d4a061d592809d7b068489a489186560ca49a6484d8ed61a649aa47c5909a216444d46438ed61ccc34887a085271d9c9bc422b8ed24c420a8c1511d7a2fe4115938b186508ae3e28c210eca3af45fc8293186a08ac3358643180e23ac96a844b11f622443e28c210eca3af45fc936f27094c8e9d787a09103238444047c59d7a1f145fc531d8a0215a275ecebd0cd230ca98cc59518214c4e4548874a60705f412f810901094bb642c884ca5ab15cc2c98c209d7b3af43368b22a59f20fc45cc8cf1171190e32c86450c8619ac3338c07184e1c0c3bd8573184214042c985689d7b3af447d88eb0ece19643ba87030cce309a75ec84304d643dc5f347cf85ea0b1a0a8c151186a0a4c5fc92cf184219ac3368669180e2c8c619826b0ae63af43e788ea91f323e4421878b8ec61e2c36a8384a59f140432286430ad215ec2b7818102a230d41498bf90cd24a2c619415182a230842c981511842140432286430ad1211695f88ea82a305445fc88450f5630cc75e926791d6157e47d88431122157a87bc7672631157e3b3818b24ee0e1c31d855e9d7b1d9c32c8778908b05445fc87670cb21eac6198573180e19e499f8b2311d609ac3e7c8fb108649da0a8c6590c8e190c0a8936f0f9e1f143cb8c3318421d844228573180e19c42ca8c27183230442dd870309ee113499f88f111d6238447d88d5112215840c083a306222f9c39686dc908b1f3c61987610f8a30849b78659108a304422693a4908b16540a8481788163a823e7c293186a1eac9c547c7a68e195a3e2c293186a164c11546d78b7a4c9a149c29311261f1447e86d685270a4c36bc78518664dbc9d48c1885271b5c60387c7052619143c28c3326de1dbc99a926718411f1e3c28c3326de06043e390f68f931c8c33e87888f8f1e1461993310daf19ac14943ad81f60362149c7851866211475e8293075a17042e18c27185a1c0c32d9362875b1d8c4228ebd05260eb4610936f0ede1b5c5c9827b102e156436986cd0f0a30cc3bb88eb0f9e23e43c643ad8f0a30cc36b8b9304f61d8c3b787c9075a23e43e788eb26890a4e3b7829318421f1c45bc64f0de615ba3e3c29318421e1461986d7172609ec3b787c9075a23e43e787c70cc2301c34792e28f9319ec341865708ba30423e3c29318421e14619876326de1dbc42888eb0eea1b2436586cd0d9e1bec3818c270a0215bc223864b08ba118460886830f1223fc48087c70f9220f444088b710e6306460892cf185a102c94984a10a6e129430084cf03861b0417983cea59f30644de86110bb60fec20985fb17ce08640a5835ea527102c2f442938f0a30cc36b8b9304f61d8c3b789bd137215cc60383ab1646198c98993a1271e23e43e788eb0eea1bec3818c2707fa178c2ed825d041e00940f3868f09d6195c149849308a60bcc06080d905d543de9b692cf269121164228ebd83021b5c5c9827b0ec64dbc3b789bd137206340ca819118424d1c40b939491db1b9c1948517118b0fc401748458f0a30cc36b8b9304f6) (q (ReplayFast.packedGroup 6 0x525e37f86030e79525613a83a0a9270e9c1d0549184be0ddaa47c44d09ee22d445d9353262622142b084a5039214daa46c2430fa9522e13d839aa8bf517c2ae5489862a0e1aa43c09d01bd4a8e95191c2a90b08341a554838c9615a2a40d0970a5a4892a3fc24f048221d2a3ec50107fa145aa3dc02701ad51e638992b2a8ef138422990e38ce2438aa3ac09d075951ce04e80d8a8e3138422984c2a8df1cbc3cf546d88ae15a2a35c45d263951a634c87a4a8cf19843bd53798ce24de2a32c66f0455518e37e94618cc215cc9f7945fa61e1deaa2bc0fd01b9513e33a877ca7df13dc9e9c573279f112c2ac53c58d2e16543cf53c3889a15629c2c11d029d4de638983fd25654d5e0e19142a6631a5c3cf532581f60372991c5470b714c6e13488a6898b192c262530da3fa1ce492c530b87b2105a982c7bb0f854b1e1e1922a91db0cac476529d80664f12949c761278514863b38520a5131d8494e5285809a515a93ac303289d49be2de9324a4d31a1498552638eda498a316c62d258d3a8e3b0928491f71d8c93a45db8b82176a410c5bd104123be079938491d31ca494948e78ed64c8a470c76f24d10e363b3838c90eb16f443a48df8ede4fba46cc7672511235e2de93d291a301449e748cf84be3a8a466c7632619232e3b3933091931d8493748c782de0dda460c04f260922fe33c931a91671dac9ab48af8ec64de21c4c767071117362dd85cc8bd316f42f441fb806e07ea0fec03703f907e601b81f887d700e41f543e980720fa21f6c03907d902c601980b0816700cc05940ad806602b2057c033015d02d601980b4829b011c0a6412d806a04b2067c045019d08960248224844701241114131806a04c21f7c03907dd089e0248226825f00d4097412b806a04aa207c04b081d1036025840c8823012c208478d8ec61e322f5c5bd0bd522b647788ac8fb723ec3ed48a991f622ca43fc8fb10fd20e647d8838900323ec40047c1919a1f02431c8cd10c5202646688088fc723343f1487b919a22fa415c8cd1055219e466887a8f7b23643de486191b22182407c8d9101d1fce46c87f290b32364433484190b2210241bc859106d206e42c881a900b216440241179152045a442c8a91109200e4548802914f233c46343d791c20f5a452c8e111bd20ce4708832913f2384457484f909e2292432c84f10c9223e427888e90fb213c43e4869909e21a242fc8a7118120b6453882c9023229c408480b914e202a42dc8e9113d2036474885e8f77239c3dd47ed91ce203236ec8d70db91f6e46886dc8c7b232c31e47d9919218f21ebc85b07ad045e3f6811680cf1f6c03347d38fb2019a3e8c7d300cd1f0e3e8806680271f0c00947c18f82004a3dec7bd002551762c3818b070e1b6c3b183890c761b5431b878928b723f4449c8ef112615829c1c76327050e163b38384870f1d9c1c3438b8ece0e2a3bdc7610ef51de63b08778a4f71d8493d455d8eca15722b0c7650ac115663b285588ab71d942ad45cf8b76173a2e8c5bb0ba1174e2dd85d2a89b014ca2644a780a6129aa24c04d28914c5e0279316a8631daca1853e98ed64fa21d6c04d07594f9e2e193e6a873138ca1c54378cd650da9cdc6792735509e3359426a5031dbc940532784e24c9a9c0c76b27014eb63b593aca76b1a649da53878ed24e1a99bc5c1266d4bfe02992fea6ef013c9bb53438d064d0a97dc76f25f512de02984b6a5e70944979423180a208c2119c051046508d602882348473014411c441780a6105a20dc0530835105602984148827014c209441980a61062930c05324c11e8e3b587a28f431dac3d047a58ed61e923cfc76b0f3d1e9e3b587a6846f014411b4211807e08422b6c76d0ad915ae3b6856a87471dbc1d145718eda15c22b4c76d0ad115be3b6856ea63b1db498e47818ed21e020f8c5c703e10f962e283e481b7013406d40df809a037a2ffc5c30bfd0556027815482a7013c0a940dd809a037206bc04d01ad036602680d8818b00ec062414f809e053a2eec5c10bb917862e085e08bfb170c2fe45fb8b8617ea2fcc5c30bf117de2e185f6841f00fc1074217807e085a109c03f0425085601f821487ff01041ff439b8ede0e6a1cec76f07390e7e3b7839e87431dbc1d052958ec24a522efc5c10bbd178e2e085e28f071da43c1477f8ed21dfa3bec7690ef951460269450a87f1d84a1f53298eda4ca2897c03f225d4f6633393d8a7f319b49fc48b78eda22da990c05126411eee3dd8012a8b3151c3ae545781ae027ca2ac0a10cad029e328864f014e4d1aa29d12d239e0f1c8d8526b837606d404b80c490eb19f42f547918ec61a0c251879124d621d2a28c0fd09565122a27c27101fa040c17592d90569129e253944d87be1052a25c6e30dd21d52a24c0a101b1511e026805105d551162c7858d1a01510e38586190ea9510632f81f7051550fe3b287631a794a8e8fe83c722ad176e38592a30bb54f5613a83ab033e0ada3afc70d27a91d763ae86df0ebd50f62dc854f8a9a153aa1dc17102de1d62a1cc68d08a61322897c06d003e084a7a9d02d1ea6126c81550c19f92487c24d921aa09b44bc7c4849b22613e2e7c5904d03924302863d0c720aa07247c954378d1a138c36154358b7a1a0439582210bd54ece34288f98ec223e2421d3b3108550ce381865b0eeb) (ReplayFast.packedGroup 6 0x58fe2c9879eac7b097410b47db86261f6ab1dc6eb0a061d54b1cc43f07fd58de20593430b12240443984a0ac6b062ca4456338d9e1b2436686fb107a22041ac853506c214e43ac563186d24fec9f1d3e3079558be1358384ac5b0ff49ec562b8c024de2b14c1e70461589e131837ea9b31bdcafc94d90741589627093baa53319e494c562388ae11841ff54a5920223fc45888a50b9e1cf40f994a4ac430ff433885e3068e147ab0fc3470a31587610686730565586e2e796198e7a585e45688dcac2b050428f5613864e04d41a6561185760adc1008277005d583e2809514ac1b030c0dc560ba4e21e22b04c7050ee9581e0ca9328ac0b0ff428f55358ce654d2b01c62528560212b00c33103f11d2e0b7874b0e9257fe0a795fd8242047c37c45d58baa1f0aafdc10f0259124e31f864b0919122e2498645091557e6194827f0741219620f83d5025621941f455f78bce0892afac2032be719cc2ee486981e621e426b84952b81204e0b7825506f910462f38225082221a440945d58fda088c15e80d68903175424083feabe3191c32a848eabdf05e407c93b8abdb1aac34f8656ab6710fc33595b2abd7199c31344cb8e2a178a262c4c5099557a60258047214520b63e9882d05fd00460088222abcf10e420c55e58dbe1bac28d55e38c7e192c247486590ca1fe2af0c1652b99577e95f95dd90a20f32aedc11d262d576632286550565575e285850f0df156ce2ea83fe905303dcad9412382461be23fbc10f02551f963f9882880c3018c030806503f2202c3fb87e52bab04b400580acaba720240fd55d18ea60df2ae7d57302555736088812aab9712b420955c98fe204aa403c7ed100d571e40587f6ab8b0c9c01755c38112033aae0c09501ee03623c5c7670da2229c42489010f151b4636886d92b7f4cccaded28f070956ee12c8212ab731c5c0a0834d06a256de12d8210ab6b0c4c1b18334a77301049dc55b3812a0312ad8c453299d56be452873cab5b15fca7255ab8dfe1c6c39e88e311b622c493885cd2b5318a499955a78fb6236aad2d3d10b99568e36a838489b705d41a1838089ab135403084daab431a1413688f8ab3f10b4755559d847a4db2acdc17506a1566674b8e2f0bce3ac2acbc72326be4cac46b42c784da0b1aacac08106fd4c2e219930aab271c8c9af94972b23229447f558f85420842a74c2d701f60c3a1cec3a129d20e72ac6c72d02960754ac5c49b0a6d562611a82eaab0f05b40a9558581f20372ac1c12d0fe21ff2ac0c1c91f1155fe4198336aafb0e8c1958154aaf709242ab5579877209ec42686ed074555de37e8776aaeb0e741cf86ed0c9a1e82ab9c7e30fe955c613d83a2aadf1c6c3c6556d82961cb4ab4551987725462968c18b25a102c69d080b0aad719843bc556986c6559e1898358aacb09a4a95556384ea0eac1cd556183163a8aaafc14b06b1557632683a2aa7f1c6ca9f55559136226497689032aa9556e0fb87070b9d556618988d4aaaf18ec1c55555a71a1e3431b86d50715554e2dd88d4aaa31a149c6554f8e3a23521c6c26d0719553613882b6aa9709c4176554983ee0cd29edc72f27b51e9e34c83b90f4d551e1068350a9d70e9c19194eb2a5d55161d392faaa5f0e9ca97554382824bc2aa0c44d0d0e12929b2c3690e7d1f369b286568597033422482cb0c7b1f3431e54858e2a5212a9fc77b2a7b4cbc3c6553b8296054c85c551b8f461e94376951aaa731c5495955378e0a198c3bd4821819a2082a98c3130e0a54c2a9ac20d0bb954ce11082c4a59f0884a1a92cf06ad54c62de872b11a954be191839ca6371a1c98d52998e264a62a96c8a50e7d54ae0668687058d54a60de9090aa4f1f6c4755525889a033434384a2aa470c6c1c352d1a5a20e1aa90c17102a5547e41b86dcaa3b095411b551b8c9a0e6aa8cc69904f6239a3e3c199032e0e643e35517832a0efaa8ac7170282146aa89c51b0a32544638983feaa1f18ec2b0550d85ea0f2aa85d30f0ab954260bc837eaa0f0c8c1a655058b1e4e0aa4ac3ab292942be85781c31fc50aae1558656aa0705b40a755018fe21f42a7fc20d0ce6178aa7ec19524c953ee22b94cea9f3065495554f784d60c541c554f58d36195aa79c8a5108d53c61c983bea9df09d41cd54ed86461be2a75c3a129d309ec1e1536da6da1362a73c36f066d539638d86fd0ab1538e09e94a0a9c3196c381877aa9bf027c06f54dd84ea4beaa6dc27f29b30a049ba54d782821462a6ac2010565534e22b931ca9a31ccc348879ea99f19e4061848ea507198c3ba4559a506156431786350ef64cbc3c454cd833a146a3dfc7bf0a69532e42c8878a99349c42ac86350f11530e8f4852d20fd51f60668fca90bf115c33883fd28fa166c24445fd8bee17f431f8695266e530c118460d90be1832a63c5010a2d53169978774a987079c2ee54c1843210042ff54bf87b2104aa5ec1bd0a6923160a08325118a147aa5dc775108a0e1aa5cc0cd1f7152de0f085b8a96b06f484b5143a296450c24d8f98a967095c11854b187fe145aa57d3530ab152b61f4886500cd52ae1d783bea9531bfc2e648a99152236aa53d14f228614b482d45db8c3e176a1fcc67107f24acaa52c3610695528e04e80d6a94304640a7549fa55a2372a4ec11d293705bc0a7544f8e12513aa4cc4cf0941)))) (q (q (ReplayFast.packedGroup 6 0x4414b9ac191031a4d1ab99c2db2e6303ec942572f8dca1bac3ac4d0b886a1052681cd0b1a06161468d4d0b8b16160468542ef8cd208aa173c2ef0c9a0b9a7f1cfe30a5a3f5ab96c0cd1e9d4a862c692a0ae4b23cc45885d283a75c940e9572b81f251cab94c16d2e4f59fc9c2856ea54322bc95097259006240a925c6fd2cc149067f1924b09364902b91c6890bed5c86205860324dd1fde0ac87f6ae3f01fc0a9571d8cce1772b8dc48301891046086812a824b036406b8495057a1042091c12502455c66238929781125c62338c671252d5c6607180ae85370a6c32b440d89321032b8bc1e304455c5639c8542ae2710d42588412ae2312f4ae042bb81fa0aeab87c4ab2b815c3625980fd01b10aee25880d885630ac432382baae17166c2ce86c2ab931504ae48886ae13176431355d182fa5742b83c5f10469572e21a95caae0b05f41bf567d841e59f41095703821e0564b80c7f302555bfe077846f015d5bf607784712df7022c057440d88421032b7cc26301095bde280856eadeb186433386beade7020c1bf54318f5a50c2b78c43708255bbe23683e8addb097496f56e38fbe2034b7156eb8a0215aab74c6970f495b9e1318380adcb1fcc09856e388e60fa400780aeadc3005c00e8084adbf005400d8084adbb11cc05756db87b60ffab6cc04b07aa52b2b6bc2630c4d5b560b095cc8133026404d8656ada71f54002812aada317641ff567384a259ca3ebc0350fad5b3e01a8165085a1f5ab66c3d50bce103aa02c66d28095b2e01d80ff010902c621380e908de022405884d8895712ac25a8656ad931bf43ba56c78e4e0d8c9a49332ad8b199c9f056c3897212fc32b42db85a20b6c32b56c182222192b5fc10308fa026c06256bd82220cc4096544d887217c4a2656bb82224f2e0b2812b279614fab5cc4bb28915ade25e841283fb08f40f181fcad6b098c12d85dcad6712f4a3956b18cd61242b57c433097a52fa965c10925955ab601c84290aad5aae2968dd4ad5322b445a4e3b9c760f1c72856a7813a4d1ab4cc6512d315a960728d8ead330ae4b4e82b6a56b19dc37192b49d23179c6074e8d9d1a3a442138eaaa7e35a649f88e1e9b5f05a40b08daead4703dc04a80d6ad4300fc01d82b8ad3f03ac04580acad3b17042e395baad3703d40738d8eab370de4acd837ead3309241218e0e9d1b10bc2158e8cad2f56449af5693ad261f42b4ac0eb01e635a2aeac7d50fa21f843f895d4ad271fc40985691868a26b26bfc0451afd5a3e04a80daad1b5a34723823f1c655a3612682431c455a2e21b9300ad130afc6c9568781c6155a4d6c5c10b8e26b2b42d2bf105d5a0e6f08ddd0662366ab40c04b008e3722b3dc4450c4d59de2e085c704ba084aaebc25d056954d625995c0a80b0c3436153018b86171420b52e18e5650d411094049d5f10ec1ff4e4b8616098c35f460f807a183a722ce1f1b620cc47314acd9cc60f1c72349bb9c0e39841e38e448f871fb43e149ad84b6084a4a8cdf91be60cc46ce487b9c1a399c1e38e4a90273a6c757852d1ba11d2e18286be8c1f046c04b93468beb064c0c7802e8a271c54a9a41ef808e07bc7b7432da60214fa0f7cd971b2a012c0248fd91f464b842f885f50a2607bc3aa874b0ead07be6ca8d9700923e8c0258fd925c217d428995fd03de4c5c7f341ef83de1724b3b80491f46204c7dc8d951b2e012c7ec92e10bea144cafe85f11fe2179402d80590e72183c43d888b2d06053a0f7d67700923e8c4098fb91b2a365c0258fd925c217d428995fd0be23fc41a98f9b135a3f9cb3d873913762b3419881f71eaa3f044a8850d07561be40f7832c935b01247d18d951b2e012c7ec92e10bea144cafe93168a27012c7ec80491f464b842f88ff10bea59dc6cb8d950dce1c34389881306a63ee47cd96811fce575c2898fd3135a3d52b3ec673256559ee7f88fd31f361784b3e52e180923e8c0258fd92cf608d401492e1029d5a06389870d2cfa1ce47e989bb0a2a0cc47aa567b80963f64041807f082e00ac0a7567780923e8c0258fd92cee59ec0b7817125c23ee47f385f10e723fc2b3bc32f000a015cb3d813f2d063d54b3b8886acf75a0438b80491f46012c7ec8d971b2a59eab41c05700b605c42a18fe6ad0305040258fd9086e10cc04087170a3a59fe282814eacfb1ce42e58acc935b0cc42e589acacf7053c01595fd0bea105ab3ccfa7078e3ee2b3bc7f102594b86040807f25c159d612a8234ace7079c1075671865209fc1cd54b38bfe52cc2fb566f8bc60974959566d8ce20fcc2f1566b8cf20ae2b34c10102121232b33c0f92945599635986a70cad4d3e37b934ea4c7195413f828124c5592e27b8560aa5b22bc1b4952d11fd582eb0588daa82b5064a0a966304a6592ab31c6890c261af2a52c65b0c065292b30d4c50f111b1e0fb951e8d8b1b1c31f86c4acbf19ac27586bc91d316f4474565d8dee158c2aa83a2acb71dec98793c2acb31decb2bd49f0e7559560b78152a69f15c4231934ea8231c94a085653a55a1dd2b28c56324c9571613982772b89593e976890526654a5e3899296ac37197c1b781f72c35593612c830e904f02b417f87df104d22a639d88a90bd1592e084830eac934ccc31b8384ac8f0dbca0456458c221a2435e5643ab224ccab20c59529a1547eada83132a3d) (ReplayFast.packedGroup 6 0x1322c0fc72d2abd607639885f6b037211494158198892229ac0bc687114d60561b18336b027014402985feb023195415a580f810608cac06d3a109ad602e1d594fcb0130e9ca7e431d86b20d7418e80490f860892442c87910c20faa3ecc7290b7a11342be840b110a1f6238ac45d0b2215b21c4c26d07110fe638a83f8b00f197c2e65805a7f653ccbb458038762030caf89398b0035d2c36054858b7a19fc45342b187621c54a7f8513041a551ca4296b5087e0ac405f92f6a3cb1a6c22e85912f3609e48f24f258e3e1cf2790cf2508da3c82bffc819051d5ff641481b2aff70efc17851558c025da282cc0c322aa4162bc9c3252f255fe634887330bf15fde34b97c4afeb052c83e57f38ece225444d88d525da18e41c557f18faa21a2a47c40b291e23a2b35c0b9036d45561d881df02765f3a82cc6790c9a578cb3596a1040e139a7cbd1551f2e073c82c579384e65e4abe2c4532f895fbe0e283ccafdb00fc01d82b0afd7066c08d81baafd308642fc57e7914a5da2bf2c4e12fc7114c24757e1a51a232abefc02b03355f76091819aaa8f1c54aa357dba3d611bc79452e38cd64b8aaacc7212ab15f6603f8079061d5f5e224847aafab040406257d383460ae2829c25f061d412610082b89f23414c0e78f909f0f3e1c82481cf225541561ed84649f273e4c82a81cf22a13d76be99089038e3d72be9c1c503863efabe8d76d2242411c0e78f84aedb5db483e81c71eb55f3e06181baaf9b42f489081cb208d53761d294dcaf9706f483957c9889a1582be3c07b00f20dfabd7d7af18660d8c63f57af86d25ebabe2c4e109915f0e13d839eaf8315ac2b686f70caa0e82bdfc6eb0ae1121e23f84870cad55c61dc9570af7b192c24457bb84be0dfabdcc6db066d5ede0dd810124d55ed62238656af2318040f985dca3e75ed461a836319014796bc88568a0f347cc83c853123c95ed61b7836917d54e8e9d186550ad95ece69d8d110afa34aa1cac6f7072a15ba178c2e9075a0bc2bd8c02701b117b633f840b291e17b2bd7c36f17d14d3e1bf834ea4c7498c9a783a2910b221429b57ad917217b2bd5c58d27515ea62c3878caf4f161c9c654afa82213dc2bf94af11f95e9633686c2907f08841ab82c5261220faa6ac27329a95e8ea4380df013e0e82bd0c1bf1f8118f634382f504d218f2962c31b031613dc9629522af3f1c9c93892bf266618dc87b47c788ae19ac3e3579d8cb61c0c2e755a98e361bf44298851255a49c4ad48774af375e642fa856b0ada1424231802eaf33141c2308568aed31c84bb4550b889615cca8594e0af2f566c1a55795805a0f84a595793840207c2bc8c6f30cad5e3e191949489cf13b42735785af0a1dd299dc68d267518f6226863d2a555e36336827505655e2e0fb97732d0a591abc4c2f504d25102bc3c26d28665e1642290f6af071ebc39787a0af031dd447592bf0e4e43dc31b94c4acdb23ac31b966caeff09c43368656aefb161c0c5938d0f1a18dc31a86d30a415dee21c8412ab631384ad857798eea4cbc457537b8cda11749bd41d38d0a163c06681d30f1156ee33c966b2b760adaa2fc44b0ae6517a40dc81b11ed5dde3ae85a90d895316a629332a77b13c49de5775ac12211446c5773862a58baba9c3650e421cf2ac6c58b2b190b2e34382caac07188cb0147c78ede1f1a476c6f711d957260b295c8adb3107cb6c552d8e3654b2b1dc50b2c75586e383961aa91f1614a47506b809a41aab27c7272c9d09de1d88276adc710c4ba9524b8e36492ab1bc0eb2dc5588634196368da31c54b1046338c661b42a59c69129655c562189714ae9b058cba6539d809e4e72b5ec1632d795b3621596cc9c9719b4725560182c204aaaf7c2632bdd57de12195f6a92f091cb0053db8e3a525a2dfc7af27b50f5e2df83d6ae130974b8457718966515abaac25d2ea912062218480895f10e425755d184c65742b68c43f2da15c1e12b9706ad331904b4c48e98cfe23a2b22c6672c89570e07195c2ab1f0964ac7547f8e4651fa43ac72310e9235e39188d691a3094c46848b38d1622cabafc0f72ebd513e3da944eaedf1edc177562984a258a20f7c04503dd5a3e07b968ea9ff1c54a7f54bf886652fa253c435094d4bfe21992fea5e700fc979564fac9e43daa59c73329655db60e181c51f695d0e1939742aed74d34448818d07415da61b4873cac8f1c04b2353e3a7c62362aa6c3052a9954962c29524ae771cbcb9d566da57e0e121fcc61b07f109de38a820d117e59b413b8273005e0c9c09a8350aecf4af43c457658c5218c4adf534584be4d12bb1c3ff004e0312bb0c8d310760d5a2f0c7130bc112b621a84ad08315c2621f97088a2b143428a86f8aebf0254ae0869b01ad5d76023815f0fa954e6107953904215d6e38585dcaeb309f41719454aeaf03f42599472aeab17641095753849e5d460b587d4ae9f19b4360571582d65c52004c03910c21f5400483e8ae9b0cc409848a38fc6228aba5c63f0c9a0acaba4c02107fd5d1e07e80daae37040cb8d52cb84c24b2aba2c0a50146195a2f7c7132e3912be2f784af08295d0e192802eae8300b4108573f8d1a114c3358656ae7b0c5446c9685066d065e0cb802e88ef1984225857308ed4e760b6939cae771eb49d654ed8ede53b2b9cc36f2866527ca4b5737a92a)) (q (ReplayFast.packedGroup 6 0x63aa2e7d8cb0e4215dc999867b30d64d7c319933f2b6262746758d37179a09c4182866d09ca0accc2d86c103e634cc30097692c2e173a99fd8cb0aee4cfa0c9c6830cf618dc3c38383313262fc5408a7f2dd609c4182979b0cda064c15981e72ff56346182974eb13b15dcc775553860a62722bbd5530aee18cc3c0c7b70f01554e38885769a3f19a43e24577b19623f494688ff107a1c8418d857706d24fec1ac814b0e2e05043198737153e2a745b695530dfe347c10686732a8e0d2437b97c72d6a63d2aa9c8a50e420c6c3b3976926ca180429c85132a2a347c27a9552aea70f641ff5557a51a4d4caab457791fe15dc18d8721107a0da4aaf45778aee306c47e928d11fe229441e88330e420c6c1b287012ee65d4c1ac83570e7e10c4121815f0a7e223444387f10fee0ce41c698c48aef23fc41e8721063615dc1b498d906b115de47e928d11fe20f431987870e421cdc18d83830a020da49fd835906ae0864c6883bd25825114c6d857731f2050438b960f2f26147c2a4859d00825e6c8eb806d06fd63e61bc91c6b1a31e1c1c183bf31a6636a2bbd22931a215dc0a088a12e0640923a5c66d0d1e1d2ac68c73731a163de34684c6b0b71a24c2d47cd8d1a1f321afc049008e0d7ac7ac7130a3e146c1fd9338827f1c5c28b851b07ee04fac79c51b0a3e63c62a283feaaaf555c2b058198cc26062c77c5870525217e42f94d2b1db0ffc28f58eb98464b0460958e98dfe0c6c1b281f72ee6639ec548846b1cb1c04ba958e3889649fac70c8a50c71637e21e851eb1bb19ac27597bd888a10f4bde965eb1b7052c5b658d982963462c6bc2630d8904fe09f80848b9f1bfc32e85ceb1a30de41b491dab18b078cc62579f88621f52319d8cb0c665dbcbcf92c131ae6344bbed45d251e5df2c68d8d11845635ebcf92c131965dbc9fd92ed120a0a4cbbe98d58b1a3462c68c3b116ed4cfe99f8292b1930da41ac579f86361c8431c883d31965dbcc6898c92f3e0ec45b058c986361c8431c883d319618ccbb78c132f3f0da4bcf868306b2214499998c90799634e138868f060a0ba2c68d3fb25da2414a228292b19f4bb4482884b113213dc2bf87890c6a1582c66c68f05d51f063e087f6b1971c8437e986c8c671c0431958c991fa4a340de9522b18f0da41e681bd06b16266280845d31316316408880b044a4f6c0fd50fb825243ea319c721063618cc31c88a5107a20cc1b29753066e1cfc1ac810f086214949e558c38d06160c3c458bf8d0a62fac36c31b30d96306322864b0d7d62fe3418bbcb17b09749de58bb89d61b12c5cc6890bf562de27585b488b302ec22c848eb16b03342c78fc8b1670334aa0556786ca559ac58c275061d62be34786bcb14b5d94a6257bfb14a1df2998c59708ba5efc99858ad8cda1afac55d3fb108a1deac48c68931215fa634887332fd114260aa93770a1162a64198334859716f416558a784be4bdaabfd57f11e162963728568b1330c6c2b4856f0af60604c4c878c91671b7c45958a384b65d2c72558a18442211c41e8356b13f57f40aa57adaf5a220ac48c6673121623e136988e85970884165589d84e25872c4dc82f066d6266947838ab12f095c11b58958d061e22c49c31506755a16b42833aa97b1634a5e55bf8d0a09b4adf58918c221afac47c6870892230ac0bc44d302d623632682b6a567199c959588b8cda0ad21f9c3f307c9622693892bf2c9115c60c984630ae1621e341858f0f11621633682b6a76709ac33193b29f8b03347e25527862a549cb045883836a06ec04b819ab10303e406c587fa422485c39c91ceb0fb19a43d4877cb0f71a0cc34587986de61de38d88faaa6709a417a9532b0eb19542b758738cc65e02a86d37d2a19559617a9630aaab0bd4ab248258b7a1a0411088248ab7062c2c395550ab561c61e191c6b0df1a3427186c08c671d8c319586daeca5e02c2ec767251a6172c35c68526654b963b6868f25c918e642386388c6718cc36e88d525da18e647f96488c6718e431944ef89de4ba29c8c68f272161a633194c4aeff1a3cbbf586784a60c3a998c59726611e0e1d78782b0cb09ac2905863832a1552c30d2151f82073c845585f81820c3ac2ed82311a5616e30886c0b0b30ec49cc58578cd65f92c2ac323074e522ac29cfc72126070c89a448d89c6114c2465399860a09c49cc4521889a062c2c28520ae6f0ec419182752e6e22fc100976ab09b6134a91585190722142c27c02300f20312c26d4f326c93e960e18fa4a9170ee4a4547db8e421f6aad3c76706361c84ad393648bef1a442fb55df86de577c46c584b914a4d92c24c041007e178ac23c0f925094d963909364b08b073c81b5843abb65f42284c5092555610627594fa85e309c4aa582f12b82079c15a583f89d660f6335983b88ae123abffc66325060bd413497ff11e5553e2de954ea563199c36092b10bb91f063e087f4b07320dc47b58378d1e0f0ac1ac6110a2560ce17a828eb0631fcc43c582f84ea4e64a678305112260b61e195628563144c35b82b0b0570da4bb483cb0c020bcc36058298ec20c6c396862d25921dd2c13d2bf30456096ba186f8b04718e436c838487d7172c1f5439584f60e8c1cf832906560e54325846308c20bc4028802eb0436034057558b82961cb4ac581d6a9270c8ca49469b8d36) (q (ReplayFast.packedGroup 6 0x30dc37e809317fa1f2c60585fd11e222949b297690e6e45ac1bc8369015604dc09e845f202214f430380eb223d40462b984712ec230940d296eb183a538c2d0814b20ed181e09e81370a7a447c21889cb138e053c83d91d50296070c1e1832d1f66093416b91a68a7b16940ce91f721b6053c0e5907a88bf14f460e40aba02202ac0b2845e8bfb1bf49419631164d02ae05480ab01de2c9c1d59761037616b48f5445f8a721464af284310c02272c4e689c9138e04c43fa85570c16181c6158c310b821c4c33385dd0d124f9c2fe851b2ce6079ca5f910508be4dd2808d0130ae611c46129011032a1684b75516baaca30dc37e87cb1816272c4e3809317fa1cdc1bc83692c3a3cb4b0f8b27250602ac47888a52ed24d9421894c3202a059409887f50aae0924121916b2ce6464aa61c13723f215cc2398c2523c24b0460e8155297e530abb0c9cd139215cca7e8c24ac3b1f2c0498bfd0e6e0de41b4961d2c3f0eacb0f56318dfa27344e494670ae6602c612561f86d2473ab0ec8291f72473c0d681a7224606fc870556581261e145fe47cb81262ff43e59565186e1bf40498bfd05e64e6c593928305ea23c45cb88a50d1e5da430095d8aacb30dc4e689c901262ff4b0e8b2707565592b0ec6fd06d2503c94155d98cd613ac36055c587fa122aad3c4eb0b7207840d681df2bc6122cb2f861d27715596275982e8aef618c2bb555f8cf209d41d588bf01860ff4101976b0921552e38b8350aa6f54dc0fb98a911e1541e2c09460a9eb0e9ca17c14127871c5ca8352cf89c61a349d852af84f653d280bc4f70afa4f0a727c0a9255d347e33883fd2c3d1f6e094851e8f8306040d9460d8cd657621afc66d076209c4347830529aa1afc36182b70566110c27980b9040e02149ba85492a290d6e1d8814129fe0ae4aa383f52b89024e1ad86fd0706024c1de819306361c8439b83690a766284c51883b10a623741af835906ae0f341e5976902b603c411f84310dba1f6c1bc87c112b22c4c3e997872f7e18323edd1c7201e06940de90d68f830ec40a090168dbb043c3eb435b81260d6cbb7819317b655945c5435b8326024c1b4831b0e4219dc5ed941b108e20f41ac814b1a59024e04986fd057a064c18d83830e420da4c51853b0dba628441d885311ba0d641ab83cb2ed2086411f843106b60f340ad80f1105a60d44ac46dd8dfa14ecc518539057a064cb0786dd0f8260a427b8b79157e2b04c4c8d348f832a8c5528b6f3132348236ec6fd0a76628c1b4819306361d9c39085bb286623c447b883d114a235442b835f06b20d5cbb483cd0796056c292823f086203c4550882c8a77606c9fd434184e20c141d8961c8127064c1a080930e020d4ebb78c3683cb112c45340938e6e0d041bc8369057a064cbb78d2d15f62bfc61b81e51a8e1c4c333835309ee13e427d8d3d01264b0429d409386d20c6c39080928a7734b427a85390a4a148c28d8517026e52fc0aa907486a71cdc1bc836906361d9c1c1872130ba1b7441d885311ba393c1ac8357079a0f2c9b283b702b608fc078853b050a20b20f2c34103265dbc61b8d2d0d1e0e0c2e498e91716079427b8d3d060a09c4336868f25820efcc69954b06a6570415a41e58b760da418d87672b4e1f6c094989a81274d94c2688dd11b64a34418883921ee0cdc9fb8359012607943e0434186d2064c18d872106821bfc68f8d2d1a8e4b3c5c593fb108e20f4aaf434186d21a3c0c9831b0e421c5c0a08d1f1a5a2bf458097611a8e199c9678b8b2c626014a1793fb05e6180442393790d82177441e84f10b5a169c279820b06b202149358143068205fabb0c14106d2064c18d87212b4e13dc69e960f0a724d9446d88392abd569e2dd836903260c6c3b3872111a65d84ad388dd043214e4bb493db0c023534af285f89a3f0ecc68f48378af616ca36ec7010dba234c41b88dd066a5e4439e58a38dfa4d9446e98a1a51a4ab487b989d8c621dd2c4cc2710571616e18598a2a7231dbc9c843eb88560faa971c76d25c54cee272933aabdf199cc2d485f8e26217a246c66b0919556e32f955aaaa70134af745bf8e1a16fa470c7ab2aa515de1d7819507421b9c2bb88e08bab01242ea54a58e065292462c6e7118904961218124a85f58c4a179804857319cc1d8814129fe083415c954707ea02e4ba147c58cd61afa33bc3b50cee1f12c24c61126f160d61df98d2aff705843eb57ef8a725452bdfc31b3142506aaa9c5932aa61df4bdf86df0c9658faaa9c5930c7e1914b1f86eb0ad10bc618282f0a59f144c1d886010c223534967955317b517de39985f6ac2f13acb2f86c50d1e5f62aecc4eb0d854cfe12e8348a56f13acc5b85af31ba3b1269bc663315534ce2c9946c9a1b1a2cb2f4a7f8f565192337c66f309118ce03a803f007a01cc1bf83488bbf18442ef45778c8a4ada1adc7210092011c4e5836506b50a4e336977f04e24fe418294470d7e1b0cc5e95d8845f09b41c24193aede632c11781930aee63bc1b4857705261c8418d8b7727f6211c95f883d10a25fbc1ac45cf88620cb2117c7210aee4ccc31b98993196064c2bb82930af61c8499986830cf64d7c3c38383317e34345b08a8114fe58c4bcd82f304f208bc9d24193b19615dc149857b0e424ccc341935f0c66064c2e786ff0e0263bc69b8d33306a) (ReplayFast.packedGroup 6 0x1e22be4c4f72f911a6e229869ab2334d7c99588748c7320cc31c59178e4a16343c459158d9e1dd236bc7290dad609638b876d0c9e118cc12459788ba165c98e59138dd6158c3cf57bf8e565efac13c5850ab9605e3b3877511e623acc139816904716ec32d8823286564462e9889f11e250cac87c5c30b82189ac86c8b12ab55e063819780ab7b09ac47cc8f9321a1b3cade590da6661b2447c5649862a5922c85c5ff0bf20f7cbbd541ba83608849f982c4b21309741084329865209fc1d159079f7644940e19080ab370d2c12a959a86a31c5c1a8834d04b65422c82d08b03863f02c81cfa9038641c2412c26905ea2092c80c2871ab11b5e33f86d68ab313dc2bf87250ab163fe04b802eaecb1b6c36986cd2cdb5d94c52966d0ee956de38b803f007a0d3a09ac7172c2604d4adb92b8a69f1c5c03a803f007a01cc9a758fd8f624eb2686c7b11a195c8633f9720b1f73ee483f81c3224563be3d893e8a7631a2c9d858c7b18e548ac75c60311d1631e390831b318d63a627b818b0ac1634ec698560b1b7232c422943291531c7c205867f1151634e44d880503ad45468a9879722a1632e21c8414a63716ec98d554d8cda5532c47c767311d62fe33584eb317b115c24457e7afce23c2c55c60311ad62a662b8193192d626e65a819318dd22a630188a8ad2f5a5cbb44bbb977e16245dd58998d1a130ac3ac29101da0a2ac36c2472f39618ec3185a70b52455ac31d2510b56451ac2ecc9f03263172a64d393299154f638d953ca637197c98d584d830253aac1ac6830d0a2e8ac17c19530ea524a99dc45d267554f6a9e9432ab474b3cc2b94372b621f0e0809370844f1f0c113538da71a1e3431b95a2b02f09b4c0b558d8f625632c0dc7b12789601627585b8afbb2404aa857ad8cda5d2c3615583821e0564ac15791af5a14daa60d4c10a6d5dae0d1848eaecf4cbca19548f8e52523ab7ac1810ac158c62c093eeac3b1c9cc36550daa1a4a0ab06c389108a5b22ad4c68f25c5416633c9058ab4f1ab432b47c78f8e4aaa82cd0592e6d5636345963ea9071b9436f8593290658faac5c66b272154ee1b495a907994e5607c80d6919b15fcbb388cc8e17151c38687588bb71c2c2ed53038c321b122edc68b0e5e176a68fc697098533162618cc3886e105a660c45d0b2e15a265cc1a30a3d176e33386192dea510c2ed86bd26061d5a658c66d2729329eba297dc9937507cab74c8daae61fda621c023029d2fde04e819a975704f428c4b458e26117a400c3f70a3107fe0ff8801196107fe0ff87b1198a5dbc5a28cc2900307fc3d88cc50f72330438d976f19861bf4bd488fd255a20043ba41ffaede330c0ff8cb12a76164c6628b45994e4b0464d9343100223f495687752d921c146608bf71443151cb0748018cc2583464641ff994e2004662953b03fe0604b1888eb2ede330c2a8857b2f56166499a8c8d2b6251dc5a28cb90e064a0a400d53b0af6329c27b81ff0302165464d844d0ac2226c402889511025dbc6618c4326ee052c85a958b0ae642b42758c8c83ff5dbc661953b1a3e23c4475888124e220040ff85a3194e13dcbd58cc50b2a326c65381d91886561c0a5958d215907fea9d8d1f11d64e4c2bd976f198607fc64693ef194d07fe68f88f1114a5dbc66181ff028206cc51085390a8e330437e9365188528862dc84830a3107fe68f88f310e622c4ad3976f19862fdc38281ff143e06d489681bd29c6422a50fd76f076d07febb78cc32c1a287c51086792b62030c64d81b3027a04dcb0e8cb903fe0f9c28885d30b7207cc26784e72a4a2eac138976a83ff19e450f8a210916124426784e70caa4d34a9281ff17565dae18082b4ac3b1c4c1fe848b2cde139ab06c6630cb62d1465c91a789d6030cae24d1faede330c8d3960d191a5dac95483b1168a198c68f560d8cc215cc3bc51a7aede330ca9d85a30b3e58346468573234d5836b068bf7252a2d14a1980c32b8a32e2b06c1410a320ff465c87030cb64a0c68f960d1689569ebb78cc32a7643f42b98c8d2c6223acb0e859f14424394a1995a719715876a9d963111d65dbc66190fd0ae63234b0e976b97ee4a545a280c3286632e41fe976189d6122ab18c57b272649c4b18856109ee329ab18c635089a326c2ca8ca728223312b0ed76f198643f42b98c8d2a7615ec95483b1194e2d1427b86631a3e23ac9c992710ac25eac226961c9a3f50ccb648cb91982151c68f553bac62310c653953b0296152485c95870b6554ee653953b18855be622196f8ac6358c464d858b194d58c69608ca70b0232c2b0fcfef038642e2b0eccc50b2a326aa32c36f0e021cf23dac7b528c917f633487b30bf955962bf9460a9871c6c3c451eb8e2617728d3d4331972287c51088c90eee2d14382835b17ed45ae3669768a0234ab43bc4f2984a607b416682308f971a0c3e4890110e612922fec7090ef914f621e8041009a03ec9a2445f8e0220cc45295b52f226392055c09317fa1f2c6059565186e45ac29e87cb18161cdcab285fd186e198437e809317fa0de41b4877b11e623c443788a526ca14e4055845f08f6181e1f385188bfb112c2248c252582305229ec5fd11ee215c47888a50dfa15cc6128501032a5bac2b785a10c8a192cc15445f88be5d840d78c1d29c6052c772445f9e5206bc8e540abaaca))))) (q (q (q (ReplayFast.packedGroup 6 0x13c0288e26986f36ec6ea85e71b9130c61a5834d25b2538c7134ae9857a2ba41de8e690b86171c15e823915d20ef471482210ebe395c1b18c31186e0ecc6a64c378b86171c15e823915d20ef471485c104423504bc398ca95d3194437a8e3d15d20e84ca08c370442170c2e08d410dea19441d0875f074e52546188b851c4b0d8c0fb8e12986f1bd43288ae9074238f417985c30b8e0af411c875f0b8238941b183af074e52545938c31185630dc1348681058a65cc40f4ae98b86171c15e823932e20af42e1944704422ba4b9a4e3d857a1d7ccbe998907865a2471e9667057e3622cc4c2bd0ca21bd41e183a2b2fb170c2e382bd047265c61e18e289c4f370c1aa8e269b8b37141aa8e56b19707fc1108bb08ebf1d7c32485c10b8a65f4cb8965f3196662404083feade70204b795971b2e21ee41bc59858102020c1bb59718ebe65f4cb88751330965c602086f30b821714be398cb32e20dfc040806b027e0ffacc1d9831d296606cc08e00b3131924320944b2f761afaacfd59f086210bc752559fab3e3ac2cc3c42508463ac2cc2c6f32a29660e75585e71c5966066fa85e71c156546ca88ec2ae4b196c381972529c10d0e0ba8342b2ff05f43a8837eaceb170c2e396749d173a2c2e58e16b2fb56543af98cb82fa192432085472f76632c35f59519c6a179c75058cb8b4e1b02acac6f30dc6145aa23ca0515d608844c7543d9d863a4c2e58e20902f194437a99508ebf56543a7875f0d7250f4324864f0b8601340298aeb098e2a1c40b8aa4a87b1d7c35c95950ea61d3ca1e81050b7150f63af86b92b2a1d3c1319603285605e4a1e475fab2a188c3a787530b86171c13182350c921bcc2e086410b8a1b0c306941709e60ffcc6594470ebe170c0278a0515d6263c1108aa51c5e36ec2968e2aa88f17042e295950c461d3c324860d07fe1bcc13186410d8613cc32894470ebf4bdc3af55958b86098c2e095950c4d65ee2229976b2f3192432086bf0d8621ec1319932b2ef0984c87595b8b82170ccad8b80b2eb17042e3993ea7c70dbc9f15973a55a50cacb8c6490b821714041825f2bb20ffacb7c5c10b86098ccb759438b82170c5c48b8132862e12cb7c43f0c4d650eca19432b2c74fe44ad5943a93e4f6ac80cd591bee0a1c6f957398e3a5ce24ddd9430c9e1944320803d035e22dc4dd82b532022e2c5bc8573274e2d62c80c9bb10f6193c2e0864132c664047238e111abe1ad42478e4108e233c40fb8141181564061e399011be565b612b8232b2d7094c990596983560d3acb3c6b71cf165960d5851ab2c738e470982871ac16586123824b1c21609e2269826b2bf38942f38e5a8907120c1ff595d8de61b8c28f53638b82171c01f825926c60842cacc6410c921afc36086f30b82171437195d932b1656e5c48603170965662d394b0b2af1bcc371851ab2ab1bcc371877302fa05d428d540fa81e50caca9d28310365e22ca8d7350741653e0d4819d014d653625e92feb297351c0fb8b8a916f171c2e288b6b293095c99058cb8b861714c6548b78bea22daca3c1a5026e06bc0535945875e07fac9ec6f50dc664f2ca1ce3b1bf565062e085c7053e64fe12c82108fb313dc3ec593d82820d3ac9dc6f30dc664e621e851ab26f002cb0056a7823a5a9ac9ac6031d855a2672b8e3d078e37f2719d6891c6564ce221990eb263191c32686bea6a311049a855afab5e23c2c97c6632d9155feabf877a86870d0c1bb562b8e5e1ebcb1f55ad89ee56b2a61c6230c4a0212299d76f0a6549369268fe90936490aa10c72530d114ce2998a2a8f973f8424f923e8a6714cc3e58a310f62530a3e5d62b009a014c2999421141a14e43e5858914251f2e026805328422834b9087b9144e1bf43e55721a4a2491c24d8feeac57013402985332842283402784cf0b4e530c518858f2c3e618aa61c04d00a6508450694e503fe284c9abc40b24df162c92350a18d1a014c02682c8919b1124b1048a98d06530a3e5d52d13a514ce2bd85390b36167c2ce88cd141a14cc50c85931462284c2a38a2724de1a0c392805300a21bf43c488ff114a1cec30087cb143a22a485047cb80a6013c42f8a09089259140ff840b0f964d5c8524693881607fa299c8cd141a1a4c2bd8547144e14e4509853324df5dbc515453389ee15cc5048533146253940ff840b0cfe5c84937962b143953963488733302514ce37e871f09ee014c0288683282223fc44088a50a661cec2058601214362e40ff48cd8d2616742cd859114321a34029804d098e0b243228a09045615cc51546938b3a167c2cd857b00a6013429c90a1141a16442ca8a13143228c427b88cd03fe1a4cc0984c70e621914513822b29ca28aa850c59b2142284c0a589d2a143014c026804f2142429c24d8f68919b1ca42bd801d0036013402785910b2a066c50c8a31218e19f43c488cd11fe2204a5e592d8d1a191425486bcb03b184cc0e5839b0720ceab76c03f2dd964ae05788a3914615d23e7c2690f9d64a639393f6b24f065438a59258c964c72c91c2db25095286293852d217105de0bb94a09087236442197888f1f0f9c09485188593114c3c741d586ba0f1c0ea42c3859218dc161541b8d02506ac90c26b323f1a1447c54678ae6519ac8ec58b0296428ac8dc5932f35633e2bf84f7319e555c1c588fd0c6e) (ReplayFast.packedGroup 6 0x9540ae8da48fd704a436ec5a90a35039e0ac86dc819f120c0678d57039a168c6b640cf8de61b8c2d494cc8123024407180e7274a120c35c8d5e812317042e2843f07fe119c04887e1252e511a048c7f30b82031c37986510c82171c3719423019e002c0448091274a120c6ab819d0342146c6a982b71a8204bcc848e14819f4ad42e085c5087e0ffc23380cf0fd61f7c057944789d64e969d28d68a8471ae474393a5835a39ba95ac5c10b8a10fc1ff82bd32924ad471682bf1c8209843278641091e03fca67830ea56b17042e2843f252713ac1ff4e9388465d426f1c5c10b8a380c21d848307fe356423380330112038c05787e10fba1fa406782bd1bc665246fa82bf0d7237da6f1c7f3008a382c2128de31c0a14446ce87f71b6e59546fc8163049e1f526f1c425008a1bcc37185392dc6146c6fc96911be60924bae94e31b6d1d5e6f187571c0d378e3ab8177018e133c6f18e869ceb08d49f84e73818e3a1a6f1c1ad1ce51d5e06384cf084205dc3ab8e751d0e067c0d68de29d1f1bcc2e085c50dc664e41ff4e878c9e170432085c5091e0ffc037993b1cf304dc4084e759bb6216c0748d59011211c4c104e6b8f2e166242dc1a71bf51d5e06387570de617142e084670dc60ffc21e851b00de0104ca38137102237ea3abc42101d2024426b81cd10ee1f7c05781c910b621e43f980c7099e1d5c7358dc31ce25784a718da69cd71bcc3718e6b32ca3562735c1ad1c0a57840d78d9c8eaf193c2e086410b8a144421e83ff091e15d40c28e75035a1d5c6ce812b2caa39aa73acdfb0b3e39d2735c1631bf1394632d8703281539162e1930a9c6b0d544f044838b82171421d84829bff3ad474c85311b9d37a6754849b1d35204e4098dc79b8e149c2948dc89b8f3a5c2988dcc9b5305b49c24d8b809e047471a4d81893a127c74a41779b0236a47228de902ee06746ff41779b8e3a3c0bb81c71b15371e7228de902ee362caca859f2bb637fc0e18dc69c8b565472281771b1607347474e458b3a3a4a0bbc1771b8e01346c08da9295637a40de8e451bfd05de6c08da902ee5652722cd811b5206ac7354e3d809a52aa71ac5c70b8a00ecc7f4e2584a60b549904e2185ae528a6ecc47101693606094995c9407193c32082a3140535061318753326531f602482430fa130c618787b107560ef2574c6f50dc665041a6969c9407122441449ff8e0e1c145bf49bb81ca03c46c04811807a653a3bec03d328d1d7e0e18d788eaf4e94111c1bd037e35da055c6410dc626ec3be875f015626ec1118e7910f6170463c86f50dc6320cb4486011cce50cc47988b12f3a07cc3ab996923e51d5e055822313765a243af887b140a1ba4371875902f630c2111c9bb1cf202ac1118c8313760bba111c9bb0156170c63e85c118f21d7c37486e304461d5cc9a8c80844726ec35c86010b8202ac63c87030cb66504a2382f313fe280c3af8e871cce388471a94331d5a091c0f188f311ee22c442b85cd079e109c0b380f30fa6204411182bd15d20ef24ddcd410d6e194432085c1015631e47128c831a8218046ec943311e622c4bce81f313760ad4381865b0b9a0f9c37986e3035e147a4ddc5c1015631e47128c831a8218046ec943311e622c4bce81f3140a1d7c37a86e316761adcaad8beb069e06ac4dd4e259a824ad40558b3b1bb218042e18c7d0b8231e43d98c810e3a586c7124dd9815628045028817077e39a26a0c5c3015631f42e08c791a82180c3dc8c809a8302ac2e08c791d0a350464192b5167639dc6ec8e1f03ee38961d98bea9bb34ad42e085c7328208541d48e510779350605585c118f2196c3818e77286623cc458979d0b9a07cc6a085c118f21d7c37a86e31c8a4a4c5f54d4187ce193c32081af1d6e35bc248847318a92ba61d383ab15d130c632486410d86041cb014ae9967607dc5f540ab81561d7c374870b01563894a238c3132821d7c37a86e31cce38d48f98355069e538c6ec40ab9c4a30c41798d4115d2170471e942331960f2c42992ad0ebe650470985c10f721adc1828e6332b60e9c05592953295632e6188e3d06c61ee4c6554478b86171c1298234a8470bcc5ea8bdb281e0d8c1d38b969c7b38946a08c3115d2170471e8c311c4a65043af993c9c7b0bcc1db830517aa2f6c5cb8363281d389671e9423288e0efc3af86e90c9219043718e250f721b0c43d85a90eb138966188e2531970e9c055c0ab18695406098804b084a5402a11c60131954e966db81c91af5394632886490b864b649d24e259a8230c43af85c10b8e0cbca118e511a8e332c1d582151c4a2e2a728ce513197192432086c109e26562b44c6490c821afa728ce512d1230c41d5832f2cee1804382875f0b820d8c70987b9328607dc94197e71a895a263af83631ccd52ae01e85c70b8a027408d802ea88f192432882e91c4e3a12a11c3831ca30d8c3af83bf1cad38f65748c311c7a39441d38b130b822f543af85c7042a38945cb4e519c7a0eac6184e3d95d235045ed85c117aa1c0c618875f077a2ec472b8363172e14ec1d88b129a8330c41d9875f1a82395ca558c309c531edc35f4d418c821b8c6a0877c9c4f170c2e38257046930c66188e689a831ecc8f94c318ebe39446a083bf1862508c40b4c318ebe30c47288d411392205a618c6f51ca2170c3718c309a83)) (q (ReplayFast.packedGroup 6 0x134020864f0c82171c12b825d1bea2544024848f012a00bc086812d0fea155c98092ea816b17042e280b3087e0ffc02680410c9e19042e385111c0a02d4701848f085a03dc04a802f023204cc09c8db7277259dc0af823b04c6095c1308df31bf237d46fb803706aa078c07a85d4816b1ad4059c04d024a10ec07e80b502de629c2888e050b861fa405a8e25330204fc6f98e0b0dd217043718df90eb61ce40598d3f03ee0504616416f824a1bcc37185a70a3502d621d8483027e37cc37986e3320205bc05a851a82df120c6ac8df701da1944320813f056a640470585c30fd217042e2843b07fe119c70380fd1be60924020864f0de6144471e80b31bb615bc6fc808b02ea02bc97487e11bea660440781e3044a2dcc15e85532ee23822092c6490c821b040b785111c0a380c705804d00821ba42e185c70b8a1b8c7128df504aa03bc6ac8095005e04646db81251bf21d6c39c835518f616c4ca69980824b05bc02685c50b8e0104701825501de356404a802f023236dc2888e05027e37cc7128df503c603ec705842f04be4bdc2198e010a5a049212ac13f1c4a05bc6fa80490a2238147058e03085e37cc12480371012155c44582552e2a37e2404c5111c0a05ac6fc825582821ee4caa416f9c16380c2178d9d02de3564077823304aa058c0b28df90a7a381212ac13f1be638946fa80491c16092401b87d10fe20954ae68dda84ab03ec7108dfc82df3674324864102de058c0b28df91c0a14f4360416f809a17142e38041012a00bc0868d9d1c06382c09f8df30dea202407a8df71c4a37d40f196a3057a216cb5388df02de04b43f787ed2bee09520b7c32f12a237ec12f816f05460e043d983b690b71bcc37a885b024d2026705813f1be60924701842f101201342e285c700820254017810d0fae3672404c04b04a904fe70586490c8204fc40489ad15d21b024d6ce0b027e17042e38e3d0466563cca081b69013382c09f85c10b8e096cb4882110c9e533c747413f809a010437985c10b8a10ec07e83ff1012096c4d6808502fa04fa404c5c30fd2380421284831ab200cc2e085c71bf220241429975042a4bcc6fb832f1bea03b46fd83471b3a058c09887f118f920266fc824f0b861fa47008425009617042e2843b07fe119c2418d59016614446ce8ae902c637dc076929c816717042e2843b07fe119c2418d590de61b8c702851b1c7a376c04580b30fc22224b8a409180ce024470640b58a2236742e085c507fe119c6ac804119fa1fd43f18809016a02cc076800d1bee525c29e8df899fb367402687f71b6e5a9c0d94c0f84c64bda2a0c48308761ae42a08d591bee03b42e085c507fe119c2888d411b3a37e40b180b50fc21fcc098832f2cee25422a0c5c10b8e0a14c849900812305dc04885a90a811fa625892fe8a83144474786490c9e19042e1848f0b3e4c2c26187e8812305dc04885410fd710fc36e409182ee1fac04848118c82192435e46dd8c9e1bcc2e086410b8a1b8c36e47eba89605dc3f586f30b8219042e185c50dc610ec24183ff0a365f942d192ff29c6204c67d8cfd326a33fa3f5c7eb0dd219242d1879f0156163c75f47eb892a193c32080910a223a3c24787e9ab8236523eec6490c8265dc36140918c9e1bcc2e086410b8a1b8c04886dd87fe146c0d4848e81231904324843f0d79019e0bb8067012205dc06386dd04a21bcc371851b0b86125497f8d810b3e37a23abceab09363a7236ec1770a8317042e2843b252502462e1849525fe380424d8e030b82171421d83ff08ce120c6ac92970fc21fcc37986e30122367428d81b30fee576c6db40919112120c6ac80e3006610ec02085c10b8e14440a08e05084602446db852d2eba057c11d854104261cdc6f9990f0492382a048c137027a031c0279385014d019e0bb8067012209567228e00812305dc2e085c5012210ec24183ff08ce09546b380c70de61b8c3ab8dc9009e39e436e4757a52e1f843f981c90fee37ac0ce8daa84ab17042e2843b07fe170c27092fe812305dc0638251012239cc0d68e6c819f1f8c05640918de61b8cb45851a80cf031c0bb87571bc60244067806704a306a474340678122033c75584250802019c73f42338c92190436040679b5a193c32480c7098e1bd42e185c70dc6019c4689983046639745748e19069e0cc460742338b8629d4020993b119d019e7558045018e3904b4d824d00ce039cb2a8dca80cf3aac12680351cba058c033888f1d5a16acb8a8ea4819f1bcc37186dd02e6144411980cf0b82171421d83ff08ce4a5c3ee87e92b860af42418401018e01041288255033a04dc0a080a700da1ba437183810b5a1d5212ac6410b8638e4731996b32be5f9409b8a75102109462889987019e17042e2843b07fe119c94b87dd0fd2570c15e87df0fc2038c01980450082171c128939d2642050410993f10fa23a4c0ae8dcc84a30114063806d04761f44749815d1b9a04644084233819e17042e2843b07fe119c94b87dd0fd2570c15e87e10fe61f7c0718033008a031c2e185c7057e1fac719823304aa094411d8e631c3e3a4cba68eb10a2236c23f5c6f30dc6109412687d10fd6120c02085c30b8e4e946dd804f014e046411c8da09b77120c02092b50a2204dc05380511c5e057c6dd53a582ae4e140ce92b58b86171c6d08d990466) (q (ReplayFast.packedGroup 6 0x36ac21097f0844704940d381770122144402086f30dea088c093c04d012a4d1ca908126844704940d381010b8e1704ac781770906024421e806700821d3c9a282230eb606fc6da85c70b82563c0bb80910a220404020843d268a04940d39683090637b437a86e3069e192432785c302e24c0404284c704c2094c6ef8deb1be2126c748475b80ce05840bb8091087a360c6bc8d8f1afa091c9808d8d009610840b7422380ce050c111474f80ce013c3a7822384461d7a3a7c0671aee06fc6da4125820205dc048843d0082049429e9345009e370c03381c31b091b7621085568a8310942ab412582ee019c241812501e639ba092c1770122150403381610b8e1704ac785111c2a04c43f887f30906170c73488d11cde659c0338e7702ee024428880d51d1e119c2178c7d024a21a46bf454182ee02442888da689df17042e3968d2b1e4fc21e2c0fb1c41095600587d6846764dc0574213acea09420b7c1110fad029e13193b88123019c0bb80410de617042e286e3014e10fc1ff851b2a2a04f4233967702de120c0d180c104660244c8792df009e013402180510e6e0f1409c82131d4a386c74b8d911c5e108401b849b2b39084e4778ded037a372a0b7c0a70de617140bb85c12a2a59dc371851b026e04f421f83ff00ce193c320848f02de1ae42ea82131c8638440b48e2704aa08f471142558d72390c2e18e27029e388c6de80492616095471f42138de61b8c28d8137027a053c0bb8041014e10fc2e085c507fe1bcc371851b027a5454b3b86410c9e123c277821300ce1ae42ea816f08ce170c1e2930b0a821ad475944ef8d726584122823f1c2613bc7074541ad0215041438db904aa385a2a0d681253a108c6e481bd1bd6070c71e81a51b09084e03380a702ee10fc32085c10b8a0ffc327848f0d72175437995152cee05bc371851b027a170c6b58d5f1ab605a412282131aaa4c2c0238d6704ab108c09f4213809e084c3be8d628427019c0bb86b91abe03f49dc8263016b0f1c6b040a78de61b8c28d813d026e053c0bb80b508761bcc371851b2a2a17042e283ff0906010432885c7014e031c1098215225e651cadd421380ce03942e18177261615041e29681090605bc1098d6f1ad635546b38d5b0a5a0924196421382ee120c0b7806701ca17042e2843b07fe119c2e185c7252e1f843ea823b1ce9029e2e18177016a4c2c37986e30a3604dc09e95150906019c2e085c7014e38f40d282132d320852053c06702ee120c37986e30a36170c98585410dba01042e08255042644bc053425580ce03ac01985c302ee10ec98596810b8217141ff8467090601042e3804d01fa00bc04280870476095236ecd511aaa38f411245d581e203ac6af4255878a09522a0d9871d2e10c474e43c582d2056c6e642558fa21f7c0578d55044b06f46ab421382de5a046c98d911afa35446bb8d8d086205a412480eb027f14b419640b580ce07640bb864f0de6170432085c50dc602d411285b10b7204fc10982231af2362412a83ff2ed6146a12ac0410c92193c0378433116e131c735421384661bcca8a88c6827f019c0bb8225008204fc0b48daf02b6373402799471ce104fe03381770466084c1128139016a567c09f82552cea4fc212ac1770466084c12a804500ce07642dc85b10fa21f7c0e183c51bca36d43cb88c729d60efa1e2d49d0de61b8c6e58dcf2e3235540d1851a84ab00dc06a816f03463772128c04b009238aa112c177009a024405a86f32a2a661205ac1770466084c03381d9044a02d42dc4233810601b404842138de617042e3951504250896cab8067044a08cc6c281a51af108cea718222844b655c0338139044a567c022813f046609446f78df11bba093c01b855711165c52128d59f00ce089409c9957027e08cc02281a5034639dc0b7824f0aae222cb8a8e708467011472e8e611cc637847098249034600dc3e88d610fbe5c62112c16902ce397a0b7c0370066356a09fc1bf00cd04e607996a4824b170c2e387d127e239a44688e3a81ab00d401b8d9e816b05dc0268091327638f40bb804d0122020c7228041116e019c37985c30b8e1714a8a83f7026e00bca71823504661bd40ec8083016a204c09c80d5024a53a416b8797292a0f1209cceb12d563a72092c6e90dc61d6c72b83690b8604941b18c2c824b566461b852d1cf903566e386e90dc61d6c2e085c301aa314463d8be718ea31b4caf870728c21edcbd740d58272035439c8e5b0a5a370206ac1bd1b9902d604a81b70dd21bd4041807d0dc61d6c32885c3016a0e8c74285b101aa318c5f08c6506de657a06ac57b018e049409f80d50f62166209fcbc5174a1ec4049412585e61ec405587271b8a49a205ac2d7186102ce72083c71cb9024602086f30b8219042e286e307fe146c22c8137268d019e0bb809100ce02cc09285ab016a16b436e40b5816a1904324843b0d8102d62d580b5035606a409f85ad0dba020ca748e68827f1bcca8a9698827337bc6f887391bc10496033809102ee02d42d68250816b16accab40b38122019c2d5817700ce1fac03385ad0121019e048806702ee1bcc3718d7b016602d435b8133024a150428d41338e9e65ba092c1770122019c6bd80b5016610fc37986e3024a643c3a6851a824b37e46fb824b1c0603d46ce8163006a17142e0843f07fe) (ReplayFast.packedGroup 6 0x209e33385e29027005c2809963007a00fc02092c1150a146428f8aa30e2e27240fb858b1026209c8b8917f08de166c8bc4827807e0104239847122e6166c8b74813807600fc0208f111e1a3c4c236859b1e1d203e2dd93ae9013198480847eb807a01049ee47e98cc2517a3cbc1cd0392415a3becf9503963d623adc77d13720d8c4f940178eb6005cc7e477d86d20dbc4c8475f807a010438b94032b6d005e00b803d008214642cf875f002a164c0cd941c8ebf00f402085190eb621342ce87a68eb700f402086df0dd6147a3a7d0bf2b02412a3a6d63311291c3e50d8411145119be11e98c48ca3196c33189408c1f27944d38365156517ce4fc89c106ca2bba2eac36f23f114f657a8a01269e024c1918a2e890728ec2bf8a42886b16ec461881528811056a4f874288231c3c33742e3862a629216ec58d0b1e29a211ac5870b1e29b2112d2970936603204fc09f0cd6027caf48667044a0b8c854804920c60b7404f866725e6417c11a8ef308de24b452582870b9641b435690b685c7012483182dd013e199c979905f046a3bccaf484350d661aacba9906d216e427414385cb12850b76336809e846b01147b596a30092418c11a92d920be01147b582d520da0af404f86450006015402c8dd31ba25dfc33588291de60a1c41342358092418c0228f6b05aa41b404f86452bd2374c6e885f1216e5dfc335866725e620a482f8ef3050e250c2e58225a13a034e2199752813f01147b5804920c657a46e98dd1013e03ec07e822505ba0b8c0698657289a1b02112c0451ed6027c07e80fb00f6012483195e9046e17cc2f886c0813f57a402490631ba601147b58225013e374425f9284813f036c0138025013e028497a980f082908960228f6b0092418caf48dd31ba20b74bac96c301b1088e01980452d0d084ea4b95c72d7905de3278641092104e603383e72b2902d603383e732b9024607580e5016a5a546a880911aaa0894bab81c51ad9024607580b501225a5435c8d6f01ca35447128d5d02ee359c2f38213009a5a9c09c421380ce17042e1803f158a172c6ad413981d602d46ab80b501d602440728d512d2a359416b9771038235b205ac0f3016a0244033813907ce280c73740b581ca02d404886bb1b2905de2588126816b02d4371806707ce013430786f30a3d04ce393831b319d02d604a8091016a0eb2093c5c30b8a342a05ac091012a12cc05a80e10382379406ac2d701ad02d604880e101ae0b5c74040918baa26ec026803b012a4d1c03383e70de61b8c09b851e80cf019c0bb80910a2204cc24180d50baa049c0b08e8f08ce084c3f8823302561fdc05a810d29363552109c067024e05840bb80910266120c06a85d5044608d43008035082259d4b4682130fa210942d38ea0882304cc048806703b203542d3887a816b035403380b51abd08d6033813301aa076411a84110d6a21ea208c23500ce03545664235812204cc6a085a71d8508ce3ef87f1046504ce06a817701221444747864f0c82123c2088133046a14f47558e470eb6092c731453d846a035429e8651049e093471c453d846a10bc29e4651846a192432080d502ee02442888e8f0c9e123c03381d90b8621ec328804b008a167498584c32b823632328c12702ee024420880670a223a3c0b084670e9e194211ac641026610440bb80910a223a3c327848f0e9a08d43af875b8eb6012c210877c846b03542e185c7047608d4b46477d80ce049c0b0816f01ce37c46c58dd48ebf1d34048817d0c8204cc20881770a223a3c327848f00ce049c0b08467087a010406092e909de1d3a3adc177012210f49808e9c8e9f00d421784df10f21fccb69474d812205f432080d5026605dc2888e8f0c9e123c21e80410b863904755824d01824ba471680490ca210949858e948ca3019c0bb80910a2210443208e8f0c9e123c093816102de039c6f68d8b1b9504ce048817702661d4ccb741338822019c0938161006a03540bb8091087a19242e086410b861b0c3a697090c4e01b411d825702664bfc12886510fe61f543a784211cba5d3470c474f824e385cba68e5a8ca3104403380d502ee02442888e8f08ce21e429e84df084238fc1e38e5a8a7b019c06a80b28823035403380f301e23902099c06701aa05dc04885111d1e119c24a813310f2135405941338c8205dc04885111d1e193c2478067024e058402086490fe6088c09984c684475a2c0484133812a10449a3412782ee170c9858177012214440338dab024e03546d186410c920f1c6d28db302661b02093c06701aa05dc04885111b46049c6d88d41078e3692093c1770122144474782231b4a13b4093422381aa05dc04885111b460f1c0334127884a03540bb80910a22368c12684831aa6019c02580f11d1e119c0ec804102fa049c6b9804d26a2096c6cf8287253a06cc0ad96a71b31049e0bb80910a2210f40be804125d236842f38d5301aa368c74784670c9219442e180c7252e0afc17587e112fe203c04295f704b6078c6cf40d582ee024432085111d1e193c06a93a6824b55ccb7d40d5824a069c0bb84830122144403380410de61bd406a81270271035609281a702ee024428880670446366c06a81bf1ae503562e385c12b1e05dc04885110446367c2418dad01aa3a3c233843d00ce389429e8da11b4a012411e81672602)))) (q (q (ReplayFast.packedGroup 6 0x1a14246828330d6240498482c507520a244dc85e38766208a144c48d102610d431982690d0a0bd4141986b12024c2416283a90f9e0a1400b93eb007a00ec01f80410f66459480591b91e36392447d828901c602240b1927f08d202bcb7287e087530864577941915c608844fc4283891a1c9c4fc87230e4e18cc14280170cd20a0c3d9941513dd0a0e33484110ed210d4409863304d20a143428017002a00645658add1372197c2e1868910460ea451282832f6a1e2a21ac633050a005c9f5881305ea09a4342848d0ec600fcc3c870f0e46178c3b484110cd21dfc5658add0cbe210c0fb85c30d1210d4512916122c6111c1c886568eff19a42088285002e4fac01f87b3282a45940fb8ac48bc72bbc57185e328325e2410c8815103a4f7a387c8130c6661e4246986b120223f440c928d2f122364387877f0bc62bba3bfc41115960ebc384463390261234477942b0c6619dc477848d102650ac31988230cd2005c4348921129e1bfc38d93eb06de61ac47f88a527b61cf44a486010d1238a2319c95715de5fb433682f32d4218cc13a89c127c628a2384c6690e121dfa477c8130d0a1234477895711f209b4b2789f891f312349f648ef876a0ecc49086691026005c47c894f0f6650544a488ef26bd23e640983b312421c6cc3588ef91fa4a3446c83af1249208e33487170c661dfe3d9877e9027123400b976f130d1faea158980891b216c47c896b1026123400b882311de24ac00b891f12be4a5447888a5002e00f402087eb0e1a14644c0853924f1208e4098823128250cc475927126d6248a411c8f912d6208c49d929511d649c49b589e8904709a4342848d0ec650cc41188f311d622c4938936b2ffe11a4943899091f3204c00b885b10f623e448f897712ca1c0cc39896091f3204c246885b10f6198434289671282286c13488f892cf204c246887b0cc21c0c4b395a11249259e38185bb0e2e19849d989d10fd61c9cc718a16902700f401f89670e2e204c1d292b89027259c02094ff0cda123433080171026259450d86850e06531439389d09027123433083b1008253fc00b96a11026099cc8f897692cf1234330896712d656844b589670d0a123433094c50e3624d44b9d42b144925ae38187051275259e2468661002e257c382885b12ee50cca0588eb12fa49c495f85c311de4ccc341896b2c9225949bd892b92e655944b748ef802e1c944b7448d891a26844779427133224ac42d8a490cb6005c4b38685007600fcbba8a0704ea0ad417996c713ad269e344981c9343123400b803f008223bc265942712ce292449587030cb6204c1d295a1140d25461d8942b0c65250e136991e891b250c38b803d007e4ffc2469427140d1236331826b323e005c01d804112ce123447c868312d5250e4a194271331250e42d80170e0a250c4bb928303ee23c441995b512c1250e382885b284e654c524493b90b626aa2efc6670bbd24d633693d68bbf00fc02085de91df19ac336892a916f01049ec9419158921ee38b9400901f0c4c407486992ae10444a04813807a00fcbf6834905e60d84a07460f808246da2f9c7310c260df22f1c04127b22b4a073c04701cd120e39886130ea9005ea15801686fb1c342a387b90ea9005e2f188b7002e21ec389976f15a607dc38b848300e600fc020807506fa17cc307916908e6459a307c073007600fc03a837d0be63c2a00bc5e30906199445b86fb0e2e005c47789350eea23ac93888f1114a1c4c38d803d0082146429c88690e7e204c960860e9027005c3b188130d0611249a18a0f151e09ac41148139026005a49ac8b70e261c5c37d85e310d224d44d38aa9252a07dc47888332b6a279249ac03d0076010428c81950366167cb754869916e1bec00b88ef0906519c47988b10ae656b438987170bc6268454788692ab522de00b88ef090624d445b86fd127615cca3395ad11e22294bb489de927723bc45b86fd0bc624ec94148b78fd65dbc00b8ab9116e5df451448b7802e5dbc3f58ab9153a15fc49a88ef0e3627e445b89c10f1a5644c72493b926a1fac00b88ef0e3600f402088f1114a1cec39e853906c2147437b95b70c1d24d63f585e32ede23bc00b886915162ae437e8931a506231e47592712f5521a6020803f0c021784bb7801711de1c6c241876310d215fc27b946315a616ec37f89f9032628a43c688b711fe55644e04869808200fc30085e10bc65dbc4778483151e2a7437f886913be22dc1b489a1062615cca9b45e3aede23bc24180170bc64fe44ab85732b5a24d22f1c03f0082231c38985e30fd619cc49d48c7aede23bc00b93f90e36255c328893b0dfa4b044988683118e24d2477c8ef10b62b2a477c8ef2ede2bba477c4830cba2a5c00b870311de559455948ef952e1c949608a790d06231e2c496608ebf112c2b994ae8907120ca138a548907120ca13885b1491120ea1386ff002e1c6c9fe85390906236c475873f06c24fe4bb7892b14b64a543af8998890728ec00b9271268628d496084830f19230e1b28313066922de191934e90f71c5c38889c090d3005c507819313bd204e505819313b514f61b483ca802f005c29e942714c114f600b853d2ede2bf229ec01710b62b5c4098abf0ae621a44e4942b0a7921a600b942b15ea216c56b86ff32c6280418983652a6d216e01f80410e26) (q (ReplayFast.packedGroup 6 0x5534410497d858a24ac1df819b0dda58fa410c7b9003e1c2430c86130c4a188c300818107760f0c16281952e761cbc9e281f3321215ec33693d505e625cc410896d13ba29c453a94352d525e72410c97d15262784410897092fb01ac4bb89f1155e25fc0a5844d09ee0334c69497791d224d445a938f115a5e724b9cabb153e2a0449a8ae492df08844b0496b9e5e0a1c8b649678d1660da4b2c0a508c9258636b895fa6564d0a4adc5bb0e0e0c4c469495790820d7240bc6f30dd61bbc372989e840700541d2881706461dbc38b8141040653d4162851b0df21d2412d970485e319b417847d98cfe1f6236ec04b0db91f460e387d0846703ac1194135805204d24a8c7213191065e051819680e7012c039494f8ede4aba4a4c65b2f01250638294089277192cc8549358cfe523a495c71725b524960ac95fa81ab03ec06a4923847a5c5a490c71729d90d2e38b834a813f011c04f491f8ece4b12483c71729490bc634782f091f31c94a5e42b18cce0ac231ec7650c791f863b098188fb71ee4bbb401780725b62007c6e52c75002600a844504c23b12001c46f00121f840578003001e005a36ec0f30db91246956928d062a5824318838484070054bc783a50e2e05040c892b904024dd205ec6730e260ff433881f304060cec3ed801507fa14149ba934d017a1242477c7252cd922de27b85372a8221cc441487b802a0654b2e926290d342d47f581c322a5219685a81c91fd5216e0df8f68908706f485a482394562bc40c989fc903b043c0ac886490273c1c8a2846f2279202e20590a28fd705a40b3873e8193112426980c909451f4e774847121311f46029804f03861ece851849b21511dfe029804d228e3e5424d91408ed3005427587b10d1618349d882610eb6122c080870f31ba4ce2387c70f0b711d6e21f83fd0c4d1c3e0d48518832f005413f81968cb34b3ca1b826109c619ac346845330ae122408083e700ce4d749c8830e8ca3130425d8656869f1c5c1a7460f8c2e504a2f1c0152df101ce21280728bbf3cb47a587391e890fb61ea841f07d9132e213803901e6059c3e8446987aa5bba21ac36f02610e2e28094cd2dd50d36af895e309160ad42ec974e86231c3428d4283884e10bc91941f9914a20f4390836531ca0d5c30097e8825b09ac18a81f70e0e197c47988f111d622c440c8833257e4a1c145987528120cec1c5842b0496058c0b74075a2720f1c8ed4073806e55ea020c7b9317500fe88e8f850936446a01ec6670c325d6a01dc01502821c5c1a696130dee2312018c66b0d1213a400cc6150d79005e01c846f084e52b200ac015002e00fc02080310032177c4bb40198062005c3f580730e06005c018896100ea0064118846912ca10d4c5088dd2ed100c60188469002a183c4a88924806300544a8860f050611a400b80310e1e253a018c03b0c1e241c018403b80e6005401f80410cb2132c328403180e61bf4136860f002a0cbc01e803b006200fcb64960d11e223ac47b85e3114a4afc42b82f905ee0e1418886d5063e0c84adb8361079a1cf439f843102d2155c3e987d10fea202c3ef812d03f25a7c76e460f90b60bd403984690c1e286ca0789d106d225ca387c3bb2861183e42d826905ea01cc3318017003201d42f196c928662b2c11889e9082222da2f1c01511d623dc95f8857070a0f2c18883612b6d177e33384ca85070a0c2ef885b15ad177e0398469050628bc00b898d2f0e2802234c87b002901de479877880e7005438b803d007e4ffcbb78a29002e261c4fc826d05062bf442d8ad3285643dc577884706d21bfc30740718e5e1ebc9e24015802a01cc00a976f138211a400a976f13821bf403880772d9111a632d893a80ef23c44529769132101c600a807100e750ac4dc4071802a18042f189ab0506272400b801900ea180c4d982312ff10056bb78283002e01cc038807500ee50ac1c08015131a2bf457a836f0bbe18042f1935508d250cc4ad88eb0cda4afc46c93d7145d177e1418af50eb62b5c2ef870f0bc51d6ebb7828315fa1c14a1988f1114a5da450045e3807e01042f04015a85601d403983810bc6005442d8acb0eb6005c00a898108d2253c336943311d64afc46c93d714490056382807500ee0dbc3b485c9286623c4452877f0c02189c39e871f002e01c400a87b12c8225bc06d94b914cd1dfe3b4836f007e01043d893e48ed300fc02087690bc21da41b7868b007601043d8965f23c23cb4524847323f11da61b7801700e2005403a80770f62216c4bb86272c82036ca5c8a6e8e1f01d403b885b0c4d178ebb785e310b62b4a2f1d42b2ede2bbc1b7870100ea01cc1c08017130e178c51488d9108e183e452860e8c672294380836f1e49183ebb793db15c6183c300976913f1183e3998017003201d411893e68bc75dbc00b898708d224d44ab448d862a639c46c4469802e00fc14282f503ee4fac8af44358506005c4c686010c065fe44be441184da506a1d4c7072a910b1638b92b885130c54adf42838c66204c24682f505061c6cc35890510ae0a2429e89f8851310d420882890bc626aa144c8130c660a0c38d986b120216ec32f927f0cd209a417a890510ae206421a8285002e4fac01e803b079e0a3c0ec81bb088e00ec0208491051211ac234860e85130ecc4cc4283886a204c31982f504d2) (ReplayFast.packedGroup 6 0x4d043bd43479a662a8205dc1410e2e00cc01c803507fa19c428f8edf040a02ec4c0433b8ba211ec4a6866304ee0d1c558833b0e062b2454a85810ed219dc5294769a8ee4de453b860112690cee2e8847b129a0d1c5588663123209dca058af3067615cc3b48a5286770ac43bd88f3116221bc2e9833b15920ff452943478ba211ec4a6866304ee4b042808a77068e1c8ca0598870d9e1c1447e89b7251a60bcb178a22868f4b0453b85d108f61dc413b8037006a2bcc2c98a952f325bac205858b08360654905917520560d1c1db447b8ba209dc45d8af308f62ac42c99799152a4b0453b841b10d90ac601c82b1240921b601980370816162c905917505523cf223dc2770ba222ec579847b14a624643b4447b923200cc01c86610ae6112c23d886d10de227c47985d315920d6c4db87050ef522ee39188bb1562256c53b95b114a601de330857300ee0cea4adca4315922464c61935911fa294c1ad8a07136e124451148bb8cfa1c8c48c89f91446290c9998ac911fa4a3495684911d4626dc0c085130e2a180453b87bf15291746bb78aed0a8e1742435c4f3061a1b122e8caed04ee174454d89f70f721c4456892c1156e13dc0388afb0e461d8c45d890111fa21ac4ad8601137e251e1be89178dd6545245dc07126be2bea2e8c27714fa174454d89f70f7222ec56880390b7e0df457d86eb12de4d0c4c289010e9622c44aa92872a2a26fa45dc40b0cfe4de42df8a5915f611242c4896f2686261448088730942133c3dc8667315d174613b8a7d0cfe00e403380370c0218645688a9b0816162c4748935116a22ec55b88ad26261744317865d0cbe129452c8955019a4b944c2486b806e00e445888b90ba250d432e865f130a29644aa868f060a1ee430647bf92be23a21d9c58d02961efc1d947b58b266494b15478188166472388c6192d8919de9f7886b06750ece2c692cc867700cc01c844b0ae611ea15cc037006a624a13bc27715c21c443c0827715c20ae41d989b0857309dc57082b90e021c1c56d87b515850ae613b8ae1006e00d415c833b062a651215cc27715c220bc95f8677075e251cbb981fe856300cc01c80351e6e06bc813427784ee251c3318a2914e600cc01b82b911e623ac40c9271122e2ab414882b104d609a4364870503fe25ecc6189b130aa2b9a158c917155a0ae4479881904ee251c3318a2914e600cc01b829104d609a40ff897b13da0ac4c2a92a715cd27b615c803711e220cc01a89b106760c4c4f64917857223c441988f3103209dc4a38663006600dc280829104d607fcc1789b113da1c14ada42b984ee251c331929513620ae4556960f0eea1bf42a38ada857309dc4a39295136205043318a430ef21dd456185730dfa293c56d83fd28510ac61d38141007200d42b98a4f148640641fe8ac284ef0ac45278a43158609dc0ff8917140d0ac648b827703fe290c56182b113621c145148a730cc21dd4479886f145e15cc52442b1806e0e94191820d056245b213bca2914e60ae44bd868704da290c5618a35136209dc36586cf070a212494c87e1149d09de5218ac3057225ec51a89b104da28a45398687122e292cc118a3b11e61f8413b4a3b94862b0c48b8a3a9497290c5618a351362245c97688f714771dd4330827784ee293a51ac037006a1c1446c83152d090ae601b8035147607fc15c89b10e0a0c54c1c8a348573290c56182710571290e32d943327a2174a15cc917057128ee48b8a3b13620e94191948b15ce290c524c9f91559290e5148a73074a245c9ac8a0b149d28ee01b8705146a23c441995b513d928d638287752866198456191a7149d28be01980392fad28a60198039145e293c33092c114522ab203bc86f00ed28be51a84e308a656c44a3866321c62b0c2e9889f11e228ba2e9c03700721c0c2e94a35a5822ab2517d4330ef22b0c2b99477149d28a62b9844b0ef24d0423d4a25a47611bc79d4015802a5cd250dc0153235285e00a9824941f005493145db802a176a3e3c0150f8d282e00a90588aef00542bb4a07802a557a501c015256d0d6e00a835a86bf00541af4a01802a63d23e6c0150f990ae600a82b8872b00541ca49f9802a602a4f9c015301127be00a973693d30054bdb44e7802a139a4f2c01523c9277e00a979a93b70054a7e49d7802a4ef213bc01504ed274600a9742939300549a245f5802a17d24e0c015259526ee00a965c93730054b0849b3802a536a4d6c01529b126ae00a9650918b005446249a1802a49aa4ccc0152695264600a93cc919f00544674891802a22422aac0150aa923b600a88ec931b00549324987802a4d324c0c01526e925f600a92e89043005496f402f802a00ba042c015010904fe0af813e8a9f06742a7474988de3bc22a7c1a10a9e03fc082810701f2259c3a483c3077e55341cc82c505d64bccaf792d88e93259c2a78105020e03e4034807b00fa1eb436294050d86184c3238749058a24ac1dd83252b111d2600a89670f5a1b0c33586c50bb66424016832507fe501c978454f8e2e0684410854f0f5a5cec397859f0ea9153e00a81a112ce208438b83c3077e0b149e1825b033e55343dc87490eaa16a42a786bd003e199c10847498e925792410c0150e2e2084a61837502f64bc49e186ed077e1eb43ac482192ce186400f801b003a067c3dc897d3212))) (q (ReplayFast.packedGroup 6 0x7545c08587266a255e4578b328aef24745a181d51702251496093292dd62d745a9857b16ce1a0c392857716fe1984b3089ff13e62c7a2bbc91d0aed251e382961c923b0e0c16181d5077d220e38d946490f71184231802e87170c9410842c396660b0c58f86f516fe27fc0ea8b812c3a2d0c1618b1f10f60e2c5b8487b86260d8c0ea8b810e4e21ec47f8833107a0cdcada99292ad2078c11e81fb2b8e1fda43dc1d517021e342bf8b66871707545c089450716065443d857b25565de43308b528deb2ccc0ea8b810f0a2d0c0c985fd16f90b0e16181d517022d0c0c98b7d128a07963dc854703ca0a44a8a960306ea5cba36bc91d16cd07563d881d48aef2d0c4a2857685870c8caa283a704fe56e20eac6d716ce07542c98b7083ab2ccc39686d70af61e1c27b8595058607545ae8b7b02962dfc226867f081624d429b8601110621cca4c86f4912b037c06e802500f608c23d5c2bd0bca0884a8e8fa3290e037c06e90cf004601e407c814f221a06f483246d78dae2d0c59987ab16ce0c6c0a5895105de20ec5bf86fd31411b5e59993b5161a1e1c36b8b5d278a1bac4a3929b16e11b5e9da8b0d0f560da4a688b7b04421c745b386d70296255c45e47abae762df23a6c6010b7d0ebe85c965523f90b0e5c087330586606c5ae42c397020b0c5bf849503aa2d9a161c7330f565904a688b5d0af611345b384f71666052c39682c3161a0334c6988b70302062c2008b4329660ebcafc42c38e5a052c27b874d109a2df45a1836903160c6c1ac9557107507565ae895b161a0334343844d0b0a257c44b889511364c24439883d100a1294200840b16f61ccc34885ff04322ccc0a5872d03aa0b0a4afc4f716ba11342c2856103162d0c0c0895b161a03343b88b3302961cb445b840108162deca598025005209fc06f8155292635d458f89ff1225256e27b8b5d089a16143a68b7d0e3e1bf44ad85610302062c5a198552ae22c7c1bc8b3306560d8c489814b02aa36fa4adc74d16fa1bf45998895114a22043a68b7d0e3e13dc2c2814b0a6e10042058b7b22aa17da3a6c4f7089a161439787af109a2d0c599818b0636052c39685610e9a5fca4acc315070925362308a16928f2d9c5c087b100e22df42ca872d0d2e13dcb208b7b0d0208842c0814b06d25e441ae8401107651c49a98b5327de5dbc5bf491d829655a248cc24d0659245637c851707ce019a489c3130eca13dc488c14b11a620ecab4490d83e60d841a54909819a344245dc3650e421cfa456c8eb0ef1227e12e8263069d1f363908c688f8f604c56f47a98c224aca3b4c0b903711d66c6f851a8deb19a434587a90d7919de1ff85d38e26146a2e8c03301da155a286c0ef2df511eea0f88ae874b0e84afc86f506561f321c5c195141d0e1e127986c867709641a542b98db60e1a158d4392d46615a106c099018907962a3894681770e94bc782750646551c339820d2fa501de3b281e480bb186435e40418ba20cec02e8277017601dc2a8803700821804311862505721c8c1c598c312020ac4458979d148d0e2e3dc80770aa20ac44878a3309ca151c14885b903be021215cc0770aa20ac452f8071146624d451c42b18f72151c1488037300a077c0428913214225dc488404184ee02ec01b87b9057213ac33580412cbe0ac4967864b0d1e578c24494cf01824bfcc33918322ee179c8ae42b980ee291c32d85d3115649c42df8a5f147219f4a0842b18f7213ac020965f2bc6096434782a130bd02ee03b85472c5a243c3dc93d9007a1864a2182910eba0fecaf2825b25ed017e38685470f5e1cbc3ac405d86761c342a385d104ee0ac405d92c1298e4bfc2a3960f0f721404188813d258200dc02e8909133e267420582912c0645dc3ae825b06ed01762a387b900be164c2bd8501062204f4382805d05720c5451a882f24e24afc3e4891d131658bc14896030e96256202fc70d0a8e0e2a02ec05d0e0a243448e960728161984487405d8a8e1ee42808311258200cc02e8a2d15422a0c4ed840b035e3cfa02ec67d0e461c14280854700ba017c01b940b2666198447f857510662284ada88890a8648944ea89cf12ce1f1a1a3c4632ded02ee2a380bb2a2a0c4409e87b9122a151c14896030eba0ddc12d8a43007a2a9a148c4f3296d02ee3b082770b7a00dc27a8a890e5202ec4d287052a3e278a05dc5470282146498580bb14862a9a05dca89122a00cc01b803501760d6c52089390cc20d1c50a826b0522205495f93fb13c50d1e0a0850529ea0e9ca4d901d203614b47fb42b18676151c2e88277006e00e401a834708f62af4391867d10da5c9450a8aa70cee0ac44d28141074e407a158c67d0e4621b450a80350e0a0ac43b4850d12720eac80f46778e1a00d4a8a8517134a0ff44f1870514820c4c1b186612afd11ee19d85bf0c020d1c0388a6b0ba209dc01b80351512102c47488b5115a5e74553861f0832227c814434786761c342a385d104ee4b04280960f298e4bfc1888677113e0d1c54187af0b260e2e1c592c2868f102c1a3899f14721c1423d489f80663cec0d495c1034644fc7ea81bf21e519de33e87230a8e1404188960f258221b433b870526c21dda33bc033133a267c33b840b035e3cea436d33311fa4a3495687770d9e4a223b4c67d0e4661a233bc90913b6265223dc661145e) (q (ReplayFast.packedGroup 6 0x2cce59991d69aa75ecc6a985830afe33fa6a9cd070b12345a4adc16702b641f2409c95b10252c7e790847108e64772174c63f0c8e0ba24adcd5312b508261048b1e8607042c6aa430186060c0404240e381d2038c7a04d67ac5208e4192834a90f721ecb7b4d6581fa528a6accd651ab206f40e090b89acb432c82d81cb22ad127e24f923a9ac70694a2949cf838e07147b747cb939e1f2cb904d6181d203d47d347538ea6514a52aca551f2d297e82d8a5f22ad357e0ea92849ab703b407791bc8f47356c3d14d5d87761e926adc7a50dda557267eccfd2339127e24f8fda9ab341140e290fe9aaf4fcc1634d55abae02126a9c47108da3c0a6a8cfbd038642126a0d905225934febe39452887b10f4263c0d32db6131a699ceed03863b42685c1c321550e5e3cd839699fb0d548524aa7954e452a566c1b50366030c1db4a73959a33f40df8a7299fb3dec0de8f648f3b1e7432b4c8d9fc243e40e490ac90cb219487e4c7b85ae4c92631d139296a43ba62dc4bb32452dfeae081b296fb06fc7e54ae79f162b9c0df81bd1ec12aa65548b7d1f06070c8224b7d837e06f47b7484390864542566d0511f1e07248624a7994f246f24afcacd21a5210e42190fc90b72df44af885b218d295652a8b7f1ed9025e04b80c4986f46bc88781c520d130c6320864f09110e2e978838b06912e06ae0874e94c3011c5304b7f838a3fb25bec95f20810a96bcc8af2852b0a9414a4b7b82ce005a5b9c26112392dc61e38f1c95a32b448934b678a025e64a6998ec96bb0a5c1538656958718fcc464aa395462b0a155c43708310a6614c82aa96a7588c28f4b4386c6316a3a1c679091d1d063a086c90e85028605080de966746cc1e3913694b35b8452c4b1f8e2657ca156c69905d50a6e156829a88571914c0844258856109491742a383660a8c0da4b0da4f62c5a0b7c16102dd2bb60128aec95f700d401c80331dbd2ace5598afa95fb070c7e14a6180962982561cac31fe605748004ab381e22aca57dcab301ea03b47824af588ca2bce01397de872f0e5c37c445b898a10dc22d428388420a0a577c6e728052bb6014819a95d31414280988295cf3ddc0e1903a95c7071c7ab4ad195a2472222dc6970992131422d841695c3127c8f14add837a07148764adba0fa070481b4aa382c22a8a56bc0bf01092b4eba2802e95a30f1c8d6425380a2094c0424acda22a06f48374acb9f9644e40e19096959309241219158958b00d4b494ac382c605840ac9046923b013448e4abfadbe0312507c699194d1d3e3a78a0e957b147c3ac974901092ae655c9253084a48fa55cc42f0842492255bc25904be0d22559cab301d603cc78c4ab39dfa03bc8894ab195622acc07780e91d952ace78280e31f1d2ac607580f301ca3b42556c5530ae92aa68658f990392416a553cfe1038642b2551c16702b63fd2527ca4f1e9d2a8612c825f069d29be0a08a6f2a8501ce09880730fe9247e396891e953b077c0f0808495373e9c88a81c320dd2a5e0e591c2816f02dc0854a9582fa589a547c06b06fd2a2ea1987032b492a268028ffb03863d42542c3bf00e92a0e17994528d2b1a54c094a7da0fe43840e48fb894f347bc1e3914a94ef09f4a2a82ea8867014c219808494e7070c81f4a6f84b6552a535c035049a03c40b0950094cf14b49e54a5380a2294a530c0451ec5297e0e78f9894b7043c0a643e187c2147a52cd6df033504fe023813e94ab071c0e190b694a7274401781e72a95293e0e18ff89497422c524c1c52429291eaa383fe948706f483b454180961502520c10f0a524f2a51dc2e12c5128d640b95212a2928ce3359624945f0d544f84a2db152341a514c46d2d8128965128a29049a08fc8c84a29944a461412191a8944b0904127824b2311288e8c9823f2355285e16a8a1584a608c21d9c72507650dae1b5835902be1cfa20ac6fd06de1054b644a0fa07242fc0e18f748e9f1d3c0df81bd1ebd1e5e3be8797037a07047b5477d941e1e5c3be4a0f9ee240d40e790c893ff3bac24d8ec893db11c42378fce93c7133c4f18a252461278e238846d1e6902b664680ac93ab27544f18f4708da3ce24f1c46f08e248e24ead2371e8611cc92749cfae42127424c8fd8936f3b6424d8f3e8007109c001496b92d646c24d8c5952dd10e161358663322a0e124d2c18b27264afca8792768bb71eb42ed45e38776190a099c18b0265041e0bc81070bc5267e3319920800311b421380ef09ae21e443b88610fbe0004b6e499d8c9e19242634995806a57522ecc5d92e825b424c5c0f92d6e12f4bd849858a5a043cae4497b8ec2549a477c3150e0a23ba4bbc8a528c914d693683cd02b605a429a4797837e1e5a4afc143218e06f40e18f7e92b744ec2398f0492af1c9c391872518c5247607d80848deb1bd448e8945066240b4238902e928b47dc23891ec923b45ec238917e8deb3b8479583311e251b5e028825701090d5e3938356846b08d46814577a086070c7c042c398720c4c5f641d585be514432b40158dae2dc437a8b7f002a256c5a9401596ce1b5c5b882c3123a2d0c2bb839903021dbc0ea8b81128a1c942bf84f70f1a23f49a98561002a1134b9f8b5c8daf24745a181950aef07545c0857716e224745a1858712ae23fc41e8b3329d61c9c36b8b1e92af07544ab8b8092b7) (ReplayFast.packedGroup 6 0x17042e1943d1b193cee0808abe9d2b019c20f84271d293ce62a381389bef024470180f51bed3cde12e834a9dff0a84b264b7196e23bfa79ac5e715253c96037806d321d2d2e5a58b889e431a2c78640a18d1619ac25d94df01413c666e698f6897712ec34684b32e661b0a350c6a12b4d3c5e333866b2b663abc3624f138e2e1bb4aff4f119302146a717c76d25cd288e7178a228f3b1dbc1cc879c8143195c32880a09b6b36d47888f850392411a788c1bf037a3d6a459c8b330f92b9e39c925c881f108420794cb09b9216e42d8ae708da29ca787d903222d3c3636295eb0d853c2e28095129e0f1b1434486269e0b544c21f85188a3b1b7c28e4edd816a3b72781c71b2c861cfa442c427110a137a77ed6d70d8919d633a97e4856b183427586891dc20ad2307c60f04613b8632393f489271b0c3628689312d0ad6362866d09265c2415a460f8c1e08e273ac5f132d911fe23f90549b472f6c73a8bae9123186c9bc448fabe2123c44883a2973b14fc9b784dc855f0a741578656971b2e341b78b9c893f3bf424f4b439dc2368c5a14efd893212747ea4237847208dc012807b01b53bce39393b726d11d463a891109de3140428d4be197c20da460c4ee19b46304276fc1651fed3b7624385189da30d8c1b78c649d971c6c1b7831531125772764d27327813b169e0927330d53ac61558eb091771c0445d4ec38ec61a1413493149d7b1bf4b2b405d8cce017201ec03d1a6921f643e84de9c8f13dc7234bbb889a4c6a5dccbbb0afe160c5dc40778b7a1a0403b4417805a105a636cc6d17c60da46104e7d8e4a39f2394c7290e3e352a759c6fd0e0a3062758d2d508353ab634095329d4b0bd4134828a9d2f13ac335848e98db0dbc6364e9389d660aa748c5470b6122362b092bd270519be337888c92c31a0c2058961057e129273ec7271cf93a3e37e8c350e0a353a636cc2106c631b2743c269051d3a161b48c389d032d540c98b2a8f1709b43c5451d8dd6147273fc6fd0e7539f638d8c648a4b1bf42924e79899e11da73bcbe9032630ca73acb9f03262f5a739d85d1a1d39c6454932f2aed39b638d986a9cd7442c20c452586361494c514e6999c2064c6254e63a57e608cc474525b0526284292883b12a139861ef896483f30c4c0fc48f5913223d4ab54e5f889a4c7c80b48fb86c623ea72ed211211614a490a4e578c021efa724d4330eea198c00a497b8e0a25ea723c44d28b5391613d98b09c871a3c720c3052f4938fe71f93429c7338e48954e3fa51e0e2271ec6450c961af271dd92d31ed0f86661930b07c1385670a91369c7347341e391ae9c67385c85f4e2f8482092c8c54e2d852a1acc16c830e9c5704f40a08376937726ec2b74e139c2644ca30dc61d0c360212714c6450c961b02022c04b008a3f5a713cfc921da072484a4e258a3210eca894e23a97e4bbcb584d9b8cd6366a710c43f0dad387e15d80272e25385670a8add95ba40e270dc6470c9a1b0270bc1cb20952dc65b88f169c2b06f484a4e13aa5243a2708cfc9212a070c89b4e0f823600ba702c65b1bfb1c0cc884dfb87ba3aba6fcd257216a14b49224df5821e5fea4abc6eb0a2d229e2808310811f255c3c4408d811e02344534df38206025a6f8c1a30a31363e3318d8e9bdf1bfc6f24ded8e0237926f5c6fd2a7d08a613c82289bd3191c1754de58e36582c39e4de3ac723abc3604de18e1a531a6efc6632b79377613c95a89bb74a3495683849bb31b9437587549ba7580c3aa4dd1820608326e7c44d28b6630a6dec6a31b793736322864b0d8511ee1b4847a9b9731c40498cb69b9331eca2b86c29b8f32240c98c4c9ad3019c239846d1ad11f7632486410fba1af26e2c71b062a638493c4dc38d165e926e0c17d0ee536f635786569b77429485d85e720c936e6923925f0bce4692569caed15e604745694db78cd611644624db5a06e3dcc0e190bc9b671a0c9254db1888a11043604dad9b5a44d26d7cebd2126070c7e34dada12606f48754dab9a72626c69e4da7888a1104362422984520baa6d2c49110a64aea6d1c36906de2f7a6d0cd4f1996024c64144938cd6124a6cfc04d00a613126cec30706120212185c30b061a02126cdd5e30d813666335986e9b2b4afc117449389261b0a6c8c36308f5363e32d8014825b23cc096990c9b1b6544563469b88a60b6c34d4d8ba8920b6a16cc2cf05b2195a6bbcf931aee42cc0e18fe89b1303ac0728ece95c73f2c84b81c921dd297e3be8f8d209e0724861477d8efa3de40e1903c8efb06fc0de8f628aef1e5c3be8577038a2b8a4e7ca5f139e587a6c2d25b22a6071485a400381de000a112c4210449282e1d88a0a85e300941784d839eba3e1a3ecc7650fb136060778dd89acf54746b34a8f80da2a3a3cbc1810f2d2a2e32d8a8a9aff1614c594469883e11a22f6c7290bd904d61d3813494b71654bfb4425885e10924f7c15914b5176612e85d887e711541f947118f721c42149c68f0525241e38e8906918b1bdc462434d8ce60d32112c0ef04490b8e38282e293cb1db44f246798cf227ba6becfeb22a606fc87e4d7ba12643ac0e592269af33e948334d77838a071c7b44d6da06635b48fe4d7380ea46d240ec81d237135be38a94490ad935b619891809ad75734238812581de04926aac7132c092d2e5a580931675)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23ac93888af17350a3e51983e708a63a5c05487b1070a4b0432f867528662a2c47988eb0c0220649388d9905e60a3c1338637130a1dbc5d38bb128222e9233aca3307e20f9c3d890a108a63a5cbb7868d0cd60e14a3b92c1175e2f345e38bdb0ede15fc4c2809904fe00bc33a88ab24e222bc5cf4675850a4a1c09a8b94870b19d414283852582114cbb78e970f862f343d8977d17b519d61c28a5b09c2114c3a186751621296e96096a314b656c4585977d16251f0e335868d282e1f0cb2f43859c5e0e14a3b84531d2e5a8ca1c857b177e38c60c5928a977f2f540c595b131b62c4a1c2ce2f25822f3c34684531d2e5a8cbe28bbf0e4a15ec3c688fd251a4ab41c295b1161538be2298a5b2d463a5a716c52d0a52479a711c6fd2cb1377677082ea89931a342644d03a3fa448c0e2907e815737746ac4089811202aa307cd030c1e161c6814e1d8e2e5e5a70cd4e32caa4bc270bc66d10c13856bec993f2f760d2a706c6670c361af2705c6270d7938262dd870702ed381e1b48313066e37fc0a493ca9bab199c6ea4e039c8626eca2893269c03198c3308b5086cf16042c28d0086af0e9c9e1424386ce090c1ab4dff8e42559a6fbce811679197632e866500293776a5189ce9bab099c32b4dd19c8a2312237c58d08dd183e2c7860e9b9736344e742e5a8ae0b940ea4dbd9aca273a6c9cd8d270a273a6c6c0fd28e5362e0c592d2807300e471744bb807212ea3cec0390f3935c601c95ec8d4300e435040a1807202826b4c039308d357e01c8f12855f00e41574d53807238b2677c0391bb9339e01c95a896bb00e45ae4cd580723742669c0391b792b4e01c8ad28d3700e434d42d980720b62668c0392bfd330e01c8d5e852b00e414a4c5b8072316a14dc03905350a6601c8298941f00e45074a77807229da0eac03903a9083601c820c890f00e42434651807219424a7c039129d329e01c958a986300e4b994be18072329a149c03905252dee01c939095eb00e4ba24add80725cc250ac03925c526ee01c977e933b00e4bac4515807214524c2c0392e7d248601c8920813300e404c44ab807212aa16dc03905b5048e01c8122923300e4b61491380725c3a462c0392cc922de01c95fc915b00e4942488580724cf2430c0392209195e01c86568df300e437c48118cc619845ac46938d2614da3eec717040a209a3c5c66b2cc51d5e323864d0d791bce0aa86e982a6008c03c80d88dc735242058d288c9f372c69d46418d1e6342108c3f5042113be2778640872f00e43b583968c931cf448c873e8c8334b42c08d3c8c1f163467c45cba6ee2b2a2e3c7050e0630122e2c71f06d2052ca60835c8abf157c456421d843a17aa2e1ca532f251706992803901f6362a277c58731a913362668f91038e07147b344cda15e453223fcaa918f6318a129ce1504a62b74719446f8b1e33fa220c71b0e7910d638d95ae8157109c055440f9da22f82206ca150c1d0fae342878a87d338ec26243d5a4c239aa1d2d8571c450dae4dd93a284a7070470b4251813611fa11ac72106d505de3968912827f1dbc1d241398afa22da093c161086902d6211813e81670c9c46240a5814a2bd2033c423130900e601c86490c82019c09c40ab88de03bcb7f8091a742137a033c5ab0b521af479c80390b5616a422287dc80733ce403383e7007201440298f25015604e42d380b50166119c0bb8e0d09de0244b488d8c816700e405581390b3608d409385a700ce02cc2398d71015600e409c85a71e723c94320864900a6171c35f42358c92014c327804d099a3ce4792804f1baa364c74e93bf1d75049e79c8f2500a6014402785c31d6e38c474c8dff1e6902ae79c80391e4a014c026806707ce192432786f30c8230c44ce86bd0f6204e4703859d015615a4059846d046a3aa2059cf390b82170c52b8a510c062932055c04d00a6267403383e718623ce47928eab1b2611b43ab8a36807302cc32481390072169c2cd84410c8213cc27286bf024e15249b182530c921ba43cf80ab0c9e1bcc2b4806707ce17042e18ebf32a250f49c58d2e816700e479c81390b4e65eccbc40918122019c7508b7b1ccd00e609c85c30b8a330c01c8ea700ce0f9c61881391e72192432785c10c82170c0598e0b1c06380423686bd0b3a130c704849919a633443018cd4816700e4753806707ce30c409c86490de6170432085c50dc6024405985b531e615242a287b10d824d8c6ce996b04a235a423681af1cdd094632786490986019c1f38e8d186217042e182511d560fac70c425180ce3cf443c886107d209441ea8e9c87d7172ccc18cee84a302ac32786f30ad2019c1f385c104a23a6c745938b19cd094632786f30ad23ce403383d5110a0fac70e8d530932180c20740b3807204e42ce881080733a9c03383e7186204e479c86490c9e1bcc320997b0d8637dc3d8859d015615a401c8e031c12109c2368f3d10f22164b4584c31c020f5424c840d0afe333a01cc1390b8617146618f3902721114c8782570476170c2e0997b2dae37dc753806700723a5412880b308da3cf443c88610faa0fa40b383d51cb53a9e09c8e079c0e024475c85b52d163ad40338ea7084e3a641ea84990f621374055887910b216342064eb98b3a3ae279ec46d09bd171e02885c10b8e563c6c644db84be136a6c6c06707ce) (ReplayFast.packedGroup 6 0x5c4c7d3819d0392434a11ec5a3238616a48df91bb084608ce520900b03960674869409d813a4452086c02d2ea902760ec810d12be02740d291b0813b4704086906f201608f478d81d9153607148e1895f2eae46f4152809d10c611c4119829b90ee137a11ec10d20de07148e181d9153646d44af8e4d01ee5d7cb5181a32d725acc17082df201646ec8c58557047a459414d809708ce121c40e4557821a41bc0ec895f1536068c805810f038a470cbab91bd054a027443180472ff50a96210842723765abc8dc410d83b2548408691c3038e07047d390d3236a0474a4d8d63023a526c0ec945307262fdc152931d28d6146428094d3289201f433b44b387b2572a093c5570fea049c9c4410d82aa5484011810d0232047486981bf1f4e46d443186e9096612f48de91bb009659540a9900b237e01e406b82e114465b3a374c11d21a606fc3748fa690c7038407980d9096646f2410cc29183e15cc602460b841a199cbb1449d80d601fc0408a9c87df056408780e7025608ec3fa87f9104210cc431888f238a46e41f7860b279111a67f58fd308d23f82112c471044902c68f78f2d23c202c47dc449989323ed48f6849b23cd126624e8fad09323eba24ec49d15c11ece71690788f271ecc7b54301a9c606ea0f5ca0704ea0eac45f81eb075609d445f939b04b2030c18081df153a139c28ac3f709150c061d58275117e4e6c12c80c30ede5f3c09e84e709160fdc2888515060216c42dc879330592d3e195818d2929281e13a83ab0186281cadd4b0f8d1e275c6ce86c293232a6449a8ab4923f13cca024911ae761a2c39787b92886166c02e48bd8b0202923c5c72d12210f262a3878b07922d3c311862509d61ee42dc85af153a067c85093290b311e2e3dc8b0f0e5e63bc3dc868b0c1a0f24b9d935b169e18942cf81a90202030c18782cf1db90f265a786230c4a186430087b909d61e2c335944f0e1a151cc0297e31d2e60f4af881d91b9a0bcc5df872f31de017c4c8897306c205e4a4881412a2a153c0dc84f529260ec41e48a7113ba29b45068a690b761c0c48f43c9917a0f244a58aaf30ca07fa45eca8d1426619449b43c991d222f442b83c8977f1ee427585470b5e60f433597e30b312ece0808efe969f2d3c3dc84eb1c7a3a5c1be8547035257925a7c7b9161f13ac99147d984d21f62585c19510f51e8634c87a0960711140428263267d2b5e7d183551edd296e11091a4947b052c6ff4a398d2e4cc4c898cc0934b44b4bd090e526ee350245bc8b7262d224ea95844d1126207a455c4e50b2a16d2430d1071f3a070c83047eba87633421b8c7eb06e20f3240dd4f328c90a2e331928310360a2a41acebd325d14be297852321611f9645b8154845f355c1174771af1220d41d4470987864a02251c4a310e65f721dac3b50e1118f61e585db848a03c417f87e52da90ae695f818b057226921cbc61127ce59ccb8e42f78d3258aa055c0a52ede338a052c39719c202940558c872d9223c447588f7107a4afc42b98c71895029605280ab0ee2196c3318cdd169e0d0417b4397814a28fc0f240a58156321c6008705014a2d3c331826b2f0a312a052c90d19ca02ac3b58771014a26ec17b40a5921a33943d88c01072e33842ed93c50149176e4868ce50f6202ac64387050e66312c66f83652f7e2ecc3a5860131422374c7240a598020e5c670890d19ca1ec40558c872b1a336c052818b06f20dbc8704397921a33943d88a3f0e5e176c2a3870b0b7e0a443118c0f2db61462055c90d19ca28fc3d8868b189602ac670872f00e250b43da85db199a2ecc66d8cdd0b76196c31e8b4f0cda21841cb8c010e1a151c2df860125c2120c66f4397af1e248428189648157243467287b118961a2c51c8a3f0e6e0da445583b9176654345a7866d10c228f452d871706465e3c17c8ad72f8e392c70e9509040202ac4cc839695af1c5c5d98c4b147e0d2cb1482012326266411092dd19bd296e51e890d19ca1ec462583690e6e0de48e74a3d921a33946258369147222ac1dc8bb32a1a0eac5a748ab921a33943d88c4b06d21cdc45591db074e0de251cc90d19ca28fc37e870319c2176c66e490d989624346438e69147e251c0f28c00921b312c0f18c01064628fc1d3814129ea07941018a6f2a1207eebe389a083c71c9c382831306c6173c486928328661dd431493331de623fc4828149106620f442b95b5066e64a495d824503c607ecae39600921b1c9c47888eb11ee20f493888572ad222bc0e292ba8b9f0d8c38296c7079618a4b29885285f3055408f8e1885ef338c6438bb304da28f451f8a39189643dc9768905121a33749b58ce505ee176c67042f784da43dc95f8851108e229441e831b0a7a1bf4c519769046a0be417b85ce921b312c5d99787190d22ae3d89202910b23dc42b88f310320a2c48683ca8f8713dc2c089a4856f0c2c336827507565e3415b825d15ad1d0e0498bea8ceb16342c78b5a870b1c041b78f02851f568c1c2947708a61a34bb787b90f620a3c3a186751752221400a4743975e22145884675a5825dbca1f8a3307e2114c74b838528ee19d4ad88b068ceb4284346866b08a61dbc442898501322c2c5848b0f162609fc27b871b005e04d4581943311e2203c582428fa5825dbc3d887b928ee0a3c5e98bcb17aa2f045e8857f325e)) (q (ReplayFast.packedGroup 6 0x4ab4ab09283141a24cc1d594cf2732111cb7a87088d2b1cc434a47ff821e08f23fec36f1b691fde029804d009e297a3f1c6831bbd1e0e3d898fd0b661d560ce95e4893f127c92646e98b1e161469e456daf9a2b6c0e281bd21b9155e30897f88a830da41b181388a630f2c9be927a8207040c062450d9036236226bc6fd250649ec59544a38e2e274437c447f8b2615b42b5864b0dd658fa1eac593324a0f521f5d1e923fa14c483f43d58b261ec4b15963f0dd60de42b597af26ee473c0d08d0287671a14c8b43958b1e1a0c06684a284731a9c561422ba9c606e20a8c2ab2bce1d5209cc4d7027230cc0a8822a827308e4610813917f20e5461a83d525160ecc0c08c192f5623f49569433184e4ca4b7b8c07088e192c33083eb17261184603866104723084280813917f2164460886831bbe2c8c60c84d7137a247c2ab874b0c36166c09e8e2487ab163460c43b38472308409c8bf925160604b7543958472308426b859314725e64a688c19083630449ab8c2c847308e460385730cc204e42af8bf8847304e45fc818b26e60ae447595612866212c613889928ee3064be48c108273054426b8783186608e41d58b230cc604e461a876f07aa30840ca99271832304423787252f561a0c480966126121bec36687032aaa14046138b93072a2f9c1c783b30df214e439a95e529c662440d5847e87ab054426b8783186604e461a85410b0e23f499a92ad180e50cc613937928ee30643008c11126a61246164239937a276c610815109ae1e0c6198139186a161c28688fd266a4ab460392152866309c0e8d4770b3104e626b89bd0ec204e461089f90b260654591856d29a24ed4331844717ce30b44128b928273135c1ea951917262f9c0e895f918321604396814b0472165460880cd0272100420594b3185908e65f38b9309ae5344616823914b507460c08c1926ee135c1ea8be7029613dc2c09519172626f43748b2303d6301c225963131a6226c06380cd100a30440e885951eb91ba613482f52112224c98c43d587562c8c3b784d702a20f54abc8b9305ea0274bec868b02a62b7460c8aa90cee0784603830f04c2597a1eac4d702a2069c1c98643183230b433b8c072fca30441ea840b243919deb18857311e9174622e933b0d1a30c4a0b44d7a6ce4e5c26b8c070ba230842c393350a19135e26b93668ba34d9c2e88677253e2fe233bc7b7186619dc60386610ba25e644de89df02a2250c5c989e518221a0c6ef8b2318321c942ab94c50b4e13c435a86fb298e57d41ff46dd8b1e4a2a33bd4d30ba3164c61a85d109ae301a2e8c593186a16446088c19268623f4956890126121c9434185a10b3a1edc619876d137a1984280855717f2276c4fc819516465314a1995550df6309c5c98ef1298e0e5409e83fb071e367448a95ef0e69155e392868302a253144a18ddf0e062e4c5918c270d1e0c14af786c11cae30b226bc7b71866155c26b8c208aaf1edc61984eb0aae50cc61395c50aae50cc61389bd018222441fe85638a922eaa2abc8eb24e215062c3850c89af30642c6850109ad14364578be689af53e49558bf903024a2a265d0d5039641c2234d13115fa423a20fd0e1038247f21bbc70129cd0aa689c8b7d21dd0a7e5c081b2814f1c342a587590a323764053972e82271b7c4ab401f80da007c7dc8fc1053e0aa40898fc100a63f640278f6f021e2aa456583930a660fbc7f3433f88464f2a154c0531fb23f040d08f83009e3dbc0d582a91ea9044e7e080531fb2013c7b78113035606847aa8f830553072c7f785a30b3e3f847f384210a5a5aea14fc3431ea9044e02783831f82007c7dc806b00d201b40378d971552273c5658a590ac60ddc1bf83bf0e2e0cfc39786f8803f01440278f6f15ae11a400f811309ae3d52089c141003e01440278ad71325007e00f806d065e132c7cd820f02260aa47e0411380da0cbc00f84cb1f36083c2348051009e2b5c7d182411ede05740298fd903de3b6401981131eaa27bc3ff8fc1053e027407685d10a82107c7f897551fa5044e1978ed900da007c2658f9b041e0a142348051009e2b5c7b7815d1fd614347cc819d1f06072c0898fef029a1ff43ef8d810b463f82286cfc1065e01b400f84cb1f36083c1b0829f2cf1132e0278f6f06623d547e081ab034a3e640de8f8288d3013c7b780531fb214b42988fe71fde166c28687f5009e3dbc23487f71ea911a67f0804f1ede014c7ec852d1fce01447d1824102ba07bc2888fd308d2203400184cb1db206a47cc450d80a63f647f08051009e2b5c4858f6f0a623fbc2968fe71f4609040ae86dd0b3e3e6226bd58313dd12763538d52882f0124a4643ef8846299a152c4391cea17c420b423382d25e7a07fcc170b1a309204ec09d01fe561c83740ff81fe0272045c08b07dd03fe11982a52382135c8df80ff201646f421690d303523c6c6ad808b08e20fbe04880ae81ff0a9486991c102b2044c11991bd02561fd43f184d7237e16bc21693cb0a5a46ec2ab91b908da143478d80ff2e22358424e83ee8aaf5abc0e48fa689af0a94869859f152d0aee23884d7306204aa152c1a1236108f6ae797188467168c2d491c3237e08f48dc8429046508f62d191c30b5246fc726823d07b20a9480581cb1482434c21891c5090212bc57a81cf05763e9a152c23d07b2) (q (ReplayFast.packedGroup 6 0x47a218bc0131c861bf4391804d003e013c39e95973232126c856835512c6093e009804d0437033400f40cb94f62a04ab7890111fa22e4956943314e2591453a80cb325e24cc721896d286a2772065c6011c7a23f49568a8114f6438c93d8a36807f004c0298051009a269c06584c50f96491c8d29251007e29d42f3890111fa36e445892ad0c3229c41778a8129c21c0c32d85cd08da0f2451b40cb8792014c4d380130042013403780cb07d218641ff82ef0436151c38789d4843729745288e511499032e3c380130196166208bce410e120f02065c02100de151c4538de10b720674b7b83ff0c96017201fc7c9270629d2009c7b9062e004c3db8af080270c5c12784d30efe1ee42bd87c911fa4d4c2d2806b00a60134027806d002616443db8abb153e63dc22386552c9606040c58a2b29260e043fe89c480270c5c01f853300260da43db89fc807f1edc540401389a6093c2bd877f0f9223fc452832f062e1fdc3dc89011172240c39185a50f7a235c43a88e90e7a1d0420184070d9a1b3c01f81690a7e221c3f8813102d214fc447806b008601b40ee832d047e086c009837f009a013c7db86b71af1004e0e181bf0196045c009403f80d6014c026806d06fe00fa3dec4d3049e1ee42d2806b00da0dfc0298051009a013c01f88610f7a179c83a47f78f6e246a299c317049e134c3bf87b90af61f2447f88a50e4616940358053009a01b43db8a81138a0e041b794650a6600fc3dec05300a2013402788610386179c7d64317849e134c3bf857b0f92203418b8a69081315ec2c88a8d21424cd451f4317901a093c269877f0f7215ec3e488fd255a19f439183170ebe19842048591156a1bf4a624409a4f629ea18bc80d049e134c3bf87b90af61f2447e92ad062e164453d8a3729f664bc4994317901a093c269877f0f7219f42bd83170c5e111c204924b14f51026029804d31ed0c5e406824f09a61dfc3dc857b0f9223f49a988ff0f0e1d8c2d28053009a16648508a5731ee1bf432a8a45121e010c026804f09ee592c0c087f70312062c0c28a730812135443c8a092a9e1ef418b949313352036269824f0efe1e1c24a880d0aa21662406c7b90af61f2447e92ad0b4a203454c881b325e24dca7d927b147d206e54c857b0f9223f4956867d0e461e1c0358069003a006c026804f00da01bcc97893f1036066c50c874f2a7a0b8c1e0938f068226a240dc8fd255a64bc49f83ab103602ec19189071555206e035804d009e01b41c089a906de3c3a406c57b0f9223f4956928d0816203455a87f7030206547518a26901b1efc300840b0af61f2447e92ad120222e4035806900da01bcc75880d271e4de493d8a44901b15ec3fb8181032a4a2c50e937924f628223cbc64b299d1dfe269877f049d1e4e4bd8a308eff16942ce806b00a6013403687b70f621ee45808af90a9e2a1c552840b0b32583c1c089cd0a660dbc01f81c31f59153e2bd877e89a7093c2bd84d30f6e1ec43dc854f150e2be4580877f8b2242843bf8aa48a9f1ee43db859d0af6014c028854f31721a2430886010bfe1b7c375879314f62a044ee86fd115e5644bb44793804201bc85094b08a9f29d456f8ae50b22428437e8aaf1526559452844d3849e153c3c987b109a61ee456f44d395d6134c3db8ae50af622a447e92ad286649ec563937914a1134e2bd88a911fa4ab447f88a50e3616942ce860128ca1edc4da8ae50dfa4a0c269894a8f27093c2ce857b00a60144a7287b90f261e5c30087b70d1218442ff8805101a2b6408983e71515203637e86831152379447e8369255a50cc4f54805960227f456a868306d237ba3e8c36f06d2264a3cbc05300a262e23c9c9f502962a623bfca6528c62b022a7c24f0b4a167402980510f6e1ec43dc854f31721a2430086110bfe1bac089951507ce1dfc2998af115162b3a3bfc139139a264c4d783692b55153e2bd8aeb15be2b9445486fd11fa4ab4941894b0a6626d4269c3b109a514ce0358053009a013c036832f06de0e0483b907509363d6a269c02100de0504be7939f148e1462127c7b10f6e093c299880509a62a942c19359121a153c2d88e910a722a6437e871b115223fc47e88a5255a1cec300937928662a422a7c053009a2a942c1868300d601b40ec97a711fa2414860928d255a215cab08a1313c24aec4d194eb29ea153c1bf44d38f6e093c4028053009a013c2be879309a61edc402824f0afa0134029804f0f26052c5024533809a014c02788051602160c3c98a9f09a7160c2268053009a013c9a184f711fa4d4c2b08797039216ac7f1424f8f6e093c5808abb2dd620340ca8547104513462058ae4849f1edc402824f15822a340268053009e16243c9849f8296279a127c0530f6e2014026849f29a65bac40685ab0a8e14cc47888eb114a49c429c805300860134027950514ca2a9457c871f0b161f4437e873f1cfe1e4c3bf84d108e2134c12781c31bea3b540d18f528a6720342a394d30a66299493d8af88a675bac4068053009a131416e8532901b1404b7594d3004201bc2d8819d2a251f460268053009e1e4c7ee923d0fa214b4c3192408a6706040ca928b0a6520160268053098a2a1c540880514da5bac16e8181032a4a2c5064805809a014c2628a870f7229ec37e871b14d215fc27b9463146e5ea447e9353251a) (ReplayFast.packedGroup 6 0x16f42b986610eca19fc2c28e5f057e0b2c4f042c18eca01340278a75152627c44bf814b0d0e03346ba8e5e8437086c4b682691265086e026858504360afe4b89463130509de55d8aaf127e29b45228e0113ce25d43b082690595093e55a84f7153105ae4708a7f29ca1dac008806900360084036806f09ca13ac34585fd0cd24e1c45984650cae189c24e99308197014c02880ca803f05ac008804d009e007c12782770b3642c40e1914e84ef05ac127804d009e273a127c04d003e004402785a30b5242c40e7925882d70044029804f09ca13ac5438a6502d6168c55294a124dd05ae0b58661009a007c29c8053009e093c55281fd0ae62b04b0789cd03862aa46eb90a5032a14ac2978792849f014c02794a71549045e08b80aa844f2abc2058a6c83fb014c0278df881971844c5c4013877e2b2a008c0110026488406581fd204a014c90e8421009a007c074822710f21372113c04f2e06425a0fec01100264884029921d0842013400f80e9009e425c065822703fa486428892250a5a057c5ce422781d2136443b87df03924a5c87781a31e6507f62369228819700440098053009a007c910849b2439017624d81c32119010e2b98d8a807f15cc50989371a6e2782008c01300a60134008857b098a1f2c01f857b2e760b74543403f80a601342bd87cb098a29a416e8a870b02089c5364011802600fc065801105de2a02008c0cb0026004402181fc8023004c13b80110196093ca72805d1c860ed4044cae5131208844fe405d80260044065824f0d160174a72806b00d2014c010806d00de0f242fe83ff157e2a7c572840b247e013400f8053093626dc0449234849f004c0b5c2ef1601032e01f80110026013400f806b00d20084036806f019605ac54380cd131e1a3c72183c900ba093c532416b819600fc009973b057e05ac1c1804d003e01ac0348053009e01b4037859314b2323424d90a5039243d20b5c68b00ba014402682c10772390c6ee8a1d124e0bcc0b58703250607649bf42c18d160174b9d804d003e03344bc87030792164c4b4897128c225d215fc053134e29d40098051009e0afc506942d12da27741109065029629a215fc0130d160174538943311d60ae43da8a6c84ef013400f805300a2467424d91a08197004401f80cb150e2be4009804d003e0144066816b131e07643478e431bba2574179937f325d032e01f80130196089e13b822714d109de029804d0b261f2a0b5c04d00a6450c00f804f154e070c24d90a48197004c01f816b0196089e53d89dd029b01ac027806d06d2052c1bf907e8197004c01f816b01964ec430094e5029a264456f414da9ca18040a689e7126a27c20a6c04d003e01ac029806d06fe05320b5c04d003e01ac029806d153229a41bf89e1029b0da420340cb80da01bca728f210ed61d84026801f00a6014400d8021009e11940658a9914d202ac5468a930dfa1124330857328ce23cc47594852726099c2ae86a1039236ea065d4e500a6013c0658a3714a2102c852811782962762065c01b00421194a728053009e032c5368aaf0816127c85240cb8d1653943b5946328c24fbc53d8adf0d961c0c44b867f0fc23754567403f8022004c6cf803f019616542a78af88197004c008803f009a014cc7b845d07d2428430c80cb14ca2b0456c870328c22a92065c5951b3d00fe6cf82ef0b2a2c02008c013009a007c0358053009e01b401f801131ee111c32a845d05de032c5788abb2ade23f49a98a9f2c9606040e4818b1456524c1c097af20fd032e850804d00a663dc22e868d0196013402998f708ba4284ab7814d148a23f49569353088e1a346cf87870812592c0c0992f022e24ba0a6c8fd255a49ea065cab514ae4cd43e4878d0e321f1a008c01305de0042021c01305dd004601f8013009a007c028804f01964e0c48088ff11fa2294008816b029a010c113849b215a46841aa89fc844f014c028804f19fa27f2021c71b255a22c434187630026013400f805300a2013c15f82270c0239fc13b849b085a3a7c8ce8cfd048227ac485865b008509de0298051009e48fc85691a10a5a38d2113c6830ec6014c028804f157262e413b8ac70b76196c1c38043215a28bc8d04043809a007c02980510086013c074849b092e42948ce8cfd06f605741608226857f1bf445c8013009a007c036806f0bca189c15f8e490026013400f8e43019a25e215fc6033156126c929414d802600fc0b5814d15e1093e1ff8abf13a9004601f8013002207f657881fd02d7014c026816b003d07f61b489fc8023004cb22803f00222b7c37e81fd06d227c20fec6670d06013400f806b00d2014c6f284070c021b1435e87730d1e144c8294011807e004c026801f00a600440a6816b951e101a0a6d38311fa4ab401f801306c2093c4c18e4312a61f8c94a8a2729ea04e2008c667270623fc4528901117200fc009804d003e01a403686fd062e053400882bd05b20c3c300809d057e64620a6c6831bca180416c4011802651fc39186672c8a1724026801f009e0b6430087bf2b2e39fcc8c849b02d642b4a32835503fa45f4b849237002221741f640118ff61fb4008814c83fb07f4403892285b301a4029805100da1b1471b8e3d05b20c3a18bd38311fe229401f8013009a007c035805300da0c5c300851307021f44203d1ef0936)))) (q (q (ReplayFast.packedGroup 6 0xa3cc1a8de52cc2180432d9379175117b62c88369173116465d6976f0bda2ec42c89835175e0f245d28ba10e4a14ac0f28b8e8b2317b41e08bb1174a16342c887b9245516462c885ed17622e942c68ba7051e2e84bb78baf266a5eaa2f6c5ed00e22e8a2f6c5bf0c021ebc3da8ba7174a24d42f181fe8b9b0f0489c427384e641220b5c027004602e40b545c9a9c606c22aed7eb036d155e07e8cc287bf4fdcc2892ba80331a24278801885131ee44d386130d1219b470b93e12cc60f7c278841283eb1bfc38d831506de3b2c6e2978b05126224297816910a2236c0fa83cb28ca03c4304882c851709ac145437b8c42082cbad422f88920334343826d0ece0bd43329555045e207c36c837a8aab3b8408399308a9f1c147034533aada509493d452f862a18e4a04435b86b607aa295c7050cc25312273c2771e191366326864701fa22b2269c549009d128e23f94830b66067477840118022128a268c0111605029e00880a683d700440f544cd80222c2a250c011161d127e0088e0c856f004415b41078022041a24ec0111e21123e008848e892f0044448445d8022186a1b5c01106d5115600898a6881b00446e9440980222b4a1fcc0111b390fce0088db68617004418543ed802221ea181c01106050ed60088a9c83cb00440f2413f802204fa101c0110405065e0088196817b004405e403b802200ea004c01100110e560088c0e870f0044b0143818022286a1b3c01112990d7e00889f286b7004450543438022280a18bc01106bd0b9e0088a0085bb00444fc42d980222792165c01106b50b0600889de857f00444ed42778022275a127c0111391089e00896ca843700442fa41fd802227020b5c0111371053600889b2819700444d640b3802226aa052c0112771022600880b2810b00444cc40778022233a037c0110aa901b600888ec80d700444c640698022261a029c0111301014600892f6805f0044017404f80220212026c7b100430e9c010868b0c1900861e480110646522c345866b004257e4bc783a1081a5f6470a86552f76155c1a58259061e139cb3497090d79008601087170cd61a2c3b5839915ea261432b8455009a1ccc49d81230282294a026c0110ed61a2c33583990cae115457a8323291619e4008866b2fb25eec978834b02360964017830f09ce081403e8e0a80430c8ca45868b28624e049f494dd0c8655d447396710dd6028c2ca80111c2a5f641fc97bb08324bc41f98e0e803f07147c4401b8d16195a009d2592942491a008c01b0022139416e80690042004427584e500260134027801f146e0144b758a6d0ae6518c92d87b914f5007e034802100221394009801b099e01ac029806d0d064d0c480887300de5bac03b844926b21284113801f134e0dfc4f391fd06d22ad203bc01300de5bac034801109d6006c267806b00a601b4522844d2c42294400f89a706fe27648fe836914ad01be0088013009a013c02840698042004427584e50026006c026804f14d202ac9ac8a8d2dd601462d085a31551008600884e52ede006c540806900420142034c589153d014600884eb2ede29742728a810892006c3418787099e014c0288789120221cc250806915e22a7c05298b901961804402406980a6269c0528a9e80431c9454f401d8e3659b2009d76f003a004c54f801b002200842758068804300840c0801b151a065416e80888043006c00884e1153e0084034c5731219004e00884e500d20654009801d0302006c3c380110c1e01bc03b8a6d0ae613ac51b407780ee0044226844909d6291203bc01b268623f49a98011099e01ac026804f00da592cb108395155e25d434a89e706fe2ad495083692ed901be3c3860f157601dc54040698036004c008804d009e01a416e814d1c2216a4037414d80361e1c1df406f80a6013c90d90950a5a488a034d2c100d601a4036806f14b101de7239342802701dc0ca8012822f0f0456540138022168c2d0801b0f0e01340278012814b1344540408994264a2c54f40778022006c3c3803f89ca166200ec01d0022168c00e8011009a013c2d08868803b01340278d77003600442d485ad003a496c2c382dd00434b04546401d80a6013c2c690b3248614b492a401b80220134027801b0b4216b4010801d1aed00862758010803b007400d8a6500422b042b987b71601008600d80110b4216b4026804f0b4e01ac036801d099a1ad43dc8a5515f21ce4b0783812fa1007e02980510d6a62e200ec7b10037007c00884e5007e006c2c9958d003a16a43aa401d80d6364a00dc03f0d16004427584e502d61dac034801d0036008403684650336374470b80a5011201da052c051009a0ee4173408980221cbca18973b0f3a1aac1be403f8d16004427584e502d601a400d802100da00fcabc847f08ca385c06280772e76168c0db81b30686017a01fc01109d613940b5804d009e029404485770b5211fc9c083bb00da01ac1bf94e50ed6006c01084651376045c01f897315760d9c9864117956a29ec513824f30ca254a01fc6fd022e2a3401f80aa822f045c0a689d2822f14940fe89d90ae6279a044c08900210296008973b0113168c026804f155101dea72827700ee2b945408a9f011217b203bd4e500ee2944052892f146e045c4b486630fb101de330857304360b0415f896d14d201dc44b9630857f) (q (ReplayFast.packedGroup 6 0x3948108159006a011c0bd85a90b3e483c90a921330c2072c07c90e52406599c0cf972b078a0b847978495013a465c0778471000208fc9b69209084210bc90692172aa65bb48e7916d12d60032075d12d0006422c6a081c52eae4852072c0e501ee0394075920f0006422c0e585a3242903ae07580e50b3e000c0f740eba42210b40f390e5242603ac797808b88e203bc04540d598f60b8406a809c83df4854072908b033a072c87241e7833a039207bc19d21c903ae0d480e581ca44b404a921301d63cbc07b85110b3648244ea920f084e58dc14d40f7a25a000c84585b9134a5d5c07b41278966482207bc1bd21c903ae075912d000606f484540eb83464392072d12d1496000e001921501ee44b40e0937721c90256079920f01e203ac072809523623cbc7e084e1052d025673d80f101d603948d88f2f1f820254b47847d090a0b6a090c47101de6034b7d40f7aa42484400192151b524394a8194e30056048481080f7242657843fc884f1c4a119c55640f7800654842d740d5847e465a02cc0e90b46483a001d5872caa0354906912d054e473c0b381e7242203dc0f784bd2d5e387cae094e32412483c797812700b2000a0f7c0d5241a079c90880f7225a0a9c0f794e3024d079e06a920d2bb6439421b912d037e4c5c2cb8fc081ab44b40f395db21ca59548e781bf262e3f04901802301aa0f1c04e41e7a9c64844211912d00960a9cb2a8127a04248448968035239e0f1c8d88169024e473c1208247232e45b40f392fd24050a9e07980eb01ca483c79795351f8103de21683d92b96483a04ac09501ee035c414866d105209c473d8912852f20a473d8297054e12ac182968e8baf17bc75745d38bae64221ecc423085248341ec9208824b0494ae64211805a084214ec64d053a08322e2c24d01e2039a253c42d2d7507b61ec84af09025c1c2f881ed094e195a052c261014904be3dd87ef025d16f69009081039e3eea2cbc02b2d6d15f6713857d039a072c7af457d9eea073c81c44ff8b2264ba0ccc199005d0cc649083be819f179c1ae4061aa0a4c1caaa400d808e091c1988995124a01843fa800d019d13f677b8ed903863c22232c1a909151146a32949f24f5113e33685490a8a169c18586c088070c14138988a87c713ac1e48f070c190d6622784510f750bde2c098e885df0eacbc642798e4e23ea10fc453129d03fe2c380fe843b0a040c8839e83131c14a8340418f6201020a8c14b12a21b6c2e24145a0aa11941f185168193620c09181b4801f146c0078518808307e403881f9008207fc386854709050106177866105ee05442f2869903f21cbca37857b0e6e01045088c3d192a328c395867f0ae61c2c2df83610c0215f413c965b11e623c447586db09fa13fc43988b9107a4e4c06485eb043a17a41ac9827043e100c0a28189260915f6381891119490bbe177815119550bbe177987c85ef0bdc0fc42ef8e1a07e20a8c69903f21c342de82ef2c561cbc2f281510ed61f9420590a5029630fc3a6893485df30ecb158c9703ca2fbc0bb87050e0e327c53f8c9883f30bbc0fc43d5aede331a0fcc3d503f20c96bb78caa84f3519c1928ca283f332a437e8279194615cc233854f187a1984a3390b511e2052445281f903fe30f465483692ed24d948fc860527960de40a0903083f3229437e8c3d2c82534464a857b2cb607e427a93652fde2fc21eac7b107aa09e4233854f0afa1bf4a83827908ce153c2be86fd187e0da40a5853317e6050418b859716824eb4c9795e511e214e4c25457d988a32cc0a585732169153ea71952102aa054c40b851b0a3200ac040951087ab09e42338cab0f62311c0a58cb507aa327c2be8cc706d2153c38b8a350b2e53440ff8eb11015165e3d8831702821c5c34c876b20fe5bccbe385972a2a579428c850307fe182c33396b5141e0ed40d94597af8e5bcc2cd9705049e635a2a7ccc7188e0da4655814b17f60de438081770b7636fc65e94e32a42205c2e943d59956331c623858102960da42ca86990f621394a6896e9115616bc22d81e103be561c2a282d7093e3bf483e4279864a1a64470962b04f20f52192c2f70a9e09e6b0781410e2e164c1c08613263a09e419282050c8a07c41a793372e09153e17b85970bea32745f78c3b0a66153a2fac2f70bea32a461e8bf10a9f49ec4788833107a229445d98e50862153a2fac5970b16164cac687b10dbe1ccc75893ab03fd17b62a2804e8b234cbcab7428f851e2e942c8976f175e1bf42fa8bb10f621a2c2f682cb04e62e8430c861382821c5c2c9960f0a8a2d9a139c3b1028219b438b84eb0c1a597c06197cf08b20024139849c8bdb5dbc5d785910dfa2c1c94188f1114a17d45d8868b0f620a3c5d2871f0c262e842f6960f0c33541c5d345ed914a1644bb78baf0dfa2e9438f85390bda1cfa309c60d2cbe0984300830f0e7614e414845f58b225dbc5d786fd051e2e942c6956f11fa4ab49418b07059650cc5d4428f8b222e3c1b785f5174e0a3c5d887b12ede2ebc3458ba50e3e19dc5d0860d2cbe0bcc3009465281a23922fac591051e2ec44708baf0b262e3c5d2871f2dd6534c5d0927b11e2229493c85390f050a3e2c88b8f174a0a3c5d392c11746162445488ff107a55b45cc428f851e5dbc5d7428f974a15fc2c88b8f06de1c0438f94611742) (ReplayFast.packedGroup 6 0x134770896725f501360a083232a9601341d0827b176606c2026c32325e201340be954b007e06440dd82a117665f5406d83f8809b16e401fc085028a013419d85b3007e02ccc174145810a0c8c27883b504be096c1d099310aaa3cda042c5a10d7616b4042804d1c721394125860e82131dbca2880fd16f60ad2042c04d06760c8c1ce84eb0d6a1c5c04297991de2531c1a285d6810b1a8c357876f15ea13ac2728717028a334c0a69514809b1ec40a08323010a1a2c026837306764bc4b7981090176385cb6d851c82130dcc042832325e25f1caa5948b02121ccc3759053032e1e6c25692fb2ce2195414099312e120f940c6802e832f065c19d85b28213065c191868b009a0dcc3b7978f0742191c084993119aa110ca2997c7072a06c20cbc0850d160dcc1918351033a04ec1d095f902125e3c323855532620d2c79b83b4810b0c8c026833b0e2e1dbc37c81970196053428187b1275a080400d88c51e2e02140ce8518840312a44b2408586e61dbc38b83230df20134065868b010a1ec410082f328a65f1c0a089a084030c8ca45876f0e2e1be406583730d1602143d881412a96131404e41978166141c9d697c1032e1abc2b3801a810b0c8c38b8e17010a0804acd97928697020c221843b0d7e54e43a3834a84b70674495825b25e10426191810904be39121bacb8905ea2f621b9c37306ea04ec9e1437384ee0dcca17433b86460504978954b02fa096c13b425f84be0cea262c1092c9913061c386c4897b050433583fd26f235543ee86b508b2014a25bc5831bc912d6b0c94a8895f0de48fc44ab86165e92156c7b10caa191425083f900f6630406c8003055912660ca806e890b06841d142edb1ae0f8a086c10d2da109f613e8a77133a0bb222ac90917b110365ed80cd1a250ef6a698f0a86fb18fc6f4431198da131424c8ccf19f2341c6848c570a6630320bcc27506220e840bc81a90b564e7a188c19f02f10c065a1858518d9092e0ca97c08483092c120918680ef01dc45e8cec85d7473483881cf1f5105e613a988482eb36a418041738996473206dc66b2f79006e3b5801a814f02ac2c58cd880ef163405540518f72014403b932280a301440b985470f7213cc27886b908aa3764188407782e6014412f87b900ee05e471580a680a3014424280db00a2151c3dc837d0b7e376436298c132621bb4af284e50b46538c2b4819d03560e8430783bf1c4d036e0b9805102f2151c38687b9079203e41c3840d0d8a044c27884e509565ec41ff405182e6151c38687b9079216e42d984f309e21394255800f02ea0e54028840d12fa16fc6ec993102260ffc01380db0d1e5c3417540dba9c6630406d83bd034a15bc2cc43bdb0b65c6c0db83bd032a16621dec3bd320d12ae386866728865ad402895e482e7151c3dc870b28b257943128173027a09da0b9c1730f72516431184ab264505ce2a387b90e165794a2c86b9264604140b9838689570ed431287da89130e4c55444858c4618941da448188d211c423ececf1dce070c7804439861662b221bcc5f086e345c21c85fd1a3110e668d81e303ca03fa21bcd1b18be064c651878509de10dc0f180ff074e000221bc7b709de346c3dc8d170c1e13942bd8c5f0326078c65180ff08670e9c19194f514de5c14a8485b0885310a42c3858d16c910a65bc858116dd01b603683a0884f1c9427b94c911d61de4314862f295d10863d893b087e71ec430643d984c20a44c02830f076a030c21f9760876f0edc00043558bfe5dec2fc43278cda505c6e1859885b7009cc404265829602aa10ac21504c90b360d38aa8856b037434688ac808719842258042854f1c9cc3d40ff8f0e03fa152c76d0ba1029e03e80a6853b050c3d9429b87920ad214bc32707e5075626081d4824f1c4c09340eb810603aa123c647053908fe38088c282d70ec40b5423d8f6222aa113c6f11abd04d65a7813483fb210c6d641ef8b1225820f6cdaf0e9d079e3708edc83ab03ec62d412b8cd61222093c3fb08ba4aca083c00903fa16ba07bd1db244a1ce491640eb8e260fecb3e85e081ab47e45739256812b153430f875c80cb0b549924059896a075426c84aa801b167c2d48cc48007111436b40018006422c0068001225a0a9c5244001801a038400092110006422c0328e5d0a5a483402c8fc12d665c4404a40598002000c0328e5d00b2003204ac0e503710036006806580024844001908b01ca408408781591cf64f2c095842d085210c421183d90fde483c9049217241a12043fd84af13de07b48cb83552406473c2ab81071a81003600092110006422c0729021021e05640238e5d0a5a483409587f5001a5b3cb568127241d0036001908b01ca4084087815902561fe444787f510ce0004908852d241a397473d80650a8600348968095239e61fc1258241087246c48cb84b7054a0b34350409580ca08ec0bc8095242e09348d881050866168c904920f1e7a484a04ac1790006422c0729021021e05640838439241e262c1138fc11e5e08f4909400d83b200049088003211614b49068e5d1a8206f425e90e524060354a434001800244b404a80032116039481080471a8206f48729203078a02740068df5000244b4001908b037a4394075920f038a48546a08421084e4834b579208801b08fc1229197147645b2000c0032116))) (q (ReplayFast.packedGroup 6 0x353236dd76f1a251b66bb78cf68daf5dbc5c546d1aede2552365d76f1a791b1ebb78be88d475dbc60d46a1aede308a34ad76f164919febb78c2e8cf35dbc66b4669aede2ed231fd76f19d518e6bb78c528c5b5dbc6044625aede3242310d76f16ad187ebb78b108c375dbc5bb4619aede2db2309d76f16c11816bb78b488beb5dbc614436b81da4f1a037c06f06520dac1d1846108c60cac01741598bea421c0ac901c8beb057c76f45f18ed2014a2b8c1072639000e0bd800289af2304a438252884313ac34583f304c210821f2c7b12c810d2e35286b115e909febab972b0b7104d6bb78b2f1672014459b871f06962cec2fa8571026a2ca4477953d162a00543c684bd11fa4ab426b413586962cec0288b37165e1c7c3b783e5165613ac33584590c0a2cb4a3b821f1466261458283f104fe61ac01785f1026a2c52302c3e51656581c598834b167617d40288b37165e22a422688fd26a6592c0c085f1162a05041d38273036917c6bb788fd255a23fc4528b3900a22cdc597871f0be2519430093791c910f96bb7834b16762cbc1f28051166e1c7c59c857316624b041af8b2d162a17fe341852a8ae35dbc1a58b3b0bea2ce40288b370ae24b0459688a911fa4ab42ff960709ad17febb7834b167617d459c8051166e15c49608b2d115223f495685010be20edc0a084d71aaa39222b8d76f06962cec2fa8b3907ca014459b8b310ae62cac275866b08b215c41db953d000200543688671040a014a2b8d76f16720f945988573165613ac1a586590ae2329c2cc81068ae35dbc1a58b3b0bea2ce41f28b310ae62cac32c8599258d0d2ebb78b3907ca014459b85f1165e1ec434581b1166215cc59584eb0cd60fccb2f84590c0209841a18595165a0eb41a5893516522cd4010873300622c541bc884d00fe0ed41b798fa83631a2c3d885012582164c2fc84a30f4a4c742b885450a9206c22fac58d165d175634197672f4d0f96bb783e516762ce42f885d50c521dec47592712f562cba2ead76f07ca2cec2ea8b2e8be35dbc59c86fd00a22cda2eac5d5165a17c45988b392b5a1d7c59b83c9165517c6bb783e516762ce4597872510da649c59445d5aede2ce41f28b3b2a0a23f495685f087cb1ec42fe85d51662164c23f83e5034236122ead76f0baa2ca459c85f5166e499cabb45f5aede2ca459c83c90bea5cea2eac5d50bfb1ec400045d5aede1ec42fc8b31165e160459c83a7162a1c14a308b2b07922cdc1bc85d48bf31ec40ca847e8beb2cac2bd80428be32324a7095772ad6005459b962d165517b62a08b8c8bd71c5c0a080530a3d17a6347838707f21afa1dbd76f076d036e347860d060e5d84275866b0e1e036c2a484a084531a3c1fc82288bcf139434687b10b2a390c6ae45e5aede052c64145e18e4e55a2172cc550b760b922e8c26b24ed16fe2a080708b2f1d0c5fe4569a54a1e32172c72d05c90b1e34282c685cb1c1c36340478096011c29b405980b20b922b3d56d189110e6344804f0c2e10e22abd6f72dd61914b854555a2520f1c8e5454d9596521c63141c183824372144c2892231152e732878a8a8747e48f784711e5905c60b884b48a4f47f4870855323f1041e2da85af1b9a38f40bd81068a3b3cb48fc847323c1141e58f97db23bd0db60ed836d079910de2c68587086d1386b4b81fe858f1c6c99988fd251a232c480930905ea0b1c26cc1bf1d89132e1b78dec896b4e14256d4e3036512a69a4878c84571ba468485871a2501fe0a9815500fe00ac014823106a905d60ba822a8887014c173813d026e1c4c017805307ea145cb3785ec838b41cc88c81c523ad10ae1b48f0287cb36a4aed85b2872b1bf43b3862d25925b221b9c3e709690d2e3e184f70a4223acc4e4345874e0674139433b8d324cb2168d11921ae06fc7d5429d853a41e483e852720e90abe41c956c855b435cbe591188543050416242899f56070c839428183823dcc86e81c7217907061408f8503823ed2140c1bf039a4482139c32306a1097e86e8fb5039241f212dc251055d065eb5182d12b820c140a6c985105102866e38ce880e331840cb814d18f21ec40508c7507925cec03887b5189e15ec62c8c6b2c62225c984887300863104a168b9b2aaa35fc00a840b051231ca125c7b10d16164c96084a3263a5bac3d285490a8a118c1c981b1855a0eea050c14d18f21ec434580a10c2631ac2c09463189e09cc0108015188264bc3e188ea81431cdc0a68c790f621dac5f2837906de00040d89587034241fc23f90e118d6062c0e581c928c631048fe8fb9189e55e405041b1829a31e43d8868b0ed608f462c858b23fa164c6359463189e6014335860d2a421704c7d414d829a014463a414d836231acbb78c77029a1bf4627956518c106c60d88197aede31da0a6c14d0b1a31820a6c24b18d605340cb818125163102125c3c918ea092c27f801484970d6c7188c4083634b040a68181032e310436e8c58829b053438a8c5918c21a0c39281b1298a1984c208c4e8363363ca624197b24e0b740ca8c5918c200540a686832841053637d86fd0e0a31d45f2960f0a020504b7b854b16a50516a6780c3085502ce1058127009d013601f85b9028202cc19192f1007e0134362889f2e0902ce01f804d0d8a1d4c01f804d01661b0c33593030e2e050400740b3807e) (q (ReplayFast.packedGroup 6 0x524c0d683790b5e041c74b83df2b0a0aac18887cb1686149a1efc35d28f600321d7cee126e21d5a1aec7b109ca116c2d742ef8a920fe2152c2c30f621bb415286992ae20d741d782ef26590ebeb9594751ae50d76152872f30aa0de2152c6ed05860a943d8835d0737172c154435d875e1ec4376835d0b460414ab1830f04c21d5c242839a86bb0d743d143af8f620ebc6b995870dda0b0c152872f07be558c04e91db0a8217b417a813487bf0d1457143af8dda0b0c152872f06f259541d783452a5d0ebe3d88aca86bb0684a8d42ef8f624ddc376948b058651d40d08aca84db0aa4ac38ae284cb538caed851a809b0e9c02642378e5e09b43d88237077209941778b6a84cb1dac397826d0f6208dc1dc94690b2615ec37695710302380c30c8b2f16ca1bf41b487e923b602ac0108378846f1bb438c872f0e6609b43d8835d0f3609945978b6b16d22c241b48221046e13942da81d907be2c6c1d38351074703942d74237965e2da4584822116b603343d59193046e3ee21aec7b104da1bb416182a506ba2c24a3e8b5a86bb1ec439782efa9ba0de420791da85871ec44d842a7978a033467f42a59036521c1d1426d84da1cbc152836129ea103a152c2850e661cbc15287930e161e243d882f504420274bec92d72f76464a152c7330e5e0a946328d23178a0bd41348680854b1bf438c992f11e2229439e860111ee215c34587332a1a0f2c5e182f327b61ec435f8667178109b639786ed0772522cab883a703420de420787b128d24ddc3d88d730b2a51d4c7d42658dda0eaca778795000108fe1df9124843330e4089c0ab00a2323c10c8c8b1d0a09b464986252b2607fc38181130e4e1d849608c8909ee15fc457952d11fe14e4452880f2ed22fb430094d70282034caf2972284330864647871102250866312823f167a198c10c871704da324c37e81130e4e4a0ca05986911e607fc31b867b1032184427292b0847f086431286fd04da324c28986012d2e18440ff421984322cf45f686250dfa044c1368c930d1a13942e782f32e9e57bc30084e084332fb4312929511e220cc452823f31ca07cc30085ee822702ac3128051191e1bf41528c8b0e263214132811303fe09b464987c911fe25bc3df828f0c02199c2ee81f3054e0d0410c42a78c4a1bf4452883317da0b0c3fe8365117613d487d8338854b09b46498c850d061c9c13286250cb61c0c1369661192509961368c930b1202aa10cc2a71679044e1368c93190a1a0c312936911fe20f445285f3191e1bf42158e852ed2180429c826d19261c9c089821904ca0d72089c68927ce17eca5f811284db1ec40288c8f015609b4645866705de30e4742814b0a961e6c1d785810b1632241528c848a97476cb2a909685df09b464587b100a2323c31280ab278a63f4ac68c850af6322427b82ef325e2cf40288c8f0c4a1bf40558761059630e47428bed06f20b0c2a542ef815613dc3458051191e1c7c478883d110230e40a581510d2509b634587b100a2323c055826d278a63f4642857b05de23cc47888b9107a2204c7581ff02a230e22edc3b515510bbe312865b00a25b24647426d80a2323c31280ab0e6607fc74293db11c6237445c92ad31d664bc64285e7167900f6108864f007a07946124211807a30941d38211179e0c8cc168b7905ea1b2c331880d04ce2214c9780511a75084601e8c25074e00fc1088ced0cd6087c00087b90b3210ca108c6cb04da198401e8c2504f6524c0c68191074e0c8c00094f5028229bccbf82c529ae07cc10883e7005e08146fe8d3484db00f41018c24807b1b2c01e8b79065e09b40f58ced0cc21c143ba88f111ee20cc42b8c7106c656d41e581f305e60bba136c26d06c631c2136c6cb0e0a20fc318877511e220cc65b849110a60c54a5d826d007a0f2c1e689410bb60cda41fccb7062a00f45bc86cb0e0a256442392ed11ee1dd4a1986611a6a33b441980bc807b20fc4788833050a31c41898363075234d45bc86cb0cce00f469d992f11e234ec5a28c70807b00f45bc483fa52a1b2a01ecc710d961c1418983632b6a0ea40f9803c905b0c4cc0a46818d021b3ca8645e58bca1bc23a4d0a70e92426a3f3c7e7085e21f2411d0ff217207247f740e583560392410c68b0955207e307881d878248aa072c5ab01c9073e0a083b680ef01dc277401f839e007a40dc27b29bd205e96096b928e65bda0bec44502fa013a406c3c32a89202e1df8ca70785201e01280290b8520163a7872b834e641a340c6810e5620fa3fec7612a6108aebb7822a86235dbc188440daede10323fdd76f10411fe6bb78e728fef5dbc74747f1aede5112371d76f0dc513bebb784ee8fdf5dbc6d047edaede36aa3f0d76f1b451f76bb78e768fb75dbc56647d9aede63623e8d76f2f5d1f1ebb7943e8f875dbc4df47bdaede270a3dbd76f15fd1ed6bb78d468f675dbc4fd47afaede27da3d2d76f188d1e76bb78c6e8f275dbc633478baede2e523c4d76f178d1e16bb78c9e8f075dbc680477faede304a3bdd76f1a851da6bb78b868ecf5dbc6794765aede343a3b1d76f1a511d7ebb78bfa8ebb5dbc69c4753aede2e7a3a6d76f18b91d1ebb78c828e875dbc6a4473faede31fa39bd76f17ad1cb6bb78d4e8e475dbc5de4715aede2f6a385d76f1a491bc6bb78d2c8dd35dbc66546ddaede) (ReplayFast.packedGroup 6 0x583a089d433002a044c93d8b4683fb06040ca928b167e4a8409a412b826a078ca9d81388227217c59e4039817604bc01c8b5916de14040288b8924f623c441e8135169628f4c178b26807302ec097885f002a50cc47988b92652534c5b792c116c60f24c5f866b17120f9ca5f98eb15162e143008689317257647948038817702ec089803d16ca5eac47e92ad2866005414e8e012d9201445ba4115aada04d2089c0bb022a2dbc089867716b1044e05d811508520a746c783c917125b2447588f710ae4e4c47888a5110223cc4398b6f0e3e1bf400a866b09d613dc29a812b07ce2a2c3018b850d12044a095c3c9171219ac275845916de10a4b12976102562d8c2cc81fd01be111c80b8b132c9603346bf95251f7e3f442008a29035e3d4a08ac587052e04541e4829d002a50cc47592712ade5eac5b5429d87fa5d842b180c1092d0a5e2c386610ae619dc99a8deb001a4d7c2f98b68822b161cbbe80bb0ec22cf449680ab0e4a5eac21384f711fe23f44828051106622044529353255a215c5aa853528661bf4b6480150c5618bc46a8561022a060410494eb052d0826a32927906de180421883cd079617bc0ee824d03e61f5c19e41fd8cd61a3c08941f9a23a290c86c4113b05604d205dc1fd00a2082412b87b1017604d41dd81130cc215cc2af81f883fb0144188820904ae1ec409780bb007e0a9409a854f275a15ec000839303fa15cc0558b55074e052c37e829d052d07f6432958503f90c463d893c50b2a0c442d995e503560002188c23d0f624f1401f82b90dbe0f942ca869704ae16a4072845b07c20b5c6e684c284131ec4345860d032200543d8868b2cbe1804306842115160f9c06d985f2ec107461b48134832319c41fe80db17665d8205dc0bb025f17e415c86990bf20e042c987b12c56074401694d1147206049bb9913026a106ca36812f022702ac5aa8525022504be09a86610082548c97688f72d9200345af8781170502ee09a80bb163a04bc5ba868b16ca1c14ab68533107a21045a8885511ca19ac749412f817604d458e8705025e23c441e8b1d2ada2d92097c9111c9102ee09a80bb168204bc5ba852516c904be09a872f01762d0418d8717065e24e449e876b02821eb44888d8f002a1fac5b28703029660a4a5d97851ffa13ec27c818704de04ba05dc3a70bf9021604294eb03220d140a094f5086606ecbe380bb0b3103ae026834529d5031601f93c48177079c062402f8ce602ec5a79479041203ac1fa83b5005e0644b354301861a32c214bcb1d0ae62c5a05cc14103be15240dd95150172014a0f4c66d0596050438b830b29aa600c0b58053093a63cc0f480bf157a1344103980083d32bcc0dc41e7828213ac14b954b14de19ac346947730ae5894adc80c107ee07a4027854903cd014e0a085030a0a170c02942e98d8a174c361428798860362109c28704250b66764955080ff01fc7b742c3892a0af47e288c1290e561470942b98776095a153c4e51c85092e42288c8846f124405ec8fd271a21149484021a52a04e2006c763017a1d8c0c5800d1a560084654899f178a199c3f18cff05b25df468b40bd9a3a0084654800d017a34aa0c5c00d1a5600846548763031604e44a38c6483172dac0068d2b004232a43b18237178a250c32d8661031508de0108ca9001a34ac3b183411a3a02f64a48c64801b1ec405e8181004232a40068bc507122124984800118ca178c6918ead2f7e2dac1d8840e801b1a6405e802119521d8c12b9377001a33fc1108d1715e6161402180ab0c1a108406d965f05a60d0c3ad879b06a908861258593263a128c08385a91b1a360a006c021017a4f14375929b15e616541f284e5047a16bc083800c83a31ec423f418b9a3a4a6405540bd8f6200846548763000202f41d88b6b0cc609ac632853b27f61b3438192ed1a3a23dc3bc818b004232a43b185210ae633fca3b80aa817b02f42bd8139004232a43b18c6506f2103c20f8da4817b02f40c5c47f1a2d02f601087630002287c7598139004232a418a876325a2062c15c8573297620bc055865b017a3472010c0211a561d8c11082a7074e0d7c11b8d170cc631940009779115e02143819335086634740e880aa854f1d8c09c81e318c908de1af8d170ec62dac05d978f06b634740c0950b0155088621b992708dd00863b187610bf2095c3d8803f054a345cc0d8bc518ca33fc153844d004204e42078379062608841d58b6b0cc61dc44128d1d0542348a110cfa918f65614a294021854a00fcc0d82a718ca2f142fc8d170f621d8c1d38323046e0084bd18d671a4602ac11085731f410aae01f87a6854b0ee412b42a18e260e5a136c4650a31095e13687b10ed6380c3d082a5076e1baca3495150b3615142a483f904da1a64bc187b10c861b0c79086c504ae0ba2136c7b105864e04c77826d1182521cac28c6284db1ec41cd859f0f6209b43aa839a853b375c0bb42378f621a4401f884d278a0e9c490979506aa58a4150403f8f620a943cd83b9007e16cca9085b51b7a356201fc2a52b0e1e6c3d882370e661cbc2fc82ab09ca13c42d4841900260a741d3803e853b0de4180829c85570a94ac383b90f361ec411b87330e5e0c44b33834506ba0de42d782ab0f962d0c1f5431183c217e415283b90f361e643d887330e5e1bb4a4a83af0742))))) (q (q (q (ReplayFast.packedGroup 6 0xaee0d08000812b025430642b9833a167caf2429989c6366472797e2804364bc01042478b0e16045e442318b06373a114d799077902e61d880b88427031415c420f810608a2100c565040106661dc833a82fb1e1c21b416d8ca6091a093c68b07e50466040812681af1c94394409f8f62520a022c26302f900160028044801f1c34007406983320fb2032c8d906de591c01c83cd079609143fa81dd10560bfa02dd58509ad015e1a987dd0ebd015627b8365062628f40a5883b1b7e234a025d481243901260348ca6800f287c0db4005813e59540038005112a001c0028065013e0b8402a8b32800f00140039585009244240028007264a037c8c380230092027ca4d804a800f0124003405581f205b41434005809201540028007800e4662002c04900aa466400283ba80ab027c02a82e101ad015604f96552b0e05540148a171665001616a809f000a09ec02a82e12af90156002827b05aa027cabe80050092001e16b9187000e442404f80492caa012e1e3918e800f561c04f400585ce125404f800500aa015c02d804900965a8c06b919b1e2a001c258919f0356402415d91a281af046406b802302a9046603d8079046200a40a74007813e0bb4b5182e707221dbc16a80490096466c78a84bf096212e448c82e500f601e407d91872caa0124866809f000e463c0a7802902324024107821322b5083e3b7829906ae083a172c0492212027c06b802329364c5c8c782e50d6216da176c04923320b54194809f2e3e08c2173c2d5013e0b9c062950306560e72173c2d500920b9cbe182e123290b9e16a96a30b92027a062c7b101890b5616a809f023a36a498b85b085ab027c6d48049009612c46b2919b05aa0b84a4e8b3285cb0f1c8c342b38f6a1b5c0fb8352852f1d8401e84f727de2d6460582e519e107560ea85c085172b2caed82a884e3474c21691d084db121cbea423f84661d22008c7350021029e2c680a682f7151c0bd85a90b565eecbe3823e849b15141da423f8d8a130454a42338fa611cc2368eec84170d7c1084205860e0fe413b85450b71062e34780db0c1a597c0c5868f01b61834c0283f705dd02de3968053040a1bec38187f71a8a199c05b829d001a209cb8e8cf507f6187433b84a1007a1524b0742058d1e0934029872d00021dd447592bf040a0c5409c83b1002a232c2e88181007a583c2a4854507f2155a102c72d049a1dd447592bf07060af4029962f17120c5c102405384663324396824d047e0af4029829d19ea320410282cb016e003400a85ef27f6376c300861125da22d46a588f711d255ac6888573258200f2102cc810e5a33243fb87750a76628447888eb10a620cc95f826c816f0b2c0a0829d0cce1a3c102820b025a09c427983090d82176405b85ea84e30b9c22186ef01322bd40d9412d83be078405940d18376100c50f40b781a202da029c23f057a1cb41198cc915ee3514381943311e223ac47b8833257e215c0298139025a09b609c8cc9190247cc95d95232b6a18f441640538e5a3514381823f0466332402980150a763202029c1410e2e61643368271060a0ec4180816b056602e40298207157908fe126872d046633245ec823f2eea04e41658d452f0e3202126c72d0cc2196c67a829d1a8908fe1198bd90e5a332400a8375047e07cc6409787082235146a586110bdd08fe331828b1d4a1b3c6ca881484670844101808586be0e9c04242118e5a0de48f9823317120d6c16e83ab19ea08442b991ca846704e4640872d0fee4a0c478883d03fb55b400641edac1e16a42cf857083c705c424081ec83a364bc00a418b84c210fc1da412facf61d6c13685b88257624430e84e68227373487182ec81770654037409587b2597a01cc31506de52241e696d5066d005605d8551007202540ee812f02564b040c588ff11fa241445292ad10ae50cc08983cb002a1c6c93d885f169a24a449681d083175414bd58b5a822702eca19801510be044c3ba866100a22d52089c0bb0e0a044c0c58a211635044e36486cd007202eca19801510be4b0408980510621044e05d8095007204bc94888ff11020d7cb0785390a8e23e4945811283a31a0c37e8f030e7a39c493d824d046622842ba412b83a202ec01c812f02561bac38c878d11fa4ab4a1980152582217c0f1818b16b602ac2a386830a56545458d41e3807202ec04a812f02561c643c688fd255a50cc00a885f258223fc440836100a22d54188866129ea583c3ba81130a721b3447c928a825702ec01c812f0a0204aa097c57b28d619d2095c12b017600e43b6929b025e0afca7c819500de0e3c37c870d16d61c94188412f80720edc3dc8b47046e04e2095c0bb007224841b3929b0ade19d40c0928b14422d1a04ac0bb0a0200e405d929b0cea014404a812f0256078c0c0928b022616445a341e38ade15ac1b3823e825700e405d805106be04aa04ac039017604bc36f86eb0e324a6c33a878d0ad223f448282f3255a215ca1983cd002a0d840fe92ab0ade15ac322864b052e1cc4930813503c60c8c1df823f06f6025489c87452a2902562d28095076908fe50f83b70b4a08fa191c13525360afc1af8b1b16422c642a785470296102ccb2904e852f1e3447e92ad052e044c1af831106de2c32188cb5f16aa17fc09c4297846e0c4414b8138862349ec58b82978aae) (ReplayFast.packedGroup 6 0x42c0228aef069d01ce14a8a1f0d5a1c5c5f04063820a001c06481b115e61654b78859b2bb62bb412b879b0f621a2c3b5965f1c7a1b1435e85f70406074c1e2866711a20cbc38b8ab131e264fc091819b010e01cc055812100c6051c09384df10f221dc42c87df015e27fc7748ef51dd65b347714127951205848284121956229840938a89024210945648ac4824f2bec530828309be21e443b87f30faa1f7c0989103015e3b1c0e18eda80e72ac4409823f02b6049c0e189e313da3b3476380731dad03260288105000e166c12b879b0f6206c4345876b034e032438b823d2cbe38f410186c4847b166c222823d02020984269423d8362069c3d8868b0c1a0c9c69f8096820b06c40d181a50aba1dac3458af50cda1ec40e740078f6206c42d99521047a001c08d8bf7139d001e3d885b3047a5484c5b82570ed615dc1dd82d7020a26ec0a08829000d08f63d885b32a4262dc12b876b047a15dc1dd82d7020a26ecbfe423d8f6216cca90823d1b9616d2109c73306a9007e00f8e108407074c50f89e883a70a545ae81ba838f287c4d0419783660a8cbea415f8c8a075408241219fbe342c8a440f5813e034a045c2530afa074c2d582030242488c74190ed243e10b40458f310352570481184952bc21fd443384dd032e03d48d9408b8242094c0e985ab244635ec101921f085a022c876412184a615f410180f903a616ac09081cb1bce43a410990e70a52057c35b869d0d5210b486882b504fa03d4c408495173904862be825301f2095c6b7820303a616ac6bd90392122423c0e3842d007a16342c796bb1ff206a40908ee68427095c6f382530afa03e46bd8d6f0c1e08cc346866b05621a6caec4033806603bc23896fb0fbe31f2101c5ad03a743bc84b81cb2455071e2a98d7a824b11c409241c1b08a3dca0bcc6af021104960b28124820b51446e6400b8202041412b84ed2bc603ec07083f708ce2a8c0bc847d30a6007c0058e110aa20e941648598833300bc1ec405d899e0174826400bb25615d40059701114105e65279002803f007c7af81c7209504365b88ad108e21552058c487277662f42cc403fa6ee561c2cc86f30381006e101801a805f15142a4830a803709d41d583010cda07ac5a78285005e006c345803f05ba01041bc8179021a084c3d898fd1f72055483f98fb0392077c2d190e110421af4730819f087e101c058417980361dbc15a94490ca20aaa086c305033100be1d58001005e01041bc9870805f0eac017954c819713bcab7402f8d1e0c1433680cb005e37c42b18db1056e113a017c3ab060a5e343b789bb0d1e19b40f583db021a00bc6f1413faf560032065c2dd04ea0eac180866d0ede525409f870901961b9c18289bb2a9a0944a2485630a2e2bbc14981790b3a074a017c713075657d401742e784ba067c2dc425d8a0216742a285470a920bb417282e709560c2c36297ad0d12097431397090e2632e2176c59f0a9215142ce92c10eda0bbc2b282ec85ff2a9c27e886908e2228c6c042ef8b3a15142a496f70c9612aa176c4ab0cda26ec18586c50c9a521c18142e7834e0b9696095c10b3e1674a908aa884cb06541e0416782ce256c890411d836a0474c41423389de05f403b8573007908863d883be83a7538c0d1857682cf059c0ae816320ae538c8034191807e4eb200cc66d003210e20a1c7c50d8a62b46f940598d560162097d07121aa07247d4410f821e0fba093cd33024e070c7e684731fb5049e11990a681d715942c980ea82330dbc41988a5066a1b5493c40eb93760f0200ec3150e0a007204fc1190cce117402791eb04b21b02042c20303ca0214075405f80820d8402f4041811a1ec40188c6d0a02164c04f92c10ad609941104031811a1ec4020807f04ae00c40c583ba811b47cc3e88043011a02b463681271686103c73e946100fe19aca3b95b1146616fc6c78e4907ce5de4b3088f3151604d431b88190c020a62093d1f3011a02b463687d126b201fc14e85d50b7d02b63e880430a024a6c5a18e7d0d06598432d86610b7e217c03f408da3e6163c2c38b43258231b203fc54117ba0dbc628405ba5822d0c2f6840f0fa21d8403f91f3078639f402d8127011a037ca438346811b03347dd8a1f050a610433680cd1f763f1c2a78f5f011a5bdc3a7864b0b464be40f081df0b3e16940d586bd014b029428c408d819a3eec6c383b312021a1c0c081a5034e38fc0e9972d1d9e08646c48475011a02b2093c07f078602ea03fc2570bf20eea02dc05b3169010e37e804280631a2c12b82a5018a049c2108d0d0f6219ac2758dc900020e4c03f8191025e050c01885da80ff00fc3458257054a031409384211a1a1ec433584eb1b9217b45a18191025e033403f4041808203141728b4280871c1409c4041881e095c3e883bb0b02010c02042e58fa219842b9877911d64e4c80b840e85ab1964ad883b6852f13940ef81e10d1a127c14b80d31e310a5e346849f014a034c1f441b9800206b40dc854305aa31b20dcd58703b202ac14b87670fa2326c0dc42978b8e3924475939324e25eac14b42d58a86103c33b87d08577131ca3d83fe83731794159905c80970a44272868f0b72077c24f86e10b5e12ec28c96af03160a9c41480512bca4e7c1ff8f172b66020ca7482bb0372237c50f871719a2542407b804b0019)) (q (ReplayFast.packedGroup 6 0x583c2a4859b262e1b14a3a8205022d026e00885a503d9019e02f801100ce01d62ce960e80cf0d7c0018067077e318a033c35f2582000ca7181b32b820efc154405f80a2017c0ca96f700be065402c80110eda118c03398c11c7a057cbea85a3095a2aa2033c4630c8a065403580110eda000c2d085a51c52065c26d81d529c647cc6da405f80b200441db8a1f0b42169402f96f7036e118cbea8e2880bf000c02f8063802a1b5a02fc003076e1ee43f7800303020edc3dc805310221bf43ba88f111d620f495f806329ee017c656406391962ff202fd2bf000653dc2b3405980a2018cb07800300be1cb467a820b0272198466480b700b1017e031960f0c02000c02f828505ba019c38f807506a61ba4380946511ba2394946883110ae019203ac71f0b2e1144a32821909222372033ccad012631a202fc0632c1e1804001806701561bc45b78c1d08a2017c38c871d1a420a8469340678c024b04001871f00ce1bf40e888f1114a47cc39e40678e3e180436d86d706a65194b0d88e30f6a22e430888e90db9018e3008011000614e42a3859b04ba019c03186f116de1f3441a40638006151c008859b04ba019c29c86010e3e018c36b80751092238c93c87410e760d4c1b086cf29ea58bc3744075800600442cd825d0dae4b0436d84450a8e15242cf859d0c024c2445c955511d21c5436e83f90d1e185c04e85572e0a01d4a788a8280c720440314067a582344467a8b890416332405b822f17b1018e38f8e7f293e5b22014c869270a35f200fc3c115c5004600882c10052540c94f800300224b04160802531025bac0d083bf0b79005e550889f0d89004603192c100220b0401280172e8e007c2bb819500ce16cc3d883c080cf4b0400882c1004a005cba380630b4e273a00bd2c10b6a1ec400882c1004a018c06f857704ca007a008c06725820b0401280d901fa16d43d885b1075a5704bcc80630eda140494f931d0a8e534c71480170a2263c4b6895ef0022034200bc501002e1c5cb0a4017a9a64a7cbcc802501b201f420980fd01c201ec1d68751002e287c1df82f0802f570461b810d01364734903920b24020b840b38241002d026e05380aa8133000c1df406780c6273c0318577032a088400f4063a9c60b04014814f262e0204114405fb25e23c441988f311621bf41b781f70752556c08c833d063218249e5405997b25dd466440238e021bfc2fa400780861dda001c05100061ec4003801b00b2017ca9094e326ee05542dc98050366008c081405f8f6201341bc805f31f5016606282a50f621a2c06e9325112a037c03e807b00f2009c10984e6800f1ec40018191054a07842d1805100360ebc0038059074e09ca02cc00303c21ec40c8859f00a20a942d1801b075e001c062958700be0de428c94bf20fe40548f4810f23e9001e3d880c5054a5614ac3819d2926017c1bc8a7c8007000c00381df028206ac3d882570ed60eec14983b6806711c48e44003800e077c34587b103c201642d1849f04ae000c2ca8c7b0b3e01441dd97bb2b0e390c1838063013206b443287b104ae0eec7218c7b0d16127cbdd83070132287c38b83f905a629f405287b1083a3234bfc87b11d6200cc04d9101208a3ffc87a873900cd026e051809b03925c5485d40a39eaa049476c4033814602bc7f28f9f1da63d9c0ae8032815f07247778225213d028e7be90f1044a3bea04dc88b10ce221c3ef80e903925c644ff84dc81330e2c02f812e80c7001c02c85a30f62095c1dd8e432b0e07842cf805103be000cbdd868b093e165463d81b1033e2bb40d0993f0692017c8e58f1d201a41c40ac91c90ffe3ea202cc003000e077c12b98fd0dbe1bac1dd875907f1000e00381e103be1ec412b868b0006579428c879f30364be42d18f170d8a009c710988106fa0eea022c6170c2a013a001c7b10d16183412b85a90b3e041c36186c5093e63f4a6880030dbe1bac1f083bb31e6347c16d837c800f001c0228059036606d43d8868b0ed6018cb2f80990546040450f819702da0834013802501362314333993f0b7263c42a28aef049e0d3a04cd65f0d8a62b42cd84f309e2021e305851880c7001c0228059036a16540d982570f6206c4345876b00c6021cbd2825b0b361462043c76b0d16095c3d88007008a01640318595036657040da879b143e1c5c043807919a22aa2043c7170c1a083435580738b7222dc554406383660a8c356826102020c3c1068099059e09b406d4059808a538c02c87b115510166031800704ae01142ca87b103621dacae08c7b00b206dc193807280c7011412b80070b2a1ec434580632b8231ec0db98ad00e7050450f40638f62538c5548045800e06c403181a30f6201142dc876b300a2bcc10081a50aba028c4629885039d018e00381b115e61ec402285b900c6601410082570f361a2c3b580730e2e2f843598f170a3101ce1018143315a287c0dd406384ae001c3b581b10f6201142dc980515e608046b880a300e6018c081407384ae001c3cd876b03621a2c3d880450b721aac5f0980515e608046b880a30336046c38b81bb0b722bcc1008a1f00c726ec1dd40458362095c003879b0d161dac031804515e6143cad98be0808b018c0828007019206ec0d88af30b2a166c57682570f361ec4345876b2ec22594039832705d2287c38b812317ee) (q (ReplayFast.packedGroup 6 0x77c00985a300ba1a3404f859f0356146414b939f0342014400f802b0af60014001804b11be0de40dc802d05d10176009801f0033000c2cc401383be078400f8003003216a42728277047600040d681a10356146430794bf24b23d2487f9033248e5784088816508461fd419f822300260a1c7f7401983be078400f80030b5e041c0bd83a3000206b40d0801924b640cc92891fd1e9243fc0b18d6a8033183c03b868d313203d44ea400583be007c001800502820064015805d0c1e017c03085a904ee5454a6b889f0a0637ec09685d680c305042d780170499017e37686f7066248aa02ec14103be0784272868d0b5e041c04f854531320ed40698aef002d00ae0a081e10006168c2cf85992a2a535c370939f0a060a5c00b84bb009600a61878f168033001438b81e1003e000c33683b1062e0f049148e8904660be415a922b15c6166415c868d17c1001600f8003076e19b4002859f0b5200bc7219417103d00160ef81e1076e0064142801f000600a427885a309ca09dc185823b013a183c20c8ec124b200149238423005640cc0b2805d1e9206b4149881c80bb00d4076825506d500ae760866d29c606a40ce81ab104608e4aa68d6880530edc0018e43078207843368e431d120ad42d7805103be007c00183270b321dcc14b91db0e1e275403f401f80060044003805d00be00a42d1859f00d207b41db80011c86068400f402980be001c00880610056166c0b88029155100ae015850100be017400380030b723894a71813d15522b2c13b821b041e0f02015c05f00ba001c00892c10eda000c015802d08c20fb4014859b2c1e0edc07589bb1596028c2e694e323b60f1c04e86a703a500a60c0806100be01740038059002215ec2a885b926461524aed8e7d005213f417f8aa70f1a11c447e97e1043101860038061005600b41f681a700010186280805f000e0184b7b8aa90c96118ca7181971b9a155c71240618a02001c00881a300c20b9c2cd8e2480c3017c00380031be616e4a8b828a80bf0044960876d000e057cb7b881700f603ec02f84f32646027413f805d00065c14542405d800e018415f85490022167c3b6819505ca5bdc25a815f00b901860308007032a019a034c5012e52538c2308f051c7901862808011000e16e4279881700c2538c712802b005a1332030c007032a2aa202ec4890515016e0218774800f016c02c80110f7239f42ce857b0f1a23f49568061000e006c02e40078d061e3447e92ad286623fc44085512c1e001c02187750c5e198405582190aea5d94171928b2cda22740238997180a060c0c3831f0e261eeca63840507ce0f5a030c0110af601643dc8e7d0f1a23f4956805b0b3a4b04030801b2c1e010c3ba86290cc22ffc171821880c300442bd80590f7239f43c688fd255a016c2ce805d802a583c010405b802216743dc80590af64b0402d87652ade23f4946805d0e4601a43c2801b0c2661e4030406991b2018202ed2c100b601643dc805d0ff10186b07877e80bb1a3c96080110af61ee43b2956f11fe220441e85010b3a000c02e87650f061d3439a8a3d12421dfa02ed2c100221e0c2bd874d147a054448b877e80b70164008805d00c21ee473e988711fe20f42ce805b0036186408a960f0d29016e00887b900ba0af42ce85a52582000c1e0960f0a9e016c1bc82ad290e0a2202ec06900b201d402e832503261e4a02ec00300221ee403480590d0615ec73e9887120221cc02e88fd251a01bc25280750b3a153c1df960f015a015c1bc83850a5a41ca037c76d088e1124b7b8669043206044dd88cb0c4101a6008859d2c1e01643dc8e7d310e23fc41e80690f121e2cab6875280d31ee400885a500ea016473e988711fe2294280859d0b424b04001827b0a9e02341bc809b2b82205c07d8195057e5bdc03781b3071e118471482e1026e01a430081f10e7a5b4437d8516813706546da405d8022167402c87b91cfa621c47f809b0b421694419888100ea031c0e180a50a9e00440e180c70b3a16942d0876d00ba583c053819501d6287c6a8849b2105029e0e181bf018e1df424d903e80bb031c02e8468814b14049608401297e145c28c86fb0e2e0044a7181290af60294055862d0a6e0dbcbdc40a5847e068c42d409b802201d402c87b90b3a15ecb0780ad193501d600880590f72167473e988711fe20f4006960f027201aeab6873e80cf140400885a300d65bdc2308e3d03563c1202fc01101f2205a02cc0112582000c02c805f05ba01d43a5886b078203747e5805108aa019c2cf828a80cf4b04001801100be016403a874b05ba0f0443580dd1f96103433682850af603dc05185a30136019a051c54d293a0aa203ac05f05ba19b41428059002215ec96080030b421ee42ce80530c820f04b0780670db61bc43db83530dd21c54206871f0e020dbcaef850d11b25cf424682c303ba212c12484311006039c0b781d680cf0f040338cd90156302c10c8bb70e3e0c5424880cd0d0e5dd4161839510e218bc29184a480cf1bf4330927b11e223ac47b8833257e215c051807500ce32b2051cca100ca305203ac44924f623dc42b88f1106623cc43988eb0cc21bf40338bfd051e0dbc06686870a621294179840b0d821a240ff4067a57e01947318b9680bf004402f807500b2017c04d8067031e0d7c00892c10006) (ReplayFast.packedGroup 6 0x11c00787b91cfa15fc3c688fd26a6240440c8141010a01bc22586652c9606040d980a9025a0bd47434085801e1ee473e80470afe1e34042808311fa4a349a98901261220640a080af036602a406680f928ba0a3a07cc68509b21f3a066c8cb2c960a3c31d862f306502be0c081a72c96111c74b40858106003c3dc8e7d008e15fc3c688fd251a4d4c27b80f9010a4aa40c088cb2c9608c4225878503ce01ba042c1410f7216ac057404781f2003c3dc8e7d028200343c4868530d60bd413482c71202241419288192612215c1d394f5058a1f3c1b081f3019a0f443c181d903ce06ec03780a90cca0a32016c0f90162186407e84f70162003c3dc8e7d0afe04143c688ff1102011c47e928d26a6020c27b800f005a0214368861f071a0bdc2ad8321063e047209fc6050ed2024c09a411d88960d6444e8578820b020c016868f01fa0504058800f0f7204141ea83250f4a15fcab7890510ae23f49a988ff114a20f429e847b05e6076408e86012bb201bc225964b030206fc0d98829029602642a78f5e823b0da4bb486cf303d0416bbe800e81fb02c43dc8083026d03c60ee82fd079d02de2c1844d1119016600788af00b102c605b87b90162014c07c806303a223ac95f85d101061ee402980f903a223dc42b88f1114a220407840f98f7203e2058c7b9016203e600d802c816302dc2c380152efa13fc04180b0816f03e40b28083007a1ee405b88fd027d03e60b28015007a1bf494180f591d649c40be956e81e31ee402986fd0282045c38f810506d24d94bb48539122e1b8427b8717065e02643f2858102960f2c1e6853714d63fe2058c7b9001a02c42bf93a900de23f425e92ad286632ea076d56f007903ae01e8cb316ea1f8c68340e98e3a0452058c4f70afe02c2070c6fd086a49ea02cc00f2ade1cfa02ac6830cfa3412007c051001e03f407c87210286020c07083790e020a7402c812501d203c42a78054801f047401481430f72050c1e4814302a203b407e80e106c6151c386811d0cda03f424180eb2f7e03d4347874b1c86188c93a85e9027a003a0a8c11d005207940a1411d823a01440418142823b03c408e80e10e0e03f40a895b5055e20ba0b8c18b2b4505ae275866b0d7a1e5cb0b4167ab821caa0b2c0290059058e01483b10172058c2dc854503d100b60b1802d29f6007a0b1c0b902820ec427882770616081c537974b06924e7c7258263089d00b60b180b907620504016866d0e2e07a42a287590dc2127457485f102d60d2c002416381720ec427580c3014a07a20afd2ad08ce1984b64880900a215cc00f943300b60b2c6984003800608aa065c0030195018e001806282bb000c119403f800600fa0adc003048d015e001805680a7000c0294159800608420a8c0030565053e001880a807b000c01e414d80061fda0a3c00309dd050e00187ee826f000c3f6413380062d2a098c00329e104b600187e081af000c06b40938006024a094c0030739049e001860e824b000c3e341238006272a090c003138d047600187b48237000c5f541198006320208bc003195904560018d268223000c60e410f80060f02086c0031991042e0018b96820f000c634410580063122081c003184904060018d1a81fb000c3a340f980061cb207ac0030e2903c600186f081db000c37440eb80061b72074c0030d950386001835281bf000c60a40dd80062ff206dc003164d03460018cbe8193000c69040c5800630aa05ec003078502de5ba8ddb196502ce1b68208816315ccab5930f279d02b638980ac815f4e7c1a840ad8c221ea4a5f97228157538c08e40a38366144405140a78006006c15383c08147122c05140a589d21452051c9d500dd0286038956d0be9027e3ce87d90bc21a8204dc3330d9e0cf201cc7012c8e256401c826f2ba61fd204bc3d511061d7a046c47100dd021600a860480ff15cc037c07f00de000c36c407f810a01bc001807f043200a40288cf503a223dc42b88f1106623cc4588c0b06de2d643828a6307960f3407882fb011a33c41d4955b03ee182418c97fb067902360378003181601fc10c802900a233d40e888f10cce1c4c22f8c54810b01fc10c80838006021203fc051000601bc67a809318a901d6021807e80df02ac046806f00ea1e1c0288085118e020a046c02900dd020e03a804300ea01fe941801480df01bc10c807500fe251c041801f1805020ebbe821880ff01bc10c8bdd00ea23bc055406f80de000410c801f0f725df40504077828229bcaa192a903760dfcbe380b9012d01be1d8806f00a237da037c21900ee01fc0c98051003e01bc674407f815615fc00f8c4c80ef01d46ed80bc80eb18e4055858d00ee4b3403f867900ea007c31f40758b1a1e1c099844d00ea086203fc58d00ee4b3447f883d2ada18b448188031102052c3938787258218fc27b81330a6e0864200807529d6111c0c081d7018e1394c7b40778b1a1e1c31a86830cf24b0431f8133043222bc03ac8ff11fa20f49a9956d2c966134316406f8afe02aa034c14d2b81019e27284c880c3175c0598eae80bf4e14144405d800619ac058402d805a201a025d5db0b7100ae73e98948027339c0034005800a004c014c0510035004e00080130b3e168c002876f03be07840d5851900ba1a3414b809f097600ac9ca82bb004e020c014402b83c2)))) (q (q (ReplayFast.packedGroup 6 0x2294308807a8007014c02d8601003a003c00187830d06132c032401d80a6180402284f300e6003400e861100f6237495681d124f60c3405f834d00dd01ee44180e928c90076029804500e600341b781e100f601f4382805b0c02189c344808b003a025c3ba88f110662294441946501921b54545878f066d025e314865b019233ec25b8d14803b180429c859d082a007432d80c88117078427985b9123e14e4067407383c213cc3dc932280cb0144006404580b6049c022401d86de1804197888301c2007446e806f255a13acc5b81d128661adc0f580c3069a3292022c05300b6180403287b9001a0dbc02c80450a9204f42b195e507ce2a2c064829d015a01bc0668114808b117402280c92e720452032c05300b6180403283c900d6003429c836f00b2105432d829d0191019638280530c0201bc330877511e223ac452939300a2003422888830da64f4c080405380b60cbc0298065003e006409380730b6a1ae42d995d1254501ce02d8065003e049c00c806f00a60cbc0ef81e1070e5b9c02291fd2bce035c1b7924700e61b8c3b240738e0a1984a30803d00aa5982032c05300b60cbc03283b701161dbc275866b30760afc0ca94f92b8206b437286eb00e5022e03595d100b60cbc00c8127316e0a74072963d1ad901ae27580190b5d01962758053299e390c0cc8dcc80a701943dc832f00de007c01c870500d6007c01c806f0f721804029871f08a101ae330956501b5019634e87b900b618041978065001e00e43f88725142a099c24c878d11fe23f4452928d12b2025a032c6b70d6a1ee4300806b00a61c7c382832f28ca2374472928d255a20c442b81d1250650cc03281eb01860d34068406b8e0a1adc35a87b90c020cbc2c68237013e5eac47e92ad250650cc00a81eb01860d3465d405b80b601bcad8808b2582180419782d500721c140358931002901ae1e4805300c61c7c94a897711e1016e045860100d61c14028805b019615cca33855911e218cc02940cb865e022c03580510cc24b0406d405b811601ac0288661258213943468601019616e40ef81e1093e011406b80e7007a05f411b805b005232bc72881fe80b71c14197801500b65984479867d1162556c69740e78116062403540cb865e111429c808b00d6014433087052582180406580db0ae615640ac871f1c45036e01e88c700b5032e272868d065e152425583b680d70144035409f81b655ba035c08b001e1c94300806b11b65194045800f013e15fc39f956d1c1220f43bd88ff0c221f243a1406b801e4b049388839019601aa04fc08b001e1c949608601065e01443ae946511b620e404f408b81164b0401c800f0c02039a045c32f00a203d404540f9943e471a045c06f00820de416a806f08a6053cc2b84e5092a474426a8879111203e42d29587033e022a07cc4e508a6053c88c80f90b3a474c13881690a7d03e6229814f09ca0714a9085b081eb1804006832f0082198402d80e111e22294c72810681cf05c403792c100a200340738e7d08a1039e00780cb01b7564444140cf9b1e1052066c71d08a102ce06e811b0a76036a058c13d0365029605481af0c0e11e2050c0c3014a0c2a04dccef021d0216335826b05310006000810d02320c6c0428133076200fa042c24b2c5d020e08b8093020d016637e84411bca23743149652808f369ca6b843b087e1b1201fc041095d008601c87b9005a03d40104037806a00dc04d4039801e00b43dc8041007e04dc02b8047007222bc47e928d00b258d41ea40598082003c02b8039115e23fc45288bb31ca10c43938d91010a12a201cc00f0e7e1ecc3d787a50e3655bc38081f5062a14bcc4488fd095209144178851251a5dcc01c40478b0e003a01fc147008e003c01f8029005a1ee4020805911fe2414452885701061d74350879d0e36220c93c83cd079610c404240838f72016447f883d00de112c041873f03fa04e2041c7b90082003c02c88ff0106241442b88fd26a62294440883d0e3602843e187bd0d8e02c4059952d0d9a1b3c2b081bd12a102ce05887b900820f2c17d80b312a21b3cbb48431015d02ce0ee81db029606f41968561086245aa058c7b900820f32057d769079603c41b882fb065a052c27b8537019e0c72050c00f0e36229441e88330e02220c93c83cd07960db4078843105f602143d987af0c92592c0c2816f0166026c0fb80a0810b1c0441e88331bfe17144164083914a20f4419800f0d2a1da409a83130e0222ecc948a3d12a2639411a814908624f2c29f866f067100fe0a3803f09d600b4023800f00521ee4020837900b223fc4828833107a229442b8083017a1cdc3a9861f23a263946ff88bb06260ddc216824301e2039a041c7b900b223fc452803f005a1a3c0418041001e1cfc38d88830952180417995d881071ee402c88ff106600fc2758029005a010418980830ed20ea414e877a8107016447f866b0d1e241442b88a50e0260aa01fc66b005a011c3dc804106f21e2c10f800f0d42161c36386a3003200fcbfa4047801e00a401687b90082011c09c98770d29011e00787b9008e1da413c873e808f003c3dc802d06f2010415e80bd1caa61e4380861b026a05dc30c402b8d06113493e802a805b03f4058800f0f7239f4082802d008e15fc3c688fd251a020c04281d905b2174414740858106) (q (ReplayFast.packedGroup 6 0xd7c960801f307e02642848167053d00d60ef85490066000402880812c1e02e4a6b89172a2a39f4016801509ea0f742d985b9300a23241ff857b09ca23ac05694c924e20154047400180a2583c016803d006a01342d99805000215ec0379463010500d6016803d300a01fa019c00303be152403c805106f204e401980570ac604f402183e702fe00d40e381d109d623ac2d892710af655bc0594035806a610400f4035800600d402886e100ae010c09c804106f200dc024806f24f600fc479857b10de39e42d840498cda030c3ed804909d616c2024c5a12bc6102201fd27b11e621bca3185730fd211dc8f884a7202500de001810317e658745f140358006014402b81390b6600fcc0283b70af601bc00f815f0ae623f407640338006077c2a48051027201041bc8033006a007c01b800f00721c6c2b1813d0b6616e489191ff202a15ec25991e914d612a201bc003006a007c03781df0a920144014813902ae00540e888f111ee229442b8037008a008441b40378006010c09c80410242048c08d803d0e425da49b28677086203c43248530806b000c01981df0a9201440148139008213ac0b585b10af600dc00a804303a223ac47b92ad008a20e443f885711ba0484091811b006a4d94b0387212a1a10c4057803c808b13fc00a40338006077c2a48051005204e40208601006613acc0285b10af600d402c8037ac0e00e201ac00300a204e4020800f029a018c08d829d0ac6198c3908373018900ce00186010052077c2a480510272010400f80330b7216c401c857b008601640e897e7023500ce014876f03be01441bc86b50d3e1aac35c8cd528a635cc1c980b0804b2adc1da89e8803b13ac74b848b1c7a373421f8261076a601428881b28037043c07b40138d1a0aec07d843c8023028c2dc40078b621aec2d9400380a2000c009832f008263e2001c025000e006c0098011003a0cbc0208379000647548e8803323a24764217806f0cd600dc06081a7035e06b486b900f223200d40b080f309be21e43f984172bc246348e998670b3a124a01bc66b30ae366c24794872fb2068402f40258026001c05d801b0ede004400e832f00820de413d802523aa4744019803700dd00ce233847100663c7a01bc985003100ce41481a7035a0b42012c27b073e59c410e91cb23920634024806f08e23c7441497d52621001e009801d065e01041bc8003000e190407c400780260cbc020837901f20cbc0208379002600748e8800323b210bc8ea8011050a476c2d2911901e6001c23380c309be3c7c43b87df1b01001e19783790082004c8ea91db002215ec0378007007215cc0af803d11fa08dcaa8828e8027007400180130c8200a40874013817a1a3c008801d065e01041bc8003004a00cc16f82d705c21b14aec86c1144a1694009859d00de20a433380390a0e06cc55980d300ea538c47881f9008a20cc23880371e4e3c8c05a8ee48067000c19783790082007400880250d1e00cc03983910ede014c2d281ad2cbe150c037405380220074197804106f236d4a7181b302a6055402e984e80673ea486a8099025204bc0df832b2a06445a012c68f026202648e591c907320094019819f26ee3c3a019d1cb02ea3c7478784710b4a597c03740259ca61a3c16b80692bb2023478e4011803a0cbc02083790006014c0338011078a38a40988099029e006c03788291e3a00cc8e54011865e01041bc8011004a538c2b6402580820de40d594e302e500460338053002200741978379000601ec04c80bd12ce1dbc00d82df05ae01a471486c52bb21b042d5806f0a32199c02d8025042e019203dc06700a606d40d980730ede006c1c8806880e70074001832f021e190450f406780a60074197804106f2000c03380110502026405e827b00e63ebc7da8fb71f663dcc2178553039600f47ad858d1f72538c2d58f4d2d763ec2039c28100e6540c08f83a1035a01ec0e691ed23ee47ec79580e3085e251404896fc80f7436c77c90d921be03bc23887e72e3101ce12f81cd0381019e029801d065e01041bc813100ce36a41754067b08616c2032c1270de9014e1978053002201041bc812723ad016e4c2868d0986195c33380d280a71a3400e800300a6191c32986551c3630c40334053865e01041bc801123aa39648eb898502b90076275832f00820de4001801d00b6014c6f9802900ca16843a5810f23b5019600e84eb065e0de4020805b00a637cc01481a7002213cc272947301565f4202dc5ad09d60012029c01d09e61394197804106f2014c2d0947331f6476c098817480a7007427584f309ca0cbc020837928e6153cbe84045a0f6447c0de90da803b011400e84eb00de13cc272832f00820de404c896700a631ecae080d9021205e40138f170a39014e00d876f09e213cc2758db50502538c2cd80870365011600e84eb09e21394197804106f2000c0ef85ad076a02644b380bd00520fe435f8667004a153c53e402580060cbcc4082e1004a085200ec32f00820de400e85ad23b50076272832f00820de400e825329c62dfc140401d89d613cc19783790b420114a7181b5036605b402981c72d7e1dbc00e4053865e0de41518d72808b0cbc0208379055900764628d72801b09ecc66400380a61804001801f00220f24c2098bf0af600341f3809f001e074454588f10192) (ReplayFast.packedGroup 5 0x1147368bb88027000c004801f024a00f4062810b1776037a005c003000e00bc00a80090a8e010c09c80010a8a0fe400f86b70d4a00840098016800f000c004801f00a204e4003800b00721a94021801300360054010801d81ba024c08d401b8002028200bc003053a002400f803d018a0374085865b2866605c47980df103256c404280148027007c01c802903a2005447888f70042229442b8011800613ac33580093056046a005c003000e19ac27584590012000402887730272062cc02809507b21934af1801b035a067c03640078006002400080510ee604e400f806f000e0c2c1fc80110522001400583b70b661ae435386b3098a1dbc2bd80d5041a17bc3fd85df0cba16ec2358013001e1a543c5871b1d85004e00180090272007c2b98045007900460018001000e0c2c037800900a204e4179801f007249ec00a88f70042215c29e811a800f000c037800900a204e4179801f09e2002c01c927b11ee215c00381d900820f4a003c0030012014409c927b11d649c4003857b2ade15ec00480510086000c004801f007a5184088400b800a16e2004c01f000200b40a0800905224e7c0058aa104ee013c2dc88010009002e00495150a0605049cf94d7003e00b41488001008e3c5c0279417002e227c0358060801305040f2801f005a1514004800b0022004c0bd816303f5004e00f802d0a8a00240058011000a514a008c66b09d61164089803a801700242a2814103ca00041858025156e0a741bf838a801315140a081e5003e00b400083a7001219ac2758459053a02240c5801706fe043c1da83e3009e0304245801d0096002a004c00909ca166c1d3801f005a049c04c922a801301bc1d883a70a8a007c016800100121b141fc801100260ed448e803280271514000801f005a002436283f9074e043c17981410e2e005c12c86f7044e2bbc2f798f300262bcc00c906b024e208a008c001003e00b436283f902821c5cbea8f3b1766009c00b85ef0dee63ca004c06f07620e9c2a2800100220fe41308b7300123cec019c10f03c500461d883a70a8a05040f2801f005a1c5c00080050b6a0064346812b0066147cc7984c715e620a40084033800a01bc000850b2cfe275441482cc803f00cc28092c10002007cc1f8457317e4aac1f895c12e4e067c10d809b100900ceb03801e80031524019960f0002003c0ef854900a200cc09d802d009a16cc2dc9805026e15ec26784e500de112c3fc9383120221bc05c9515273e01dc09f84f50cca02dc05287c08003077c2a48051006604ec000803502ca0054331803f005a01342d985b9300a01bc2bd84e50ae603ac6d98a2c807f))) (q (ReplayFast.packedGroup 4 0x1bc00696e700324a8a006c003003e002400586a1001e15fc225800700a200e404e81390e36000436298ad099e139413b83b70d2a1dfc17a88cd0f221e2c33f80c7045a0032005c00300a2002c0048139003a006c001800900a204e401481d111ee215c47888a50016010c009868f0021004e001829d0012014409c81d111e6005400580430216004cbff80a930ad006e001801f00a2002c01e806f0012006a005c0030012007c09c800b005203fc022400b800600240218139000e002c00a802100de13ac14e80c3028a122c0f983e71c0a2fd4b0e807080430024021801f006e000c0048139001600543368043000e008434684e50d8200c430080e08043000c9ac800917de58745ef401781860a6a005c009003e0a1401083b6800f001c0018017001601bc004801f007a006e33b8110800f000c00b8009000e151c09c800b00de49ec4759271000215141fc802f003e39b4022815b1721005e001800b00de00240038547027200042a283f9005e370400f800f00721a8434a878b0e36112c332927f00823992005c0030012001c2a380010a8a0fe4017801f024a0a74005800f00721a8434a85f50f161a8c0b885bb0cbe09a42bf802b0efd002e001829d0012001c2a38139000215141fc802f003e074400a88f311d649c400581710026) (q (ReplayFast.packedGroup 2 0x3c000867b0d1e1a3434494110f161dfc33f890110e607ba000c003003e002400586a1001e15fc27b803900a2001403781390e36001c000800d0c025b9c6b9878d120223f44589353279e00442729417014e29e4333869508da008cc0385f48023000c0048051003e002c350800f0afe00e400380050002) (ReplayFast.packedGroup 1 0xc00f8009000e002c01c809d0002005c0c5869505ea1e2a000c0030012002c3518003003e002400586a100de112c0038039013a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36749 : (runProg 6 (evenMask 217) (s36749,get4 s36749 0) p36749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h31 h32 h64 h78 h91 h96 h106 h107 h112 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36749 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,Z7071,(R u1 Z4 1)⟩,⟨Z895,(R Z4366 u91 91),(R (R Z7738 u30 30) u31 31),Z895⟩,⟨Z1765,(R Z5354 u107 107),Z1765,Z1765⟩,⟨Z2666,Z6322,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z172 68),Z3719,(R (R Z7248 u30 30) u31 31),(R u68 Z172 68)⟩,⟨(R u117 Z1069 117),Z4548,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1962,(R Z5507 u91 91),Z1962,Z1962⟩,⟨(R u53 Z2819 53),(R Z6590 u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3884,(R Z7397 u64 64),(R u68 Z372 68)⟩,⟨Z1209,Z4732,Z1209,Z1209⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5723 u107 107),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2950 57),(R Z6784 u31 31),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z599,Z4242,(R Z7565 u64 64),Z599⟩,⟨(R Z1446 u96 96),Z5182,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u15 Z2414 15),Z6054,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3207 u110 110),Z6929,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3539,(R (R Z7136 u30 30) u64 64),(R u65 Z27 65)⟩,⟨Z935,Z4404,(R (R Z7786 u31 31) u64 64),Z935⟩,⟨(R u4 Z1825 4),Z5394,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2707,(R Z6398 u64 64),Z2707,Z2707⟩⟩,⟨⟨(R u65 Z214 65),Z3745,(R Z7274 u110 110),(R u65 Z214 65)⟩,⟨Z1114,(R Z4617 u107 107),Z1114,Z1114⟩,⟨Z1998,Z5541,Z1998,Z1998⟩,⟨(R u120 Z2892 120),(R Z6650 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4126,Z7441,(R u65 Z428 65)⟩,⟨(R u57 Z1254 57),Z5083,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z5806 u107 107),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u57 Z3003 57),Z6831,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4278 u107 107),(R Z7622 u64 64),(R u78 Z681 78)⟩,⟨Z1498,Z5223,Z1498,Z1498⟩,⟨(R u112 Z2488 112),Z6118,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3259,(R Z6967 u110 110),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3579,(R Z7184 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),Z4481,Z7824,(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),(R Z5425 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2738 117),Z6470,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3799,Z7299,(R u78 Z269 78)⟩,⟨Z1141,Z4648,Z1141,Z1141⟩,⟨Z2023,Z5578,Z2023,Z2023⟩,⟨(R u120 Z2908 120),(R Z6708 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4166,Z7471,(R u106 (R u78 Z485 78) 106)⟩,⟨Z1325,Z5107,Z1325,Z1325⟩,⟨(R Z2266 u42 42),Z5856,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3077 u64 64),Z6871,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u15 Z709 15),Z4306,(R (R Z7684 u64 64) u110 110),(R u15 Z709 15)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5279 u107 107),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6190,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3323,(R (R Z7000 u30 30) u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3635,Z7216,(R u4 Z154 4)⟩,⟨(R u68 Z1015 68),Z4510,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1914 117),(R (R Z5475 u91 91) u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2761 53),(R Z6518 u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z334,Z3861,(R Z7352 u64 64),Z334⟩,⟨Z1172,Z4701,Z1172,Z1172⟩,⟨(R u112 Z2058 112),(R Z5677 u107 107),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2931 121),Z6745,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4194 u91 91),(R Z7502 u30 30),(R u4 Z557 4)⟩,⟨Z1394,Z5146,Z1394,Z1394⟩,⟨Z2321,Z5986,Z2321,Z2321⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6909,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R Z4336 u91 91) u107 107),(R Z7711 u64 64),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u65 Z1700 65),(R (R Z5318 u91 91) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,Z6250,Z2610,Z2610⟩,⟨Z3375,(R Z7026 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3493,Z7104,(R u1 Z11 1)⟩,⟨Z903,Z4376,(R (R Z7747 u30 30) u64 64),Z903⟩,⟨Z1779,Z5361,Z1779,Z1779⟩,⟨Z2680,Z6338,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z176 1),Z3727,(R Z7254 u30 30),(R u1 Z176 1)⟩,⟨Z1095,(R Z4589 u107 107),Z1095,Z1095⟩,⟨(R Z1971 u110 110),Z5524,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z6600 u31 31) u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z379 68),Z3910,Z7420,(R u68 Z379 68)⟩,⟨(R u120 Z1218 120),(R Z5064 u107 107),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u121 Z2128 121),Z5730,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2973 121),(R Z6792 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z614 15),Z4248,Z7576,(R u15 Z614 15)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5191,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2418,(R Z6066 u31 31),Z2418,Z2418⟩,⟨(R Z3232 u64 64),(R Z6937 u31 31),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,(R Z7154 u110 110),(R u65 Z31 65)⟩,⟨Z944,Z4414,(R (R (R Z7793 u31 31) u64 64) u110 110),Z944⟩,⟨(R u4 Z1833 4),Z5406,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2721 53),(R Z6414 u31 31),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z228,Z3763,Z7280,Z228⟩,⟨Z1119,Z4626,Z1119,Z1119⟩,⟨Z2005,(R Z5556 u107 107),Z2005,Z2005⟩,⟨(R u120 Z2896 120),Z6662,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z440,Z4141,(R (R Z7449 u30 30) u110 110),Z440⟩,⟨(R u121 Z1279 121),(R Z5088 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,(R Z5814 u107 107),Z2196,Z2196⟩,⟨(R u57 Z3013 57),(R Z6835 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4284,Z7641,(R u78 Z689 78)⟩,⟨Z1533,Z5229,Z1533,Z1533⟩,⟨(R u112 Z2498 112),Z6138,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨(R u120 Z3292 120),(R Z6982 u30 30),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3594,(R Z7192 u30 30),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z986 4),Z4490,(R Z7832 u64 64),(R u4 Z986 4)⟩,⟨(R u53 Z1874 53),(R Z5430 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2742 117),(R Z6489 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u15 Z290 15),Z3808,Z7304,(R u15 Z290 15)⟩,⟨(R Z1154 u31 31),Z4681,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2027,Z5585,Z2027,Z2027⟩,⟨(R u57 Z2914 57),Z6714,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z505 15),Z4170,Z7477,(R u15 Z505 15)⟩,⟨Z1335,Z5113,Z1335,Z1335⟩,⟨(R u112 (R u106 Z2281 106) 112),Z5866,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3088,(R Z6882 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z716 15),Z4310,(R Z7691 u30 30),(R u15 Z716 15)⟩,⟨(R u32 (R (R Z1627 u30 30) u31 31) 32),(R Z5284 u107 107),(R u32 (R (R Z1627 u30 30) u31 31) 32),(R u32 (R (R Z1627 u30 30) u31 31) 32)⟩,⟨Z2560,Z6206,Z2560,Z2560⟩,⟨Z3335,(R Z7006 u31 31),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3651,(R Z7228 u30 30),(R u68 Z160 68)⟩,⟨(R u53 Z1027 53),(R Z4520 u107 107),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1931,(R (R Z5480 u91 91) u107 107),Z1931,Z1931⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R Z6534 u30 30) u31 31),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z341 4),Z3868,(R Z7365 u31 31),(R u4 Z341 4)⟩,⟨Z1177,Z4706,Z1177,Z1177⟩,⟨(R u120 Z2068 120),Z5684,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2936 121),Z6756,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4208,(R Z7518 u110 110),(R u4 Z564 4)⟩,⟨(R u32 Z1401 32),(R Z5160 u107 107),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2342 u110 110),Z6006,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6913 u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4346 u91 91),(R Z7717 u64 64),(R u65 Z843 65)⟩,⟨(R Z1734 u42 42),(R Z5325 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2634,Z6262,Z2634,Z2634⟩,⟨Z3382,(R Z7031 u110 110),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,Z7122,(R u1 Z15 1)⟩,⟨Z913,(R Z4387 u107 107),(R (R Z7762 u30 30) u64 64),Z913⟩,⟨Z1790,Z5370,Z1790,Z1790⟩,⟨(R u120 Z2693 120),Z6354,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u1 Z186 1),Z3733,(R Z7260 u31 31),(R u1 Z186 1)⟩,⟨(R Z1101 u30 30),(R Z4600 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1975 u110 110),Z5530,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2843 117),Z6622,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3930,(R Z7425 u31 31),(R u1 Z392 1)⟩,⟨Z1235,Z5071,Z1235,Z1235⟩,⟨(R u106 Z2177 106),Z5751,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6802 u110 110),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4254 u91 91),Z7586,(R u78 Z633 78)⟩,⟨Z1475,Z5200,Z1475,Z1475⟩,⟨(R u112 Z2429 112),Z6082,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R Z3237 u31 31),Z6941,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨Z35,Z3564,(R (R Z7169 u64 64) u110 110),Z35⟩,⟨(R Z964 u91 91),Z4420,(R Z7799 u110 110),(R Z964 u91 91)⟩,⟨(R u4 Z1838 4),Z5411,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2725 53),(R Z6434 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z251,Z3780,(R Z7286 u64 64),Z251⟩,⟨Z1123,Z4637,Z1123,Z1123⟩,⟨Z2010,Z5561,Z2010,Z2010⟩,⟨(R u120 Z2900 120),Z6682,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4146,(R Z7455 u31 31),(R (R Z466 u14 14) u42 42)⟩,⟨Z1302,(R Z5094 u91 91),Z1302,Z1302⟩,⟨Z2207,Z5825,Z2207,Z2207⟩,⟨(R u121 Z3027 121),(R Z6853 u31 31),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4293,(R (R Z7651 u30 30) u64 64),(R u78 Z699 78)⟩,⟨(R u78 Z1543 78),Z5234,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6162,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨(R u120 (R u112 Z3298 112) 120),Z6987,(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3614,Z7196,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),Z4496,(R Z7841 u64 64),(R u68 Z999 68)⟩,⟨(R u53 Z1891 53),(R Z5451 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2748 117),(R Z6494 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z310,Z3833,(R Z7334 u31 31),Z310⟩,⟨Z1158,Z4685,Z1158,Z1158⟩,⟨Z2031,Z5657,Z2031,Z2031⟩,⟨(R u57 Z2920 57),Z6725,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z4179,(R Z7483 u110 110),(R (R Z541 u79 79) u107 107)⟩,⟨Z1339,Z5130,Z1339,Z1339⟩,⟨Z2295,Z5954,Z2295,Z2295⟩,⟨Z3097,Z6895,Z3097,Z3097⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),(R Z4314 u91 91),(R Z7699 u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5300,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2583,Z6222,Z2583,Z2583⟩,⟨Z3351,Z7013,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3682,(R Z7238 u30 30),(R u68 Z164 68)⟩,⟨(R u117 Z1053 117),Z4532,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1939,(R Z5487 u91 91),Z1939,Z1939⟩,⟨(R u117 Z2785 117),(R Z6550 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3876,Z7378,(R u4 Z351 4)⟩,⟨Z1181,Z4724,Z1181,Z1181⟩,⟨(R u120 (R u112 Z2073 112) 120),Z5697,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u121 Z2941 121),(R Z6760 u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4220 u107 107),(R Z7542 u110 110),(R u68 Z581 68)⟩,⟨(R u32 Z1413 32),Z5166,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2347,(R Z6026 u64 64),Z2347,Z2347⟩,⟨Z3158,Z6917,Z3158,Z3158⟩⟩,⟨⟨Z859,(R Z4352 u91 91),(R Z7723 u110 110),Z859⟩,⟨(R u106 Z1743 106),(R Z5331 u107 107),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2649,Z6286,Z2649,Z2649⟩,⟨Z3413,(R Z7036 u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,(R Z7129 u30 30),(R u65 Z22 65)⟩,⟨Z917,Z4392,(R (R Z7775 u31 31) u64 64),Z917⟩,⟨(R Z1816 u107 107),(R Z5387 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 Z2703 120),Z6378,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u65 Z207 65),Z3739,Z7266,(R u65 Z207 65)⟩,⟨Z1107,(R Z4612 u107 107),Z1107,Z1107⟩,⟨Z1982,Z5536,Z1982,Z1982⟩,⟨(R u117 Z2847 117),(R Z6638 u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3962,(R Z7435 u31 31),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),Z5077,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z5794 u107 107),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z2999,Z6823,Z2999,Z2999⟩⟩,⟨⟨Z645,Z4266,(R Z7602 u31 31),Z645⟩,⟨Z1487,(R Z5208 u91 91),Z1487,Z1487⟩,⟨(R (R Z2453 u79 79) u107 107),Z6102,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3255,(R Z6945 u64 64),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3572,(R Z7179 u31 31),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z969 u91 91),(R Z4477 u107 107),(R (R Z7814 u64 64) u110 110),(R Z969 u91 91)⟩,⟨(R u68 Z1854 68),(R Z5419 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),Z6450,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3789,(R Z7291 u64 64),(R u78 Z262 78)⟩,⟨Z1127,Z4642,Z1127,Z1127⟩,⟨Z2016,Z5572,Z2016,Z2016⟩,⟨(R u120 Z2904 120),(R (R Z6698 u64 64) u110 110),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u106 Z476 106),Z4157,(R (R Z7460 u31 31) u64 64),(R u106 Z476 106)⟩,⟨Z1312,(R Z5100 u91 91),Z1312,Z1312⟩,⟨Z2242,Z5835,Z2242,Z2242⟩,⟨Z3072,(R Z6862 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4302,(R Z7666 u64 64),(R (R u78 Z703 78) u110 110)⟩,⟨Z1594,(R Z5259 u107 107),Z1594,Z1594⟩,⟨(R u112 (R Z2506 u110 110) 112),Z6178,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨(R u120 (R u112 Z3307 112) 120),(R Z6991 u64 64),(R u120 (R u112 Z3307 112) 120),(R u120 (R u112 Z3307 112) 120)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3620,Z7200,(R u4 Z146 4)⟩,⟨(R u68 Z1008 68),Z4505,(R Z7847 u64 64),(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),(R Z5458 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,(R Z6500 u31 31),Z2753,Z2753⟩⟩,⟨⟨(R Z329 u79 79),Z3854,Z7347,(R Z329 u79 79)⟩,⟨Z1164,Z4692,Z1164,Z1164⟩,⟨(R Z2053 u56 56),Z5662,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2927 57),(R Z6730 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4185,Z7495,(R u4 Z548 4)⟩,⟨(R Z1364 u31 31),Z5137,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2316,Z5970,Z2316,Z2316⟩,⟨Z3101,Z6902,Z3101,Z3101⟩⟩,⟨⟨Z758,(R Z4324 u91 91),(R Z7703 u31 31),Z758⟩,⟨(R u65 Z1689 65),Z5311,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,(R Z6230 u64 64),Z2602,Z2602⟩,⟨Z3357,(R Z7021 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3691,Z7243,(R u68 Z168 68)⟩,⟨(R u117 Z1062 117),Z4542,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1947,(R Z5498 u91 91),Z1947,Z1947⟩,⟨(R u117 Z2789 117),(R (R Z6566 u30 30) u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3880,(R Z7387 u64 64),(R u68 Z365 68)⟩,⟨(R u32 Z1190 32),Z4728,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u57 Z2097 57),(R Z5717 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2945 121),Z6768,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4232,(R Z7553 u110 110),(R u68 Z589 68)⟩,⟨(R (R Z1442 u91 91) u96 96),Z5171,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6038,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R (R Z3182 u30 30) u64 64),Z6925,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z885,(R Z4362 u91 91),(R (R Z7729 u64 64) u110 110),Z885⟩,⟨Z1750,Z5337,Z1750,Z1750⟩,⟨Z2661,Z6306,Z2661,Z2661⟩,⟨Z3420,(R Z7044 u31 31),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R Z7073 u31 31),(R u1 Z8 1)⟩,⟨Z897,(R Z4367 u91 91),(R (R (R Z7740 u30 30) u31 31) u64 64),Z897⟩,⟨Z1771,Z5355,Z1771,Z1771⟩,⟨Z2668,Z6326,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z173 68),Z3721,(R Z7250 u30 30),(R u68 Z173 68)⟩,⟨Z1070,Z4549,Z1070,Z1070⟩,⟨Z1963,(R Z5508 u91 91),Z1963,Z1963⟩,⟨(R u53 Z2820 53),(R Z6592 u31 31),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3885,Z7398,(R u68 Z373 68)⟩,⟨Z1211,Z5057,Z1211,Z1211⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5724 u107 107),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2951 57),Z6785,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z611 15),Z4244,(R Z7566 u64 64),(R u15 Z611 15)⟩,⟨Z1447,Z5184,Z1447,Z1447⟩,⟨Z2415,Z6058,Z2415,Z2415⟩,⟨(R Z3208 u110 110),(R Z6931 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,(R Z7142 u31 31),(R u65 Z28 65)⟩,⟨Z938,Z4409,(R Z7788 u31 31),Z938⟩,⟨(R u4 Z1827 4),Z5395,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2709 120),Z6402,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u65 Z218 65),Z3746,Z7275,(R u65 Z218 65)⟩,⟨Z1116,(R Z4618 u107 107),Z1116,Z1116⟩,⟨Z2001,(R Z5551 u107 107),Z2001,Z2001⟩,⟨(R u120 Z2893 120),(R Z6652 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4130 u91 91),(R Z7443 u64 64),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),Z5085,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2191,(R Z5808 u107 107),Z2191,Z2191⟩,⟨(R u57 Z3010 57),Z6832,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4280 u107 107),(R Z7627 u110 110),(R u78 Z683 78)⟩,⟨Z1499,Z5224,Z1499,Z1499⟩,⟨(R u112 Z2489 112),Z6122,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3260,(R Z6970 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7185,Z88⟩,⟨(R u4 Z980 4),Z4482,(R Z7827 u110 110),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),(R Z5426 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2739 117),Z6474,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3801,Z7300,(R u78 Z274 78)⟩,⟨(R Z1150 u31 31),Z4673,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2024,Z5579,Z2024,Z2024⟩,⟨(R u120 Z2909 120),(R Z6710 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z493,Z4167,(R Z7473 u64 64),Z493⟩,⟨Z1326,Z5109,Z1326,Z1326⟩,⟨(R (R Z2268 u42 42) u48 48),Z5860,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R Z3078 u64 64),(R Z6873 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4307,(R Z7686 u64 64),(R u15 Z710 15)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5280 u107 107),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6194 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3327,(R Z7003 u31 31),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3637,Z7224,(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),Z4511,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1917 117),(R (R Z5476 u91 91) u107 107),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2762 53),Z6526,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3862,(R Z7359 u30 30),(R u4 Z335 4)⟩,⟨Z1174,Z4702,Z1174,Z1174⟩,⟨(R u120 Z2059 120),(R Z5678 u107 107),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2932 121),Z6751,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4196 u91 91),(R Z7503 u31 31),(R u4 Z560 4)⟩,⟨(R u32 Z1395 32),Z5147,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2334,(R Z5990 u30 30),Z2334,Z2334⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6910,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4337 u91 91),Z7712,(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z5319 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,(R Z6254 u30 30),Z2611,Z2611⟩,⟨Z3376,Z7028,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,(R Z7117 u64 64),(R u1 Z12 1)⟩,⟨Z905,Z4378,(R Z7751 u30 30),Z905⟩,⟨Z1782,Z5362,Z1782,Z1782⟩,⟨Z2681,Z6342,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z180 1),Z3729,(R (R Z7256 u30 30) u64 64),(R u1 Z180 1)⟩,⟨(R Z1098 u30 30),(R Z4590 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1972 u110 110),Z5526,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6602,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z384,(R Z3914 u91 91),Z7421,Z384⟩,⟨(R u120 Z1221 120),Z5065,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u106 Z2164 106),Z5731,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2974 121),Z6795,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4249,(R Z7577 u64 64),(R u15 Z615 15)⟩,⟨(R Z1472 u30 30),Z5192,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u15 Z2419 15),Z6070,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R (R Z3233 u31 31) u64 64),Z6938,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3548,Z7155,(R u65 Z32 65)⟩,⟨Z947,Z4416,(R (R Z7795 u31 31) u64 64),Z947⟩,⟨(R u4 Z1834 4),Z5407,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2722 53),Z6422,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z244,Z3775,Z7281,Z244⟩,⟨Z1120,Z4628,Z1120,Z1120⟩,⟨Z2007,(R Z5557 u107 107),Z2007,Z2007⟩,⟨(R u120 Z2897 120),Z6666,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4142,(R Z7450 u30 30),(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 Z1280 121),(R Z5090 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2197,(R Z5815 u107 107),Z2197,Z2197⟩,⟨(R u57 Z3014 57),Z6836,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4290,(R Z7642 u64 64),(R u78 Z690 78)⟩,⟨(R u78 Z1534 78),Z5230,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u112 Z2499 112),Z6142,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u112 Z3293 112),(R Z6983 u31 31),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3595,(R Z7193 u31 31),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),Z4491,Z7834,(R u4 Z987 4)⟩,⟨(R u53 Z1879 53),(R (R Z5445 u91 91) u107 107),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2744 117),(R Z6490 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z296 15),Z3809,(R Z7306 u64 64),(R u15 Z296 15)⟩,⟨(R Z1155 u31 31),Z4682,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2028,Z5586,Z2028,Z2028⟩,⟨(R u57 Z2916 57),Z6716,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4172,(R Z7478 u64 64),(R u15 Z512 15)⟩,⟨Z1336,Z5114,Z1336,Z1336⟩,⟨(R u106 Z2282 106),Z5867,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3094,(R Z6883 u64 64),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z718 15),Z4311,(R (R Z7693 u30 30) u110 110),(R u15 Z718 15)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z5286,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2576,Z6210,Z2576,Z2576⟩,⟨Z3337,(R (R Z7008 u31 31) u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3671,(R Z7229 u31 31),(R u68 Z161 68)⟩,⟨(R u53 Z1032 53),Z4521,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1933,(R Z5482 u91 91),Z1933,Z1933⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6538 u30 30),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z345 4),Z3873,(R (R Z7366 u31 31) u110 110),(R u4 Z345 4)⟩,⟨Z1178,Z4708,Z1178,Z1178⟩,⟨(R u120 (R u112 Z2070 112) 120),Z5685,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R u121 Z2937 121),Z6757,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4210,(R Z7521 u64 64),(R u4 Z566 4)⟩,⟨Z1404,(R Z5162 u107 107),Z1404,Z1404⟩,⟨(R Z2344 u110 110),Z6010,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6914,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4348 u91 91),(R Z7719 u110 110),(R u65 Z845 65)⟩,⟨Z1735,(R Z5326 u91 91),Z1735,Z1735⟩,⟨Z2635,Z6266,Z2635,Z2635⟩,⟨Z3384,(R (R Z7033 u64 64) u110 110),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R Z7124 u110 110),(R u1 Z18 1)⟩,⟨Z914,(R Z4388 u107 107),(R (R (R Z7765 u30 30) u64 64) u110 110),Z914⟩,⟨(R Z1813 u107 107),Z5371,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 Z2697 120),Z6358,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u1 Z192 1),Z3735,(R (R Z7261 u31 31) u110 110),(R u1 Z192 1)⟩,⟨(R Z1102 u30 30),(R Z4604 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1976 u110 110),Z5531,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2844 117),(R Z6626 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3938 u107 107),Z7428,(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z5072,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2178 106),Z5752,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6803,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4256 u91 91),(R Z7587 u64 64),(R u78 Z634 78)⟩,⟨Z1476,Z5205,Z1476,Z1476⟩,⟨(R u112 Z2430 112),Z6094,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3243,(R Z6942 u110 110),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3566,(R Z7171 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z966,Z4469,Z7801,Z966⟩,⟨(R u68 Z1848 68),Z5415,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2726 53),Z6442,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3784,(R Z7287 u110 110),(R Z253 u14 14)⟩,⟨Z1124,Z4638,Z1124,Z1124⟩,⟨Z2012,Z5563,Z2012,Z2012⟩,⟨(R u120 Z2901 120),(R Z6686 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u106 Z470 106),Z4148,(R Z7456 u31 31),(R u106 Z470 106)⟩,⟨(R Z1309 u30 30),(R Z5096 u91 91),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2210,Z5826,Z2210,Z2210⟩,⟨(R u121 Z3036 121),(R (R Z6855 u31 31) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4294,(R Z7657 u31 31),(R (R u78 Z700 78) u110 110)⟩,⟨(R u78 Z1545 78),(R Z5249 u107 107),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u112 (R Z2503 u110 110) 112),(R Z6166 u64 64),(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨(R u120 Z3301 120),(R Z6988 u110 110),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3615,Z7197,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),Z4501,(R Z7842 u64 64),(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),(R Z5452 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2750 117),(R Z6496 u30 30),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z317,Z3835,(R Z7342 u64 64),Z317⟩,⟨Z1160,Z4686,Z1160,Z1160⟩,⟨Z2034,Z5658,Z2034,Z2034⟩,⟨(R u57 Z2921 57),Z6726,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),Z4180,(R (R Z7485 u64 64) u110 110),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,⟨Z1340,Z5132,Z1340,Z1340⟩,⟨Z2299,Z5958,Z2299,Z2299⟩,⟨Z3098,Z6898,Z3098,Z3098⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),(R Z4316 u91 91),(R Z7700 u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5301,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2585,Z6224,Z2585,Z2585⟩,⟨Z3352,(R Z7015 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3684,(R Z7239 u31 31),(R u68 Z165 68)⟩,⟨(R u117 Z1056 117),Z4533,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1942,(R Z5494 u91 91),Z1942,Z1942⟩,⟨(R u117 Z2786 117),(R (R Z6554 u30 30) u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3877,(R Z7379 u110 110),(R u4 Z352 4)⟩,⟨Z1182,Z4725,Z1182,Z1182⟩,⟨(R u120 (R u112 Z2076 112) 120),Z5705,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u121 Z2942 121),Z6761,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4222,Z7543,(R u68 Z583 68)⟩,⟨Z1435,Z5167,Z1435,Z1435⟩,⟨Z2356,Z6030,Z2356,Z2356⟩,⟨(R Z3179 u64 64),Z6921,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z864,(R Z4358 u91 91),Z7724,Z864⟩,⟨Z1744,Z5332,Z1744,Z1744⟩,⟨Z2658,Z6294,Z2658,Z2658⟩,⟨Z3415,Z7038,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3534,(R Z7130 u30 30),(R u65 Z24 65)⟩,⟨Z921,Z4398,(R Z7779 u31 31),Z921⟩,⟨(R Z1817 u107 107),(R Z5388 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 Z2704 120),Z6382,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u65 Z208 65),Z3741,(R Z7268 u110 110),(R u65 Z208 65)⟩,⟨Z1108,(R Z4613 u107 107),Z1108,Z1108⟩,⟨Z1984,Z5537,Z1984,Z1984⟩,⟨(R u117 Z2848 117),Z6642,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3966,Z7437,(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R Z5079 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z5795 u107 107),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u57 Z3000 57),(R Z6828 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4268,Z7615,(R Z651 u79 79)⟩,⟨Z1495,(R Z5216 u91 91),Z1495,Z1495⟩,⟨(R u112 Z2485 112),Z6106,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3256,(R Z6958 u64 64),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3574,Z7180,(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,(R Z4478 u107 107),(R Z7819 u110 110),Z970⟩,⟨(R u68 Z1857 68),(R Z5420 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2735 53),(R Z6454 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3791,(R Z7292 u64 64),(R u78 Z263 78)⟩,⟨Z1128,Z4644,Z1128,Z1128⟩,⟨Z2018,Z5574,Z2018,Z2018⟩,⟨(R u120 Z2905 120),Z6702,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u78 Z478 78),Z4158,Z7462,(R u78 Z478 78)⟩,⟨(R Z1313 u30 30),(R Z5101 u91 91),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2250,Z5836,Z2250,Z2250⟩,⟨(R Z3073 u64 64),(R Z6865 u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4303,(R Z7672 u64 64),(R (R u78 Z704 78) u110 110)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z5260,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6182,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3317,(R (R Z6992 u30 30) u31 31),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3625,(R Z7201 u64 64),(R u4 Z147 4)⟩,⟨(R u68 Z1010 68),Z4506,(R (R Z7850 u64 64) u110 110),(R u68 Z1010 68)⟩,⟨(R u117 Z1909 117),(R Z5461 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2758 53),Z6506,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z330,Z3858,(R Z7349 u110 110),Z330⟩,⟨Z1165,Z4697,Z1165,Z1165⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z5672 u107 107),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u57 Z2928 57),Z6731,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4186,Z7498,(R u4 Z551 4)⟩,⟨Z1365,(R Z5139 u107 107),Z1365,Z1365⟩,⟨Z2318,Z5974,Z2318,Z2318⟩,⟨Z3102,Z6906,Z3102,Z3102⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4326 u91 91),(R (R Z7704 u31 31) u64 64),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u65 Z1692 65),Z5312,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,Z6234,Z2607,Z2607⟩,⟨Z3359,(R Z7023 u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3692,(R Z7244 u110 110),(R u68 Z169 68)⟩,⟨(R u117 Z1064 117),Z4544,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1949,(R Z5500 u91 91),Z1949,Z1949⟩,⟨Z2806,(R (R Z6568 u30 30) u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z366 68),Z3881,Z7389,(R u68 Z366 68)⟩,⟨(R u32 Z1193 32),Z4729,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2099 57),(R Z5719 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2946,Z6774,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z590 68),Z4233,Z7554,(R u68 Z590 68)⟩,⟨(R (R Z1443 u91 91) u96 96),Z5178,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2401,Z6042,Z2401,Z2401⟩,⟨(R Z3183 u30 30),Z6926,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z887,(R Z4363 u91 91),Z7730,Z887⟩,⟨(R u106 Z1752 106),Z5338,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2662,(R Z6310 u30 30),Z2662,Z2662⟩,⟨Z3422,Z7047,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3467,Z7076,(R u1 Z9 1)⟩,⟨Z899,(R Z4368 u91 91),(R (R Z7744 u30 30) u110 110),Z899⟩,⟨Z1776,Z5357,Z1776,Z1776⟩,⟨Z2674,Z6330,Z2674,Z2674⟩⟩,⟨⟨(R u68 Z174 68),Z3722,(R Z7251 u30 30),(R u68 Z174 68)⟩,⟨Z1076,Z4550,Z1076,Z1076⟩,⟨Z1966,Z5521,Z1966,Z1966⟩,⟨(R u53 Z2821 53),(R Z6594 u31 31),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3886,Z7409,(R u68 Z377 68)⟩,⟨(R u120 Z1212 120),(R Z5058 u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5727,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2953 57),Z6787,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z612 15),Z4245,Z7567,(R u15 Z612 15)⟩,⟨(R (R Z1469 u30 30) u31 31),Z5186,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u15 Z2416 15),(R Z6062 u30 30),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R Z3209 u110 110),Z6935,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3543,(R (R Z7144 u31 31) u64 64),(R u65 Z29 65)⟩,⟨Z940,Z4410,(R (R Z7790 u31 31) u64 64),Z940⟩,⟨(R u4 Z1828 4),Z5396,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2710 120),Z6406,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u65 Z219 65),Z3749,(R Z7277 u64 64),(R u65 Z219 65)⟩,⟨Z1117,(R Z4620 u107 107),Z1117,Z1117⟩,⟨Z2003,(R Z5553 u107 107),Z2003,Z2003⟩,⟨(R u120 Z2894 120),Z6654,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4134,(R (R Z7444 u30 30) u31 31),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z5086,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2193,(R Z5809 u107 107),Z2193,Z2193⟩,⟨(R u57 Z3011 57),Z6833,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4281,(R Z7631 u64 64),(R u78 Z684 78)⟩,⟨Z1531,(R Z5226 u107 107),Z1531,Z1531⟩,⟨(R u112 Z2490 112),Z6126,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3261,Z6971,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3591,(R Z7187 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z982 4),Z4484,(R (R Z7829 u64 64) u110 110),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),(R Z5428 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2740 117),(R Z6478 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z277,Z3803,Z7301,Z277⟩,⟨(R Z1151 u31 31),Z4674,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2025,Z5580,Z2025,Z2025⟩,⟨(R u120 Z2910 120),(R Z6712 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u15 Z499 15),Z4168,(R Z7475 u110 110),(R u15 Z499 15)⟩,⟨Z1328,Z5110,Z1328,Z1328⟩,⟨(R u112 (R u106 Z2279 106) 112),Z5861,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3084,(R Z6877 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u15 Z712 15),Z4308,(R Z7687 u64 64),(R u15 Z712 15)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5282 u107 107),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6198 u31 31),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3331,(R Z7004 u31 31),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3641,(R Z7226 u64 64),(R u4 Z157 4)⟩,⟨Z1018,Z4512,Z1018,Z1018⟩,⟨Z1919,(R (R Z5478 u91 91) u107 107),Z1919,Z1919⟩,⟨(R u53 Z2763 53),(R Z6529 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3864,(R (R Z7361 u30 30) u64 64),(R u4 Z339 4)⟩,⟨Z1175,Z4704,Z1175,Z1175⟩,⟨(R u120 (R u112 Z2064 112) 120),(R Z5679 u107 107),(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u121 Z2933 121),Z6753,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4198,(R Z7511 u64 64),(R u4 Z561 4)⟩,⟨Z1398,(R Z5157 u107 107),Z1398,Z1398⟩,⟨Z2336,(R Z5994 u31 31),Z2336,Z2336⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6911,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4338 u91 91),Z7713,(R u1 Z823 1)⟩,⟨Z1706,(R Z5321 u91 91),Z1706,Z1706⟩,⟨Z2613,(R Z6258 u31 31),Z2613,Z2613⟩,⟨Z3378,Z7029,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3498,(R Z7118 u30 30),(R u1 Z13 1)⟩,⟨Z908,Z4380,(R (R Z7753 u30 30) u64 64),Z908⟩,⟨Z1787,Z5365,Z1787,Z1787⟩,⟨(R Z2689 u56 56),(R Z6346 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u1 Z181 1),Z3730,(R Z7258 u31 31),(R u1 Z181 1)⟩,⟨Z1099,(R Z4592 u107 107),Z1099,Z1099⟩,⟨Z1973,Z5527,Z1973,Z1973⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6606,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z387,Z3918,(R Z7422 u64 64),Z387⟩,⟨(R u120 Z1224 120),Z5067,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u106 Z2171 106),Z5745,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6798,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4250,(R Z7579 u31 31),(R u78 Z631 78)⟩,⟨(R Z1473 u31 31),(R Z5193 u91 91),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u15 Z2420 15),Z6074,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R (R Z3234 u31 31) u64 64),Z6939,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,Z7160,(R u65 Z33 65)⟩,⟨Z950,Z4417,(R (R Z7796 u31 31) u64 64),Z950⟩,⟨(R u4 Z1836 4),Z5409,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2723 53),Z6426,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3776,(R Z7282 u64 64),(R Z249 u14 14)⟩,⟨Z1121,Z4629,Z1121,Z1121⟩,⟨Z2008,(R Z5558 u107 107),Z2008,Z2008⟩,⟨(R u120 Z2898 120),(R Z6670 u64 64),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R Z464 u42 42),Z4143,(R (R Z7452 u30 30) u64 64),(R Z464 u42 42)⟩,⟨(R Z1282 u91 91),(R Z5091 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2198,(R Z5816 u107 107),Z2198,Z2198⟩,⟨(R u57 Z3015 57),(R Z6838 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4291,(R Z7646 u30 30),(R u78 Z692 78)⟩,⟨Z1535,Z5232,Z1535,Z1535⟩,⟨(R u112 Z2500 112),Z6146,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨(R u120 Z3295 120),Z6985,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3596,Z7194,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z989 4),Z4492,(R Z7837 u110 110),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),(R Z5446 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2745 117),(R Z6492 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z301 15),Z3823,Z7329,(R u15 Z301 15)⟩,⟨Z1156,Z4683,Z1156,Z1156⟩,⟨Z2029,(R Z5654 u107 107),Z2029,Z2029⟩,⟨(R u57 Z2917 57),Z6717,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z517,Z4177,Z7480,Z517⟩,⟨Z1337,Z5127,Z1337,Z1337⟩,⟨(R u112 Z2285 112),Z5868,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3095,Z6890,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z720 15),Z4312,(R Z7694 u30 30),(R u15 Z720 15)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z5290,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2581,Z6214,Z2581,Z2581⟩,⟨Z3339,Z7010,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3674,Z7235,(R u68 Z162 68)⟩,⟨(R u53 Z1038 53),Z4524,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1935,(R Z5485 u91 91),Z1935,Z1935⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6542 u30 30),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u4 Z346 4),Z3874,(R Z7367 u31 31),(R u4 Z346 4)⟩,⟨Z1179,Z4721,Z1179,Z1179⟩,⟨(R u112 Z2071 112),Z5686,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2938 121),Z6758,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4212,(R (R Z7530 u30 30) u64 64),(R u68 Z577 68)⟩,⟨(R u32 Z1406 32),(R Z5163 u107 107),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2345 u110 110),Z6018,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6915,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4349 u91 91),Z7720,(R u65 Z849 65)⟩,⟨(R Z1736 u42 42),Z5328,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2639,Z6270,Z2639,Z2639⟩,⟨Z3408,Z7034,Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,(R Z7127 u64 64),(R u65 Z20 65)⟩,⟨Z915,Z4389,(R (R Z7767 u30 30) u64 64),Z915⟩,⟨Z1814,Z5372,Z1814,Z1814⟩,⟨(R u120 Z2698 120),(R Z6362 u30 30),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z202 65),Z3737,(R Z7262 u31 31),(R u65 Z202 65)⟩,⟨Z1104,(R Z4609 u107 107),Z1104,Z1104⟩,⟨Z1977,(R Z5533 u107 107),Z1977,Z1977⟩,⟨(R u117 Z2845 117),Z6630,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3942,(R Z7433 u64 64),(R u1 Z404 1)⟩,⟨(R u57 Z1242 57),(R Z5073 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2182 106),(R Z5790 u107 107),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2981 121),Z6815,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4257,(R Z7594 u30 30),(R u78 Z635 78)⟩,⟨Z1479,Z5206,Z1479,Z1479⟩,⟨(R u112 Z2435 112),(R Z6098 u64 64),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3244,Z6943,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3568,Z7173,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z967 u91 91),Z4470,(R Z7802 u64 64),(R Z967 u91 91)⟩,⟨(R u68 Z1851 68),Z5416,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2728 53),(R Z6446 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3786,(R (R Z7289 u64 64) u110 110),(R Z254 u14 14)⟩,⟨Z1125,Z4640,Z1125,Z1125⟩,⟨Z2013,Z5564,Z2013,Z2013⟩,⟨(R u120 Z2902 120),(R Z6690 u110 110),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4154 u107 107),(R (R Z7457 u31 31) u110 110),(R u78 Z472 78)⟩,⟨(R Z1310 u30 30),(R Z5097 u91 91),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2212,Z5827,Z2212,Z2212⟩,⟨(R (R Z3050 u91 91) u107 107),Z6856,(R (R Z3050 u91 91) u107 107),(R (R Z3050 u91 91) u107 107)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4296,(R (R Z7659 u31 31) u64 64),(R (R u78 Z701 78) u110 110)⟩,⟨(R u78 Z1546 78),Z5256,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6170,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨(R u112 Z3302 112),Z6989,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3616,(R Z7198 u110 110),(R u4 Z144 4)⟩,⟨(R u68 Z1004 68),Z4502,(R Z7843 u110 110),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),(R Z5453 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),(R Z6497 u31 31),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z323,Z3837,(R Z7343 u30 30),Z323⟩,⟨Z1161,Z4688,Z1161,Z1161⟩,⟨(R (R Z2051 u48 48) u56 56),Z5660,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u57 Z2922 57),Z6728,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),Z4181,Z7486,(R (R (R Z545 u79 79) u91 91) u107 107)⟩,⟨Z1349,Z5135,Z1349,Z1349⟩,⟨Z2302,Z5962,Z2302,Z2302⟩,⟨Z3099,(R Z6900 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),(R Z4321 u91 91),(R (R Z7701 u31 31) u110 110),(R (R u15 Z730 15) u31 31)⟩,⟨(R u1 Z1663 1),Z5302,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,Z6226,Z2598,Z2598⟩,⟨Z3353,(R Z7018 u110 110),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3686,Z7241,(R u68 Z166 68)⟩,⟨(R u117 Z1058 117),Z4536,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1944,(R Z5496 u91 91),Z1944,Z1944⟩,⟨(R u117 Z2787 117),(R Z6558 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3878,(R Z7382 u64 64),(R u4 Z353 4)⟩,⟨(R u32 Z1184 32),Z4726,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2083,Z5706,Z2083,Z2083⟩,⟨(R u121 Z2943 121),Z6762,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4224,Z7549,(R u68 Z586 68)⟩,⟨Z1436,Z5169,Z1436,Z1436⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6033,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6923 u31 31),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z879,(R Z4360 u91 91),(R Z7726 u64 64),Z879⟩,⟨(R u106 Z1746 106),Z5334,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2659,Z6298,Z2659,Z2659⟩,⟨Z3417,Z7042,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,(R Z7132 u30 30),(R u65 Z25 65)⟩,⟨Z926,Z4400,(R (R Z7781 u31 31) u64 64),Z926⟩,⟨Z1818,(R Z5389 u107 107),Z1818,Z1818⟩,⟨(R u120 Z2705 120),Z6390,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u65 Z212 65),Z3742,Z7269,(R u65 Z212 65)⟩,⟨Z1110,(R Z4614 u107 107),Z1110,Z1110⟩,⟨Z1986,Z5539,Z1986,Z1986⟩,⟨(R u120 Z2890 120),Z6646,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u65 Z424 65),Z3970,Z7438,(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),Z5080,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u106 Z2186 106),(R Z5804 u107 107),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z3001 57),(R Z6829 u30 30),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4269,(R Z7617 u64 64),(R u78 Z679 78)⟩,⟨Z1496,(R Z5219 u91 91),Z1496,Z1496⟩,⟨(R u112 Z2486 112),Z6110,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3257,Z6960,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3575,Z7181,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),(R Z4479 u107 107),Z7820,(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),(R (R Z5422 u91 91) u107 107),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2736 53),(R Z6458 u31 31),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z264,Z3792,Z7296,Z264⟩,⟨Z1129,Z4645,Z1129,Z1129⟩,⟨Z2021,Z5575,Z2021,Z2021⟩,⟨(R u120 Z2906 120),(R Z6705 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4159,(R Z7464 u110 110),(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1314 u30 30),Z5103,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2252,Z5837,Z2252,Z2252⟩,⟨(R Z3074 u64 64),Z6866,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z706 15),Z4304,(R Z7677 u64 64),(R u15 Z706 15)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5266,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6186,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3321,(R Z6995 u30 30),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3632,Z7204,(R u4 Z149 4)⟩,⟨(R u68 Z1012 68),Z4508,(R (R Z7851 u64 64) u110 110),(R u68 Z1012 68)⟩,⟨(R u117 Z1911 117),(R Z5462 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2759 53),Z6510,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3859,Z7350,(R Z332 u79 79)⟩,⟨Z1167,Z4698,Z1167,Z1167⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5674 u107 107),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z2929 57),Z6734,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4188,(R Z7500 u64 64),(R u4 Z554 4)⟩,⟨(R Z1366 u31 31),Z5142,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2319,Z5978,Z2319,Z2319⟩,⟨Z3103,(R Z6907 u30 30),Z3103,Z3103⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4328 u91 91),Z7706,(R u32 (R u15 Z766 15) 32)⟩,⟨(R u65 Z1694 65),(R Z5315 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,Z6238,Z2608,Z2608⟩,⟨Z3372,Z7024,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3696,Z7245,(R u68 Z170 68)⟩,⟨(R u117 Z1065 117),Z4545,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1954,(R Z5502 u91 91),Z1954,Z1954⟩,⟨(R u53 Z2817 53),(R Z6574 u31 31),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3882,(R (R Z7394 u64 64) u110 110),(R u68 Z367 68)⟩,⟨(R u32 Z1196 32),Z4730,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2100 57),(R Z5720 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2947 57),Z6781,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4234,(R Z7556 u64 64),(R u68 Z592 68)⟩,⟨(R Z1444 u91 91),Z5180,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2412,Z6046,Z2412,Z2412⟩,⟨(R Z3205 u110 110),Z6927,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z888,(R Z4364 u91 91),(R Z7731 u64 64),Z888⟩,⟨(R u106 Z1755 106),Z5339,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2663,(R Z6314 u31 31),Z2663,Z2663⟩,⟨Z3424,(R Z7052 u64 64),Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3488,Z7079,(R u1 Z10 1)⟩,⟨Z901,Z4374,(R Z7745 u30 30),Z901⟩,⟨Z1777,Z5360,Z1777,Z1777⟩,⟨Z2675,(R Z6334 u110 110),Z2675,Z2675⟩⟩,⟨⟨Z175,Z3726,(R Z7252 u30 30),Z175⟩,⟨Z1088,Z4552,Z1088,Z1088⟩,⟨Z1969,(R Z5523 u107 107),Z1969,Z1969⟩,⟨(R u53 Z2822 53),(R (R Z6598 u31 31) u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3903,Z7412,(R u68 Z378 68)⟩,⟨(R u120 Z1215 120),Z5059,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u121 Z2126 121),Z5729,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2955 57),(R Z6789 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z613 15),Z4246,Z7575,(R u15 Z613 15)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5190,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u15 Z2417 15),(R Z6065 u31 31),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3211,(R Z6936 u30 30),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3546,(R Z7148 u110 110),(R u65 Z30 65)⟩,⟨Z942,Z4412,(R (R Z7791 u31 31) u110 110),Z942⟩,⟨(R u4 Z1831 4),Z5405,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2716,(R Z6410 u30 30),Z2716,Z2716⟩⟩,⟨⟨Z225,Z3756,(R Z7279 u110 110),Z225⟩,⟨Z1118,Z4625,Z1118,Z1118⟩,⟨Z2004,(R Z5554 u107 107),Z2004,Z2004⟩,⟨(R u120 Z2895 120),(R Z6658 u110 110),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z436,Z4136,(R Z7447 u30 30),Z436⟩,⟨(R u121 Z1271 121),Z5087,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,(R Z5810 u107 107),Z2194,Z2194⟩,⟨(R u57 Z3012 57),Z6834,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4282,(R Z7639 u110 110),(R u78 Z686 78)⟩,⟨(R u78 Z1532 78),Z5227,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u112 Z2497 112),(R Z6130 u30 30),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3263,(R Z6981 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3593,Z7191,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z984 4),Z4489,(R Z7831 u64 64),(R u4 Z984 4)⟩,⟨Z1871,(R Z5429 u91 91),Z1871,Z1871⟩,⟨(R u117 Z2741 117),Z6486,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z281,Z3806,(R Z7303 u110 110),Z281⟩,⟨(R Z1153 u31 31),Z4676,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2026,Z5584,Z2026,Z2026⟩,⟨(R u120 Z2911 120),Z6713,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u15 Z500 15),Z4169,Z7476,(R u15 Z500 15)⟩,⟨Z1331,Z5112,Z1331,Z1331⟩,⟨(R u112 (R u106 Z2280 106) 112),Z5862,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3085,(R (R Z6880 u64 64) u110 110),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z714 15),Z4309,(R (R Z7688 u30 30) u31 31),(R u15 Z714 15)⟩,⟨(R u32 Z1623 32),(R Z5283 u107 107),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6202,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3333,(R (R Z7005 u31 31) u110 110),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3645,Z7227,(R u4 Z158 4)⟩,⟨Z1023,(R Z4518 u107 107),Z1023,Z1023⟩,⟨Z1924,(R (R Z5479 u91 91) u107 107),Z1924,Z1924⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6530 u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z340 4),Z3866,(R Z7364 u31 31),(R u4 Z340 4)⟩,⟨Z1176,Z4705,Z1176,Z1176⟩,⟨(R u112 Z2067 112),Z5681,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2934 121),(R Z6755 u31 31),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4206,Z7514,(R u4 Z563 4)⟩,⟨(R u32 Z1399 32),(R Z5159 u107 107),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2339,Z6002,Z2339,Z2339⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6912,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4340 u91 91),Z7715,(R u65 Z840 65)⟩,⟨Z1712,(R Z5324 u91 91),Z1712,Z1712⟩,⟨Z2623,(R Z6260 u31 31),Z2623,Z2623⟩,⟨Z3380,(R Z7030 u64 64),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3501,(R Z7119 u31 31),(R u1 Z14 1)⟩,⟨Z911,(R Z4386 u107 107),(R (R Z7758 u30 30) u64 64),Z911⟩,⟨Z1788,Z5368,Z1788,Z1788⟩,⟨Z2690,Z6350,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z182 1),Z3732,(R Z7259 u31 31),(R u1 Z182 1)⟩,⟨(R Z1100 u30 30),(R Z4598 u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1974 u110 110),Z5529,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6618,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u1 Z389 1),Z3926,(R Z7424 u30 30),(R u1 Z389 1)⟩,⟨(R Z1229 u96 96),Z5070,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2176 106),Z5750,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2977 121),Z6800,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4252,Z7585,(R u78 Z632 78)⟩,⟨Z1474,Z5194,Z1474,Z1474⟩,⟨(R u15 Z2421 15),Z6078,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R (R Z3235 u31 31) u64 64),Z6940,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,(R Z7167 u110 110),(R u65 Z34 65)⟩,⟨Z956,Z4418,Z7797,Z956⟩,⟨(R u4 Z1837 4),Z5410,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2724 53),Z6430,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3778,Z7284,(R Z250 u14 14)⟩,⟨Z1122,Z4632,Z1122,Z1122⟩,⟨Z2009,Z5560,Z2009,Z2009⟩,⟨(R u120 Z2899 120),Z6678,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4144,(R Z7454 u31 31),(R (R Z465 u14 14) u42 42)⟩,⟨Z1288,(R (R Z5093 u91 91) u107 107),Z1288,Z1288⟩,⟨Z2204,Z5823,Z2204,Z2204⟩,⟨(R u121 Z3026 121),(R (R Z6847 u30 30) u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4292,(R Z7649 u30 30),(R u78 Z695 78)⟩,⟨(R u78 Z1536 78),Z5233,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u112 (R Z2501 u110 110) 112),Z6150,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨(R u112 Z3296 112),Z6986,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3613,Z7195,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z990 4),Z4493,(R (R Z7839 u64 64) u110 110),(R u4 Z990 4)⟩,⟨(R u53 Z1888 53),(R Z5448 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2747 117),(R Z6493 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z304,Z3830,(R Z7331 u64 64),Z304⟩,⟨Z1157,Z4684,Z1157,Z1157⟩,⟨Z2030,Z5655,Z2030,Z2030⟩,⟨(R u57 Z2918 57),(R Z6722 u31 31),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4178,(R Z7482 u64 64),(R (R Z540 u79 79) u91 91)⟩,⟨Z1338,(R Z5129 u107 107),Z1338,Z1338⟩,⟨(R u112 Z2287 112),Z5872,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3096,(R Z6892 u31 31),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z723 15),(R Z4313 u91 91),(R (R Z7696 u30 30) u64 64),(R u15 Z723 15)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z5291,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2582,(R Z6218 u110 110),Z2582,Z2582⟩,⟨Z3341,(R Z7012 u110 110),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3675,(R Z7237 u64 64),(R u68 Z163 68)⟩,⟨(R u53 Z1041 53),Z4530,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1937,(R Z5486 u91 91),Z1937,Z1937⟩,⟨(R u117 Z2784 117),(R Z6546 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3875,(R (R Z7369 u31 31) u64 64),(R u4 Z347 4)⟩,⟨Z1180,Z4722,Z1180,Z1180⟩,⟨(R u120 Z2072 120),Z5693,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2940 121),Z6759,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4218 u107 107),Z7540,(R u68 Z580 68)⟩,⟨(R u32 Z1407 32),(R Z5164 u107 107),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2346 u110 110),Z6022,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6916 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4350 u91 91),(R Z7722 u64 64),(R u65 Z851 65)⟩,⟨(R Z1738 u42 42),Z5329,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2645,Z6274,Z2645,Z2645⟩,⟨Z3412,(R Z7035 u64 64),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R (R Z7128 u30 30) u31 31),(R u65 Z21 65)⟩,⟨Z916,Z4390,(R (R Z7768 u30 30) u64 64),Z916⟩,⟨(R Z1815 u107 107),(R Z5382 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 Z2699 120),Z6374,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z206 65),Z3738,(R (R Z7264 u31 31) u64 64),(R u65 Z206 65)⟩,⟨Z1105,(R Z4610 u107 107),Z1105,Z1105⟩,⟨Z1981,Z5534,Z1981,Z1981⟩,⟨(R u117 Z2846 117),Z6634,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z410,Z3954,(R Z7434 u30 30),Z410⟩,⟨(R u57 Z1244 57),Z5076,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z5793 u107 107),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6819 u30 30),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z644,Z4265,(R (R Z7596 u30 30) u64 64),Z644⟩,⟨Z1485,Z5207,Z1485,Z1485⟩,⟨Z2441,(R Z6100 u64 64),Z2441,Z2441⟩,⟨Z3247,Z6944,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3570,Z7177,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z968 u91 91),Z4472,(R Z7807 u64 64),(R Z968 u91 91)⟩,⟨(R u68 Z1853 68),Z5417,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2729 53),(R Z6448 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z256 78),Z3787,Z7290,(R u78 Z256 78)⟩,⟨Z1126,Z4641,Z1126,Z1126⟩,⟨Z2014,Z5565,Z2014,Z2014⟩,⟨(R u120 Z2903 120),(R Z6694 u110 110),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4156 u107 107),(R Z7458 u31 31),(R u106 (R u78 Z473 78) 106)⟩,⟨(R Z1311 u30 30),(R Z5099 u91 91),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2215,Z5830,Z2215,Z2215⟩,⟨Z3052,(R Z6859 u110 110),Z3052,Z3052⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4301,(R Z7663 u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1548 u96 96),Z5257,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 Z2505 112),Z6174,(R u112 Z2505 112),(R u112 Z2505 112)⟩,⟨(R u120 (R u112 Z3304 112) 120),Z6990,(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3619,Z7199,(R u4 Z145 4)⟩,⟨(R u68 Z1006 68),Z4504,(R (R Z7845 u64 64) u110 110),(R u68 Z1006 68)⟩,⟨(R u117 Z1905 117),(R Z5456 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2752 117),(R Z6498 u31 31),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3841,(R Z7344 u31 31),(R Z328 u79 79)⟩,⟨Z1163,Z4690,Z1163,Z1163⟩,⟨(R Z2052 u48 48),Z5661,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2926 57),Z6729,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z546,Z4182,(R Z7487 u64 64),Z546⟩,⟨(R Z1363 u31 31),Z5136,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2304,Z5966,Z2304,Z2304⟩,⟨Z3100,Z6901,Z3100,Z3100⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),(R Z4322 u91 91),(R Z7702 u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨Z1680,Z5310,Z1680,Z1680⟩,⟨Z2599,(R Z6229 u64 64),Z2599,Z2599⟩,⟨Z3355,Z7019,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3690,Z7242,(R u68 Z167 68)⟩,⟨(R u117 Z1059 117),Z4541,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1945,(R Z5497 u91 91),Z1945,Z1945⟩,⟨(R u117 Z2788 117),(R Z6562 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3879,Z7385,(R u68 Z361 68)⟩,⟨(R u32 Z1187 32),Z4727,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 Z2095 57),Z5707,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2944 121),(R Z6763 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4230,(R Z7551 u64 64),(R u68 Z587 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5170,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6034,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨(R (R Z3181 u30 30) u64 64),Z6924,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z882,(R Z4361 u91 91),(R Z7727 u110 110),Z882⟩,⟨(R u106 Z1749 106),Z5335,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2660,Z6302,Z2660,Z2660⟩,⟨Z3418,(R Z7043 u30 30),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3538,(R (R Z7133 u30 30) u110 110),(R u65 Z26 65)⟩,⟨Z932,Z4402,(R Z7784 u31 31),Z932⟩,⟨(R u4 Z1822 4),Z5391,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2706,Z6394,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z213 65),Z3743,Z7273,(R u65 Z213 65)⟩,⟨Z1113,(R Z4616 u107 107),Z1113,Z1113⟩,⟨Z1995,Z5540,Z1995,Z1995⟩,⟨(R u120 Z2891 120),(R Z6649 u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4122,(R Z7440 u110 110),(R u65 Z427 65)⟩,⟨(R u57 Z1253 57),Z5082,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5805 u107 107),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 Z3002 57),(R Z6830 u31 31),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4277 u107 107),Z7620,(R u78 Z680 78)⟩,⟨Z1497,(R Z5220 u91 91),Z1497,Z1497⟩,⟨(R u112 Z2487 112),Z6114,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3258,Z6966,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3577,Z7182,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),(R Z4480 u107 107),(R Z7822 u64 64),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),(R Z5423 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),Z6466,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3797,(R Z7298 u31 31),(R u78 Z268 78)⟩,⟨Z1135,Z4646,Z1135,Z1135⟩,⟨Z2022,Z5576,Z2022,Z2022⟩,⟨(R u120 Z2907 120),(R Z6706 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u106 Z482 106),Z4160,(R Z7470 u110 110),(R u106 Z482 106)⟩,⟨Z1315,(R Z5106 u107 107),Z1315,Z1315⟩,⟨(R (R Z2264 u42 42) u48 48),Z5854,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3075 u64 64),(R Z6868 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z707 15),Z4305,(R Z7681 u64 64),(R u15 Z707 15)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5277 u107 107),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6189,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3322,(R Z6998 u30 30),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3633,Z7212,(R u4 Z151 4)⟩,⟨(R u68 Z1013 68),Z4509,(R Z7852 u64 64),(R u68 Z1013 68)⟩,⟨(R u117 Z1913 117),(R (R Z5473 u91 91) u107 107),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2760 53),Z6514,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3860,Z7351,(R Z333 u79 79)⟩,⟨Z1169,Z4700,Z1169,Z1169⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z5675 u107 107),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u121 Z2930 121),Z6740,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4190,Z7501,(R u4 Z555 4)⟩,⟨(R Z1367 u31 31),Z5145,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2320,Z5982,Z2320,Z2320⟩,⟨Z3104,(R Z6908 u31 31),Z3104,Z3104⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R (R Z4334 u91 91) u107 107),(R Z7708 u110 110),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u65 Z1698 65),(R Z5316 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2609,Z6242,Z2609,Z2609⟩,⟨Z3373,Z7025,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3716,(R Z7247 u64 64),(R u68 Z171 68)⟩,⟨(R u117 Z1067 117),Z4546,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1957,(R Z5506 u91 91),Z1957,Z1957⟩,⟨(R u53 Z2818 53),(R Z6578 u31 31),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3883,(R Z7396 u64 64),(R u68 Z371 68)⟩,⟨(R Z1205 u56 56),Z4731,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2102 57),(R Z5722 u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2948 57),(R Z6783 u30 30),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z595,Z4236,(R Z7561 u110 110),Z595⟩,⟨(R (R Z1445 u91 91) u96 96),Z5181,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2413,Z6050,Z2413,Z2413⟩,⟨Z3206,(R Z6928 u110 110),Z3206,Z3206⟩⟩,⟨⟨Z891,(R Z4365 u91 91),(R Z7732 u64 64),Z891⟩,⟨Z1761,Z5352,Z1761,Z1761⟩,⟨Z2665,Z6318,Z2665,Z2665⟩,⟨Z3427,(R Z7067 u64 64),Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36749 ok36749)
