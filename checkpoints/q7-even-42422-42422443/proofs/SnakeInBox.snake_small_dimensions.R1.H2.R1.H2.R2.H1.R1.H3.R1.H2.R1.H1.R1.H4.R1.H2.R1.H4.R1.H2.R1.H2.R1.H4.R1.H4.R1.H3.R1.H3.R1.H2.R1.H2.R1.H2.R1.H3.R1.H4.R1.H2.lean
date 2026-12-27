import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s25922 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060384773) (lf 90117) (lf 90117)) (node (lf 8412526037914533249156) (lf 8486430111093989425198) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007486173379) (lf 1022413882771505178) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315693645) (lf 8117450189224807006246) (lf 7315693645) (lf 7315693645))) (node (node (lf 1138699) (lf 98964502642695) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 8412697182392592056374) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 124807858847814) (lf 1695823) (lf 1695823)) (lf 7986667575)) (node (node (lf 14161240211) (lf 117653516222469) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 981897974504915022) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108004270018969750) (lf 7010438366023221690382) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3162391)) (node (node (lf 14832328853) (lf 8456732679) (lf 14832328853) (lf 14832328853)) (node (lf 4228341807) (lf 1022399588180606988) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280612) (lf 7969714098252183502870) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424597))) (node (node (node (lf 1204359) (lf 125353386082348) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 1035923579323858990) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047159881) (lf 1022421579755667488) (lf 7047159881) (lf 7047159881)) (node (lf 8523735087) (lf 8117423173124600873008) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887797121270329483268) (lf 918836587491065914) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781442908838841073806) (lf 7896134307331279798330) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 1022438074980466758) (lf 1712209) (lf 1712209)) (lf 16443580633)) (node (node (lf 84023517546404981246148614) (lf 8926511188) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 113258020077646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 8560009904213916385294) (lf 121510733439179) (lf 121510733439179)) (lf 3408175)) (node (node (lf 990895282853200020) (lf 112155823800364) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 105015911309487) (lf 1022399588314824718) (lf 105015911309487) (lf 105015911309487)) (node (lf 108203214782563847118798886) (lf 990895282181603350) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375461))) (node (node (node (lf 1220741) (lf 95663149137925) (lf 1220741) (lf 1220741)) (node (lf 11342766245) (lf 8043744285419708792884) (lf 11342766245) (lf 11342766245)) (node (lf 6107521035) (lf 1022413883576811558) (lf 6107521035) (lf 6107521035)) (node (lf 974931) (lf 972881985733853246) (lf 974931) (lf 974931))) (node (node (lf 1140973581) (lf 112155823800325) (lf 1140973581) (lf 1140973581)) (node (lf 97318457376912) (lf 8486484160886587736122) (lf 97318457376912) (lf 97318457376912)) (node (lf 5839167571) (lf 7010438364923710062604) (lf 5839167571) (lf 5839167571)) (lf 1711436586065756252)) (node (node (lf 5972959257) (lf 1035947767908483077) (lf 5972959257) (lf 5972959257)) (node (lf 3825655861) (lf 126452293746772) (lf 3825655861) (lf 3825655861)) (node (lf 1810637) (lf 6493947549655459119124) (lf 1810637) (lf 1810637)) (lf 3359035)) (node (node (lf 221207) (lf 117655261069356) (lf 221207) (lf 221207)) (node (lf 13356277955) (lf 1022399588717477908) (lf 13356277955) (lf 13356277955)) (node (lf 15638257865) (lf 7969849208440028119066) (lf 15638257865) (lf 15638257865)) (lf 3285391))) (node (node (node (lf 79791760605869320014184452) (lf 918833288956182580) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959808043) (lf 8043699250522946633782) (lf 3959808043) (lf 3959808043)) (node (lf 51132458639373) (lf 1022424879364341808) (lf 51132458639373) (lf 51132458639373)) (lf 2007157)) (node (node (lf 14026940557) (lf 113258758045774) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 112158642438220) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 7969786150348663422988) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3293449)) (node (node (lf 50031738707987) (lf 125352647884805) (lf 50031738707987) (lf 50031738707987)) (node (lf 11585104751532957843482) (lf 1026940570264436826) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14564335777) (lf 972880883537870868) (lf 14564335777) (lf 14564335777)) (lf 3260741)) (node (node (lf 11476967587) (lf 6863008546213539004462) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 1022405086409916438) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941731) (lf 7969849211738563002400) (lf 1941731) (lf 1941731)) (lf 3219847)))) (node (node (node (node (lf 548871) (lf 100064484048940) (lf 548871) (lf 548871)) (node (lf 56628540153895) (lf 981880382318870574) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466154191170060422) (lf 1022424877887946778) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315497005) (lf 7969822198936891752496) (lf 7315497005) (lf 7315497005))) (node (node (lf 5033271307) (lf 100061195714565) (lf 5033271307) (lf 5033271307)) (node (lf 34637770711055) (lf 981884782781349942) (lf 34637770711055) (lf 34637770711055)) (node (lf 5302181903) (lf 127558584074344) (lf 5302181903) (lf 5302181903)) (lf 16577781975)) (node (node (lf 46732801155093) (lf 119855693643860) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 8043744299713359953998) (lf 1499191) (lf 1499191)) (node (lf 1549287205854937112) (lf 8559964868217642598414) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3195173)) (node (node (lf 10805747853) (lf 1026916379263352876) (lf 10805747853) (lf 10805747853)) (node (lf 516151) (lf 1022408384273760268) (lf 516151) (lf 516151)) (node (lf 130307766132901) (lf 6789194535126662774806) (lf 130307766132901) (lf 130307766132901)) (lf 3211609))) (node (node (node (lf 1335435) (lf 8926396460) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 7600977391653600460852) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012103) (lf 1022435873407041568) (lf 15638012103) (lf 15638012103)) (node (lf 16040714415) (lf 7674737344151785357360) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 102263507550266) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 927843786141843514) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 1044959922079203408) (lf 62127843418129) (lf 62127843418129)) (lf 1908921)) (node (node (lf 963853893275631750) (lf 981902375437156438) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107859607) (lf 1026938369496236116) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020867820241050) (lf 7674638246268285353998) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3309873)) (node (node (lf 2214813719) (lf 112158642372652) (lf 2214813719) (lf 2214813719)) (node (lf 12819316910) (lf 1022408384407977998) (lf 12819316910) (lf 12819316910)) (node (lf 128108608413863) (lf 8560145016600784257046) (lf 128108608413863) (lf 128108608413863)) (lf 3539301))) (node (node (node (lf 188423) (lf 1026916379263352837) (lf 188423) (lf 188423)) (node (lf 11879653541) (lf 981883682330198068) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 1022424878693253158) (lf 13758980235) (lf 13758980235)) (node (lf 111830139851395718072385586) (lf 990899682778251332) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214731789) (lf 963882479503720524) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 1026922977944174650) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 6493974566855176880140) (lf 14430134419) (lf 14430134419)) (lf 14093884496544902529086)) (node (node (lf 12416393367) (lf 119855089664005) (lf 12416393367) (lf 12416393367)) (node (lf 3825639449) (lf 8486484176279750525014) (lf 3825639449) (lf 3825639449)) (node (lf 745551) (lf 7969714097152671875092) (lf 745551) (lf 745551)) (lf 3506491)) (node (node (lf 4228046863) (lf 119854284357676) (lf 4228046863) (lf 4228046863)) (node (lf 14161600707) (lf 1022408384810631188) (lf 14161600707) (lf 14161600707)) (node (lf 1049465172316979368) (lf 7231916398394055458848) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457393))) (node (node (node (lf 1646727) (lf 98964972666932) (lf 1646727) (lf 1646727)) (node (lf 11745452171) (lf 8412643139197063512118) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082829) (lf 990888681689284656) (lf 114912724082829) (lf 114912724082829)) (lf 7852564565)) (node (node (lf 1204243) (lf 981897974504865799) (lf 1204243) (lf 1204243)) (node (lf 11363716797751741530132) (lf 963882478899740748) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 5973401671) (lf 855787292689154060) (lf 5973401671) (lf 5973401671)) (lf 3244301)) (node (node (lf 12550627467) (lf 126451354222597) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559979) (lf 119855089844314) (lf 105016045559979) (lf 105016045559979)) (node (lf 827491) (lf 8117423157731438084116) (lf 827491) (lf 827491)) (lf 3211591)) (node (node (lf 29140078338083) (lf 837765193840148526) (lf 29140078338083) (lf 29140078338083)) (node (lf 1026930679425286276) (lf 124807187447830) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958091) (lf 8117504229121800667168) (lf 1958091) (lf 1958091)) (lf 3441021)))) (node (node (node (node (lf 286739) (lf 113258623778860) (lf 286739) (lf 286739)) (node (lf 88859811120682653817520134) (lf 8486466139891008454702) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416071) (lf 1022438072027676698) (lf 5436416071) (lf 5436416071)) (node (lf 7584211047) (lf 891816092124102704) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403045515) (lf 1035927976698888197) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155303) (lf 1026920779055136822) (lf 105015240155303) (lf 105015240155303)) (node (lf 131405666967751) (lf 1044959920871243838) (lf 131405666967751) (lf 131405666967751)) (lf 2023641)) (node (node (lf 10182981059645284720644) (lf 126450682986501) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638441930775) (lf 963883578411368526) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777879) (lf 7969687072256372719630) (lf 1777879) (lf 1777879)) (lf 3162407)) (node (node (lf 14832377997) (lf 963870381587218476) (lf 14832377997) (lf 14832377997)) (node (lf 1040447) (lf 1022421578413490188) (lf 1040447) (lf 1040447)) (node (lf 9003074085041039229124) (lf 7969786155846221561878) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3391835))) (node (node (node (lf 1597603) (lf 8926511148) (lf 1597603) (lf 1597603)) (node (lf 3825541159) (lf 8412643138097551884340) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 1022413883442593828) (lf 14564335817) (lf 14564335817)) (node (lf 13577312605488510992432) (lf 8560262124484747264048) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 113809185431691) (lf 102262903357445) (lf 113809185431691) (lf 113809185431691)) (node (lf 7583703085) (lf 1026922976333430842) (lf 7583703085) (lf 7583703085)) (node (lf 12396716465226405969936) (lf 5682236762817187397644) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1024123)) (node (node (lf 1677910037) (lf 1026938371845161046) (lf 1677910037) (lf 1677910037)) (node (lf 105015642742935) (lf 117656200593492) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810525) (lf 7305766415188206534670) (lf 1810525) (lf 1810525)) (lf 3473717)) (node (node (lf 2214780943) (lf 113258154016812) (lf 2214780943) (lf 2214780943)) (node (lf 4228259873) (lf 124807187382286) (lf 4228259873) (lf 4228259873)) (node (lf 9076870067985174806694) (lf 6493974574551758274586) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457383))) (node (node (node (lf 1237127) (lf 1035923580733145134) (lf 1237127) (lf 1237127)) (node (lf 15637815465) (lf 1026919679409291316) (lf 15637815465) (lf 15637815465)) (node (lf 14698504387) (lf 1044959919260631078) (lf 14698504387) (lf 14698504387)) (node (lf 2023651) (lf 990906279848018000) (lf 2023651) (lf 2023651))) (node (node (lf 5436088337) (lf 1035940073407561804) (lf 5436088337) (lf 5436088337)) (node (lf 12550840499) (lf 8043708269816829296716) (lf 12550840499) (lf 12550840499)) (node (lf 48933972369429) (lf 7674566187574735667212) (lf 48933972369429) (lf 48933972369429)) (lf 3416479)) (node (node (lf 12416458905) (lf 119855223881733) (lf 12416458905) (lf 12416458905)) (node (lf 12416639145) (lf 8486529212276024311894) (lf 12416639145) (lf 12416639145)) (node (lf 1040471) (lf 846773496901402644) (lf 1040471) (lf 1040471)) (lf 3408193)) (node (node (lf 1318945) (lf 125351842578476) (lf 1318945) (lf 1318945)) (node (lf 55531042021443) (lf 1022421578950361108) (lf 55531042021443) (lf 55531042021443)) (node (lf 892971) (lf 846777895753285664) (lf 892971) (lf 892971)) (lf 3391859))) (node (node (node (lf 1646725) (lf 1026919680013271092) (lf 1646725) (lf 1646725)) (node (lf 26941055082509) (lf 981884780365381686) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 1022421581366280248) (lf 130306155323533) (lf 130306155323533)) (lf 2007221)) (node (node (lf 10134659219) (lf 1035941173053407310) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 981896877275037772) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 8117423153333391573004) (lf 135804250415303) (lf 135804250415303)) (lf 3162383)) (node (node (lf 120409073868939) (lf 126452763705446) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227824150620029098) (lf 1035953267077333092) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876195) (lf 7010456384819777716246) (lf 1876195) (lf 1876195)) (lf 3342663)) (node (node (lf 88255274378863047984037892) (lf 837765196658720814) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687948871) (lf 1022425977131155478) (lf 56630687948871) (lf 56630687948871)) (node (lf 1663147) (lf 8117360116132747804708) (lf 1663147) (lf 1663147)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 117656670355500) (lf 1138821) (lf 1138821)) (node (lf 127005875314855) (lf 981880384600621102) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973286981) (lf 792721501991600160) (lf 5973286981) (lf 5973286981)) (node (lf 8523735143) (lf 1044938479454978096) (lf 8523735143) (lf 8523735143))) (node (node (lf 7453250302387237781643) (lf 100064484622390) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105904783) (lf 918836584202731578) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781587041621250719886) (lf 1022438074846249028) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16577667257)) (node (node (lf 1237015) (lf 8322187269) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 981897976920883278) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777817) (lf 7010483402019495477262) (lf 1777817) (lf 1777817)) (lf 3375405)) (node (node (lf 14832607381) (lf 963872580610506796) (lf 14832607381) (lf 14832607381)) (node (lf 69823216705583) (lf 1022435872064864268) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074083391570215076) (lf 855787293360242710) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539291))) (node (node (node (lf 172037) (lf 819750798618968110) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 963869282075836468) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 1022424878559035428) (lf 1663051) (lf 1663051)) (node (lf 958563) (lf 8560145035292481929272) (lf 958563) (lf 958563))) (node (node (lf 927820697673220230) (lf 102263037575175) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97318457376912) (lf 8486466146488078221370) (lf 97318457376912) (lf 97318457376912)) (node (lf 14027432137) (lf 5903624713299868942348) (lf 14027432137) (lf 14027432137)) (lf 2056411)) (node (node (lf 2214797333) (lf 117656804884566) (lf 2214797333) (lf 2214797333)) (node (lf 9076653869361651925142) (lf 119855089664084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718556749) (lf 8117450176030667472910) (lf 68725718556749) (lf 68725718556749)) (lf 3211577)) (node (node (lf 270351) (lf 8456405036) (lf 270351) (lf 270351)) (node (lf 175926021586976) (lf 1022431474152505358) (lf 175926021586976) (lf 175926021586976)) (node (lf 13282128667113555558440) (lf 8117288053041151606810) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359083))) (node (node (node (lf 335889) (lf 95665967710215) (lf 335889) (lf 335889)) (node (lf 3154485291) (lf 98964503232564) (lf 3154485291) (lf 3154485291)) (node (lf 51132458688525) (lf 103365905178672) (lf 51132458688525) (lf 51132458688525)) (node (lf 1859795) (lf 8117450202418946539582) (lf 1859795) (lf 1859795))) (node (node (lf 11879456911) (lf 112159112544332) (lf 11879456911) (lf 11879456911)) (node (lf 12282388643) (lf 1026932871938080844) (lf 12282388643) (lf 12282388643)) (node (lf 51133264076821) (lf 846773496364531724) (lf 51133264076821) (lf 51133264076821)) (lf 3178761)) (node (node (lf 1269787) (lf 1035953265466703877) (lf 1269787) (lf 1269787)) (node (lf 833265998702641304) (lf 117656200904790) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1810641) (lf 7969786154746709934100) (lf 1810641) (lf 1810641)) (lf 3547567)) (node (node (lf 1319057) (lf 8456634412) (lf 1319057) (lf 1319057)) (node (lf 97926090784102505085681668) (lf 1022435872601735188) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811051) (lf 855787294031331360) (lf 811051) (lf 811051)) (lf 3539315))) (node (node (node (lf 1384601) (lf 98964368424965) (lf 1384601) (lf 1384601)) (node (lf 90673421184014633310388236) (lf 8412679167994082541622) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707800064226900869260) (lf 1022438074040942648) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523800663)) (node (node (lf 10403111059) (lf 113258758373454) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 112158508449868) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270019068102) (lf 5682272792713718054926) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3227925)) (node (node (lf 12684894363) (lf 8926511216) (lf 12684894363) (lf 12684894363)) (node (lf 12685107381) (lf 126452293927014) (lf 12685107381) (lf 12685107381)) (node (lf 1876069) (lf 6493974572352735019030) (lf 1876069) (lf 1876069)) (lf 3211601)) (node (node (lf 125906229436579) (lf 927837186387722286) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848774) (lf 1044959918186889238) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8389533805) (lf 8117540260117842952228) (lf 8389533805) (lf 8389533805)) (lf 3473791))))) (node (node (node (node (node (lf 90119) (lf 119855827861509) (lf 90119) (lf 90119)) (node (lf 1026919682161262724) (lf 927837188266770478) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127008023109831) (lf 1022418280818081818) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693613) (lf 846777896827027504) (lf 7315693613) (lf 7315693613))) (node (node (lf 1006739467) (lf 98965107228724) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994343) (lf 8486484158687564480566) (lf 34637904994343) (lf 34637904994343)) (node (lf 5436465223) (lf 124808529936464) (lf 5436465223) (lf 5436465223)) (lf 2023655)) (node (node (lf 7748434236364146507923) (lf 117656670355540) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 1035941170838667342) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 7674521152677973508110) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211543)) (node (node (lf 12684845197) (lf 9060728956) (lf 12684845197) (lf 12684845197)) (node (lf 516155) (lf 1022401787203895308) (lf 516155) (lf 516155)) (node (lf 107598382910851810972958756) (lf 8117288050842128351254) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3473749))) (node (node (node (lf 1335431) (lf 126450682658821) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 95665968250926) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490512069) (lf 1022424878290599968) (lf 13490512069) (lf 13490512069)) (node (lf 7449731119) (lf 7674728336952530599984) (lf 7449731119) (lf 7449731119))) (node (node (lf 13758472331) (lf 927843786745823290) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959783715651726) (lf 8043708259921224646714) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434573) (lf 1044959921408114758) (lf 62127843434573) (lf 62127843434573)) (lf 16443580601)) (node (node (lf 118209782161559) (lf 8456404999) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730988573316399126) (lf 113258154295374) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733373595) (lf 846767998940528654) (lf 121510733373595) (lf 121510733373595)) (lf 3440943)) (node (node (lf 990895282853200012) (lf 963882476215304236) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 105015844192430) (lf 1022401787338113038) (lf 105015844192430) (lf 105015844192430)) (node (lf 108203214782563297027211302) (lf 7674701301061115166742) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391845))) (node (node (node (lf 1351813) (lf 95666437783598) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 8412679166894570913844) (lf 11879653543) (lf 11879653543)) (node (lf 13893214411) (lf 1022418281623388198) (lf 13893214411) (lf 13893214411)) (node (lf 974899) (lf 990896384243367998) (lf 974899) (lf 974899))) (node (node (lf 2214731791) (lf 112159112200268) (lf 2214731791) (lf 2214731791)) (node (lf 11879645328) (lf 981886980865081402) (lf 11879645328) (lf 11879645328)) (node (lf 6107603027) (lf 7231799293808627335180) (lf 6107603027) (lf 6107603027)) (lf 1711436586065690716)) (node (node (lf 5973155865) (lf 1035947769988956250) (lf 5973155865) (lf 5973155865)) (node (lf 3825655849) (lf 8456634452) (lf 3825655849) (lf 3825655849)) (node (lf 8523571287) (lf 6493974571253223391252) (lf 8523571287) (lf 8523571287)) (lf 3391803)) (node (node (lf 4228079631) (lf 117656200593452) (lf 4228079631) (lf 4228079631)) (node (lf 13624713411) (lf 1022401787740766228) (lf 13624713411) (lf 13624713411)) (node (lf 15638257833) (lf 6789194540624220913696) (lf 15638257833) (lf 15638257833)) (lf 3375473))) (node (node (node (lf 1187975) (lf 927840488210939956) (lf 1187975) (lf 1187975)) (node (lf 3959775267) (lf 8412634131997808754742) (lf 3959775267) (lf 3959775267)) (node (lf 100344827939109294114947140) (lf 1022425978875985968) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8389566565)) (node (node (lf 11879587985) (lf 963883578881130574) (lf 11879587985) (lf 11879587985)) (node (lf 29140480991253) (lf 8043744298613848326220) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 8117360102938608271372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3326217)) (node (node (lf 50031738707979) (lf 125353252061284) (lf 50031738707979) (lf 50031738707979)) (node (lf 11585104749883086422042) (lf 1035947768579670106) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1777825) (lf 990895282047385620) (lf 1777825) (lf 1777825)) (lf 3293509)) (node (node (lf 12013838499) (lf 819750797209681966) (lf 12013838499) (lf 12013838499)) (node (lf 125907840344261) (lf 1022407285433204758) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941707) (lf 8117423164328507850784) (lf 1941707) (lf 1941707)) (lf 3375485)))) (node (node (node (node (lf 155659) (lf 102258474057733) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 1026916379263664174) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489704943750) (lf 1022425977399590938) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676941) (lf 8117396151526836600880) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812062219) (lf 100064484294710) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 8486529194683838267446) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364581849158054887438) (lf 1022424880303865918) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 16577781943)) (node (node (lf 10182836929063844724740) (lf 119855827861588) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772796967) (lf 8486466157483194499150) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691760790363645214744) (lf 5903651735997144842254) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3227941)) (node (node (lf 12684894357) (lf 95665967710252) (lf 12684894357) (lf 12684894357)) (node (lf 8523341879) (lf 1022413881831981068) (lf 8523341879) (lf 8523341879)) (node (lf 134705812644037) (lf 846773497035620374) (lf 134705812644037) (lf 134705812644037)) (lf 3277145))) (node (node (node (lf 1597579) (lf 7516553223) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 918833285667848244) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 1022438072430329888) (lf 14027399365) (lf 14027399365)) (node (lf 62129856913489) (lf 7969930285327948841008) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5301739535) (lf 963872580610506757) (lf 5301739535) (lf 5301739535)) (node (lf 3288719405) (lf 927843786276061242) (lf 3288719405) (lf 3288719405)) (node (lf 12396576851988690042896) (lf 1022438076188426328) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1777849)) (node (node (lf 7896026202252887867526) (lf 981902375571374166) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669479) (lf 1035945568885194836) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126020867820175514) (lf 855787292823371790) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3375413)) (node (node (lf 2214813711) (lf 963883575726948396) (lf 2214813711) (lf 2214813711)) (node (lf 12819284142) (lf 792711606386950158) (lf 12819284142) (lf 12819284142)) (node (lf 9076870068535266394310) (lf 7674728322658879438870) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359079))) (node (node (node (lf 319495) (lf 1026916381478387758) (lf 319495) (lf 319495)) (node (lf 12416524453) (lf 981883683135504436) (lf 12416524453) (lf 12416524453)) (node (lf 13893198019) (lf 1022425978204897318) (lf 13893198019) (lf 13893198019)) (node (lf 2023669) (lf 1044942878306795588) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 981896877879017548) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 102263038017594) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 6789122472035066576908) (lf 14698569923) (lf 14698569923)) (lf 3162371)) (node (node (lf 14563877015) (lf 119855693922394) (lf 14563877015) (lf 14563877015)) (node (lf 11511025036863824265240) (lf 981902374027870294) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1040475) (lf 6493992585651732906004) (lf 1040475) (lf 1040475)) (lf 3522875)) (node (node (lf 188431) (lf 119855089664044) (lf 188431) (lf 188431)) (node (lf 14161633475) (lf 1022413882368851988) (lf 14161633475) (lf 14161633475)) (node (lf 909421) (lf 7674638256163890004000) (lf 909421) (lf 909421)) (lf 3482023))) (node (node (node (lf 1187973) (lf 963869282075574277) (lf 1187973) (lf 1187973)) (node (lf 12550758563) (lf 927841586313281590) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301381) (lf 1022438073504071728) (lf 121510062301381) (lf 121510062301381)) (lf 7852564533)) (node (node (lf 1543675923) (lf 981897977524863054) (lf 1543675923) (lf 1543675923)) (node (lf 93091568007182266614972436) (lf 8412697194487219961932) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5973401623) (lf 972880883000999948) (lf 5973401623) (lf 5973401623)) (lf 3260685)) (node (node (lf 14698111115) (lf 126452763590758) (lf 14698111115) (lf 14698111115)) (node (lf 105016045559963) (lf 119855224062042) (lf 105016045559963) (lf 105016045559963)) (node (lf 843875) (lf 8117450179329202356244) (lf 843875) (lf 843875)) (lf 3227975)) (node (node (lf 55528894308389) (lf 7896044228741662457902) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026932878448541828) (lf 855766399216762902) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958059) (lf 846773497975144484) (lf 1958059) (lf 1958059)) (lf 3473789)))) (node (node (node (node (lf 548883) (lf 113258757996588) (lf 548883) (lf 548883)) (node (lf 96218610196643) (lf 963865985285799982) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973286983) (lf 1044959918455324698) (lf 5973286983) (lf 5973286983)) (node (lf 8523751535) (lf 936852088397889584) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476787339) (lf 1035927978779656246) (lf 11476787339) (lf 11476787339)) (node (lf 97318524477583) (lf 1035927978309894198) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858267791) (lf 1022425980218163268) (lf 114912858267791) (lf 114912858267791)) (lf 2023609)) (node (node (lf 12147925139) (lf 126452763508820) (lf 12147925139) (lf 12147925139)) (node (lf 31339772698647) (lf 8412697195586731589710) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384969) (lf 8117261024846317568014) (lf 14564384969) (lf 14564384969)) (lf 3211559)) (node (node (lf 14832607393) (lf 981884780365135916) (lf 14832607393) (lf 14832607393)) (node (lf 4228341815) (lf 1022424876948422668) (lf 4228341815) (lf 4228341815)) (node (lf 9003074085041039229092) (lf 8117360108436166410262) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440987))) (node (node (node (lf 7158066364012550996100) (lf 8456077319) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 8486430114392524308532) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 1022418281489170468) (lf 15638077641) (lf 15638077641)) (node (lf 13577312605488510795824) (lf 855787295641944120) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 113811198713999) (lf 102263507877946) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703081) (lf 1035930175722389562) (lf 7583703081) (lf 7583703081)) (node (lf 14027448525) (lf 5903597691702104670220) (lf 14027448525) (lf 14027448525)) (lf 1040507)) (node (node (lf 2214797335) (lf 1035945570965700694) (lf 2214797335) (lf 2214797335)) (node (lf 135802505322663) (lf 1026940568519524436) (lf 135802505322663) (lf 135802505322663)) (node (lf 51133398294605) (lf 7674701296663068655630) (lf 51133398294605) (lf 51133398294605)) (lf 3522869)) (node (node (lf 4228128791) (lf 117653516222508) (lf 4228128791) (lf 4228128791)) (node (lf 3825606689) (lf 1022421578547707918) (lf 3825606689) (lf 3825606689)) (node (lf 1908841) (lf 7010483408616565243930) (lf 1908841) (lf 1908841)) (lf 3211625))) (node (node (node (lf 1368199) (lf 95666438012974) (lf 1368199) (lf 1368199)) (node (lf 15637881001) (lf 1026919679543509044) (lf 15637881001) (lf 15637881001)) (node (lf 14698504331) (lf 1022418282294476848) (lf 14698504331) (lf 14698504331)) (node (lf 2023635) (lf 1044949475376562256) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 112159112429644) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 927853681746493516) (lf 12148170915) (lf 12148170915)) (node (lf 51132995624981) (lf 8117288045344570212364) (lf 51132995624981) (lf 51132995624981)) (lf 3514795)) (node (node (lf 14563942553) (lf 119855693938778) (lf 14563942553) (lf 14563942553)) (node (lf 12416639129) (lf 1026938371106963542) (lf 12416639129) (lf 12416639129)) (node (lf 1040463) (lf 7010555462912068419604) (lf 1040463) (lf 1040463)) (lf 3440961)) (node (node (lf 270361) (lf 125352647884844) (lf 270361) (lf 270361)) (node (lf 55530505183301) (lf 1022424877485293588) (lf 55530505183301) (lf 55530505183301)) (node (lf 909411) (lf 7674674284960909033504) (lf 909411) (lf 909411)) (lf 3424627))) (node (node (node (lf 1253521) (lf 1035926877187244037) (lf 1253521) (lf 1253521)) (node (lf 59926403915789) (lf 1026920777310175286) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 1022424879901212728) (lf 121509793800333) (lf 121509793800333)) (lf 16443547829)) (node (node (lf 10403094675) (lf 113258624057422) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 981896877409255500) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 8117450174931155845132) (lf 119311441649815) (lf 119311441649815)) (lf 3211535)) (node (node (lf 981886983751221386) (lf 126452897923174) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150620029082) (lf 125352782200932) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892579) (lf 7674539171474529533974) (lf 1892579) (lf 1892579)) (lf 3375437)) (node (node (lf 88255274414891845003001860) (lf 918829987132964910) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98530627489893313900199942) (lf 1022431474689376278) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023323630321834) (lf 7231952429390097743908) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 119852807585797) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 981880384734838830) (lf 100617059360931) (lf 100617059360931)) (node (lf 7047028805) (lf 1022413883174158368) (lf 7047028805) (lf 7047028805)) (node (lf 7449927759) (lf 7231979457584931782704) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155085) (lf 100064484638774) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 7896125300132025040954) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071971074416656526) (lf 1044959921273897028) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 2007273)) (node (node (lf 3691192343) (lf 8926494804) (lf 3691192343) (lf 3691192343)) (node (lf 65424633159703) (lf 1026933973060452430) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869851) (lf 7674566188674247294990) (lf 6241869851) (lf 6241869851)) (lf 3457325)) (node (node (lf 14832607373) (lf 1026922976333217836) (lf 14832607373) (lf 14832607373)) (node (lf 8523341883) (lf 1022438071088152588) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 891816090379272214) (lf 1892455) (lf 1892455)) (lf 3342685))) (node (node (node (lf 303109) (lf 837765197128482862) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 981883680853753908) (lf 3825606697) (lf 3825606697)) (node (lf 5302231115) (lf 1022425978070679588) (lf 5302231115) (lf 5302231115)) (node (lf 958547) (lf 8560280143281303289912) (lf 958547) (lf 958547))) (node (node (lf 927837190414786694) (lf 102263642112058) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879694504) (lf 963872582355566650) (lf 11879694504) (lf 11879694504)) (node (lf 14027432081) (lf 6493920523659648335884) (lf 14027432081) (lf 14027432081)) (lf 2056379)) (node (node (lf 3825410069) (lf 117656670683222) (lf 3825410069) (lf 3825410069)) (node (lf 9076626847213796245654) (lf 119855223881812) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1567303803656110156) (lf 5903633724897170210836) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3277113)) (node (node (lf 516129) (lf 981902372551442476) (lf 516129) (lf 516129)) (node (lf 1441185969377509408) (lf 1022435872199081998) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 13282160193960214593576) (lf 8560009910810986151962) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3391851))) (node (node (node (lf 598033) (lf 95666572345390) (lf 598033) (lf 598033)) (node (lf 3020251171) (lf 8412553067204515938358) (lf 3020251171) (lf 3020251171)) (node (lf 51132727140421) (lf 138001327194160) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859763) (lf 7674737351848366751806) (lf 1859763) (lf 1859763))) (node (node (lf 14026940559) (lf 112158642372615) (lf 14026940559) (lf 14026940559)) (node (lf 12282388627) (lf 1035940071327039564) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 7010555458514021908492) (lf 48933972254741) (lf 48933972254741)) (lf 3211529)) (node (node (lf 3959644179) (lf 1035953267547095140) (lf 3959644179) (lf 3959644179)) (node (lf 1531963) (lf 8486529214475047567450) (lf 1531963) (lf 1531963)) (node (lf 14832771233) (lf 8117360107336654782484) (lf 14832771233) (lf 14832771233)) (lf 3178821)) (node (node (lf 2617548835) (lf 8456732716) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 1022438071625023508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 614443) (lf 990895282852692000) (lf 614443) (lf 614443)) (lf 3252619))) (node (node (node (lf 1646745) (lf 98964972994612) (lf 1646745) (lf 1646745)) (node (lf 11068532859376786292748) (lf 8486466144289054965814) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707854109071898132620) (lf 1044959920468590648) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523800631)) (node (node (lf 12013723795) (lf 113258624172110) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 112158642667596) (lf 134702591025317) (lf 134702591025317)) (node (lf 972895731106496662) (lf 5903633721598635327502) (lf 972895731106496662) (lf 972895731106496662)) (lf 3277077)) (node (node (lf 14832378011) (lf 9060728944) (lf 14832378011) (lf 14832378011)) (node (lf 12685099188) (lf 8456732784) (lf 12685099188) (lf 12685099188)) (node (lf 57731139018789) (lf 846764700942467094) (lf 57731139018789) (lf 57731139018789)) (lf 3244369)) (node (node (lf 125906229469349) (lf 7896134300734210031662) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007083520195) (lf 1022405086678351898) (lf 127007083520195) (lf 127007083520195)) (node (lf 7584194637) (lf 846773498109362214) (lf 7584194637) (lf 7584194637)) (lf 3539327))))) (node (node (node (node (node (lf 155655) (lf 95666437472300) (lf 155655) (lf 155655)) (node (lf 1026919682362613892) (lf 927837189072076846) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7896134315035445444742) (lf 124807187480602) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501005) (lf 7010591507102250238000) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812045835) (lf 837769595174993974) (lf 1812045835) (lf 1812045835)) (node (lf 26941189316623) (lf 981884781841825846) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523106831) (lf 124809066807384) (lf 44535523106831) (lf 44535523106831)) (lf 2023639)) (node (node (lf 1220629) (lf 117656804573268) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 113258019848270) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 7969669057857863204878) (lf 1777753) (lf 1777753)) (lf 3277079)) (node (node (lf 14832328845) (lf 918829986595848236) (lf 14832328845) (lf 14832328845)) (node (lf 8523341883) (lf 1022405085738827788) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076771388835266596) (lf 8560009908611962896406) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490133))) (node (node (node (lf 1597575) (lf 126452763508780) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 95665968349230) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399367) (lf 1022425977802244128) (lf 14027399367) (lf 14027399367)) (node (lf 16040911055) (lf 7969876242132420296752) (lf 16040911055) (lf 16040911055))) (node (node (lf 13758505101) (lf 927843786880041018) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959783715618958) (lf 8486430117691059191866) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434569) (lf 1022435876628267088) (lf 62127843434569) (lf 62127843434569)) (lf 16443449529)) (node (node (lf 118209782145171) (lf 9060728916) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091751) (lf 113258154393678) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410684874907) (lf 846773496498749454) (lf 120410684874907) (lf 120410684874907)) (lf 3457327)) (node (node (lf 990895282450497676) (lf 981896874993221676) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105015844192430) (lf 1022405085873045518) (lf 105015844192430) (lf 105015844192430)) (node (lf 135805324288199) (lf 7969849206241004863510) (lf 135805324288199) (lf 135805324288199)) (lf 3424613))) (node (node (node (lf 1613957) (lf 963865986695086126) (lf 1613957) (lf 1613957)) (node (lf 12416524455) (lf 963869284760207412) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 124807187578918) (lf 13758980291) (lf 13758980291)) (node (lf 811059) (lf 1044939579771912254) (lf 811059) (lf 811059))) (node (node (lf 3288473615) (lf 112159246417996) (lf 3288473615) (lf 3288473615)) (node (lf 1466419) (lf 981886981670387770) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 7674521151578461880332) (lf 14698602707) (lf 14698602707)) (lf 14020088513050675347548)) (node (node (lf 10268893333) (lf 1035947767908483079) (lf 10268893333) (lf 10268893333)) (node (lf 3825655833) (lf 8456732756) (lf 3825655833) (lf 3825655833)) (node (lf 745559) (lf 846764700808249364) (lf 745559) (lf 745559)) (lf 3440955)) (node (node (lf 221199) (lf 1026940568519524396) (lf 221199) (lf 221199)) (node (lf 14161584323) (lf 1022405086275698708) (lf 14161584323) (lf 14161584323)) (node (lf 15638241481) (lf 846773497706709024) (lf 15638241481) (lf 15638241481)) (lf 3408241))) (node (node (node (lf 1253511) (lf 927840488345157684) (lf 1253511) (lf 1253511)) (node (lf 11745452195) (lf 918834387998048310) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114947084) (lf 1022431476434206768) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8389566549)) (node (node (lf 14027071633) (lf 963883579015348302) (lf 14027071633) (lf 14027071633)) (node (lf 31339638464533) (lf 8486466156383682871372) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 7010591487311040937996) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3178765)) (node (node (lf 12550627475) (lf 125352647884807) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124557991190806554) (lf 1035947769384976474) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1712289) (lf 7231979442191768993812) (lf 1712289) (lf 1712289)) (lf 3342661)) (node (node (lf 8338730055520019054755) (lf 819750798149206062) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 918844288368394372) (lf 1022408384944848918) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941675) (lf 7674728328156437577760) (lf 1941675) (lf 1941675)) (lf 3391869)))) (node (node (node (node (lf 286731) (lf 112155286667269) (lf 286731) (lf 286731)) (node (lf 88858040197222780681601030) (lf 95665968021550) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 1022431474957811738) (lf 1646665) (lf 1646665)) (node (lf 15906668748) (lf 855787295105073200) (lf 15906668748) (lf 15906668748))) (node (node (lf 9597722763) (lf 981884783251111990) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 1026920778115612726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858300615) (lf 1022431477373730878) (lf 114912858300615) (lf 114912858300615)) (lf 16577650871)) (node (node (lf 10182981044251920580612) (lf 125351037140997) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772796951) (lf 963883577471844430) (lf 31339772796951) (lf 31339772796951)) (node (lf 1549287205854838808) (lf 7010456380421731205134) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3260709)) (node (node (lf 14832378005) (lf 1026919677798285356) (lf 14832378005) (lf 14832378005)) (node (lf 516143) (lf 1022418279878557708) (lf 516143) (lf 516143)) (node (lf 134705812644005) (lf 7010555464011580047382) (lf 134705812644005) (lf 134705812644005)) (lf 3342681))) (node (node (node (lf 1335443) (lf 8321859589) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 918833288486420532) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 1044959918857977888) (lf 14564270277) (lf 14564270277)) (node (lf 62129454063665) (lf 8117504237917893689392) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5301985295) (lf 963872583764852794) (lf 5301985295) (lf 5301985295)) (node (lf 62125695688749) (lf 963872580610719802) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901283135817486237712) (lf 1044959922616074328) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 15638143161)) (node (node (lf 963870386017198214) (lf 1026938369496236037) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135802102669463) (lf 117655261069396) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224362949183415074970) (lf 990895281644732430) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391797)) (node (node (lf 4228128795) (lf 981897974504865836) (lf 4228128795) (lf 4228128795)) (node (lf 4228325425) (lf 1022413881966198798) (lf 4228325425) (lf 4228325425)) (node (lf 9076870068535266394278) (lf 8117450180428713984022) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408231))) (node (node (node (lf 581639) (lf 1026916379263352839) (lf 581639) (lf 581639)) (node (lf 15637749925) (lf 981883683269722164) (lf 15637749925) (lf 15637749925)) (node (lf 14698537163) (lf 1022431475763118118) (lf 14698537163) (lf 14698537163)) (node (lf 2007267) (lf 972886383780364358) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 981896878013235276) (lf 5435957261) (lf 5435957261)) (node (lf 3959840803) (lf 102263038115898) (lf 3959840803) (lf 3959840803)) (node (lf 14698569875) (lf 7010483400919983849484) (lf 14698569875) (lf 14698569875)) (lf 3195139)) (node (node (lf 12416393365) (lf 119855089664007) (lf 12416393365) (lf 12416393365)) (node (lf 101717107974297) (lf 981902374833176662) (lf 101717107974297) (lf 101717107974297)) (node (lf 8523538511) (lf 6789140490831622602772) (lf 8523538511) (lf 8523538511)) (lf 3350935)) (node (node (lf 516119) (lf 119855223881772) (lf 516119) (lf 516119)) (node (lf 1613893) (lf 1022418280415428628) (lf 1613893) (lf 1613893)) (node (lf 893027) (lf 8117360113933724549152) (lf 893027) (lf 893027)) (lf 3539313))) (node (node (node (lf 1253509) (lf 981883680853491717) (lf 1253509) (lf 1253509)) (node (lf 12550758539) (lf 927841587252805686) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323589) (lf 1044959919931719728) (lf 130306155323589) (lf 130306155323589)) (lf 7852433461)) (node (node (lf 1812111379) (lf 1035941170838618117) (lf 1812111379) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 8486484170782192386124) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48934106488855) (lf 1044938477039058956) (lf 48934106488855) (lf 48934106488855)) (lf 3293453)) (node (node (lf 14698373275) (lf 126452159528965) (lf 14698373275) (lf 14698373275)) (node (lf 103916399648923) (lf 119855224160346) (lf 103916399648923) (lf 103916399648923)) (node (lf 811075) (lf 5903651740395191353366) (lf 811075) (lf 811075)) (lf 3260743)) (node (node (lf 55528894341157) (lf 8043618181331607306286) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878649892996) (lf 1022421579084578838) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859787) (lf 7231916400593078714404) (lf 1859787) (lf 1859787)) (lf 3506557)))) (node (node (node (node (lf 548899) (lf 5637505029) (lf 548899) (lf 548899)) (node (lf 100616656707747) (lf 8412697177994545545262) (lf 100616656707747) (lf 100616656707747)) (node (lf 7047028807) (lf 1022407286104293408) (lf 7047028807) (lf 7047028807)) (node (lf 7584211023) (lf 972880885416919088) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624270987) (lf 100064484524086) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155279) (lf 100064014762038) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071971074416656582) (lf 1022431477776384068) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16577798361)) (node (node (lf 12147957909) (lf 7516880901) (lf 12147957909) (lf 12147957909)) (node (lf 65424767508503) (lf 981897975981359182) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564384921) (lf 6493974567954688507918) (lf 14564384921) (lf 14564384921)) (lf 3309863)) (node (node (lf 12684796045) (lf 1026920777309929516) (lf 12684796045) (lf 12684796045)) (node (lf 69823216705591) (lf 1022425976460066828) (lf 69823216705591) (lf 69823216705591)) (node (lf 8707908163813707907236) (lf 7674674279463350894614) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3473755))) (node (node (node (lf 1089541) (lf 9060728876) (lf 1089541) (lf 1089541)) (node (lf 3288670245) (lf 927840487606960180) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 124807187562532) (lf 15638143177) (lf 15638143177)) (node (lf 13577312604388730732592) (lf 7674701319752812838968) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 113811198697611) (lf 102263037575173) (lf 113811198697611) (lf 113811198697611)) (node (lf 7583703057) (lf 102263037788218) (lf 7583703057) (lf 7583703057)) (node (lf 14027448521) (lf 6493893502061884063756) (lf 14027448521) (lf 14027448521)) (lf 1007707)) (node (node (lf 3825410071) (lf 117656066375685) (lf 3825410071) (lf 3825410071)) (node (lf 135801968320663) (lf 1035947767908483156) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605909) (lf 7969849201842958352398) (lf 68725718605909) (lf 68725718605909)) (lf 3424567)) (node (node (lf 270359) (lf 119852807913516) (lf 270359) (lf 270359)) (node (lf 175926021652528) (lf 1022424877082640398) (lf 175926021652528) (lf 175926021652528)) (node (lf 62129454243941) (lf 7674566195271317061658) (lf 62129454243941) (lf 62129454243941)) (lf 3309929))) (node (node (node (lf 1630343) (lf 95666438111278) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123428) (lf 1035926878798266420) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679437) (lf 103365904982064) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 990910677894529112) (lf 2023603) (lf 2023603))) (node (node (lf 9731956877) (lf 112159112527948) (lf 9731956877) (lf 9731956877)) (node (lf 12148170899) (lf 927853681880711244) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 6493992581253686394892) (lf 46734814781461) (lf 46734814781461)) (lf 3547567)) (node (node (lf 14564139161) (lf 119855223881735) (lf 14564139161) (lf 14564139161)) (node (lf 12416622761) (lf 117656066588758) (lf 12416622761) (lf 12416622761)) (node (lf 14832836817) (lf 7231916391796985692180) (lf 14832836817) (lf 14832836817)) (lf 3473729)) (node (node (lf 270353) (lf 125352782102572) (lf 270353) (lf 270353)) (node (lf 55531042054213) (lf 1022425976996937748) (lf 55531042054213) (lf 55531042054213)) (node (lf 909387) (lf 8117396142730743578656) (lf 909387) (lf 909387)) (lf 3473779))) (node (node (node (lf 1384593) (lf 1035926879268028468) (lf 1384593) (lf 1384593)) (node (lf 11068262641749675245580) (lf 100064014532662) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898132676) (lf 1022431476971077688) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023543)) (node (node (lf 12013707411) (lf 113258758275150) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 1026932872743518284) (lf 103916265447589) (lf 103916265447589)) (node (lf 118211661586583) (lf 5534689832924518449166) (lf 118211661586583) (lf 118211661586583)) (lf 3178773)) (node (node (lf 10805797013) (lf 8322416645) (lf 10805797013) (lf 10805797013)) (node (lf 9224218816401005428890) (lf 125352782299236) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859779) (lf 8117261029244364079126) (lf 1859779) (lf 1859779)) (lf 3457357)) (node (node (lf 99517145063587) (lf 8043699246124900122670) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217785703672605851654) (lf 1022435872735952918) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 855787294299766820) (lf 1941613) (lf 1941613)) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 119855693643820) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 1026916380874407982) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973352521) (lf 1022418281220735008) (lf 5973352521) (lf 5973352521)) (node (lf 7449927727) (lf 7674701315354766327856) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887652990688889487364) (lf 100064014286855) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7010555477762724118670) (lf 8043699252721969889338) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071971074416623758) (lf 1022431477910601798) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2007257)) (node (node (lf 3691175955) (lf 9060712532) (lf 3691175955) (lf 3691175955)) (node (lf 93694038668630720082395158) (lf 1035941171509903438) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398212635) (lf 7969714093854136991758) (lf 51133398212635) (lf 51133398212635)) (lf 3522861)) (node (node (lf 846764701211852940) (lf 102262903357484) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 69823216672815) (lf 1044959917515800588) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731273252903) (lf 936852086653059094) (lf 57731273252903) (lf 57731273252903)) (lf 3318163))) (node (node (node (lf 565253) (lf 918829990421299246) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 1026919677798547508) (lf 7046832169) (lf 7046832169)) (node (lf 6107537483) (lf 1022431475628900388) (lf 6107537483) (lf 6107537483)) (node (lf 958515) (lf 882809993186279486) (lf 958515) (lf 958515))) (node (node (lf 927837190347636870) (lf 927853682350473292) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 97318457376912) (lf 963872583160873018) (lf 97318457376912) (lf 97318457376912)) (node (lf 941365585509941392) (lf 7674512144379207122956) (lf 941365585509941392) (lf 941365585509941392)) (lf 14020088513050675347548)) (node (node (lf 5972893717) (lf 117656804900950) (lf 5972893717) (lf 5972893717)) (node (lf 9076653868811560468630) (lf 125352647884884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853197) (lf 846759203250028564) (lf 14832853197) (lf 14832853197)) (lf 3309881)) (node (node (lf 1812127759) (lf 1026938369496236076) (lf 1812127759) (lf 1812127759)) (node (lf 175925618933792) (lf 1022438071222370318) (lf 175925618933792) (lf 175925618933792)) (node (lf 15638257893) (lf 846773497304055834) (lf 15638257893) (lf 15638257893)) (lf 3457387))) (node (node (node (lf 335897) (lf 819754097153851444) (lf 335897) (lf 335897)) (node (lf 3959791659) (lf 837769594705231926) (lf 3959791659) (lf 3959791659)) (node (lf 44535388872717) (lf 855780692867924016) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 8117540274411494113342) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 112159246762060) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 112157702914124) (lf 12550824099) (lf 12550824099)) (node (lf 64327403610133) (lf 7231916387398939181068) (lf 64327403610133) (lf 64327403610133)) (lf 3227913)) (node (node (lf 3959644171) (lf 1035953267681312868) (lf 3959644171) (lf 3959644171)) (node (lf 11585104751532957909034) (lf 1026940569324912730) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810593) (lf 855787293226024980) (lf 1810593) (lf 1810593)) (lf 3195205)) (node (node (lf 3422855203) (lf 8412526041208705155118) (lf 3422855203) (lf 3422855203)) (node (lf 97926681115941660810297348) (lf 1044959918052671508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 109412288176133264657432618) (lf 7231979448788838760480) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3449251))) (node (node (node (lf 1646761) (lf 98964502642693) (lf 1646761) (lf 1646761)) (node (lf 11068532857727317475340) (lf 963870383332311094) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854107422429315212) (lf 124807321976894) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986798679)) (node (node (lf 14161207443) (lf 113258154016775) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 112158642765900) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108004270019068054) (lf 6493929531958414721038) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3293461)) (node (node (lf 10403094669) (lf 8456732677) (lf 10403094669) (lf 10403094669)) (node (lf 1564735) (lf 1022395190134030348) (lf 1564735) (lf 1564735)) (node (lf 64328208785445) (lf 7010483406417541988374) (lf 64328208785445) (lf 64328208785445)) (lf 3260753)) (node (node (lf 810740302977712260) (lf 8043708253324154880046) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 118211393167559) (lf 1022407285701640218) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584194605) (lf 7969786164642314584102) (lf 7584194605) (lf 7584194605)) (lf 95666437472263))))) (node (node (node (node (node (lf 286727) (lf 98964972404780) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 927837189206294574) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 1022421579353014298) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389500973) (lf 7674674293757002055728) (lf 8389500973) (lf 8389500973))) (node (node (lf 2885787659) (lf 918834388467810358) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994319) (lf 981884782647132214) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465167) (lf 124809335242844) (lf 5436465167) (lf 5436465167)) (lf 2023607)) (node (node (lf 46732801122323) (lf 119852807913477) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857884217955877012) (lf 113258154065998) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691760790363645214744) (lf 8117243010447808053262) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3326231)) (node (node (lf 14832607387) (lf 963865983540641836) (lf 14832607387) (lf 14832607387)) (node (lf 4228309039) (lf 1022407284762116108) (lf 4228309039) (lf 4228309039)) (node (lf 130307766132933) (lf 7010510428015306260502) (lf 130307766132933) (lf 130307766132933)) (lf 3178841))) (node (node (node (lf 1204363) (lf 7516553221) (lf 1204363) (lf 1204363)) (node (lf 8486322021408760414342) (lf 819754096684089396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564270279) (lf 1022431475360464928) (lf 14564270279) (lf 14564270279)) (node (lf 16040911023) (lf 8117450194722365145136) (lf 16040911023) (lf 16040911023))) (node (node (lf 918813498284261508) (lf 102260219002885) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959233624260750) (lf 927843785336537146) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418185) (lf 1022438075651555408) (lf 62127843418185) (lf 62127843418185)) (lf 1908953)) (node (node (lf 819738705199775878) (lf 981902372551442437) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015777091735) (lf 981902372551442516) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126020867820241098) (lf 7305703364793423233038) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3522863)) (node (node (lf 990895282853150860) (lf 1026932871938015276) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12819316918) (lf 1022407284896333838) (lf 12819316918) (lf 12819316918)) (node (lf 135805324288167) (lf 8117423158830949711894) (lf 135805324288167) (lf 135805324288167)) (lf 3457381))) (node (node (node (lf 122887) (lf 981880385204600878) (lf 122887) (lf 122887)) (node (lf 15637749927) (lf 8486484157588052852788) (lf 15637749927) (lf 15637749927)) (node (lf 14698520779) (lf 1022421580158320678) (lf 14698520779) (lf 14698520779)) (node (lf 679987) (lf 972885284268736580) (lf 679987) (lf 679987))) (node (node (lf 5435957263) (lf 963882479369502796) (lf 5435957263) (lf 5435957263)) (node (lf 3691421747) (lf 981886981804605498) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 8117243009348296425484) (lf 14430134467) (lf 14430134467)) (lf 8523800687)) (node (node (lf 10805780631) (lf 119855693824090) (lf 10805780631) (lf 10805780631)) (node (lf 3825639465) (lf 8412697199984778100822) (lf 3825639465) (lf 3825639465)) (node (lf 8523571279) (lf 7674566191972782178324) (lf 8523571279) (lf 8523571279)) (lf 3473723)) (node (node (lf 516123) (lf 1035947767908483116) (lf 516123) (lf 516123)) (node (lf 13624729795) (lf 1022407285298987028) (lf 13624729795) (lf 13624729795)) (node (lf 15638241449) (lf 7010555469509138186272) (lf 15638241449) (lf 15638241449)) (lf 3441009))) (node (node (node (lf 1384583) (lf 98961684070405) (lf 1384583) (lf 1384583)) (node (lf 12550791339) (lf 8043708257722201391158) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939107644646129676) (lf 1022435874480783408) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8389566517)) (node (node (lf 14027202705) (lf 981897977390645326) (lf 14027202705) (lf 14027202705)) (node (lf 11363716797751741530148) (lf 963882478765523020) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1761367) (lf 7231952416195958210572) (lf 1761367) (lf 1761367)) (lf 3195149)) (node (node (lf 14698111123) (lf 125353252077668) (lf 14698111123) (lf 14698111123)) (node (lf 105016045559987) (lf 1035947769519194202) (lf 105016045559987) (lf 105016045559987)) (node (lf 120960776274080) (lf 7969849205141493235732) (lf 120960776274080) (lf 120960776274080)) (lf 3162439)) (node (node (lf 1351717) (lf 7600896323561772761134) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 1022413882503069718) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958115) (lf 8117450185926272122912) (lf 1958115) (lf 1958115)) (lf 3416479)))) (node (node (node (node (lf 548875) (lf 112159112134700) (lf 548875) (lf 548875)) (node (lf 88859811084653856798556166) (lf 8043744282121173909550) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 1022435873004388378) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 882808892869345328) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 1026920779524898870) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155307) (lf 1026920778920919094) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858300559) (lf 1022435875420307518) (lf 114912858300559) (lf 114912858300559)) (lf 2023657)) (node (node (lf 83418980840614172431630340) (lf 125353251864660) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930791) (lf 963883578277150798) (lf 34638441930791) (lf 34638441930791)) (node (lf 1549287205720621080) (lf 7674539167076483022862) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3309861)) (node (node (lf 12684894349) (lf 98964502642732) (lf 12684894349) (lf 12684894349)) (node (lf 8523341871) (lf 124807187365900) (lf 8523341871) (lf 8523341871)) (node (lf 128108474179749) (lf 7231916392896497319958) (lf 128108474179749) (lf 128108474179749)) (lf 3359067))) (node (node (node (lf 1597587) (lf 8926494764) (lf 1597587) (lf 1597587)) (node (lf 3288670247) (lf 8043708256622689763380) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 1022408385884373028) (lf 15638012101) (lf 15638012101)) (node (lf 13577312605488510992464) (lf 8117540266714912718896) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81605370723237347941498886) (lf 981886979388424197) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7583703087) (lf 981886979388637242) (lf 7583703087) (lf 7583703087)) (node (lf 12396716465226540187664) (lf 1044959922884509788) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1108019664322756792)) (node (node (lf 963870385950048390) (lf 1026938369496236039) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642841239) (lf 117656066375764) (lf 105015642841239) (lf 105015642841239)) (node (lf 1126020317460381850) (lf 7231979438893234110478) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3424565)) (node (node (lf 270363) (lf 1026933971449659436) (lf 270363) (lf 270363)) (node (lf 4228325409) (lf 1022418280012775438) (lf 4228325409) (lf 4228325409)) (node (lf 9076843046387410583718) (lf 8117504223624242528278) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424615))) (node (node (node (lf 1171591) (lf 1035923578652311557) (lf 1171591) (lf 1171591)) (node (lf 12416589993) (lf 8486529193584326639668) (lf 12416589993) (lf 12416589993)) (node (lf 13893197963) (lf 1022435873809694758) (lf 13893197963) (lf 13893197963)) (node (lf 2007251) (lf 972891881338503248) (lf 2007251) (lf 2007251))) (node (node (lf 3288604689) (lf 1035940071326973957) (lf 3288604689) (lf 3288604689)) (node (lf 12282405043) (lf 7896134317226884448332) (lf 12282405043) (lf 12282405043)) (node (lf 981902380672499858) (lf 7231844329804901122060) (lf 981902380672499858) (lf 981902380672499858)) (lf 3293443)) (node (node (lf 14563877013) (lf 119855828140122) (lf 14563877013) (lf 14563877013)) (node (lf 12416639157) (lf 981902374967394390) (lf 12416639157) (lf 12416639157)) (node (lf 712783) (lf 8117306064141126238228) (lf 712783) (lf 712783)) (lf 3375425)) (node (node (lf 516111) (lf 1035953265466703916) (lf 516111) (lf 516111)) (node (lf 46734412128323) (lf 124807187431444) (lf 46734412128323) (lf 46734412128323)) (node (lf 893003) (lf 8560081971703559094304) (lf 893003) (lf 893003)) (lf 3359091))) (node (node (node (lf 1384581) (lf 981883683739484212) (lf 1384581) (lf 1384581)) (node (lf 24741897609229) (lf 963870381587464246) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 124807187726392) (lf 114912724033677) (lf 114912724033677)) (lf 2007269)) (node (node (lf 5570256915) (lf 1035941172919189582) (lf 5570256915) (lf 5570256915)) (node (lf 11363716797751741415444) (lf 981896876469731404) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 5839052823) (lf 7231979437793722482700) (lf 5839052823) (lf 5839052823)) (lf 3326221)) (node (node (lf 120409073868947) (lf 126452763689062) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 1035953266943115364) (lf 105015911211163) (lf 105015911211163)) (node (lf 811043) (lf 6493947550754970746902) (lf 811043) (lf 811043)) (lf 3293511)) (node (node (lf 88253503491431971867082756) (lf 837765196524503086) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 1022424877619511318) (lf 1630279) (lf 1630279)) (node (lf 1859755) (lf 7969786163542802956324) (lf 1859755) (lf 1859755)) (lf 3539325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8926167084) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 8486484154289517969454) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416069) (lf 1022408385615937568) (lf 5436416069) (lf 5436416069)) (node (lf 7584210991) (lf 990895283926433840) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 100063880069125) (lf 13624369291) (lf 13624369291)) (node (lf 131404458762415) (lf 100064014860342) (lf 131404458762415) (lf 131404458762415)) (node (lf 936862535504150670) (lf 1022435875822960708) (lf 936862535504150670) (lf 936862535504150670)) (lf 16577798329)) (node (node (lf 810731505810817156) (lf 8926396500) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 30239992635415) (lf 981897976786665550) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777865) (lf 846764700405596174) (lf 1777865) (lf 1777865)) (lf 3326247)) (node (node (lf 14832279693) (lf 100064014286892) (lf 14832279693) (lf 14832279693)) (node (lf 4228341807) (lf 1022431474018287628) (lf 4228341807) (lf 4228341807)) (node (lf 9003056068993060733092) (lf 8560117995003019984918) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3490139))) (node (node (node (lf 106501) (lf 810743599364210734) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 927840487741177908) (lf 3825541157) (lf 3825541157)) (node (lf 8560262142083443769540) (lf 1022421580024102948) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 974965) (lf 8117423177522647384120) (lf 974965) (lf 974965))) (node (node (lf 783705509597364358) (lf 102263507894330) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 91882494582086001678942224) (lf 8043744288718243676218) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027448465) (lf 7010402336126691033100) (lf 14027448465) (lf 14027448465)) (lf 1007675)) (node (node (lf 5972893719) (lf 117656670666838) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651925158) (lf 119854284357716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605901) (lf 8117423154432903200782) (lf 68725718605901) (lf 68725718605901)) (lf 3178809)) (node (node (lf 4228128783) (lf 125351037141036) (lf 4228128783) (lf 4228128783)) (node (lf 175926021652512) (lf 1022425976594284558) (lf 175926021652512) (lf 175926021652512)) (node (lf 62129454227529) (lf 7969714100451206758426) (lf 62129454227529) (lf 62129454227529)) (lf 3342697))) (node (node (node (lf 204817) (lf 95666438127662) (lf 204817) (lf 204817)) (node (lf 1400875) (lf 98964503134260) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 124807187660848) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056419) (lf 7969876249829001691198) (lf 2056419) (lf 2056419))) (node (node (lf 10805715087) (lf 112159246745676) (lf 10805715087) (lf 10805715087)) (node (lf 12550856883) (lf 963882476215369804) (lf 12550856883) (lf 12550856883)) (node (lf 51133264076869) (lf 6789194529629104635916) (lf 51133264076869) (lf 51133264076869)) (lf 3383707)) (node (node (lf 7969822190145161576596) (lf 119855828156506) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416622745) (lf 117656200806486) (lf 12416622745) (lf 12416622745)) (node (lf 1810649) (lf 7674638249566820237332) (lf 1810649) (lf 1810649)) (lf 3522881)) (node (node (lf 1319065) (lf 126452293746732) (lf 1319065) (lf 1319065)) (node (lf 55531042086981) (lf 1022431474555158548) (lf 55531042086981) (lf 55531042086981)) (node (lf 909355) (lf 8560118000500578123808) (lf 909355) (lf 909355)) (lf 3506547))) (node (node (node (lf 1646737) (lf 98964972896308) (lf 1646737) (lf 1646737)) (node (lf 11068532859376786292772) (lf 8043744286519220420662) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8117504253868195217548) (lf 1022435875017654328) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8523800679)) (node (node (lf 14161191059) (lf 113258624155726) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 1026932873548824652) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 5903624714399380570126) (lf 135804116066455) (lf 135804116066455)) (lf 3195157)) (node (node (lf 10805797005) (lf 8926494832) (lf 10805797005) (lf 10805797005)) (node (lf 9224227823600260169882) (lf 126452293828710) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859747) (lf 8559982887014198624278) (lf 1859747) (lf 1859747)) (lf 3457359)) (node (node (lf 125905424130211) (lf 918829989951537198) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217821732469624815622) (lf 1022438071759241238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194661) (lf 8117423166527531106340) (lf 7584194661) (lf 7584194661)) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 125353251864620) (lf 1138823) (lf 1138823)) (node (lf 127005875298467) (lf 1026916381008625710) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047094345) (lf 124807187529760) (lf 7047094345) (lf 7047094345)) (node (lf 8523735119) (lf 7969849220534656024624) (lf 8523735119) (lf 8523735119))) (node (node (lf 9887797105876965343236) (lf 100064618856502) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959783715651750) (lf 918836587021303866) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071970524325265550) (lf 1022435875957178438) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2007225)) (node (node (lf 5838921751) (lf 8456404997) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407855654) (lf 1035941172315209806) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584816600607743361050) (lf 8117288046444081840142) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3359023)) (node (node (lf 990879889287708812) (lf 102263037575212) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8523341879) (lf 1022398488803180558) (lf 8523341879) (lf 8523341879)) (node (lf 108203214782563847118798918) (lf 972880883672088598) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3514795))) (node (node (node (lf 1155205) (lf 927837189676056622) (lf 1155205) (lf 1155205)) (node (lf 7046897705) (lf 98964502904884) (lf 7046897705) (lf 7046897705)) (node (lf 6107553867) (lf 1044959919126413348) (lf 6107553867) (lf 6107553867)) (node (lf 974947) (lf 936853188714823742) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 927853682484691020) (lf 1187857) (lf 1187857)) (node (lf 11879694480) (lf 963872583295090746) (lf 11879694480) (lf 11879694480)) (node (lf 1728595) (lf 846759202713157644) (lf 1728595) (lf 1728595)) (lf 1711436586065756268)) (node (node (lf 3825475609) (lf 1026940570734198874) (lf 3825475609) (lf 3825475609)) (node (lf 1515577) (lf 125352782102612) (lf 1515577) (lf 1515577)) (node (lf 1810651) (lf 7969669061156398088212) (lf 1810651) (lf 1810651)) (lf 3326265)) (node (node (lf 4228079639) (lf 1035945568885194796) (lf 4228079639) (lf 4228079639)) (node (lf 4765294659) (lf 1044959917650018318) (lf 4765294659) (lf 4765294659)) (node (lf 128108608659625) (lf 8117360110635189665818) (lf 128108608659625) (lf 128108608659625)) (lf 3539307))) (node (node (node (lf 598057) (lf 918833285130780677) (lf 598057) (lf 598057)) (node (lf 3020251147) (lf 918834385179476022) (lf 3020251147) (lf 3020251147)) (node (lf 51132727140365) (lf 1022421580829409328) (lf 51132727140365) (lf 51132727140365)) (node (lf 9224480056518695862450) (lf 8560226106682844512324) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456909) (lf 113258623828046) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 112158508220492) (lf 12550824083) (lf 12550824083)) (node (lf 51132995510293) (lf 7674638245168773726220) (lf 51132995510293) (lf 51132995510293)) (lf 3260681)) (node (node (lf 6107389979) (lf 125353251962980) (lf 6107389979) (lf 6107389979)) (node (lf 11585104751532957909018) (lf 1026940570130219098) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777873) (lf 882808890990297108) (lf 1777873) (lf 1777873)) (lf 3227973)) (node (node (lf 11208532131) (lf 810743598894448686) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115943860034904068) (lf 1022401787874983958) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1958125) (lf 7674701306558673305632) (lf 1958125) (lf 1958125)) (lf 3187075))) (node (node (node (lf 7379454317793767374980) (lf 98964973010996) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11068532859376786243596) (lf 963870384137617462) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8707854109071898083468) (lf 124807724630084) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7986798647)) (node (node (lf 12013756563) (lf 113258758389838) (lf 12013756563) (lf 12013756563)) (node (lf 134702322458773) (lf 963883575726997582) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076770979996205891734) (lf 846759202847375374) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326229)) (node (node (lf 12684845205) (lf 8926511228) (lf 12684845205) (lf 12684845205)) (node (lf 4228341815) (lf 1022398488668962828) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076773038304280644) (lf 7674566193072293806102) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342673)) (node (node (lf 1026913085091496068) (lf 8412643134799017001006) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127007486189767) (lf 1022408385213284378) (lf 127007486189767) (lf 127007486189767)) (node (lf 8389501029) (lf 855787294433984550) (lf 8389501029) (lf 8389501029)) (lf 112159246352389))))))
set_option maxRecDepth 524288 in
private def p25922 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aec1b943758d760dd2742c6b11d0916562b885948b3315c42cc4095809e02527c6c6b11f193c6635c8f188f2f014c3cb4e77808a39da365c6cb002d3e8e030810b0dee1b6a7d0c4090aea0f2432f4f9f8cbe040c7cd4f9d8bde09b4135865f098f131c26480329f3717bc7cd4f51827a00f47a84f9b8bda02647794f999bf6380c1898d8a9f2f069c0d0808f014d3e5630c85a0812b036c24780949f270f1c2034095812a02e27c8c04f00a60a82587c5530aa22c3a7c7c60303da09da7c6c6b50d662db27c5c05509f53e261a98f888a2b048c28a4f538a2e3d4a28ac51509f53e261a8807e9f0f0144029833c9f0b36e46c181bd1a3d3e0e2b5861d0cfe082c2d047418d621d027c0c8a10a7222a2391c72305151cae33185ff0ad21ac43d0872b0fc6161417684df0d893dfe33185ff0d7f1ac435f471b8f961c6a7bec38b10113dee0208043179e30d41728c6e9ef30de402080431daf19c474846c18d621b02740c2611d011d0635f8ed70e813dd67ba8e448eef1f2c3bb4f77871e0e1441d4f758af638f27b9c3911e013dc63f7875707693c063588f010d7d3d4626d8f509edf081c14f47a783da1e9a7b4c6711ed11e9e30185690cd60b1c1a0858105ce1e9c3e587309edb152c4a54f6b84ba3c827b0c2ab1ec10c7e1638341063d3a6e74d86489ed3010402182cf1ed11c7e3f9871e9ed30d3c1824f67845a31427a6cf4d00c13d960308f4d01413d8e74b874e9ec309641454f5f8f961e9a2cfc6190b3d1b763ed86dd00c13d762578f3b9e7601827adc6630bfe15a418281e70b021afc7acc7a50fba1fa27abc29104493d563c387018fbe1c027a9c51900fd3d060a88f408fa31f9c3e886488dbf1b7c0304f519e9e04343c4c7890def1f8437b4f4f8832143a7a6c6e70db53d2e33b867f152d3d2619087f70e6b1f7439a47d38fba1f4c324472d8fce1cb2378c7df0de13d1e1d3829e9e6b3d1c79a8b4c9e8f150c2a68b169e8b1de4373c7e10dcd3d0e0a98f4181c601fa79fc0e500fd3cf603081f10e121b6a36fc6df021a1f0437d4ecf8a1e0184767878a9e771b743ed877a8e171f6c3854f398a962d7a79bc0db00fd39c673883b482ab055403f4f358a8e2c3a799c25d06c13cc626283c908093cbe19e833701f205240944f2d846a07ba795c179030e378a794c2df05ba11123a5c74b0eb21e62793c7cb0c221ef276fc7590e951ec63e587b08fe31adc1ca8ede8e831fc43a086c98d661b24321835c9e4b3a5c3f14f238c620aa414f4f218d6e0dfc76f4e9f8d6e0e0c0af8f1f06be176c74f4f1f870639d278ecef30be53c6e06c80b89e3317b432c852c87e30fc42cf4f178b6a18c278ac11f1b4d3c4e15583b89e23110c23a4e6b8d7639a41ba8e6b05ba0b7c77e4f0f9d9e0182734c6bb0be209ac1368e688e7b1e7439e47bd8f7a177277dc6bb0cba0b7416f8efb0a5d1f9635d853f02da14ac29485f10cba0dda368c6d10fc93c3625186328f1f1fcc3c74f0b88063992784c6b10c0e0aac3618f0787723c163f287e70ea10afe07c812e85770afc03a82ba8a03181435e44fb8a02194c27d4f038c421acc33d839d0d91112e227844b00651af635986bd1e031c9c77fc6b30cee186436445a38ad6168a3dcc2470482164a3cbc5730aee089236bc6d70f721772369c6d30f2d1e463f387909dfb114c77d4097812e05bc77dc45100651116224844500653be615886309def16d42d04ef58f5e1fda779c5750aee00ca3bac7cb0ee93bc63188eef8fca1f9c3e24eed9cde1f0a775c5fd1dc618c438f87f30f853ba63098ee78d661b22772c2b10c651c9e76b87f08dab1b5439347238e461ebe3ee87ae9dc70964156828a8f771eec2ee4ee18bba1e543e587bc9dbf0b2c1ae4edd8296049a76dc4c50a053b663c78ed78fe61f8a392c7cb0e493b5639287cb0ff13b4e1118627044d3b4607881168e77018439d8ecf8f821b7a766c2db0cbe03f419c4ecb8782101a764c0430482077c1004ec7864e0d62762c4c50a5103d607b80f50cbd3b0e16883709d83049c34681289d7f0b3c19c4e658d163992248c425092212f26e7cebf1b8608fc6e74ebf847608f46eb4ebd8082053403f4ebb8ce60c0a75cc1df03fd3ade33883029d6b108c21284749d67110c2f94001801e000426f83d89a8b05f40c18d449d630154214807e9d5f16f41004ead86b23aae33883069d5305d40bc83069d4f06240c783068e131f843844ea58482014c0ef82269d47003c001800100c20fcc36c87678fbe1d9a750c4b900fd3a7e323851e9d3b3a7436287e30dae1d043e7835d0bb2192274ec5cd0ba219241ae8e9b8fa61f743a24e998c52127a74bc7f30e81399e733852e9d2b38f4674845d1c7d39fe2b4866b0c0639fa749c341076d3a4616883068b2315c42c84e8f8d1a197a746c7fb07721d5e36a87569d171b0c2e8835c9d130f840194e878d72131422685269cf71ae473d4e858cce181c35f4e7d86be18f473e4e838fea1d0e3f387429d030b241ae4e7f83da161273ec3610ba21afa73dc44d098a14ba73cc5dd0fea1eee3f387ba9cef0f04211866f07d139d635a815f06c139ce1558621071e0ed43648e718e9e39be3f987f09cdb181c3614e6b8a5a19741ba4e698a5a399e26584cd006539962b98627044216c2731c3c70815398603980790585) (q (ReplayFast.packedGroup 6 0x3ac2768120a07b035481e506989661012833c0ff0cbd4196075810c83c7078c10042ff849a00b407a82ff20c71634100506189e604a282fc60b20bb19bc2c9505b8b1e0fa2387c5bd07cd1bf638786fca0b3020c05750578b160fa282ac08d01aa02e2364ce6f1d2e1b22829c7510e9e1d0c73786c8a0a3196c328833aa09f1adc82687b70e8e1fe4364504d8c7e1914825cee720933a0c1ae50479de21b12822c24b03fd410e163834105cd41063438336a07f10740688f5ca07b0234053503b81660ea281cc4c509f940de06280c31b9540d606880c71a2940ce20e8ca8a063327c627859d195940be26c810ca05b0c9c096502b89d62fca814c6070cca1afa813c4c709f9167e33b8eff1dea167a812c2610519408e04680b69d03108c740502183b607ba80fc29501b20ae280ec6bb05ae3a3a80bc2d7202d406e312821f0b613e963328fa4a03301cc16050178742099c1bb5015887a119a7aacf550a15404e08f8681201d1b5616b83a10da9404607c8128a01f0d041638320a01b0e34805c2591fad1b5613386d51f5540261a78ffea00f057c1c187dea00b0b5c32f50038c4a1a2420185aaa00307b433585809fff0b3c75b4ffd8d3616aa7fdc6650d813fe6167834f06013fde339865e9feb057c1b14ff38bfe181c4e84ff187ae16127f7c37905a23f347ed4fed86f23b0a7edc3791fb53fae2bc83da8dab061c1bb45dd8daa17727f4cf9d06e93f9e344865e9f8f18947e34fe58cde1ee27f1c6671f493f860468032944318845104fdf828a049a7eec20b051519fe2b5867f0fa53f6e16883729d17188c7454fd98b6616b27ebc0ad0c460a3278ec2cb06bd0dbe399864882df05c40b7836f1e392a16168830294d72a147eb8a950aa615445354a7d828e049a535ca7d1d0e29aa7ebc53f150b2a142a58a948b9f173c3624e6b82da39aa7eac6290be53f4e1b583a69fa30b4432f4fcf87063eea7e6c37504ce0eaa79dcf3b09593f2e3fa86d10d893f262ff86630d893cce2238f328f731a0c3dc4fc7880612527e2c6250c9e192c20185ab0d4213e27e1c3c507c93efe30386be8f7316f42d585af0bbe189c3dc8fbf04453f0639386be8fdb078c0fe47858f0a1fb27dfc1df0b253ef61648fbb8d7e3c941af4fb9848e088a7dbc3fd1d8d3ed630583e30b211efe36987be9f67024405b4fb186f20dd27d7c24f06b13eb636d871504193eae13383709f530b241af4e9d812202f2300c6011d393e9e76c86c49f4b181c3624f9582421c043674f6581223c6a7adc09101713d5e259844309293d0630286c49e5b11347964f338a7a149a797c4c51e5b14fc2934eeb84a21722771c0f9024d3b1e27d84f90992049a757c4c50a4d3a761eb857e8177036405d4e8b84b21eda24bc5e9092d3a061e084089cfb00dc7b24e738d623d6a736c24b1d5d399e3588e9c9a8b1ac474547f39f0e3cba3f3c2ad1dd51f8635c8e668fbf1ac473e47dd8d6639ca1f8c67d07e11f6e2b58f948fb31adc740459f8ad6167a3ebc0531ead1f561278f408f9f1adc79947cb80763cb23e4c6b11cd91f060a48ec68f7b185c77147ab82ee35123d1c0df05850d8635b83608aff15a42bf410b8072042a0f8c03b03e107ce01d81f283df00ec0f743db807a0f6a1ecc03d07b10f7601e83dc813b00dc04e409f806e027a050c037014104860248120821f00e408740af808e02ba107c04b041d08460258210841b012c1064111807204421efc03d07bd043601c810c87eb01341fa43f7809a0fda1f9c04d07e50fe602683f88b4315ac2d0479f8fce1e8a370c7f30dc11df63f987aa8ec31f043b0470d8f821c32375c7c10dd51db63e0877c8ed71f043b6475f8fb61d7a37cc7db0df11d663ed876a8e671d64399471d8eb21c723c2c79f0f091ede3e587bc8f4b1f2c3e4472f8fba1cba3c0c7dd0f011e6e3ee87a48e9b1d343cd47658e9a1d923dac74d0f6d1e363a6878c8eff1d343bf47718e9a1dc23cec79d0f691ca63ce87288e2b1e7438a470f8f3a1c3a366c7e10d991d763f0875c8d971f7c36547118fbe1c42324c7d90c911efe3eb86488dc71f5432446e18f9e19222eec7bf0bb9018637180608db71b8403046d98db60182367c6d900c1005e36780168d9b1b3400b4ef78c2215ac77b435d8d6e0d721b2c6b706c90d7e35b835e86c71adc1b146c58d621b12361c6b10d85147e35a851e8b0315a42c045838ad2160a2c2c5690b093e4e02a8f929dbb014476e4f1b809e3c6a798c0551e613b060288ec09da7014c76947b98ae21ee2768c0411da13b2e02a8eca857f014415f4ec58d723b12761c6bb1d853ae61208eb88447014c111422580a60892113c053044d08a6029822888130154204440b80aa102a203c055080d101602a84049cc7015473141ff808607fa295c6b90a5514a635c852886ef1aec1bb452f8d7214ba293c6b90a4d14b635c852c83cb15dc0f240bd809e02f22d8c5730b6104a6028812882570144095412f80a204ba096c051025902ee02780ba816f013c05b40b9809e02e2053c03f014d045e0208116824f014409345938ae2164a2cbc5710b2d16be2b985ae8b5b15cc2d645ab8ae616aa0fec04303f9081602182048403010c10042038086080a1f3c04507cd0f9602283e487d701141f543e9808a0fa21f6c04507d90dc635d837086e7) (ReplayFast.packedGroup 6 0x383a0f5c05f00ba421c26d81eaa26f0cd46c5802f18ae316c21783e90b1644dc32f517f88e6456466c517d9c1e45ee21783e89d5b1a1c7565175a0b6383a8b9c42908113ab662d8c5705b63ab48b9865f005a08ac178866f040145ce70c82331bf60c9470683351b1644de08081bf1b793ab61a78c5718b60bfc6a882db066a362c115802d040216342c7865f1c1e13240808dbd1d5a05440d48dc49d5b0cd46c5805f00ba08ac074802f0b7a1ab42e28e150812136c70884ed1ea90cd61158c5718b63ab419a8e0306520cb46fd8233045a38648b98dea866b3ab48ba8c5718b608c411b823f1bf637ac70c833522f53ab611591371c06052475683589e7f008400d842b1e7d44de11b8deb047e386462b8c5b045600b41188dfb044e169c8458671226d45ee89b908aa2f31a94845517581e23ab407d8eb69d5b45ec70c91750456315c62d8ead06521a2c6fd9173045a37aa756d17501fa315c62d8ead1bf608b48bc8dea9d5b05248bd8e1922ea03c407d822b18ae316c2d391731d5945ee8ba80fd18ae316c11c823f1bd6380c8bcc68305e145d6115802d22ea3864119823f1bf64484701517598ae316c8ba8671211545de05c8d24a2eb03c407d864b0d2e0c0a8b9c0fd005a422c1789062a2e3089c6fd516f89b645b61f28e0e9fef0b3c7fb516b8782108c1f251698106022c66c916782ee36f28b2c0cd08ba027a8b1c45f013d4566042809e8eb31dec3bc87590dce456420883f2a2c309141ac515f839634928aed08b0251456e0788128a2b3003c04f5157846208b470182f91bd541d60269074a2ab006c010807e85f7006400f807e85e30bec178865ea2a7104424184aaa2a3118404f47ad8fa21eb42d1514f88e60f928a6c6850d061022179c11705e60bf432f514b87823a0420291498c4a16b282dc42f20b5434e12090d28dbf00e436f5147807204f420e86de87eb0efc2ce83f4a28b052c8085143807e037403f514187021f6289fc38504ba1b2289ec67b07160d047388ee6a2770f141f5513981da137c83b427f81da0b94085427584ea174413f51378b1a3b2289ac031040144ce08691318f12141a76ec0f91db944be11681db03e53fae21984bd0b9211547f5512d98ae0ecc637512b81223bca871c34f21c544a606c82c1052a0a4c820512781862ee2892c62d184d445e5e2813d1851444e8898c9b082e32a27b3d1171ece30fa891c14102722f62890c329044d447e06a9022a23b032488dc0850139446606980c51771445e11c8233185d445601e803b1871444e20f841b1929044608886d8a22303240688b9682231bdc088510f88e60faa886c039007a2f4a885c6510cb213e42f385ed092a2f146138c25185243d48824c6d85f2438a628c04b008e2ea2620cc4118da08bc6284c41847a08cc620510997aa13b45e0510781da3d42882c48309d22bfa881cbd109b6322a79dc4831e75440620886d8a1c715c42bb90e2a1ff15ec61150fd8ec21c1287dc04d00922fc287cc6510cb213f287bc5710aee093410050f59846136c61450f38ae215d41f450f18f3a1b6a877c74306b943b619f83b4a1d711ac21583e6a1bf010486f50e9987e2f741728c7aa1cf15c42b98b3f168616d45a050e58ae215cc03480670b9131e663d83b318d931ae6158c79076631aa871c24b0401438660e8c1505ca2f1286fc0f3011e3bca86ec5710ae6436e03d80790b9143660b5816700653d561ac83091eaa048286bc3c107d113de226849a89eb13d427b865ea1ab09141134ed1828a3b42869c1df03f943461448dfa93bb199c33189dc86e30b7413583709f7316c47dc85aaa19f166412685909ffb1a0c7fe865ea19b1a4c865c69f0cbd432606b8fb29df7111c29e852a8fc3197477d426d8be209ac13687e0a18f19ec773420584960812862c68706710fc62b583f0a187051c0944ed99db2147a860cfbf1dde3be285fcdcb1bbe0eb46e950bd87de128424a50bb829204b285cc7eb0f4a18ba77dc52f08a63bea85bc4c509f142d6201868909f142ce36886bea1631a1c802c6bb200942be76f87fb1dcd42b61c58ee6a15716d43088ef8a1533b9c853c5d706b9429615882769df317f477c445988b209ea371c7b70dc50dbe82182c706dd428e7af8794a143184c1c2904ea13f128431a4f639ec60ed284ec2b10769426e12e835c9e2312cc788479f8f3e1f1284cce6f1dcd425e16a811306054256305847508fa164407085c70b8a01fa849c6530d5d3afe343834f1d7d424607d80fd0d2941a683483e48d2b1a8434a865ea11f0b940f7508d8256422e07e80fb0cbd42262c386cea0c3052c830508789b603ac08750858bbe17a423c447f88fe178c23b508385a60b641ac508185ba09ac1ba5077881e0efc086907707b141fe2ce820e8e2f167410783f90ee21c5a759c3e907ca182c75945878e22083414080b6891f00dc06686ce88db10bc24785f30b0e11b41f344f18b4a13c4204472985f2045a0f5c1eb07b91c1e3398598893b1dc43834497892e127215bc6db0e520ada83ec38f07020e1c52e428f851e0aea3b2c3d90eca1bba80cc079203141ee374809ea0f3177c2f4847aa0ef1d9437f50478bf2411a83ac4150db941ce03e82c0a0e33a4c782906f8bf2199c35f506d859e4102238c68b0c4e08842d6446988d211c42f9506b827a))) (q (ReplayFast.packedGroup 6 0x7ac70a43d3828e05447cc42fd82ee040a055c00f1aa200bc05586a71c2a0bc626d84d91c1e385c217914e815702ac3538e14815703a46a8810d0dfe1e34007802f0156383c217850f0a12104c20e84e71c22384c8b9846f0e1d02ae6a880e9021a1bfc3c68f4e801f1a6c6a885a719b202ac6a880e90042006c086800f017e016c06480cd018237147098d250866080403f8e15028e0bf41788e1085fb362c37f878d09da142a178c02705c7124c05c400f99b202ac0748d5105e2017401786df081a003c22a82e3083245b2171cd5119b202ac007845505e203a402e86df081a00bc70a916d081a00bc62b8c5b081e105c7088e1309e2080484582739b8a09be0da8d8a81ef1154206857907a60f9c707400f85e203a408686fb0dd6315c62d809f001e02140418dbd1a4a03e408080ff1b16197c07b86951c2903de074805d0dbe10340868039005e451c07b8e131c22124c2d2840681570bc40558deb1aa200e402e80e9005e316462a8c5718b61a9c70a813d09b6137426c84d11c1e385c21783e907ca162c22a846b1c26033420e8f0f0db21b7473e86fb0dce1dec139826f0216027c1718085011236f408080ff0cbe19d437184b10c2a12aa178c049093a362a0f5c43503d5082626d916f08e6383a07bc41305f902ae6a880ab1b1603dc0178c5718b6416c1788e0e81ef35440558d8b0b4e12741ee8dc5028e03dc02e80e90042006c10486df1c1e02fc03f8eb1086638447099077019a192e22d8cd90b53064470b45a7827a04ec70a86ad1c051276016802f009a012c24e8e111bf6049421485a90811163602686de893b01340258e11226e37ea1eec0ab1b160cd607c8333835e36f2195cd8b18ae316c84842f189b6424470a40f78156362c017840d05e238441048e0f0832105c70a8e13029613cc8aa84b7080902ae0558e110852082470780f70832105c70a8e1304020c1e0da8dc48403054c072915481ef00b407b86ad03fa07fc16a8eba81ef00b470a81fd01ee16342bc8d51015638441048e0f09b604c4024803900ba009c00d82e105aa421c18186fb0ec23c3c1ef80bf08aa3ac4053815119b203246e240f7815638441048e0f1aa204c4024803900ba00b410082e105aa421c37d8f0f1d6e006c05f8eb1005a0d5c10040ab9aa200bc17880f71c2a02ac8ba42ff819a384a055c4ed0262012401c805d004e00b41df84db05fa421c17082010af20f743ad875d0ece02ac36c42fd89da012402e80270dea1bec3b38f0f01570fcc05f8481015645da07bc2f101ee00b417f820105aa0bf217fc309023200b42de82270d5a3e62178c40f0412383a07bcd51026200e407b8e150412383c27783bf086a012402e80e90042006c09082f10e061c142cd875d0ed63c3c1f980bf090201fc0a98dc501a23fac70942fd8d5a3ada178c121093a0fda104c02f20b503de016802f22ea41ac38186f702620bc4843857905c2080202fc4810171017602e8e03047e386411b8deb046237ec19a8d8b045600b462b8c5b00be03cc17f8dbd0b4e089c19981bf1c19017e02e8e03047e386411b8deb046237ec115802d005e315c62d8d5120b6383c07b820120c615e41048227044a0b6c02f869500ba380c1188dfb066a362c62b8c5b0ca604047668dbd05363ab202fc22b00ba380c1188dfb005a089c184823f1c320cd46c5805f004e008400d802f1c2a0bc47089173098e1a3427e42f189b60efc83590fd07b9082602e8e03046e37ac11f8e19005a08ac07b85bd040107ae0a9914281ef017416a8eb680bb0cd46c5802f05e238440f582e105aa082407b8d510c960c1c82d8e0f00ba1ab470a40f7841207ac16a832b045600b462b8c5b01ee0bf48ab865f1bf6169c113405d89da017c02e908709b644c2104ce19005a0cac1788e6d045608cc6fd8683044d07ae178832b045600b432581eb1c3208e41198deb1bf608043dc822683d7192c1788e1106560cd46c5805f045600b40178c5718b61ab470a84ed03d615e435182271bf608b46f5905b1c1e0efc34b8d5109b60f743ad87670e020fdc104906a8d2f1a5c07a46a386561ee20f5c3351b1608ac016802f18ae316c1008deb045a37ec113859b0b4e03d46a8917d077e017c27683f70ed21bdc3ae81ea8c970bc4195802d0c961a8c736c22b1c3208cc6fd82271da616aa178c22b005a39b470c82391bd60bc4337867104010bc6115832b005a39b470c82331bf6089c34182391bd6315c62d80f503fa3544115832b005a39b470c82331bf6089c3418223047237ac7aa8c5718b60b8417884c9020236f48c091858d5638528c0c3351b16017c02e91810846383c26d908723071bfc3c6850ea3030cd46c5822b005e455420280b31d5b06f46924e6d86560cd46c5805f00ba08ac00d802d005e315c62d869708521a8c356913701ea38546fd8d51045a37ac82d8e0f09b6460473682e1210e1bfc3c68ead0a15460619a80270042006c016802f204e10227aac6a91ea944de2d482269eab0d5c115802d1c3208e40fe8dea9d5b0cd42758d8a8657009c010801b005a00bc62b8c5b05b63ab46f5822d047237ec70c832b1eaa16a48b984c70d46197a7aacead1bd608b46fd83251c1a0cac11c8e1905b60cd46c5805f00ba08ac0748c5718b638441a9834f0d461ab407a8e151aa213b47aa84db226e) (q (ReplayFast.packedGroup 6 0x3c273800900fa00bc70c83d9062a09046f58435001e139c1868e1507a638641ec8009005e01f418a824108d6016c24e8dbd1bd610242cd8e0300ba315c62d85b90f661bdc26880f504fe3542268c30d0d3a385224ecc5718b61a74080448fa1e216e2235c02f001201f400784e707b23864235841f0836384c8348e0e88d70024017807d001e139c1ec8315048237ac01d84090b363864024805d0db61e742dc84358af215ec1f48e0e87b3003c2778e1087a70c348c24315880a452420441018202419a186c4eb001d0bfe22f81e9810607a2007c00f036a15946e24223801201f401784db09b245bc1868e0e83d3030404f400f9c26003c0988135026e35447018e1518b6315c00d41bf8c16164a007c1bf001e35420dfc1bf03d203340638cd920aa34920f4c1bf00720124004805d01d207a411182450482091c7018deb1c320b9420f8fa283d307a438242238072012408c800900ba03a409082ff1f321ba412986dd083e38620f4c03900ba07a478782231c1d0bfe0df81b51b8a002403a8027017234940de91691b7a05dc0bd8cd922c6385a111c00900fa00bc20f84111c32384420385bf22f506fe01c80490012017401781bf0e1a088c0f48f0f1c1e107c70c8247049a094c6fd8deb1c06076c17281f30af245ea111c1b51b8a033428541bf836a3714004807500fa03a4013802f18ae316c37d8223019a031c66c8d25016e05dc0c88629021a36f470b84df037e383c70682991d65088e0e08dbd020203fc08280390092046402e802f020602ac36e877b090206d46e284ab02ee05ec66c845f1c2d08060ed820c83d300f420b8f0e81cb120420240ab881a107c2088e191c22315c62d8417083a383c70a905709e2197a00dc6990d4a03d2004c00901e2362c007c0f3038236f2004c05d01d2008400d8d51001e386421a80ab1c2a108411182ff0402051c0048e1301ca3cfc03f8e0f084a136c2c68e108013088c1008147015638546a8800909b6383c0f4804d008e3844692842301ae45520f4cd51044603e46de82010156385400482ff001e386421084350072017401786d90dce07a403b80dd22de336422a915883d335440748027044603e46de82010156385400484db1c1e136470b8435001e3864210805d05fe00e478786fb02160b8436c86e70d9e1c440a38021003600b4017807f0322108c66c8e11010a027c04e845507d607f46f582e503d2380c18a81c31a4a02dc140907f1bf60ca47f28226862b1f047064009844608040a382ff001e38640558e15084210d46a8805d01d2008400d86df021a0134023800300121bec7088d250dd61d8406b807f0846383c8b2864b07b10806100822285ff088c0558e151aa200bc18a84db09b2383c70b82ff1b8a03440648e1319b210ac10442ff828e3cfc0c882fe862b0c54708800f1c3202ac70a8421086a354407484e922650c560558e151aa200bc18a833589b613647078e17084645ac104846b05ff0bfc66c4315886a3544074810d001e38640558e15084210d48c14307884a124c2024223801e38640558e15086a35440748d8b0446383c26d84eb084244ca111cd8b015638542758223060d0bf6787878b0a19088e0078e190156385421084351aa203a41118cd90322385c26c91328447088c70884231b1601240078e190156385421084351aa200e402e80e9005e0bf4701815122aa02fc06b86d90dbe3494373833485fb3844211842100720174074802f18b2315489984dd09a245bc1f4857905fa1364709830d88d6385a17ec049019a123c36d87010f3a04842dc85bb061a0c4c18a86110f59088e6c58049001e38640558e15084210d46a8805d01d200bc111906b0e061c0437b810d09b2385c0c88cd9091e384c215846b22dd088e6a8800f1c3210d40558e151b160124210803900ba00b4184858b0446336417e8d2507a6384c24280c707f21dc403043d3805e10ac188c46f07c90bf6016800f1c320c242c580ab1c2a108421a8d5101d20bf47cc83d306b20b8482a810b09021bd43b383f885fb0c2400783ef005a3b4c11385ab0caa194c17e4223805a003c70c83090b16362c0558e15086a35442d28223093a03340608e131a4a3cfc14d81511c1a0c44701449d80921274210803900ba03a401386cf0dbe1d9c26c83f91c2e120428491768b4b0c246c58049001e38640558e15084210d46a8803900ba03a47cc83d31e7e0d6470982e1019a3e8a2c5c59b0b3a45c2284c1bd02f636f224ec42100720174074802f00ee02fc06e80d720ea1b7c66c8d250dd20cd68b7808305c7115404f426f81b60b8a055c0ab1b8a09bc0558201866a37120a9c69d0d22422a055c5091c2202ac6c58049001e38641008e13083e054c21a805d09de120c24e842d1c1e0efc1f98767091e142e66c81c122cd1276010801b093914260558d8b02a6008400d8427093b01fc06b915e8157054c010801b0156384421381d900fd02ae07c8dbd001e38641008e1302a610d46a8803900ba008400d802f0156383c216914300fe336405f808520ea1ba404f845507c902ae02680f91b7a107c01c805d0156336404280cd1e9a4592055c0f91b7a02ac89c85a8886b3544098813d0276362c70a83dd1c050806218820087bb315c62d81eb8d3245e2055c45b0b51003e6a88021001e02ac09c813d1b8a) (ReplayFast.packedGroup 6 0xaac12c8f8e9cef09847bf8f251e4139b60f6825d214939ae3138471044216cc7914e198d7e1f8c74b83850cf63c842eb8c54893b1f8c2eb849c9c2339942388e0f885210126fdc2af1e2d37ae29f8e6a9b7b13147994d5183b2069a66cc6170c422d0a62dc259055a3a147c78c598e3a1fba62acfc11dcd1f9e2da8f828fb70b2484d47d78cde42523dcc6bb1fd105be35d816e8b371acc2cd458b8bf2162a285c5f90a150056066801485e7053417947b3828240fa3d6c6bb1f391dc602a8fa08b4b19ec2d243dd883a0f72186c5f906190a962fc82a48ba7174c826476b8c2e1f9a3b4c613218d09fe09d827e87eb106c1fa475d8ae23fda3adc42322951d6609c810c8e9308cc83f4729846e423a38bc0df08ed1c3e0a2915a8e0b08b481046f9829a1ca2371c34f20d90fc630d83f08da71a2c80d46cd81824162352c24903fd1a8e06390368d43034c81a4699829240b234bc5f91fe51a5633b87da8cab090c3eb464b849e1e8a237c0d508dd16fe21190d68b7710b487945a988463b2a2d3c0431d7116961ca90af0fe1166e2b58e791dfd137615784dc8b1b0abc7b8906e8b173f2c86343d385aa0f4a2c3c4451e5205941ba450b9f82431a284c7490da6147a278c13d226513761c08f632281134676f87ef0d81127674b835c85f7172c2e8904a84331a2c2d840b18d16189420185b10432406c80182d70d7615cc3548ffd0b820ce426484c70246112c24f80b105f50556127815488ef092416141bf87ca06fc1f4446f811a415431480b688db18a47d9446b809204dc36e443580a600cc10f81268827144427d43f981da04f481743dd890e12aa1ecc0d91f6507ae07081ea87a70b4c019433581c2069a195c6bb1fa10c460b481651de50c361588fbf05e33bbc31942a5855e18c214ec5750ae6196432884f905331094203422384462c442a48b4e8447153c2a28b1884130a942f5829c826b185c146410f8ad6184436b40f796f22a5c5128b7501cb16f423840ab88ee11ec30590d681170b5c7d5405d8262419200ad15309061d62007c149064e049a004cc5718b6003c6c5800902a63852004c01509ce04d40078d8b01e2354401c80f91b7a002403e805d005e02ac045822322de136470984551c2e082466c80cd22b21ba437786dd0efe013425580e51c2102ae20980ab1c21022e09a800f1b1603c46a880e92306043200ac135001e362c0788d51001203a400a8e11015603dc70c824d04a6022c6f58e031c2a0b9414c9131021d0a6600480f71c32091c6fd804b002a38440458e15015604d40078d8b01e2354401c80f91b7a01f402e802f066a0bc48b786d919b21154120c6e722b103de00a8e11015604d40078d8b01e2354401c80f91b7a002403e805d01d200bc07b8e15061a383c14c82411bf6012c899833522de136436c84551c2e1b9c8bf4299861a383c07b8e15002a38440558135001e362c0788d51007203e46de800900fa01740178deb05320cd48b784d908aa385c2398cd922b21ba437c86dd04fe012c70182451bf50a6607b8e15002a38440558135001e362c07882991aa10c360078d8b01ee38540788d5109b6005470880ab026a0a66074913284ab15ec59440f78b660054708800f1b1603c46a8800900fa00bc62b8c5b07ba13cc701840508124534312908b0b5a39dc33786710482383c6f5857b05ca290a055c00f1b1603ec07e800900fa00bc0558e1301ee3864210841b1c2a383c279906881ef00bc0078d8b01fa03ec0558e1300b604d40788d5101f236f4004807501d2009c123824d04a637ec6f58e0305ca022c70a8223021e1bec375870d225e03dc8ac841919b207ac707408b801e0caa00ac00f1b1603ec07e8c5718b6005420984151c2a1a5470c4015801e362c0788d510012022c6fd82451c0609046f582e5026a03e46de807d00ba00bc13f86f50df61d9c386829907e600541df825503e50a660048075004e1204244917684ab383c2bc83e881170c347018135001e362c0788d5101f236f40048255049a37ac13f800904aa09346f581db001e362c0788d51061a380c172808b1a4a01d401380b9016e18a4140848107de01f402e802f18ae316c37a86fb0ece1c4438683f3041a44bc1df830f0af2383c70683e70532110c236849484ab0c340458d25001201d401380b90902081c09a800f1b1603c46a8805d01d200b470c82550b3a0fe43b4876f0dee1e7408582e10b7215e4101430d81163494013800900ea02dc14080b90902017412582531bd638640ed8716811712240078d8b009a04d40788d5100720174074808b002a0fcc3b487670dee1b3c06180c71b8a384c08682230ac23852045c04d026a003c6c580f11aa200e407c8dbd0012017404583f907e616741df8e191c1e09341298deb1c060c3478786fb04fd0c360048075004e031c0608e1319b207ae23780a68117003c6c580f91b7a022c026813501e2354401c800900fa0174074802f0ed21d9c36686cf077e031c0608e0f1c260c4466c4135801e362c0788d5118ae316c09e813b1c2a07ac701401b817202dc24082810e2d003e62b8c5b001e04c409a81371aa2380c00d8e14801f0c3470a869107a6380c004830d1c2a046403a805d004e315c62d800f048e09343508dfb1f3237ac07a810103b635446de82e506961cdc2c38eac801f)))) (q (q (ReplayFast.packedGroup 6 0x16fc2c08e9106021a4c17983c500660794103821d16f23d2c3be90aa8b032dd42fb89db03ce169c2c2879b0f8e42ac5bc86830c4e16c21e4c00f024e0454181432196ea2bf4190862286e32dd44ed871f14b219c416882b10bee19a4512861704b20dc43439009069e044c08a830103ce169c19d81290a221abc2d985810f3e3be21b8ca250c2e260c4bf8deb16da3e3433882d116ea17dc2b48a970e462de42b9868306561efc1e4816502d20eac2ee83711d862c9401985e5078a3c421e4d08106ea1ee42f285eb0be23ee42df8eb507923c4420247bf96ea2bf489d86228f53276c5bd80ad16ea1cc438f837914b11c7e15885f70cd21e9c0f68b790d060f0c2c29001079a0f5c2d98afd0e5a2a5c2388a250c2e39e438c871d0e3e1f343de8633040e12842d687338bbe17a423a472d8682410c39683b487871e9c5bc81ed056217dc3d4879b0e3a1ccc3e38e791f1e410c51282570bae2a5c1d08e6a86370f0c1f54317887a36b4700851f06360c5c3df4bab885a0fa2311c3d70a66389a190c2d107d644ec1f68031065601f40ff8693060107ee30b8630815b1cc4190897f13062dec4ed866f056202b415d8e610116099c6f58f8d16da130c60c8a5905a23ca41ba8297052a05940b4812703f6161c5d5855703023a4418181f90d26188a2c3c2d106ea05a40b2866f0ae21aec3058e890be61aa42c381f906012eae57e85330b1d07ee75481d903f60b0a3ebc6830b591e560d380df1f2d163e6968ddb03623682056c9db056219bc4c1897f1bd63e345b684c3015a14c42ab855d0a822bf421e858f02b205940b481810a3e1e543b58a250116306452c82d11d220c0c79481f90d26003c311d0271f81163e26182b10cde260c4bf8d40815b260c4bf89db056237ac5b68f8d0bfa19bc2b88d5302b205942c782d72162022c512861704b21f5c57e8e1f164a024c31180ad1755387e3058f110966110c1f0847b099e05dc28885668faf130c299843d18d23bda2c7c16902ca130c337898312fe306452c82d11c3e2bf474486a906060c0408a81f90b1e11143eb4e898c16164474485929f4707e40194e1f8a66385a6a9c98312fe276c1588deb16da130c7c6866f1a83350416b86870f723f026a0cc1906e60b4452c4c198cda1ad2045c3a101151dae39285fd0c2e09643db8135037230621b9cfcd06e50c861bc832086db01843bf84aa86431cc45bd89db14b20ac4336832106d60db40b6818702fe3e345b684c30d6a1a1c6a082bb1c42354c3b584d9067e387c6a1c3390a2245126a0c73114b22dec4ed82b10cda0c840b68f8d16da130c35a836b1f451dae7108d531c0a13643558e1e8d6b2a5c1a082c7076a1d4c397867f20862de40f38fe486431cc45bd89db0bfa0ac43378a590ae20c8419f8341152e0b5c85890170576289412c86b50fa209dc0f382e50ed615740cc8d41035e350a3b5c687056219bc832903f099a419c76881170676146410386af0b661daa833c09b033e159477d8d5708be2bf2832cdbf1ab63b440c58d930352373281fcb6d1f1a096430b86870bfa0ac42998afd0c1641742d985bd1df21dac5bc87c3040e043c19d851d1da2350235ac2590c2e0ac438c871b0e3e1d5414681b907710c862fe82b10cde0ed43aa87530ea21c6c39287a50e5e1cd41909017144a185c12c8633051a3be413b8fd7094202a42d981e7164a164c2cb85df0bc6182c8b58498864319b454b82c72086079c7f28b790ad63d2c35a832116da047c5ac90218a7e3b127f2c66f0b7a3f942c9859708460f0430583e49fe738846a984d91c3d1cb639687509fa340fc81089d8891f107c24747318e623fca0a7c14f022d089612282249def3b8428f477d8efa3bda398cb7b1fa20de44ed8b7506fa29643988a9705ae1e9c5bc838d144a088423886a92081418e7f88afc8f4f17dc2da90ab0f3e4002398cb7503da0ac42fb8669070e1e9c8218a250b6616d43988b791ebe1c6c3d286830c4e16ac2c28f8f04ea16fc1eb85d701362bf4319854120b3128423f477d8efa1f0a104c29f041218a47ad5057829604a2826c38d13bd412e12882c2a07f0ac41558a229d433a842935037a276197a81ac4c30a3d40be07382c2a05b288c1c38a94a0430abc4c5501b853e3c6c1535005871a0e244f24ffd843608227fbc38d14453f467e88ff386fa0e341c48a2501162a5a3e8c5fd04f51ad635a84c30fa13fae13687e106ed3a260fc8e889fd3166486781fc9fa3260c4bf866f0ae20df435d838d0712289454b90170d0e40140808fa31f970b5c80b84c502e2132c3f9821b00653e8e5b685710d0e19bc802901705ae099c36a817902d23e8c2a48b249f472db44c1897f1f463f062a28b589f4718a428884c70ace086c79184b7053e07dc1614fa187161da27cecef91f071b5c3e14f55840e0a2a7a7c14902513cfe2d986309e53099c76147238c3a0abc39140939d3a02f404983748c47188c15582590bb93c8e132821b03c93c5e7bf87e31d2e39bc33185ff1f760d8432185d71dcd3bf62ff86630b013b4e223852a85ab197416a8efd0a5d3b2e29f8eba854b185c1524ebb9d664364294852b099a3ae622980329d67132c22885269d4319642f944bb89763a82758c11303411f9e32e85268bbb10fc2ee8fd68e47082c39187e69d5b184c158913c9cf3) (q (ReplayFast.packedGroup 6 0x5c512816101ee15ac30889db04ba38020b0c5090c0205bc3d085d71d2e3fd200bc43d0cda17ec35b838104c2185c26e914106ca0d1c3a3816102c61c943db828b0ad615b42b782110e2a005a084cafd0a7e2db421e84c30a6202b456682c90cda17ec4be89810d6e2a5c1bf834120ce1cb435a83b51f8208e45ba87550ea616dc2b483d70eea1e043e9846309c2139434084a9021111660568acd14b20b243368afd0bf6260c4bf8459050218ac5b686b90dae0c2434390670f322dd407b80e50c2218242d986a70b8a18c43e387af07e23a8422685890a4e3aec32e8f2287e30fc459246098cde1a1c0568acd14b2260c4bf8609067e1abc28c85111d7600b416c821b1c611e66284860102de1e842eb86151d2e0d8c592878382b21d2a1f8c3f116b213147578f9309f11dce16c8f228e97113429546d794b202b45668a970682276c15886088c5702b45668afd14b20e0c0af82970e963ea2284c5b30b6a347a22cc5fb144a0e0413082af0c2e13748a083410e8e2a5c3d286870c66128c592850907522db43cc844d0fcd06760568acd0d6e419c22c85570aba14fc5b68afd087a19c42fd89db04ba06743158b7518ba0c24343834f01ee1abc2b586110b663e72315c9db04ba1adc31587471e3d067612e85fb0ce210f435b8617033a2dd462e8687069e1abc2d985bd19ee3e720cec617070217ec21e85310d6e15a433483d70c56067436b87470eaa06643d0835d076a1614162833f1e1905be33485fb02de18020cec5fb087a130c2b4866907ae18ac3df86d70f0605643b984e51f9a041404d819c8ebb1adc1658f6b0d023a6a22cc0ad159a0e0c8338afd1b9202b456689db04ba260c4bf86b708b21d745ba8c5d059e3aec0fc8f2298bb09742fd8a971e4e3dac2ea87470e361e946a9475d8d722bf42fd898312fe15a42bc860d1d422c9430a84a308763e0c31944598d72276c57e8a250576185c70d8b7508b21a1c3ae84c5099a0ea475f81290a3204547f94459874a317422c4e1b944a185c35c867115fa15a42bc83d708b21a1c16783a918be40dc70d445984ba1adc54b83a51ed6388422c87469b9302b4566838316da02b46e48acc9e4f097435b8a971ed61d1c38d827703ce3f945bc856b1e4d18ae1eb86690ad210f429985fb1ebe1dd43db86010c56118a834c6b90ce21a142628ec51d5e13f40b58eb309f217b41e984f49ff319c47fc50678562276a831c3af1b990d861c0826106c140fe3018f5f0e3640fc13d83cd013611fa81fc6030afd3c761bf8f1c9dc30e0c3ed46099dc2276a22cc6090e3611643db4dc99b92276a813c3a91c194056262865e9fb31e3c74b8e9e9f9b14cc80a4fc1876a3f043a885d121dd0f8601883e11fd10b6e16d80329f830ed43aa87510f4a1d0c85386309d4318a42268ebb04ca3a827dcc1ab07713e36314844d0be53d8e0ac8ec49e971a2c110833a9e1b079c182436587020d9277bc71b04f53b861c18f630fb53ad633e87d29d231c943d2828b0c623a261038fd88f331d1c74b87250e9e0a2c1da8207067e0cda1b2c4c30c2e098435b85fb052e1efc31f864506c91e4e079811686cb1adc3c987990fa63b7c2ec83649c6304a419d4e1f885a0f9214bc533052d382621f851e9c031adc0af87bf8a6610f43df4d219a42072c6c243c388860f0a6fec47f084602aa6e4c25d0a11364605580a5014602da284c4c302be14cc21e85091ce9363e21c87b69aa71f44383c4570c65164e3838d530b2535ee21c876a9acf05fc1824d53885e0f926a8c5fb0bee2bda6a0c4b302e7110c23d402f805e05ca68fc47116f133de2b58b789833037c05347bf9dc20a5a3d4cdb1038235e23bec24f05711cc66c081cb1a391c8e68b81cb1af51c7e07c800e8c47347c0e58d828bbb06d40dc8cfe8b0334ec0e58cf68a47185478643c38966126a1b8c5290a5619742f88374864319cc744431789be359a084c10905f90a5e261843d0a3d05be3cf8630815b02b44bf8b7513062dec33485f7062e14c41b8832114b20b4433883c304ce3ca41ba81590b020a5c0b78b6d098615040c08afd1d220f5c21e81e70a3e428c2c2416f8a7a148c306816e8b030b4413383751e52022c338855d13b60ac45ba86690a8205940b48afd079216041eb85dd1b1d0f0e1908a590ce20dc418b853113b62dec0568b750bee19a42b4898312fe289430b82591bd615047c68b6d15fa130c1eb843d0f6e1b5c3c187a109ca161408281e71d210c8618b89db16f602b45ba85f70cd20c821b8c31716f602b45ba83790bee19a44ed8a59064315040f683c320c50c5e0568b750cd2276c5bd898312fe1cc43d4871f14b20b4433883210576022c1338f29152e0dd414881591bd605940b48f8d16da0f242c0831715fa0dc40be847f01ce0b0c1aa824906010dc674882490e2e35441614317898619a42b483d70a660c5a190cb7513b61c7c52c867105a20ac4334898312fe37ac5b683710116099c7948a9706ea05940b48ef306420f242c086231b26389c08e811f16b214447178f511ab605d40da8dcc8c4719c45ba862309be135c39186a90d5638c46ac857b05f237ba391c303060205f42d3847f0abe36446fe83131c11188e6c7811f16b2144471284d91aaa05d42eec1b51b9116064c1897f1de6099c045867105a2276c5ba86bb079a) (ReplayFast.packedGroup 6 0x19942fc86c50fd21e0426182110fc61e3c3f587a50e3603443a943d5867e07441dd83d50a82385c72182bb052a06e469643d5827e236c4fb8a65145a099c1a182d106ea05640ea86d70a3d0eee4c589a909c6263c2a0867105a23ca470b9097052a0f242c7411b9af60a3400b86650bf2359c36282b10236267c26187e30f1e1fa439786650d621aec1dd898b1352265c13385410682410c83882c705d2079c0e8867f020a275c2b986271fca27542b486e10d02270c2888567096611a44d8819f02b21d521ddc4e31352150472884b30a9226c208dc2b1133e18b425082b11af60a3400b8d67023626a44cb8541068241c40e885670d4e1aac71d431d8986056428f87550872265c4d882c70cfe15144eb8fc71385046e15884e307760ad415982b1002e046c19f83b31352263c2a0867105a2376c0ba830283bb1a0c2d5411b877618b433285f90d8a1fa43c084c304221f8c3c781590eaa262c133811b106226a44c7883513622754314858682371fa439a87eb1ebe1f8c3328efd0afe0f54255877b0efe1c2c0ee87cb0e0a190c0038061132e046c18e4d7b802e19946b385f90d8a1fbc3ab87e30f1e35ec33285f90d8a1f8c3c7829702b20ac44cf8d8709c60eea6c3c7e30f1e265c304907089c70de44c743bb86e60b444c7428d802e359c33285f90d8a1fac39282af0c2e1e9431982a50fd21e043f787570fc61e3c6c38163083e130c108851f0bb60a3414580c7046637240dc83bb028604ec2714d878cca17e46c34dc98986147c3aa85db09560a343bd80470db9361e36282af0fde1d5c3f1878f1af718241dc4d67802e199429885390a6a024c08f8b611aa71a1c2fc8cf70d7e1fac3f7871b0eae317454f88b71176267c6de8f331df63aec158856f0cba086c79183b9067e0cec0f381d1228a09dc2b385d71a3f12841864c5d87421f925b0c5f9158e286c579826705ae0e847f686bf139a1fac2b787a5067e410411090d316ce18448558ef916c216cc82f411f8126047c185c617055e0a0434385f90d621afc3f587ef0f4a1d5c31983b50772128419f81d10ace14441858f331df619740b6914517d70ea419c430b85022a7c0b682bb135235ec295411f8c2e0abc2fc895112aa1afc3f587ef0f4a1d5c1528633076a0ee420f823f0942034409f81d10dba159c3bd85110956153c5a74093812631742fc86b119ee1afc3f487ef0eae0dc454f899f1b7a3ccc77d82b10ade12fc1dc8a5d157e1a041d382bf023e36345f587d303720c2c68082931b0d0dc60b68efb06e229944d483790ade0d045164cf793e215b44fb4c5d8bf22b1c5448a1b0d7e1fbc3ab89cd056215bc1dc8341149a19c416883791e520a6e19f8a890682293484b83c90bba0a6c14a8f98812717e414082af0c2e024c35f87eb0fde1e943ab8633077212840e885670a3214441d5812d0fca297455f811f05763632049c617055e0a042fc8ac7151225444aa86bf0fd61fbc3d28757054a18cc1da83b9083e1284068833f06820d0c1a281d10ace1b74526869d0a3214443bd82d106f2425c09584ab0bba12040494afd9e4a3efa3ccc7990d811cee2fc86bf0fde1d5c3f18e970fd61e9438d825d056215bc3e887db04ee0c3477c83b9046e04fc066873a959b1a04733473b8696107c39d498383ce09da4c0c5b308e11f9e02980550b610d86157861706c23ee481247bf83ce07923d7cfd90fc51e8635f87998fc61d7674b878f0a6a3a7a3aac4c31c111d4e36b872d835e147a36bc2b10bb6175422087d11df218cc04f841f1e991ad68318e208c573d142554609835e0a5a2dbc1df067516561bc8dea8adf3efc782909c8adb05b477d456b89460c32284c53f02da3b1226ec4a9019218cc2ea846488b305b41b843f1875a0ecc6f141dd8d6215a477e86e103ba07ba108c039007a13920b7c60b0b29058e0d783b8815b06bc1db401792fa26045bd801708aa02b456686b702c6296433682c904222db46de8b590982419c4ed85fd04ba05bc5128ee10e8e1d1438d81091cda09dc5bc8b7503ce03947f24211815a2b340b18a5916f6005c2a0821113b617f412e819d0e8e1c6c3d28e6d04ee1f445ba81e7013611620b7c16f228108468338b7a82c72dec00b8541015a2b34338906702c62db46de8b590982276c2fe825d09ba1d1c3a28e970e361ec43a782770fa2079c04d83f116ea19a4108834f059e3fe46b38efa87e3182c82e85c50b7a35042d9868f0d4e0fc45bc44dd9df605641c187ce86cb056477d416396f6005c8338541015a2b344ed85fd04ba058c0ce87470e361e9413b87d103ce026c1b2866916ea1166305905d1a8216cc59286150c610d96261819d0e8e3a5c3a787450ce20b842a0821107060c2412e871b0fa217f413b854108aa0ed41dc8237027e03241a587390dce1c2404f800d0a9207cc5928509096640fa108c25d0bfa1c6c13b81e70f4a1adc54b82cb06fe19fc1da8b79067e1a0c7f28b750ad21d745ac85110d5e16cc84f903e833b097478f416393b625f44c08455144a058c0b7c617070209742fe87471d2e1c6c39287a50e9e09dc3e890250c6618c41da83b9046e03040f4841f027e3d320b1c38113b6097473a41618b7e1252084c56b1d6903de1c1835c802f06740568acd14b20b243368afd0bf625f44c084590a7e2db4084830920ce))) (q (q (ReplayFast.packedGroup 6 0x17e404986bf0fd61c6c3f1875d12a225544e6825d05621cec13b86110c2a079c5b38b19060a39947a581150226100c0944371802e024c33285f90d7e1f8c74b83711ed611163ae89cc88031d7450d43718eba2a22058c5110d0a40e2049c4010162024c1c48a5d071a27c41b888bb116e0df429f8ecb0a5600a416c8f23043607842f4844d20351006058809306fa0dc41c48a5d071a27c445d88b702ce05ac7798ecb0d0e1ae416c821b0fe6410426290ca86e302c45638017016219942fc85350d8a1fac38d87e30f1e0dc40e3809287b7107c3154371898614d42fc82970eaa147c54f8aab0bb610e44cf854109660ac413d809b02c3350483c847f0c160582058c0b101250c2e3438671069e1aba16fc6b51c150b7634386ab1a8509ae2bd83da81630df43f2837d002e17e433280b104d60b5c16e901706ee3f4436b82570bca3efc3f5871b04f6026c1c68a1b13ee15242a08d4109c50b7600b80b104d60df416b85f90cca05640b282dd05623efc3f587e30f4a1e3c16f808b0daa05e4185856709420c3431a85d50c2216cc2388b67063b14d481a430b8d0e1aac28c851102520ce216fc2bb071a286c4fb85350a8206ec70b81791b990b760b281590cca26a44e686d70a8214d4261808b0d8a05e43f1878f0a3e1d540dd81cd087226c46c184b30c521254830856684d71aec1be90050616099c7f68371063a0ddc32d82dd05be09ac33285f90a6a1b143f587a50712152444d889f14ca29b422284b30c52126c24a85f3016a182c0198a91080242ac549431d8cca17e429a86c50fc61e3c3f587a50e361fa426186b102b2147c3aa85db0baa11048238633083e128418e827b0c5703342f5c62b013d0c7618e898e86e30ac4135c389132d02c61be80170bf2199422a85390d8a1fac3f1871b0f4a1e3c1b882d70162405c7ed83771fa20aec82682570bca17ac2f8826b0a46138c33e8559092a45ac36b8f8f0e5a0e3450f472d8cde3fa236bc38d131519f60e38dbe89c70e3450340b1802e19942fc85390d8a1f8c3c783710d0e0df416b8f870fd61e943d8815902ca0a5c4a989cd0e5a0e342918a1b1632022c36a862902f202c45a787f3040e088410d8b670896184433e85a3217a0c32058c9530d0e0b5c7c385110162159c5b384a10c220c321b8c30b038e0a5a185c38915110a6e3279092851b0b447d8411f883e1b7208dcde306d6376a049c0170bf219946b386c50fd61fbc3d287570236047c563899f0ade0cfc1468a9f0a7a024c1858d5281272b1c2fc86c50fd61e943f78757133e15bc19f828d153e14f4049428d933e0ac42918aab05361a1c4cf82b10a462aac22684550d7222ec45b853f051a3aec743852b0a4e3a8416c821b1e46193c306833b0b124514357429b94ba113429f8e870a562afc1d382bf1e290a3645b88bb0a7e3aec16c802d0d0e27c415786170a460ed41dc863315560cfc0e884a11d0e159c28c812917d5047e08d80170cca0a3414d811f18ba14fc1858cf685370a3408d80170cca359c14d853f06e10a6e4e6856f0dae0ac42fc86c50fde1d5c3f5829b09c5047e5798541023e2d82146c11b002e19946b3828d0e5a0b5c34385f90d8a1fbc3ab8753202e022c1d08c5d0daa0de40bf8d69076a2934172833f1bee434c19b47538bf21b1439687ef0eae0aec3a9853f02da058c6df47538bf21b143f587a50e361ac450d89cd0c2e3c2412c863303a209ec22b876a8e5b0ac47e88c5d13990a3600b866505191bb6314849a8dc338841b58e168ad714ac762844d1386153c4d8428d8bf21b143f787570fd21cd43f5828d09c60a6c1da86d702da14fc2958ec5089a1b841a0899714da18542b546e1948a153c51b46d795120d04526429b84ce19c416883791e520dd40b689cd0ade0a6c1dc44e38e4a1c6c2fc86b10576138c1da86d706822a244cb89e502da14fc12c86170a5631a46c746d7931e277c43f8a4d11061ef412c816d0a7e09b410390a50fc21efc75d44e38bf219c41688379076a385c19f853f0602286c4e681e704b24292146c2b1139a20c44cb883502da14fc6f58ec509c6404c4e1411b802e19942fc8d670d8a1fbc3ab811b133e0ac42b783b90dda22e433285f90d8a1fa43c084c304221f8c3c787eb0e5a04fc15887a50e36176c13d86d72149046e08d828d1ace005c33285f90d8a1fbc3ab86e102b2405c7e881628ddb1f8c3c786088dc30b5c34386650bf21b143f48781098608443f1878f0fd61e9414b851f0eaa175422086e10daa405c04583a102f205fc0c18f2b1f0e35a467881390192027c37286ef0de21dfc0578d370dda18c4319841f09551bb615882b307e220c441989b11cfa38dc059840d1f111b862ed87ef0eae1fac3d2871b0bf221644c58fd10ade09ec13b83b9027e1b5e06482370dad161e39e86ec88d3440c64743d588320bf21ddc3410add0a3e70b8e43051e0dd208dc4c3002e19942fc8d670d8a1fbc3ab87e30f1e1fac3d28d7b02360eec45c8a5d076a0ee41a283430dc2267a1ddc11b1af60a3426180170cca17e46b386c50fde1d5c3f1878f0fd61e941da83b9027e0eec1a38341132e161c44e8468877719942fc86c50fde1d5c1da83b9027e074419f87e90f02130c10887e30f1e1fac3d2871b07760f541bc8881144e0d0c370c4690b0f18cc2ea872c88d3) (ReplayFast.packedGroup 6 0x1b12419c5e905411f2e29c858a8f7f184c28542e78e5e0b9a3d6c5f90d891e8603281168f3313147f345a584ba16922c5c6130b151dde12e90291e4a0d723b5c689080642d476e85028ebb05647dd475585920bb23a9c39b0fb51cee262901c8e5b06e469546e18bb23e9236bc21b066d1b2e32e82db08a214ba33eceb31d72149a324c16b08a614ba322c21b2035168e30c85a28b9f1e4436885cf063918d62238eae8c57035c05c46298a723d0216dc2d905b5186e06d8fb28c1344fc38c45d99e4a1f3a2e9c61f07f90ad616682b48b37149c0c3852e8b2709641558fdc8a5b17c42964587871e129a2b5c6190b35147e155900c88c71acc23144e385f63862268c5fd1dc9129e3108ee68917184c2fc8c5488cb42643f14463888a19243e98edf0fee42a2222c5d90ba510ee26887d887fb181c62a43cf885e43ca1e4c24305710dfe0b68fda86e301dc839434d859e04541a6830283f70abc0fd42dd885a0fb216ac3d709c10b4e15786170c650b3602280430b310ad67d1859280c7018c0194097a036086c04b42b3888e11ea0b3c14d022d05760b682670519046e3038fbf0556096477b87ea81571fa47df409385020eaa00bc09302362b2c1c180930156295c08d8acb002e19944ec8fbf1e4a1f6a055c0170cca024c08d8acb015605744ec8fbf0fc63a5c1c189d906ca1f3a0aecacb0cca2bec29c86c10fd61f8c74b853902ba2a5429f89d90706097430286b105661f3c0ac8ec50e962c8c21d8e8b0f6e288c30d816716ed057633886b912f225ec78e837f02b20ad45ab8685098a14bc0ae85ed0cbd0ad61658665079d046e05580930236005a147c42105f9046e4bc897b0cca1ac46f5816d0a7e0de43a58ec513b2295c5918b571f7e13043f587e90e4a0b3480b8a231fa23fdc80540ab8126005c3328b6b0a6a1b043f180ab0eba2b2a055c0170cca024c5b585350156295c36087ef0eae1f8c3c787eb0e361fa415a8afb09861ac42a0811b05ae0b4c7fb828e85a70b5c2a0808b0742405c0ac81790eaa0b7459184b30acd0a3e4ec860714ae288c7e882bb04b209dc1da86e1051e0b94832411b859a2762055c093002e2dac29a866501561e6456540ab8156005c04982b515f62dac29a83790a82022c7e882bb1c2d02ae049801716d614d43328a9501562b2c36087e31d2e3dac4ec40ab85a2005c3388093056a2bec5b5837901560df47d5902c8157150429a83791c860b441b983ab0a92059459183c9096618a422185451b4212545ab81b507fa046c0bb80aa856b005c04982b516d50b363978a95058e410c33f81e703da2ddc7f28b72856b199429a86050d8a1f8c3c7829702b21fbc3ab897912f61d7430481c70a8a2b2c5ab826314ae3a4c1dc8a95202e3f42131c6850ce20b443d6828c82bb0b4c16a410987a6197a049c093070604220adc6650d620ad2084c3710a7e005c33285f901261afc3f787570fc63a5c3f587250fd20d84222830902b6098c0ac8ec50e96057408487db10fa220451b86150e75042633286b1131e262c4e182c902ce130408489d6856b130408441679d6638420aec5f90d7e1f8c74b87ef0eae1fac392836104c60574184871b1ebe0b84167816704ba0ac427142b38bb219141ae42638bf21afc3f18e970fd63d7c7dd87cf1f520b144c781679ed2098c4d4898b1df620d41a786711ed21a1c35c816702d63bcc32f84cb21b23c8c10d81e703f20cec4ea91451dfa16cc18542638a7e14446de88dd20d1056e2228093002e19942fc86bf0fc63a5c3f787570fd61c941b083710a7e1fa439787a50eee1dd47af853908c605640ae815b08ca1d2c13182b10fb6148c51b426384c60b241668a3708760ad2131c35d0bae176c13182b509160acc01c803b05d9122e2ed85d7009a011c47e84a309150ad643e8881056a28da232c3710a7e024c00b86650bf21afc3f18e970fde1d5c3f5872506c2111423181591d8a14e4343871b1ebe0d6c7b482cf069e129c23282b104f60ee404d81d10352067c08a915b1d7e0cec6c982910751119616780171ed20dc433285f90d7e1fac7af8464894f0b3c12e846488c7005c33285f901261afc3f18e970fd63d7c7dd87cf1f520b14253898e856b128c29182b508c5129e7b48465931620d47658f2303ce07e47f889d4888b024c00b86650bf21afc3f18e9706e214fc3f4844508ca05640ae8ec50a3e129c7b587db144d147e00b86650bf2024c35f87ef0eae1f8c74b87eb0e361fa417084a704ba0ac47b584e38ade09ec85283b9046e074c0ea84dd8696161c04f44a78cca1ac44cb89c305963c8426086810bb21f4a232cf1d0f9e265a222c3710a7e005c29c809306b60e9c1b886650bf21afc3f787570fc63a5c22282b10f9e0ee4710815903523984762812d1b4d111600b86650bf21afc3f18e97132e3c740ac856a879f1304566437181260e0c1b880170cca17e404986bf0fc63a5c28f8a4d0fb61112159c2b3076a0ee431984dd068e0d2425383ce85670acc15a8463094e18b4300846506920f3e36e86cf0dd21b2c04e83cf08cd11961db82e703a63cf2231c46309c6119228fc0170cca17e43d0809289c70f3c04e84018d961b921b8c371002e19942fc80930d7e1fac39287e306b6138c1d484010dc6098415786171ea9138e00b8371069e0b3c33883090cca)) (q (ReplayFast.packedGroup 6 0x15f42b88c4306820de44c78a5514a6296412c861d05163bdc390485b8ae615dc553828104523c5c1408aa70ae6216c10589710621317e140857d154e3cac79e83ab15f6317c864828517653cf655382811e6f17bc32d83ab06ed3cae2b98577154e0a041148f16988b2fa41898c44962328b410589f08afb1aa42be86510cb215c42dd90f30b7e10ac5918cad194632a479584f909d2120c5884f2b8bce17b424a4f2980f601f41ac4f279e42327278fcf1f18493c967928421083e3292792d03319593c8e2b8857521d53c86654859d18993c7e60b859d18593c7622a83ea9e2f0eac6234f158836108464b4a23829a288a77ac5730aee435261fc407192530ee649857b187525ce2b885772089227e5c98b9909b62dfa42dc89f12e6082c42d457d8aee15c48228b231dea1aa42be818703321aac5918c9b195a304c8838bdc8afb380435486ab164615c42b98c3f193632b465784d7167e2d045a2857d0c2243044dc4f13849e40ba786d0f5178939467288c2c9ceb0a841d54b739cea319a4eccb7313b2295a744c5ef0cb63a22784c14922aa003a782cb9308be325277bc6d11efd3bd63548c889ddf2e1460d82711829018e2bb857500d6018a772c285182d3b866008c0307662fea75fc01713712f7e5ef8ba303622fea75cc65b0c9a0dec0c583049d6b029c0d24c31846e08ec6184e9f986e31c41728bd089e715cc2ba84f308113a6e617857b18913a3e21590f29d173dc47bf4e8986220dd273dc6510cb615cc2bb83390caa4142728d0ff1829028e2f685e1014538c62bb85751c612a9e728834f002e15c42b98aa69ceb2f2c26d8c609cdb064423a4e67848e1e5a732c5710ae601dc03a85c89ca31dc471d85730ae216cc700801713722cfc5a086631c8f18448604e3b802e2d12718d0d91e3131e663c8c2c9c4314443574e1b8ca2196c14a8293066d38668968c1e9c1f15c42bb86a49c1730b48928c1a8ee3194432686af0bce17b432c865b0cae15cc2ab855f0a2e14443b88527092a088a4ecc1ed13b138262b885771acd380600b8b429bef17b42b885e10aea10ac23dc47b07d526a66118b931812032409c89a896ef03e48954b5589e61252591c01721cd2bee6388c5f07663082566c62508060862565c0e30ef92aee2188f36954f28fc5a089b916861e9c59f4a2385ee0d6216dc2db1d1d25ee33c8acc91eb12cc24b431f8cf60e2c18f415b954e056c28488f396f615445aa415b954e14240ad4501922e1994280476b91ea23cc019450191a614044b542e79cf613143b58fc50e75056e553816d02b612442a885531619056e0b6815a84db14f4259847e82b725e44bd8feb06fa1f841368b431df60a3457d8a5713b214e47f187eb0e4a056c535901714463f4412c8fd70a7e1d2c591415b94ae3f8c3f4872f1686199418482c70682410c17381e716e615c43378fe516ee056c5ab86850c752a9e29f8acb1576154c5534abb95963a1c2a88aba8be705b4248c53f0e9512362128491097a12342f94de381e23f7a6b1ce491ac6136c72a47418c421d026edc5371e81373677f8ef50d29372621284089b7f18f435f41098ce21ae42f684530211118e260867908c5364e10f8218856b132c26685e30569028e051847c9b1f1fac7af88da8ed309741c287418e821da431e90488ed33b9c31b8740872b0e543b44d878bf21afa6bdc2c921510d8e31e8362878f16c42d683c71c1d359e12681fe9a5b18847898d2d0e9e18dc84c4859811e00ca31dc6b92029127632386410c760e1417d8859093a1afa6a9c6710086010418242b588a6111c15a4d518c2e17e436287eb0e4a0ab43de8e89208d350e6b084df1c8d34de3e78f251efd34b67df8f051e252d9e5b3847499ef111c29e847496cf066c23c460196ce1802678c54916d90f2606c8293079131a61cf83fc98bb0e1462a4beb941e15344fe4b679eb218a22e9c38b0ba52d862a58551164d09ee06980cd04f514b629f816d0a5a0a32369c3e708063f1c369812508952c667ba8df48fe31acc1658e9b0fe12bf61c28f16826b09641568134949b29347a04af382b21762271c67b09c52b361c883fc95830e4477345d98bb240a22e7c5350b9d168e026804b0b452ace3f587a5054928b65598a2d15822b1e2a5801695731254552c427081128b65168aa5156614fc7438ab9157f154400b4a2d8aa628b2555c2af0a452a2634286ae94db038c1614a4d9dde0b4a522c2b10a4528de33d90ac945b005c5594a1b825a049c342908a940f10b4022804f01b205524fbc16d0e950b9e7f181ed05ce1fa24d8c2671fa926a67a6911c933f03ac36f495595fa3daa4a8c7430da23c842e886be923b19a47f8426b883609aa1f0c60b07c123f635c8f8c87bb031c1ee47998d721e622d1c6770b4518a633286288c0319a430048dd8bf2354246dc603200122ee0259088803708cc00d48b98a6a14e4577488380f6220a44ec4c5089a3a1c85a85551f8d220e03984bc90fb3a5c1b146898e8609841ae45238bf6148a1f3c68910f90f061e083e68c5f184c31743238096012419146b78d6e188413087b68a6714cc48e48818aa22d3243ec4030a05138e165839509c519ce156900a8893028c224847a828b051409542b58ce60ad242cc2fb18a909e612c82ad04f11e662b987988f4300843d048359e4a) (ReplayFast.packedGroup 6 0x15dc1388a6485531b3c37982a918451bce17a8bb5036e322c4ef81ab17de1c7c60446cf85ea2ed463f81831812063c0d58c228d9b17b42f0819b08ea40f2356cf050a27061c64c42f581b2093c16142a998fe2e4c049829f0dce05e40c98c0919323c148ac429f992a031c06680d1176a2e4c4ec8c228453035c64a82450f2e08a406980c718c20a4c5da422984523bd41948bef01d604c41878309007227847ca4229848a1e5c77a832519160ca45f7822918c20a4c37f42298ae208d461c8ec905ea31fa049c0931dea0ca41928bef039a322a06bc29f1929024e0498bef038206d46048c2302f231fa049c7030de605241148c8b0126035c63082a90d5a2e4c2898bb5052a02dc01381268d5b035c3258c608a271bcc1148c8b0126035c63086ad081a05243818c49009600e4060812d0a26325c09e898e8d5b0aa41278f08855315cc2ba807701b2039c06f8bb5192a2e4c3668481090a30fa06bc1490e06312402580390bce17bc2b98575055208bc35682a1025a049c01387130d9e01dc05980d701b6101c6118c95192604e488046cf8e0605242f785e705521ab4150812d024e009c3898c49045e012c01c89e3184604e436786d893c7052438185ef0bce0aa435682a1024e009c05c812d0e263124117804b007219444f18c971d8e04f424986d9083a32524f1c5e70bda15845aa47138ca202fc06980cf0172325461184930ac23b1a356c6ad017e032c0628b9320462ed2367c78d14a91ab662480390d52326c3c68a930d9d0a7e20e91130d5a325a049c22919161c0c04942298e06312414f822905062ed463080d9049e0a04160429f86fa1c0c2f385ef0e26318414f8a57192a2a54077838b13c52a563168a5494af31243898c61045e012c01c86a919361e3454986d9019e295a549c13d14b31aac64b498f94b21b62389c24f02921c0c624804b00721aa44c78c9b06b21aac1198c97027a1b643898f1319291c4e32d85710aee193406880cd18462e4c3528ea68e07312438983090e060c9c3548c9b04662a4c10681db21c630e2549cc8b071e03ba532d045187129661198a558d52326a529cc391c1e3182381c3090e062fbc09880eb0242278627385730aea13ac2778c97154a324a4efc24f0396407c5da46ff83922ed2367c04b04661b62187c04b009231241948bee81c7038c19f86510c9a158c35740e381c6083c14082510581083e107813f02861434611420f861e083c36782311c1e012c61c911503b63eb2107c20f06120c4c6f18bee8d9f15c42b9840d1dd6326c889855f1e29083e19f8e0f0dfe0c4c5f78bd31872076c326813b221a08c40258651061e263c3678711041e2c4464d859d1926277c21386ae93bf15cc2ba840909e6139c17e8c96931f15c42b9840d0f1a3bac64d478d881a3c5420a873789e6324a37fcbd3027608c461c81db05ca08343888737069514362b18c96861f08c402d805713c230e40ed89df18c2294c52a8c230e22263c1068bef06120c3c5328147191603c407c8bd3181204b4273827f0dfe1e342868c97144e15845da80c71929295652a8bb5018e296464a4a6586120c4c53e8bee94b3294c52bc565184529565298c230e6e278461c80570462289c645830f069631fc172818b17a5294e1d780c319162ed4513c295057527867078c6113bf033c0658c231726276e0c78c7e93b317b42f08e6d2079275e1d98c60931f08c4189820c8ee30e2c4f042298ae615dc140828904523122390ce8d1dfd19fe39081a903562e822bec04d081e034c22d8f3a81df03bc1c48aa70517005c53a420b979a0ecc5e540ef954e15c40778a91152e082c2d986630ae62a4c4cb8e471529082e553857301de2a4c2b88a91041616d454a420b954e03bc54b8aa701de15c454885ff0cc632247bf87eb1ebe3bf42bf81e704162a9c2b88a910afa196c32690e91ce6289a105c3cd154e17b42f08199032a32bc5ce847d08c22992077c20b01dd089e2b985770486089a105cb11051503be553820b1646277c07783a6851715f43b840ef85162c8c077867f0ae215cc1bc898f14aa294c3318e4714ad262e6a9887e8e432f840de8ba48cff03bc52c85ef0bce082c1458aa70ae60de433f8ea51e8d19fe14580ef14b20de42be8aa71d720e9c57d40ef8afa15c42bb82e101de2dd4101872113b503be59180ef0afa0d0463d40ef84162a9c2d989df13160b8487b85b30d4e199c35882c7051615f42b8836b0682275c6018c3318ee27644ea85ff1efe1fac3f48f5f0e5e19fc2bf82e901de3d424ecc3410cce0b842b789d8944b363c7bf4a1f808215dc2ba809101e600ca4efc5e70bde0a7c42d8c9093170d042be8aa7074e31c2105c20b051628941bc898b0ae2287c2be857704061c844ef4a25841628942b88a1f0cc627c44aa898a96233994825485b8ae615dc1238226851731f42be8c6f10b62c441458f7b1d110a2e553857d051631bc42d887f1d110a2e32d8c6f0ae619341454b11954e0e9a42dc05100a63112145c30106063a946f18c44841715cc2bb8aa7050208a414583a5188e082c5bc8573154e15dc140822905160e94623857104162dc473b8b108517317c42d8e0f0516082c4ebc5730ae22dc432d85ef06ea15f41bc8a5513ae1c861a081ed18650a2e32d85ef10b60dd462f82a90ae615dc55382810452))))) (q (q (q (ReplayFast.packedGroup 6 0x4f460e8a07185109fe06b8c15000e305c0ed804b185a08e401d80450ae215d436c86e704fe2fec78e915884ff001c60b80d9009e02445bb8be111760c641878c20841f309c0c68b85019a2f14616841f01ae305411c803b009e01147058eef1056083c5bb8be1026215c42ba8f1d1cf9083e4158b85178a2fec88d86e9041e1b720c6cbc5031a083e09e820e831b013c2ba8577008a023401980e9178a309c61680d7182a15c413f80d31836001c60b81db223e0a0415b810b0dea1c443a4818c856f192c87042a38cb2196c08182898306307a13fc5750ae20fac61680d7182a08e401d8c27083e09fc787878b08e616ec6158bc5083e1b3c614427f8ae201340c6420f8b7630a2101c6510c9a141435740d792e60ada041c2531d79003e0018573001e12042d490f30856035a007c0030ae2003c041818d8b7e3092041c0031d1e000c093808302ee0714605408384fe07ba007c0030106080c747800f015306240c6820e801f0f3c7478ca9082a17b41f785e7015212642f78573001e323417282a306063c9c62682a705122802181c227065207245f942a3991a32a405485e70bde15c42b98c6505460a1c4ff8a010b6a280a172cc8d0bda0fbc2f380a9093231d417283ad18c90b9663a8bd7008a194432d85730c9a383c61e830505ca28cc4328f2104861abc2168f42801f2f5c2f685e70152126432d85730aee193400786551e4e0c0c63a8e0f187a0c141728a32860715cc4788bd7008a15c42ba87d5085a32941f58b0309b21504653400f807232a402380a918ca446411e82b70b76329409e86dd0dd20c0c14f86df17e603a400743038ae215d426c83eb194e115423981e9172d0ade2dd82a98ca21934357429f8262267a114c5710ae63baa101ce8f184d02be1948ef48107000c2088203045230ac1e784a1018e15c42ba90f307d611542398b850106027c37286ef0de21dfc05784ad05020dc47054229840608a4001429389821392114c4a10ae215d411483eb04ff150410742298322063c64342038942104406380470006178429881c50406083c0bb8189178607bc22490f3008a15c42bb857500d201f4217842d006607fc6098c0f01d22ff409e84d904721b7a107c5ed0ae217842ba847a84072fec10180c7170a020c22f85ea8407038c0e58be083df15c42ba83ea828f17fc3318f00824f15c42df412189b24412082c10509d213ac5f84105993e13bc5fa40ed828e4042071c05101f2038a06bc48709123272001c0ed1846035c0768c2300062f4c00881b9176903b60018bd3031631fa050c6510cb2014402a84fe813b013c7f0409381e23bca008c04f143d00162b985751b91000e001809318e608ec11b8a52800702840498c730276000c5f780eb0022042c14f80048023024c63985710aee0b84107400581d6012464a809318e604ec01c85730aea1bd437d87011e1e1034889841119261024273812106120c4c42d8c488007028464a809318e604ec01c80510552000c37d809d000a2ed402386d90dce004461c82e504fe042c60480e901c62e4c0f48f050a2631fa071c5770aea00fc42c40118142325404e80390552024c639813b000a2ed402386d90dce000c37d8051020a196c2bb85750c9a010c11482e10606042c07480ed006630240478b930d5a07a2002c0030df601440498c73027615c42bb80051872010c5bb8c0901da042c1708202800b000c37d80e318c2028464a809d055201440498c73027600e4172827f02163024002801116ee1b6401f8709172609c40f740e380a2024c639813b1c1e30e4172827f021630240748b7700da0f6470d8126813b024c63980bf01a6031c06680d118c22ed45c98c2301c602346248293016d000e050829f0005001e12182930f2d000e0508c950552024c639813b007219443268f0f009a324c001842708521aba001c03901423254154809318e604ec787804d1926001c00280030e1a1bac3b685730aea101c20484f30902139c64b84f1095e136464c82b70e52027461c8b931c1e06440cd8e18856f011c5da804b18920ac41e48c608553103420e84110e6e325a050c09318e6159461189d70aca308c0498c73055202845da42a9875e289c64540a18aca308c05081ab181108a62b885770405083e17282031871028663f83f9012631cc2b98577075e0ecc6458c610caa312410782810575024e15b8c610142308c067813904520aa401c86a9193608f40498bef0f1a3c3c3c586ab192e143464c86cf89b2143a286c18718fd0fce24083f2812708a404986f700ba31fc0c38c9909b22962050c56501410fe60bc8c22861f0a547d942b79e260282114c229184631fc0508c0901261bdc0c98c990ac20fe464b4229981208a45c980a101261b9c88e86cf1e263182114c9db04510aa6025830f1dea3122114cc2301af06bc60440a1807208a4624804b053e0aa4630822f0142308c09c82b705020a145da911f0a1a02841148c4905523184117804b01ae00e45c986cf135114361548c610452312401c804b053e08bc0508c230272325415b8285176a0a0454a8e9d09021ecc52c42b7992a2a5406b82b70d9e31fc5c985ed0bc22d9c0c1903d181206ac5da40a185523184049829f0dee1b9c0508b9302ee30240c88c9907f21432050c09b0d9e446c0508c091e0a05ec64c46cf8ae2) (q (ReplayFast.packedGroup 6 0x2b920aac003079a17b42f0855908f9015e06580c1001e015c02d80030ae215cc2b28ba5183630940348007077e13b478f83f715ca2d443b383d70f0e141a05fc1270036030406685e70bda2fcc5dc8495017d050e23084d715ad02fe05f81c11eb63032093c01b0182033400185730aea00148b98bf31772329465484eb038230340088bd709b6080a00dc00f170a006c5ca8143172e031c0938b7c82871584046412780362e540078b850ac6000c1e68b810ca219642b98575173213f42759173173a07045c18011113e080a046d0f90009016627584f080372e0400d800f170a158c2778003077e015c02d80bf079a227c5cc85070382072c3c38b8316fa1d9c1f98f5a8037003c5c2801b16fa05d40e28b8280372e0400881c11705003e064801b001e06d45c0400f8192006c007911100d22e740618b7d000e2e240868b950b3a02340278b7700b1023600185710ae6010c4ad857b170d0166064801b035e2e0a00dc0d100b2000c00d83cd0d9a320a02cc059001e01a478982a880b3030c0468127176e000c0078069177e15dc2b886a5174e15ec01f80bf0ae610c402c8ba102862ea42ce895d02aa39ec5d783131515016621881e90006030c0468127176e0efc0078069177e15dc2b886a5174e15ec01f80bf00a2052c03f82431752167402c876304d6115425e405980b601643ce85b883d3023409385e70bda127a0a1c053044e055473d41278186003c046800300d22efc2bb85710d4a2e9c2bd8005084a050c2ac80030ae22ef4743812701c613cc5d18bbb0a36135c5994127836a2e82046c08d021b124c0a1408d801e049c0c28003009e437c32c85ed0a4e038c01f808d1de603a400380690aee15c435286510ae6140c0f4848103de07fc0868bc1178e2f245ea857b0b3a13bc5a841ff836a2fda086c05700b6000c2b884df021a1bd437d87670ec207fc5998b3d0a6e0f7a0ffc003079a30ec1fa8e9a83df06d45fc41e9801e023478d4127811a003c0938f1a828715cc2ba8298824f003c0348127035e304a093c577001e15c4352808d0902124c05f81af000e000c2f7865b0ae62ffc5fe8c0b07ea076c093859d0ede0ddc6038a2d0e2a03bc1cc8748824f0a5405b4069886608a2007c0cf03de06d45f380e3035e3002001c0030b76000c1e7800e809b15c42bb8c410d4a3d9a007c04d00d208cc154800f024e01340348239055202bc77a8325001e438c61b81b317c5049e0938c4117ca06a45ff81b103662ea40408c46824f02bc62080af1c1e3d9a034c04d04560aa42b8857703fe01a2040c0d9061d01a60078f671dea0c941948c9103662fe2026c00302863c8c792800f0ae215d40268ca5195a0344034910f21e60fac5cc818100ee01f422a8c0f22b21bbc3bf84b10c5a0b0c6334069809a049c64f800f0006050c7918ca501a232b479285710aea448c5ec803920ea1ba43bd83eb08aa11cc2558b990902020202fc2410db1013600185710aea3c7400181431e46003c2b8857500be050c0018f231e4a0aa4026812700d204840078141067e0b8c15b820f03d21b6403086e70efe456413f8bd50302302a13fcf2305ca43cc13f818100ee01f4258862d05863002172c48117ae2f0c25884850c5a2e7c7b28bca83d304840078141067e083c030877f03d10ade15b800285c7050c0018f231e4a0aa4026812700d21204090800f028215c42ba80390db20184373877f0102443c0f4c0031e462e5c5ca84b1090a18b45be82f5171502060a1800322b2027c0f4808121e601dc05c8ba3030e2ec2034c121001e050419f80031e4601142b8857521e60fac03484732222083c36c80610dce1dfc2558c9d172e4564606809f03d23a8c5dc84ed16ee2fca107c039007600dc1078b7e8243048405790fa80bf443c888404d800615c42df800f0006050c7918ca901a2050479285710aea328c02682e3173a00dc36c80610dce1dfc87983eb00ee115404f81e90956020402f8bbe85c7000c0a182b78ae215d4887427f97ae06046064127824e000a122c5710ae61722107cb8718da2e32101c5710ae62cac59485b51659024e02880928287000c747814283df033c0648b8a831b05040998bf48287003c0e88566824301340258c4a81af0e440a340a98dce0bfa042c22b0f2e3d9a00dc0d1224d003e001800f0036179c2f6857121e616fc2158df7092a415200dc55d0035003e00d800f000615745de808503de2e7c32886590aca158c5dc8127177623d427c8121176d021674780a88037003c00185710aea2e948bd8e8f185a035c60a82390076013c02285730aee309c20f818d0b7630a400d8c1b1c16080c06980850e1611ac5f080f11de602347778143048a44820a1cc170e0a0b84768408581a61dec2b885751e3a12c200dc5bb0ca21934357818d009e15d42bb8045184e02140668b85011a00cc0788be10b7630a406b8c15000e305c0ed80d9185a107c1278ebd08463094276801a810b035c60a8007182e076c06c818d0b7630a40088c2d184e107c11c803b009e01142bb8575010a2e14046803301e22f8409b88bb06320c4c6108c1d052a1df2042cc1700962fec6168c27083e305411c803b0ae215d404281430db21b9c17183ea828716ec6148143026e30745f08ed105ee307a0c6cc2d184e107c5e2818d170a0334107827f0276) (ReplayFast.packedGroup 6 0x3a5c7b488770546056c2a5894685470e643ec427f811a22547b488771d0a20a2046c01d10a618841ce867b0cca0ff4414407187ae14e415b406d867e3a2a00ec07100da3da413f801d011a199444c82a311660b444bb8d53067e09b2151c06d003a3da41658898811b01c4151806d05a202340368f69003a226445982cb8b4a184c4bb42a380e20234036867104fe0074151867b07163de4459825d088a169416587f10c32118c261896f126e1e644a5426d87160ac47388fa0815b010c022860b0b3102360368f691f7e1f8c3f78757011a09b417280ad02ba2212056c06d1aa60cfc74b801d070a02b43e742e580da3da413f801d058a0b4444283850eed09b6046801d071625543df815a811b02340368f69003a22341c587bf128d02362a5801c80e301b47b4827f003a20241c5882f0cca1efc414406d85ca20bc13682e505ea14c47e487e31cde0074036806b00de01c44148fa1011a202217ac26d05ca0bd4181830f003a201c41485b520de20943f184711cde3e8440443038bfe09fc334801d0c021afc3f587a5007e0114181430f8bfe09fc334801d007e01142d986010d7e1fac3d28303901e11fc250862f10510bfe309863085eb20bc172c2e504da07b417a827f0cd215a400e86b300da01ac0208043008a01bc038808d06b2225433d834106de353426a8df285eb09fc03580410086011403782b1058637b46a584df09b637c42ab8dee85cb21ec136887704fe19a47df87e31cde1fac3d2801d0c2642ac8608fa110ea16cc238885c84db09fc00e8043008a09b4438866f0b2e21ec43b85b3100e199430990c084db0b9440f827f0cda0074036806b0086011403780710cde165c2cc860b0b7a20a44078825105e14e413681ee85cb007417289771d5a0a8e151889885cb010c0228e850fd61ec43d282f50cde166430582e485eb0074036806b00de01c44af8ead05e90b9613f801d0086011430682e50cde165c29c85b305c6234a17ac08d111d0b962f285df003a01ac021804500de0b0c306866f0b2e16f42d982e30a0225ac1be8f6f0d290b8e3098ef8856f3f8c7ac8e7e84ff09fc151c06f00da01ac038808c853f012414f427f84fe007402180451116243c33789170b2e16cc40b82898c263be47768fa084ff09fc7bf891a84ff1f8c737801d111619ec856801d0c26245a0f4c1e90aa224a2136c08d1ef909ae80b82d71e16088434587f2848317e4361420f838233ea0dec37b034d0076490820f10fe19b4020803f12fe1ac4418824112ce15a40f6801d12a614fc0de81a51d8a24ec1bd84c1202e226c340836e837b07b40ac816d116e0b2412e887d0e55007641881ed0c0e19b429a86c50fd63d7c73f88db123a23642d98041007e0074021804500e2150423f8d4f037a12cc26d86270d0616ac6fc85110809090643f88310cda010c022866f0b2e25e42d985bd1c8e25c2107cf69113624844bf8665106225547bc88b683ff21fc167898a837b25e42da8970811b06f4046807f03fe083c12a8dbd048222f42a988d884ab09542a9854f1275095647d855111c5090600b855304073cbc284853f0bda228c76282270736056443188f7059219b429c86050405089e3468671059e18ea107c1bd089a3cbc10781bd011a01fc0ff8227002d083e046807f037a08cc46c8551041e231a119c03f008a09b2113c551089a14fc29589f702b222b41cd8819126e14e4370420f837a11347974203906a0d7a0ffc08d00fe07fc490855311bd07fe046807f037a113449085511e5e240a0dec08d00fe06f42a58ac7124107be2fc86bc83d3152c2a2893a837b254c2a885531252239c4a589531e16250c7b4886f121219b440e81918c0e3dca0a1cee70e4e3fea046c051009e01540a1808d11fe3a6422689570a8a104c49e408d828602320aac053009e17c42f482a68287050c0aa81898aa2154c472415580aa01443468503098a152c2a988ea828701540278e99089a02fc093c05500a2104a05fc5510a9624aa046c05500a215242a78957127a1a3476d405b88460f0202bc391070627c200dc00f0036015c5f0818f17d1015e00d800f00ae06240ca8c1e80af006c05f801b001e196432d8103013a049c32c865b0206015c00d805b018e15840aa405b813a07045d140578036023405f8143031e2ec400d8057011a02fc0a1818f0322031c0aa805b190905560de8c0c80b715dc2b886a5000643e4002806900b62f6c5e3910917ba135c12a405b990203ac02d4143801e049e33f8bfa817f003c0bb8288811b006c00786590cb6027408181770545015e0078057183630a45e280c501a603ac5d28c27021a309402dc4ed017d015e00d86590cb605dc081809d00ae02345dd84ed00b5023627380c7018a3194633800509da318a02dcbad176e023488c405780b6015c0628b9f01d602fc5dd409d807e15dc2ba809c817f016c00184db09e1015e00183cd18ce2f2c5b980eb09e1006e00d80cb018203340078003079a17b42f0857300ae049c05f8561000a15545f08ba5183630946158069000e13bc2308f1f08fa2b9205fc0cd001e02fa093c0bf0ca219642b08ba5021a140a05fc563184d015e328865909fa006c06580c1001e000c09380bf02aa07a402b8be10ab604140a18bf683d3000c2b98c291776319c2ad8069000e0414655903108c2))) (q (ReplayFast.packedGroup 6 0x842049c911080221cc4118607012623b401b803b20521fac38d827d04ba0964516884f02ba15244a044018cca208c3038037007600f401c8e850fd61fa438d87810e5e09f4176825d04b2191c1638a2d109e13944488535202e05b44a043f98f021cbc108864705d909e62ff8f7f1eb209e2056c775015909e601d803d0cc61612049c9690126233c48886290fd21e0404988cf0802250401e80390cca14e427284bf1e59024e2fc8279012628b213cc2790fd60fe46c3427987f21c6c7af84430bf200f4001803b0b0a256430582f5109e208c01b803b04f110062fc8037007a14dc21e84670eea1fac35f83f98cca2442049c0370076208c12e827d0e361fac81489108033006404943f780322aea188c01906210fd600c8e308213006408442db80320b6a1f9c0190da50fc600c859487bf006433e43d980321b2a131c01904c50f4e00c8eca8643006419043d180323f2a1e7c0190f290f2600c84ba878f006475043c180323aea1dfc0191bd50e7600c8434872f00641e94395803243621c0c0190fc10dc600c87b886df0064263436380323e5a1b0c0191f3d0d3600c8f9a866f00647c4432b80323d4a194c0190fa90c6600c8e68861f0064225430d80323bca019c019006501fe00c807e811b0c340468e2d08ba389a046c46101190c366718cdf08b63372182c45d198d0c0e00c8e89056d0c063028a4c816b181c05a42338bee08ca17ac6bb13610916219824485cf17a41e342e58cca173a166c6711d51042e098810a806b113c01a426b874209aa100c22d04010b2e338834c857b19c454242b78ce20caa13fc671212d09a6338830084ab0e5c1b042338c2237ea101c667087507fe2fe90a482e30fc435a410b81d6042a021c45d008503f619e833701fa3d3a04bc01902e217a4226809683d306ac68341c9836e07246bf416f99a637a422e8de6820f330c22f8daa81ef12cc7ab849708de41e205ac25d06c61afa038c671060901b60018b9108ba323202fc03700bd011634386ae808703248ac403f84ba03da01ac269016a026200ec6650a6a3e9c18e4019820e01c401f867100320074021804510ae22dc1c08831055601b44b3859712f216cc30b803521821f1431e868880db006400e8857020e22dc1c08071007e0b840b7806d03fd05be0388107003222dc00e88571cee226a083cf79007d02b63f586c280e300644bf406f956641ba035c4891c51010633387ac807f00644bc897f003a215c01f906f0fd61e9415285b30086011402089670cde165a020c019003a215c4bf906f0fd61c6c73c8830807f006400b88688033006403840358086011416685970bea3cfa00cc01912ee00d400e806b00de0b0415780ad123601140208d55007e356426b8d5b0ab2355c22e854111a902b600c8977006a0abc00e806b00de0b0400c8045123600fc05684db09b2389c29f8f6c815b011471284df1c5e15042ac88d508ba38aa01fc03f0086011435385570d3a157c2cb847f12c623541eb8e27011b117c7114071803225dc01a801d00d6010401f804500de0b041578cbb19ba246c26d84df19c2155c67140358032007442a4019803a02343098071015a07a400c88431ed220dc00e88051d0a1fac3d2871b1ebe1ff4035806f057a17e4020803f006a010c15890c1061a080c2d9825f04b605bc42581ed1cfe33546a583d122ca041c200416f808601140b7401984fe01c4022803f011a17e43098233055a02b412a85310f5a1fac3d286330942421400e806b0032154c05b854b0786239a13fc233011a184c03880ad0a7a095601f80451a3e11fa119c0710a96207412a88190a9a08cc408425580e2152c6de881c8407007402180450c623e3c2d9816f109507a603880ad011a07a412a8809055e080a056c6610cca198c056890e84ab02340f482ad04b201c42fc8613007e0114101838f1f7e0c341fe8f010fd6128433a8893210a3a42101c071011a17e4309803f008a3c0c1ce87f90b161e9429890590c6507a60468613003a210c41c88050cca19ec6344071856e0e3c13f808d03d201c41688d53067e080c332888b04da205a101c08d0c26142c2b7880880e3080c0f4808d05ca199c03885390f7e222a038c1e904060b94333808d0bf2010c35e858b1126222c7f28070840707a404688c3110e19943df41e9811a3da40f4886104061fd47748eff0cf2234446385530a9622f444e88ca84070234368906e83d33da404681e90fea1b44314906f10d107a615b808d1dd23bfc31b86790406240c499853903d217e400e806b003202dc12a862509ee1284526420384fe152c2a982031226242446f857305cd080e101894311ce400c2d985bd0c0224fa101c4c504063cb4477420384fe15cc1738202856f09fc04685f9003a20f442186650c5214e43f18e6f07221af477488510cf215cc422854b0aa6211c173883e84ff0074165883d108620ec31487e31cde0adc41b8f77003a210c31487e31d2e09fa151c5f905450b96046885d10d219943e542cb811a17e415182cb1f020e3c04688a90c521f8c73787eb0f4a19942fc86bd1dd228b433c88ad055e0a9429185b32006228a165c08d0bf22284151c39905450ade00e808d10760e547b48838854709843a0408d811a245a038c88f101201c442e427f8fb62012046c08d003a214c44a827f0fc6) (q (ReplayFast.packedGroup 6 0x39447778202880f06d46d441118222101a225c1b31b2911160d78444889306e467c41c99a0607246d14445836a35ca204c0cf081103160628408887706bc6b7411183720442062c0d3018910d62bb865e8863370c3168dd6885f1c240f94111836a33f201cc03902210e4e1c989e4885b19c41aa86ae8187030c06480d119bd030e66480cd1b9503060618d1501823322211c4231a35109e70383af1c39108e0e48dde882316040dc81b519e9102635186a11a51101e68a81cb1af1030e06480c3196910160eb81d900fd100615882af1309050609c8140818b031468d43f780a60fda138c27104050fe606280cb19650fde1cb803303be3aaa0a0c13d02623602099c133028234fa1f9c1af1785054e0a9812887cf19bc2c842558bc217b423c411f847e047a107c1af0027004c0e2820e8027342c0e58d6c80173d4426d800b002609521bfc45f08ba34e21aec25d0c0e36fc1ae400188b6105c06684ab0ef61de43af86e7000245421b2c027016d046608c8f85035206c468943199bca118466842fb8cf619dc33c8a7a85df0bbc65e80cb1aad0bbe06680d319750bb61768cbd01a232e2176c0cd0192351a172c4b7096a01fa130c77113e1080e4ea82ef0406266c17689d484af199c271420393a6274434b89d5040626f433c861305f63172101c9d304ae1fd4368874304060df434b90070d861f7c4e285311ec5095e4ea820306fa15444de854b0aa627144d7889d06c9080e410820313360b9416b8221138a152c4ea42218a7e05b418c83768407274c4db866506fe0b944ea83850d821f8c7378eff139e080c37182211312188413086c8840727541c289d306fe26dc33286c10fc639bc77f89cf1d2e1fac3d282e5131a0b241018d7b06ba262436382570ba239ac4e8437f93a60dfc4e28535136d0dfe29889d306fe269c29c89b686ff275431a855113790d9677f89ce85cb27444ca89d313aa19ec1c58ee90fea1b44837898d06ca266c1bf8fdb138a056417289b686cb0bec4a843218f5e1b0a084c45102110bee33289b685df152c4e242ed8aa214244de42eb80e60d620f3c1e7067e09a2153c61304ba0ac41c2913f0236413c3e187068123189c13383a10442405c135901b01220a9a129c24d04a601c216eca1715061b5451642c58c32184c510427f8d1a1a2c74042798bf61e9438387b684ab459422e876482ab014c0ef83c0812f099c80b83a102aa025a124c5710cde197a092c24904d1046e12e8613056218243e8405b80b644ec16e84f8821f10f46ed85371db102b634586250fce2b342019003043e091c056836f089e3f1c24f843301b6145403f40ada0062b34123821f08061a2c31287e707e613e41f3812502960c3c1fb849e812717e436187eb0fc61fbc3928e970eae095201dc69108450026175811b0012245420388268013024c1b285f90c2202b401d80390012199c83782790fd61fa448687b10f4a1cbc33782ef05da1024821833f058a190c4538889021e16cc0fd85a11082081c1d09040821f011428889010a86247a05ac03700760ac413a400986ca230440085f90c2200dc01d88670ce20fe417d82b1121a09d430587190e361c743f587cd0d863be431985310b6612847da84490642044c05a88a706f2059413f80090652068205ace970bf21ac412e80b50a3a043a1fcc81506cb199429a84010f0a1eb2181c8830acd0a4e125835883230e1477387f50e861b44360863d1a89046e1758093023606444838801123e19dc30c89150bf20a4c333886707e2229c361838508c90a4e1c881ee83230bac08d8365032109f625183008323199401e803903223fec3f4878104220a4c13e849d002d0646332803d00720c0c149878103210c0e3328ffb0fd21e0410884bf07f2200c493886d0d0a0de418143f98a1214b443543658cca064401d803907f109f645788ab0a7e144420a8dbd22d610120c8c7e91ff5046e049811b120e199400b81911035046e049811b08220d94213842d085e00dc01d860704ba3efc62c827c885f205429c880c884f19dc30c8385084e31741fe86051019109e77f87f50e8610ba1b2c427070a3bfc3fa87430da20d943ef442f8c7a19941ae825d102910b6332891e884f005c48f4411914e19942088f7311691046303880a823705b408d88010a723bec3ff411b87e205b408d853908223bec42f441182da104477d880c8823199401b803b0072181c81487eb0fd21c6c397827504fa0bb417785d70c860eb41fe8016823700dc01d881510ce199c742811b0fd22104397901720862222203c6650a6a10043c28fa4880b00f42028e48815b181429b80ad08210bae04982eb12310bee17d879f21550bee2fb840685d70bac4b08669007600f441686030b0a1e6c3e390ab12e90bae21689350d0a25f401e80030cde0bec44b84270fee1fd4397874305d621e44168f6b11620b4431d842e85f710b449a897d007a000c17d8227085d0bee337897d007a000c43c882d05f622c439d842f8a962522216c55112f9109e4be838b1dfd0bae01d803906820b1c33682ea884703d40a744158d0a42da208c037007a10f429b8466881300ec01c8754880f00ec01e85b50b050bee12e82c9006e00ec01c8753070a1d1c3a2871b0e5e09f4176863705f5024e049896c880b00dc01e803919e606546b544018986) (ReplayFast.packedGroup 6 0x196c1548e0900e20dec184819f05da003c154813d000600f41bc86d521ee399c1179051044a012c00681ab06ca04a4273804387aa010c61441ab85da0894025800f027a111414240c580a60aa473290dd0ca219341388183018a216c0d5820085db000c20b8419194908062f385ef1e8e066e0cd80ee8357216c0c18003079a17b42f08b670bce17bc32d8377207a39d2062c18300060f342f685e116ce3b84154813d0cb615c406281ab0b4e01c41bd41ab8bce17bc32d904104020ea2062c18300060f342f685e116ce00f41bc901721ee40f40538e67045e0314628802707f204a427383d5185206ac5dd405380a6159a032c3790622019c0328358841b194432d831106d63e1a100d03d0541061e077818703370e94282858a830f060c79b408586f6060c2f7865b06ee40f419383f880a7000c1e686a9222604f4077803d030e066c0428e0f001e014c7b38225009608042cc8c290b263b3a100c34f0855014e328865700a6001c0578360827b448c88b400f8006003c1768c29184e030e0058b84801b012c001803d0db21b6c3738715041a08040068c3d22ca2e1a042c19b030e000c1e69113007a15cc2bb80c3010a43546208225009616646148bc50b2604f22ccc5730aee4354112804b224611162a88042844b000c5c48c4f189a002c5e44043800600f436c83d50dce32946078043173102160cd80c3030e000c1e69113007a17bc32d85710ae615dc1a790e3089e0dec89186d506ee021411283270626109c22285531eb916560018cab194e2f6c0058b9a827b04f4767459380060f34786458b8006323c5e89107180d15f61268268845f08bc2be4585985630440d48bf68afb30c4629454d9d3e28a21b6cf6706260db223acc29026e2f821b6c01b00060f34889803d06da3294815857c8627012c0248be4852b41541fc422f846a08bc61742878bc217b400183cd08ea15c460e8be11ca205bc1898c1685070a0c2a64285852a306a141c283050d05066ff8e0d050a34aa099c1330281160e0018bdb1822441c655446d85d612f2138c64b04e21e8a0a0c14108da04dc69d4581890e120c693457d85fa0a3c20c8e5e88f311e43eb42438e2e090c0f2457b871619ec7a48a3688f3170423c4569802e28fa143c2871a4514161c285048a9b434469242eb80ea0baa277c13d1a7913a627484ef1b3d148e2918b4a8a8f15342a385431619153658a854d169515865f585430a8e27ea2adc2ab138114f600b8b3a894f0e3c2538ed51ec114b60ac810e8a4726ec5208ead14ed14763db8a1104b226fa1c3c3870c3a164a0eec62703b9145600b8ae08a27005c583450d854e26aa285c2cf00e1085e10b85c30fad141e0a4908c8a0b0e3c3b844eb9c9a13ac6cd45038c4e08742d845018cca198c55844ff8c4a1f5a15cc2670571031e063836c85e30bc472941c38386383224ac4f31b6607346b6446d826605046a4442b9cc20aec1bd90171f5d0fa68178f1304e3094435741c3963237d41388ce8835b06b40e18de0860f10ac7e141c3835a36dc0e18d1c825b01440a48337025905ce1f481731f8509be24a846d092d00ae137802b060d13ce0e081c71af90cbe07d832f025d0eb66ec83ad1ba106de349869f029245720d6c1ad1b8206ac69a41ad835a06dc68843ed9ac6350c26b84d91abd0fae1f683eb00fa44d218bc3171cad13c634d868f0cbd0b9e34182e689db199451f40878112021c3db439385b20cea130c39304c11396070846a89ab19943318667147907d60fa8268899f179415044c793660a9c59644c387062972260c5b3218112ee2fc86130ed112c630c84af8c0e1da21aec7430da20d72249c35709250b7e0b882df1ba9106e001846108b62e5a207c0030836103c65144a395da0f5c5ad449386aa01fa189c31314c511462fc8ef1048111262518622841f36cc0e28d188027083c00981b508910f6632483d882e7182c0b943c7892618b422840fd8cba03f2148c53f078d090e1218290841f056410742a78bf60a9a09cc38f1a5904ce09c8132882b144420a44ad8c2e3a421e8c03d0af903261d083d080bf032402f43c78d720f1a225c44b1c6912ae31181bb036a369a251c1b50372341a24ec16d06f5126603f839704a5015e1c68056886b3ba477682fe863315d42b985ed0bce2ae20b7c16f086a0c62249cdb11b7618b46da44318862374a242c2af0562261a23dc45b08be333c67383af19dd11be23781af036a35d2237cdb90382360a231c46f1a410516231814485e3392c22e8cec819f17e41788d868183033c0604407880e1ea221ac45f08b6333a204c3c5099d0d86326865b0cb20d821fcc67f17bd0a567728ba4819f033c1fc40c58812031205dc295017507a682a819e823310d408c81e91f0911e62e1807e88e7117c65f446f837206d4684446b811e029a233c5dd0e4509562dd843a832f10ec0cb825480d701ac694443b8bc217b423a43ad875a37120a2cd85038236ea078c0f102890a4614882c0886b04646ba402f9d6600ba16fc2df02e20ec471b4427888a118c3168407836a10ea0fed0bf084e0ecc1d88e3483c717e485c906e819707f40f184348187030c06541b1836606c469940d38376101a061c0cf0185032e06180d301963342232cdc7039a35e2017c02b005d118e0d781b51aed11460e08d7e889f)))) (q (q (ReplayFast.packedGroup 6 0xf60a28013203e101c21383c6806b005c598400d801a12540da8d70804f06ec24a401b8036071c0dd81cf1a15006e10781af0372343200cc5531dfe154458540158c42129a008c65d07b100163298004801b06bc279400b8ca603f2003c627042d001626680c8800700142b1800701420154028800500060f342ae8565087604140214007800e15940024007800a158c006800705520014008800b02ee030a008c5710aee05d46b3806c801b001c00683f50022093c53680048023000c1e6843b01de00446438c5708360134158854b134900460028177207a30140e28bb0801b15740024007800e158c0024007800a1594002818b000a064c0038003079a10ec17685710ae61654077841b001a2b6456d80d715bd00360068002800f063c002c005002200540038003079a155c2af843b0032383c32d8269029e009c0798c190345006600183cd08760f3a00ac005000e1aac70c4007800a1444353801b0abe1aac00a81951c1e00d40bf80ef06320064003870f1cf60a1c1c881af0176301a00cc5ed0bde026400c83f8802b00d400280150abe095200ac01b000a157c35580350ae615d42888aa51c1e17b432c851901de149c18c803d033e005420d804b0086150c466404b863203bc32d80710622451473d855307220e9c2a640158006329c6508b9b08ba154400a403d9c1e196c038818318320aec1bd8027202e04ac01e401b800a157c00d8035000a012c0bf8f190a221aac77080ef063206bc7058546809b2b7445c8af8809700142af86a70d5600d42b985750a222a940018c6b0096309c5e28c1d1836382c6128dcf02760f42025c0050d561a9c63c803518d6000c1e6855f087615c42b9820b09be012c20d8add15b216d456d404b800a1aac0c181af1dc100f614a819e806b155c002401b8d4e0012008c6ab0009003626b84df17b1001632d800d006a0014154824500f20934008879302fe09a2008c0050552003412280670ab200d432d82530622004407181bc802300d400282a9001a09140338559062217b432c852701de091c87c90510035001600686510c9a0fa4002814d006a1e4c1a78ee3002231b40bf8003079a15c40be86a90bba113a002c5ed0cb2012c2938035000a069c029837b06ae0d3c77180ef21f2006e1d3839101890016354800d009604f401a8003007a194432c86570ae215cc2bb864d01c6006c87c80050242103c08280650496032c87182e121aa013436c82fd0dee2f640858bf480cb00d4071800d21f200142078183011d014e1068064809715640064043800615c4464890507ae24c201ac00d00060f3432885ed0cb217bc32d85e10aee15d4021804b055209142ac843300ce01d4123824d01de01b40ca847d097a01a4089828d00660d3401a810d075213e482080f100a501a632c85ed0a5e091412380690ae615d476890f920a216148b981051dc2146c291406d8cb609a4036404b801a1564021806f03460bdc76890f9000a0414354840f0242012c00d86590bda14bc0778003007a0dec042822b06a20bf4291846f0a36303a042c00d0ab2010c03781a305ee3b440a68117004e1e8451182e5202e02f41fc406f801a010c78985ef0cb606541ba80ef0bce15cc2bb806d069e044c86a809d054214141d28bb303723082036ced1180a07045f44043801a179c2f7865b00860aa412285590b6601a4129824701de160c0cf806d0966415414e82a10cb217b42978ee10ac2154c2a38f350a3601bc517406d801a010c2ac81a10b0619642f6852f01de0aa4122865b04a601a42d980030bde15c42b98ee10a3601b41f7837b06ee0df42cf84a3166901b6006865100860aa403486590bda14bc77080ef09f22d840d785928087003403685730aee010c1a790d506aa0d5c00686510bce17bc326828d04e2066c7c882a1079240f2021c00d008601b62ac819e8087003432885e70bde19340708559034209c40218055000a043421290f9066e02bc15081868087196432d800d0ab206840218103004e194427c80e100da12e4096406d801a018e07080a6808717b40068003079a179c2bb8575013a127c02180a3006601441fc404381c212f40428f28801b010c154800d16223862021c063008606042b34043801a018c63680e90bde196c2b9857706ea1aa40c2834f022643546f1804b1ece03bc32886590ae615d400d84fd0626010c082805508160c342408035074e0db4282806c830b3b4460f8c0503522fa2074c06300060f340cb817d01d20d3c089809d1bc60fe2074ced1207a0fe2031c00d00c6002a062c003079a11a45b0400b85da000c6428c83171e002c5e74063831a000c1e6800d030a10ec031408f8036000c1e68c89179e30d45f483ed04720a7a031c08f08d6018c07480c4831b003406140c5800632147a88bce8187000c6428bcf220e3012029c0ef074e0e446108c0703522fb2021c2ed000600f4021400d801a06642b3404b831a11d2007c4d518a9003632d8053055243947048071001a0c441bd400d818a030c02982a91c120bb4007813d01de003442d822500960804176844481870bb40018c29184e030c5e2400d85523824176800f21ca399486e813d00060f3432d85730aee0c240d5822904a20b04894842905020d3488580e9001a089432a83f31ea206b2006c00d040308c41168c328357) (q (ReplayFast.packedGroup 6 0x1f743fc833f029d023e04e8166803f007c0474197803e065a07dc01f01f5010600f80408127007c04941f5803e11e2008c01f002107c600f849883df007c20241e7803e08820edc01f05c9020e00f80828213007c08441c9803e0ad206bc01f01ad06f600f83f0836f007c1ef41b1803e098a0d6c01f07a5001600f80048357007c1e44189803e0a420a9c01f078104b600f83be824f007c1ca40bf803e0e0203fc01f066d015600f832a80a3007c1944033803e00ca027c01f00fd00960da8d188047018c0cf401f804a013c011801f00a2157c0a940238a62007c2598055004602fc29c89051d0e242a05fc1ab024e04b202ac5311272235c7438533129d01460c481aa809f15440d54025809e014401284490a7e01440d58055035a13ec05f41ad80a2013c2248555003d00962b2801e804714dc29a88c4804344fc3e182e2803f007c2a981aa803f013c02a84970042007c011802511fe23e40d688eb0ed6013c02a849711c2013c02a84970362239433c86650c2617e462e88a50fca204c1be83fc836314fc027805102a636f42b188bf11c214e422441ad809e015424b88ff00a2150c20988e48357005c49241a98c3e12ba0d1c4c50d721a14124419b8aa633c20ccc55b1425023e3388397011d065e0148397092607d20cac423036207220c8c23b047e18c20c6ce830289053e38d814e828b184c1c281451df102ae821872f015503e607c8a7c8317096415684ac823304641b5858e80db01b459d41879476047453841859b3a11cc6d041818c0e3efc62c827682a701447c5414f930609a20a2c2a70c2617f412e811b05621f3c0ff83b50c660ee411b841f027e017a09ec55102772b9c574812d8a962b8c29f812d15360e6c2a98acf0e962b5c57989a2825b154c567854b0be62b8a08ec39f0cf61ac433382c7068204b409d8fbf1efe1afc36085cb0b9a3b9c2bd87f70ff6047439787350fa61d5c82182e9063e3a4c11a81db03e2134c37e875882770e7c33d87e90fde1cd43ab900f036a3a4a096c3410cce44f41da85cb21661d4207dc0410acd021609780fb010904ae3f787570fd61c6c13b81e70769043683e810c8243048466d83b31999048666b8ce50762332a089cfbf05623c1a086c50504c1041627b84970c4a2a92049c557008101e603c8b4b0a962d5a03cc5510a8a2daa013c6050bfe2bd2006c027001901a6111807900d102166f190bb1d6d01e62a5822280cf0e6435b863f1dd1010629f85410082019c5b48af116da1564032809300f22da404287fb0eae1fe43d283910bf61b5450c8105155607ec58b85b3021a2d942da8b5f0cde43b4022409396da2bc403c8b6d010a1fe43d28553162e024c2d9811320062d7c2da8b6482272a1c3428b6d0226292c75689ca82270de47f780c3030205a41b781f91dad024e17189ca810b0e4477f85511f42154c5b28b4d150e043458b4079958a0a9c4e54067808214fc2a085310226019c5778b370c0a19941c885510aa61af45a58b1516c6400c2d985bd0c022d72033c5590226010429f85410a6202141c88613025a1eb43f18e6f00f204ec2a885530242019c07284710b66024c0868ad10c022c4a049cae30c022d1a033c067021a2adc0498a0e8243184c09681ef145a12bc4e340858a6204ac1c880850fea1b443d68665024102162a886870daa0d6c2988ee91dfe154c32086370f5a1fac3f487a50f0204f41088085028a043456888e913fa0c0415284a90b660c2c517858d047e0d2414782d5091d05160348a0f0c4a35444dd40858a621eb43f4878104221fbc3ab87eb0f4a0c2416e8aed128a2d2418082a5095216cc1858a470b1a021411f8349051e19bc25184e0827b2c9c59a810d160104ae03c87f50da21eb4332812a80f33e842a8855300f229c45308a7714ce400c2d985bd0c022a0209dc613025a15445578391164e024c2a981ef14122c047858b34825b18dc3328191155d04ae5388fa10fea1b44090c7c91369044e020853f0a7901062a58e3b008215042988017024104363128fc7216a100c6c984c9061d010671d80170a82145470086bb0a62010436a82d7141a3364157810d0cce28fc18585b308a10436157838d0d0e1eb413e90470fd6144c2d987a5061615142b480350b1a400c19f8b41053608cc1248b3e8083150428a85310516151401a868500820de47f7810d030205a43318ed7022607e459f4041871215a402081b520e104361bc810c82432b8430283211569044e342836f018501061c48a3f0082199c83887e9035e1cd40878641201d043633882d101860dc425f852c821713a4275410594320abc5b440698aa601a204ac0950025040e06d8f5a8007000c2834101800606da07ec00309e103d600190cc81e7000c8ae40f18006054a01dc003007503be00182f481d3000c11340e38006123206bc00305b5032e001863a8193000c50d40c5800623f2061c003056d02ee0018100815f000c17940a3800613d2050c0032161027600180f48133000c766408f8006197a042c38f055e0a941da85b3067e2a2203cca8307223bfa037cb3301ae2cd2036cfd9156901063d6804109d9017620e850f0f120172032c06516b215145b640698aa22c22033caa3012627f2032c54b1101014e39881b9036a3412026c4711459012e2f48453073a16b2021c44d0dd9) (ReplayFast.packedGroup 6 0x2b240968f3881230a0415d838f001e0ac470683a9001e04b409c81d105020aec15881b900d20ccc692861b02cd013600782b1009a0aec50e80930976050c70b812d142a14d4505404d801e022c2388091010605143f18e6f0c26013433b8ac0828b14047df40918c2612bc1c2825d227e414c4b28b6f1dfe1c643e1818c81072b240458a1c801f003c041837b0aa62c6c2f98f38810702440418fa10ff61d5c3fa87430ff21e9438d800f06f225940a28ac881230b3c338800f0a962d7c123855116a5003e04882b10bfa184c00782e1010e061c06790c10302107c11c83910ade3c0408985b9027e1ed439f834a830f024400782e10722033631c8637010e0ac42fe86130d663b9c21a87f90ff61c6c3d287b70eae1f440ff84d10112115c1da83b9019a08e40c34087856217f430986b3051209b47d0867b07160d143fc87f718aa1c6c3d287350c7218f405a87d109a20c8c0668279010e047e08f907a801f0ac4309839104c6003c33080cf07fa044c250867903a2059c134400f872217f43098263067e07b41348679001d07b630981ed09aa1302134c091056217f43098a43125a24bc837866706920d1c3f580cf21823dcc38d827b091d098e1c884d50add082e36c842f04e9024612c825d0bfa184c1c8809102862b242808f730f7e43045168981026502461c88259056217f43098379012228744ee8849109a044c06790c10ade3dcc0e981d5041502461c882b10bfa184c1318ee7086a1fec2d98757076a0cfc04880830682294462a866103da154452140918c260e441318ee70ff21e942fe82b10ff61d5c1da8191077207540e9843509a2107c38d80b50fea1b443d88309202e02440b682690b461b6c39e834b20de3ce2134cb6f20de293a131c67b0cee04cc80b809102da152c5ad426185920e6c1af4255898e2ab2129cec501fe091a034c5510a9601a20f9c1f304e9025e00280970a4d013602681428297052c19d41b78a92152c289419b83362c5c2a58b2480d7160403540e981d203e207fc65d05b203fc0db42519bba06e469740f9816214fc6de8e871d8a03e476e83031dc5093e77f855316c602b458a42478d1a032a122c5370641090e30a84d082830a0c0a0423b8a9e28e211ac88301f506ce2188235089618b471c81b31b2d08d66c481b31c0908ce1d68e330762380a118c6830b5d07d60bd802e83bb37f48b540338b8201ec03b862703ba07d41fd821d006503ce07480f2845f114c0194133951a2a44041ca8f0106152c54040838c26020c10184af14b5020e2f9850914d229e410180830c3e25ea041c66514e501f603e807504a6013c041857c82230b4409280d9203e0ae4761403982661044231811100a608f42108038845b0d5c08a82bc824b093c09240a1800a0282115c15300520994322821b0bd23abc005859a800f001c5524229890e120c698422785b21b5a0adc5df099d02ae29e8017015503ae29c853700dd01e60ad807880b303ac02c414d829a1e4a112c13b0a9e2b52111c43703dd03be079808480d301940378069169e03bc09d80790722089433b8b490cf629dc33a85fb0c521fac11186250976062c55b826b141d089677487f50da218a403740ef969e0e44034809301ee2d3c03c84b30886089431283ff01de36441e1422587de2d24740859f1e2216d43058b4681df01a45a780790c26089407780910c1629dc1118065168e19ec33183fc844b01e455b8b4f044612ec5a642238446152c2a889ba844727342a289c2844319ec2e940a58c1602920cbc031032d06662428198804f17e401340df81be090a01dc69d007505a60b48032842f32dc0e58cc0842307340e78cfe82e70f140b9420f83c2359a106c27f0eb5082e11f848e840310bc39c41fb9b32072c69541c583f607140e08d0083f734340e58d70815702ac59f41ed8d0a38820c3c13f09b902ae5a280ab156a28fc2ff82c90cd6057c7e740ab947e061c53a8b45137207b433580aa830f2d144dc8b43030e16d45a0809118b628320c3cb45144a26e2077c44301dd02962a081ab19ee0acc1f180a5009d050e4f881430aa6279a0a1c9f1028615444f5414393d227c402b8187113a28b430c86770285061e4f8854b13d9050e7438531028627ba079c2cf0ce21c3c079832d1d6d052e10d83a882572b7c56e8ae10c2617e40a58a99025628ac83786670fd61f8c3d28e6f146e297c0c389f304ce0e847358f7315b5061e56e812b145641bc3f787570fc639bc3f587a50bf22b84157838f05a6161c1dc84a10cf2074409d81678a2203ea095cae102962a640de812b15c1053e1bc8458802b19e400a40218c2600820a5cadd09762682095c54b00df2ce459b806f155e26d425d8b3a80df2ce40a58a09136a2cdc156860704b2059c59d838f00de28ec168812b1b0e18dc0a7858680df3ab403741678296282459d862106f22ce451d89b5055644f4037c06f14e1052e59d81670116052c59c4167936a2ce41bc8a3b0cce059c3038091166a3dcc59d416796720de40c38b3a81cb199c3028c5480df199c4da86071ee62cd40378b330cde0e4407285bd14122d84288804506162cdc19f858d147501be2bc806f0aa6154458080ad164d052e0c3867114e226d45b0814b067e1a142888b370d5e16cc144414b84da2cda030c74d00c103c60a580f0829f))) (q (q (ReplayFast.packedGroup 6 0xdac1b3809f01ea0064009853f0009006602c856d00121a7c34986b900ee0d9c06580f506d60da435481510326054c295874b000a010c2f185e901420c9456581e50fae08147318591060e00647e8806b0a250016295874b08a602f405c800505d501de3f2805986f60022028c74b00ae02f40e2404f809e014472c84d91ac9014626d84d71ad1013e18b8e5c80870a4c8b081e480131a7c34986b9011e024c00481a5034203742958ed308a6029a004c093001204b435c869f008601dc7948253020206b43b983a900ae3ecc0fd4043801204b434f86a9008607d40bb81d900a206fc03f8597009a0e9c0e14043829a024c0d38093001204b435c86930d3e1aac354817d008603d406584cb020206fc07d83ed01c201fc02683a71c8239146ae8d9908420162021c0930d56197479680ff1e6611b407d400984961fb405480930d261ae434f80bb049604b435586a901ea032c26585250df204040aa80c5019a0d4c3f983a908e20024027840d010e1094106840b01f60fb40218177010237f409582f1030a023411e804901a23b3c02c82ee81a3393c72a845f19d5021e355824b012602a435c80f50d261a7c05d86f90d5204b406584cb020205540668353009e01dc0938525021600d4068856504de0814052808681a31aac125809301521ae407a86930d3e02ec37c86a9025a032c265810102aa03341a980fb034e06ac272404f809e07bc19a80fa819b3ca402683a7062a39047218d5d09b20342054c0930d261aa476285290a561d2c769865d099a02a42f185e908a61be40ef85ad1cc603341f38fc300ee3ad2066c24b025a1ae434986ab07d60fb4066810101a3042c19e8035165e28e4556825714dd03361be87c1021600d45978b29028e2caa062c0c51b3e04c46b040c5826e13ba05ac6990e1e3ffa054c3cb099a08ba04bc2d90b6d025668081b91afa07142b285630aba368c6d281771b4e340410b845f07ba02a43bc403b823212aa013c997004e264407c854b1325009e2a88996803314fc75981ad00ce1ae400c869101e2145c2b186ab0abe0f94013803b07520e9c029c21b072500ee1c8800d007611240ca82510aa2116c09d403ba0aa3d940fe82df0aa211ec09d40278ac614fc35c81bd02da00ec0f48012803306b401680290a7e019c1c880b500a6076431580c5010e14ac29481c50be217a432e80190756009c04a81e4804f075c10391610426087414d81ef05f616cc2e28dcd161e009c26a8c550916187c58e401980ce06b429f802d016a014c0ec80290c5603140438391038a14ac2f885e90a52197432980cd0872074435980970032081c10a821f064a07bc162829b0b8a16cc6e68b0f004e135462a86bf0c7e19e428e87ea80330e4419d82e7067e0edc3a78e6f003103361d383a904360cec15083510585021e014862b1d660e440b6817903f60e9c1d48e110816042c09d8553010e2c32062c1ad0052014c31581d900ce00b405a853f072206f4062817902ea40241d381fa818b14ac0e285f10bd20e9c1d487730436025623b82a080a7019c0d6802d016a14fc07d80c5037a014c04a852a80a7040c224805308ce05fc20884d90256154412a40c581f606b4014853f00c600b44418117034e12740cf40b58252430c11a40678aa61ae426280f91b7a03a42848f2d0a7e3b1407f8f2f08720564129866100ce06b40168eb30d1a0e4412480b1004e048c35f8f010fc63a5c05a826115fa28c205aca2d0d36012a033c68d07222aa451a8ad3160a09843a38edf1ebe1fec1248b21163623740338eff07ae15fc5028981163d027e1938149019102461d68233075e0ecc706400f801e080a043c50d1541020e2908108809b0e241c884c2802b08a469984891cb5003e2fe800f009a0a9c04380911592020c1c782590126027c1718a450b662c6c00a8b6f0ad610f422c8b5e802b13fc8018207002a2d4a04fc00f010e013415380911592020c12c838f0bfa184c35987c50f8639bc774863f025a1eec21e8b5e81230e440438309009a0ac430980910c6e19dc33c8d87019e4304089856f0fd6128425481d1027e08fc38d8167016a24bc2474091856217f430980e51dce31543fc87f50ff6033438d87a50da21d5c12d84d104820ed41dc845f032204fc1a5820104e9021e02682b10bfa184c0998ead1f4219ec1c587f90fee1fd421a871b0f4a1cd436884d1083e12a404887bf010e090405a826d0c7a096c22f834506860c8c1054091809a04cc7d087f90f4a29142fe82b10cf60e2c21a85b30fea1e443928ead08aa1834153800f1592294458d82d1012228741338373018a05645af8297167902463de8387040e13fc5b7404d856217f4309804d02663e8433d838b0ff210d439287a50b661344250809f15ee02443de8387040e2dbc04982310d06062c2df8732813f17f4158867b071610d43098fa10ff21e94268841f0ff61d5c3fb87350e363ab43df8087016a09b41dc863d04be096c1a2834301a20c8c36c86e70e12027c0f94091809a04cc7d087f50e863dac7568ac9143a29440ae8f38809b003c15885fd0c26013401080910106430431b83910869024615885fd009a0bfc3e18e6f0042003c1c780910b0e3bfc564867916de04b45a980ad0335013600782b10b660134140838f057604e41ad9026827316cc026800f0122) (ReplayFast.packedGroup 6 0x36f403c80d71d8a068c28881750cc2056402d88dd07da019c0548a3f1c760e0c7de4003801204b40038001035a00a431580c1074e0ea4343800300a500260038001035a00a4315802d0a7e05e40c78efb204214a429590c30bc6159400180092276007c00a81cb038232c41bf8d0e8013076400c81ef00aa171414d4007800e02c400380f9024606b4016853f012a3acc79784c500021ae40b380fd082a012c14c40078002002c0d68029000e02f400980c50011002e0d680290a7e001c000801b017201d406d856700f21a9c005803d0019002e00381ad0a7e006c00080290172036c2b3800b00061a440298eb300ea008c35380791e3641540b6802b074e0242015c47f1fa601340d980b7003e11ec0b840239c3e02945d5401f810204ea00dc01b000e004c0b6837b08cd006e003801302da002400d834f074d006e003801302da00240d683a70ee61a1c04b400b800206b401480730172002c28c800302ad002e009817f08cd001e38780070a7e06b401690570ace002c1d481ad005214fc0b6856d0045002e00081ad005200b40948073017214fc82b807b0ace001c09783310d321dcc00d808f001601dc295401b835a0994016812f000e0004014812900e602e429f90570e1e159c198832f0d3202140d381eb07da037c000856709420a8403b80790c1e149c32780450b6601f405781e30475002e7598183011e01dc0ad8063097a11f482d8044800f1c3c000853f035a00a40168129025e415c03981490172001c3b9822b1ffa1c5c0d34007805201cc05c801b00f63acc3f280572032001c0058f3307ca0944027812b01220b7c0c184610241001e3f281550a160dec0434001800217cc248853f000e12dc259802f014e17cc0038079000202cc0178f2d0ca6193c00f85b3094212440ac81ad0a7e113479780710e1e05fc233802b0c36140c085818921b600d42fa85890c5e1dcc02680c680e312cc25b80ba805f001c00080b300063cb4329864f003e12cc25b84b50cba14fc2f98491005e05ac0d6844d1e5e1ae404f811502ae01c415f815503f2083c05a808d0c1a038a04fc4b7096a076c0f8817f013d02ce2af8006814f1e4c05d40079e5a194c32e853f0be61244017816b089a000479786b90ace000c03c80f10d4e145c0828007207602cc06c80d5067204340538173016e03440b7840108c903460da80d30c5a363205bcda3036a377a003c26f00aa001c05b4001889a12042f984910a7e0764797817902ea05dc07680d10aca0e9c026826f03ba38fc7218e3d19d200046ae40d18d0e17cc0d680110006052c86240cd8a96154454380f914fd004604a817b002102ee1bd836280ff01a42a2803480fb01fc587807c801302ec0048d01037235f2065c12514d9031e3e287c30e861b447378ee90c6e190c33c8d8706be2af2062c16d0751030e1a9835103b5030610881fa817700240dd81cf19f502d612685c8815f2bfc2a88b068153005c55a40a7888612cc07b8dfd223e126c3128e810e6502861c48667077500260e68008808f0de40234085816a021204fc075032d02761bc822c812b03fc008408f81ce11da025cec1009501e603c8b430a9601e4047809500ce2d0a04ac07900dd023e70080790aa22cb203ccabf012a01e400b854b169501e604a8079002e1544047853f00b2005c1cd8095011e06a42ec87831619025600b808f0a96025404f87f50da2027204fc0670722093a04ed02900b10256047854b00ce199453584e3023a2b0c524837905a21a14288822d00a2010c58a822100b1023e0478b690a962dea047cb7b00ce23ca046c6250431021e0438dd9039e345a043c1bb0e59020e2a58af080fb153c5ac401580fa0052040c551044901fe5878b2480fb041c230845b198901de2f8883280d712840b340638c9e166a02cc05900d6019c0318551136501ae4dc8063802e199402c855100ce27042a8839100b2019c2a989ab0bf2122c321844d0a7e17cc295875d1331016602c853d072201bc33280630fc639bc2a98eff0aa226b44e389bb015a009c3df89c880c7016403786651b0e272202cc54b1d7d014603e842c8093159c0b3847f0d221024061404782ca3ac2021c1db0d0a144407d8fb703dd01062af86ae80731ae416580f280671e9438d82b10bb6175421f84410fa213441ed8ef880632a7c0188067027900c654e854b153d0096332812a803f000c35740198b8e07dc82e40159b5e0c146d6400983960092002c047018d000e00a86ab0d3e1a4c0028009069e010435c80e900060d541ab86a9003206ac0ed803100823acc17086b902a6053c01483a7009a018c00f819f060e040c02780c1012a012401c40318d720bdc04e82f9015e0c1c0a9814f0b2e00a41d3804d00c6070a00cc6ab001203ea00ac6ab000a00241aa902f01f5002634980050012042422381c90636149426684c508a6113404186b906ae0d3c34f80c9002a3cc47318033029e0e8c02840158aca0d5435586a90445002600280190aba053c021869f0d260d5c1aa9083019600c435c8029003e00b41a786ab0aca0764026852b02f205d4166817707ee07840fc8a6d041202dc0048dfd20f20f0c00a851300b23fcc2a8819880b305044fc4009a276013c00440438aba00141a7814f074d00662ae815280133a54095400580b2002435c869f00ee)) (q (ReplayFast.packedGroup 5 0xc0028007001a0002002c007001217f41588007000a00041c8851100ce00440cd854b14963ab406680ad16ca19dc3d38721086a003c0e885b30cde002c07d401180ce1a14288837905a206c404e80510336010c0ed900902ea059a003c00100b2000c15883910c26152c00840058006000400380050a960ac41c88613158a004603786650226033c03481d100d5001e0038059001b152c4e540078722184c15885fd095e008489f811b054e09743a787c3006e152c85083b9076a13444a6808903a6075408f400580b22672000ce3b000a19c402c80070a82000435d837905a206f429e8017013a003400880ef014603dc0db4011837a0de42a082b11b1600440e885630aca38547098137036e01fc02e844303621eac0b0401186f20ac4139400d800a00041bc81bd05a2001c2a080cb024a011c81787a30091000600384551c76016415885f9001a1b0c3f587e30fde1c6c3d28e970eae004455a892300da0e0c12e87cf00020ed41dc81ff0fa22c1c0e982370486129402f40119c7617e400686c30fc61e3c3f5800708aa016433280030a7a00cc18e81c7035e044a006ce3b001a14d4001853c801b001c2a084551c7601641588ab5123e248c1c1825d001a2c1c000853d02be067469b8747167e1c6c30587d101363502006c2b107060d743a883b903aa074c1da87c50bf218542a48243094a0644030853a800f001471d80590562001c00680031c7617e429e80eb087a09143618ab50fde00743ab8010801b016415886710d760de416881bd01d6024c006809d0192385c08880cb0075001600280a90ad238ec83782c90fc63a5c01f8058800b38ec02c80050ad2028414540059c76016400b82d70ad241bc3f58725000a00040b681e70a26405c1be86731419001671d906f0fde1d5c33380590d0e0b5c00b82b10d7601bc055866f049212fc002810f0023071c0b14005a0de1fbc3ab87eb0f4a1c9400b891f056217e400383e100220cfc1a38349002628341c682a50a3e04d4169841f0009004e35d83a1202e089c04c816880230ed40dd83bc801b022c15d80931c2d002e34380c3008100260018064800f145403c80030012001c1c8854b15d6198c0a387bf15da154c09e8a61015a2b42004c3910256001c00486650a9615442a9813b00162b4400385f91ee61efc57680ad14c1002e0b680bf034500262a580090062001c0018079054627d2004c003001200c4003813d0a96154c5688f0b15da12c402c400980160024013400b8062001c01284e28013001c01884bb00f1001e0418003800e06b401680290a7e3acc0eb86b9001204b40018a7d218600e47608011098a) (ReplayFast.packedGroup 0 0xf2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25922 : (runProg 6 (evenMask 217) (s25922,get4 s25922 0) p25922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h15 h30 h32 h47 h64 h78 h86 h96 h106 h112 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have good : Claims4 f s25922 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3934 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z914,Z5263,Z914,Z914⟩,⟨Z1803,Z6246,Z1803,Z1803⟩,⟨(R u53 Z2759 53),Z7608,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z175,(R Z4311 u127 127),Z175,Z175⟩,⟨Z1129,Z5482,Z1129,Z1129⟩,⟨Z1977,(R Z6542 u30 30),Z1977,Z1977⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z431 65),(R Z4553 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1336,(R Z5709 u106 106),Z1336,Z1336⟩,⟨(R Z2240 u111 111),Z6908,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3422⟩,⟨⟨(R u78 Z685 78),(R (R Z4731 u126 126) u127 127),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1555 32),Z5962,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2582,Z7197,Z2582,Z2582⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4168 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,(R Z5303 u120 120),Z961,Z961⟩,⟨(R u4 Z1838 4),Z6314,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2821 53),Z7656,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z254 u14 14),Z4374,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1178,Z5533,Z1178,Z1178⟩,⟨Z2030,Z6638,Z2030,Z2030⟩,(R u124 Z3092 124)⟩,⟨⟨Z517,(R (R Z4586 u106 106) u127 127),Z517,Z517⟩,⟨Z1364,(R (R Z5748 u120 120) u126 126),Z1364,Z1364⟩,⟨Z2326,Z6944,Z2326,Z2326⟩,Z3538⟩,⟨⟨(R u78 Z701 78),(R (R Z5128 u86 86) u106 106),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1590,Z6034,Z1590,Z1590⟩,⟨Z2635,(R Z7253 u30 30),Z2635,Z2635⟩,Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4213 u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),Z5382,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1891 53),Z6402,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2921 57),(R Z7736 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4473 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5561,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u57 Z2086 57),Z6755,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u4 Z564 4),Z4629,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1395 32),(R (R Z5782 u106 106) u127 127),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z7056,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3589⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R (R Z5161 u86 86) u120 120),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u65 Z1689 65),Z6102,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z2700 124),Z7365,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4266,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1038 53),Z5446,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1942,Z6462,Z1942,Z1942⟩,Z2946⟩,⟨⟨(R u68 Z373 68),(R Z4516 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1288,(R (R Z5671 u106 106) u127 127),Z1288,Z1288⟩,⟨Z2157,Z6824,Z2157,Z2157⟩,Z3357⟩,⟨⟨Z618,(R Z4685 u126 126),Z618,Z618⟩,⟨(R Z1471 u30 30),(R Z5827 u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2498 112),(R Z7132 u30 30),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3637⟩,⟨⟨(R u65 Z843 65),Z5208,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,Z6174,Z1744,Z1744⟩,⟨(R u117 Z2738 117),Z7456,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4130 u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z926,(R Z5269 u106 106),Z926,Z926⟩,⟨Z1815,Z6262,Z1815,Z1815⟩,⟨(R u53 Z2763 53),Z7638,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4329 u106 106),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1146,(R Z5487 u127 127),Z1146,Z1146⟩,⟨(R u47 Z1995 47),(R Z6562 u30 30),(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u121 Z3039 121)⟩,⟨⟨Z456,(R Z4558 u106 106),Z456,Z456⟩,⟨Z1341,Z5717,Z1341,Z1341⟩,⟨(R (R Z2265 u48 48) u60 60),Z6915,(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,Z3489⟩,⟨⟨(R u78 Z689 78),(R Z5067 u86 86),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5978,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2599,Z7227,Z2599,Z2599⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4174 u86 86) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,Z5352,Z969,Z969⟩,⟨(R u68 Z1854 68),Z6330,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2848 117),Z7667,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z281,(R Z4382 u106 106),Z281,Z281⟩,⟨Z1182,(R Z5540 u126 126),Z1182,Z1182⟩,⟨Z2046,Z6666,Z2046,Z2046⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R Z541 u79 79),Z4590,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1375,(R Z5755 u106 106),Z1375,Z1375⟩,⟨(R Z2344 u111 111),Z6976,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3550⟩,⟨⟨(R u15 Z706 15),(R (R Z5137 u86 86) u127 127),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z6050,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2649,Z7263,Z2649,Z2649⟩,Z3783⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4229,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5393 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),Z6418,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2929 57),(R Z7744 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4480,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),(R Z5575 u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z6781,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z580 68),(R Z4641 u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1406 32),Z5791,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u47 (R u15 Z2416 15) 47),Z7077,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,Z3595⟩,⟨⟨(R u15 Z722 15),(R (R Z5168 u86 86) u120 120),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u65 Z1700 65),Z6118,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2715 u120 120),Z7426,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4274 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1065 117),Z5458,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1954,Z6477,Z1954,Z1954⟩,(R u57 Z2954 57)⟩,⟨⟨Z387,Z4523,Z387,Z387⟩,⟨(R Z1311 u30 30),(R Z5679 u127 127),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u47 Z2194 47),(R Z6839 u30 30),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3375⟩,⟨⟨(R u78 Z633 78),(R Z4693 u120 120),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1475,(R (R Z5833 u120 120) u126 126),Z1475,Z1475⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7141,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3644⟩,⟨⟨Z869,(R Z5225 u106 106),Z869,Z869⟩,⟨(R Z1762 u106 106),(R Z6194 u30 30),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2744 117),Z7475,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4146 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z941,Z5280,Z941,Z941⟩,⟨(R u4 Z1825 4),Z6278,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2807 53),(R Z7645 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4349,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1160,(R Z5498 u127 127),Z1160,Z1160⟩,⟨Z2009,Z6594,Z2009,Z2009⟩,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨(R Z466 u14 14),(R Z4569 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1347,(R Z5724 u127 127),Z1347,Z1347⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6927,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,Z3498⟩,⟨⟨(R u78 Z693 78),(R Z5093 u86 86),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5994,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2607,Z7233,Z2607,Z2607⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4186 u86 86) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z978 4),Z5367,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),Z6354,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2881 u64 64),Z7680,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z311,(R Z4413 u126 126),Z311,Z311⟩,⟨(R u32 Z1197 32),(R Z5545 u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2056 u48 48),Z6715,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z548 4),Z4600,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1384,(R (R Z5760 u106 106) u127 127),Z1384,Z1384⟩,⟨Z2348,Z7002,Z2348,Z2348⟩,Z3568⟩,⟨⟨(R u15 Z710 15),(R (R Z5147 u86 86) u127 127),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u32 Z1614 32),(R Z6062 u30 30),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2665,Z7295,Z2665,Z2665⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4234,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5406 u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1914 117),Z6442,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2936 121),(R Z7755 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4494,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1268 121),Z5655,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2140,Z6787,Z2140,Z2140⟩,Z3331⟩,⟨⟨(R u68 Z589 68),(R Z4645 u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u124 Z1429 124),Z5802,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u47 (R u15 Z2420 15) 47),(R Z7108 u30 30),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,Z3615⟩,⟨⟨Z758,(R (R Z5179 u86 86) u120 120),Z758,Z758⟩,⟨Z1720,Z6134,Z1720,Z1720⟩,⟨(R u53 Z2725 53),(R Z7434 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4290,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1088,(R Z5465 u106 106),Z1088,Z1088⟩,⟨Z1966,Z6498,Z1966,Z1966⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u65 Z415 65),Z4536,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1316,(R Z5685 u126 126),Z1316,Z1316⟩,⟨Z2223,Z6852,Z2223,Z2223⟩,Z3382⟩,⟨⟨Z645,(R Z4706 u127 127),Z645,Z645⟩,⟨Z1495,(R Z5856 u127 127),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7179,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3651⟩,⟨⟨Z887,(R Z5234 u127 127),Z887,Z887⟩,⟨Z1782,Z6206,Z1782,Z1782⟩,⟨(R u117 Z2751 117),Z7508,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4154 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z952,(R Z5290 u126 126),Z952,Z952⟩,⟨(R u4 Z1833 4),Z6301,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2817 53),(R Z7650 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z225,(R Z4362 u126 126),Z225,Z225⟩,⟨Z1169,(R Z5522 u106 106),Z1169,Z1169⟩,⟨Z2026,Z6614,Z2026,Z2026⟩,(R u124 Z3088 124)⟩,⟨⟨Z493,(R (R Z4581 u106 106) u126 126),Z493,Z493⟩,⟨Z1358,(R Z5731 u127 127),Z1358,Z1358⟩,⟨(R u124 (R u112 Z2287 112) 124),Z6937,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,Z3527⟩,⟨⟨(R u78 Z697 78),(R Z5106 u86 86),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1568,Z6010,Z1568,Z1568⟩,⟨Z2611,(R Z7248 u30 30),Z2611,Z2611⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4194,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R Z5373 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1871,Z6370,Z1871,Z1871⟩,⟨(R u57 Z2916 57),Z7703,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4419 u127 127),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5554,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u112 Z2067 112),Z6733,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z557 4),(R Z4616 u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1390,(R (R Z5766 u106 106) u126 126),Z1390,Z1390⟩,⟨Z2365,Z7012,Z2365,Z2365⟩,Z3582⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R (R (R Z5156 u86 86) u106 106) u127 127),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6078,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R Z2690 u60 60),Z7303,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4251 u127 127),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),(R (R Z5417 u126 126) u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1933,(R Z6455 u30 30),Z1933,Z1933⟩,⟨(R u121 Z2942 121),Z7772,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4510 u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1276 121),(R Z5666 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2149,(R Z6819 u30 30),Z2149,Z2149⟩,Z3351⟩,⟨⟨Z599,Z4673,Z599,Z599⟩,⟨(R Z1441 u96 96),(R (R Z5816 u126 126) u127 127),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u128 (R u112 Z2494 112) 128),Z7113,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,Z3620⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R (R Z5189 u86 86) u120 120) u127 127),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1734,Z6150,Z1734,Z1734⟩,⟨(R u53 Z2732 53),(R Z7444 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4305 u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1099,Z5475,Z1099,Z1099⟩,⟨Z1973,Z6518,Z1973,Z1973⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z424 65),(R Z4548 u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,(R (R Z5703 u120 120) u126 126),Z1328,Z1328⟩,⟨(R Z2236 u111 111),Z6901,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3415⟩,⟨⟨(R u78 Z681 78),(R (R Z4718 u120 120) u127 127),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u78 Z1532 78),(R (R Z5868 u126 126) u127 127),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2560,Z7190,Z2560,Z2560⟩,Z3690⟩,⟨⟨Z899,(R Z5258 u106 106),Z899,Z899⟩,⟨Z1790,Z6226,Z1790,Z1790⟩,⟨(R u53 Z2755 53),Z7557,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3942,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z915 u86 86),(R Z5264 u120 120),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1808,Z6250,Z1808,Z1808⟩,⟨(R u53 Z2760 53),(R Z7633 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4312 u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1134,Z5483,Z1134,Z1134⟩,⟨(R u47 Z1982 47),(R Z6546 u30 30),(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z436,(R Z4554 u106 106),Z436,Z436⟩,⟨Z1337,(R Z5712 u106 106),Z1337,Z1337⟩,⟨(R Z2241 u111 111),Z6911,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3424⟩,⟨⟨(R u78 Z686 78),(R (R Z4732 u126 126) u127 127),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5966,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2583,Z7198,Z2583,Z2583⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4169 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z964,(R (R Z5309 u120 120) u127 127),Z964,Z964⟩,⟨(R u68 Z1848 68),Z6318,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2822 53),Z7661,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4378,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1179,Z5534,Z1179,Z1179⟩,⟨Z2033,Z6646,Z2033,Z2033⟩,(R u124 Z3093 124)⟩,⟨⟨Z529,(R (R Z4587 u106 106) u127 127),Z529,Z529⟩,⟨Z1367,(R (R Z5749 u120 120) u127 127),Z1367,Z1367⟩,⟨Z2330,(R Z6961 u30 30),Z2330,Z2330⟩,Z3539⟩,⟨⟨(R u78 Z702 78),(R Z5129 u86 86),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6038,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2639,Z7259,Z2639,Z2639⟩,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4214 u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),Z5384,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),Z6406,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2922 57),(R Z7737 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4474 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5562 u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u57 Z2089 57),Z6756,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u4 Z566 4),Z4630,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1399 32),(R (R (R Z5785 u106 106) u120 120) u127 127),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u47 Z2413 47),Z7070,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3591⟩,⟨⟨(R u15 Z719 15),(R (R Z5164 u86 86) u127 127),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u65 Z1692 65),Z6106,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2701 124),Z7423,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4270,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1041 53),Z5448,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1945,Z6466,Z1945,Z1945⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z377 68),Z4518,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1296,Z5672,Z1296,Z1296⟩,⟨Z2159,Z6825,Z2159,Z2159⟩,Z3359⟩,⟨⟨Z619,(R Z4686 u126 126),Z619,Z619⟩,⟨(R Z1472 u30 30),(R Z5828 u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u128 (R u112 Z2499 112) 128),(R Z7133 u30 30),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,Z3639⟩,⟨⟨(R u65 Z845 65),(R Z5218 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1750,Z6178,Z1750,Z1750⟩,⟨(R u117 Z2740 117),Z7457,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4133 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,(R Z5271 u106 106),Z935,Z935⟩,⟨Z1817,Z6266,Z1817,Z1817⟩,⟨(R u117 Z2785 117),Z7639,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4330 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1151,Z5494,Z1151,Z1151⟩,⟨Z2000,Z6570,Z2000,Z2000⟩,(R u121 Z3040 121)⟩,⟨⟨(R Z461 u14 14),(R Z4560 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1343,Z5720,Z1343,Z1343⟩,⟨(R Z2266 u60 60),Z6917,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3491⟩,⟨⟨(R u78 Z690 78),(R (R Z5072 u86 86) u127 127),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1560 32),Z5982,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2600,(R Z7228 u30 30),Z2600,Z2600⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4175 u86 86) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,(R Z5353 u106 106),Z970,Z970⟩,⟨(R u68 Z1857 68),Z6334,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2865,Z7673,Z2865,Z2865⟩⟩,⟨⟨(R u15 Z290 15),Z4385,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u32 Z1184 32),(R Z5541 u127 127),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2052 u48 48),Z6674,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z543,Z4592,Z543,Z543⟩,⟨Z1376,(R Z5756 u106 106),Z1376,Z1376⟩,⟨(R Z2345 u111 111),(R Z6992 u30 30),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3563⟩,⟨⟨(R u15 Z707 15),(R Z5139 u86 86),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z6053,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2660,Z7266,Z2660,Z2660⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4230,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5395 u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1909 117),Z6422,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2930 121),(R Z7746 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4482,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),(R (R Z5583 u120 120) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z6782,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3317⟩,⟨⟨(R u68 Z581 68),(R Z4642 u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1418 u60 60),(R Z5792 u120 120),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u47 (R u15 Z2417 15) 47),Z7083,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,Z3596⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R (R Z5170 u86 86) u126 126),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u65 Z1703 65),Z6122,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2721 53),Z7428,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4277,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R Z5460 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1961,Z6478,Z1961,Z1961⟩,(R u57 Z2955 57)⟩,⟨⟨(R u1 Z389 1),Z4524,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1312,Z5681,Z1312,Z1312⟩,⟨(R u47 Z2196 47),(R Z6843 u30 30),(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3376⟩,⟨⟨(R u78 Z634 78),(R Z4694 u120 120),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1476,(R (R Z5834 u120 120) u127 127),Z1476,Z1476⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7148,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3645⟩,⟨⟨Z879,Z5226,Z879,Z879⟩,⟨(R Z1763 u106 106),Z6197,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2745 117),(R Z7502 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4148 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z944,(R Z5281 u120 120),Z944,Z944⟩,⟨(R u4 Z1827 4),Z6286,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2808 53),(R Z7646 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4350,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1161,(R Z5502 u127 127),Z1161,Z1161⟩,⟨Z2010,Z6602,Z2010,Z2010⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨(R u78 Z472 78),(R Z4570 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1349,Z5726,Z1349,Z1349⟩,⟨(R u124 Z2276 124),Z6928,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3500⟩,⟨⟨(R u78 Z694 78),(R Z5094 u86 86),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u15 Z1565 15),Z5998,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2608,Z7234,Z2608,Z2608⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4187 u86 86) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z980 4),Z5368,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),Z6358,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2883 u64 64),(R Z7688 u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z317,(R Z4414 u126 126),Z317,Z317⟩,⟨(R u32 Z1200 32),(R Z5546 u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u112 Z2058 112),Z6716,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z551 4),Z4602,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1385,(R Z5762 u106 106),Z1385,Z1385⟩,⟨Z2353,Z7003,Z2353,Z2353⟩,Z3570⟩,⟨⟨(R u15 Z711 15),(R (R Z5148 u86 86) u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u32 Z1623 32),Z6066,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2666,Z7298,Z2666,Z2666⟩,Z3794⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4238 u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5407 u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1917 117),Z6450,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2937 121),(R Z7757 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4498 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),(R Z5661 u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2143,Z6789,Z2143,Z2143⟩,Z3337⟩,⟨⟨(R u68 Z590 68),(R Z4646 u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u124 Z1430 124),(R Z5805 u126 126),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u47 (R u15 Z2421 15) 47),Z7109,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,Z3616⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5181 u86 86) u126 126),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1724,Z6138,Z1724,Z1724⟩,⟨(R u53 Z2726 53),Z7438,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4293,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1095,(R Z5467 u106 106),Z1095,Z1095⟩,⟨Z1968,Z6502,Z1968,Z1968⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z418 65),(R Z4538 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1317,(R Z5686 u127 127),Z1317,Z1317⟩,⟨Z2224,Z6859,Z2224,Z2224⟩,Z3384⟩,⟨⟨(R Z651 u79 79),(R Z4708 u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1496,(R (R Z5859 u120 120) u127 127),Z1496,Z1496⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7182,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3671⟩,⟨⟨Z888,(R Z5248 u106 106),Z888,Z888⟩,⟨Z1787,Z6210,Z1787,Z1787⟩,⟨(R u117 Z2752 117),Z7514,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4157 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,(R Z5291 u127 127),Z954,Z954⟩,⟨(R u4 Z1834 4),Z6302,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2818 53),Z7652,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z228,(R Z4366 u127 127),Z228,Z228⟩,⟨Z1172,Z5523,Z1172,Z1172⟩,⟨(R Z2027 u111 111),Z6622,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R u15 Z499 15),(R (R Z4582 u106 106) u126 126),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1361,(R Z5741 u126 126),Z1361,Z1361⟩,⟨(R u47 Z2299 47),Z6940,(R u47 Z2299 47),(R u47 Z2299 47)⟩,Z3531⟩,⟨⟨(R u78 Z698 78),(R Z5109 u86 86),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u15 Z1569 15),Z6014,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2613,(R Z7250 u30 30),Z2613,Z2613⟩,Z3749⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4198,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R Z5374 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1874 53),Z6374,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2917 57),Z7728,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4420 u127 127),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5555 u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u112 Z2071 112),Z6736,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z560 4),(R Z4618 u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1391,(R (R Z5767 u106 106) u127 127),Z1391,Z1391⟩,⟨(R (R Z2370 u14 14) u48 48),Z7038,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3585⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z5157 u86 86),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R (R u32 Z1631 32) u64 64),Z6082,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R Z2692 u60 60),Z7305,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4252 u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1030 53),Z5425,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1935,(R Z6456 u30 30),Z1935,Z1935⟩,⟨(R u121 Z2943 121),Z7776,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4511 u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1277 121),(R Z5667 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,Z6820,Z2151,Z2151⟩,Z3352⟩,⟨⟨(R u15 Z611 15),Z4674,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1447,Z5823,Z1447,Z1447⟩,⟨(R u112 Z2495 112),Z7114,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3632⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5192 u86 86) u126 126) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,Z6154,Z1735,Z1735⟩,⟨(R u53 Z2735 53),(R Z7449 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4306 u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1100 u30 30),Z5476,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1974,Z6526,Z1974,Z1974⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z427 65),(R Z4550 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1329,(R (R Z5704 u120 120) u127 127),Z1329,Z1329⟩,⟨(R Z2237 u111 111),Z6902,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3417⟩,⟨⟨(R u78 Z682 78),(R (R Z4720 u120 120) u127 127),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z5871 u120 120) u126 126) u127 127),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨Z2576,(R Z7192 u30 30),Z2576,Z2576⟩,Z3691⟩,⟨⟨Z905,Z5259,Z905,Z905⟩,⟨Z1794,Z6234,Z1794,Z1794⟩,⟨(R u53 Z2756 53),(R Z7568 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4122 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z916 u86 86),(R Z5266 u126 126),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1813,(R Z6254 u30 30),Z1813,Z1813⟩,⟨(R u53 Z2761 53),Z7634,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4314,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1135,(R Z5484 u120 120),Z1135,Z1135⟩,⟨Z1984,(R Z6550 u30 30),Z1984,Z1984⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z440,(R Z4556 u106 106),Z440,Z440⟩,⟨Z1338,(R (R Z5715 u106 106) u126 126),Z1338,Z1338⟩,⟨Z2242,Z6912,Z2242,Z2242⟩,Z3427⟩,⟨⟨(R u78 Z687 78),(R Z5061 u86 86),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1557 32),Z5970,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2585,Z7200,Z2585,Z2585⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4170 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,(R (R Z5312 u126 126) u127 127),Z966,Z966⟩,⟨(R u68 Z1851 68),Z6322,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2844 117),Z7662,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4380,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1180,Z5537,Z1180,Z1180⟩,⟨Z2036,Z6654,Z2036,Z2036⟩,(R u124 Z3094 124)⟩,⟨⟨Z535,(R (R Z4588 u106 106) u127 127),Z535,Z535⟩,⟨Z1372,(R (R Z5752 u126 126) u127 127),Z1372,Z1372⟩,⟨Z2339,(R Z6972 u30 30),Z2339,Z2339⟩,Z3540⟩,⟨⟨(R u78 Z703 78),(R Z5130 u86 86),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1601 u96 96) u127 127),Z6042,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2647,Z7260,Z2647,Z2647⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4218,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5389 u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),(R Z6410 u30 30),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2927 57),(R Z7739 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4476 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1235,(R Z5564 u126 126),Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z6758,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u68 Z574 68),Z4631,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1400 32),(R (R (R Z5788 u106 106) u126 126) u127 127),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u47 (R u15 Z2414 15) 47),(R Z7072 u30 30),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,Z3593⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z5166 u86 86),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u65 Z1694 65),Z6110,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2706 124),(R Z7424 u30 30),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4272,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),(R Z5453 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1948,Z6470,Z1948,Z1948⟩,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z378 68),Z4520,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1302,Z5675,Z1302,Z1302⟩,⟨Z2161,Z6830,Z2161,Z2161⟩,Z3372⟩,⟨⟨(R u78 Z631 78),(R Z4687 u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1473,(R Z5830 u126 126),Z1473,Z1473⟩,⟨(R u128 (R u112 Z2500 112) 128),Z7137,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,Z3641⟩,⟨⟨Z859,(R Z5221 u127 127),Z859,Z859⟩,⟨(R Z1760 u106 106),Z6182,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2741 117),Z7462,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4141 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z938,(R (R Z5276 u106 106) u127 127),Z938,Z938⟩,⟨Z1818,Z6270,Z1818,Z1818⟩,⟨(R (R (R Z2805 u86 86) u120 120) u126 126),(R Z7643 u30 30),(R (R (R Z2805 u86 86) u120 120) u126 126),(R (R (R Z2805 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z202 65),Z4338,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1153,(R Z5495 u120 120),Z1153,Z1153⟩,⟨Z2004,Z6578,Z2004,Z2004⟩,(R u121 Z3041 121)⟩,⟨⟨(R Z462 u14 14),(R Z4565 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1344,(R Z5721 u120 120),Z1344,Z1344⟩,⟨(R (R Z2267 u48 48) u60 60),Z6923,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3493⟩,⟨⟨(R u78 Z691 78),(R Z5082 u86 86),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5986,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2601,Z7229,Z2601,Z2601⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4181 u86 86) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),(R Z5362 u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),Z6342,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2878,Z7674,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z301 15),Z4386,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1186,(R Z5542 u106 106),Z1186,Z1186⟩,⟨Z2053,Z6682,Z2053,Z2053⟩,(R u124 Z3098 124)⟩,⟨⟨(R Z544 u79 79),Z4597,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1377,(R (R Z5757 u106 106) u120 120),Z1377,Z1377⟩,⟨Z2346,(R Z6997 u30 30),Z2346,Z2346⟩,Z3564⟩,⟨⟨(R u15 Z708 15),(R Z5140 u86 86),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u32 Z1611 32),Z6054,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2661,Z7268,Z2661,Z2661⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4231,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5396 u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1911 117),Z6426,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2932 121),(R Z7749 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4484,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1253 57),(R (R Z5586 u126 126) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2128 121),Z6784,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3319⟩,⟨⟨(R u68 Z586 68),(R Z4643 u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1423,(R Z5794 u126 126),Z1423,Z1423⟩,⟨(R u47 Z2418 47),Z7084,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3613⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R (R Z5171 u86 86) u127 127),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨Z1712,Z6126,Z1712,Z1712⟩,⟨(R u53 Z2722 53),Z7430,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4281,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R Z5463 u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1962,Z6486,Z1962,Z1962⟩,(R u57 Z2956 57)⟩,⟨⟨(R u1 Z392 1),Z4533,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1313 u30 30),Z5682,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2198,(R Z6846 u30 30),Z2198,Z2198⟩,Z3378⟩,⟨⟨(R u78 Z635 78),(R Z4701 u126 126),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1479,(R (R Z5837 u126 126) u127 127),Z1479,Z1479⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7173,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3647⟩,⟨⟨Z882,Z5227,Z882,Z882⟩,⟨(R Z1764 u106 106),Z6198,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2747 117),Z7504,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4149 u86 86) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z945,Z5286,Z945,Z945⟩,⟨(R u4 Z1828 4),Z6294,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2809 53),(R Z7647 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4354 u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1163,(R (R Z5505 u120 120) u127 127),Z1163,Z1163⟩,⟨(R Z2024 u111 111),Z6606,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u124 Z3086 124)⟩,⟨⟨(R u78 Z478 78),(R (R Z4573 u106 106) u120 120),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1351,(R Z5728 u120 120),Z1351,Z1351⟩,⟨(R u124 Z2278 124),Z6934,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3505⟩,⟨⟨(R u78 Z695 78),(R Z5096 u86 86),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1566,Z6002,Z1566,Z1566⟩,⟨Z2609,Z7242,Z2609,Z2609⟩,Z3738⟩⟩,⟨⟨⟨Z35,(R (R Z4188 u86 86) u127 127),Z35,Z35⟩,⟨(R u4 Z982 4),(R Z5371 u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),(R Z6362 u30 30),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2885 u64 64),Z7699,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z323,(R Z4417 u127 127),Z323,Z323⟩,⟨(R u32 Z1202 32),(R (R Z5550 u106 106) u127 127),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u112 Z2061 112),Z6719,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z554 4),(R Z4613 u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1387,(R Z5763 u106 106),Z1387,Z1387⟩,⟨Z2354,Z7004,Z2354,Z2354⟩,Z3575⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R (R Z5149 u86 86) u106 106),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6070,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2667,Z7301,Z2667,Z2667⟩,Z3799⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4246 u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1018,(R Z5411 u127 127),Z1018,Z1018⟩,⟨Z1924,(R Z6453 u30 30),Z1924,Z1924⟩,⟨(R u121 Z2938 121),(R Z7759 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4506 u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),(R Z5662 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2145,Z6794,Z2145,Z2145⟩,Z3339⟩,⟨⟨(R u68 Z592 68),(R Z4647 u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u124 Z1435 124),(R (R Z5812 u120 120) u126 126),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u112 Z2491 112),Z7110,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3617⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z5182 u86 86) u127 127),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1726,Z6142,Z1726,Z1726⟩,⟨(R u53 Z2728 53),Z7440,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4294,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1097 u30 30),(R (R Z5472 u106 106) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1971,Z6510,Z1971,Z1971⟩,Z2999⟩,⟨⟨(R u65 Z421 65),(R Z4540 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1325,(R Z5694 u120 120),Z1325,Z1325⟩,⟨Z2230,Z6884,Z2230,Z2230⟩,Z3412⟩,⟨⟨(R u78 Z679 78),(R (R Z4713 u120 120) u126 126),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1498,(R (R Z5862 u126 126) u127 127),Z1498,Z1498⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7184,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3675⟩,⟨⟨Z892,Z5250,Z892,Z892⟩,⟨Z1788,Z6214,Z1788,Z1788⟩,⟨Z2753,(R Z7522 u30 30),Z2753,Z2753⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4158 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z956,(R Z5301 u126 126),Z956,Z956⟩,⟨(R u4 Z1836 4),Z6306,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2819 53),Z7654,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4367 u127 127),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1176,Z5524,Z1176,Z1176⟩,⟨(R Z2028 u111 111),Z6630,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R u15 Z505 15),(R (R Z4584 u106 106) u126 126),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1362,(R Z5743 u120 120),Z1362,Z1362⟩,⟨Z2304,Z6941,Z2304,Z2304⟩,Z3534⟩,⟨⟨(R u78 Z699 78),(R (R Z5113 u86 86) u126 126),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1571,Z6022,Z1571,Z1571⟩,⟨Z2623,(R Z7251 u30 30),Z2623,Z2623⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4206,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R Z5376 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1879 53),Z6378,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2918 57),(R Z7733 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z333 u79 79),Z4470,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5557 u126 126),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R Z2079 u120 120),Z6742,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u4 Z561 4),(R Z4620 u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1393,(R (R Z5777 u106 106) u126 126),Z1393,Z1393⟩,⟨(R u112 Z2376 112),(R Z7043 u30 30),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3586⟩,⟨⟨(R u15 Z716 15),(R Z5159 u86 86),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z6086,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u124 Z2694 124),(R Z7333 u30 30),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4254,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1032 53),(R Z5430 u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1937,Z6457,Z1937,Z1937⟩,⟨(R u121 Z2944 121),Z7787,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4512 u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),(R (R Z5668 u106 106) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2152,Z6821,Z2152,Z2152⟩,Z3353⟩,⟨⟨(R u15 Z613 15),Z4676,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R Z1469 u30 30),(R Z5824 u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u128 (R u112 Z2496 112) 128),(R Z7128 u30 30),(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,Z3633⟩,⟨⟨(R u1 Z819 1),Z5202,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1736,Z6162,Z1736,Z1736⟩,⟨(R u53 Z2736 53),Z7453,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4309 u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1101 u30 30),(R Z5477 u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1975,(R Z6534 u30 30),Z1975,Z1975⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z428 65),(R Z4551 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1330,(R (R Z5707 u126 126) u127 127),Z1330,Z1330⟩,⟨(R Z2238 u111 111),Z6905,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3418⟩,⟨⟨(R u78 Z683 78),(R (R Z4729 u126 126) u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1553,Z5954,Z1553,Z1553⟩,⟨Z2580,Z7193,Z2580,Z2580⟩,Z3692⟩,⟨⟨(R Z911 u86 86),Z5260,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1796,Z6238,Z1796,Z1796⟩,⟨(R u53 Z2757 53),Z7573,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4126 u86 86),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z917,(R Z5267 u127 127),Z917,Z917⟩,⟨Z1814,Z6258,Z1814,Z1814⟩,⟨(R u53 Z2762 53),Z7637,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z181 1),Z4322,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1137,(R Z5486 u126 126),Z1137,Z1137⟩,⟨(R u47 Z1986 47),(R Z6554 u30 30),(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z450,(R Z4557 u106 106),Z450,Z450⟩,⟨Z1339,(R (R Z5716 u106 106) u127 127),Z1339,Z1339⟩,⟨(R Z2264 u48 48),Z6913,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3430⟩,⟨⟨(R u78 Z688 78),(R Z5064 u86 86),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1558 32),Z5974,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2598,Z7218,Z2598,Z2598⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4173 u86 86) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z967,(R Z5326 u127 127),Z967,Z967⟩,⟨(R u68 Z1853 68),Z6326,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2845 117),Z7663,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4381 u106 106),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1181,(R Z5538 u120 120),Z1181,Z1181⟩,⟨Z2042,Z6658,Z2042,Z2042⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R Z540 u79 79),Z4589,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1373,(R Z5753 u106 106),Z1373,Z1373⟩,⟨(R Z2342 u111 111),Z6975,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3543⟩,⟨⟨(R u78 Z704 78),(R Z5132 u86 86),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6046,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2648,Z7261,Z2648,Z2648⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4222,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),Z5392,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1905 117),Z6414,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2928 57),(R Z7743 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4478,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),(R Z5565 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z6760,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u47 Z3228 47)⟩,⟨⟨(R u68 Z577 68),(R Z4634 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1405 32),Z5790,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u47 Z2415 47),Z7076,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3594⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R Z5167 u86 86),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R u65 Z1698 65),Z6114,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2707 124),Z7425,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4273 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),Z5456,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1949,Z6474,Z1949,Z1949⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z379 68),Z4522,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1310 u30 30),(R Z5678 u126 126),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2189,Z6831,Z2189,Z2189⟩,Z3373⟩,⟨⟨(R u78 Z632 78),(R Z4690 u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1474,(R Z5831 u127 127),Z1474,Z1474⟩,⟨(R u112 (R Z2502 u111 111) 112),Z7140,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,Z3642⟩,⟨⟨Z864,Z5224,Z864,Z864⟩,⟨Z1761,Z6186,Z1761,Z1761⟩,⟨(R u117 Z2742 117),Z7464,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4142 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z940,Z5277,Z940,Z940⟩,⟨(R u4 Z1822 4),Z6274,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2806,(R Z7644 u30 30),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z206 65),Z4346,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1157,(R Z5497 u126 126),Z1157,Z1157⟩,⟨Z2007,Z6582,Z2007,Z2007⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z464,(R Z4566 u106 106),Z464,Z464⟩,⟨Z1346,(R Z5723 u126 126),Z1346,Z1346⟩,⟨(R (R Z2268 u48 48) u60 60),Z6926,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3495⟩,⟨⟨(R u78 Z692 78),(R (R Z5087 u86 86) u127 127),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1562 32),(R Z5990 u30 30),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2602,Z7230,Z2602,Z2602⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4182 u86 86) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),Z5365,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),Z6350,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2880 u64 64),Z7678,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z304,Z4389,Z304,Z304⟩,⟨(R u32 Z1191 32),(R Z5543 u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2055 u48 48),Z6694,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u124 Z3102 124)⟩,⟨⟨(R Z545 u79 79),Z4599,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1379,(R (R Z5759 u106 106) u126 126),Z1379,Z1379⟩,⟨(R Z2347 u111 111),Z7001,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3566⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z5142 u86 86),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u32 Z1612 32),Z6058,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2663,Z7279,Z2663,Z2663⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4233,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),Z5403,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1913 117),Z6430,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2933 121),(R Z7754 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4493,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1265 121),Z5654,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2131 u106 106),Z6785,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3325⟩,⟨⟨(R u68 Z587 68),(R Z4644 u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u124 Z1424 124),(R Z5795 u127 127),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u47 (R u15 Z2419 15) 47),Z7091,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,Z3614⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R Z5178 u86 86),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨Z1717,(R Z6130 u30 30),Z1717,Z1717⟩,⟨(R u53 Z2724 53),Z7432,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4282,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1082,(R Z5464 u106 106),Z1082,Z1082⟩,⟨Z1963,(R Z6494 u30 30),Z1963,Z1963⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u1 Z405 1),Z4534,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1314 u30 30),(R Z5683 u120 120),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u47 Z2207 47),Z6848,(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3380⟩,⟨⟨Z644,(R Z4702 u126 126),Z644,Z644⟩,⟨Z1487,(R Z5855 u126 126),Z1487,Z1487⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7176,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3649⟩,⟨⟨Z885,(R Z5233 u126 126),Z885,Z885⟩,⟨Z1765,Z6202,Z1765,Z1765⟩,⟨(R u117 Z2748 117),Z7507,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4150 u86 86) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z950,Z5287,Z950,Z950⟩,⟨(R u4 Z1831 4),Z6298,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2810 53),(R Z7648 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4361 u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1164,(R (R Z5508 u126 126) u127 127),Z1164,Z1164⟩,⟨(R Z2025 u111 111),Z6610,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u124 Z3087 124)⟩,⟨⟨(R Z490 u106 106),(R (R Z4574 u106 106) u120 120),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1355,(R Z5730 u126 126),Z1355,Z1355⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z6936 u30 30),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,Z3506⟩,⟨⟨(R u78 Z696 78),(R (R Z5101 u86 86) u127 127),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u15 Z1567 15),Z6006,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2610,Z7246,Z2610,Z2610⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4190,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R Z5372 u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1865,Z6366,Z1865,Z1865⟩,⟨(R u57 Z2914 57),Z7701,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4418 u127 127),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1205,Z5551,Z1205,Z1205⟩,⟨(R u112 Z2065 112),Z6722,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z555 4),(R Z4614 u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1389,(R (R Z5764 u106 106) u120 120),Z1389,Z1389⟩,⟨Z2356,Z7005,Z2356,Z2356⟩,Z3581⟩,⟨⟨(R u15 Z713 15),(R (R Z5151 u86 86) u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z6074,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2678,Z7302,Z2678,Z2678⟩,Z3800⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4250 u127 127),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1023,(R (R Z5414 u120 120) u127 127),Z1023,Z1023⟩,⟨Z1928,(R Z6454 u30 30),Z1928,Z1928⟩,⟨(R u121 Z2939 121),Z7771,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4508 u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1274 121),(R Z5663 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2147,Z6818,Z2147,Z2147⟩,Z3341⟩,⟨⟨Z595,(R Z4648 u127 127),Z595,Z595⟩,⟨(R u124 Z1436 124),(R (R Z5813 u120 120) u127 127),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u128 (R u112 Z2492 112) 128),Z7112,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,Z3619⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R (R Z5186 u86 86) u127 127),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1729,Z6146,Z1729,Z1729⟩,⟨(R u53 Z2729 53),Z7442,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4298 u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1098 u30 30),Z5473,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1972,Z6514,Z1972,Z1972⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z422 65),(R Z4546 u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1326,(R Z5696 u126 126),Z1326,Z1326⟩,⟨Z2235,Z6886,Z2235,Z2235⟩,Z3413⟩,⟨⟨(R u78 Z680 78),(R (R Z4714 u120 120) u126 126),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1499,(R (R Z5865 u120 120) u127 127),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7186,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3684⟩,⟨⟨Z894,(R Z5257 u127 127),Z894,Z894⟩,⟨Z1789,Z6218,Z1789,Z1789⟩,⟨(R u53 Z2754 53),Z7535,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4166 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z958,(R Z5302 u127 127),Z958,Z958⟩,⟨(R u4 Z1837 4),(R Z6310 u30 30),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2820 53),Z7655,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4368 u127 127),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1177,(R Z5531 u127 127),Z1177,Z1177⟩,⟨(R Z2029 u111 111),Z6634,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R u15 Z512 15),(R (R Z4585 u106 106) u127 127),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1363,(R Z5745 u126 126),Z1363,Z1363⟩,⟨Z2320,Z6942,Z2320,Z2320⟩,Z3536⟩,⟨⟨(R u78 Z700 78),(R (R Z5114 u86 86) u127 127),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u15 Z1572 15),Z6030,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2634,(R Z7252 u30 30),Z2634,Z2634⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4210,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z5381 u106 106) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1885 53),Z6394,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2920 57),(R Z7735 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z334,Z4472,Z334,Z334⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5558 u127 127),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2083,(R Z6754 u30 30),Z2083,Z2083⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u4 Z563 4),Z4626,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1394,(R (R Z5778 u106 106) u127 127),Z1394,Z1394⟩,⟨(R u112 (R u78 Z2378 78) 112),Z7048,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3587⟩,⟨⟨(R u15 Z717 15),(R Z5160 u86 86),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u1 Z1663 1),Z6094,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2696,Z7339,Z2696,Z2696⟩,Z3809⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4265,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1033 53),(R Z5444 u106 106),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1939,Z6458,Z1939,Z1939⟩,⟨(R u121 Z2945 121),Z7806,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4514 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),(R (R Z5670 u106 106) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2154,Z6823,Z2154,Z2154⟩,Z3355⟩,⟨⟨(R u15 Z615 15),(R Z4678 u120 120),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1470 u30 30),(R Z5826 u126 126),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z7129 u30 30),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,Z3635⟩,⟨⟨(R u65 Z840 65),(R Z5207 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1738,Z6170,Z1738,Z1738⟩,⟨(R u117 Z2737 117),Z7455,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4310 u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1102 u30 30),(R Z5479 u126 126),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1976,(R Z6538 u30 30),Z1976,Z1976⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z430 65),(R Z4552 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1334,(R Z5708 u106 106),Z1334,Z1334⟩,⟨Z2239,(R Z6907 u30 30),Z2239,Z2239⟩,Z3420⟩,⟨⟨(R u78 Z684 78),(R (R Z4730 u126 126) u127 127),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1554 32),Z5958,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2581,Z7196,Z2581,Z2581⟩,Z3696⟩,⟨⟨(R Z913 u86 86),Z5262,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1797,Z6242,Z1797,Z1797⟩,⟨(R u53 Z2758 53),(R Z7588 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3926⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25922 ok25922)
