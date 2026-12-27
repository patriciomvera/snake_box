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
private def s26387 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408241) (lf 90117) (lf 90117)) (node (lf 8486285992611741450374) (lf 1135039055815114796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 8486529212276024311894) (lf 15638077641) (lf 15638077641)) (node (lf 16175145189) (lf 8117315071340380995604) (lf 16175145189) (lf 16175145189))) (node (node (lf 1006739467) (lf 819754097288069172) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688749) (lf 1008905279020630068) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418185) (lf 1044959917650018318) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192074449) (lf 7674584212968361459744) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161240211) (lf 119855693643860) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 8486421110491804434490) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 1022425978204897318) (lf 53332287332425) (lf 53332287332425)) (node (lf 1777849) (lf 8560280138883256778800) (lf 1777849) (lf 1777849))) (node (node (lf 120957017735316) (lf 1144009971319816236) (lf 120957017735316) (lf 120957017735316)) (node (lf 401441) (lf 9371954907919625748556) (lf 401441) (lf 401441)) (node (lf 1843297) (lf 7969786150348663422988) (lf 1843297) (lf 1843297)) (lf 3309863))) (node (node (node (lf 1138823) (lf 3473789) (lf 1138823) (lf 1138823)) (node (lf 11879653543) (lf 8043699246124900122670) (lf 11879653543) (lf 11879653543)) (node (lf 8043708269824413548682) (lf 9298239996915272777818) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958091) (lf 8560262109091584475156) (lf 1958091) (lf 1958091))) (node (node (lf 9887797121270329483268) (lf 837769595174993974) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3959873587) (lf 9298167918430513791028) (lf 3959873587) (lf 3959873587)) (node (lf 123709085556937) (lf 1022405086409916438) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007219) (lf 7674701306558673305632) (lf 2007219) (lf 2007219))) (node (node (lf 963853893275631750) (lf 1035945570965700694) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911276715) (lf 8043744288718243676218) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733373595) (lf 1022425979412856888) (lf 121510733373595) (lf 121510733373595)) (node (lf 17114783935) (lf 8560262132181328658494) (lf 17114783935) (lf 17114783935))) (node (node (lf 221207) (lf 918836583665713196) (lf 221207) (lf 221207)) (node (lf 97926681115943860034904068) (lf 8486484171881704013902) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709890896033) (lf 7231799294908138962958) (lf 123709890896033) (lf 123709890896033)) (lf 3350935))) (node (node (node (lf 1351813) (lf 112159112134700) (lf 1351813) (lf 1351813)) (node (lf 12550758539) (lf 9298167915131978907694) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323533) (lf 9372081028500401651824) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 8560009908611962896406) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140973581) (lf 981886982274367546) (lf 1140973581) (lf 1140973581)) (node (lf 3557072917) (lf 9298077847537477845046) (lf 3557072917) (lf 3557072917)) (node (lf 14698602707) (lf 1022424877887946778) (lf 14698602707) (lf 14698602707)) (node (lf 7852433461) (lf 6789194542823244169252) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805780631) (lf 1026943869403299936) (lf 10805780631) (lf 10805780631)) (node (lf 8389042221) (lf 9298185936127558189114) (lf 8389042221) (lf 8389042221)) (node (lf 68725987057741) (lf 1022435875957178438) (lf 68725987057741) (lf 68725987057741)) (lf 3383707)) (node (node (lf 2617548835) (lf 1135019264605519916) (lf 2617548835) (lf 2617548835)) (node (lf 113812943986883) (lf 1026938369496236116) (lf 113812943986883) (lf 113812943986883)) (node (lf 107598678076773038304280612) (lf 7969714093854136991758) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424597))) (node (node (node (lf 1187975) (lf 139646903238700) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122137102) (lf 8412553066105004310580) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5302214671) (lf 1044959917515800588) (lf 5302214671) (lf 5302214671)) (node (lf 16175194343) (lf 8117450180428713984022) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940557) (lf 1144026464598868044) (lf 14026940557) (lf 14026940557)) (node (lf 65424633159703) (lf 9298140897932261146678) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401623) (lf 1022438072430329888) (lf 5973401623) (lf 5973401623)) (node (lf 2023607) (lf 7010591507102250238000) (lf 2023607) (lf 2023607))) (node (node (lf 14698373275) (lf 1144039658738401380) (lf 14698373275) (lf 14698373275)) (node (lf 140200551866551) (lf 8043744298613848326220) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510272591) (lf 5682272791614206427148) (lf 6510272591) (lf 6510272591)) (lf 3178773)) (node (node (lf 1026913085091496068) (lf 1144031961552699436) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973286983) (lf 1144039658134208596) (lf 5973286983) (lf 5973286983)) (node (lf 9076870067985174806694) (lf 8117423154432903200782) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391845)))) (node (node (node (node (lf 286727) (lf 3359091) (lf 286727) (lf 286727)) (node (lf 1384489) (lf 6863008546213539004462) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 9372081014206750490710) (lf 5302231115) (lf 5302231115)) (node (lf 16175145129) (lf 7674638249566820237332) (lf 16175145129) (lf 16175145129))) (node (node (lf 10403045515) (lf 98964972666932) (lf 10403045515) (lf 10403045515)) (node (lf 7583703081) (lf 8043744285419708792884) (lf 7583703081) (lf 7583703081)) (node (lf 101553901283135817486237712) (lf 1022407285298987028) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175177905) (lf 6789194540624220913696) (lf 16175177905) (lf 16175177905))) (node (node (lf 10182981044251920580612) (lf 125353251864660) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3825655861) (lf 927843783457488954) (lf 3825655861) (lf 3825655861)) (node (lf 12691792317210304249880) (lf 1044959919260631078) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1040507) (lf 8117450199120411656248) (lf 1040507) (lf 1040507))) (node (node (lf 2214813719) (lf 98961684070444) (lf 2214813719) (lf 2214813719)) (node (lf 13356277955) (lf 9372081008709192351820) (lf 13356277955) (lf 13356277955)) (node (lf 6510288977) (lf 7674728317161321299980) (lf 6510288977) (lf 6510288977)) (lf 3359023))) (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 12416524453) (lf 8265069182209072152622) (lf 12416524453) (lf 12416524453)) (node (lf 51132727140421) (lf 9298185957018279116896) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056395) (lf 7010456384819777716246) (lf 2056395) (lf 2056395))) (node (node (lf 918813498284261508) (lf 981884783251111990) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170899) (lf 9371972909123995729972) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579089) (lf 1022418280549646358) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056419) (lf 7969876233336327274528) (lf 2056419) (lf 2056419))) (node (node (lf 1253401) (lf 1144031962022789206) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078618) (lf 9298122885732774887482) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1126020867820175514) (lf 1044959920468590648) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 17114833121) (lf 8560262135479863541828) (lf 17114833121) (lf 17114833121))) (node (node (lf 4228046863) (lf 981886979388424236) (lf 4228046863) (lf 4228046863)) (node (lf 125907840344261) (lf 8412724217184495861838) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101272225) (lf 8559964868217642598414) (lf 15101272225) (lf 15101272225)) (lf 3293509))) (node (node (node (lf 188423) (lf 8926167084) (lf 188423) (lf 188423)) (node (lf 3288703013) (lf 9372026949020989390894) (lf 3288703013) (lf 3288703013)) (node (lf 130306960629901) (lf 1022401787203895308) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906676941) (lf 7231916392896497319958) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 1080966174076698682) (lf 2214731789) (lf 2214731789)) (node (lf 134702591025317) (lf 9298086854736732602422) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698569875) (lf 1022438072027676698) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 8117360116132747804708) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416393365) (lf 1080987064797626464) (lf 12416393365) (lf 12416393365)) (node (lf 8523341883) (lf 9371981919621785370682) (lf 8523341883) (lf 8523341883)) (node (lf 15101305051) (lf 1044959922079203408) (lf 15101305051) (lf 15101305051)) (lf 3260681)) (node (node (lf 12013838499) (lf 1080977167783411756) (lf 12013838499) (lf 12013838499)) (node (lf 118211393151171) (lf 1008926169741606996) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108474179749) (lf 7305658328797149446158) (lf 128108474179749) (lf 128108474179749)) (lf 3227993))) (node (node (node (lf 1187973) (lf 837765197128482862) (lf 1187973) (lf 1187973)) (node (lf 131404458762415) (lf 918833285667848244) (lf 131404458762415) (lf 131404458762415)) (node (lf 131405666967751) (lf 1022405085873045518) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718439) (lf 6493974574551758274586) (lf 17114718439) (lf 17114718439))) (node (node (lf 7674638256168252850316) (lf 981897977390645326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101717107957927) (lf 9298167919530025418806) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 1022418281489170468) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 8560118009296671146032) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805797013) (lf 1135039056419192944) (lf 10805797013) (lf 10805797013)) (node (lf 1144019321196298414) (lf 9298122895628379537484) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 794703) (lf 8117243009348296425484) (lf 794703) (lf 794703)) (lf 3293461)) (node (node (lf 1368103) (lf 1080983764853276716) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 1144046255204073556) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498665) (lf 7969669061156398088212) (lf 57731273498665) (lf 57731273498665)) (lf 3359079)))) (node (node (node (node (lf 548875) (lf 3252619) (lf 548875) (lf 548875)) (node (lf 7046766631) (lf 7600896323561772761134) (lf 7046766631) (lf 7046766631)) (node (lf 13758980291) (lf 9298167939321234718810) (lf 13758980291) (lf 13758980291)) (node (lf 909387) (lf 7969822183543728963604) (lf 909387) (lf 909387))) (node (node (lf 13624369291) (lf 1008905281503756340) (lf 13624369291) (lf 13624369291)) (node (lf 132503030849681) (lf 9371909858729212428340) (lf 132503030849681) (lf 132503030849681)) (node (lf 123709085573325) (lf 1022421578950361108) (lf 123709085573325) (lf 123709085573325)) (node (lf 16174948529) (lf 7969786161343779700768) (lf 16174948529) (lf 16174948529))) (node (node (lf 1237015) (lf 138547525812308) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 8486430117691059191866) (lf 12416639157) (lf 12416639157)) (node (lf 15101272265) (lf 1022425978875985968) (lf 15101272265) (lf 15101272265)) (node (lf 2089211) (lf 8560280143281303289912) (lf 2089211) (lf 2089211))) (node (node (lf 2214780943) (lf 1144013269854748716) (lf 2214780943) (lf 2214780943)) (node (lf 14161600707) (lf 1135020364117213262) (lf 14161600707) (lf 14161600707)) (node (lf 53332555800609) (lf 6493920524759159963662) (lf 53332555800609) (lf 53332555800609)) (lf 3522863))) (node (node (node (lf 1597603) (lf 3539327) (lf 1597603) (lf 1597603)) (node (lf 15637881001) (lf 1144009971320127534) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114947140) (lf 9371981940512506298464) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389533805) (lf 6493974572352735019030) (lf 8389533805) (lf 8389533805))) (node (node (lf 81605370723237347941498886) (lf 1144014369836744758) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550824099) (lf 9372026952319524274228) (lf 12550824099) (lf 12550824099)) (node (lf 8265082710607389065360) (lf 1022435872735952918) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1728691) (lf 8560181050895361425440) (lf 1728691) (lf 1728691))) (node (node (lf 5972893719) (lf 1035947769988956250) (lf 5972893719) (lf 5972893719)) (node (lf 483373) (lf 8855419042361449857082) (lf 483373) (lf 483373)) (node (lf 53332555817045) (lf 1022435875420307518) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072817) (lf 8560262142076933308496) (lf 2072817) (lf 2072817))) (node (node (lf 10551816850932691550222) (lf 1135009369000722476) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1026932878448541828) (lf 9371954909019137376334) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 843875) (lf 7010456380421731205134) (lf 843875) (lf 843875)) (lf 3293511))) (node (node (node (lf 1237127) (lf 123154362794028) (lf 1237127) (lf 1237127)) (node (lf 90673421184014633310388236) (lf 7896026217641687826484) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898132620) (lf 1022413881831981068) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523751535) (lf 8117360108436166410262) (lf 8523751535) (lf 8523751535))) (node (node (lf 5436088337) (lf 112159112200268) (lf 5436088337) (lf 5436088337)) (node (lf 1098979476296319124) (lf 1144014369366638646) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133264076821) (lf 792721501991600160) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523800679) (lf 6789194543922755797030) (lf 8523800679) (lf 8523800679))) (node (node (lf 14564139161) (lf 1135030260460388448) (lf 14564139161) (lf 14564139161)) (node (lf 516143) (lf 7896134317226884448332) (lf 516143) (lf 516143)) (node (lf 15101305037) (lf 6051171644292049518604) (lf 15101305037) (lf 15101305037)) (lf 3195149)) (node (node (lf 1351717) (lf 123151745450028) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 1135026961187029076) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074083391570215076) (lf 7674638246268285353998) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391835))) (node (node (node (lf 1253521) (lf 963865986695086126) (lf 1253521) (lf 1253521)) (node (lf 7010555477762724118670) (lf 9298077846437966217268) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781587041621250719886) (lf 1022413881966198798) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718383) (lf 8117288053041151606810) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 1035941172919189582) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 9298194941127789690934) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108004270019068102) (lf 1022431475628900388) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2023641) (lf 7674728336952530599984) (lf 2023641) (lf 2023641))) (node (node (lf 14832328853) (lf 1144052852273938439) (lf 14832328853) (lf 14832328853)) (node (lf 516153) (lf 8486484170782192386124) (lf 516153) (lf 516153)) (node (lf 745559) (lf 7674566187574735667212) (lf 745559) (lf 745559)) (lf 3326231)) (node (node (lf 88859811120682653817520134) (lf 1035951066443415596) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512069) (lf 8486484176279750525014) (lf 13490512069) (lf 13490512069)) (node (lf 13282128667113555558440) (lf 6789122476433113088020) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3260777)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 8486340039101441851438) (lf 3825606697) (lf 3825606697)) (node (lf 14698537163) (lf 9371972930014716657754) (lf 14698537163) (lf 14698537163)) (node (lf 1941731) (lf 7969849205141493235732) (lf 1941731) (lf 1941731))) (node (node (lf 9887652990688889487364) (lf 1080962875541815348) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1080961229026295952) (lf 9371927873127721943092) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132505178595529) (lf 1022435872601735188) (lf 132505178595529) (lf 132505178595529)) (node (lf 111830139851395718072385586) (lf 7674674284960909033504) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517546404981246148614) (lf 981902375571374166) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416622745) (lf 1008908577555513402) (lf 12416622745) (lf 12416622745)) (node (lf 6241869851) (lf 1022438073504071728) (lf 6241869851) (lf 6241869851)) (node (lf 14020088513050675347548) (lf 7674737351848366751806) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 270351) (lf 981884780365135916) (lf 270351) (lf 270351)) (node (lf 55531042054213) (lf 8855401038958056620110) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890961617) (lf 6124994650483552600078) (lf 123709890961617) (lf 123709890961617)) (lf 3178809))) (node (node (node (lf 303109) (lf 98964972404780) (lf 303109) (lf 303109)) (node (lf 11745452195) (lf 8486484154289517969454) (lf 11745452195) (lf 11745452195)) (node (lf 121509793849485) (lf 9298194966416557129828) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693645) (lf 7305631311597431685142) (lf 7315693645) (lf 7315693645))) (node (node (lf 927820697673220230) (lf 927843786880041018) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3557187605) (lf 7896044233139708969014) (lf 3557187605) (lf 3557187605)) (node (lf 8855446076609772716176) (lf 1022407285701640218) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8389566549) (lf 8117540257918819696672) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825475609) (lf 1135026961925505114) (lf 3825475609) (lf 3825475609)) (node (lf 8389091373) (lf 8486511182484352008250) (lf 8389091373) (lf 8389091373)) (node (lf 68725718605909) (lf 1022435875822960708) (lf 68725718605909) (lf 68725718605909)) (lf 3227907)) (node (node (lf 6509830169) (lf 963882476215304236) (lf 6509830169) (lf 6509830169)) (node (lf 98530627489893313900199942) (lf 9298239990318203011150) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859747) (lf 6789122473134578204686) (lf 1859747) (lf 1859747)) (lf 3211601))) (node (node (node (lf 204817) (lf 131950321729580) (lf 204817) (lf 204817)) (node (lf 34637904994319) (lf 7600896326860307644468) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465227) (lf 1022425976460066828) (lf 5436465227) (lf 5436465227)) (node (lf 7449927759) (lf 7674701301061115166742) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456911) (lf 1008918475777507404) (lf 11879456911) (lf 11879456911)) (node (lf 1499191) (lf 9298122883533751631926) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 1022424878290599968) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986798647) (lf 8117396146029278461990) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627475) (lf 1035953267547095140) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705591) (lf 981896874993287244) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510305367) (lf 5903624713299868942348) (lf 6510305367) (lf 6510305367)) (lf 3326221)) (node (node (lf 99517145063587) (lf 1008923970718318636) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486466157489704943750) (lf 1080987063388209236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563297027211302) (lf 7231979438893234110478) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3318163))) (node (node (node (lf 1646745) (lf 1135002772535476270) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715618958) (lf 8486430114392524308532) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 1022425976594284558) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 7674674281662374150170) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403111059) (lf 1144027563976278094) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322647) (lf 7600977394952135344186) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108004270018969750) (lf 1022413883576811558) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2007225) (lf 7969930285327948841008) (lf 2007225) (lf 2007225))) (node (node (lf 14832377997) (lf 963865983540641836) (lf 14832377997) (lf 14832377997)) (node (lf 4228325409) (lf 8412724216084984234060) (lf 4228325409) (lf 4228325409)) (node (lf 8523538511) (lf 7969732107153134878732) (lf 8523538511) (lf 8523538511)) (lf 3260709)) (node (node (lf 127005338427555) (lf 1135032458745249836) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399365) (lf 8486511197877514797142) (lf 14027399365) (lf 14027399365)) (node (lf 15638257893) (lf 8117288049742616723476) (lf 15638257893) (lf 15638257893)) (lf 3457387))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 286725) (lf 286725)) (node (lf 8486322021408760414342) (lf 1144046255204073516) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638143177) (lf 9371972927815693402198) (lf 15638143177) (lf 15638143177)) (node (lf 15638241481) (lf 6789194534027151147028) (lf 15638241481) (lf 15638241481))) (node (node (lf 1812045835) (lf 918833288956182580) (lf 1812045835) (lf 1812045835)) (node (lf 7583703087) (lf 1026919677798547508) (lf 7583703087) (lf 7583703087)) (node (lf 62128917192781) (lf 1022399588717477908) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194321) (lf 8117306070738196004896) (lf 16175194321) (lf 16175194321))) (node (node (lf 7748434236364146507923) (lf 119855827861588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 8855355991966666555450) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103971162662587912732344344) (lf 1022431475763118118) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 15638143161) (lf 7674701319752812838968) (lf 15638143161) (lf 15638143161))) (node (node (lf 120957017735308) (lf 837768490630152236) (lf 120957017735308) (lf 120957017735308)) (node (lf 3825606689) (lf 9371972922318135263308) (lf 3825606689) (lf 3825606689)) (node (lf 6510321753) (lf 8117360102938608271372) (lf 6510321753) (lf 6510321753)) (lf 3326247))) (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 12416524455) (lf 8265060175009817395246) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 9372026973210245202010) (lf 1679437) (lf 1679437)) (node (lf 1958059) (lf 8560280123490093989908) (lf 1958059) (lf 1958059))) (node (node (lf 9731940491) (lf 918834388467810358) (lf 9731940491) (lf 9731940491)) (node (lf 12282405043) (lf 9371954894725486215220) (lf 12282405043) (lf 12282405043)) (node (lf 132505178579145) (lf 1022407285433204758) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023651) (lf 7969849211738563002400) (lf 2023651) (lf 2023651))) (node (node (lf 7896026202252887867526) (lf 1080981567373705302) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015911276699) (lf 8265105217603160948794) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410684874907) (lf 1022431476971077688) (lf 120410684874907) (lf 120410684874907)) (node (lf 17114718399) (lf 7969930296323065118788) (lf 17114718399) (lf 17114718399))) (node (node (lf 4228079631) (lf 927843783054671916) (lf 4228079631) (lf 4228079631)) (node (lf 112713432342723) (lf 8855419053356566134862) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101304993) (lf 7674521152677973508110) (lf 15101304993) (lf 15101304993)) (lf 3375425))) (node (node (node (lf 1613957) (lf 112159246352428) (lf 1613957) (lf 1613957)) (node (lf 837765199679471754) (lf 9371954891426951331886) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130306960629957) (lf 1022395190134030348) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175177957) (lf 6494001593950499291158) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731791) (lf 1008908580038639674) (lf 2214731791) (lf 2214731791)) (node (lf 101716973740197) (lf 7896134305132256542774) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134467) (lf 1022425977399590938) (lf 14430134467) (lf 14430134467)) (node (lf 2072821) (lf 7010555471708161441828) (lf 2072821) (lf 2072821))) (node (node (lf 12416393367) (lf 1035951068523839584) (lf 12416393367) (lf 12416393367)) (node (lf 1564735) (lf 9371972912422530613306) (lf 1564735) (lf 1564735)) (node (lf 68725718556749) (lf 1044959921408114758) (lf 68725718556749) (lf 68725718556749)) (lf 3178761)) (node (node (lf 3422855203) (lf 1144026463994478636) (lf 3422855203) (lf 3422855203)) (node (lf 127007083520195) (lf 1035945568885194836) (lf 127007083520195) (lf 127007083520195)) (node (lf 107598678076771388835266596) (lf 8117288046444081840142) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473749))) (node (node (node (lf 1253511) (lf 139647037456428) (lf 1253511) (lf 1253511)) (node (lf 105015240155303) (lf 9297996781644673400884) (lf 105015240155303) (lf 105015240155303)) (node (lf 5302181903) (lf 1022398488803180558) (lf 5302181903) (lf 5302181903)) (node (lf 17114734831) (lf 7674737329858134196246) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879587985) (lf 113258623828046) (lf 11879587985) (lf 11879587985)) (node (lf 93694038668630720082395158) (lf 8412724203990356328502) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106488855) (lf 1044959918857977888) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783975) (lf 7674674293757002055728) (lf 17114783975) (lf 17114783975))) (node (node (lf 120409073868947) (lf 1135033558861054054) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866543) (lf 8265105227498765598796) (lf 140200551866543) (lf 140200551866543)) (node (lf 8523620439) (lf 5903633720499123699724) (lf 8523620439) (lf 8523620439)) (lf 3195157)) (node (node (lf 8412526037914533249156) (lf 1008926169741606956) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028807) (lf 1135033558256894036) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 5903633724897170210836) (lf 1908841) (lf 1908841)) (lf 3424613)))) (node (node (node (node (lf 548871) (lf 3391859) (lf 548871) (lf 548871)) (node (lf 2751782949) (lf 8855256906177794457646) (lf 2751782949) (lf 2751782949)) (node (lf 6107537483) (lf 8412724223781565628506) (lf 6107537483) (lf 6107537483)) (node (lf 8855486620552901755048) (lf 7969786154746709934100) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476787339) (lf 98965106884660) (lf 11476787339) (lf 11476787339)) (node (lf 7583703057) (lf 8265105214304626065460) (lf 7583703057) (lf 7583703057)) (node (lf 101553901350691461298454544) (lf 1022408384810631188) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175145169) (lf 7010555469509138186272) (lf 16175145169) (lf 16175145169))) (node (node (lf 12147925139) (lf 126452763508820) (lf 12147925139) (lf 12147925139)) (node (lf 3825655833) (lf 7896134307331279798330) (lf 3825655833) (lf 3825655833)) (node (lf 15101272279) (lf 1022418282294476848) (lf 15101272279) (lf 15101272279)) (node (lf 1007707) (lf 8560172056890246201400) (lf 1007707) (lf 1007707))) (node (node (lf 2214813711) (lf 981883680853491756) (lf 2214813711) (lf 2214813711)) (node (lf 13624713411) (lf 963883575726997582) (lf 13624713411) (lf 13624713411)) (node (lf 6510288929) (lf 8560172032700990390284) (lf 6510288929) (lf 6510288929)) (lf 3408175))) (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 15637749925) (lf 8412643134799017001006) (lf 15637749925) (lf 15637749925)) (node (lf 44535388872717) (lf 9371972933313251541088) (lf 44535388872717) (lf 44535388872717)) (node (lf 1663147) (lf 7674539171474529533974) (lf 1663147) (lf 1663147))) (node (node (lf 1171471) (lf 1035927978779656246) (lf 1171471) (lf 1171471)) (node (lf 12550856883) (lf 9298194940028278063156) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353737) (lf 1022424877619511318) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056403) (lf 8117450185926272122912) (lf 2056403) (lf 2056403))) (node (node (lf 1677910037) (lf 1144031962157006934) (lf 1677910037) (lf 1677910037)) (node (lf 1126002723126591642) (lf 9371909862027747311674) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224362949183415074970) (lf 1022424880303865918) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089201) (lf 8560280149878373056580) (lf 2089201) (lf 2089201))) (node (node (lf 188431) (lf 1008908577555300396) (lf 188431) (lf 188431)) (node (lf 918844288368394372) (lf 8486511193479468286030) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101206689) (lf 5903651735997144842254) (lf 15101206689) (lf 15101206689)) (lf 3342661))) (node (node (node (lf 319495) (lf 117656670355500) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 9372080992216517935150) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 1022405085738827788) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484301) (lf 7305703369191469744150) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473613) (lf 1135009369605242938) (lf 3288473613) (lf 3288473613)) (node (lf 134702591025301) (lf 981884780365381686) (lf 134702591025301) (lf 134702591025301)) (node (lf 981902380672499858) (lf 1044959918455324698) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980549813) (lf 7674701308757696561188) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563877013) (lf 1080987063388209159) (lf 14563877013) (lf 14563877013)) (node (lf 4228309039) (lf 9298239979323086733370) (lf 4228309039) (lf 4228309039)) (node (lf 139103053766861) (lf 1022438076188426328) (lf 139103053766861) (lf 139103053766861)) (lf 3293449)) (node (node (lf 11476983971) (lf 1144027563506122796) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 1026940568519524436) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003074085041039229124) (lf 8117315068041846112270) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277145))) (node (node (node (lf 1253509) (lf 918829990421299246) (lf 1253509) (lf 1253509)) (node (lf 105015105904807) (lf 8043699249423435006004) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858267791) (lf 1022407284896333838) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 6789122479731647971354) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 981897977524863054) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 8486529194683838267446) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415303) (lf 1022421580024102948) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 7231979457584931782704) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805797005) (lf 1144046255673950320) (lf 10805797005) (lf 10805797005)) (node (lf 139650796044470) (lf 9371909871923351961676) (lf 139650796044470) (lf 139650796044470)) (node (lf 1040481) (lf 5903651734897633214476) (lf 1040481) (lf 1040481)) (lf 3326229)) (node (node (lf 56628540203047) (lf 1135026961187029036) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973352521) (lf 1144052852273938516) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243881) (lf 6493947549655459119124) (lf 62129454243881) (lf 62129454243881)) (lf 3408231)))) (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 3288670245) (lf 7896044228741662457902) (lf 3288670245) (lf 3288670245)) (node (lf 14698520779) (lf 9371954915616207143002) (lf 14698520779) (lf 14698520779)) (node (lf 614443) (lf 8117396136133673811988) (lf 614443) (lf 614443))) (node (node (lf 7453250302387237781643) (lf 1026919680013271092) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318457376912) (lf 8265123228703135580212) (lf 97318457376912) (lf 97318457376912)) (node (lf 132505178595533) (lf 1022424877485293588) (lf 132505178595533) (lf 132505178595533)) (node (lf 8892402629997261095088) (lf 8117360113933724549152) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3691192343) (lf 139646903238740) (lf 3691192343) (lf 3691192343)) (node (lf 12416639145) (lf 8855364999165921312826) (lf 12416639145) (lf 12416639145)) (node (lf 15101272217) (lf 1022431476434206768) (lf 15101272217) (lf 15101272217)) (node (lf 2056411) (lf 7674728344649111994430) (lf 2056411) (lf 2056411))) (node (node (lf 4228128791) (lf 837769590141796396) (lf 4228128791) (lf 4228128791)) (node (lf 14161633475) (lf 1144027563506171982) (lf 14161633475) (lf 14161633475)) (node (lf 53332555735073) (lf 8117234003248553295886) (lf 53332555735073) (lf 53332555735073)) (lf 3211569))) (node (node (node (lf 7158066364012550996100) (lf 139646903238663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 8043744282121173909550) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 9298240000213807661152) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194637) (lf 6789122477532624715798) (lf 7584194637) (lf 7584194637))) (node (node (lf 113811198713999) (lf 1144014369970962486) (lf 113811198713999) (lf 113811198713999)) (node (lf 12550824083) (lf 9372080995515052818484) (lf 12550824083) (lf 12550824083)) (node (lf 8855378520966094717072) (lf 1022438071759241238) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9224480056518695862450) (lf 7969930276531855818784) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797333) (lf 1135026961187028997) (lf 2214797333) (lf 2214797333)) (node (lf 1024059) (lf 9298140900131284402234) (lf 1024059) (lf 1024059)) (node (lf 53332555817037) (lf 1044959920871243838) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072801) (lf 8560280160873489334360) (lf 2072801) (lf 2072801))) (node (node (lf 1318945) (lf 1144016568389681196) (lf 1318945) (lf 1318945)) (node (lf 1026932878649892996) (lf 8486529207877977800782) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876195) (lf 8117261024846317568014) (lf 1876195) (lf 1876195)) (lf 3342663))) (node (node (node (lf 1368199) (lf 125353251864620) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 8486322028001467220020) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 1022418279878557708) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 7969822184643240591382) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436219409) (lf 112159246417996) (lf 5436219409) (lf 5436219409)) (node (lf 9002839869819446395028) (lf 8043744286519220420662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 1022413883174158368) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 7969786164642314584102) (lf 8523800663) (lf 8523800663))) (node (node (lf 7969822190145161576596) (lf 1144037459110920197) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8523341871) (lf 8265069198701746569292) (lf 8523341871) (lf 8523341871)) (node (lf 16980386013) (lf 6493893502061884063756) (lf 16980386013) (lf 16980386013)) (lf 3244301)) (node (node (lf 55528894341157) (lf 138546787287084) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 1144034160575987796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 8117360104038119899150) (lf 57731273252903) (lf 57731273252903)) (lf 3473755))) (node (node (node (lf 1384593) (lf 981880385204600878) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715651750) (lf 9371864822732938641460) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071971074416656526) (lf 1022418280012775438) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040714415) (lf 8560009910810986151962) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403094675) (lf 1035941173053407310) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 9371981917422762115126) (lf 105015642841255) (lf 105015642841255)) (node (lf 972895731106496662) (lf 1022435873675477028) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2023609) (lf 7969876242132420296752) (lf 2023609) (lf 2023609))) (node (node (lf 14832328845) (lf 1144052852877934716) (lf 14832328845) (lf 14832328845)) (node (lf 516145) (lf 8855419052257054507084) (lf 516145) (lf 516145)) (node (lf 8523571279) (lf 8117288045344570212364) (lf 8523571279) (lf 8523571279)) (lf 3359007)) (node (node (lf 127005338443943) (lf 1080987063388209196) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399367) (lf 8855419057754612645974) (lf 14027399367) (lf 14027399367)) (node (lf 13282160193960348811304) (lf 7231844334202947633172) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3309929)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 7046832169) (lf 9297996778346138517550) (lf 7046832169) (lf 7046832169)) (node (lf 13893197963) (lf 8855473103149164445786) (lf 13893197963) (lf 13893197963)) (node (lf 1941707) (lf 8117423157731438084116) (lf 1941707) (lf 1941707))) (node (node (lf 9887797105876965343236) (lf 1135006071070359604) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131953274978448) (lf 8412724202890844700724) (lf 131953274978448) (lf 131953274978448)) (node (lf 132506252353743) (lf 1022438071625023508) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023669) (lf 8117396142730743578656) (lf 2023669) (lf 2023669))) (node (node (lf 118209782161559) (lf 1008923973201428566) (lf 118209782161559) (lf 118209782161559)) (node (lf 833265998702641304) (lf 1035930175722389562) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 104576584816600607743361050) (lf 1044959919931719728) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1139548161054703836) (lf 7969930293024530235454) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 516129) (lf 1008906378532012076) (lf 516129) (lf 516129)) (node (lf 55531042086981) (lf 9298122896727891165262) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305049) (lf 6493929531958414721038) (lf 15101305049) (lf 15101305049)) (lf 3227961))) (node (node (node (lf 565253) (lf 98965106622508) (lf 565253) (lf 565253)) (node (lf 12550791339) (lf 8855419035764380090414) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301381) (lf 9371981942711529554020) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693613) (lf 7674566193072293806102) (lf 7315693613) (lf 7315693613))) (node (node (lf 927837190414786694) (lf 102263507550266) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3825639461) (lf 9297996782744185028662) (lf 3825639461) (lf 3825639461)) (node (lf 1728595) (lf 1022408385213284378) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 8560262115688654241824) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972959257) (lf 1144034161046044762) (lf 5972959257) (lf 5972959257)) (node (lf 434221) (lf 8855446063959214129210) (lf 434221) (lf 434221)) (node (lf 68725718605901) (lf 1022438074846249028) (lf 68725718605901) (lf 68725718605901)) (lf 3416479)) (node (node (lf 15100813465) (lf 981896874993221676) (lf 15100813465) (lf 15100813465)) (node (lf 98531217785703672605851654) (lf 9372081009808703979598) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 7010483402019495477262) (lf 1876069) (lf 1876069)) (lf 3244369))) (node (node (node (lf 335889) (lf 131948911886343) (lf 335889) (lf 335889)) (node (lf 34637770711055) (lf 837768492375031860) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436465223) (lf 1022431474018287628) (lf 5436465223) (lf 5436465223)) (node (lf 7449927727) (lf 7969849206241004863510) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940559) (lf 1135019265209892940) (lf 14026940559) (lf 14026940559)) (node (lf 31339772698647) (lf 8265123229802647207990) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726246480931749908) (lf 1022425977802244128) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2089207) (lf 8560118003799113007142) (lf 2089207) (lf 2089207))) (node (node (lf 14698111123) (lf 1035953267681312868) (lf 14698111123) (lf 14698111123)) (node (lf 69823216705583) (lf 1008918473160163404) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510305359) (lf 6493920523659648335884) (lf 6510305359) (lf 6510305359)) (lf 3162383)) (node (node (lf 125906229436579) (lf 1026938369496236076) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 1135030259721961556) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 7305766415188206534670) (lf 128108608413863) (lf 128108608413863)) (lf 3490145))) (node (node (node (lf 1646761) (lf 1144009971790233646) (lf 1646761) (lf 1646761)) (node (lf 8781505959233624260750) (lf 8855364995867386429492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 1022431474152505358) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992464) (lf 8117423161029972967450) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013723795) (lf 1144027564110495822) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 7896125300132025040954) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 1022418281623388198) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443580633) (lf 8117504237917893689392) (lf 16443580633) (lf 16443580633))) (node (node (lf 14832279693) (lf 981880382318559276) (lf 14832279693) (lf 14832279693)) (node (lf 4228259873) (lf 8486511192379956658252) (lf 4228259873) (lf 4228259873)) (node (lf 712783) (lf 7010555458514021908492) (lf 712783) (lf 712783)) (lf 3309861)) (node (node (lf 127005875298467) (lf 1144039658134208556) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270277) (lf 8855446079352376918102) (lf 14564270277) (lf 14564270277)) (node (lf 16175145191) (lf 8560009907512451268628) (lf 16175145191) (lf 16175145191)) (lf 3539307))))) (node (node (node (node (node (lf 90119) (lf 3457393) (lf 90119) (lf 90119)) (node (lf 8486322024707362447494) (lf 1144052852273938476) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8560262142083443769540) (lf 9298239994716249522262) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241449) (lf 7010555462912068419604) (lf 15638241449) (lf 15638241449))) (node (node (lf 9597722763) (lf 927840488210939956) (lf 9597722763) (lf 9597722763)) (node (lf 7583703085) (lf 1135006070466052148) (lf 7583703085) (lf 7583703085)) (node (lf 62127843418129) (lf 1022401787740766228) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057856721) (lf 7674593220167616217120) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 123154228576340) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 9298077849736501100602) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691760790363645214744) (lf 1022435873809694758) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1108019664322756792) (lf 7674728341350577111096) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 120956615032972) (lf 918833285130780716) (lf 120956615032972) (lf 120956615032972)) (node (lf 1441185969377509408) (lf 9371981929517390020684) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 6510321745) (lf 7674701295563557027852) (lf 6510321745) (lf 6510321745)) (lf 3375405))) (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 15637749927) (lf 9298077843139431333934) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140427) (lf 9372081016405773746266) (lf 51132727140427) (lf 51132727140427)) (node (lf 1859787) (lf 5903651740395191353366) (lf 1859787) (lf 1859787))) (node (node (lf 13758472331) (lf 927841587722567734) (lf 13758472331) (lf 13758472331)) (node (lf 12550840499) (lf 8486529193584326639668) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353741) (lf 1022408384944848918) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023635) (lf 8117423164328507850784) (lf 2023635) (lf 2023635))) (node (node (lf 963870386017198214) (lf 1135024762768031830) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015911211163) (lf 8486466146488078221370) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126020867820241098) (lf 1022435875017654328) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1148555360443678910) (lf 8117504248913009967172) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 221199) (lf 102260219002924) (lf 221199) (lf 221199)) (node (lf 125907571876035) (lf 9298140911126400680014) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101272273) (lf 7969669057857863204878) (lf 15101272273) (lf 15101272273)) (lf 3522881))) (node (node (node (lf 1105927) (lf 113258623778860) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 9371972905825460846638) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 1022398488668962828) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177933) (lf 6789194535126662774806) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473615) (lf 1008908580172857402) (lf 3288473615) (lf 3288473615)) (node (lf 101716973740181) (lf 8043708257722201391158) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 1022431474957811738) (lf 14430134419) (lf 14430134419)) (node (lf 2007269) (lf 7674638258362913259556) (lf 2007269) (lf 2007269))) (node (node (lf 14563877015) (lf 1035951066443415559) (lf 14563877015) (lf 14563877015)) (node (lf 4228341807) (lf 8855473085556978401338) (lf 4228341807) (lf 4228341807)) (node (lf 123709890977997) (lf 1022435876628267088) (lf 123709890977997) (lf 123709890977997)) (lf 3211529)) (node (node (lf 11208532131) (lf 113255335444524) (lf 11208532131) (lf 11208532131)) (node (lf 118211393167559) (lf 1080981565829988436) (lf 118211393167559) (lf 118211393167559)) (node (lf 130307766132933) (lf 8560009904213916385294) (lf 130307766132933) (lf 130307766132933)) (lf 3178841))) (node (node (node (lf 1384583) (lf 810743599364210734) (lf 1384583) (lf 1384583)) (node (lf 97318524477583) (lf 9371783757939645825076) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300615) (lf 1022399588314824718) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194319) (lf 7969885235038023893014) (lf 16175194319) (lf 16175194319))) (node (node (lf 14027071633) (lf 963883578881130574) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730989123407855654) (lf 8486511180285328752694) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839052823) (lf 1022408385884373028) (lf 5839052823) (lf 5839052823)) (node (lf 17114783959) (lf 7969822198936891752496) (lf 17114783959) (lf 17114783959))) (node (node (lf 120409073868939) (lf 1144040758115811430) (lf 120409073868939) (lf 120409073868939)) (node (lf 140200551833775) (lf 8486466156383682871372) (lf 140200551833775) (lf 140200551833775)) (node (lf 794711) (lf 6493929530858903093260) (lf 794711) (lf 794711)) (lf 3227925)) (node (node (lf 1026919682161262724) (lf 1026940568519524396) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5436416069) (lf 1144040757645852756) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243941) (lf 6493929535256949604372) (lf 62129454243941) (lf 62129454243941)) (lf 3457381)))) (node (node (node (node (lf 155659) (lf 3424627) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 9297978763947629002798) (lf 3288670247) (lf 3288670247)) (node (lf 6107553867) (lf 8486511200076538052698) (lf 6107553867) (lf 6107553867)) (node (lf 893003) (lf 8117360107336654782484) (lf 893003) (lf 893003))) (node (node (lf 13624270987) (lf 963869285229969460) (lf 13624270987) (lf 13624270987)) (node (lf 91882494582086001678942224) (lf 8486466143189543338036) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901350691461164236816) (lf 1022413882368851988) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175145137) (lf 7231916398394055458848) (lf 16175145137) (lf 16175145137))) (node (node (lf 12147957909) (lf 131950321729620) (lf 12147957909) (lf 12147957909)) (node (lf 11511025036863824265240) (lf 8043708259921224646714) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384969) (lf 1022421580829409328) (lf 14564384969) (lf 14564384969)) (node (lf 1007675) (lf 8117504242315940200504) (lf 1007675) (lf 1007675))) (node (node (lf 4228128795) (lf 1008905279020367916) (lf 4228128795) (lf 4228128795)) (node (lf 14161584323) (lf 1008919572671791182) (lf 14161584323) (lf 14161584323)) (node (lf 6510223393) (lf 5534689832924518449166) (lf 6510223393) (lf 6510223393)) (lf 3440943))) (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 12416589993) (lf 8486430111093989425198) (lf 12416589993) (lf 12416589993)) (node (lf 51132727140365) (lf 8855473106447699329120) (lf 51132727140365) (lf 51132727140365)) (node (lf 9224444023323630321834) (lf 8117261029244364079126) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3154255887) (lf 1080963975053443126) (lf 3154255887) (lf 3154255887)) (node (lf 12282388643) (lf 9371981916323250487348) (lf 12282388643) (lf 12282388643)) (node (lf 132506252353681) (lf 1022425977131155478) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859795) (lf 8560172043696106668064) (lf 1859795) (lf 1859795))) (node (node (lf 2214797335) (lf 1008926172358901850) (lf 2214797335) (lf 2214797335)) (node (lf 9224227823600260169882) (lf 8265123232001670463546) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126020317460381850) (lf 936853182742134846) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2089185) (lf 8117540278809540624454) (lf 2089185) (lf 2089185))) (node (node (lf 516119) (lf 1026922976333217836) (lf 516119) (lf 516119)) (node (lf 8412634141899923931268) (lf 8855446074954330406990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013430876934635680) (lf 6493947546356924235790) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3162439))) (node (node (node (lf 581639) (lf 119855693643820) (lf 581639) (lf 581639)) (node (lf 3288702989) (lf 7600878312461798129716) (lf 3288702989) (lf 3288702989)) (node (lf 8117504253868195217548) (lf 1022407284762116108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135039063399366860) (lf 7674638250666331865110) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 5435957261) (lf 1135009369739460666) (lf 5435957261) (lf 5435957261)) (node (lf 828761849185206420) (lf 1035927976699134006) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 51132995624981) (lf 1022407286104293408) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443547829) (lf 7969849213937586257956) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416458905) (lf 1080987064931844192) (lf 12416458905) (lf 12416458905)) (node (lf 516151) (lf 9372026955618059157562) (lf 516151) (lf 516151)) (node (lf 14832853197) (lf 1044959922616074328) (lf 14832853197) (lf 14832853197)) (lf 3326217)) (node (node (lf 12013854883) (lf 117653516222508) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 1035947767908483156) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229092) (lf 7010555459613533536270) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342681))) (node (node (node (lf 1384581) (lf 927837189676056622) (lf 1384581) (lf 1384581)) (node (lf 105015105904783) (lf 8265060178308352278580) (lf 105015105904783) (lf 105015105904783)) (node (lf 1071971074416656582) (lf 1022408384407977998) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16040911023) (lf 7010483408616565243930) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 1008919575154917454) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 9298185933928534933558) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441649815) (lf 1022424878559035428) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 7969849220534656024624) (lf 16577650871) (lf 16577650871))) (node (node (lf 14832378011) (lf 1144046255808168048) (lf 14832378011) (lf 14832378011)) (node (lf 139650796044462) (lf 8265123241897275113548) (lf 139650796044462) (lf 139650796044462)) (node (lf 6107619407) (lf 6493974566855176880140) (lf 6107619407) (lf 6107619407)) (lf 3162391)) (node (node (lf 88858040197222780681601030) (lf 1144034160575987756) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047094345) (lf 8265123247394833252438) (lf 7047094345) (lf 7047094345)) (node (lf 62129454227529) (lf 6051252713483388846100) (lf 62129454227529) (lf 62129454227529)) (lf 3424615)))) (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 3825541157) (lf 8043618181331607306286) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 8855464095949909688410) (lf 13758980235) (lf 13758980235)) (node (lf 109412288176133264657432618) (lf 8560117993903508357140) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1155085) (lf 1026919680147488820) (lf 1155085) (lf 1155085)) (node (lf 131953275027624) (lf 8486484157588052852788) (lf 131953275027624) (lf 131953275027624)) (node (lf 114912858316945) (lf 1022425976996937748) (lf 114912858316945) (lf 114912858316945)) (node (lf 974965) (lf 8560081971703559094304) (lf 974965) (lf 974965))) (node (node (lf 3691175955) (lf 139647037456468) (lf 3691175955) (lf 3691175955)) (node (lf 12416639129) (lf 9298086856935755857978) (lf 12416639129) (lf 12416639129)) (node (lf 1008925627905540248) (lf 1022435874480783408) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056379) (lf 7969876249829001691198) (lf 2056379) (lf 2056379))) (node (node (lf 270359) (lf 927841584031383596) (lf 270359) (lf 270359)) (node (lf 8338874188302428700867) (lf 8043744299713359953998) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 5682272792713718054926) (lf 53332287299617) (lf 53332287299617)) (lf 3408183))) (node (node (node (lf 106501) (lf 95666437472300) (lf 106501) (lf 106501)) (node (lf 3154485291) (lf 8855401021365870575662) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082829) (lf 9372026976508780085344) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194605) (lf 7010483406417541988374) (lf 7584194605) (lf 7584194605))) (node (node (lf 113811198697611) (lf 918836587491065914) (lf 113811198697611) (lf 113811198697611)) (node (lf 6863008549520194945170) (lf 7527109351664846848054) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8855446076609906966672) (lf 1044959918186889238) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007157) (lf 8117504229121800667168) (lf 2007157) (lf 2007157))) (node (node (lf 3825410069) (lf 1135026961791287386) (lf 3825410069) (lf 3825410069)) (node (lf 3959857197) (lf 9371927876426256826426) (lf 3959857197) (lf 3959857197)) (node (lf 68725987057755) (lf 1022425980218163268) (lf 68725987057755) (lf 68725987057755)) (lf 1974497)) (node (node (lf 270361) (lf 927853678659469356) (lf 270361) (lf 270361)) (node (lf 1630279) (lf 9371972923417646891086) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 8559982882616152113166) (lf 1892579) (lf 1892579)) (lf 3457357))) (node (node (node (lf 1630343) (lf 125353386082348) (lf 1630343) (lf 1630343)) (node (lf 34637904994343) (lf 9371765743541136310324) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898083468) (lf 1022421578413490188) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584210991) (lf 8117396137233185439766) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956877) (lf 963882479503720524) (lf 9731956877) (lf 9731956877)) (node (lf 1098977826827436180) (lf 8265105215404137693238) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 51132995510293) (lf 1022418281220735008) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523800631) (lf 8117360117232259432486) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 1144037459580928096) (lf 1269787) (lf 1269787)) (node (lf 1040447) (lf 9298086866831360507980) (lf 1040447) (lf 1040447)) (node (lf 16980353229) (lf 7674485122781442850828) (lf 16980353229) (lf 16980353229)) (lf 3260685)) (node (node (lf 88253503491431971867082756) (lf 139646433132588) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 1026943867054456916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 7674674275065304383502) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490139))) (node (node (node (lf 1646737) (lf 1035923580733145134) (lf 1646737) (lf 1646737)) (node (lf 8781442908838841073806) (lf 8043708256622689763380) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071971074416623758) (lf 1022421578547707918) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1974385) (lf 7010555466210603302938) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 1135020364721520718) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 9372026953419035902006) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108004270019068054) (lf 1022438072698765348) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2007273) (lf 8117450194722365145136) (lf 2007273) (lf 2007273))) (node (node (lf 10805747853) (lf 837765192095219756) (lf 10805747853) (lf 10805747853)) (node (lf 516129) (lf 9298140910026889052236) (lf 516129) (lf 516129)) (node (lf 745551) (lf 7010501415318493364236) (lf 745551) (lf 745551)) (lf 3195173)) (node (node (lf 127005875314855) (lf 1135030259721961516) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564270279) (lf 9298140915524447191126) (lf 14564270279) (lf 14564270279)) (node (lf 13282160193960214593576) (lf 7674566191972782178324) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3359083)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 9371783754641110941742) (lf 7046897705) (lf 7046897705)) (node (lf 14698504387) (lf 9298194960918998990938) (lf 14698504387) (lf 14698504387)) (node (lf 1941675) (lf 7674728321559367811092) (lf 1941675) (lf 1941675))) (node (node (lf 81000834017446539126980612) (lf 1144013270325116980) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 8486511179185817124916) (lf 1466419) (lf 1466419)) (node (lf 123709085573265) (lf 1044959918052671508) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007267) (lf 8560118000500578123808) (lf 2007267) (lf 2007267))) (node (node (lf 118209782145171) (lf 1008923973335646294) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 1135009369000935482) (lf 1531963) (lf 1531963)) (node (lf 121510733439179) (lf 1022421581366280248) (lf 121510733439179) (lf 121510733439179)) (node (lf 2089087) (lf 8560226103384309628990) (lf 2089087) (lf 2089087))) (node (node (lf 1812127759) (lf 1135007169977434156) (lf 1812127759) (lf 1812127759)) (node (lf 97926090784102505085681668) (lf 9371909873022863589454) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890961569) (lf 6789077437138304417806) (lf 123709890961569) (lf 123709890961569)) (lf 3277113))) (node (node (node (lf 1155205) (lf 100064484048940) (lf 1155205) (lf 1155205)) (node (lf 11745452171) (lf 9298140893534214635566) (lf 11745452171) (lf 11745452171)) (node (lf 130306960662733) (lf 9372081021903331885156) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501005) (lf 7969714098252183502870) (lf 8389501005) (lf 8389501005))) (node (node (lf 927837190347636870) (lf 102263641767994) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3825639445) (lf 9371783759039157452854) (lf 3825639445) (lf 3825639445)) (node (lf 5839167571) (lf 1022413882771505178) (lf 5839167571) (lf 5839167571)) (node (lf 7852564565) (lf 8560280130087163756576) (lf 7852564565) (lf 7852564565))) (node (node (lf 5973155865) (lf 1144034161180262490) (lf 5973155865) (lf 5973155865)) (node (lf 1024053) (lf 9298167921729048674362) (lf 1024053) (lf 1024053)) (node (lf 53332555767885) (lf 1044959921273897028) (lf 53332555767885) (lf 53332555767885)) (lf 3514795)) (node (node (lf 15100813457) (lf 1008918473160097836) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821732469624815622) (lf 981902372551442516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139018789) (lf 7231844330904412749838) (lf 57731139018789) (lf 57731139018789)) (lf 3260753))) (node (node (node (lf 598033) (lf 138547391594540) (lf 598033) (lf 598033)) (node (lf 91277957943850287122169894) (lf 7896044232040197341236) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523106831) (lf 1022435872064864268) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735087) (lf 8117423158830949711894) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715085) (lf 1135019265344110668) (lf 10805715085) (lf 10805715085)) (node (lf 30239992635415) (lf 8412697182392592056374) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 1022431475360464928) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 8117423167627042734118) (lf 2023655) (lf 2023655))) (node (node (lf 12550627467) (lf 1135032459349426276) (lf 12550627467) (lf 12550627467)) (node (lf 69823216672815) (lf 1080976068271833164) (lf 69823216672815) (lf 69823216672815)) (node (lf 8523620443) (lf 7231790286609372577804) (lf 8523620443) (lf 8523620443)) (lf 3211535)) (node (node (lf 125906229469349) (lf 1080981565829988396) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528773) (lf 1144037459110920276) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394310) (lf 7674701296663068655630) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3514795))) (node (node (node (lf 7379454317793767374980) (lf 1144009971924451374) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 9298086853637220974644) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 1022435872199081998) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992432) (lf 6493992592248802672672) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161207443) (lf 117656670355540) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 8043699252721969889338) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 1022421580158320678) (lf 1777753) (lf 1777753)) (node (lf 1908953) (lf 8117540266714912718896) (lf 1908953) (lf 1908953))) (node (node (lf 87971266199692) (lf 1008901980485435436) (lf 87971266199692) (lf 87971266199692)) (node (lf 466993) (lf 8855446073854818779212) (lf 466993) (lf 466993)) (node (lf 1040471) (lf 7231916387398939181068) (lf 1040471) (lf 1040471)) (lf 3162407)) (node (node (lf 127005875364007) (lf 1080990361923141676) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012101) (lf 9298167937122211463254) (lf 15638012101) (lf 15638012101)) (node (lf 15638257865) (lf 6493992585651732906004) (lf 15638257865) (lf 15638257865)) (lf 3285391))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 9371756733043346669614) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 9372026971011221946454) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 7231916391796985692180) (lf 16175145161) (lf 16175145161))) (node (node (lf 10403029131) (lf 927840488345157684) (lf 10403029131) (lf 10403029131)) (node (lf 62125695672337) (lf 1144013269855010868) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553310987325458780586000) (lf 1022405086275698708) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175177937) (lf 8117315077937450762272) (lf 16175177937) (lf 16175177937))) (node (node (lf 10182836929063844724740) (lf 123154362794068) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1515577) (lf 9371864826031473524794) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438467608) (lf 1022438072832983078) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1024123) (lf 7969876246530466807864) (lf 1024123) (lf 1024123))) (node (node (lf 120957017686156) (lf 927840484519739436) (lf 120957017686156) (lf 120957017686156)) (node (lf 4765294659) (lf 9298239989218691383372) (lf 4765294659) (lf 4765294659)) (node (lf 6510321697) (lf 7969849200743446724620) (lf 6510321697) (lf 6510321697)) (lf 3457325))) (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 11879653541) (lf 8043708253324154880046) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921869) (lf 8855464099248444571744) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859755) (lf 6493947550754970746902) (lf 1859755) (lf 1859755))) (node (node (lf 13758505101) (lf 963870384741597238) (lf 13758505101) (lf 13758505101)) (node (lf 12148170915) (lf 9298185932829023305780) (lf 12148170915) (lf 12148170915)) (node (lf 123709085556881) (lf 1022413882503069718) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023603) (lf 7674728328156437577760) (lf 2023603) (lf 2023603))) (node (node (lf 963870385950048390) (lf 1135024762902249558) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126004372998078634) (lf 8855401027962940342330) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1126020867820241050) (lf 1022438074040942648) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2089213) (lf 8560226106682844512324) (lf 2089213) (lf 2089213))) (node (node (lf 516123) (lf 963872580610506796) (lf 516123) (lf 516123)) (node (lf 125907840311491) (lf 9371927887421373104206) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709622460577) (lf 8117243010447808053262) (lf 123709622460577) (lf 123709622460577)) (lf 3260741))) (node (node (node (lf 122887) (lf 113258757996588) (lf 122887) (lf 122887)) (node (lf 3020251149) (lf 9298239972726016966702) (lf 3020251149) (lf 3020251149)) (node (lf 130305886822541) (lf 1022399588180606988) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484325) (lf 7010555464011580047382) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957263) (lf 1026922978548154426) (lf 5435957263) (lf 5435957263)) (node (lf 101716973625493) (lf 8265069186607118663734) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569923) (lf 1022435873004388378) (lf 14698569923) (lf 14698569923)) (node (lf 2007221) (lf 7969786163542802956324) (lf 2007221) (lf 2007221))) (node (node (lf 10805780629) (lf 1080987063388209157) (lf 10805780629) (lf 10805780629)) (node (lf 516155) (lf 9298194943326812946490) (lf 516155) (lf 516155)) (node (lf 139103322218715) (lf 1022438075651555408) (lf 139103322218715) (lf 139103322218715)) (lf 3227913)) (node (node (lf 11476967587) (lf 1008919572671741996) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 1135024762163740756) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307766132901) (lf 6493992582353198022670) (lf 130307766132901) (lf 130307766132901)) (lf 3211609))) (node (node (node (lf 1646727) (lf 819750798618968110) (lf 1646727) (lf 1646727)) (node (lf 105015240155279) (lf 7600977391653600460852) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912858300559) (lf 1022401787338113038) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194287) (lf 7969930271034297679894) (lf 16175194287) (lf 16175194287))) (node (node (lf 14027202705) (lf 963883579015348302) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855638) (lf 8855446061760190873654) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 1022413883442593828) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783927) (lf 8117396151526836600880) (lf 17114783927) (lf 17114783927))) (node (node (lf 981886983751221386) (lf 1144040758250029158) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015844192430) (lf 8855401037858544992332) (lf 105015844192430) (lf 105015844192430)) (node (lf 8523620431) (lf 7674521151578461880332) (lf 8523620431) (lf 8523620431)) (lf 3277077)) (node (node (lf 1026919682362613892) (lf 1035947767908483116) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5973286981) (lf 1135039055815114836) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498697) (lf 6789077440436839301140) (lf 57731273498697) (lf 57731273498697)) (lf 3506533)))) (node (node (node (node (lf 286731) (lf 3506547) (lf 286731) (lf 286731)) (node (lf 3825541159) (lf 9371765740242601426990) (lf 3825541159) (lf 3825541159)) (node (lf 13893214411) (lf 8855446081551400173658) (lf 13893214411) (lf 13893214411)) (node (lf 892971) (lf 7231952420594004721684) (lf 892971) (lf 892971))) (node (node (lf 11476885643) (lf 981883683739484212) (lf 11476885643) (lf 11476885643)) (node (lf 132503030849705) (lf 9298122882434240004148) (lf 132503030849705) (lf 132503030849705)) (node (lf 114912858317001) (lf 1022418280415428628) (lf 114912858317001) (lf 114912858317001)) (node (lf 132506789224625) (lf 7674638256163890004000) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 810731505810817156) (lf 138547391594580) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107974297) (lf 8265069188806141919290) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564384921) (lf 1022424879364341808) (lf 14564384921) (lf 14564384921)) (node (lf 2072827) (lf 8117540271112959230008) (lf 2072827) (lf 2072827))) (node (node (lf 270363) (lf 1135006070465789996) (lf 270363) (lf 270363)) (node (lf 13624729795) (lf 1035941170838667342) (lf 13624729795) (lf 13624729795)) (node (lf 53332555800657) (lf 5903624714399380570126) (lf 53332555800657) (lf 53332555800657)) (lf 3457327))) (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 15637815465) (lf 8855364992568851546158) (lf 15637815465) (lf 15637815465)) (node (lf 51132458639373) (lf 9298194964217533874272) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194661) (lf 8559982887014198624278) (lf 7584194661) (lf 7584194661))) (node (node (lf 5301985295) (lf 1135007170581987382) (lf 5301985295) (lf 5301985295)) (node (lf 12282388627) (lf 9298239976024551850036) (lf 12282388627) (lf 12282388627)) (node (lf 8855446076609906966728) (lf 1022431474689376278) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1859763) (lf 7674737335355692335136) (lf 1859763) (lf 1859763))) (node (node (lf 3825410071) (lf 1026940570734198874) (lf 3825410071) (lf 3825410071)) (node (lf 483381) (lf 8486484160886587736122) (lf 483381) (lf 483381)) (node (lf 1810525) (lf 1022431477373730878) (lf 1810525) (lf 1810525)) (node (lf 17114734817) (lf 8117540284307098763344) (lf 17114734817) (lf 17114734817))) (node (node (lf 516111) (lf 1080966172666970156) (lf 516111) (lf 516111)) (node (lf 1026930679425286276) (lf 9298167932724164952142) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 827491) (lf 6789095451536813932558) (lf 827491) (lf 827491)) (lf 3211591))) (node (node (node (lf 1171591) (lf 123154228576300) (lf 1171591) (lf 1171591)) (node (lf 3020201997) (lf 819754093865517108) (lf 3020201997) (lf 3020201997)) (node (lf 8707800064226900869260) (lf 1022408384273760268) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211047) (lf 7969786155846221561878) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288604689) (lf 1144016568860000314) (lf 3288604689) (lf 3288604689)) (node (lf 1098979476296319140) (lf 1135007169977679926) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 51133264076869) (lf 1022408385615937568) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023543) (lf 7674728330355460833316) (lf 2023543) (lf 2023543))) (node (node (lf 14563942553) (lf 1135030260326170720) (lf 14563942553) (lf 14563942553)) (node (lf 8523341879) (lf 9372080998813587701818) (lf 8523341879) (lf 8523341879)) (node (lf 16980353243) (lf 1044959922884509788) (lf 16980353243) (lf 16980353243)) (lf 3178765)) (node (node (lf 8338730055520019054755) (lf 119852807913516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023109831) (lf 1080983764853276756) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003056068993060733092) (lf 7305703364793423233038) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359067))) (node (node (node (lf 1646725) (lf 95666437783598) (lf 1646725) (lf 1646725)) (node (lf 105015105872015) (lf 8855355988668131672116) (lf 105015105872015) (lf 105015105872015)) (node (lf 936862535504150670) (lf 792711606386950158) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17114718415) (lf 7674566195271317061658) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812111379) (lf 1008919575289135182) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 9371972910223507357750) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 1022425978070679588) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023657) (lf 8117423173124600873008) (lf 2023657) (lf 2023657))) (node (node (lf 10403094669) (lf 1144052852743716988) (lf 10403094669) (lf 10403094669)) (node (lf 139650796011694) (lf 8412697194487219961932) (lf 139650796011694) (lf 139650796011694)) (node (lf 8523571287) (lf 7231844329804901122060) (lf 8523571287) (lf 8523571287)) (lf 3211543)) (node (node (lf 88859811084653856798556166) (lf 1026943867054456876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159881) (lf 8412697199984778100822) (lf 7047159881) (lf 7047159881)) (node (lf 62129454227497) (lf 6493974571253223391252) (lf 62129454227497) (lf 62129454227497)) (lf 3457383)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 7046766629) (lf 8264979110216524578862) (lf 7046766629) (lf 7046766629)) (node (lf 13893198019) (lf 9298185953719744233562) (lf 13893198019) (lf 13893198019)) (node (lf 1958125) (lf 7231979442191768993812) (lf 1958125) (lf 1958125))) (node (node (lf 42334217707533) (lf 1035926879402246196) (lf 42334217707533) (lf 42334217707533)) (node (lf 131953275027600) (lf 9298140896832749518900) (lf 131953275027600) (lf 131953275027600)) (node (lf 123709085573321) (lf 1022431474555158548) (lf 123709085573321) (lf 123709085573321)) (node (lf 974899) (lf 7010591498306157215776) (lf 974899) (lf 974899))) (node (node (lf 5838921751) (lf 981902375437156438) (lf 5838921751) (lf 5838921751)) (node (lf 12416622761) (lf 981886979388637242) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 990888681689284656) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 8117450202418946539582) (lf 2072701) (lf 2072701))) (node (node (lf 4228128783) (lf 963870381587218476) (lf 4228128783) (lf 4228128783)) (node (lf 1613893) (lf 8265105228598277226574) (lf 1613893) (lf 1613893)) (node (lf 12986944727638820388896) (lf 5903633721598635327502) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3424567))) (node (node (node (lf 172037) (lf 95666571690028) (lf 172037) (lf 172037)) (node (lf 3959808043) (lf 8265123225404600696878) (lf 3959808043) (lf 3959808043)) (node (lf 112713566560397) (lf 9372081019704308629600) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501029) (lf 7231844335302459260950) (lf 8389501029) (lf 8389501029))) (node (node (lf 783705509597364358) (lf 927843786745823290) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1482805) (lf 7600896327959819272246) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906933904) (lf 1022405086678351898) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8389566565) (lf 8560226086891635212320) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972893717) (lf 1135026961187028999) (lf 5972893717) (lf 5972893717)) (node (lf 8389091381) (lf 8412724206189379584058) (lf 8389091381) (lf 8389091381)) (node (lf 51133398294605) (lf 1022431477776384068) (lf 51133398294605) (lf 51133398294605)) (lf 139654890127584)) (node (node (lf 794657) (lf 112155823800364) (lf 794657) (lf 794657)) (node (lf 56630687948871) (lf 9371981930616901648462) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859779) (lf 6493974567954688507918) (lf 1859779) (lf 1859779)) (lf 3490125))) (node (node (node (lf 204807) (lf 126452763508780) (lf 204807) (lf 204807)) (node (lf 26941189316623) (lf 7527109350565335220276) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 1022424876948422668) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 7231979443291280621590) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715087) (lf 981896877879017548) (lf 10805715087) (lf 10805715087)) (node (lf 1098979476296204436) (lf 8486466144289054965814) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 102762974726248130400632900) (lf 1022421579755667488) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798679) (lf 8560081975002093977638) (lf 7986798679) (lf 7986798679))) (node (node (lf 6107389979) (lf 1144037459715145824) (lf 6107389979) (lf 6107389979)) (node (lf 4228341815) (lf 963882476215369804) (lf 4228341815) (lf 4228341815)) (node (lf 1135030266232520908) (lf 8117206980551277395980) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3293453)) (node (node (lf 88255274414891845003001860) (lf 981902372551442476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489772093574) (lf 1035951066443415636) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798886) (lf 8117396132835138928654) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539291))) (node (node (node (lf 1384601) (lf 1080959577006932014) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651726) (lf 8265069185507607035956) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071970524325265550) (lf 1022424877082640398) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129856913489) (lf 8117360110635189665818) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161191059) (lf 1135020364855738446) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 9372080996614564446262) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 1044959919126413348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007257) (lf 7674737344151785357360) (lf 2007257) (lf 2007257))) (node (node (lf 14832378005) (lf 918829986595848236) (lf 14832378005) (lf 14832378005)) (node (lf 4228325425) (lf 9371927886321861476428) (lf 4228325425) (lf 4228325425)) (node (lf 1040475) (lf 7674584201973245181964) (lf 1040475) (lf 1040475)) (lf 3227941)) (node (node (lf 100617059360931) (lf 1144037459110920236) (lf 100617059360931) (lf 100617059360931)) (node (lf 15638012103) (lf 9371927891819419615318) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404901) (lf 7969714097152671875092) (lf 132506789404901) (lf 132506789404901)) (lf 3391851)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 7600977388355065577518) (lf 11342766245) (lf 11342766245)) (node (lf 14698504331) (lf 9371981937213971415130) (lf 14698504331) (lf 14698504331)) (node (lf 1958115) (lf 8560172037099036901396) (lf 1958115) (lf 1958115))) (node (node (lf 9887797121270128132100) (lf 1144013270459334708) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3691421747) (lf 8855446060660679245876) (lf 3691421747) (lf 3691421747)) (node (lf 132505178595473) (lf 1022401787874983958) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007251) (lf 7231979448788838760480) (lf 2007251) (lf 2007251))) (node (node (lf 819738705199775878) (lf 1026938371845161046) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4228341787) (lf 1144016568389894202) (lf 4228341787) (lf 4228341787)) (node (lf 121510733439131) (lf 1022424879901212728) (lf 121510733439131) (lf 121510733439131)) (node (lf 14093884496544902529086) (lf 8117540274411494113342) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228079639) (lf 1144014369366392876) (lf 4228079639) (lf 4228079639)) (node (lf 97926681079912863791333380) (lf 8265123242996786741326) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305041) (lf 7010438366023221690382) (lf 15101305041) (lf 15101305041)) (lf 3326265))) (node (node (node (lf 1220741) (lf 102263507337260) (lf 1220741) (lf 1220741)) (node (lf 12550758563) (lf 8855446057362144362542) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301325) (lf 9372081023002843512934) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389500973) (lf 8117288050842128351254) (lf 8389500973) (lf 8389500973))) (node (node (lf 1187857) (lf 963872583764852794) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 8043699250522946633782) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107603027) (lf 1022421579353014298) (lf 6107603027) (lf 6107603027)) (node (lf 7852564533) (lf 8560036937906308562980) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893333) (lf 1026943867054456839) (lf 10268893333) (lf 10268893333)) (node (lf 1024045) (lf 9371954898024021098554) (lf 1024045) (lf 1024045)) (node (lf 68725987057749) (lf 1022431477910601798) (lf 68725987057749) (lf 68725987057749)) (lf 3547567)) (node (node (lf 123156108083344) (lf 1080976068271767596) (lf 123156108083344) (lf 123156108083344)) (node (lf 98531217821735768226848774) (lf 1008923970718318676) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304280644) (lf 7674566188674247294990) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342673))) (node (node (node (lf 79791760605869320014184452) (lf 138547525812268) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169870) (lf 8264979113515059462196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436465167) (lf 1022438071088152588) (lf 5436465167) (lf 5436465167)) (node (lf 7449731119) (lf 8560145016600784257046) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456909) (lf 1144026464464650316) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 8486484158687564480566) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401671) (lf 1022435873407041568) (lf 5973401671) (lf 5973401671)) (node (lf 2023639) (lf 8117450189224807006246) (lf 2023639) (lf 2023639))) (node (node (lf 14698111115) (lf 1144039658604183652) (lf 14698111115) (lf 14698111115)) (node (lf 105015911309487) (lf 1135019264605585484) (lf 105015911309487) (lf 105015911309487)) (node (lf 794715) (lf 7674512144379207122956) (lf 794715) (lf 794715)) (lf 3244303)) (node (node (lf 810740302977712260) (lf 1135024762163740716) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436416071) (lf 1135032458745249876) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394278) (lf 7969849201842958352398) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375461))) (node (node (node (lf 1138699) (lf 819754097153851444) (lf 1138699) (lf 1138699)) (node (lf 3288719405) (lf 981883680853753908) (lf 3288719405) (lf 3288719405)) (node (lf 62128917192783) (lf 1022438071222370318) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510795824) (lf 6789140497428692369440) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013756563) (lf 117656804573268) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 8265060181606887161914) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 1022424878693253158) (lf 53332287348821) (lf 53332287348821)) (node (lf 1908921) (lf 8560262124484747264048) (lf 1908921) (lf 1908921))) (node (node (lf 990879889287708812) (lf 1135002771930857516) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 466977) (lf 9298167931624653324364) (lf 466977) (lf 466977)) (node (lf 1040463) (lf 7674638245168773726220) (lf 1040463) (lf 1040463)) (lf 3211559)) (node (node (lf 6715398561535624495238) (lf 1144040757645852716) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564335817) (lf 9371954913417183887446) (lf 14564335817) (lf 14564335817)) (node (lf 15638257833) (lf 7231862348601457147924) (lf 15638257833) (lf 15638257833)) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p26387 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x173e2d985ce8bbf16d42ef45dd8b6a17720efc04103bd079e02081e683c701040f141e5808207921d6c04307590eae02183aa8763010c1d843af80860eba1d9c04307650c9e38a832686531c54194432b8e2a0caa2e8c5b30ba11c6e387871aa087013c8264fdb8e0e410a012c0410049172e32185ca9e8f1c4c7ed47f580a61fd2523c0431e8d023605b808b011a18b2500c05f020e1d8c3a2497f94020a0c142897e9403291c13f8a00a0b30f542db83910d65415e359810320a141563138241047e1acc829c4c3098a00ca828c62720a1405e09b803b202d414631280931f79413e0c38181010e02a2826c0db08ce412e04680b8a09308ec1af8276a08f013c0298274a08b15ac2bb8c10a0871c2c3848c249fcb1b7c33285b50bf63f92820c05509e540fe2d785b1187140e618a9038a077046c81d50198a22406281ec40f08e540ee28784f2a0730c4c03e402580ca00940f1430580a2014c18245d78b62196c36c81eb0bad40de45a854311751e363c6825ca04316d48105035869e0d244504787900e1e1a819c34f107940c601e8043094a1152817c03f008240aa816c03f008221fc815c6c71eb140862fd86dd2041405e2699016a053139c3595027913640963639024926b15dc49a501f84fe407a812c03f00820a8c812478990521e22812c31105a5408e1058d08a027017c80980a0a04319842ef501f846a09722e5c5b30d8a18042e547e5900e1f922eac6570ba91d1e408874700bd3ff602f8ffd03a940763f18813103d406e13182008edb20543b650198a2601f2800c14d2001202e40e880b0d311d263a4805ea02f405c08488178f8e1d8e40b8762a02f0f9c284501580be0264809c7510e89404629a901096db2f242a18b6ca02314ec29c8b5a8adb15b42ac855b0aba2e722b6d011176215b45ff50118ade15cc5cb500f973e15e45f6500d97ee15845d3500b8ac6159c5ca4b5fa0162d7c5bf853717b52d7e298853316bd402e6088b750a7a2f42256c4ad00f9402636886d915ed1e5e4098796a00f1afc406c813101a1a623adc8150eb540161b582728ea3205c3a85003829e4006071807c9fff039403e4a61867a0ccc5304ffd8eea1d123a4c74902121ff43b34ffb80be12347fd87468f930fac09d85950a1212343e48ffb90221eea3bbc8110eed3fe62bb8c169fef036c03e4ff582a201f27f9c4c107220f427f8c30505fa03e40a181209fdf084c0ea4fe38e2614a429386211fc53fb607281bf00f212da7f5c2b305623f1a7f4c0e3037d1fbe40387ee9fcf09fc12f4fe5879e17727f1c6a50e493f8607384b900f60a6a7efcfbd0c593eae2d88faa9fbb036405c4fdb8c4a1ab42954fd9876e17527ebc5e50cf93f26207844a9e831c547a0832b1e860ac41598fca9f373e6c02f4f418e2a18ac11f82411e811e6e408879a8ff31fe430a481b8e2a1ac415882b31f9214b239dc73b10353cf623e867e8fb71c5411d83630ce21c94353832c8f9f20a43e7473d879e3cf227cc73d0fb50a5e07c8126852b0a5c039829489e713e435284f28e3f197438486d506ba1c7a7eac41b082e00ca3c8c7090e321e447e84fd3879e1ba42f0847708da09bc06d80b69fa31c2436886570e3d17662d885d89f9f16d433583cf0dd217823fac5b50b7208023a0c7410fea18523eac73d0fa93f3638a871a8fa320743e84fcb883e3f2620e80329f8f105420880329f8b02441c981010065209e31a88270e821ffc7e1c2850cf93f062f285d69f7f1fb44164fbd8b6e16e401947b5900e1ed27ddc67d1f73206c40e88009f6f3d143ff4fb58c6a3eb433e878910521ffa7d9c6511f631c2438f4faf850a19fa7d0c6490c591e467d088268e7f1cfc3c8478d8f1a1fb640987ec9f5b08d4140825c8fef1fdc30a4fab876e17627d4c6150fa6201c3fc4fa7828a047a7d2c4c109f53e8e3e78fa1905220623c7c8070f1d3e7e3c78807105d3e76078810e9f371ff43a44f9987120f4a7cbc041043e07140f142d785da0c6a166c2cd0d420b5a7cac0530442098c0ff4f938982149a07ac0f701ea1aca7c8c2a5064d3e3e08f86ed02413e3615182fe9e7b1bac79e4f8b87e611a42594f898d4e1ac42784f879f0e3a2410e8e949f0f086410d8e9c9d773e1c75d83ed1d653e1e1f783eb1d6d3e1601f814900f93e0e0e281e09f031b1c1684f7f9efe3ab41f28eb684d709ac19281cb04853dfe1f683e91d4d3df61f883f308953dee3358f79881e18b27bbc21b042e39f2000c00f000209240ea4f7580a6088c03e4f7386ce19c41b54f7180aa0fdc03e4f6f8b6a1c4437186b29edb0c6c7b5c6c705a93da60b482d49ecf05d416a4775902e1dd27b1c21f1ec53d960a681be9ec7014c0e282029ec30044002800100be0ee43a187ad902a1eb2250c4a100f93d7e200807c9e9f1c4c7a74f5d80e214527adc67308ed3d2e36f850d09e112d626087131e9614b420e83d2895f12bc03a84b49e7f3cfc2964f59854a0b527abc5b30b953d5637686b28f4b1cfc3d24f53874e00ca7a8c71309823d3e20c85249e9b1c4c7a5c419098214b27a4c7090cba08d438f861510561fde40e87f69e8f0e241f886c5075d3d1641488269e8714ac358832a9e8314ac79fc4c7099200ca79ec5b50cda07f42f04f3b871e0f6279cc6e70e493cde327865317653cd603880770535) (q (ReplayFast.packedGroup 6 0xe761ee8387021244a41ce51478ba607ba3c1c5d303de0efc3d987829ef30ebc1d586491ef145163a681ed04a602da342c61d0c561142340c6850d0218b28a1c2c7021d450636685d088eb1ecc3b8446f88de11d289fc6690e4944f61a9834506962af23d0c39d0f421d6289dc0e7097144e621f84b8a26f038425b513580f601dc28a5133860612e2866c077219944c60a781bea07b19bc81e512f8c2e1884228512d9e6a06fa895c079037d44a63d0876aa24f01dc0df4fbb8c623eea892c3e30e8d448e03d829888831bac33681fd0bbd10d6365871a860710d4220862c85f70c0c35382faa24304dc07684e3023117162e283aea23f169425c50fd81aa43f288ec0ff0d65446e0e481e2a233166428a477b820e003404c47578ef61d5a88bc7530131445621d83aaa22703bc08451118ec60422887c00d01351da63bd8768a21b0204058510b835638d2884c08501aa02e2883c6af0d460c02882c22703c53eee7dd8718a2070b4416a9101845207824c7ca630662263a87fc33b065e26c287ec08501512f5e059836c979b43f45eb8535179943f629f8539181943ee26084f4a1f3132c35950f793560cfc59e50f5867e269a879c0c501863a3a878c0d1018e36da6ffc037007600e46ff50ef87d63522876c22d21b543ae6a08d050ba63532874c4d10211439e1768124a1cb13846574fbfa0a613d22eac6d11fa23efc2ea50e38d4e1ac427a50e1810a02da40ac3f11029437e0e081d4a1bb32741608cf687533d5c1d48814a1b7099c06c829293070cfc199833d13054366021803d089d3d5638a82ab1ea9432e15590ca9e873d0c13b50d78282049286ac66b03f61782869c66b0c5943460ce8dba96cf11ec5b350cf85560bfa866c0710531432e1af823b065943262058432a18f3e6c3e58504a18b0aac1af905ca18703e409050c1862242da85fcb1308f62c0a85ec2ab0d6542ee18382d0a17319ac37483cf0bb91afe0e986bf0b8142de1518f80a16b0ab410050b385460c4416750b181920282857c67106c61c92856c39b0b8542ae15290812135427631e909c94f729bc23d8a7aa1530a9482a8f908c2b1cfc30a50a7a0aa0caa83bc66b20ed42963668f56a147021401950a18dba178284fc13f023d427631f89bea1370a9419450998bc6177a84bc0af0cbe097a84ac127052e03ec1945093828a0492848c22304093f7e0b28163064a3f7a847c0710971423615282d0a117050408f5089889a11441e483c5210f19241d7460d8c1a1c627a0c1611e814216339862ca1070a943595081865608ec1b7507f90561cec38c507d8c6e1adc38c507b8aaa1c6a83cc08b01793fbe2098feea0ef0f3c23646fb8cd61a7c34d83cf0bba1bec2785075871a0eaa839c1c903bd41c61c483d0a0df18e427f86bd097a14f41cd84d708621ed43e1506d8cd21b8c1fa84030bb941ae11281fe8fab0f1479f43a98c920ea47ab46998faa1a62834c089016d419e07c90658286047a831c2310c154186116831aa0bf1d143be81eca0bb08ec193505b811202f22a3c5471ea1207631c881ca09b02247ee501b811202e2809c491081e11b2800c63d0e313f4e20c8fd29fe308bc03e4fef8a8a14927ecc4c11fa715242924fb5845e182a7d6c0f9023d3d0e06b807c9e7f13cc27884c5023d20a62608524903b0e6c2df446f8c4211ba40ac38907a9204e3358fd2902300d4809408d809e0232182c3051fe1203e1408fb490131c4c79f47c981a21f22403c6d71fb112d602a84b4900b1c547a145d58b6217523fec05320351fee11690008ff300e47f742d782860b5a3f9c6551f59000610980008fe3037c14d45bf8b5e16fa083c037020d075e01c81d683ab00e40ea439f80760e7a1cec03b0739027601a809c813f00d404f4099806a026204dc0350135028601a80a08233012408c40b1808e02c20f7c04b03dd07c602581f083db012c0f643a180760e82084c03702110eee02683ba877b01341de43b9809a0ee21dfc04d077d1f8640e87e08e9720a43a547e990521fa23b9c8290ee51e9e3fe87a68ef31ff43bc47558ffa1d523eec7fd0fe11ef63fe87bc8033204400c476590221d923dbc7dd0f6d1f8e40387f88fb3201c40247c190261f023d5c8130fc51e863d087aa8f9b1e843e647bf8f421efa3d9c7a10f651e063ec87f28efb1f643c0477b8fb21dea3a6c8150ef91a6640786988e97202434c46158ff6185202fc74d00bd1d163a5805e8e871d1402f47398e86017a00cc73900313f0632785b11f811c6638387188a371c2c28d45c18b5e17022e1c5af0b85412e027904a9f4f01447d34fdd809e3f72818c64520613fce02a8ff29f1f01447c74f9d807e3e727ccc0551f310a5e02882969f271c4c7c94f918e2a3e427c1c21f1f0509ae047826a83ff014c0ff420180a60802101c0530405081e029820687ab01541ea43d980aa0f621e9c05507a50f4602a83d087af01541eb4f3b80aa3cea392c7110e493ce63888f38840b014c10241e180820782294c7130a51149e3898526865b1c54196452d8e2614b2292c7130a4914ae389852a839f16e40e743958b6e0e5205ec04f017917862da85e082430144090412380a2048a093c051024d049602881248177013c05d40b7809e02da05cc04f017102a601e80a8821f00fc087411f80a2047a2e6c5b30b99) (ReplayFast.packedGroup 6 0x460a939c2a924e53fae7e38feb02b20caa40bc137102d4a2e209854d0a514a2637585e0a50f05a40b780e89feb08b47fa4795844e0a6a172c80b0f2a0b92942c085221219cc05b52838ce641a2940c04902621d1a852c1df214a0782008c011016149fe029803303f6047a93ec50b09e549ee3398470a1d303bc09b90e8a4f30364834527784da18b293ac6df09f53d7e1178f5e811f0244047862ca4e70a9c019527181c2061a0b1c80902c600ca937c63d081614ec2184fff82823ffa841c715210549b62aa8434a4d705740ac8fbca4d310242185267850619f2932c3f307a509e613c8b9d0aea2fda13cc57b0ae22e9a138c2790c4609c2931c65504bd469632391a4a10f421c228444d889a1144324919ca4c320843f285c2a4bf0aac82e525d81ae406a92dc14305da047a92cc3ab247a0e2c23652578b7a2f0292ac5a7037d1e0e05c80b708ae094c3c1511d87a248bc1ea410182024472928c08124a1494e03b8073037d4946060809aa49f07040f6524d87ea01f2925c3f308d60f42924cf9b0f96141a923c4230135444606d9110a48b19d425752438dee1bc407e511188d602e223ac11908ea0ef23e3c4570171141628291110f8d49061fe83aea47f0fdc1ea523d87120fc41d5523b87f6145291cc0cd0856026a91bc083013548d63728b6ca467053c06b81bea24b03f4090510f81e204823dcc04d22490b2600e802300f90b0e16482c30d650b2e3dd87b90eca1d448878106858b043c16282cb0d6548c61c4881507a248be33585dea22704cc8895195843e46527cac2f71f291d2601b8748a45b0e1c2e983baa23f10f43439010a1870514861501187fe447a5b6c66f0e492d7e237840f08da44bc33990e096b30e341d847578eae2d7c5b6853f0a822d623abd01116bd027e04f875721bd48ae07782bf020d0276125809ca45300c41e58200a44f012c1f185d30e8a07c63be81f0902f042440b8502a44b03e47d34f5d80ea3d72911c029016d075e10581c103ad488625b84b10c8a114a7afc0e71ebd44561fc9114a43f322c2e98c94a43b316c2ca8c5ca4370dfc1c08d0a9a3b0dfc1ba8d1ca43302247de5217862246ba90ac05100a6441a8fdc5b30b6e0ec40338061122a23844b6896112ae12e48e251b180ce018425c91dd2361323e8fd8ce90582323a909c0c318f547e61ed91f923e5484633c8cdca41f321c09b8cdea41b0af409a810683731d4c0dc8746a3ef040c7de51f3a3e634f41f28d48a04747dc8118cf6a4170b0486f5209827604cc64c520785de080a902c0d521c146c68d88956a4070324900c083013144162d985b9220947fe06980c518f547f61608a82a3f70af415d8c88a3f3167c89c51f7842e084467251f5807600e467651f387da0fa469b4ffd83823ff28f8c42b102147be06480d118b51dee3a387430ea61d8c3bd51ed888a0ec28f5c0370076324a8f4c0d904ce0a628f3c2c7235d47966a485951a99478e025804718d947868f08d1b041a34228f0c21b042233e28efd1dd19be162466e51dd8b1a162c6a251db992a138c64151d981de405a8ebcd4723ab19e468c4b8b88b6137c5c551d39922134c69551d187be1d0a8d7c5b30b7246ba8e7cd231a3e10ac62951cd8b7a33628e5c04d009232b28e4c6a30d5a13d28e3c4d5150546f62c98ce1237a337a2c9d1c70b2a164c6a551c79a8e16446a241e38b6616e411581e2a38b120c1cd8d36a38716cc2db83aea3831e043a2443b88760fe41d651bf85b632828dec58f19b946ae01f91aaa37733dc64e82bf1a5146e62d985b517c22fa42f28be4929734a41c18d1a928b33a42de8d1e927f16cc2da893f128a17944a5513981c244e28dbc0e1096146d635186af0b6a16e403b815104020c028d9c57f172d46c6351861f0c4a1ab4028804f00aa13ec23b891d0af223ba8d7c22903c5403e38e856d201d46b666a8ccd057e321a8d5c0f3010e3ef28d4c5b30b6a01e403b860aa34f039c25b51a58d921c6a8d1c15f02b600ca8d0c56f0aba2c8a8cfcb210ac62cb28cec389075d466e20c8472a33303f408f51978446080a7cec13f1f3946560e281dea3270ac411f8326a0d7178483585dca32317441158f56943f120c23f8a1ea31f037c073844ea31b1bcc37c86b2a3170374228518981ae41a240dc6b11035461e315823f048220228c2c3611e711ede1cd87b6a3071b547d8518188261492403c5b1100d45fe0a08120a2fb3e8c28d517b828604928bcc071023d206e296841f103545de26084f0a2eb0f3c37484f0a17b1b8485e4f7b8b6a3dea85ec715217945ce1a78fb0a2e317943278fc2a2df086c0658099051a1d443c9516d8dd217728b5c2ab064d3f0e31a8fc28fcf1f943e947b78b7e10c43db87e6a2d317e438251678e221b9c8b2c2a30d65458e0e281fe9f9312447e447e18fc220028b0c14f22bf03940df515d8552042c16846058c92112c2298f5701c21814301807ca2b71a943824f8d8dc20c447c650a98e2a42a28acc53f0d721c628abd15722b2273c29a89d2a2b314c429f89eaa2af27444f1853913e9455625784b901b611da8a9c2bf03a9048e09180fd81fa03ec3595151805a00a406b8141016e07dc08f514fa28a1ce28a6c6170c42113a8a5d0a10c15115622a861b089910e622484390c59452615382ad063544a6158823f0655))) (q (q (ReplayFast.packedGroup 6 0x4a8c86286c70b4628141428c3d0d7a15440ac815d1712185434c839b0f1a39221d9c73307222acc36381150a5e28146208247187a18bc35e85af12e625bc5258655046a44cc2a88fdb184a2e2425f839b08161f8c3a087c30fbe136c2e1810503a23d621c8c73305bb0cec5024115848e1ccc61e86bd140a31044b9896f24be0cec55982a50d8e045414a90c504764a8c57b832b04c60554899815902ba3f6c61286150d320b745c4839102de1154073829b062e089c16743919eb2089c3ca84ad05350b7625f86bd0b5e0e6c29b82dc822b30f4502833b15661b1c15282850d7a25cc4b78581226630941c890c504764a8c57b832b02b205747de83b30c2a1a643eb8e511dea045408b8c090a163bf480b8e0d02d2065474947d78d8e30f43eb84d5099e334437f87011dfe382c2de82c71d8d334616882cf02de3e0c22a85a51c9e3b4c16d8ee48faf392408b8c090a163bcc2688e0702d21e360ca8e8c8d3325cc4b78fbd0476431436382a5140a30f438a8397233a1a647ac82cf0de60b141c68033039e07a40fc8c3f20123f048b84699987a18bc50281d11f06170c3d5880322e230fc36e866d0bc1185692d811f021a0b421d9cc3d17120ecc3eb4391987a281419d8ab30d8e0a94142862f0d7a292c32a823507221b8486083110216043416781d11f060c04090850b0e0a178c2e087e11f850e46525865512e625bc8998c251fb61b1c1528c3d0c5e16bc57b878d187e16d436e90830d320e440ac815d06de18548c98f91177600cc30e838d1f910e46894832b1fbe1874311862b20d646747be83911f920f4234ccc3d17122d643eb438b8c2e188422542e187160ec216ec40b1cc23b7c28d82e105ba1a623ebc39b0a6e3bd21d9c2a507622d641d98031210601ec0f086f3059d181632a867c848f497c8d2896f12e6310450286c50c6a181414a8f35218a08ec8998fdb184a0cec55982a525460cac134826704c605640ae811f19a230fc2d8864f1a2e355c123859b02e23d6416881db0de61f5a6abc2a5065605740ac86c50b661c543248f530c5a1bfc7f581db059d091e0aa84bf140a25bc5c485370816091c7d44d179ed206f40ee829a848f197c123816f1ad2355c0c88d7299a317e4637c6dd0bbd197e0c380df209d181650282850d8a25cc4b791331fb6309425f86050a5e166c2d185511712102c32f815502b205740b8851b0fa63344525833b15660a947ac82d12546076c379925b0faf3efc954465f8d8a25cc4b792c68c0b25cc4b78a05050a44cc6128fdb0c6a1b142d992c902aa056430282ab217a43145258655046a1f5c5c48d1717764a8432f80af18dd345e3248fc90922103c1d38451099605ac28585ac8faf12fc29b840b1a2e3ea2302c15d02b21b144b9896f06762acc15287d717123d4c37f82d1059e04340ed85c91f8e18127a9c6491eae3d4c2e650bb83b600ca3ebc2a515ee055425f86c50e2a14dc2058eef0a360dbc19287d70f4a4b34749838502d242ea966c6c512e625bc2d9837f1dce1bcc92d86b31ca2045c0c88c091ba6414c13792cb83b6073a964c97312de28148998c250d8a4b1e96382ab0dc23f7c95452c7867642041528ab299a31e3c31a8655046a1f8c931819919a142068408328a58b017c3df8486a57306247494eed8b9a173c1f883890c920eaa702ceef1c0a13447764a4994924ae450152c38aa61c6a92fc73324bd4b060a5810e879b01541e680329f533ea428d4fc18fd23f0235fc62f0bca45c43f086be8fd31fa43ff427184e609c4339901a9e1f05140904f09845e0a6a524c28504fe2922253c4a70a49384e7878e1309a63c2295fc4bf0a354af6073829aa5770e4c26552b9850626028d2c55323494ade1398fdd04f53e9e7c48fa709f54ad61a8834d141d4ace0fb8270a4bf1cb41a18351069a292c92f8af6a56345ac3118f38a55f1c2c25f880aa55b036414d4f5383b63d4a8c8c5d12322077a955cefd1c1a134c77a52a98ae23022953c34f23054a963a087fea54708ec7c8478d8cb60a0c3c652a1a0b602f4045832a8cbf197c13f82350c294a7e11c81f7039d3f2e31b86b70b810aa635882a91f9614b294ec5492535468632a91a0a5374a5c8d185270a52132494cc41f00654a5e263841d0a494a3601883912461129e356862c8943129c25052678216060284bc66508e518562068615212d1e360f5878d0bad3f5e1418fd6a26715247a04fef89823fba256c1bd030d12ae25584ac8baf17942eb50a781c244ca302c6c50c093f7e38a90a690271c547ef46298b6a204a048c629012141fe318907e8a0b04dc282409f8416027a913c211244d0b160a482c4a0ab1c5482a505980aa41628d0c63124cd467e8d0919e875319241d4480f8caa203a918c6692519460e32891829fff01447ff522b826a48aa04ec0cb013948b61f4922ca4170fc491851538416482a8a3c211228d443e10a91528f2b037c3ca413f827e443a94ac6e5215d437e10590dea36b05148da51438292450a403c659100d435637590d4a21b03048865293844e0782879c0c721e543c606990f0a1cf050c873509d8c6242723fec2210ff94a4611687f0a50b03549425163843e458a8cec3f123394a3e1fd91c2a27f1b8c89f507187e241c27ccc3f11f313e0e0208f82a51b1b8c8354091820202440b3507fa0fe) (ReplayFast.packedGroup 6 0xfc16a52f58dca1c92835c3cf0dd219ac83552f386a64ba2978c32d0d4e1c9254dc39b15354bbe2be8beca5cb4b4c4f9827f147d297e9728a5f067a2cf287bd2db21ed4bb61528161210117660f585d8a5d7152c38d4faf8c6a3eba974c65d1f6146ce0b0928a942f15f48d94345868a2cfc1a98a16a5cf4b9c2bf8577173d4b9e609857517614b96199832f15414b8e9718aa1067627d2971c33d25c30cfc4c652df87fa470a521c69f09f50d161a4834514854b761108292a5b70ccc96cc33113e94b5e209854d1051448e03a91228bef17dc349522180de010c01e80692442436282ec2a520b94b56249840f089d4b4e142828312f9023e080808f02cd41761b1905c861f0a8c086830f05a14b4633485dc8c0b0a0c30252cf8506195433f52cd808601042e850bb8b664b322e6d0bb0b994b3684182a509863f7c2e6815d03b6414a964c6e509e14b1e06b808c82271cd408952bf80c200ca95ac149021d4ac60b0823b09b5199e333836ea5531bb482a526984a60dba8e9c2a923231894359411587de4922089c1150e5a044c19f8a02a2b71b7c36382a520aa136a154c2a7055144ce33585dca19349cc35950898bc63f2a089c1150666044a28dc50b0dbe43ea089c1150e5a097c28d81129f971b8436383110e090e7e2de839e8ff3014c019451b822a1cb428d833f0ff1355e29c92be8ff343143fc451b86864ad411d8f910a35260636291908ff30d444c047cf8d3e456a34bc1891c8d136e152832a82270454396825f0226136a339c5490e0d136e08a872d09b516fe339847289b7136c28dc33d067e264226dd02f067e4a84431913284670dbc7c84113822a1cb412f81130466045439690c5067e2602206d1d31a610e661f3924882270454396811304bf0cfc4d941138226432411992a9097e045435c86310e3220643e788210fb21cb419e833f130221844e1899110c608ec152832b02aa15d428d89cb0ae2101c30886730922278433e8d5720ee070e4fd85e513fd044e1458289050a432411981150d7218c4954871910321f3c396833d07020df40e1811304be12fc0aa851b081a101c4c089c31396154433984910ae23ad423689e102d64222171c6dd0bb9070e14289b28227097c33c86b90c621c6440f87c1097e136c40c87cf0b02055420689810476044c43089c31322218c4e589fb0ce6355a089c81f0f2e20843f288190d723f2c2df8399090e1eec3df877703861fe486f86970012017c4cf811305c5432608a872d25520cfc19e86b90c621c6440c87cf095a05544d9825fa1020a944c84233822a4aa4396858125621ae4318871910421e3c14186550fb219fc8d085e3103e1f0425f88250f4a20643e790c904660fb425f84db0a36184c12f825d018e08449638199070a04f409a84d8a1931ae4318871910421e3c14186550fb246842f1881f0f8212fc40c87cf095a08ce37086b9067a08cc53286c706224304864870484670554155832b046649a2130c04b008e0982963c4bf0a361034309848704be1eec0238746a5630454954828304a61cb496392b10aa20cfc4e152c7822a18c4954872d0d721c6440c87cf095a0cf419f92c7136519de1cd8676a58f0554129836f21362642958c36f2561432627e90c8a5630a5477752a9822a1cb4297853925420cfc38389b2a5430cfc4f645e180a601542f04a3b93d209fc51d440d897e103294fc1c5060149b60e282008e9715240b08f928e0f058429341c38e0e16bc7e5874b0386075226dc0370076136a934c1a504bd497e3668fdea34b0d849585187900e1fa433e5141855a4a7a84cc4190a513f1e23e9268848f1af43198247103919de26d8fc7020a02540be41158e661cb408a9099228110c61cd86bd0b5e102c29b86330fca1ed43f1881d0cee10c2859c6c7216545063998b4ea193041426c50bd89a63ae284cc3311409402626086b29f8f14dc86442af855e00ca7e0c673083218b27dfc3af08a93ea6325926c9efb19cc2364f538caa1e3c3ec87f31e0e3f0a79ec78f0fb2097433e8f0783d24262709c6690dc6177a707c0f3021d12b629b84ac9b3b383c6ce8e12881b103428d4dc59b8a06ac72047df881e1f7a77fc23903f2073a226c45507e21132772c16701e6061a770c67106ca3ce276fc44d014e029405b4427884e19fa2e6d1410b9a0ff41d54ed3881e1142752c02f02cd3a5e19889ea9cc30e041b98ea48b8714dc2e14e4987023b9a722c07700e20a4a71bc0df0151045639a81149c3339a40d08e309c2b08b414941158e5a04526decdbd035638da6e0ce3d03563702708c0f924b5383e70984d109aa3c1a6e1cdc3035638fa6c7cd691b1d367670784cf1c21363e71981ab1b7135a60ca81991b39345e6f181ab1b1d334608f881b80e241a2409c6531e791f9e0c88e468fbf124423947d7832a39123e1d18710360caa293c5270a521ac4315832a8f1b1b347a9474183323732223c4d51c3110de21b84470c591a66773837f1d25170e35e839b0b8612b625f84ac8c2b1b7c27a44ad8816146a1d9cee107023a5a1c8c4d51c29091e3f0867c822b091c399896f187a25cc62086bd0c5e0454297839115660a9436383b304764a8c1958155095a09a430a8c25097e15440b88b891eb20e6c20581d10a36170e3f385c28c2b1514290864d102512b6152823b0656)) (q (ReplayFast.packedGroup 6 0x11b413c47f98d3a42343578627065603cc02086a30c3216e42db870502e21c6c39b850b027e05743fc910694074d7c5a68a0315624d9c31386af0c321a745f4832b211a05c438d5367a6ce280e19d8a0297d31cdc0898be8a6d316cc2dc8faaa6cf0c44558536599ea16f469d53638c4a16cc30c85b707f24d8622883b0a6bf0cc4501535d88ae02ea90cc0f924314d6e276846c9e87187c3138f430fe94d6608991b8a6af044c39b53558cd60f3c944535387fe12da854c6c725ee42a29a8c0e31c293fde1ff8ff6a69f14c47645343950e2f944ea8be90d7e2f8243bc27f050a21da999d333134615fc9a15333a69e4ccc4d4534f8aee4d0e08989a4a6673d444d29351134d4c46303860900f93e9e34d869f1f4d4c2e248846ea4eb015402884c124e93f9e37284c11f4d2fee337840f08ed231603380630a2922f6462853f11792c9e1fa83ff08d917ee2fd82e2962708d47f3472996261ca45fd874b164d3e9e028805509f52c9e593856b0afe4be45d646fb9e9a130498886fb1ea92fee3948b13164e3e9c2be856b17f53e9e3948b1302c22c9c4a4857d0afe2e625f3c6a71f4d2c9e0b08b268a8b15142488454964f25ac4b687c296271ca45a68b130ad62cea589c5490e522d34593857f16252c9e3948b4d1ea215f45934b4b8d8a17e433447298e521c9c5a5833f135d1ca63948be70aca149c0b08f4d180a0cfc4ee4be78e4e25349998c32929b05844a4c54921311ca638e930b268615a44a481610e5230cc0898be68e531ca44a687c2929325243948968a6874c2c2b4872d26670cfc4f9530b8a4e2ee419f89c8a5eb16247504f8b87e63e2c25984650c59427e078909ea49b0154926475fa5f6188497a43bb89824c42008c05f0e8e1ecc3af801107750b9614f86c106120b92800c53b20011b5e1f983d48cb31b5c32c50c98d8e1c4c312841f2191464638991910a59474e363871309821b948e992faa5bb07ec9444f07898e132430d8f06a4df16bc9855263814a114a1acc35923053eae11581e08cb319647d551c1810e00ca804c713201145e6018807b075d45663638041007e0b4a806c6c722ba042c8808f589e3715b48064629881e18a2783c41f082617323b2c58d1e3519a6371866925a24ccc2ef40578caa18c438c88210f1e0a043f98f071f7500663b2801900ae041a7fec04b1ff943560e382429c8b391440e501d8aea30927dcc0d904ca4b725d3c569174d3e8e2b38b0c9c8b4074981435d86ba4c4a5a4c5770afa2ef2321c4190c852d1e31b9158848b184c122481fa64a0f3c83b90d5023a3f5226bd07d103e1f0441087b5097e0e6c937858909ad2ce603a912a965f0a049314b259f72400233dc5e50cf519de25f8676963718c48ac4b11895a3e8c981460d8a721832580c3c909f510ce7228fe8848b091421945f3a38217ca2a3c1b1168e151c3938b488a8f15ac2be857f0aee2ce45928b110a8e2cba50cc54d1ea106c658d8b2514322ce40d88b0125ae157c5974b458cde11b258dca190aca2ce250cca19164a15f49a14a1983622c047f78b2f0aee4d0a0d8cb1b03622cbc2bb855f02262ce23b9c3f507a906c658d9303104613e440c877310421f642a1863d08464d3c5889353167206dc2b28b251e9a13040aa815b0ad62d2433786e5246a0d0c9aa859709fa4b2427a83c502221cac0d88b4501564b3c8cd8a1909723b848bc53559672120c3958b44a6a72c6c2a48f51164a4d462be8112a69f15fc2b4934316714d361418812a6971b7c382534981c60a6a7dccfb9259d4d1e0448166a68b08e47e0480b853e1b0440541cb83960c028b9c6d522e54d0e0898b1aa6831b6c3924ffd84163ff299fc04b1f354cf6092811f0dbe03f299dc3fb0086013c06c8ff4a67313ac23746538ca63eea910c1612131421611d9084a15b03b43a447e388161f8a84bc6bd21590e7e1f4839e9f831c4c7e046438936425a2fbc6430bed40c68189220a6071ae4981481d8d7a2072402c54f02c20cac35093311009453e025914e8f0708443c153378d4a149299ac5390a862dca968c6e325a1466603c9198a667458c77652cd8c8e4b32998c61b0e35466603884b28cf7193c33d4ddf9d4606446ef4f898e221b9435984fb1f1205148cc48138c66204a992c6e9264919fe24186330cfd4cbe4e0853d13a517de33085f6a65b10642964a678906299a995c53712214ca620d8472a64f15f45fa5325879e13ea991c6e90cda177a990c2c7030d4c7e07992c0a63b029420a84508d9b190c2e6c6cd0b99094611a828104a145b6336916ca4bf0a9492f531980464c6296ac543262548863228043007a4b54910531b8c621c6298cc063021d41ee325907a884f18cc140842704a14c5e1e48394a62b03f409353138ca241fa988c6e9079e45d4987d22509f51b2e36590a8a61b3e0c18051338dd644ca975c64b25d53d562608f54a56f4bd43108828a30315348c042af8d620abc20e852c874f0e9c1ca5299a52e4a642924d5782be107c29647d183ee4ada306c7d10e7618346ab530b8c5e1f8a984c181030e021c0b3530781ae02e2982cb7f175e11f46194a9f953e29b2981c54320010abe15682aea603036c8344a9f953e11f453b52ff8dca1aca97ec043007e36722e6d2cd0b99149e0b0854f0a4d4bee260852ca5f305847a652f78082) (ReplayFast.packedGroup 6 0x2e12147ca0301c6485414486a30d5e0bf414782930d3a17cc35782cf218a2e164c18a0506622d3a147c6270d5e01b41478ce494070a2439a8d0d242a1a8c3578a0305fe05040df807500e601a47a14a0385121cd468685f30c4e1abc90a820105ee3484195836d04de280c34586070dfa186431286ad0b6616dc79b814702ea05dc0df852b08a202fc1d687571a4e32cc67a8d191a9634ec62f8d47170a0124098824907ce47c279bc69d0d5e0b3c6478d2593220cfc5594d218d3a1abc1678169191e264444e8ab3067249ac5324d0da42a1a8c30f86270d5e0bf41808141037e01a406b827519cb2ab41b64b85842a086467349cb8c3e18642d586928be717cc144861f0c324da490886928be70a2432c85f31297169c8b046598d461a7434587048be70a2410085f30d161a444a545f38d16338a100c2890d461a742f18b850e0a1cd410086910be645849b545f385121a4490d42dd99ce16f468742019a1a0a24351869d0bc62e1439a87050c3e18643498b83028a0b742769211251e187c30c85e305121a4c90a86750c4a1abc2da85b90be60884100829126ce01f493d9159113a43644aa886111f2074c46f847b19e117ce4a285e323e60b647f485f289db16d42db84ed07a90b7635185e3170a1a74382861f0c320a243498b83028a343439a921505ba19d416c85b50b7201bc03a807b07b614341fd83f51a4219643fe81bf242225142f9c21d23ea2d0c09c87ef0096272c6788cef01a2174c2f949cb8b7a070469b8d3501a2489a3f7cce50b7a33fa32cd07d10421fbc30f86190bc60a2434986a30c4a1abc2da85b905fa07a4100936724f60cfc4ff89cb0cb22782690c6250c3214bc22588330ead343616e85b3067e27ea618c3f923852e1616e831118622e1419e889c98630cf444f4aa9867a2aa25c2c31105ba189c3578983155b49ac19542dd8512178c4b789730e6a0b745568ab297071a8c35785b50b720bfc3fe9106968747346664aad9f960c4434e86af0b6616e416792930d5e1a74168936d246645740ba816920a129ce67b824b18c11fe62d985b50ff12926312861924c5280e65a8ccb033a3202419c5b90b6e41223fccaa90bca2ab235fc9d50736270a144c28906221afc08985b30b6a4d0a3f6c13b24911afe1448311140616cc2da87ed05121bfc380921706221cdc5018d0d14e6018403480750ff603944198a490906163c3fc85550d7d29ce03a873714e6039c0708c311a4129ce8de85b30b6a16dc2aa83af268629cc35fc6bf138529ce2d991c509062d0c66e46bf8b6616d45c28b830d7e29ca686ca0305121bfc189829b1eca34341428d21838606dc6714d0d9a3634346694ce9991a134c6874c31850a339c1278c50906735344198d14976f186434e81790e3529266a48d1310670a140e147f9a3aa353a3f6cc2b18622a8c35f89f68f3f074c67b465382f2112a144c7f918061fb42da85b32352280c37e8bb7149216042cf85a3051234546858cd31a2604f408980d107d614243e586530c160824115822519ce33e401c933e8ca7167c39985e30c3e18941fb846d0ca50a262d1859f0b020b642d985b919d21e7c067811305120e0c7d588328f3f160466e8cd519be0fac10c813d061a1e7c3e681130a1133a62d1859f0b020adc0f1811305160a241be883399d2349466a8d23007204ec1f585090f963e6c026804b1066348467d82251ee1292634e87f90b6616e47d586af059e300c3f691a91406486c52481bf19a529265248285218a26cc1978990976f2edc30c869d0e3530ee60191a9037d300e2d985b500ea01cc3054bb78e6e2ed6403811315630cfc4ea480782262faa3f6c5b50b661fe41178fb500ea0a6a329c6ad0b6616d42978f4b0ca630ec61e8bb51e6e300c31891868ca71fb461f8bb70d6e194a3f6c62f0c9e19f440188010fda1cec83e8bbb100e30223fcca0315621a8c34e87050e6646ec68687f8a093468c7a34d0d8b6616d45a185e5036e30c25a1c1b718551fe650186a30d3a1c143fc8ab10e6646ec0e1928f0c4a1abc2d986191a1a0a5479a8fe9199a33642de8c2b16860bf4110829b01ce463c9b88cdc968716cc1af8b429a1b280c351869d0e0a1fe455887332376070c142928f209234320e1c5b30b6a070a824c61f0b66334c6738d0f246616f4824937393f62d0e1988b429a1b1a8c34e8705251e1fe45588733237616cc5248cd319ce343c2de8a451a1a189c35786190d3a0db438d816d065534361a88d0ca3771fe46948cf726e646ec671814f1fd2346c5248c811a36031402382150c3e189c13b827505ee06fc65a807501ca037409791c31a92318469e91f3049647c28ddcd290ff233dc10a82d90d461abc2da85b90272252c1bc82951a66094c3fe83011a1207040f6874d0f320c3415b8f9d23754dce9b992331296338a9b9d36705294dc62418b828ff316cc2dc87f903c94dbe382850b0e6d1fe62d985b925261fe29b3c6a30d5e099c13282fc8ff316cc2dc81e10d5e1a74168915d061e1fe402086a300f60194039821f05fa0c049b3936da4364dae66a837d19a54d9e7de85b50b6e05a40ba905106da06fc09080b507a61a8c35685a909e148462d985b92525475e8eb8d4e97d3338c9088cd295631a8c34e87050c3e189435686af0d5216d439b859b0b4a144428590590a4a)))) (q (q (ReplayFast.packedGroup 6 0x227c01280a306e234a244fc2010b6a2bcc2d98aef0bca227a458c2010b6a2bcc2d98aef004a028c4598a550bca2bd4458873115ed22c630f82010b6a00941a186271162283c1398f631495295669483771a3522ce01283430402187c313825f04e6283c458c3510049227e3988af48d7f1a3444f40259162080401288b30b66028c35785b90d3a3eac16786be916308042da802515e616cc5778a550bca2bd43988201004a22c44598a730402009457b8333157929560518d290402009445986af0d3a1afc1be8c3f059d292e10080a30d5e1a74167899f068229524ffc5b50b72088410145f593fe3352145c28b0be9280e650819d18d1259601f85b90b6e02240798032913f300c784425f8b6a16e41128202804b028c2d9825f12ca008c0318025113e043c647496584be1afe35f889d13220cc45398a648d7f0cec197886114e626ca147cca5196a174c656425f8d3a028c35782cf0b6616e412f806503c1097e357828f0c4e1afc195825f0d5e189c14786bf065608042da869d01460b3c7b1861f12ca2874908900492cb028c357869d05a20b3c30c8331140a1c6c908817726d91afe10085b50d3a028c35782cf1ec60b448ac861f0c4e18640798fbd0112259435f831d02e21c6c1b5827b14951afe05186af22b21a7416880f31f7a08042da82cf1ec61afa4ffd1bf199d259605186af22b21a7416880f31f7a08042da82cf1ec60ccc35fc0890402187c313926b143a0dac13d428f840216d42dc8253040e1afc1b48cfd03d60a3c19889fe8d7f1abc313832b0b6a16e41008253040e280c12982010b6a1afc0f5896524d530fe9088d1a851f151c0f58a1c81470a3c37f80a30d461ab42d9928f238646741fc873526b235346a18d49187e13c426f845b173930fe30f862508d925c603c807b0635254e90f8c9c851f0a3c0518201193e01e403d831b0b6616dc7d483b0851f028c2d985b707621bfc10087f90b6a0a3c61f80a3193e0fe41f88ce90e6e4a3c87583db00ea19d44b8879f2046108c4a98f6517c133a65f28d3e97c32f8466d4c9fa386028a61ecc3d07de0fb46a24c3da1de35324a9c13b0b2a03444a98ffa887716cc2db843a97cb35242e98d0297c3333c2e98ce29563108c1d84aa980ce470a522c079238528c62dc85b303c1280e1b78cfc939718dc35b926120f925b61f483ef1a7121f667681d719fd1fe62da85b9232d0a461e98d34838734d42de8cee81471fe48f380a303861cc45f5828f867e0a42051c87d0ff2070c398828f0e02028c4b686910522280c4e5824d049e339a501c6270d5e16cc0b7832b02f64dcc2de9365099e33ca4b6c6250b6618644b689cb02de05ec0ba844b1e8e1d5c9b28ce10b2630aa4e5c5b3189a0a442de833f187925b63128619012a113c148824f14060cfc5c4487d8ff2070c398828f19da21f4348896d18ae093c148496d8c4a18640b7817b089634ec7a3875690fb33b4687824905211fe60e187310e02028c35785b30d3a1e7c16a87f910fa218c6768c9305823492431c5bd10c521f65548c3c90c733cc2698c888ff32fac19e8a868f3f16cc2dc91008593315c62e84d318890a3e39a81c281471c0437f81c304020a3c05180790e6a0c6c03780670ff21abc2d985b903c233dc7b68291049e3184085817b1f7a353c4198a490ead0a464318a04851f070c37f8073045a346c1c08ce313963d92051c7f90dfe08041478149063600fc2dc85b303c2028c03e886312e5028e01f806114e6042c64f80a30f3d0a3e37f85b90b66078467b85b50402080c6848d4d1a7a070c64e84d317c2245448989d50592074c5188a87063201f4148828e8ff31cc40e146bf9166259c0f5887c838716e42d991010c321a744b686bf23724d6439b871b20f6070c8fd87f902f629145038cec8ff31abc34e82d506761fe2522c5b3007e29cc522839b26e51afe37f85b30c321a7467b8d3d15621c6c83d87011a9a2f940bd8c61049e1afc4fd4ab18dfe34f431386af0e022ac46a68be502f605c4195879e97cb1abc34e82d521ba32742698a86956334f46a68d4f099e2ac45f54b4d845a4af24b6c96d12d629cc9af8b4c95a32d0c6714863867e218c12f4aad99d23452539c6270d5e2ab2164cbe503d62b42144c1430592496a100c2010e620a22522c9c306622c1a503c24f18ad280e6788c4d085633b243dcc57085a34da147c61f0c321a4c1478d1a85fb0924669428f8b6616e403980e103c229ca100c28f0dfe21ec14783111566485c10090dd10f60a3c1888ab312e60bf48d586270d5e0cac1978b4e90f70a3c19e833f0622264212fc33304bd1e7e6308cf7049e281419989b285fb0a3c17e831117090bf631386af05fa01a40308aac85fb431417e828f1c2a080414485b3242e0c4418a8a0310f621f45228a0726221e7a501c28f040209fc37f8d1a85fb280c14782010c4e1abc17e832d05da1bfc686ccb50312332a501d0c5140533966258cd304963332501c863051e189c357832b02b2057464f8a031c2a312c1268cd2940705640ae8c9f051e280c1444c9f8b7216dc03492be94073d9470a86ff1395218e357862706560bf6431886124d50a3e14782fd26d917ce64f8c67032232da17ec28f04020a2417e868d19c50bf61bf868d1a510a3e501828f0b722e0c7ca85f30c4e1abc34e82cf22d6) (q (ReplayFast.packedGroup 6 0x34ac52a872b069e0092144c22d1461054600b8775014633fc676865318ae037e1279152815b34dc06380cd01a231dc62b865319b1005e00b80a38ff20bbc1758cab035a34aa00bc105006e33fc0258c3f014632ac0958d2505121d0c00b80df1a6d005e00b825319fe028c655812b1a4a00dc02582890e8602fc056815118ae032c0648d0f26a23362056c253017e1ebc1ff83f3080234e469a8d3d09c6174c05683bf26ba31da00bccff014632ac0958d25006e012c1448743017e30fc08280df002e34da06fc6af0b6616e406980d11a1e33641169293029a3db200bc0df18ae028c1448cab19fe1dfc3d7815107fe0fcc2008d391a6a34f427191470ba6005c1de4151807a33fc0518cab0256349401b804b0ede0a243a181050d461ab435786a90b6a1a740a88d392392416469a912105be34ac57a8d0f019e031466c8c77009e02140b591f682a333fc0518cab0256349401b804b0ede0a243a18af702a203b4095811905be34ac57a8d0f019e495466c4289995616d42db83db03de0a243818d3d07c634d439c83d285130f6c35186af0d5216d434e828d1a71037e67f80a3195604ac692804b006e1a8c35786a90b6a1a7414480df00f205440a68d3919b203243a1828d87c247244fe4289817e1d0c0f780db01ca300a0f7c8b11a6d037e67f80a3195604ac692804b006e037c68780cb0e860f6c3c985b30b6a065466c81bf049a0a3433a90630b5647ca06fc0a31956037c57a8d2a81bf33fc0518cab1a4a1dfc16f81ed03821e7c67640a3987e1d740a180a31a560d2c3cc8d0f01be07bc62b829118ee099c05b8027023d07be3ae80a31a560d2c3cc8d0f05120f6c03780df045a050c61f831b00a233fc025877f006e16cc2dc929319da0704105929103de4c4469e85d31a6a0fd41f98d391a6e04dc784874285231d740518d2b06961e64687828907b6050c61f8cff009600dc06081250a1a34e409b8f4a8513037c116828881bf16d42db807501b2039c06f8c771a6e315c886845708ba0a423ccc143187e33fc02580370c3e189c2da85b704fa08343cc8275024a047c0138a0110fa01d405980d701b60f4c66c8d371a6a04cc8e8487d987e050c313861f04fa1e6413a8125023e009c5008cff041a012c01b8a0b19b204cc43e87429417050c61f86270c3e09f43cc8275023e009c05c8125140233fc106804b006e1a8c0df8a0b1a723cfc09b846b0e860fac69b4a0b8c3e18942d3935a94031a8c05f80d3019e02e469b8cd908d606fc2d38f3e8f331e6405f80cb018a315c8708c7690fb21f4690479999fe00dc37f8d3d10fa3d7c3cc434b828630fc67f804b006e094c1a58d0f041a095c63b811f004e02dc05f80d701b6336469b81330e8622c61f591f30e0634e21a5c253014634ac61f9269045a33fc01b872b0dfe280438082991a7a34e405f81370f31028e61f8cff141622c412a8c771a1e0364116825306960d4c14c872b0145282e1a18c3f0d46187c31386191e86343c1398f951a6e3fc439286ff004a1a4c1a78a0a9fe319e46904f9599fe3d0c687820d0286012c01b86ff1a7a21f47af8743017e033c66c8f718b5606fa7afc1370e0234e27a5cd250e853d0e1168143187e33fc02580370dfe280469e831b0e02084469c81370e863c2469b8f378d222d32784c6af0b6616e434e80d1019a336462b92931ecd30fe67f877f05b230fc17686ff1a7a084478481ed0382485c6764f099a561a8c30f872506a6009270ad10119d934961088d218dfe34f264fcced2422343a61fc2d90ede32ac09580ed15ee0462601cc770322336257bc4dd0b6a16dc27084e51a721dcc69a4af5845a06ac86d8c768f33012c108874288671e6457a83070d461a74219870495eb0c1c351869d029e1c123ccc0e30006094c117868d0531000e0018129027204f466c8d39086716a47f440038866000c3cc820f242229560258ced23ea070482f400380060b6416d909f19551e662d985b507b629545008cab07b634f48f9896d07c6039c34885a51a6a12dc39cc46b035631da001c00319b20c1c908879905b632ac6498ced03821a7409a91eb041e012c351843314021ce43a681ef0d7e34f42e98d3515ea0fd43824af58b6a16dc1ea84ed09ba34e42c59248940316cc2da83db10fa295469e487d87b625b41f185e789da34d2001d2110f320b6c6558c9319da0afc0e0813523d6083c0f4804b15ee007401180eb0282041c3b087670e9a1de40f7887d0866000c7cd8f5f0bce34f23cccc93026a083c67681c1057e07b43a6879906190c2e0768a008007038c219830b00051e762d48d38800734dc107804b061a1e643ce874d03da000c0e08f9b19da47cc1ef8041044e3dc469a430b81c6083c02582db06162bdc655801d004603ac0788c9323d6041c3b38f9b07b63fc48f9443386fa343c2198c77018e2bd469b4af785b20b6c8458caa95eb2bd466c80bf0b561a44896443395ea336421983711a5510ce13384330e6a0a5257ac379018603446958c771a6e2bce13386910529299613390e08ca7189430c865321f92956117868d0c15292e099810694070e0c68749fda0b234d2459c34f141122c62da85b904a6096c1038cfe913f186434e92c28caf194432b89fc8403280c0c4818b18c90096012834d014708040518af7067e267a051c8b10d7e) (ReplayFast.packedGroup 6 0x34bc31283b50c3e02ac2388d230e920ddc68947499a46325c02186a30d5e16d434e921119e20b4c15f8a79110e2f94110870507f6400a39ccc970c4a187c05584710d5e16d42dc869d0e721ff467487491a46484467882d3057e29e23a4c5b511e6038c64b80430b6616dc3fd83fb1a8a0ec45c784d11a8e15447b24739806e352402380ab1a2647fc10d8703251e351409b87470ea61ce43478749195e03ac92d47398b6616dc26883b11a8e108c222925118b51c0e94786d78d461a74382468f825642b2245c141037d0f862d985b507c112266188cdc87c31a3c7da40b185de1fe2040c00307be0f842458ce125be11e406385b30b6e470c1d88423088a312c040809b0e9e1d643ad87bf01621224129867522462fa2245c3e1000618941da861f015611e423885b30b6e122c1d8865387ee15442f3cb392385122e31386af0b6616e434e816b02f22edc0ba832b1936440c2d985b903ca179c67a43e188f20f7c06380470006186429781a507c20fdc0b58175190a0f6c98e848b2385179e1608a5914fa0ce44c3448b808616cc2dc85b700ce01ec1fe83fb006607846658cc701d632e409b84d1042e1d221fbc6250b6618642db936087c332dc1f083f6886719d430543f78a5e031c23c86250b6618642db845118960eb4040842d01360fec3ac8cdf0f7e163c24343e182a206ac65043db8b6616dc1d843bf8b6646721bcc4d117150a46805900e851b0a3426f84e119590a366a084e51961054602880f90695005e22f84631a7d000e00b8cd902a2005c66c8003192602b40cc8c76812b13742834017802e34ec04a80031926189435686270d5e18640ba81690a5a114c660889f06560a3443d82910a320ccc57e429196ea055c582428d8b560252132c6a30d5a014402a84f681df14ac31286190d3a03ba12fcbcd185e2f8c2988c1c81df05d40774215809e428a0eac691227504160788fbc812b005c30c869d0e36189430c8017012a114c69d86ad0a4a1d5a04ac0171a76025466085190c4a1ab429280031926189c35786190d3a05d466c832b0e36161c5968333182102560018c93012a05bc62b40958c4a1ab400b85251a76186434e809501df114c38d8756815b013c4b240998b6a16dc36b40178006324c00b8003192605c40a8401782ee3362001c003002e347c10c8215193d000e00180171a3e04d404c8cab01da041408380ad01dd041600b8d1f0b6616e415b810481df03b40248d37002e347c09a80370b6a16dc3b087670eda3e6c1ed91f307be34d41ea84dd02320b6416d825f19fd02660018d37002e347c09a803700a20a3404c876704ca03bc63b80470e861dd41488ced057e48ac0838cc101d6004c0ea8a07069716e42db803d238103be04c876700a2005c68f81350b6616e41a58ced0082486466080ef020e0adc0f2434b81321d9c1a58d0f000634dc132828d00a2005c68f8135006e0afc91581071982001c00992190e8600f43ba8c57049607521a5c051002e347c09a921119da0afc9158107198203ac90c806b24f24d9c08f4265802e347c05f80d3018e03340688d0f18ee315c66c8433010a33fc13280b68133000c056809885a3088413287f48133000c69b828d002e347c09a80370d461a747cd804d1a6a02641fa83f70e09026601b80031a6e0a3400b8d1f026a3e6c0268d350012001c00287790eaa1ef42da85b707a60f54276845709ba34e42c488170916134469d82d1221e02646768c57242205e49b642d1808e31dc0258cff050a3ee4687428d87b60fac1ef85e71a71000e00b8d1f051a3364501828d19b2005c68f82d1000631da168c37915e634aa001c28d19b2000c0c58cc0851b005c68f80e5051a10cc67f89ff170605047b8428d9a1e005c1be8d1e820b0afc0f28cec8007005c68f82bd0006336400b81050c4a1abc30c85b90b6e1a741468c57052233b4169824f107620e40b691a31a76114c4c589890a6e2612148c5b30b72079400b86af020a1a74168428d800605ac66c4003802e347c2da85b906f20e0c6958d0f0d221ff467f800301bf094c14a401781be005c66c83811a1d028e22b83b8802f005c05186250d5a186434e816b02da114c69d871b0a4a16ac3ab428984ce41a206fcf370145005e1a5828d19b2005c3a88cc10512315c06f8d0f029a03bc0518763020e04dc1488d3881bf032c06f92008523169c7f4428d99820a2462b80a3002e1d4490180df1e6e343a144ccc105120a34687829101de005c3b1810706970adc16091af19d90a460a680a301c200f400b8775026e04ac69c8cab07fe3dd47ff8cff045233b41249152851b028c01e80ef002e1d8c116828d020e04dc0958d3919560ffc7ff428d8b7216cc94982c119d90a2666c8151831e3302051c0a31a1e05441c08cd882a3028c6878017015a1d8c3a886250c32054462b816b19822edc0bc8d3b08963d1c874879d0ead054604a80df24020284660887b02da34ea06fc5b30b72092c70a40a3802e1dd40518cff02a2315c90880df19d905462dc85b3252633b40a8822d0146005c3b181050c3e189c357869d05aa0b041448087198203bc083813302563364655935105ae09ea144c6250c3238dc225817302f2330466c80ef149507be160810682a3028c67f80ad051207bc0a88cd9026633b410580d9045a0a4c86d829b04a6))) (q (q (ReplayFast.packedGroup 6 0x17a04dc0d90511017e04090230ff20bac1778d33032632d200bc003002e10ec61e80810b6616dc02f8d451a9a0344050809b23da470c1d88c5d02e201d403d8423198e48dc3ac87bf091a19d433c829b1a29026e02f83ad1a821b5c13d80810006005c21d8d4501a2353461e85b30b6e482464c80370f721d0c3a987630762108c222809b18b9028600185b3233a1b5c18383f706f2017c62e80810006005c21d8d4501a230f413d82df0846470c0508cc7037248da050c003002e10ec61e805f07ee317436b830706f209ec16f84230102351406885b30b7201ec0b892090e861d4405081e1049e33ca02fc05f0006005c21d91dd0101017e00185b30b6e2ac40018017087602042d985b70912005c001843b187a1b5c23883ad0a0e09ec040813b060e164c1ed83790a121d0c02f87510f7e48dc1df8c9502e2330a1dfc43b08ba470c1df817100ea01ec24686750cf20a6c65e445d88ae325c642848d08ba19e4631904d1919142613d808102760c1c1bc805f0f7e14221edc3db0005164e00b8003087630f436b8471075a141c13d8081027616cc2db80370e86017c3a887630f7e026c8f68509800610ec62d8c59091a117433a86791886314406c822d0535026e04090b10136003419d81068a0f09ec040813b060e000c21d80430b6616dc8e183b100ce11148f783790e86017c3a887bf090e34fc62d9237198a026c9288f6118f6138c90c8cae86f300dc01c803506f2311213dc27b0162472a244d1ed23dd11c600185b3233a020400180170876352406891e5027630f42d985b71a8601341fb8c61006a1d0c02f87510f7e470c1d880750846026c928848700fe1f1c64043f78006005c1edc5b30b6e47b21dfcc9702e233121d6c3bf00050dee2d985b50cb2182a1bccc4d23ce314a1bbc5b30b6a2f0c5e08bbf0bca1cd45e2410580a2041200bc0030b6616dc92080031862005a111c0cf0192314204ec13b025a32c200bc081036616b4040809d01061b5c0018223146230f42c98377002e32046a68cf71a36011c09d803904263e6c3e5837b0a0e34cc0c884dd21ce32d200bc61f0c320ddc3498003044628c404e8081010630f42c986250b6616d449f91c307e211c41bc83ad185a309c4a385e907b60fdc00b8c7887ef11741db87ed18f90f6e69f8d45076e1fb21d6c0830b6a0eb469f8d4519e2344c09d8039042e492414283b713e10eb633c8c7108ba34421bcc5b30b6a2ea45d585e517590dde0018aa90006088c04e80810b26010c30f86251066470c03a83f1053611c439592e684f701340258d00813b000c1df827b0c3e189404e427b84f6000a16fc3db0005088e03d91c281070344909408180060204041822284f730c41fb42238c3e18942d991c3233a0fe49b1809d88da4422041c0830b46000c13d808181060204001809d0b46179a04ecc7f013a0f6c63186a30d5a088c2d585a918f60efc63e930b09e20de463c4223948a06fc2d985b700ea0eb204ecc3106ed020e04080030b6616dc63492411862338c3818ccd042e00e402780430b6a16e466e83ed09124a3c66f82df19a62fa439c80d301061ddc9408ca101e23ef40428ce5013a088c903409d999e437c15b8f9c8107034c0568cb70ea61eec041850919c1020e2d985b723da0ec4625842301060272284d28f19be16cc2db858f1562123216fd28f0d461a743828489009e16dc2dc804319ba0b7c0668c4b010a00cc0788ca1251e337c3818ccd05a2333c0e080d919c60fb41168f8507e2336c271878285bf1c0c66682d1199e070406c8489251e337c0568ce319ba0fb410b8039009e010c31386af0b7216dc2848c4b010a00cc0788ca10262453c16f82d905b6335c66a8267045a0a64195872b06d51426667804b196e338c66e83ed199a085c01c85b30b6e020c28487430ea2491c1d84509996e020c667928f19be04c465083db08463e7415b809f849e027a244cce319ba0fb46438489189603342848747026a04dc66a933b19bd1d1e3818ccd05a2333c0e0804b19c6085c01c80430b6616dc3a187510e8e32dc55892368e8f0b4466780d9009e022490c8ca1229e0b7c1448cd68a1333742448c4b019a321c67183ed0e06333410b8039009e010c30f861917d21a4c672885b0a124864650812b0b6616dc55888108a13216c6258c87196e48043a985090e8d122664384890a1304dc3a44489809e16dc2dc8043010a00cc0758c8719ba338c3818ccd0b6614240698cd305a2333c0e0920504a61d3c08387610e9a451c244474f990e0b0466641ef99ae33341688ccf038203ac04280d5190e328416f91450ec207ba284c5b70b660ec46718703199a085c01c8cdd07da1d3c7cd87cb088a4a3c6708c8707da337c2c784d10a111d3e2d9804d09111d269478cde8e731a8c34e84fd0e091c0e3cf87028ca708c47c243ad875a189430c80e5231509ee06b912b2385020600185b50102115c7cc91c307f2005a040c0030b66020413d8489a33a336a13dc0031862000c1df827b02d60694661427b8ca60f6a040c00301021224618827b06ef05d40bb83f684f74b7c6188d4907c618941da861f015611c431385b50e7234bc1bb87490e9e33a4681827b04b628b23a7c9ff05de06a465747499a5e3524055861f0c4e16cc30c85b50d26344c13b8259145628b42f28a2e86ef) (ReplayFast.packedGroup 6 0x30e2dc85b32526000c1cb869d01021abc0b58cdf190e333463482d509a6030616080c71506337404d8ad080b716e400985b32526020402c805b017e1ab435780ad020605ac834826703dd020e040808319a6337c64380c501a603b46348cdd042e336c04bc4e3012d020e00986250d5a1abc0bc816b176e14ac08180ad0106030463e84e30185030626e80c7018a344c68a809909c63442041c05d0182030c06291c90105030e6388c7901de47fa060c6ad00ba1a8c1da84f70106031463180ed012e31f2056c03d0b7216dc10a409780ba000c26985048107000c1cb8d15191a2ab468c80ed102e2f1c29a8bbc8027020402c8003072e020c06581b90442472404c80131a22334c6538d1509c602b40bb8c8d155a03b41ce8097139902b600183970c4a186422981191a31004e11081b9239202640568081017e000c1cb85b30b6a026c164801305b227fc7b28ca119be338c5f08cdb09c6030a009c2c9015a020c0608081017e004c1688f6518d1004e1648221013606e48e48099015a020402c805d00b602fc00182df1eca337c6678be119b60e1c27183bd08ea1ec400981f085bf0b240568081017e3d9465042c98442026c0dc86d6844306e40568083019603040668081017e000c357869d19ba32bc63d8d131a8a0b446818f651a462e0c16d81bf028e325c90882d309a633c415f8a4e8373088404180cd010233740a780ad0371088605f80ad22620882144c003072e16f43f7894505b6328a110c083019603040408c6919a6085c040809b05a22f846718cdb1942000c1cb86a30d5a16cc2da84fb09ca030e6009211168502b604180cb018203340408003072e189430c85b5015a088406185a7013216646508c6919a6336c670809b05a213942178be108a62d92061c0cd0102030a110c0c30d461ab42d38c69042e13ea061c5a919b902b635186ad09ea020c06580c10102000c05680c305120b241108ca10b420a3408c8cb28593000c2da8cdf18fa34542d0809b05a20a346a590eb085e2d92144c003072e189430c859f08a508862c080cb0182020402c805d000616cc2da85ab18d2334c66d809b05a20e1c2718be1077a2d9460087ad07361f1428140c3815a020c06080cd0c3e18946578c7b08da030a08cc42f099e2d5a061c0bf0342406c66240ad8b02020c06080cd000616d42db8099247e32bc63d8d451a9213840d08cc5015a325c269837681070204625808318b2030c1108c5b018e046462142218b4e03ba08cc08318b2030c2c08081189616a40018397188e1a8c35685b50b6e317427a84e1247e31840d08c49015a0b241bb40efa3920262061c0811896000c1cb86250d5a030c0bb816901de317a061c08318b2311c0408c4b00ba02fc35186ad018644c427a40c3988a03b400183970d461abc35485b50d3a41641fa82c918ba13842824083988e030c62280ed0442020c08c81ab188504662728003070e0204625805900ba02fc8c4901b08ae0ee40d687b318aa1dc41378119189e0b6c7b28c52844316040408c4b0b521394001838700b2017405f83970592317428181a103561f146248c430f5a028c80d41b9817e06fa061c0811896030c6218169034a3122061cc47015a020e0d08c48810303240418081032a311a040c0c9010602048f7809b18c2030c62182d1189e085c62c85d30442013c90c81b88443000c2d985b5008225642de8c4c83730324041818f1891020e06881b90102020c05f8a6506ea34ba0dcc1b90102082604d8f370dad06e606181b9041231e40018081013632042dc85b3252631ac2de803d017e16d41ff822118ca088c63685d312b63fd45c18c7305b62baa110c3ff0512000c06181b9041231e41c38081013632042dc85b3252631ac2de803d00ba02fc2da8051028a01f41108c6d0ba62ecc16f87a9073e108c8db84b30e5e1ec4012857907790b7e02e805b0f0217c2144c1b90412187c31284768447014c4ff8ff51705082600180810136030c0dc8c810b7216cc9498c6b0b7a1a8c356809907e60824111828909ea166434891388513030c04081b90006026c64085b90b664a4c63585bd01320fcc104822309da31f42c58c7d00060a24269817b18c50a262d9859f17a9088e00185b318fe3d44111815109da319c63e8519099e2f2a111c19518c906e60dc821788d608220dcc619010206e434e81730e36000c02791ab0d5a18942928151007a02147de80eb05a2026c2dc85b325261a8c2da84fb042e115c11182df0512320c6448c8b192a16f42e984e518010b7e0ca8cb28513016402e80030b66135408487610ece1eb43d3828917962f7c29d83a08513000c1cb81c3245a1fba111c1951969085e04080851fb906e6042808103723f72104c5b50b6e49920dcc081013606e40c78cca837316e404085b32526021422b846b017e063c16880030d46187c31386af0b6a32ec65c8cc3245a070405085d30f621c941968cbf0a8e1df4012835b228d028613380b6813710041f04081819e088c0ca8ca702a2063c65e401786fe348a001c003251e000c96f801680bf16cc2dc91e12526408a00bc01700be084436b80810136005c02f82170dae02c43fc82eb0102485c67581931945026e05091e1194a062465d8191032631b404d8cfc814302c48f080b12422408a02fc01704121b5c2d985b903c2)) (q (ReplayFast.packedGroup 6 0xf4021806d00de110418d87050e66145485c84b708aa216441e8841109e0c241cd84831e090e460dc839f06f216ec036806f0c16215c0dc883903720e7c1bc81c300d600fc021806d07420c6c42c883d0bca0c2478883911e150e7e398885c83730cec1bc801d0e3a01a4036833f11360e7c14d8899050a0ec444183050e6606e21d8c899038601a4021806f08460e6c39988910972120c778439f867e1cc444d437986f2224c060889b067e20e21bcc33b10a6070c360801d00d601a4020804300da01bc06086c50b9e174432485f9073e210442b885d0a860de408443ad8ca23f0a1d0c06d00d601a40378096873f010c42985cb10b10e76024868e8387070c399890f067e21220e1c1c3003903be38e80ef0afa245a1c3c8592042215a1bcc09720650c16325803d0086104c2a5845283fb432c155873d03fa1bac18242d585aa114a1bbc5af200d0d6e0d08d9685df0b0473f41d39cda434471a401d83a60bbc00e89010e5a157c482401d85de1c9c487872b121a01ac034872d120a06dc0df801d0082010c770811f067a2224363856511fa130416491810dfa404446885cf090624247408eb70b7a3a9a177c2ef06b61cb436d872b0e4e42bc46188cb00d6007429f8ee1215e047c46481b71636208c27c8565117e1304164918109fa22d4241859686b70bbc1bb8ee10e5a0ccc035801d023e1c9c3958069037e01040218969036e0d6c26082c923021bf437b901111b6173c241895d07363a9a1bbc72d0662213a1adc56512490bbe36d872d0e4e0bbc4a78333215e230a177c6db215e157c460833110990b4675590bd1bf1074e17780c112be0b4444e891306b624ec43081d310c201a4020806d0e661cc414d895512d60ddc142934e86ef25ac060895f00d20104021806f0aaa154c46f84b912aa0e6c2418ece86b70bbc168889d063e0cbc467431f84762012177c2d105bf22744b7834110c10b5620784b685a32184198902f119d0b2637290fa8447231c06088ca83df18dc31f885283732274448855d111d046683d8736814721842b1884e812f028c04b807d1dc204640f781b9042f085c2bf857b1251085e47c857d11c906e60dc82170afe08867ec874b0c4a22dc10a8885066e1ccc47a4217822606e210ac6ed0d8e0a8c80441ef812e01f405181b908323f64051809700fa04640dc81ef022507c601e80430a8907be2be81b90a92488445f884b204a0cd444641b99dc206e40f7857d0ad6246c8128f4d1ea222442a7894f02c20cdc46141ef9dc206e44aa856512523d347a8854f1dc225bc0b088cf204a0cdc44e4119812e01f47708913012e01f408c81c38ad624120dcc1b90afe15ac47641b991f215a44aa4119812e01f47708119122615fc47141199dc2025c03e80a30832244c2be8fd911f9028e04b807d1dc2028c2bb89130aee3b842af811312a90426318879081df15dc2b8892881831b2496640a38146431446040a3a04a0cbc44740979dc2014402780550146025c47d8f5b083224f42b8855f125649f44ab40979dc2025c051c0a30182030e2be857f11cd030602a80510dda13ec26080a58aee15fc47540a380aa013c7ad84190136015402885770ad649f4496409b8afa15dc48c409780aa01442ba857b127a24ac3768fa48107036c1f9846b0965017688787692455016e1aa83471439016631c87b68027020400186ad0d5e16cc2dc869d00260164650817902ea05ac6598c83020613540568c65018a016c6538cb52526328c7b385bd23f9016e02c80c7018a32bc04d8ca680b3004c04080bf00060e5c31286ad0c4e1abc30c869d00b205d40b7817b196e338438d852b0656016c02e8cdd0896031c2148c69015a042c0418b05063e299466b4083867a29ac29c8a6880bb0204009805902ea016c0b78cb7040216e42d9929300060e5c0ba809b15a21abc0b786270656186434e817b0e3616d416880ad042e2f840858547154a0cdc61c405b802601640b7808102ea1abc313832b0d5a18940bd852b0c321a7438d8ce1000616cc2dc8cd3018a034c6348cdd015a085c085805b099e337c0f286190d3a1c6c6708ccd05fa16948ab405b80b6333417e898913a60cdc4d2405b8d461abc2d985b523ce3e5c0f183010bea2f8456640598026020402c805d0006020c0b58173190e338407684d502121d843d6805b19a603140698c6919ba085c66d9109070e1394051405b8102321c00183970d5e16cc2dc869d2526016c66682d5018231a2041c01301021ab43578103015a03bc35686af0206020c009803d00b202fc31285b30b721a740bc8bb70a56025c06380c50372169c1ff80a52526026c1118f670186067466440c380060e5c2da825f0eae108c5248fbd00aa254c02a800301da13541ce888b058233ba052c19d1979025e05681a118cd020e009803d0006189435686270d5e16cc2dc85b70d3a020c949805b0186040c08c8179176e3d9c295832b012e31f46318c7f18d6134c160888b14b629fc5428033067214ec05289b6812f1abc009808300b6030c08c81790d3a16e42d992931ece000c06381b90136025c6a68c9919e6352c2de82c1238d06e60ce8cc4812f16e42d992930006472404c809b012e326c64491db193a133c92b409780060e5c2d984d3012e350c67781c323f9025e076809682330204077c201196d) (ReplayFast.packedGroup 6 0x6e00d8333003d006e01e801b107d00f619f801e803740bc00d401f80361b1c01f80411eb200f4465833110b900762318ef68037006c00f803d05bd006e04b801b0086006c04b801d10ee2162034c197035238c200dc0a30e5a00f400e887906a2006c03480b7012e01b414c806f00d600fc020894f037e06dc6f78e8b1b6e39f40d582bf1c620b5c74440a3867a01be04b8899003a2194141806900da0a6400d806f016e030444280af0aea15ec2b4888f111a22447f780a28183030400f81131111030600f889d0cde006c00e8069016e025c03788910abe1594447888d2336286425c40a3910612cc23e8dd0812f00f400f80970e5625ba04bc01f0e560cfc4304043803a21dc1418834807b1c9c00f886106620cec467902f1139007e00f803d204a010c197883880870cc400f403d803e0c7405181b105060d4c00e806900da03bc14c811101821c74020804306d23b0c775803d0ffe025c1988852812f18bc2de8604807b007c7a28331012d007e05181b105060d4c00e806900da03bc14c865d003e1c740208043007a40bc8128223107e0da44508ec31dd61c7c2de8826807b00f405181b105060074034806d01de0a6408888390d8601a401f804100de41ec4208733109e12e42418e0905823b1201ec0a303620a0c08886c3003a01a403680ef05320cec83d8733110601a401e804100de224425c84831afe093c76241b181de06c4464902f11320cec42c41b181de0cc442c41858c5e0d4c32e8fd71f6e3f42088c111003e03bc4b480a30e3a0074034806d05321cdc14181b1121e010c01f8e07030a382c2678e0d0b3e3824215855111b506c600f80ef12d2028c141871d0e6e0074034806d0532007c021890f030a06c426984d11dea152449a41b180863bcc26a8efd0aa2167c46d842b1df1061601e804100861bf42cd86f70b4a173c22a895d11b60e6c77a842d1de1044600f80ef12d2028c38e801d00d200fc01e804300da0a6439b82831ab635f448784d309aa36042cd8d8281df007c051811106a603bc11a865d04fe0614979882f0f1e097439881e911364084812896303d622ba0c2c111003e1b543989027115d044619d80ef803e0e7a051c0a30d8e007401f80411eb221a4198883481470074432833b1069007e19f801f0e3a15dc42680ef109615e405181f1108903be00f8577109a3fbc2b5884e812f007441a871f1079007e0e18353036240bc0f780ef053a1aec00f8217012e14bc0c2409781de07bc14e86bb012e4c4c088401f812e18c400e801f0a7615cc2b7879126262294453906b1155085e04b8651115224042a1907e83df03bc0d880970ca2234445186b920fe14bc29c902f030a235a077d02501de0cf444140efa04a03bc415873b26060cf444440ef8386025c38e8fb31fa21a5436981ef11fa24842a180ef0c620074034801b016e085c335919b08f22c920f7c1b10aee15fc0f7890b1202238c2da86fa83df07bc49888e92172178c2fc8e45125d07be2b584c103de23c47e9894283df06c42b585b50df6088447641c38362025c318801d10d621bc35c93030a8620647a283550f223ecc43a86d30b6a21c42bb857f10e61bec43641b1803a06c4435886f10d24c0c40c8f4503de219400e81c28363025c0d88333117640dc45086b906b90a7604b887f11121ae496a41b186660a7481b8353012e22ec98188191e8a20843ec86b90c621e447d981b10da622fc14191a11026178c85c88b6853b22d419b9025110507be00e809710d20d648128866830b00fc01e818502c2260a0dcc6610bf5025e19f80971091044641e834110fd025e088809703720ccc19e902d1141070e19a88348373007481281c310323d140dc8865068220d20e1c0430b961cd419e8893168e22420dcd02503864bcc0dc86d31119070e0dc92f30da60d0442541b983721b4497941b98036007403480b70ad615dc2bf81b90386250c32188f083873f9439a88ec837324c47f288e88223025c456902511320d0442c4097812e0cfc42c4097812e007419f8834812f025c38f882b0e764c0c19e81b90222220a0dcc0430b961ae420990310a5e07bc38c41118d8e00fc02083331eb222d204bc577067e213200ec1b9012e070c00e86bd0d720cc48178222803b06e404b9025003a0b941528305206a0cc44508111254e0de2088c1c30182025c15288c71f5222d41cd863b0b5e007481288a10daa010401f82cd060e0a74035803d008620bc416882b0fca1e5c15092af212e0b9c460824f049204442a78d7d0a363fa40c34379854a1cc44644305867e0cc446542e5812e1b1c97b42a183860074384829d054a203425e88be8373025c0dc885d066640bc41f41b9803a025c812883d0daa070c3848069007e010c0378717018240bc429883f0b5e1af415081b9073e216431792a7105e20b441587b5101a4abc25e884d10960c147a88841108a12cc1cd847d1f8e133470e41b9876200742ae8553109d025e0e1801d0e120de42d786bd0372025c1c8883910ba0e8441e86d5069e0a7c2a7884d097e4abc172882b03d24a9c7e883868763153c426439183720e4204bc1b9012e0e4619e88388613194433e4097837220e40dc885d072201ac034806d00de025c0dc81c300d601b418d883d06121bf497e43918d860e4436e81b9073e0de40e1806b00d2))))) (q (q (q (ReplayFast.packedGroup 6 0x6240c58197032636521abc357141d1ef67b9927706cd0c3616d830c81a31b1c18b8704819b033406480d11afd03366b680cd1d1d1ee622e8f5a8f631ec46df47b79d1e3a5471883ed07391ece0d58e3a8f63088c75047af9a2e06640ca8d8c8f5b04e40968de68eab0d6c3aa47a99bd606946c847a7a1e643c46e847a19b6e06ac718406980d21f9a3cfc1bb037a01f23cec285050625ea16ac2d509711e66142828312ed03a605980e8826f04cc09b447d8cea287c23e8a22818b03146df43f180aa0fc403e47978e22048439080fc800b00143ae479380a6138401981c51ed504de09b812b1c7904ee096813b1bd11e361428283106d1e0e06d876e8f03490c090477f84de0d9a3bdcdfb073a3902381c6c51ead1bee38186fa8eef1c4c388870f0ad6157c3bb8c25067227b23bcc14f24751dde38987110e2a157c59a47718abe2e9a386c6190c4a113a0e1cf9d0d8e070a10cc2190e1a086c1068eda8e1b086476882111dd10866107821d04323b5a32cc1450bcd15161558544831738a473681911b6106260c481a3031a067c6cb418983a6062c0c48d9e838713a40e1435b831e005600a81a506b500566d581ab1c49003680b84d3001a005432c44318862354c1278dc6846f1c3411b8655254a4b3a3b7c3f909711db60e381de8ed3155c26592bb02f60e342274761804e02da3aec0370ef51d6e07e917e8eb3053c28a47559b5a39a40c88e268407073410147539d4e10bc6b8439fa0b20e7c1ea474f9b7e3a1412b8e8e8e5f1c743a6872e88f711ec4e4472f8e5e278a3a6c74d0aba158c4eb474d93da15644f047498daa1b443698ad68d97120c36546ed8cfa1bb45ff857118251d1e3a38d5f01a235623a3c0cd019237d239ec5e516f51ce60e481e48e5f15bc4ec471f893a125c03e470b8c36185c027805508ed1c0e381855d0ac62a22381ca930ade2a2a37dcaa31532156454846ed8aee4bba23eca3f08fa28a2365c47d138d1b2612785bd0cbd1aee34790bf16751a3e00f8aff08fe2be233ec56b0aca157c5fb40c185820302333c8b31439198e2b48565173915b62b58a16852315b4148439f805e00c415a429185220e7c609466184da410c316465f8cc627ec330866713de19f44d686630cbe27ea33ec67d0d1d1aae15381e08d1f0ccc4fc467d8e6627bc333c6630ad627ea2f4c41d0bd1198e42a872713f20ccc4d6866313ca05842dd46638abe1cb44f746618aee279232fc57d0e96276a32dc0710635176632d85d8846301e48474019845608c40d8400b94722b7c86285468013158c2ae8bf4800f0e341d740058016002400380050032445a2e5c0ed24190eee2608f4d0b960eea32cd23908561e82321c053038a13da306c5b30d8a1aca113c227059d178620590010a7645f210fc21f24d91006375866b0bc24d541e790b903f608942e584bf083641dc23b840101b640ec03e45cba1724d5411281fb079e1bac33585e10b9613c4992811d028a117430684768c7f1c2c3f1463b88220e5231bc6f104a100e631a80388c2746642d6460f88fa0efa128c0f52581041636f9176807300d401c82508037006c082460d80363fda305c01b24d517ee00d8a728bef006c41945f580364c422f8c01b23a517a600d90c88bcf006c92645d180363d022e5c01b103d170e00d925e8b77006c3e1459380364a62157c01b055d152e00d86ca8a8b006c954452b803642ea28cc01b22b5142600d929c879b006c1e6450780361e32281c01b0cbd128600d84a089ef006c94d42a980360aa2255c01b095513b600d8fea89c7006c93f44e1803649ca0b1c01b02c5135e00d91a2899b006c7ef44bf8036414a25ec01b20a912ce00d904e894f006c82b448d80364142244c01b1f8911d600d903888e3006c80c445d80363f52220c01b1f7910ee00d88088067006c019407d803601f2071c1690876038c07280d72182100c395836f06d60c9481582751f0617dc7b1443b8e5643041b583050e6a3d92218c24d04923542213c24d049235da201c6630ccd0fde38892fe87c31ab435286ab0d3e4c5200cc03700310f6e35e84d6877f18f459243bd90c6000a1dcc2a521510ec63588be6874300e47fe439f8b023c6a122c60f04890e46016900c85bf18bc16f43878e2a42121bdc40106f50de635c860c86bb18e42e143598d8e3da2083c12b020d00f620d803c8143036405041fd86be07f2105c20b249d0cd62619316861f1b1c18743058d8e423217dc6c721050bd6363915c85cf1b1c8b342cf8d8e0b3a172c613084d0b7e3278fd685af470c7bc42d38e1610c215fc713094d024631280908543006c201822f2005041e076810680db10ac0364217809e01542378216853b1b0c7e64299853214d429889108533240c29f893884bb1b0c38d4217842e09664ab856911f5095629e839b1e49088e0cb81a91c7508866b98eb508563aaa10bc56b0afe23ba0f8c06300c206fa0f7c93d0ab623ea0f5c53112290756248901308de4a1489741c385ea1aca0e0c0f919a101760e0805c83631b1c169411181ae3d92077c00318aa10ac69740c18b7a134c54140af8dc21c12051c2fb216a0bfa04bc6f30df20402037c3ff03a901b6064923680d700dc01a8d5880874d041378f5a8083096412b8edc807f374c6e582551bc100f611e80b50125007e241847d161d) (q (ReplayFast.packedGroup 6 0x11b40358ee1016a09bc136881f1c2609cc88e843907520adc01881e10fde0172035c0110cde1c9c33a86fd03a644c437886f7268206240cb8079050e0ad4207846d207a0d9c05b802b004e1dcc88e82f300d63dba15ac66f0aae466c87e817c850f44d433791850fb6092c207903d08da02dc015802910ad092e33787110aae213c8cd808d049619a43264189802219bc33a87272682074c89a829b0de244c438086fd0e22426415a8189207a2d7c902826f24161fbc409839d1c320a1c8ab42b582fe43f499480a8849719bc38887fb011a02dc30d802b164e1dcc42642039d16067c73441d38e5a3d720cbc59b0a2a2c9c0c5c419081e155a035c54d0995017610c819700d635c4747805d04963a020c4c4550d0a103c1fd82d7071211b2008c72d002103160cc81951b51011e0e980148023004409f91351eba004438086750536011c0b4901b0147363c1be87a0808f44d47ae801102961c0437e867526a60a6c0df881080231c447ae8675226a0a6c9a986fd0de21c040c4820301461c8c89890c3002244240b9818b17d203141ce843720e209ac1ef4011a26a3d7433a829b26a61bf437887010dee062410180a30e4644c480d81870a9a062c06687111f0e2fa40808011011e20f423e86490886132c35587390ef10046023836307a208143cb821900221edc15a82bd0fc50ad60cb821900d60042101c18921863d7433a913505364d4c38087270312028c3a79131019a1c8c37b86f10dfa2314388901b030e155c0b0851f02be056c22086b3066e3b8420a87ed04060adc3e381971f0e3dfc40b847c8407073415a8203047209d220ac6751eba4d4c89a90710bba080c20a43378e4e0d9c86083371009028e0c490c301451d3e04380a8814744fc3cb93410ce244d437887010146081437e8f5d0cea0a6c0c4935310aa406c20ac7c707bd06267ae8675226a0a6c37b87010312215420a936d0e9d105637e88551eba19d489a829b26a6219c20a41cb86ce090c15681ca8ef337fc0cb82ef10c1105642a817c873f11540158415210d06261cf8f5d0cea1bdc9a993410c3e1ecc3bc885322120622429c6751eba4d4c1cf93410dee1ecc3bc867110a645323bcc77902f245323d9d3410c3e188430b86751eba4d4c897844b22121de40c4c7b303110e7e7ae8675226a0a6c37e935310aa05f487e80a9004e3c3c1cf486390e205ec386406b819a01ac4314873a09614b219bc3370f41007600e8dd080d301a441f48718c321894225486f8c32189422946ab9f021aac166486d84b63b5240fc6af0d5a207a435c4e11f0121a672081a11ce5219e884839e87bf08646c781970f6e031400883df006e0af440b42c185820af47604811900a1fbc4088e1890cb3a4c1be8e9a90c70f7c40b48619efe205a3aec75d1ae1205e3db881700920c2a272c5b519aa336c6508ccf17c2139416d8ad6873b1edc409839d09aa3ab474686791d4d217615381b090b701340248e388fdb00ec01a87ec90b34a5c41e485783fe44721e8d06d25a2384c1e8803103fd0e7e1cf801490a70fec28a814510a51fbe3f788370cf21fe60ca87f890ab3d74898485381760622409c8131d691ece0a287b2908316dc3128840909f16dc2da862507aa2136337915516890106020803e900b20143fe484b9ba206ac72647e786fe0e0477447b38e22048484986e701f91eb61c087fc832f1eb40cb479787ea0f5a3a7c1450f2d0f8e4c190fe86c319c413a413594e2120c550404786c2433a008c0470f6e3adc3a78e991d5e36fc3d980c51d0a00dc09a83e30ba60042177c2ef1bda0aec6f847bf836e4b4a3d9cdbf08c63aba02ec05d1be9011e026804b008e372234bc0290f650ba601b803b006a35720efc1df22361f9a0c5cd8f07061efa069c2e90d66189c0c540cd819a034a0c9c193032237720cbc1971bc604bc6f8418d9096063434b484b9cea064c7134849809a012473148458cea2a7c23f8a66904f066c413484187aa2d123f6c7ed1af9033606780cc81a7033406980cb1ae120fe74581ad1c6120f60158ea490730c8c35941cd9c263dbc0e682f3056920de0c781951c5d1d560d08e3a873f0d6c3aa839f0cf21fba3fdc46f07ea1fea41acad119ca197a419c00318a2346c3648ce6904f065472f47a18f7e1e823fac1951c99062e13b87f48313062c0c447b3805a059a23ec7b31b7d0cde347847d05021b2c4e083371309207e0818440873f06646da42738e2209cc7098721073d1fbe0c787ee902f38c433c8e4090273a4c33c8ebc873b0e743db47cb80921f2a02ece851d3239bc02e8e8090230df43f1480983323652402c37f07023b8a3bdc1cd00650e767bf8f870ef60e723fece8f06fa3a62111cda3044639623fdc66f08e611bc20b83d48fdf065471541d38fde1d520c4c1d3031236ac0d48e248f6f1edc6fa47a78662298a062c0c50f4d1fe60c78e268fdf0e0c6c747ad82661eb23dfc1990f7d031606980c48fdb362c33c8d888e731ce40f287e78b721aca3f2c2490cbd1ede6f786791bf51dee23c877b0cf21eda3f1ce890cf23a721cecf7f073a38ea3e5c04b008e366239ec73d16f10f7e23c8f7f07da0f7c9058eb085df0af417747c786fe35a23e2c0d709151f0e3e18e750352389a3e1c1a3033a391a034c0690f7f06546cd4197826a04cc0958e328317) (ReplayFast.packedGroup 6 0xd441a3834d1411204e118915e832f25c411881970971204635792111ed508be03c8071096d068e95e8b4d033f08bc382419d833e378472e819d1cf5067e0d18db3033e369a404ce611dde0dd474943f987f241d22f8c3af0be241d230dc61b0c421a4a3fec0e51ec91ede8ca87b68ff711b4941846e8ff33c747658d850d923c4a3f6c6e10f651f9e888802b24951f8e34890cc8eef1ddc21c47d78342069c71a47c78ada2ffc2bd8bb08d9726f436589f2888f111c78a47c38932127c7c247bf9dfa162c74946ef8dea1bbc35947b78eda09d23d9c6c722c91d5615683008e371c6c6c0824f1d8d1c6e12682491af1199e6c38f151e421b24766435786ae199a2e8c0e10e9d12ce0c88dd6872b0fe41f98394885f076416743fb8c3a09d2004c4b30bf6174400484b30d3a186438d83fa801312cc2fd84b30d3a186438d85d1085e00222e8c5f709671bb42e884b30e5e0cc433ec9f70afa2762259c4b30cf914d629a87548967174425947a7868e2af2259c4b30f4e15ac595833113c11e9e12e864b0ac606dc3d98331163e1e9c58347b393aa270c3d3c4ff0a7a3ae23cbc36b0ef70a8c18890b30dc24c323bcc33b06622972259c4b30e6d1dc64e98331163912ce37685d109651cbe591857d167d12ce87b86ed0ba212ca332c3190e5d12ce25986ed0eaa19942b58b848eab1d542c5858d1e5d1d5675c85891d69199627b802d00521c4c3458fcb06d6049c33480db208602dc11c821289671bb42e885350966124c09d44b3836e1994259813a894712a4251807c89671a443458499093e12cc7e5810d06d601f418b856e8ccb260c997833b0f4d181e1c088648adf15bc1b983711d1115be1d9837d1d1514d62c185870b0a3aca1fac33f139d00260048c090ab20fd2217c333067e26a4199833f13660cfc2b789a6814f181c05343fba5b6467c59f42138d060fea106c21b0426083475f442da67210b2214c003085e10a462d43fb8d0e18b20d1c1a3035238b210cc219144214d451240cf8cca11da064c0c91d26032c6b940c9819e03246c142b587f60ad21eec00307d20f746a14753920e25041cd88d88e9b309c1cd8b7c8e83013c02a846e8e73117423944118abe2cca1b2c3651f19029e32286010bea12a405384108e5f0c5c03e46e79a1a338a208c45108223efa32cc6591b851a163e1868486b711747be401586b600540ca88088cef103c5a242af9aae0aba331c003072e44dc43784ae8be3192476943d187a219e43aa43db8a760f6a1ced09107390d6e0aa835a827715ac3314133826604ea1d3c411074d0416285810480df169403744179fce17c219ac417066918e631c86768d57195479e42e58c220b92276c62b09d91a166e68d9b033e36b2334cdc30336065472e46618a8e17945a04659832a06646d345f3a5ce15ac3b8405b86a2016a272c7411d150a6614c890712a214e449644a7a0ea48f427d44378d36290a216c46f2052106e312861f08e5105672a81ab1bad0fd60048c2487bf1cbc3a689f6850f3ecc7db830884430884143875287a339a473986791cdd0ea6141828512f10e768b18207054e0b3a19bc055245e0f2c3bd431b8d56079a179c2f3031e065471642f39ce2068471f42e99ad606846b140c5818a371216bc83710d10b063fc8e18856b0ffc22a4287885a10a46b7427389c23daa135cd6703223552125c26f20b508662a08533147908065208a370a76288a0e5c2390395074e94684ca832f01cc18d4189871a132a094c2c11c060aec6fe408d8d3a1abc35684a6811308042f9405d9ca239dc0ce8dd2808f394495c8e76808317fc03e403f808200fc4368eee8023011c008872d029619bc28a8b270832052c33787110e5a1bc437b8515118a2c9c3128417083603d412884e121f1011e008866f0e2219d4023805d07fe169404481d30a2a1d6438084b9223e3cd437886f7268202349b6854d011d0236207866f0e2242bc191832520d23dec82c8476811301742d283ff008e004433787110cea074c28a87590e023cd49a0808920d209b40c3936d214d0226008866f00ba1694023808d268219d41ff81d30972103c37886fd0eb221643888477013244741358088811b01742d283ff008e004433787110cea074c3ac84b90de24d0420790af064a41a423b80990113429c0c3405d808e430c008866f0e2219d439381d300ba166c0cb91310dfa1c0403c81291e6a1bc437b9341011a01ac04490691dc209bc1368e13108204040b384190a9a05cc4269259019a09cc17482b7031220143f3867906fe1f5a0c4c21910c21ff2046c66f230a42bc1259069207901760e98047002219bc37e872d0de21bdc9a0913100ba2164035906904de384c3b9846d08320242035d19b012211ca02ed0af20d240f42594047802219bc388867503a601741ff85a509721bf438088c5226a44c428a9341028a01ac21e804708d6062404680b5103e1982046c367236a02320c4d2d10cea0a6c38891850fb6023410284e50f7e1fe2023c67500ba16941ff81d30a2a051489a829b22621c04023406b80ba16940e99131030101760e980110cde01740a28121212600bc77086e71e720bdc3b0846f0ff60fd432c85ff2239017639681d30e4e004433787110cea1bf438088c5226a44c437886f726820a6c0c4819700f20a1c15a840f207a))) (q (q (ReplayFast.packedGroup 6 0x198a058cd4f0b223532025c04b04120032025c6ff0096003c0b98003072e16cc032883480970034351869d0096003c37f806502e616cc036c3811065003e0c080030d5e16cc37f80651ed6003c66f8c8719c60304666400f801e1a7437f80650d520034351873103461ab430f855502fa43f402f913900f608c43578f6d01a6408c1f9827b00060e5c8fc820b007602043a187630702323455691131979003e006805f0d461ab4357869d02fa10fc007404b8d22068a007d1910aad003602f8003072e0f940068871237a003c025889108522d6c26784d51931012e00185b30ea617dc30c834b04ba03ac3ab88931a95003e0068f4700060e5c438805f0d46187c31386190d3a220c0bf87570e4e1cc414e90fd033e003c04480b105da09d43a2400f8c3e189c4478277068900368ef806d07ca082c02f8003072e18942d986190b6a16e42db800d02e6113c0f6804b0ea60dd426b85570dfe1cc40328811052a3cd4129906105b2003c17587c91a6603bc39e400d87ca000c0b9804b0702323468a8d13001a3142036d1df00d9026690e8c4a80db01b4116805f0c4e1abc2d985b9065605f49498f6b14be1cc43f8406da3be1bfc036806502fa189c357832b0162017c30f87470aaa1c9c87e877d04ea0bb41a2888e80db1ab43578103022a05f2032c003072e18642dc889880bf1abc03680e100be1b5c1bd8077045601941678e0e80cb01b42cf80e100ca05440c3406581c2017c36b806d06f60194396859f0c1618943568525004a08948e491070131017e03686a30d3a017c39a81a280bf017c07091e700060e5c2d9816f0dfe20cc1c0883480bf017c03687351699017e220805f030d02661b583550819017e37f806d0e6a1ccc10580e10b02000c01d86a30d5a1aa42d985b50b721a740a880132392026413d83dd051a13d411481df242e0adc8cb805f0e8649243b18c99020e32c227ac0e102a201b48e48099051a187c313874f09221d1c2fd9109208e248c3c687a08883167c03643d9800616cc46a88ff0736247a070c06d01c21b5c1bd873304560da635782cf10b90386036859f030601b439687350e6603845a686270d5e0cac012861f0b6a16e442e83110216465c056827506920da463a819919ad0ef619e8a7481c301b42cf8180815303840544115815a0222036c06d014b1b5c35f936c80db029403681710b5901b605291e7077a227c2c086270d5e16d42dc832b0e5a1bfc42e83110216465c84f809d2046009435186ad0b6a16dc00984f510b601b4146805507b2110422b803d06d604541a480ee90bb189c357832b07c50ef60528003072e218c0b783bd0622042c056909f01110ef67ce90fd011102962c086a30d5a1aa42d9869d10ba012c37f872d004a029411481df242e0c640c3817d0a923eb427a83bd06d60dd4206c003072e10345a443bd8d5a1a8c27a85fb00aa1d042bf828d11cd029639680250e661abc2d98f6b030e15240528983131e1dc486e833b077a197a052c5fb0e82029242ec003072e18642dc86ff10ba226611490a490bb21743998003072e05cc438874e9127405c64d474f8e9e01842fd874690bb1cb439985810c4e1abc19583990e8f1abc1f3cf6b07c7260c1f1898e8733187c31385b30b6a16e490b9293232e1d1a069c2eb01a501b61f28003007601b204ec09d10b9012e1f2800319be33740258c8680db0e640368cde87cb000c1f283e71a891df630f86270e8f40143a2c02506d20d24447400f80060e5c8f99023001e224a105d209241d07b600180810e8e337c66e804b801a312a007c04b000600ec3a187450ea21df40f6820b001e33c491c8c4c9127000c6278d051a060034645406d800600ec3a183990ea23514663806d18b922460018d4b1a8e326c0068c5e8f93000c1cb8d31081a34bc07787c919ad223e0018d311922476465f488d84560b3a445cccd18961b246714115a046216c08a485d99be04c465041158026000c1cb91f300764b146a290e50229216e0258049194921260338061097104e609c8cd5025e328209cc12d027232a2026c04d0092212442d85951cc9090e86a885d0485080e16d8e86831b06341018e308edb16d4389841921a5079e3b68fa103cd1a6e27a869b0d6213321f5c20722f20812099c13307d5222601984bf16011a6e34d869f09e9221e7118f3309a63caa441c003193633248ec8d4a833f4a440cf87f089d713ac814487b81b621ea41bc5891d210fae09b88370262378a1f4c3eb11063cc41f48f2287db121c1f5c3eb07d921ee235887a910b117c22d8dce87db0f941f68f28822b492408a83e71e4d01060208c6e91070f9c1f78f2690ff2b94573818515c5143e287850d00f921a62fc8702808317f40204349869221a243ec845153d21ee1f984b6908b16044228a7a8cb701cc32d487990f22d442418b9890f311fc5b340cf809e0154067427f84fe277243bc11317a521d61a992e91f3e407a437d2a71ea620ba436c66d05c517fe0898b9283eb1b742ff81f483e707cc2ff8c6e8247050c091486986a622ca433c1d1059d21863358c6e80b31af402c48578dba1b148b4485584760a4a429c6d315a9213e11f82b1039d213630f809908ed07d60fa922e90831f5c73681ad1c491efe2c187be906f04cc09b8df6903f134c91e8ea68e1b000c1cb870c902f) (ReplayFast.packedGroup 6 0xc3ad421580060942108c0030c6d025e0018096841f000c1c3420b80060fda104c003042908060018f8a83e7000c80441ed80064cf2047c003011d078e0018f8883bf000c7aa41d780063f020cfc00305f50406001810082f7000c921417980060b0a0abc003058903f600180fc82a3000c853414f80060b9a0a6c00308710526001830281eb000c07a4141800618b209cc0030d6504be56f83551fa1047633787388207000c3888721107100ae0158031083a10ea069c0d30205045697991731419042e0018ac9042a29f2081cc090ae23092077c57d1729039e1998b0c81c30a0c1c240d38aee4c9a060cdc1033206546d240b18c42107c27185de815b10642df40a585ae00548f482c10fde0f42036c06d10820654714409d8336210204cc7491f61023632e8874811313f43df40818d620aba037c74106b501b60c787d6801f04bc00740658cda07ca02fc6bd0c71012e363852a808b03dc3b440438cde010a012c2190401006e3538336802709f43d6400f841e0c32006c14122bd000e00680030b52006a001c00f001a07c4007826500aa01440068003072e168c2d588710025006e00781f10019004e14683d8801f004c006894b001d004e006800f01ca004c00d86d7224e0dea00dc013001a1ff40074013801e16ac006400f80364844012800d001e006c1508045002617dc001839710e2186412e85fb0eae1abc1678003072e16cc6938d4f19ea4d9415d8a61154d006e01280130c32097402285f700060e5c438801a808b1c040074025801a16a40074013801a003c0a7859d1fd200340bc870d02ee000c1cb861f0d5e16cc30c85b90e023e040f28c8f0dfa1a4c419837d00be473c537400f801e004c2fd802480371d5c00d40258c32097436b800d0d5e00947c081e30e8d00962d985b902d23eac1b4401b9a4e0df468c40138d5e003c00681771f02168c36b85fb07c61cc461d400f801a053400785fb0bee004c7f4800f0bf617dc009822d001a1cd49a440138dfe000c1cb88710c32097430f869300261d5c6a58d4723ae162403640138c32187c37f869300060e5c438825d0b66160439680250026019404e88330852020414280178aee26ea009c61904ba0034357817502d60e641f3400f801a05e42fd817702da168c37f86af00ca3dac1f187270a9e1a8c3548f650222196c246808d023a1bb2006c6af0132012c05680990096003437e800f00a601bc02a83dd000600ec0228051002604e43a187632632485402a805300a21abc2d985b5242206c46478881112a225c144828f1a52172c64e400f8096026435780ad0c32005c12e800d001e030404c8003072e006c1ff80e70d220b540b7885c8037005c30c825d0bee03040258003072e21c400d40178096026435780ad002d01be037821d042233ea037cd29041e342200bc00f001a026402580c102f605c437e91051f3a034c00b87310aaa0a5405286e700de000c1cb85b306fe0cec4a2865e80df0224070837f04ce348c20d8844802f003c0b8885c801f012c04c86af0c3248440d8800f04ba005a007c099001e0034077806e801f026400183970162003c077c5550096026490886af0362005e2fd83e2801f012c04c9211191e1abc0d880c101de1cc414a80e104ce106c43e8017001d03be06085570d5e1a7435686a30b7216dc26b919081c3347466b837119a90306006804b0132000c1cb859b0b4a21c406092110d5e0b3c960802701e638dc0c140c180060e5c058c8710a0502b690882ce814b0ffc2cc913a813f0d841b3409d80060e5c2d98d191a9e33d49b287e481330034380936c8113000c2d98a81153629b2036c06d17b102065ae9335170d01b600185b30e99003e35781b1001d017e6918d0b0cf234a2025c7010019006e3ab8ce106fe349a006c00d0149003e66e91ad10f900362d9800d23ce003c00d816f0dfe012a00dc06d0306003c00691e700060e5c2d986ff1e6e006c6668ad105fa197a00dc5b50b7201b400686270d5e0cac02f800f0c32097437f80890622465c08580ad23ce408c15b8f371e8e000c1cb80990162020400d8a490eae0e0468c408180060e5c4b6808123c600ec04e874307021dd46738cf905ba075a04cc0030b660e046738d191a2a346c2de84cf17a9022630c825d07c501b6006800f02f6479c37f85b30097034c79b806c801f00348f3814900be000c1cb85b30c3216d42dc85b7001e03cc70782b70622465c0258871237a09740b787530bee00cc3ab807f1a8e33d462f8d070856027a025c00d02e2003e025800d23ce000c2d986ff0112026406991e50d92003a044c6ff00060e5c31286190096113c00691e700be16cc06980c10e4e1cc48d88089062e042c24692ad00d902262d991e701a63e741c08833045a4ab404440c1801a479c02586ff0182034e00185b31115030602f804b001a479c37f8003072e189430c844f07ca00ec2d985b50b7216dc040885d06220c5c08591970ea6408c2468033213e01fc04e885b0e860dd41c087511066436c697923918a9012e00691e700be000c1cb86270d5e16cc30c86ff009621c48de8f47065609743ab8cc919ea353c2de8c0b02ae2cda025c17b0019003e679859519e1003602581870dfe019402f800d001e012c0a891c90182186412e8746818318940b085fb0dda019c027872b109a)) (q (ReplayFast.packedGroup 6 0x14c45e88cc8047015404d80530a5e00840118fa9086a1a1c42440238136030c011833910a1008e2b5802281870cc442f409b8e66014c04d80cf0042030c2d2835a819f14bc0108491019e085c089854311fe3d44481411380460dc417d40cf8a5e249c46e8f51265624e2061c0c30045026e2be802280ab0cbc198883a80a7013c02880cf0cb2014c028802300aa044c279809a822701440278659004600842cc85770ad624b2067c02100c601847b840538042018403385490a9a148425880cf1091008e029802304b2255c0108063009e01440f5893d24ea24ac462891509fe457c060402384b2255c010805100ce008c3858113127a046442488e10d161cc44b9855912561b7c25389150e060f6c4b0411984b20084011849303723e9c08c41b984b2044c49e89570ab224aa089c2590225008e01082590046255c030806711f612c40f792750a9a07c2011c06100aa019c4b380230372115c25b42df89e6132a12cc72d0e560184010806705be12da10bc53b0a72234a0f8c91512ae015449588c5076e13fc796411384b210644ab802100c2019c06784b91432159449540538e5a044a011c05500a623ec4b3866b2141008610b872d042e013c02a846f00a2106c47781f1002a008445c81610abe23aa010c051009e0154237801511de008c010831d02ce3f9c2b288e68837085c2ba8569125a3f9c2bd891c842f085c20d841d0afe044a20ec04f00aa11bc47b804f00aa11bc19f884688371ccc20d804f00aa11bc20e872711f51076393856912ad106e399804f00aa11bc20d88ef083a23bc46292750aba23aa20ec04f00aa11bc02884f30ac6239a20dc5670af215cc48e92751259044e089891481fb0bb48bd906501fa0daa206c4190a4a05b499644038db217621fbc183263e061a1f3cdbd033206546d043e58afe40721eec6fd21710b9e85c8fcf044a0d6c08d871f05cd09fe13f8a3487b30f6477d408981123bf42c38e9087b3160c77c4349902a0d221e8c58d106d0ef636384e102710be601484e10cca10ba16fc04f00aa1d045fd88488447175c3f482de83871b4c547419385f2070c09f40f78f62064c111409d8d8e136c2a2830f0e2a027418890c10e2a0a3407b90b30dc20c3c36382ab09b6170c30e824104ba1734180838d10d2087a06ec0dd037d0e6684590d701fb1b9407e43638ce20d8c9a0439781f2422a1c3c675269103c60a5813f213e03c47ce8f8f09d209da1bec4b31ca90a0611a82810d5509d61b7840304e90dee4ea857f13890dc6285835a86d302bc2d6435b80a241021abd23d094e1434279434b81fa049a1a4c4770f0611b21a2c34517ba1c9c4e8833f17b50d161a28b190afa15dc2bf8bbf17924be45c643458662274218fc6df03e5005e142801713860c7c1a489bb09820d144d086e510860cbc4c285e91052153c19989c086930a1400b89c30abe1cb44de4345850a005c4e1831f05064a544bb431f850a0bf400b89c30e5a15944de4017850a005c4d0831f065e261218fc285068a0bf442186df0aee26ec26085e91fb215ac4de4017850a0a0c4bb8349063e005a1a4c285050625dc4e08349067a26121a4d2b1002d0d1626e830c866f17040e890b2861b15f417ec2fd16d21ccc18142fb85f60c0c2bf8b510aee25345b0400b801616b215cc12701f60ae2181cb63060615ac5b542fb8e2e0bea181c72716d20bf619f89b885f72bec1998b68857744f415d42dd8dd648ba15dc34906ad09e68cd846f0cd61dca077c0ef17e615dc60340ef8afa15c4611409d8dc21b1c12e877a80db0274036405784f2015c07742b9a13e45ec7c0412f867a0cfc4c541098aee2b82073c33f135102be39a800a80af15dc13c400b8e5a15242a885530b023f6c17d800b18422f445ba8c250b3e034c08480570dbe137461080e710621e9441687c1105e1f641aa8633126e24cc2978715218a0aac51e82bb259e4d34302848509022e942f182e71f96307454b85b10da217ac2f286c1182e1b1430680af09760c1c4068385057206d492484d88213015c61280e7105e1f642bf8ba50212178c09790b9182e179460e412f8dbe04bc54b833b13d504be855819f02e2057425f81db205504261d689ea81cf0d547e8857d254e15fc60e8bf515c20b9c5d240579d2e2cca005c2fb0a92154429782dd00162dcc5e7863d0d720d542be857f0f222fcc5d18c1b2172178c2fc8e451829002e2cf82dd05f615242a8852f00160d5417e931b10323d14097857d0afe015c07382e706662c8202bc2fd0212151c19c89e6801714bc1868355060615f437090c5063a14bc7d98fd10afe1a5498d88210fb2002c02b82e7144e46842f18fcb0779015e0778a330cd6015c4eb400b8a5e4c6c41087d905b2002c8d085e31f960cf454a430d825e0c0e415873b26361ae41fa412fa54e15f42bf812f15962afc5698ac52172178c2fc8e4515b90bf635c8333162d0bee2bb82dc85cf19ac83b9175079e4b74262845c85bb154c5da42c58dbe12fc0cf42c38f3a28ea15dca3d05063082077c57f01dd0abe06d901a8007000c34041e78006079a150c003258d0a7600184ea8247000c091428f80061dda146c0030fd90a26001934484f7000c37742138006084a13bc0030f650996001918c84bb000c89241c38006070a128c0030f01087600187bc8433) (ReplayFast.packedGroup 6 0x1a41c08373221636ea054c16906b208a47c040038006028618c810d0609000e0018317014218247e5872b054a1cd403d807305f2420418281690809000e39880a1054a1b1c38a843b03e203d436f811902fe0c7c0dc813901c6155c26180031f02384427983f324e201f2001c43b0e2a057405480030852127c21040a9a696117405440f58d221cac0f8843b0e62028415280f50622457c1da908081eb1cac0f880a1054a0c1416780f501ca036c00480a1027e052c3008fcb02e242aa0a5c77b1f0607840e38275232503d615283050e5607c405084291f96457c25190808153108410940a1854a02843808f8081431bc439883ff054a1b1c38a813901ea03c4050823b2562252c26d815d02e202a414e8735042a036c25487570cb1028638a82a501e21b1c07a813906160ffc05084db02ba0584054829d09861cac10a836f09520ee43bd40a9a576084a050c2a502960ffc3638241064a046411680a10926129405481828617052c1ff8f912326090416285a50a2908b60a582fb0a29089e1168226806f012401b830a80cb01943b9444f889e1684229445b88be116c6ed41a788e206b40d781a71b2912fe6d981ab1c590fee30b83fa8973383470082571b250d0643b9357068112c62408736894705c4004440582e205741628008876b0ed400443c78a3e155a1dac1610aad018603092f51d450ce6202843483fb150c29c833f137503be0fe84cf01dd07f672b8dd903223a7a077cddf1cb5015e077805701a503be39986ec80af0fd402b83c717ee0ed417e80ef06aa128c3688bf10daa2b4c36786332606208423b866b06720a0459081fd1465128e7d9882b0e764c0c1fa43c78e6a1bb21dac6ed0e6a2fdc1aa86ed00ae12040ea8bf701de124420783b50cd60f1c2518edf0fbd0ed61da8bf1102a17547e485e50c922fba251c057094607243258477067e034a251cb21066211de23b85770afa275a23bc9ed0ae227821fec713097d0ea625885f285f300c417c427f875209fa1ccc73509450ca61fe85c4844b1c441cc4211a1723f3c11283cf07ba13cc17b866b08ee09bc0ff86e91e7e01c4911405f8a6e017a105c6f70421047e1cb83290566422a07dc11f024a131407d820a88eb15747d14437871a17c2041c6750105085623a86df086e13ec10a84c305f2052225bc1c71f5508c633a823081430ffc2d38758810b0214050449387fe4462238c471034a06846cf44719b6206ac714440d9f5a363a1abc6df26dd0d06543851713aa083c1a08bea85df157c4fb420f841e1ccc1a2420f8abe0fd20e4c40f041d056e2bb856b18150156190811880271c9c02a80130abe2ccc0ad872b0e51056e393801300aa159459486e50e5a19d42418569162a157c5998f511e9a13040db86710e4a3b8438884231aae10340ad817109260b241ab84fb08e21c0437b8335053a10e40e482ef14c5124e08f90650462201413380ac80ab004c39687271679004e39684b70e56157c00984830e522cc2009c4b921ea157c39684b90e2e3b8436d8671268213342a0863d00aa151c00993030e321ad41f1849307e9004e2a081b7104613e42cb84fd10421f642af80e708463d3439482c90c9e0e5c07c8fad20ca19fc1188012899b1b6c2a084230d7612bc0db855f0ad22c2c586833d0982296458486c7083a105c98181e31052208c27c816d02e2165c40f8df4897f13046ab8020897b0cfc4d244b98aca1cb425bc33f13551236984810103010ec62998537068909de2598a1d04ee15fc50842778966287413b857d142509de2598a1d04ee1c4c25b42778dbe12f42608f4d04ee12e436381f302020a9c24683b0897b12cc50e84b78aee285213bc6df04ee12dc50a84b99ea2153c1f144b7896615dc50e44b38e4e286c19f897489631004376435d868a30ac1ae8b8089573b940c1446588ca0502178c2a30d8e04fc12e82f11f01129e31187231f21128e285800a894305841db4493882e130418f81e3054e12361e481ea89130cfc4db44858aee0fd61fa87330e4e0d142b58bd287eb0fd45e842e7879e0f7417384f284a3051412844818b3e168c2cd800a877b03d495a402180420ef217cc02105f10276010809c86d300841b4400b8042002a162c021058902be01080ae80570084015411d80420472020c021008111d6010850e88e30084444446d80421a6a22ec0210f851106010866480130084004443b8042128a053c021014d02060108080887300844354273804209ca21ac0210f3d10be010871e885700843294429804217d220ec0210bd1106e0108f0687b7008431443b980421b321dbc0210b750dc6010859286b700842a5404b8042012a17dc0210a310aa6010850885330084283428f8042128212cc02109ed085e01082a883e3008425541ef804213b20b1c02102c507ae01084d6837300841dc417f804213320a4c021097d046601084bc8227008424440cf804211d2061c02108e1026e010843a80670084019407d804201f2033c28f029214d2031c58d1df101862c5876480ab00847e790b9079e09bc0fc86fd09e213143dc405187a23a3a027c1951b75008e317867a8043014401180210b56013a029c0a902fd0146031802122be008c027c04f00a20052011c0230136008403080670e621b0c83d84b88047014c04d802302c20a62011c0230136)))) (q (q (ReplayFast.packedGroup 6 0x3c031833b1525051618890c1013a05c40b4869881330264046413d8abe04f4393833b0e6615dc551413d827a04ec39385770e662ffc0a28331167d051639986df0e6230d41d882fb02aa12b43e987b500c630ac1ae82d307360912031c64700950146028858b00c504f6399855f0e4e15dc5c0413b8e4e1ccc26e80390dd904e61858274822b09dc57f410b87b216242c28efc80731c9c01c86c3021613042a793310a49042e39980c682131aec19886cb027226d423f89be818f04ec3e340ab8a3a107204cc347102e0d340098ab4811b0d341aa87a6807b106401e40398a9e00e203dc3b706d601b202fc2651f0100e639380390a4e3d44399872f0a4e15ac2b28b2a80733d4419887270e6619f42b2856b13c1007e22d8ddd08c63c62007c3ff021608d40c285af0c6a194433a800f0e661b0c01c83ad1f5e178c03d805f0ad60234198801f217221fc2a3833b254e2a7441782a50c7e0c7c606401f866218d43288ac7003e0cec9538a77105e0a9431f831f173d02362b5873307fe00e403d805f075a178c361810b011a42e483d8b52811b15ac39986c307fe061483d8b7a80bf1ccc361805f011a0d4c0558099106102ae328917310a63eca04cc3ad0bc6094c38e810b06a61cfc19d87f303d20cc44308c6f161e29dc311823280bf1c7439986c3030a0d4c2d782850c6a194404c8749105e20b44188f490f6a1e1c3e087a502120cec19881d10a8e023454e82a520560b3c1838701070a06cc83d852709460c34606805f0689023614286510cfe031a03dc3ff0072194439986c3046a0614384807b015620bc046878724de0cec08481d121662a742b18a8c82131b0c17280c7a0f60c32055c3531f660cc4084408d8ca23ebc23c83ad0bc61ccc361870f021608d40c28353105e1e3c19d8b2f01560cc42a382ab03be02342168fcb153a157454a408d975615745d0407b87fe00e41d685e30ca23ebc085808d217219d438e87330d8601ec19887330d762c3c9758474811b19d438e86e100720eb42f186511f5e1b0c1ff810b06a602340638fb30da604544308f8321661de208ac73305222e5c9758878818f19447d7873302160d4c31a882f05020cec33583310d1e3ea452c408d80720eb42f182530e3a1ccc0638861226607d47c1922903f642cc19d86fb076e059420c816280731c7439986c307fe042c0c283530c6a200c3ff87ab1e8a1e24198833b1f661fcc34a86d303d200e4046810908020b742f185c103a242cc37d852714b9042636986cf0a8e0aac2b58577181a07cc5fc408d8d861ccc063808d0ad62eaa063c7330ad9023638e807b161e2964104847480f7077c1d4403986a61ffc3c487f303d23d147d986d30d2a19448b983ff06760cc440187ab021618d403d8039156e2b1c5268ac30aba0a9418f8ac480f70d4c3ff8f451f661b3c328917307fe0cec198818504a61c7404c854714a60dbc0dc403990c23f3c2f186ff14a22ae42e082a510cd003e1ff810b030a0d4c12986350ca20cc4046800f259e1ffc7a2878922e604543f98af115921b4c0f48fcf15b1003e1ff810b06620234129871d0cea1cdc0c28353050a18d423c800f050e1b543698af1159201ec56c400f87fe042c198808d0cea094c38e84b10e6e0a5411a8353050a194438485ef0bda05141b78eef0ce60424417878f24de1fcc5978261084a031c7a28581090e1eec3cd82530cea0a5414287850f460cec01c92c5036a0e14745813d001e047c2d48e4e821345cc084414587fe042c1a98b150cc22aec36e866b10dd042e11a83530b5e18d4328870902164b3c40087ff0fee1e242308b2e821708d41a985af0c6a1944384845908be1fdc3c58b12811b051433a86e10e3a1cdc1a98651162a1c54155810b011a2e6c3698fb1105e070c19d87010a2629f4178830082170b6438e83e50676042a0e1c7d906760eb48448a7c828b19d438e84b10e6e0ffc0c281451ea20b9c2bb8c1c828b0ffc0c28353050a18d404681450bc60c2419d828710061a5436987ab066e2a3a0a2c2dd028902360f48f83011a42cc19d81c2828b151c38a833b15561b1c3bd8fcb028a0f0a1ffc33102b61c7433a8737067e2d043398ff882b70cc41ff85270e66056a1ffc7330ad62cda00dc01b0bb9008e2f2881d0fc2008a070c35101c10f0e84986e104b9015e2be857700ad07e6991916d03f20f32168c3c305a23aa42688df287cb0f945d285771775009e01680270202026a00ec88500390f3e160905b0f410dc610483b281ff1ac415680ff06e10f0e16884cf09aa37da1dac887076a3ca426a8e20876b13441da43b38a361cd41d943b981ae497443943b5899e387a1d9c5491fde3d447c98397244a184c7d64277802609da1bac6e5252e0ff21b9c771066612f2185c30706fe15ba045c7db01ae02ec05b866f01164bc213ac56f06ea0eca116c4e5035e066c6db4215842a36bc0cc8e6a842b06940c78db8842706840d28da683e30bac3bf40418bfa01e403a866d10da01041e181f9006505fe0ca8d6082970824178403d851200f404d4139890611ea095c41f006503d60958aef01ea1c9c576412b825615ac571412b8e662bb407ac33f0cbd01ee1738fcf079e0f74835846f09e645441b4401980f601cc00c807d0856223201bc12b006d038e152822701b2436c42a8f9080d3) (q (ReplayFast.packedGroup 6 0x7c10f86f30e02010c395929707fa0022021c70100b6087c02c86f90de6007c37f87070e260c6418881ed05920c5c94b825900524524010809316da19bc1b3823903ae010c0ed93210502019c256404384722db420c87131dfe073c021826f20b20fcc056409386320c5c12c914900520c440498099017a19c49a08183005202f411c80b900ea00b429182af000e0afc12592cb0501026632c80c10e0e160c256409384b200b401492970e0e1fc4884801502de3dac3c981c706c20d9c0da87af0cd21344060405b8e021be4379821f003e0c44057871306e2048c39683170632016c147842f0e2601ec08082af012619640ab83f90e0e0dac04680ef0369024e03d85d1030d016e3808369003f024c379821f003e1074209841b05c2148c26484c1083e1064055871306320c4437c81ed01323fcc79d80410e0e0d9c02d40998b560c5c38086ff0671024e379821f003e1074209841b05c204ac260841f08324c1c05586210c56101c18c83110e021bfc06e8fe90ffa1c1c30d805926820d9c1b081c5095a06d4084810b0962109c17e82550cbd007e389821f06320c4437c81ed0de61c0437f8093006200a40168021013e05dc383801f01ba06fc08887fd00ea001c1d58099033a076c2e740998e0e02620cec031063206fc03a8029005a03743fe800707560c5c8a4823d06b21fe425686670b1e067211ec2c70479001e22a8299000d007e10f8093013e1c1c0bb86f90de60c6418b914903e600c43898029004200b418887010e5a1cd42d581bd011a14a40b4835902d61e4c0e381db269209c405b823d089a44bc3ef801f0bfe06d4702857d04fd08f65ac8245036905de049809f043e0c6418b914906221c1c1b583670e5a08e47f481110a520d840e28358813f1be4379821f063200c43898029004200b418881ed0b46147c0bb8fe902224a2c89482730f26071c2598471013e0daa049c21f06320c4412c85a301ba04440b6854d076e13341b3809b047a024a266c4b30e26087c18c83110df207b423844bd89522db408444b3843e0c441a1909b0131109687a8424896313fc38d865f20de15844da44ad87ca26ac19f83a887cb0ccc0fd400f801e0f92254c00f09610f1e00783c68683003c1a04357801e0d5a252c00f26ad062e007818a81a7003c06944a3801e201a249c00f260900960078024826b003c09a4045801e011212fc00f04bd121e00792e288f7003c3ab4475801e4112237c00f12fd118e007903e88c3003c614445f801e2bc222ec00f1575116e0078ae088b3003c56c4447801e28f221ec00f162910ee0078a7c8857003c6194429801e3042212c00f165110860078b328823003c5fa4405801e30721ffc00f155d0f8e0078bea87b3003c57443c3801e2a821d8c00f186d0eb60078ac88753003c59e439b801e2ff21c9c00f16fd0e460078bae870b003c5204373801e2d3a1b2c00f18090d760078bb886b7003c5dd4353801e2e221a7c00f18810d1e0078a04866f003c5d2431f801e3092185c00f18410c260078ab28607003c54b42f1801e2aaa177c00f0aad0bb60078b5485d3003c51242e7801e2dd2172c00f15810b760078b0485a7003c4e042ad801e27aa155c00f13bd0a8e00789f48523003c4d84281801e193213ac00f154d09860078ace84bb003c5ef424f801e2a12124c00f1639091e0078b9080b73f8c84c805b017a11c20c7ceef035a39420bfc2e9031e05fa065c0cb2029091612282471e2e134470b424789a6133c70d4245888e3c7a11ac43d032d087e1078161076e083e00783e283bb439c09f90b682570e4c264812a827b003c1f1831121661b8418782a30b021cdc0a7820f06ca1dec18081dd043e215c09e85e709ce3d72107c00f0b021cdc38883e3218206d418886e1061e1b1c078825d0e0a082477085e303ee07e435c8333067e12cc4d782830caa3eea0fcc00f0822157c0fc41fb801e4b620fcc00f1d2d07de0da853f0a62003c8ab8331166507d6156929e83bf1b1c1fe83c903c5070e0ef899303ea266c0fb81c3133107de2b489950832058497d8565132d07d60ef8993038619cc4cc41df801e0ccc4ce41c38abe266c3968577133d06d60078372836707dc3aa4185801e0dc43a583e282cb003c0b28c370aca30220b2c00f0ad615f45fe4163801e455a0adc15b1af609246ba415b849e0934761413d8dfa4b4209dc55f05850166007873680730bb40a181ec802f262c2af898c801f1c9c00b800f00721ccc02c80638ad6278a02cc577002f003c01c89ed0e660bba007c00f0072083a007c6c320f604f4007801700720cc4393856b1669005e01c873306622cb2007c727027a1cc4007813b00721ccc02c815b06062dcc55f86df002e18d419d834f0daa4a9c5358287105e0bec1ad80630722178c3ec815d06de2dbc0fc917116e1056e09d813d001e1cc402c80390e6619040b18bed181e2b6c36f828506760d3c36a92a715260a1c41782fb06b6018c1c885e30fb205741b7815b03f245c46064163827604f42b580598e6200e43998bf718262ddc61186df0a7a120c142816500b23064031816280b3008c60f90b90bc6091c308805882cb00e439985f2801f1cc409e813b00721ccc39390c505860a540078c1316ee14f40a2816386762a62007c731218a1ccc01c86e10e2e15ac5f68c0f146e) (ReplayFast.packedGroup 6 0x640e485f2803308cc11f8241058a0f7a004c037000201fc00d833f008202841528715218a1b8414690c1013a0f1c0b481630012006414986890d1a01d47e5851501e2012c3bd4041806e006c01a90ab02aa01fc19f80410086270c58889d48083000403f833f0aee018a01bc07d006b1cac0008037090e000401b80350a5e006c8d286db00fe0cfc82e819f13c6070c4be89f325ca19541a282ef0d7215d47dd89c70bc6062c02082fb03721314108815d053227c4111865e808315c44ec40378abe006c01b807f067e1b6c0cf83f5006a41740db89e912f6159458d89d7104a0bec26187a502ba05c421c830701c100de03f833d067e00da01ac00100fe0cf419f8035002d00de2af898a806b0cfc00d91a520ba0a5401b80350d8e028407d800100fe058c0208e510036417414a81b703563a4c8c48dd2808301fc00d803520ba04ea01bc0350d8e006c8d280a101f64174000807f067e0bec14a8163006e09fc2ac82c2806f39dc0d08e50806b1b1c00d91a5014203ec82e800100fe1c5419f803509b60a54972861d0c46058c02382a100b900d600d905d234a000403f833f02aa00d44f18295038625f44f992e50caa058c1a28b4b0d720de41ce89f11f761fac76a85d3080500d600d807f000205640ae81550db6067c25d905d234a0cfc4f182950cbe070c4be89f325ca1adc1a682230bc227c40b189bd03a63bbc2ba83db138d0006396800080330c4430381448003006c03f807d0e6a0a9400c8581067e024c240800100d208ec86284db038601ec0ae81590152427421a80410cae45cc415873b0e321ae4242400180360a940048035000242aa01ad0c506220a5404c4009862e089c04c400180361c5436380a103da0234152807f067a0cfc000816f0fe20c14815805f0dfe1c040e8813300120e047068e511e023bf408380ed07de405c3b58ef50f9a02540c44009867a38fc7498df91d7a3ae408380ed04360fbc80b8767006e272c3ee828a80031c5436380a103da070c004880901920dbc04d83811c7e35cc4328049006a1bfc38093211d7a3ae47418f7707de04c43a180cb0eea000204dc0c910123a4c728837f025a3b9c0c886ff0e024c846e98f011dfa3b2413783ef07423b52004c15d011a0a9438a82950536038c95e92a3047601d413482630012026c74d82031c7d026e1bf837c80131b1c37f82652642001c83a81cf0b9e044c004409990ca0dfc724407d80fe0cf419f898b0aee264200cc07f067a0cfc00c898b0a72262200cc01b0032431400d833f00fe14bc03e807ba15605640ae87150d8e02840f682a500f60c14167816902de026414781d9058a11da04cc5ad073211543788189033d01ee18b828f00f606f40b58435018611541f883a305be0992049c4a513a9006600d807f00d20062046c15924cd01f603f81fd07ea14ec2444069854a06f40dd8069215608cc0ae815906b202a430e823f006601f40f08603074a1c0a034c715051a0c4486082f502d205d426d809d05f618743158189089d006639a829500360064855836f0272419c03d930100d1006600d82a50d8e1cd403f833f061e0c4423b839906ae0064217828f03fa0dea03fc4a1003501ee3808368801710bc36f850b00161f5421a40678e260c3c0a5401b867e0ccc03f89ab00f60ccc19f8067136615dc00d407f80ce0ccc19f856b136501ee2a4933280cf1cac033406f8a9a0dd2033c067067e0ccc4d74067867e0ccc033872d1355019e033833f0666120c23f804d1346159487a8a190abe26a2033c33300ce013419f806f13561544999406f8666019c026833f00de268c2ad856100364b5c87a406f8666019c02685650abe43d450c801a80cf18c41998277259e200439d9303036901860be843f0301013e10984be803f007c82d832c809b01345838061009e0614186406195fa01342bb8b06809f0134583856b15fd01363968aff00ce01340308afc809b1cac581804f1fb22bfc41484c10a5a05c4372806f21821b1c1fe81e307920132037c2dd067a295a033c56505f90186396855f15fd016e0028704809f1064209872d009e2c3c1a2811507522bfc35c85430c1d013e39684190826013633a86bb0ad210f457c8b0904ee150435c83be80874a8418f402b83f60ea2013c1ab009d007e11d907880370ccc073400985020502002c21f000a0edc37c86f306221c4c10b81f3024600ac00480ab0a9a007c18b86ff003605f4163806d02fe005416b807b06ce08740f8826d21da1cac12981cf05820a0404d824d0b9e01fc88a80a522dd006e87e8014800b016c0b084ad0012153428f817302c2087c379871302be0084021872b003e05c4380831906221be40f690fb04ca02ac013805b0dfe018439182a706320c440f6802102f206d400284af072a006c220834901b603043d784d307cd001618c831103da0c5c00292ad08e60304084858b08f900161888367063207b415b800501d201bc1e08440800b014406681330212109c00280b903e201d4709820d07ae01340db8ebb0eba37d2002c051019a04cc06087af018a11f4280821b000a09aa030c72b0e26087c18c83110df207b402d801f0de64d045b68671095e02f425e80f680871c043798713043e0c6418886f903da43ec00480ab00b6007c254836b011a12b403083950882127c063400980b6))) (q (q (ReplayFast.packedGroup 6 0x42e41a1919d0002008c03e803a80471bcc38086f90dfe11e4384871d00aa029424e80bb0922033c1de802280771c0427986f3008e467423483c508d6185426286ff2172137437c800500aa001c3fe8015018a03041f3808f0d2e0fbc01d809905d60c547e580cf0f96043c04680bf02661ebc10d84d3218d02661b39197013209f41fd409f8e5a02ec04f402388c6008c064824f018e0ed2011c0f508be0b9401182608193460c36a829f105a20ac405837704b9031e17885e504e9027e04f8054808f012c012802f008e033c1b540478df21c04379803f008e031c0258051000a1bb2063d0e309e60464232408d80aa1ff400387110de61be4380808d0f42006c16040998ffa001c388923501fa13cc04c808d0f4102ee24b849d088102c6013819b035e365a057c3b10abe0c7a056c22b086502ae260930f22ed001e33a8006809319d4024400b8cea002a054c6750469029e33a813c814b19d4254409f8cea0d0204ec6750949026e33a80a4813319d443d40958cea065a049c6751fc1023633a81a2811719d440940898cea124a03cc675234d01de33a820080eb19d43ca40618cea404202cc67502a1015633a805880971cac02540518e6a012a023c687009500fe341804a806719d479a402f893e012a012c4990095007e24d804a803b19d4140400d881e12440ea844d240a11cc33588150715001e00383630529001e25083630e5a007417780070e5a0074012804b001a00bc00f8efb090625dc19f82e8805f00041c2401f800e1cb400e8025001a204c0db8e92803b0d8c8d980070e5a000400bc4470abe0e12006c00108dd001e06f804b05061cb41298715234a007c391801724a6001c86b909f2116089424583970f8a003426e802f005a03ac262817b0dea1b1403a81ff25920ebc1f48e1307a612d4239903d031611ec3d48efd25561412003c04b234a001c00f80170e5a007492987230e2a121c019915f1fda1ff440981472366103c0f381290abe00d6097830280671b6c243810b02da11b41db855f0aca04bc208401d8e5a494c39186db0e2a004437b820b12961c0491986fd00aa212c243847f003a0ac41599073023a04a4019401d8e02094c38a832b053a07cc216816d05c6081400e8033800210ea00ec0350676058a00bc01f000e1cb412987150096005c1e782c10f420c8c0b09301240a121c02880110dee0a741fb867705dd005e8d28253213e005c90281c102f9005e8d2909f003e1c8c003872d0db61c5400b9129076e05f40c082ef029a01842248445064226040f2801d02320d2a00ec6f90dee04a402892e10785005e8d2909f003e1c8c003872d04a61c54192815d02c20a5c9128fad1c2201e403b8033029213bc3e780170bf2081442785c70b920504044818b045e014400e8a77067a0e4200bc5e31c220d0c129804b229607a4023880f0252005a019d1a51f5a01dc00f8e11244a0a5c0ac816102ba0c8c84f80070e5a094c36d8715020618349648a4701120bbc0198047040a04a41ed803e811302241a282d106fe3672019c077063604a44278033066a00fe1178051152615d453b401f807e08b401f8253234a007c0c6905b0db62db200fc08b246a007c05d86a100e203ea045c125024e01c43b0403f84a600fc8c4808a807f469401f816100064254342403fa34a00fc08f8684807f001c8d2872d02ba05641cb816d02d6464c019808d012600fc1c7844d08f6374c72881a91ddd00fe8c982532462081c01f847b074e058c0f2815b086206a412d8e4281271cb48d2816d02d605640ae9193006602341cb800704a61b6c07280930ede0e241d3923103ca0fac01f816306a2056a049c0e50126185c392409385aa063c1f9863b08f502368c982530d62044c946838d064e081c30e803f08a611ea003c6db094e1c9425384a10db6067c8d2872d04a61c5436380a103da023404981bf01ba457c03a80d71b360694713815d02b205b40b48e51000e0c12049c08d0e2a1b1c05081ed056e1e8416083cf1c6248148349301064a115c3fa80cd1aca01d42c680931ca20bbc0c58171084605041828de508861bfc380813705960fb2046c7150d8e02840f681ab0342065404687a105820f3c902906926020c9403a8e8f01263a4c177818b02e205041828def08861c040768e8d07a2405c74840938a5e11ec21b8454811b02840df80dd22be01d406b8dad250e05740ac816d060a374c003c6ff000e11ea02fc23900bd009e0d680268103077415c407f80e60be203ec72d094501ee07f808080af1c7402b40699f1e02c202fc0290fa1012e000804b0616017c2bb834e80bf012c185872d0abe10aa025c7290096130402f834f00d21b941d9842b0ad20d7419781df07fd01a6394831d0096018e104820e80bf012c2b58185085501763359288809701741a7872d009501762be836480970d942b2842a80930a543808138808f0bdc8b140458326427a021c57705cd010614b83e1265900de241847f05d900d625c82bd1bae3b6412b8ee68037001404b9346803300040e1833108b9002636d836716d9000e3af816d256d0006000803500b2000403f801b006e002400c86450006028438a828d0622430417a804122520bec0f780450312112a020c715051a05740b8816f014e001c15a8fca80330cfc00d8035006e0024322800100fe) (ReplayFast.packedGroup 6 0x16396801307b2000c1cd8117002e0074008866f008200249a08005003600ac26f8022805719bc9a0801d2336099c72682850545008e045809305460a1472587e70f41006e7338e530116030471e82670706393a009c01b006e004c004809080431594155401b8006159419882aa802f1cb400180170852159420840178e5a000c2b8855f0735000e396802700464914010801b005600dc3198003005e0d9c047834d012e34b411b8016805f10242058336800700142608d5706ce02f47818003008d008e00d9235004e0d9a00dc02b0dca1c4401b80130ce200c491a8ee10066006c363847b05de00f401c808b046200bc79f81ed0106008c20a40398d8e3c3437f831700720214035804e807b00dc24181fa803700ac0188ee1006619c401b8013007a006c1978134807b1b940458231007a3cfc177802e803700cc91a86e50e2200fc32d86f91eca00e4043801b00d500fe23d82ef1e1900f60458231012a020c206821480671b947a680ab07920ff41074031806e004c0fd9245004200ac01b855f0ad20cdc00284c1036e3a6412383b90a7a375478681a502da39e2015c019005607e42608d5705b206dc01b8483060e1b9410780250d8e0bd420b83fd02da05c40f18031059a0f241e68f63248a3a1440282db006603ec71d403b8abe0ab201bc001006e013419882d2806f00dc0008353000e012a01bc001006e15ac1c94037802a010a01ac00100ae00d2016c00106120cec1a34021806e022200ec01d25ae0082014d253070d008600e9181003a11e402580110a9a4a2c26386a50d3e001c02d802102d614d4256402785b20062010c41308a20ca422a401d8e2611e40138419168a00a437183cb003a355c010802c803b11e4013804b0cde466c014803b09921ac434f83bb002244fc371800708322d14389800500b6215c2ed90fd003a00f410e8059060100ee02583bb002210645a283cb227e001c0af851f03d6001442b802d003a1db41448049027e090a014c029005b00ec02540298db6012c003802708f219bc8cd86c700523d3c99681710832355c0a78b45247a1c4c5b68021066a0f04008800500b6087416685c7015900a60138479009610645a286a50982131c008923f00b5009e0258027090611fc176800706661a3a013c04b0002022200fc475015d00563968015055200b4339801f00ce422a00fc2a90ce6005410782a7001a00a49838549252e001421c82cf02d2076c3cb81a6802b005428d80150766046c154802d0a9201ec94b8fd909820034389839904f604140349264802b0034396803f055200a400f80bd002a0114013403f855200a42a4801f001a00fc05c807301b616b402886fd00a6026c0364053803e0aa42a4803f001a00a405c80db0b5a001437881b31fba05840468138807f00fc00f801502c2083a01fc01f002a0584013803f0622023201fc01f002a058401382a90e5a0dac8a086e103e9007e09f801f0a920aa40168f0f0b5a1cb401f836d055200a42a481612366014a01fc2a9005a049c00f835f0102083a00fc13f001a15241548029005a04840938f0f00e2050c2d680b9003e450402f92b3007e01d40c3401f8fc604e2006c94d041e003400f809f00c200147e986a50d3e016c248849d092e1ac42a48949055210647ec871300ca04340a981b1052e190c0ed84b7015a017400e807680cb125c03f842e80c30034248849d00c2007a006cfd30d4a1ac42a4894d129221640af8419013e3f6439687130b5a001402882510dfa144413c806517ae02cc06c80d505fe0aec0068437014602941108799107d02960ca88270cf2391a051ce59032a3a82032c7fb0186019405b409f929a25247e981690d6200147c0820e813315dc2be845b0766116204bc3a9012315a421e408f88b615d41d640198032012a03cc55f0841006603c8018810b006c0888023013501e6003872d0002029c015406780ce083a02cc711027e0864090881b02f9006602580070031015e19d82ac809318ac99b81ca804f02c40138d9f033238d2023c1af033636e2022c16106d900be0088007004a0044372872d000e1c44023866f246a0f7402280570cb20054024847b04be4c7c37e86c7018a023c2f28649005e000423040578e5a1c440038011008e48d402286e500ae4d1c37b810080af060c179808505820a140b14047800e1c44023804500ae44240c3818301e64d1a022c045030203e498440578022001c3968659002a11ec024816f09560ad41cf80790e02028a024c6e50e221234363820e808f004437287250ce20122017c58103ee00961ba820e8047008c38a871106d60c54189842f00aa009401780ce8047011c0118315062610bc38086ff1f96015401dc007041d008e023803b0046001c02a800500ae027a01dc023008e001404680550cde1ff41b3803b002a119c10e80b504da02444b880a900b212aa048c01501b61104247808785de11ec179403b86ce1ff437986f9000a025c00d883d02ce02440438f5b07e60f5404c8441099612540ab803a8133015437c80050dfe132c0e6408d8e5a0daa011c0470e021be437f861509e6131423583c508d2008c7768229011a1cb424e80bb085e033c01987b706dd02368a186f30df2001402a80070ffa005404781670c92021c01dc2ef030d008e38084f3078a185425d80470dfe)) (q (ReplayFast.packedGroup 4 0xc028801b001e00141988013002e0062002c0090022001c97c8004800f0024008800d0016001c03180088023004400480150ad2002a004c00300a20062003c0070011006e003802c8033001c00f4017800e4bb2009c00706e50046003835a801f001c1a3400b8002001c0b28001000e002c1d883e507524be42bf83908017001c000801e800b00140038164800b0014003c04b0007000c38e8013000e00040088002800f0004001871d000e001400b400780061c74003850b00a9001e31a82850002001c00183550e3a15dc2bf856b001e4be4214800b050e1b54368809908021012005c5e30015003e00786730721002e36f80030ad615dc000800725f210a401a82fb01420344005842f218205a41cc401780061c7402a40078006001c38e8013802a0152003c0030026001c2bb833f0841004e1988001002315dc156400780020a42001c0170e5a006c00b801905b2001c38880130d8e1b6c00080030752092414881b7050a00742a68025002210941a584ff022e38f40148e4e803b005c003801b000201e41d4401b802e004c1988001054600840038001003601bc001401b800200ec15140178002005a009c013041d005e03e80548027000400383e3000e0272004c58102c9001600a80d28007009c396801300060e6c002857b0721) (ReplayFast.packedGroup 0 0x180010ad6002a000c0010009000e0018050800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26387 : (runProg 6 (evenMask 217) (s26387,get4 s26387 0) p26387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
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
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h15 h30 h32 h47 h64 h78 h86 h96 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u94 := (R u30 Z1500 30)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s26387 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z966,(R Z5188 u86 86),Z966,Z966⟩,⟨(R u68 Z1863 68),Z5802,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u124 Z2703 124),Z7103,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u1 Z176 1),Z4256,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1186,(R Z5375 u106 106),Z1186,Z1186⟩,⟨Z2042,Z6094,Z2042,Z2042⟩,⟨Z2891,Z7405,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z431 65),(R Z4558 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,Z5527,Z1391,Z1391⟩,⟨Z2253,Z6422,Z2253,Z2253⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7683,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5072 u86 86),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5692,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2454,Z6824,Z2454,Z2454⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3877,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),Z5250,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1919,Z5833,Z1919,Z1919⟩,⟨(R u117 Z2744 117),Z7165,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4314,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1248 57),Z5401,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2067,Z6174,Z2067,Z2067⟩,⟨(R u121 Z2934 121),Z7455,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4602,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1484,Z5551,Z1484,Z1484⟩,⟨Z2330,Z6506,Z2330,Z2330⟩,⟨(R u128 Z3244 128),Z7789,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z5103 u86 86),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨Z1738,Z5727,Z1738,Z1738⟩,⟨Z2495,Z6909,Z2495,Z2495⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4142 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),Z5296,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1966,Z5871,Z1966,Z1966⟩,⟨(R u53 Z2763 53),Z7200,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4390,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u30 Z1305 30),Z5452,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u121 Z2121 121),Z6262,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2956 57),Z7501,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4652,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u30 Z1518 30),Z5575,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2362,Z6634,Z2362,Z2362⟩,Z3341⟩,⟨⟨(R u1 Z814 1),(R Z5136 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1792,(R Z5755 u106 106),Z1792,Z1792⟩,⟨Z2582,Z6941,Z2582,Z2582⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4186 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1154,Z5334,Z1154,Z1154⟩,⟨(R u47 Z1992 47),Z6022,(R u47 Z1992 47),(R u47 Z1992 47)⟩,⟨(R u117 Z2833 117),Z7268,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4512,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1361,Z5486,Z1361,Z1361⟩,⟨(R u47 Z2196 47),Z6334,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7634,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u78 Z635 78),Z4692,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1592,Z5672,Z1592,Z1592⟩,⟨(R u47 Z2406 47),Z6748,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3412⟩,⟨⟨(R Z913 u86 86),(R Z5164 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1827 4),(R Z5778 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2665,Z7005,Z2665,Z2665⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3833,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z970,Z5208,Z970,Z970⟩,⟨(R u53 Z1874 53),Z5816,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u124 Z2710 124),Z7112,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4274 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1200 32),Z5382,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2053,Z6114,Z2053,Z2053⟩,⟨(R u128 Z2900 128),Z7423,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4566 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u32 Z1395 32),(R Z5532 u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2268 u60 60),Z6442,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7708,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z5078 u86 86) u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u65 Z1689 65),Z5707,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u47 Z2459 47),Z6857,(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),Z5261,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1935,Z5841,Z1935,Z1935⟩,⟨(R u117 Z2749 117),Z7179,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z277 u86 86),Z4338,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 Z1271 121),Z5407,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2072,Z6190,Z2072,Z2072⟩,⟨(R u121 Z2939 121),Z7463,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z546,Z4618,Z546,Z546⟩,⟨(R Z1496 u94 94),Z5557,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2345 u111 111),Z6526,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u128 Z3293 128),Z7810,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u15 Z722 15),(R Z5107 u86 86),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1750,Z5732,Z1750,Z1750⟩,⟨(R u128 Z2499 128),Z6915,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4150 u86 86) u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u30 Z1087 30),Z5309,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1970,Z5966,Z1970,Z1970⟩,⟨(R u117 Z2785 117),Z7230,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4406,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1329,Z5462,Z1329,Z1329⟩,⟨(R u121 Z2128 121),Z6278,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2977 121),Z7508,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4658,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1557 32),Z5580,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u78 Z2378 78),Z6666,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3355⟩,⟨⟨(R u65 Z845 65),(R Z5144 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1802,(R Z5761 u106 106),Z1802,Z1802⟩,⟨Z2602,Z6964,Z2602,Z2602⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4198,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1164,(R Z5353 u106 106),Z1164,Z1164⟩,⟨Z2009,Z6042,Z2009,Z2009⟩,⟨(R u117 Z2843 117),Z7295,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z384,Z4522,Z384,Z384⟩,⟨Z1369,Z5492,Z1369,Z1369⟩,⟨Z2219,Z6358,Z2219,Z2219⟩,⟨(R u121 Z3039 121),Z7641,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4714,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1601 u96 96),Z5678,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u47 (R u15 Z2410 15) 47),Z6760,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,Z3418⟩,⟨⟨Z917,(R Z5168 u86 86),Z917,Z917⟩,⟨(R u4 Z1834 4),(R Z5785 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2670,Z7048,Z2670,Z2670⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),Z5224,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),Z5821,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2728 53),Z7123,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4286,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1218,Z5389,Z1218,Z1218⟩,⟨Z2058,Z6134,Z2058,Z2058⟩,⟨(R u128 Z2905 128),Z7429,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z493,(R Z4584 u106 106),Z493,Z493⟩,⟨(R u124 Z1424 124),Z5537,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u124 Z2285 124),Z6466,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7728,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z5087 u86 86),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1700 65),(R Z5715 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2467,Z6889,Z2467,Z2467⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),(R Z5276 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1945,Z5846,Z1945,Z1945⟩,⟨(R u53 Z2755 53),Z7190,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z304,Z4366,Z304,Z304⟩,⟨(R u121 Z1279 121),Z5414,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2078,Z6214,Z2078,Z2078⟩,⟨(R u121 Z2944 121),Z7472,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4630,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5562,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2349,Z6582,Z2349,Z2349⟩,⟨(R u128 (R u124 Z3301 124) 128),Z7835,(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨(R u15 Z726 15),(R Z5113 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1763 u106 106),Z5737,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6923,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4164 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1099,Z5318,Z1099,Z1099⟩,⟨Z1974,Z5982,Z1974,Z1974⟩,⟨(R u53 Z2808 53),Z7234,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4474 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1337 u94 94),(R Z5472 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2149,Z6301,Z2149,Z2149⟩,⟨(R u57 Z3010 57),Z7567,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4668,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5654,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u78 Z2389 78),Z6717,(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3373⟩,⟨⟨Z864,(R (R Z5150 u86 86) u106 106),Z864,Z864⟩,⟨Z1813,(R Z5766 u106 106),Z1813,Z1813⟩,⟨Z2611,Z6976,Z2611,Z2611⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4218,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1176,Z5361,Z1176,Z1176⟩,⟨Z2026,Z6054,Z2026,Z2026⟩,⟨(R u117 Z2847 117),Z7303,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4534,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1377,Z5501,Z1377,Z1377⟩,⟨(R Z2236 u111 111),Z6378,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7661,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u78 Z685 78),Z4731,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 (R u30 Z1607 30) 32),Z5682,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨(R u47 (R u15 Z2414 15) 47),Z6787,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,Z3430⟩,⟨⟨Z941,(R Z5173 u86 86),Z941,Z941⟩,⟨(R u68 Z1848 68),Z5791,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2690 u60 60),Z7071,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),Z5230,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1911 117),Z5827,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2738 117),Z7140,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4298,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1233 u96 96),Z5396,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2062,Z6150,Z2062,Z2062⟩,⟨(R u57 Z2929 57),Z7438,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z517,Z4592,Z517,Z517⟩,⟨(R u124 Z1436 124),(R Z5544 u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u47 Z2299 47),Z6478,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R Z3179 u64 64),Z7776,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z5094 u86 86),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨Z1726,Z5721,Z1726,Z1726⟩,⟨Z2491,Z6904,Z2491,Z2491⟩,Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4126 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),Z5287,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1959,Z5855,Z1959,Z1959⟩,⟨(R u53 Z2759 53),Z7195,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z329 u79 79),Z4380,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u30 Z1294 30),Z5422,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2082,Z6238,Z2082,Z2082⟩,⟨(R u57 Z2952 57),Z7479,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4644,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u30 Z1509 30),Z5567,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2354,Z6610,Z2354,Z2354⟩,Z3321⟩,⟨⟨(R u32 Z777 32),(R Z5129 u86 86),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1787,Z5748,Z1787,Z1787⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6935,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4174 u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1137,Z5329,Z1137,Z1137⟩,⟨(R u47 Z1979 47),Z6002,(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u53 Z2818 53),Z7259,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4488,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1341,Z5479,Z1341,Z1341⟩,⟨Z2159,Z6318,Z2159,Z2159⟩,⟨(R u57 Z3014 57),Z7584,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4674,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1566,(R Z5664 u106 106),Z1566,Z1566⟩,⟨(R u47 Z2402 47),Z6733,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3380⟩,⟨⟨Z892,(R Z5158 u86 86),Z892,Z892⟩,⟨Z1817,(R Z5770 u106 106),Z1817,Z1817⟩,⟨Z2639,Z7001,Z2639,Z2639⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4246,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1180,Z5368,Z1180,Z1180⟩,⟨Z2030,Z6074,Z2030,Z2030⟩,⟨Z2878,Z7347,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z424 65),Z4550,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1386,Z5521,Z1386,Z1386⟩,⟨(R Z2240 u111 111),Z6402,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7673,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u78 Z693 78),(R Z5064 u86 86),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1612 32),Z5687,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u47 Z2418 47),Z6801,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3493⟩,⟨⟨Z956,(R Z5181 u86 86),Z956,Z956⟩,⟨(R u68 Z1857 68),Z5797,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2694 124),Z7078,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z967,(R Z5189 u86 86),Z967,Z967⟩,⟨(R u68 Z1864 68),Z5806,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z2706 124),Z7107,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u1 Z180 1),Z4266,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1191 32),(R Z5376 u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2044,Z6102,Z2044,Z2044⟩,⟨(R u128 Z2893 128),Z7407,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z436,(R Z4560 u106 106),Z436,Z436⟩,⟨Z1392,Z5528,Z1392,Z1392⟩,⟨Z2264,Z6426,Z2264,Z2264⟩,⟨(R u124 Z3098 124),Z7699,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5074 u86 86),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u32 Z1623 32),Z5697,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u47 Z2455 47),Z6825,(R u47 Z2455 47),(R u47 Z2455 47)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),Z5251,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,Z5834,Z1924,Z1924⟩,⟨(R u117 Z2745 117),Z7168,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z256 78),Z4322,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u121 Z1265 121),Z5402,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2068,Z6178,Z2068,Z2068⟩,⟨(R u121 Z2936 121),Z7456,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z543,Z4608,Z543,Z543⟩,⟨Z1485,Z5552,Z1485,Z1485⟩,⟨Z2339,Z6510,Z2339,Z2339⟩,⟨(R u128 Z3246 128),Z7803,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u15 Z719 15),(R Z5104 u86 86),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1739,Z5728,Z1739,Z1739⟩,⟨(R u128 Z2496 128),Z6911,(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4144 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1070 u86 86),Z5297,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1967,Z5954,Z1967,Z1967⟩,⟨(R u117 Z2780 117),Z7215,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4394,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1316,Z5455,Z1316,Z1316⟩,⟨(R u121 Z2123 121),Z6266,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7503,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z580 68),Z4654,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1553,Z5576,Z1553,Z1553⟩,⟨Z2365,Z6646,Z2365,Z2365⟩,Z3351⟩,⟨⟨(R u1 Z819 1),(R Z5137 u86 86),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1794,(R Z5756 u106 106),Z1794,Z1794⟩,⟨Z2585,Z6942,Z2585,Z2585⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4188 u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1160,Z5338,Z1160,Z1160⟩,⟨(R u47 Z1995 47),Z6030,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2834 117),Z7272,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4514 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1362,Z5488,Z1362,Z1362⟩,⟨Z2198,Z6342,Z2198,Z2198⟩,⟨(R u121 Z3036 121),Z7637,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z644,Z4702,Z644,Z644⟩,⟨Z1594,Z5673,Z1594,Z1594⟩,⟨(R u47 Z2407 47),Z6749,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3413⟩,⟨⟨Z914,(R Z5165 u86 86),Z914,Z914⟩,⟨(R u4 Z1828 4),(R Z5781 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2666,Z7038,Z2666,Z2666⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3835,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z973 4),Z5218,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),Z5817,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2715,Z7113,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z213 65),(R Z4276 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1202 32),Z5383,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2055,Z6118,Z2055,Z2055⟩,⟨(R u128 Z2902 128),Z7425,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4570 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 Z1400 32),Z5533,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u124 Z2274 124),Z6450,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7710,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z5080 u86 86),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u65 Z1692 65),(R Z5708 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u47 Z2461 47),Z6861,(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),Z5262,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1937,Z5842,Z1937,Z1937⟩,⟨(R u117 Z2751 117),Z7182,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z281,Z4350,Z281,Z281⟩,⟨(R u121 Z1274 121),Z5410,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2073,Z6202,Z2073,Z2073⟩,⟨(R u121 Z2940 121),Z7464,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4620,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1498 u94 94),Z5558,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2346,Z6570,Z2346,Z2346⟩,⟨(R u128 (R u124 Z3295 124) 128),Z7813,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z5108 u86 86),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R Z1760 u106 106),Z5733,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u128 Z2500 128),Z6917,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4154 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,Z5312,Z1088,Z1088⟩,⟨Z1971,Z5970,Z1971,Z1971⟩,⟨(R u117 Z2787 117),Z7231,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4414,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1330,(R Z5465 u106 106),Z1330,Z1330⟩,⟨(R Z2131 u106 106),Z6286,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2979 121),Z7533,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4659,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1558 32),Z5582,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2382,Z6674,Z2382,Z2382⟩,Z3357⟩,⟨⟨(R u65 Z849 65),(R Z5147 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,(R Z5762 u106 106),Z1803,Z1803⟩,⟨Z2607,Z6967,Z2607,Z2607⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4206,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1166,Z5355,Z1166,Z1166⟩,⟨Z2010,Z6046,Z2010,Z2010⟩,⟨(R u117 Z2844 117),Z7296,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z387,Z4524,Z387,Z387⟩,⟨Z1372,Z5494,Z1372,Z1372⟩,⟨Z2223,Z6366,Z2223,Z2223⟩,⟨(R u121 Z3040 121),Z7652,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4718,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5679,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u47 (R u15 Z2411 15) 47),Z6764,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,Z3420⟩,⟨⟨Z935,(R Z5170 u86 86),Z935,Z935⟩,⟨(R u4 Z1836 4),(R Z5788 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2673,Z7056,Z2673,Z2673⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),Z5226,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1905 117),Z5822,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2735 53),Z7124,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z225,Z4290,Z225,Z225⟩,⟨(R (R Z1229 u86 86) u96 96),Z5390,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2059,Z6138,Z2059,Z2059⟩,⟨Z2908,Z7430,Z2908,Z2908⟩⟩,⟨⟨(R u15 Z499 15),(R Z4586 u106 106),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u124 Z1429 124),Z5538,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u124 Z2287 124),Z6470,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7770,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z5088 u86 86),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u65 Z1703 65),(R Z5716 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2469,Z6897,Z2469,Z2469⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3971,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z5277,Z1023,Z1023⟩,⟨Z1949,Z5848,Z1949,Z1949⟩,⟨(R u53 Z2756 53),Z7191,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z317,Z4368,Z317,Z317⟩,⟨(R u121 Z1280 121),Z5417,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2079,Z6218,Z2079,Z2079⟩,⟨(R u121 Z2945 121),Z7474,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4641,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5564,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2350,Z6594,Z2350,Z2350⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7844,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨Z758,(R Z5114 u86 86),Z758,Z758⟩,⟨(R Z1764 u106 106),Z5738,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6928,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4166 u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1129,Z5322,Z1129,Z1129⟩,⟨Z1975,Z5986,Z1975,Z1975⟩,⟨(R u53 Z2809 53),Z7243,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4476 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1338,Z5473,Z1338,Z1338⟩,⟨Z2151,Z6302,Z2151,Z2151⟩,⟨(R u57 Z3011 57),Z7573,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z595,Z4669,Z595,Z595⟩,⟨(R u32 Z1562 32),Z5656,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u78 Z2390 78),Z6719,(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3375⟩,⟨⟨Z882,(R (R Z5155 u86 86) u106 106),Z882,Z882⟩,⟨Z1814,(R Z5767 u106 106),Z1814,Z1814⟩,⟨Z2623,Z6978,Z2623,Z2623⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4222,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1177,Z5362,Z1177,Z1177⟩,⟨(R Z2027 u111 111),Z6058,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2848 117),Z7305,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4536,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1378,Z5502,Z1378,Z1378⟩,⟨(R Z2237 u111 111),Z6382,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7662,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u78 Z687 78),Z4732,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5683,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u47 Z2415 47),Z6789,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3460⟩,⟨⟨Z950,(R Z5174 u86 86),Z950,Z950⟩,⟨(R u68 Z1851 68),Z5792,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2691 u60 60),Z7074,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),Z5233,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),Z5828,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2740 117),Z7141,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4306,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5397,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2064,Z6154,Z2064,Z2064⟩,⟨(R u121 Z2930 121),Z7440,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z529,Z4594,Z529,Z529⟩,⟨(R Z1441 u96 96),(R Z5546 u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2320,Z6486,Z2320,Z2320⟩,⟨(R Z3209 u94 94),Z7782,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z5095 u86 86),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨Z1729,Z5723,Z1729,Z1729⟩,⟨(R u128 Z2492 128),Z6905,(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4128 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),Z5288,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1961,Z5856,Z1961,Z1961⟩,⟨(R u53 Z2760 53),Z7196,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4382 u106 106),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u30 Z1299 30),Z5429,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2083,Z6242,Z2083,Z2083⟩,⟨(R u57 Z2953 57),Z7481,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4646,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5568,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2356,Z6614,Z2356,Z2356⟩,Z3331⟩,⟨⟨(R u78 Z797 78),(R Z5130 u86 86),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1788,Z5752,Z1788,Z1788⟩,⟨Z2560,Z6937,Z2560,Z2560⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4175 u86 86),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1146,(R Z5330 u106 106),Z1146,Z1146⟩,⟨(R u47 Z1982 47),Z6006,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u53 Z2819 53),Z7260,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4506,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1349,Z5481,Z1349,Z1349⟩,⟨Z2161,Z6322,Z2161,Z2161⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7586,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u78 Z632 78),Z4676,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1568,(R Z5665 u106 106),Z1568,Z1568⟩,⟨(R u47 Z2403 47),Z6736,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3382⟩,⟨⟨Z899,(R Z5159 u86 86),Z899,Z899⟩,⟨Z1818,(R Z5772 u106 106),Z1818,Z1818⟩,⟨Z2649,Z7002,Z2649,Z2649⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4250,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1181,Z5369,Z1181,Z1181⟩,⟨Z2032,Z6078,Z2032,Z2032⟩,⟨(R Z2880 u64 64),Z7366,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4552,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,Z5523,Z1388,Z1388⟩,⟨(R Z2241 u111 111),Z6406,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3092 124),Z7674,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z696 78),(R Z5065 u86 86),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1614 32),Z5688,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u47 (R u15 Z2419 15) 47),Z6820,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,Z3495⟩,⟨⟨Z958,(R Z5182 u86 86),Z958,Z958⟩,⟨(R u68 Z1859 68),Z5798,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 Z2697 124),Z7080,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3829,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z968,(R Z5192 u86 86),Z968,Z968⟩,⟨Z1865,Z5812,Z1865,Z1865⟩,⟨(R u124 Z2707 124),Z7109,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u65 Z202 65),Z4270,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1197 32),(R Z5380 u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2046,Z6106,Z2046,Z2046⟩,⟨Z2897,Z7417,Z2897,Z2897⟩⟩,⟨⟨Z440,(R Z4562 u106 106),Z440,Z440⟩,⟨Z1393,Z5530,Z1393,Z1393⟩,⟨(R Z2266 u60 60),Z6430,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3102 124),Z7706,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5076 u86 86),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5701,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u47 Z2456 47),Z6850,(R u47 Z2456 47),(R u47 Z2456 47)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),Z5256,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1926,Z5837,Z1926,Z1926⟩,⟨(R u117 Z2747 117),Z7173,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4326,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1268 121),Z5403,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2070,Z6182,Z2070,Z2070⟩,⟨(R u121 Z2937 121),Z7457,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4614,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1487,Z5554,Z1487,Z1487⟩,⟨(R Z2342 u111 111),Z6514,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R Z3263 u111 111),Z7804,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R (R Z5105 u86 86) u106 106),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨Z1741,Z5730,Z1741,Z1741⟩,⟨(R u128 Z2497 128),Z6912,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3619⟩⟩,⟨⟨⟨Z88,(R Z4146 u86 86),Z88,Z88⟩,⟨Z1082,Z5302,Z1082,Z1082⟩,⟨Z1968,Z5958,Z1968,Z1968⟩,⟨(R u117 Z2782 117),Z7227,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4396,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1317,Z5456,Z1317,Z1317⟩,⟨(R u121 Z2125 121),Z6270,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7506,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4655,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1555 32),Z5577,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2376,Z6654,Z2376,Z2376⟩,Z3352⟩,⟨⟨(R u65 Z840 65),(R (R Z5138 u86 86) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1796,(R Z5757 u106 106),Z1796,Z1796⟩,⟨Z2598,Z6944,Z2598,Z2598⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4190,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1161,Z5339,Z1161,Z1161⟩,⟨Z2004,Z6034,Z2004,Z2004⟩,⟨(R u117 Z2835 117),Z7273,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4518,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1363,Z5489,Z1363,Z1363⟩,⟨(R u47 Z2207 47),Z6350,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z3037 121),Z7638,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z645,Z4706,Z645,Z645⟩,⟨Z1597,Z5675,Z1597,Z1597⟩,⟨(R u47 (R u15 Z2408 15) 47),Z6752,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,Z3415⟩,⟨⟨(R Z915 u86 86),(R Z5166 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1831 4),(R Z5782 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2667,Z7041,Z2667,Z2667⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),Z5220,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),Z5818,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2724 53),Z7114,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4278,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1205,Z5385,Z1205,Z1205⟩,⟨Z2056,Z6122,Z2056,Z2056⟩,⟨(R u128 Z2903 128),Z7426,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4574 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1418 u60 60),Z5534,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2276 124),Z6458,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7719,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z5081 u86 86),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u65 Z1694 65),(R Z5710 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u47 Z2463 47),Z6884,(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),Z5263,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1939,Z5843,Z1939,Z1939⟩,⟨(R u117 Z2752 117),Z7184,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u15 Z289 15),Z4354,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u121 Z1276 121),Z5411,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2076,Z6206,Z2076,Z2076⟩,⟨(R u121 Z2942 121),Z7466,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4624,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1499,Z5559,Z1499,Z1499⟩,⟨(R Z2347 u111 111),Z6577,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7823,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R Z5109 u86 86),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨Z1761,Z5734,Z1761,Z1761⟩,⟨(R Z2502 u111 111),Z6920,(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4158 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u30 Z1090 30),Z5316,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1972,Z5974,Z1972,Z1972⟩,⟨(R Z2805 u86 86),Z7232,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u4 Z347 4),Z4416,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1335 u94 94),(R Z5468 u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2143,Z6294,Z2143,Z2143⟩,⟨(R u121 Z2981 121),Z7534,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4660,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5583,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R u78 Z2383 78),Z6682,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3359⟩,⟨⟨(R u65 Z851 65),(R (R Z5148 u86 86) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,(R Z5763 u106 106),Z1805,Z1805⟩,⟨Z2608,Z6973,Z2608,Z2608⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4210,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1169,Z5356,Z1169,Z1169⟩,⟨(R Z2024 u111 111),Z6050,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2845 117),Z7298,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4526,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,Z5497,Z1373,Z1373⟩,⟨Z2224,Z6370,Z2224,Z2224⟩,⟨(R u121 Z3041 121),Z7655,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4720,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5680,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u47 Z2412 47),Z6781,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3422⟩,⟨⟨Z938,(R Z5171 u86 86),Z938,Z938⟩,⟨(R u4 Z1837 4),Z5789,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2678,Z7068,Z2678,Z2678⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z984 4),Z5227,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),Z5824,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2736 53),Z7126,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z228,Z4292,Z228,Z228⟩,⟨(R (R Z1230 u86 86) u96 96),Z5392,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2060,Z6142,Z2060,Z2060⟩,⟨(R u57 Z2914 57),Z7432,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4588 u106 106),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R u124 Z1430 124),Z5540,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2290 u106 106),Z6474,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7771,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z5091 u86 86),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨Z1706,Z5717,Z1706,Z1706⟩,⟨Z2472,Z6901,Z2472,Z2472⟩,Z3574⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4122 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),Z5281,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1954,Z5849,Z1954,Z1954⟩,⟨(R u53 Z2757 53),Z7193,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z323,Z4374,Z323,Z323⟩,⟨Z1282,Z5419,Z1282,Z1282⟩,⟨Z2080,Z6226,Z2080,Z2080⟩,⟨Z2946,Z7475,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z560 4),Z4642,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u30 Z1505 30),Z5565,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2351,Z6602,Z2351,Z2351⟩,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5127 u86 86),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1765,Z5742,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6930,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4168 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1134,Z5326,Z1134,Z1134⟩,⟨Z1976,Z5994,Z1976,Z1976⟩,⟨(R u53 Z2810 53),Z7244,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4480,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1339 u94 94),Z5474,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2154,Z6306,Z2154,Z2154⟩,⟨(R u57 Z3012 57),Z7574,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z599,Z4670,Z599,Z599⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5661,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u78 Z2394 78),Z6725,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3376⟩,⟨⟨Z885,(R (R Z5156 u86 86) u106 106),Z885,Z885⟩,⟨Z1815,(R Z5768 u106 106),Z1815,Z1815⟩,⟨Z2634,Z6986,Z2634,Z2634⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4234,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1178,Z5365,Z1178,Z1178⟩,⟨(R Z2028 u111 111),Z6066,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2859,Z7334,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z421 65),Z4546,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1379,Z5505,Z1379,Z1379⟩,⟨(R Z2238 u111 111),Z6386,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7663,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u78 Z689 78),(R Z5059 u86 86),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5685,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u47 (R u15 Z2416 15) 47),Z6797,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,Z3489⟩,⟨⟨Z952,(R Z5176 u86 86),Z952,Z952⟩,⟨(R u68 Z1853 68),Z5794,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2692 u60 60),Z7076,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),Z5234,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1914 117),Z5830,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2741 117),Z7146,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z251,Z4310,Z251,Z251⟩,⟨Z1235,Z5398,Z1235,Z1235⟩,⟨Z2065,Z6162,Z2065,Z2065⟩,⟨(R u121 Z2932 121),Z7442,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z535,Z4596,Z535,Z535⟩,⟨Z1447,(R Z5549 u106 106),Z1447,Z1447⟩,⟨Z2326,Z6498,Z2326,Z2326⟩,⟨Z3211,Z7785,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z716 15),(R Z5100 u86 86),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1734,Z5724,Z1734,Z1734⟩,⟨Z2493,Z6906,Z2493,Z2493⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4130 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1065 117),Z5290,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1964,Z5862,Z1964,Z1964⟩,⟨(R u53 Z2761 53),Z7197,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4384 u106 106),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u30 Z1300 30),Z5430,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u57 Z2086 57),Z6246,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2954 57),Z7484,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4648,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5570,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2359,Z6622,Z2359,Z2359⟩,Z3337⟩,⟨⟨(R u78 Z799 78),(R Z5131 u86 86),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1789,(R Z5753 u106 106),Z1789,Z1789⟩,⟨Z2576,Z6938,Z2576,Z2576⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4182 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1151,Z5331,Z1151,Z1151⟩,⟨Z1984,Z6010,Z1984,Z1984⟩,⟨(R u53 Z2821 53),Z7261,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4508,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1355,Z5482,Z1355,Z1355⟩,⟨Z2189,Z6326,Z2189,Z2189⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7601,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z633 78),Z4686,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1571,(R Z5668 u106 106),Z1571,Z1571⟩,⟨(R u47 Z2404 47),Z6740,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3384⟩,⟨⟨Z905,(R Z5161 u86 86),Z905,Z905⟩,⟨(R u4 Z1822 4),(R Z5773 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2660,Z7003,Z2660,Z2660⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4252,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,Z5371,Z1182,Z1182⟩,⟨Z2033,Z6082,Z2033,Z2033⟩,⟨(R Z2881 u64 64),Z7399,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4554 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,Z5524,Z1389,Z1389⟩,⟨Z2242,Z6414,Z2242,Z2242⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7678,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5066 u86 86),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5689,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R u47 (R u15 Z2420 15) 47),Z6821,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,Z3498⟩,⟨⟨Z961,(R Z5183 u86 86),Z961,Z961⟩,⟨(R u68 Z1860 68),Z5800,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 Z2700 124),Z7083,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,Z5207,Z969,Z969⟩,⟨Z1871,Z5813,Z1871,Z1871⟩,⟨(R u124 Z2709 124),Z7110,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u65 Z206 65),Z4272,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1198,(R Z5381 u106 106),Z1198,Z1198⟩,⟨Z2052,Z6110,Z2052,Z2052⟩,⟨(R u128 Z2899 128),Z7419,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4564 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1394,Z5531,Z1394,Z1394⟩,⟨(R Z2267 u60 60),Z6434,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7707,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5077 u86 86),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u1 Z1663 1),Z5703,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u47 Z2458 47),Z6851,(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),Z5260,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1928,Z5839,Z1928,Z1928⟩,⟨(R u117 Z2748 117),Z7176,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4334,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1270 121),Z5406,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2071,Z6186,Z2071,Z2071⟩,⟨(R u121 Z2938 121),Z7462,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4616,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1495 u94 94),Z5555,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2344 u111 111),Z6518,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7806,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R Z5106 u86 86),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨Z1744,Z5731,Z1744,Z1744⟩,⟨Z2498,Z6913,Z2498,Z2498⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4148 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u30 Z1084 30),Z5308,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1969,Z5962,Z1969,Z1969⟩,⟨(R u117 Z2784 117),Z7229,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4398,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1328,Z5457,Z1328,Z1328⟩,⟨(R u121 Z2126 121),Z6274,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7507,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z583 68),Z4657,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5579,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2377,Z6658,Z2377,Z2377⟩,Z3353⟩,⟨⟨(R u65 Z843 65),(R Z5141 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,(R Z5759 u106 106),Z1797,Z1797⟩,⟨Z2599,Z6947,Z2599,Z2599⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4194,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1163,Z5352,Z1163,Z1163⟩,⟨Z2007,Z6038,Z2007,Z2007⟩,⟨(R u117 Z2836 117),Z7278,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4520,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1364,Z5490,Z1364,Z1364⟩,⟨Z2217,Z6354,Z2217,Z2217⟩,⟨(R u121 Z3038 121),Z7639,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4708,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5676,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u47 Z2409 47),Z6758,(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3417⟩,⟨⟨(R Z916 u86 86),(R Z5167 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1833 4),(R Z5784 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2669,Z7042,Z2669,Z2669⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3840,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),Z5221,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1900 117),Z5819,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2725 53),Z7120,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4282,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1215,Z5388,Z1215,Z1215⟩,⟨Z2057,Z6126,Z2057,Z2057⟩,⟨Z2904,Z7428,Z2904,Z2904⟩⟩,⟨⟨(R Z490 u106 106),(R Z4582 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1423,Z5535,Z1423,Z1423⟩,⟨(R u124 Z2278 124),Z6462,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7723,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z5086 u86 86),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u65 Z1698 65),(R Z5712 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2465,Z6886,Z2465,Z2465⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),Z5264,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1942,Z5845,Z1942,Z1942⟩,⟨(R u53 Z2754 53),Z7186,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z301 15),Z4362,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 Z1277 121),Z5413,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2077,Z6210,Z2077,Z2077⟩,⟨(R u121 Z2943 121),Z7468,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4626,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5561,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2348,Z6578,Z2348,Z2348⟩,⟨(R u128 Z3298 128),Z7833,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R Z5111 u86 86),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R Z1762 u106 106),Z5736,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6921,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4162 u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u30 Z1093 30),(R Z5317 u106 106),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1973,Z5978,Z1973,Z1973⟩,⟨(R u53 Z2807 53),Z7233,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4418,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1336 u94 94),(R Z5471 u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2147,Z6298,Z2147,Z2147⟩,⟨Z2999,Z7540,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z590 68),Z4666,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1560 32),Z5586,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u78 Z2384 78),Z6694,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3372⟩,⟨⟨Z859,(R (R Z5149 u86 86) u106 106),Z859,Z859⟩,⟨Z1808,(R Z5764 u106 106),Z1808,Z1808⟩,⟨Z2610,Z6975,Z2610,Z2610⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4214 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1172,Z5359,Z1172,Z1172⟩,⟨(R Z2025 u111 111),Z6053,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2846 117),Z7301,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4528,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,Z5498,Z1375,Z1375⟩,⟨Z2230,Z6374,Z2230,Z2230⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7656,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u78 Z683 78),Z4730,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5681,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u47 Z2413 47),Z6785,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3424⟩,⟨⟨Z940,(R Z5172 u86 86),Z940,Z940⟩,⟨(R u4 Z1838 4),Z5790,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2679,Z7070,Z2679,Z2679⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z986 4),Z5228,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1909 117),Z5826,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2737 117),Z7137,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z244,Z4296,Z244,Z244⟩,⟨(R (R Z1232 u86 86) u96 96),Z5395,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2061,Z6146,Z2061,Z2061⟩,⟨(R u57 Z2922 57),Z7435,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4590,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u124 Z1435 124),(R Z5543 u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2295,Z6477,Z2295,Z2295⟩,⟨Z3158,Z7772,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z713 15),(R Z5093 u86 86),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1712,Z5718,Z1712,Z1712⟩,⟨(R Z2480 u64 64),Z6902,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4124 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),Z5285,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1957,Z5852,Z1957,Z1957⟩,⟨(R u53 Z2758 53),Z7194,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4378,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1288,Z5420,Z1288,Z1288⟩,⟨Z2081,Z6234,Z2081,Z2081⟩,⟨(R u57 Z2951 57),Z7477,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4643,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u30 Z1507 30),Z5566,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2353,Z6606,Z2353,Z2353⟩,(R u128 (R Z3314 u96 96) 128)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5128 u86 86) u106 106),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1782,Z5746,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6934,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4170 u86 86),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1135,Z5328,Z1135,Z1135⟩,⟨Z1977,Z5998,Z1977,Z1977⟩,⟨(R u53 Z2817 53),Z7257,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4482,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1340 u94 94),Z5476,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2157,Z6314,Z2157,Z2157⟩,⟨(R u57 Z3013 57),Z7576,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4672,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u15 Z1565 15),(R Z5663 u106 106),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2395 u106 106),Z6727,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3378⟩,⟨⟨Z888,(R Z5157 u86 86),Z888,Z888⟩,⟨Z1816,(R Z5769 u106 106),Z1816,Z1816⟩,⟨Z2635,Z6988,Z2635,Z2635⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4238,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1179,Z5366,Z1179,Z1179⟩,⟨(R Z2029 u111 111),Z6070,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2865,Z7339,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z422 65),Z4548,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,Z5508,Z1384,Z1384⟩,⟨Z2239,Z6394,Z2239,Z2239⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7667,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u78 Z691 78),(R Z5061 u86 86),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1611 32),Z5686,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u47 (R u15 Z2417 15) 47),Z6800,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,Z3491⟩,⟨⟨Z954,(R Z5177 u86 86),Z954,Z954⟩,⟨(R u68 Z1854 68),Z5795,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2693,Z7077,Z2693,Z2693⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),Z5247,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1917 117),Z5831,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2742 117),Z7150,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z253 u14 14),Z4312,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u57 Z1239 57),Z5399,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2066,Z6170,Z2066,Z2066⟩,⟨(R u121 Z2933 121),Z7453,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4600,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u30 Z1450 30),(R Z5550 u106 106),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2328,Z6502,Z2328,Z2328⟩,⟨(R Z3233 u64 64),Z7787,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z717 15),(R Z5101 u86 86),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1735,Z5725,Z1735,Z1735⟩,⟨(R u128 Z2494 128),Z6908,(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3587⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4134 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),Z5294,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1965,Z5868,Z1965,Z1965⟩,⟨(R u53 Z2762 53),Z7198,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z334,Z4386,Z334,Z334⟩,⟨Z1302,Z5446,Z1302,Z1302⟩,⟨(R u57 Z2089 57),Z6258,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2955 57),Z7499,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4651,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z5571,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2360,Z6630,Z2360,Z2360⟩,Z3339⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5134 u86 86),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1790,(R Z5754 u106 106),Z1790,Z1790⟩,⟨Z2581,Z6940,Z2581,Z2581⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4184 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1153,Z5333,Z1153,Z1153⟩,⟨(R u47 Z1986 47),Z6014,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2822 53),Z7263,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4510,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1358,Z5483,Z1358,Z1358⟩,⟨(R u47 Z2194 47),Z6330,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7608,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u78 Z634 78),Z4690,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1590,(R Z5670 u106 106),Z1590,Z1590⟩,⟨(R u47 (R u15 Z2405 15) 47),Z6742,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,Z3385⟩,⟨⟨(R Z911 u86 86),(R Z5163 u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1825 4),(R Z5777 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2661,Z7004,Z2661,Z2661⟩,Z3775⟩⟩,⟨⟨⟨Z175,Z4254,Z175,Z175⟩,⟨(R u32 Z1184 32),(R Z5374 u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2038,Z6086,Z2038,Z2038⟩,⟨(R Z2883 u64 64),Z7400,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4556 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,Z5525,Z1390,Z1390⟩,⟨Z2243,Z6418,Z2243,Z2243⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7680,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u78 Z700 78),(R Z5071 u86 86),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5691,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨(R u47 (R u15 Z2421 15) 47),Z6823,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,Z3500⟩,⟨⟨Z964,(R Z5186 u86 86),Z964,Z964⟩,⟨(R u68 Z1862 68),Z5801,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u124 Z2701 124),Z7087,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26387 ok26387)
