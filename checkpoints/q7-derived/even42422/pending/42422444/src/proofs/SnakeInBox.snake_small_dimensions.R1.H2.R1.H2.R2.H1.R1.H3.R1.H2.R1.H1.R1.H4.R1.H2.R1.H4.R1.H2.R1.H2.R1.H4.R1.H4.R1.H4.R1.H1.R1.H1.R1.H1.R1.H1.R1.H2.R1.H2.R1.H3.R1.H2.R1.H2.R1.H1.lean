import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s37623 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94563771711499) (lf 57349) (lf 57349)) (node (lf 12550774955) (lf 981890277923356724) (lf 12550774955) (lf 12550774955)) (node (lf 128656552321218) (lf 134701986775060) (lf 128656552321218) (lf 128656552321218)) (node (lf 2056419) (lf 7010456384819777716246) (lf 2056419) (lf 2056419))) (node (node (lf 95118293049477) (lf 1026906483658752028) (lf 95118293049477) (lf 95118293049477)) (node (lf 29140480991253) (lf 8486421108292781178934) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641372183) (lf 1130534359494672422) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 792724804888477732) (lf 3252619) (lf 3252619))) (node (node (lf 12416458901) (lf 12214255656) (lf 12416458901) (lf 12416458901)) (node (lf 106115691405495) (lf 12885606464) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332287299617) (lf 134705745428568) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375405) (lf 882809992380973118) (lf 3375405) (lf 3375405))) (node (node (lf 6375858207) (lf 7084387488397454164012) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 136354743648356) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 7969660049559096819724) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391845) (lf 1071984267414585406) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335443) (lf 864793387331960843) (lf 1335443) (lf 1335443)) (node (lf 1351104630041640972) (lf 14630469684) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323595) (lf 1103490770423824406) (lf 130306155323595) (lf 130306155323595)) (node (lf 974903) (lf 855785094336987158) (lf 974903) (lf 974903))) (node (node (lf 2214731789) (lf 8633913981795782049820) (lf 2214731789) (lf 2214731789)) (node (lf 135802505322647) (lf 8486484158687564480566) (lf 135802505322647) (lf 135802505322647)) (node (lf 136354476007624) (lf 138001864065092) (lf 136354476007624) (lf 136354476007624)) (node (lf 3178765) (lf 972878685588357156) (lf 3178765) (lf 3178765))) (node (node (lf 32437673631771) (lf 1116998268757737512) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557171377) (lf 8634112159970596012096) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913040483) (lf 7453250292487068925960) (lf 6913040483) (lf 6913040483)) (node (lf 3473723) (lf 127556906254410) (lf 3473723) (lf 3473723))) (node (node (lf 11208532131) (lf 7527172396562072010796) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 8486529214475047567450) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 6272631652368769122316) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457393) (lf 7969930297422576746566) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10000343173) (lf 15435874315) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 1053965465221333044) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 1130514567479771162) (lf 7449747535) (lf 7449747535)) (node (lf 136904835801273) (lf 7010483408616565243930) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10403111059) (lf 126454307012636) (lf 10403111059) (lf 10403111059)) (node (lf 32439015923739) (lf 7527172404258653405242) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126021967331803290) (lf 138001461477438) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162391) (lf 972874287676063782) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236565) (lf 123151745466408) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 8634112164368642523208) (lf 5033746499) (lf 5033746499)) (node (lf 195719848542244) (lf 1071957875511640072) (lf 195719848542244) (lf 195719848542244)) (node (lf 3211591) (lf 891820490707484740) (lf 3211591) (lf 3211591))) (node (node (lf 55528894341157) (lf 1116987273641639980) (lf 55528894341157) (lf 55528894341157)) (node (lf 128107132035271) (lf 138000521560072) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726061) (lf 127555697999884) (lf 15906726061) (lf 15906726061)) (lf 3416479))) (node (node (node (lf 9740061023700435124228) (lf 1116978477548240924) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1958079) (lf 7527136373262611120182) (lf 1958079) (lf 1958079)) (node (lf 123159329734856) (lf 134701986906148) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007229) (lf 7453250305681208459296) (lf 2007229) (lf 2007229))) (node (node (lf 10256777044238822162438) (lf 1053936877918584872) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12685107373) (lf 8265123232001670463546) (lf 12685107373) (lf 12685107373)) (node (lf 105784551419033653416149022) (lf 134705745264708) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309861) (lf 855785095679164458) (lf 3309861) (lf 3309861))) (node (node (lf 103914654638221) (lf 11543150636) (lf 103914654638221) (lf 103914654638221)) (node (lf 11953940559313576148996) (lf 15033172054) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61029808365639) (lf 1044953869933281288) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342673) (lf 1071971072872398928) (lf 3342673) (lf 3342673))) (node (node (lf 10847144912192639614982) (lf 100061329932340) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7969930299079227113608) (lf 1130488178260787212) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 24696963152) (lf 891809493175287828) (lf 24696963152) (lf 24696963152)) (lf 1008892084880637963)))) (node (node (node (node (lf 548869) (lf 1053936877918584843) (lf 548869) (lf 548869)) (node (lf 129205167038635) (lf 1053947873035026484) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 134705744871444) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 792723704437309462) (lf 1859763) (lf 1859763))) (node (node (lf 94568470126724) (lf 6863008536317934354460) (lf 94568470126724) (lf 94568470126724)) (node (lf 169328347742228) (lf 119858981978166) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332287348809) (lf 1130507971483648042) (lf 53332287348809) (lf 53332287348809)) (node (lf 3318163) (lf 101166882258980) (lf 3318163) (lf 3318163))) (node (node (lf 14564139157) (lf 1035927976698888232) (lf 14564139157) (lf 14564139157)) (node (lf 105565935583414) (lf 126456722931776) (lf 105565935583414) (lf 105565935583414)) (node (lf 141302345490641) (lf 138004683096174) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522861) (lf 127556100948030) (lf 3522861) (lf 3522861))) (node (node (lf 10625756967207516225564) (lf 8412553061706957799468) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 98531217785703672605851654) (lf 1008926169741606998) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835916005) (lf 6125012663782550487052) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408231) (lf 7674755369545411149892) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1089541) (lf 12885426187) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 15704342580) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 1130525562327777302) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712130791) (lf 127555698081814) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436088337) (lf 8486367050803601473564) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925142) (lf 8486529194683838267446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376087579) (lf 138002266718282) (lf 6376087579) (lf 6376087579)) (node (lf 3293453) (lf 7305793448880598712356) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897477251082) (lf 981896874993221672) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 141300197695649) (lf 8633995070778330677320) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181492323) (lf 855780695350951944) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 999917876343980120) (lf 3375425) (lf 3375425))) (node (node (lf 12013854883) (lf 8043699245025388494892) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852101) (lf 9150621008329054142554) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630361895557480490) (lf 828753600296828940) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391859) (lf 1071984267951456326) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074117765) (lf 126450683002891) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486540) (lf 1117021358502264884) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989319) (lf 1130496975696117792) (lf 6375989319) (lf 6375989319)) (node (lf 9187586568371679461560) (lf 7453250302382673575962) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14161240211) (lf 8634058096983858167836) (lf 14161240211) (lf 14161240211)) (node (lf 1414162721943142426) (lf 112162668904506) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 745501) (lf 134704134553680) (lf 745501) (lf 745501)) (node (lf 3293463) (lf 891813892429758502) (lf 3293463) (lf 3293463))) (node (node (lf 1946378253) (lf 1053962166686400552) (lf 1946378253) (lf 1946378253)) (node (lf 15235326147) (lf 125358016593996) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425541) (lf 7453367386077380771848) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342663) (lf 127556503666756) (lf 3342663) (lf 3342663))) (node (node (lf 125905692565637) (lf 8634058105779951190060) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147913) (lf 1130511267736879112) (lf 128106595147913) (lf 128106595147913)) (node (lf 1067481769849749676) (lf 1044953870201716748) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3441023))) (node (node (node (lf 9740205152083120300038) (lf 94568469331996) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1466419) (lf 8265006136212335362102) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1130514568150859812) (lf 1728595) (lf 1728595)) (node (lf 210014640652382) (lf 999895885037682720) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12215050386) (lf 105557411659816) (lf 12215050386) (lf 12215050386)) (node (lf 12684992669) (lf 9150566947541339553850) (lf 12684992669) (lf 12684992669)) (node (lf 1835231) (lf 1103503967784779846) (lf 1835231) (lf 1835231)) (node (lf 3260711) (lf 7969876238833885413418) (lf 3260711) (lf 3260711))) (node (node (lf 846764701413228684) (lf 1035922479140732972) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 125907571876035) (lf 16643981398) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208400242012120989734) (lf 5682263784414951669772) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3277145) (lf 1071978769453793374) (lf 3277145) (lf 3277145))) (node (node (lf 126456052375714) (lf 1035927976698888244) (lf 126456052375714) (lf 126456052375714)) (node (lf 1663051) (lf 134701986709516) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 1071953478270435348) (lf 974899) (lf 974899)) (lf 327691)))) (node (node (node (node (lf 548875) (lf 105557411659787) (lf 548875) (lf 548875)) (node (lf 129205167022243) (lf 981894675969933364) (lf 129205167022243) (lf 129205167022243)) (node (lf 5167996997) (lf 1130491477466808342) (lf 5167996997) (lf 5167996997)) (node (lf 2007269) (lf 101166882144278) (lf 2007269) (lf 2007269))) (node (node (lf 918828892453707908) (lf 8412535038512355262492) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11437512784544503578646) (lf 128655075131446) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1549291054346977352) (lf 1130525563669954602) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3547567) (lf 936845490522816548) (lf 3547567) (lf 3547567))) (node (node (lf 14564139145) (lf 981886979388424232) (lf 14564139145) (lf 14564139145)) (node (lf 175926223028256) (lf 1053947873035206720) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709622460577) (lf 7231799291609604079624) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473717) (lf 999906881227702340) (lf 3473717) (lf 3473717))) (node (node (lf 123708011454621) (lf 7379562415175108132908) (lf 123708011454621) (lf 123708011454621)) (node (lf 13423403202) (lf 1053965465221333078) (lf 13423403202) (lf 13423403202)) (node (lf 1117020816129425608) (lf 7231817308207136849932) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391851) (lf 1044949475913236548) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630585349) (lf 13422362635) (lf 4630585349) (lf 4630585349)) (node (lf 103915460059277) (lf 125351037157428) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062963875027697860) (lf 1130493676758532122) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2039929) (lf 8191210135125922136086) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 8633977032190565351452) (lf 3422724115) (lf 3422724115)) (node (lf 12953526455) (lf 105565599039546) (lf 12953526455) (lf 12953526455)) (node (lf 52232909840411) (lf 138003206242392) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 1044943976207532068) (lf 3244303) (lf 3244303))) (node (node (lf 120409073885339) (lf 1053954470104891432) (lf 120409073885339) (lf 120409073885339)) (node (lf 9445602264933595545760) (lf 125357748158536) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369789603) (lf 972874285662797832) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 130857454403694) (lf 3522881) (lf 3522881))) (node (node (lf 1351717) (lf 119858310889516) (lf 1351717) (lf 1351717)) (node (lf 12101460473106039095364) (lf 9150639026026098540640) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 129207851638955) (lf 101166882062348) (lf 129207851638955) (lf 129207851638955)) (node (lf 3375481) (lf 1071984269159415896) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221798021) (lf 774704900767809564) (lf 13221798021) (lf 13221798021)) (node (lf 1450151) (lf 837769592020877366) (lf 1450151) (lf 1450151)) (node (lf 5436465229) (lf 1130511269347491872) (lf 5436465229) (lf 5436465229)) (node (lf 2056379) (lf 891813891624452122) (lf 2056379) (lf 2056379))) (node (node (lf 1243008891726479364) (lf 819749693805658152) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015911211163) (lf 119859250413626) (lf 105015911211163) (lf 105015911211163)) (node (lf 1567305452923486236) (lf 138004682702958) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3244315) (lf 999900283486847014) (lf 3244315) (lf 3244315))) (node (node (lf 1946329101) (lf 1053965465221333032) (lf 1946329101) (lf 1946329101)) (node (lf 14161633475) (lf 1008918473160179788) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132901) (lf 8781532959386884407304) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195211) (lf 999907981276201030) (lf 3195211) (lf 3195211))) (node (node (lf 125355399856260) (lf 9150611975841031946284) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107668906181) (lf 1103500665089097736) (lf 128107668906181) (lf 128107668906181)) (node (lf 909415) (lf 828750302298767380) (lf 909415) (lf 909415)) (lf 774704900767711243))) (node (node (node (lf 221195) (lf 819740897712701468) (lf 221195) (lf 221195)) (node (lf 3557187603) (lf 9150449851752004452406) (lf 3557187603) (lf 3557187603)) (node (lf 6107586627) (lf 1130496976098770982) (lf 6107586627) (lf 6107586627)) (node (lf 17249018081) (lf 7305766425083811184672) (lf 17249018081) (lf 17249018081))) (node (node (lf 14563860629) (lf 119852807651368) (lf 14563860629) (lf 14563860629)) (node (lf 4362592315) (lf 8634112156672061128762) (lf 4362592315) (lf 4362592315)) (node (lf 6510338129) (lf 1130517869235929162) (lf 6510338129) (lf 6510338129)) (node (lf 3424553) (lf 1044949474168406058) (lf 3424553) (lf 3424553))) (node (node (lf 2214846487) (lf 7084369473998944649260) (lf 2214846487) (lf 2214846487)) (node (lf 125907571875973) (lf 128657491050586) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407277777095) (lf 6272559594774731063308) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178845) (lf 7674737351848366751806) (lf 3178845) (lf 3178845))) (node (node (lf 1333088032240467976) (lf 12482723892) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 99740291179273090748661770) (lf 1130514566540247052) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056437) (lf 7674701299961603538964) (lf 2056437) (lf 2056437)) (lf 136347495235595)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125351036878855) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351104630041640972) (lf 1008918473160097844) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388872717) (lf 134701986791446) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147479) (lf 936845489583292438) (lf 8121147479) (lf 8121147479))) (node (node (lf 253963) (lf 7527109337371195686940) (lf 253963) (lf 253963)) (node (lf 135802102669479) (lf 1053942375477067830) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930377) (lf 16845832368) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227913) (lf 855785095276511268) (lf 3227913) (lf 3227913))) (node (node (lf 972878684649324680) (lf 981890277923356712) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115691389089) (lf 8634058116775067467840) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214564909216) (lf 828753600028393480) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522871) (lf 972886382975057990) (lf 3522871) (lf 3522871))) (node (node (lf 2617548835) (lf 8412580083304722071596) (lf 2617548835) (lf 2617548835)) (node (lf 15436669122) (lf 1117021358502264918) (lf 15436669122) (lf 15436669122)) (node (lf 136355080093896) (lf 8781343810401557757964) (lf 136355080093896) (lf 136355080093896)) (node (lf 3285391) (lf 1071984267817238596) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 1053954470104891403) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577765) (lf 1035947767908483124) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027648652) (lf 134702523695130) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 25233924184) (lf 1044949472826228758) (lf 25233924184) (lf 25233924184))) (node (node (lf 10134659219) (lf 10469687324) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 8412580091001303466042) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 16846225584) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 1044953871812329508) (lf 3178773) (lf 3178773))) (node (node (lf 119859250954395) (lf 15301640232) (lf 119859250954395) (lf 119859250954395)) (node (lf 1597507) (lf 981894675970048072) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 891813890416492552) (lf 15772442819) (lf 15772442819)) (node (lf 3227973) (lf 972881985465417790) (lf 3227973) (lf 3227973))) (node (node (lf 29140078370853) (lf 128654404042796) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502125765) (lf 1130488177992351752) (lf 119310502125765) (lf 119310502125765)) (node (lf 9224435015574619766954) (lf 882806691430170636) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3473785))) (node (node (node (lf 319495) (lf 981870486713860124) (lf 319495) (lf 319495)) (node (lf 1564843) (lf 8486340043499488362550) (lf 1564843) (lf 1564843)) (node (lf 6510223433) (lf 1130525562998865952) (lf 6510223433) (lf 6510223433)) (node (lf 2105589) (lf 792723705108398112) (lf 2105589) (lf 2105589))) (node (node (lf 85771907383428) (lf 11543085096) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150619963546) (lf 128655343566906) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510338135) (lf 1130525565012131902) (lf 6510338135) (lf 6510338135)) (node (lf 3244321) (lf 7969876236634862157862) (lf 3244321) (lf 3244321))) (node (node (lf 86322065875085) (lf 819749693805723692) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530236715075) (lf 8486511192379956658252) (lf 55530236715075) (lf 55530236715075)) (node (lf 9003056068993060733092) (lf 7969903241739952013320) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178833) (lf 127556906319946) (lf 3178833) (lf 3178833))) (node (node (lf 30239321546787) (lf 864791188308672564) (lf 30239321546787) (lf 30239321546787)) (node (lf 119311039013001) (lf 138004279656456) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943847) (lf 828753600833699860) (lf 16040943847) (lf 16040943847)) (lf 864776894657298443))) (node (node (node (lf 42334217805837) (lf 918820090991247388) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 8265042165009354391606) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 138001058676774) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162371) (lf 1044939577892519968) (lf 3162371) (lf 3162371))) (node (node (lf 12416376969) (lf 136347495333928) (lf 12416376969) (lf 12416376969)) (node (lf 4228341815) (lf 8633977051981774651456) (lf 4228341815) (lf 4228341815)) (node (lf 53332689952801) (lf 1130525566220091472) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 114361558761552) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 8264961094718503436332) (lf 4228112411) (lf 4228112411)) (node (lf 8412634141899923931268) (lf 128657893703776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526599) (lf 7231790286609372577804) (lf 131407143526599) (lf 131407143526599)) (node (lf 3318163) (lf 8191291221909447508030) (lf 3318163) (lf 3318163))) (node (node (lf 58827831877675) (lf 1053944574500094004) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206375243971) (lf 1130534357749841932) (lf 129206375243971) (lf 129206375243971)) (node (lf 2056439) (lf 1044949472692011028) (lf 2056439) (lf 2056439)) (lf 864785690750451723))))) (node (node (node (node (node (lf 90117) (lf 981879282806915079) (lf 90117) (lf 90117)) (node (lf 15772000427) (lf 1008911876090232884) (lf 15772000427) (lf 15772000427)) (node (lf 128657491853515) (lf 138000521658388) (lf 128657491853515) (lf 128657491853515)) (node (lf 2056403) (lf 792721505414021142) (lf 2056403) (lf 2056403))) (node (node (lf 112710479093893) (lf 1035913683047710748) (lf 112710479093893) (lf 112710479093893)) (node (lf 169328347856932) (lf 8633995060882726027318) (lf 169328347856932) (lf 169328347856932)) (node (lf 103367511432038939215151174) (lf 134701986955306) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260675) (lf 828753601907441700) (lf 3260675) (lf 3260675))) (node (node (lf 14563942549) (lf 100061329932328) (lf 14563942549) (lf 14563942549)) (node (lf 12953575611) (lf 119859653066816) (lf 12953575611) (lf 12953575611)) (node (lf 123710025179345) (lf 134705745477726) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391789) (lf 891817191635730494) (lf 3391789) (lf 3391789))) (node (node (lf 1318945) (lf 7379535393577343860780) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 128658296356966) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076843046387410583718) (lf 8191020978444014092300) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424613) (lf 7674737355146901635140) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597587) (lf 12482723851) (lf 1597587) (lf 1597587)) (node (lf 164929764360204) (lf 15033172020) (lf 164929764360204) (lf 164929764360204)) (node (lf 114912724082829) (lf 1130514567211335702) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798679) (lf 891813891356016662) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957261) (lf 9150422815860589019164) (lf 5435957261) (lf 5435957261)) (node (lf 135801968320663) (lf 8634058111277509328950) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 134703463399494) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 127555698196516) (lf 3195149) (lf 3195149))) (node (node (lf 50031738724379) (lf 13422362664) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557105825) (lf 9150639008433912496192) (lf 106115557105825) (lf 106115557105825)) (node (lf 7181475939) (lf 7969759126551875895304) (lf 7181475939) (lf 7181475939)) (node (lf 3522875) (lf 972891880533196880) (lf 3522875) (lf 3522875))) (node (node (lf 11476967587) (lf 109962706092076) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852103) (lf 8634103167064992415834) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630363545429098570) (lf 792723703766220812) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3482023) (lf 8191291226307494019142) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 15704342539) (lf 11074084997) (lf 11074084997)) (node (lf 6936768500368374268044) (lf 1117015860944044084) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214727) (lf 1130525562596212762) (lf 5302214727) (lf 5302214727)) (node (lf 9445854497302812360920) (lf 1044923084815204378) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12013723795) (lf 128653330300956) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629418) (lf 109963645616186) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1126020317460381850) (lf 134703329247300) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211543) (lf 127555161341990) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236557) (lf 1008926169741606952) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 13690912844) (lf 13356277955) (lf 13356277955)) (node (lf 1603336999258325028) (lf 7231979435594699227144) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227975) (lf 909834889216999492) (lf 3227975) (lf 3227975))) (node (node (lf 55528894275589) (lf 8265123224305089069100) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912455614601) (lf 134702523547656) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676941) (lf 1071957875780075532) (lf 15906676941) (lf 15906676941)) (lf 3359103))) (node (node (node (lf 9740205138888510980100) (lf 774704901304713244) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1071961176731369638) (lf 105565330604086) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14027423944) (lf 138000521789476) (lf 14027423944) (lf 14027423944)) (node (lf 1941693) (lf 882802294725836832) (lf 1941693) (lf 1941693))) (node (node (lf 10256777044239291965446) (lf 1116987273641295912) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12685107357) (lf 8412697184591615311930) (lf 12685107357) (lf 12685107357)) (node (lf 15034212570) (lf 138004280148036) (lf 15034212570) (lf 15034212570)) (node (lf 3162407) (lf 936849888971980842) (lf 3162407) (lf 3162407))) (node (node (lf 103914386137229) (lf 94563771777068) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953940561512599404548) (lf 15301640278) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61029808136231) (lf 8781623031379431981064) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 127557845844056) (lf 3424599) (lf 3424599))) (node (node (lf 12282290339) (lf 981884780365135924) (lf 12282290339) (lf 12282290339)) (node (lf 8560262138234951729288) (lf 1130491476795719692) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 24696963152) (lf 936845489449074708) (lf 24696963152) (lf 24696963152)) (lf 1026906483658555403)))) (node (node (node (node (lf 155655) (lf 1116987273641295879) (lf 155655) (lf 155655)) (node (lf 12550758563) (lf 1116998268757737524) (lf 12550758563) (lf 12550758563)) (node (lf 44535388921925) (lf 138004279754772) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 1044925283570057238) (lf 1728691) (lf 1728691))) (node (node (lf 112160656171140) (lf 7084369465202851627036) (lf 112160656171140) (lf 112160656171140)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 1130512369530224682) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326211) (lf 882802294994272292) (lf 3326211) (lf 3326211))) (node (node (lf 12416458889) (lf 1053942375476805672) (lf 12416458889) (lf 12416458889)) (node (lf 1581121) (lf 128655746220096) (lf 1581121) (lf 1581121)) (node (lf 123710025113761) (lf 5460866824533992112136) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375413) (lf 891820490170613828) (lf 3375413) (lf 3375413))) (node (node (lf 10625756967207516209168) (lf 8486340038001930223660) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 98531217821735768226848774) (lf 1026940568519524438) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608659657) (lf 6272586616372495335436) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424615) (lf 7969903274725300846660) (lf 3424615) (lf 3424615)))) (node (node (node (lf 872488965) (lf 1053947873035026443) (lf 872488965) (lf 872488965)) (node (lf 130304007577771) (lf 16643981364) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 134705744887830) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130743) (lf 1071957876451164182) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 8633941003393546321948) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 8634103147273783115830) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6107521051) (lf 134704134488144) (lf 6107521051) (lf 6107521051)) (node (lf 3326221) (lf 7969876235535350530084) (lf 3326221) (lf 3326221))) (node (node (lf 85232590957989897410068490) (lf 1008918473160097832) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197630113) (lf 13422477384) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504023779) (lf 882802293115224072) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 127557845778520) (lf 3408193) (lf 3408193))) (node (node (lf 12013887651) (lf 8265060173910305767468) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 9150639022727563657306) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407546245323) (lf 7305676342096147333132) (lf 131407546245323) (lf 131407546245323)) (node (lf 3424627) (lf 8191291228506517274698) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221601413) (lf 1053962166686400519) (lf 13221601413) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 7379535399074901999670) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731143) (lf 134701986873376) (lf 7449731143) (lf 7449731143)) (node (lf 9445854496202495295672) (lf 8781415875692177211418) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 7748434236364146507923) (lf 8634103132980131954716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559963) (lf 8043699252721969889338) (lf 105016045559963) (lf 105016045559963)) (node (lf 794701) (lf 138002669437008) (lf 794701) (lf 794701)) (node (lf 3326231) (lf 909828290939273254) (lf 3326231) (lf 3326231))) (node (node (lf 18143888187405) (lf 1117012562409111592) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 126457528238156) (lf 13624729795) (lf 13624729795)) (node (lf 128108474425509) (lf 7674728314962298044424) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424585) (lf 1071964475802632260) (lf 3424585) (lf 3424585))) (node (node (lf 94569074278532) (lf 9150566939844758159404) (lf 94569074278532) (lf 94569074278532)) (node (lf 119311039013061) (lf 1130512367248523272) (lf 119311039013061) (lf 119311039013061)) (node (lf 1957999) (lf 792716007721582612) (lf 1957999) (lf 1957999)) (lf 3473791))) (node (node (node (lf 13490004101) (lf 8412490002516081475612) (lf 13490004101) (lf 13490004101)) (node (lf 3691421747) (lf 8412580088802280210486) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 1103500666968145956) (lf 6107619411) (lf 6107619411)) (node (lf 210014640652350) (lf 1071953479075741728) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10805764245) (lf 109955995041832) (lf 10805764245) (lf 10805764245)) (node (lf 864795044787617948) (lf 9150593969139103825978) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1827034) (lf 1130525565549002822) (lf 1827034) (lf 1827034)) (node (lf 3309863) (lf 1044942877098541098) (lf 3309863) (lf 3309863))) (node (node (lf 846763051944411276) (lf 1053936877918650412) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125907840311491) (lf 123159932829786) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777123) (lf 5903624713299868942348) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293529) (lf 130857454469230) (lf 3293529) (lf 3293529))) (node (node (lf 22542605918217) (lf 1053942375476805684) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979623499) (lf 138000521592844) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 855785094202769428) (lf 811059) (lf 811059)) (lf 125351036780551)))) (node (node (node (node (lf 286739) (lf 112155286732811) (lf 286739) (lf 286739)) (node (lf 1053944578930204834) (lf 1035937872303685684) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 42336231399437) (lf 1103472078725873686) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 855780696290476054) (lf 2023543) (lf 2023543))) (node (node (lf 139275) (lf 8486322014807327686684) (lf 139275) (lf 139275)) (node (lf 11437512780695877238806) (lf 136351656640566) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1549304248486510664) (lf 138004279935018) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3383707) (lf 972874287541846052) (lf 3383707) (lf 3383707))) (node (node (lf 828750302433935496) (lf 1008908577555300392) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 21475368992) (lf 8265123235300205346880) (lf 21475368992) (lf 21475368992)) (node (lf 141302345375905) (lf 792723703497785352) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522869) (lf 127556503601220) (lf 3522869) (lf 3522869))) (node (node (lf 15101075617) (lf 105564659515436) (lf 15101075617) (lf 15101075617)) (node (lf 126457260597442) (lf 1117015860944044118) (lf 126457260597442) (lf 126457260597442)) (node (lf 136355080093924) (lf 7305604284502109274124) (lf 136355080093924) (lf 136355080093924)) (node (lf 3441003) (lf 8781587035567761784900) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409392645) (lf 981894675969933323) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125901) (lf 128649974693940) (lf 130303739125901) (lf 130303739125901)) (node (lf 936861435992506508) (lf 1130494776270176282) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 206716307161176) (lf 1044939577221431318) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5570207763) (lf 9150485866255372320796) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184567) (lf 864793388808405050) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765570287405265141786) (lf 134705074012254) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260687) (lf 8781541981979301953572) (lf 3260687) (lf 3260687))) (node (node (lf 120409073868947) (lf 704552) (lf 120409073868947) (lf 120409073868947)) (node (lf 9445602264933595480224) (lf 126457259802696) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15772475619) (lf 127555161096200) (lf 15772475619) (lf 15772475619)) (node (lf 3547567) (lf 882809992917844030) (lf 3547567) (lf 3547567))) (node (node (lf 29139809902627) (lf 123156845821996) (lf 29139809902627) (lf 29139809902627)) (node (lf 12101460469257547055112) (lf 8634112179761805312100) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9224444023324234498250) (lf 891809492638416908) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3408249))) (node (node (node (lf 7231862348606289805445) (lf 85765396955164) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1564849) (lf 8043618185729653817398) (lf 1564849) (lf 1564849)) (node (lf 5436448841) (lf 1130512368859136032) (lf 5436448841) (lf 5436448841)) (node (lf 2105595) (lf 936849887898239002) (lf 2105595) (lf 2105595))) (node (node (lf 1243022085866012676) (lf 837764092583575592) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 102816351084699) (lf 123157785346106) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 1130512370872401982) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 127555698212902) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397525) (lf 1035953265466703912) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235375299) (lf 8412697194487219961932) (lf 15235375299) (lf 15235375299)) (node (lf 128108474179749) (lf 7674737322161552801800) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244363) (lf 127556637884486) (lf 3244363) (lf 3244363))) (node (node (lf 1026915284114751620) (lf 8634112148975479734316) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502109321) (lf 1130522262853320712) (lf 119310502109321) (lf 119310502109321)) (node (lf 909391) (lf 1044923084412551188) (lf 909391) (lf 909391)) (lf 85765396856843))) (node (node (node (lf 352267) (lf 837755296490618908) (lf 352267) (lf 352267)) (node (lf 3959873587) (lf 109963377180726) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 134701986922534) (lf 14698569923) (lf 14698569923)) (node (lf 17249018049) (lf 7674701306558673305632) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805764233) (lf 123151745187880) (lf 10805764233) (lf 10805764233)) (node (lf 4362592311) (lf 9150639005135377612858) (lf 4362592311) (lf 4362592311)) (node (lf 6510338081) (lf 1130525565817438282) (lf 6510338081) (lf 6510338081)) (node (lf 3457321) (lf 104465954111550) (lf 3457321) (lf 3457321))) (node (node (lf 4228128799) (lf 7379517379178834346028) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311429) (lf 136354072559706) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777063) (lf 792714907673067532) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162463) (lf 7969885257028256448574) (lf 3162463) (lf 3162463))) (node (node (lf 162730472685576) (lf 981886979388424244) (lf 162730472685576) (lf 162730472685576)) (node (lf 99740291233317385855918090) (lf 1103500665357533196) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007267) (lf 8781505944386189901844) (lf 2007267) (lf 2007267)) (lf 94561490010123)))) (node (node (node (node (lf 1204357) (lf 125351036878859) (lf 1204357) (lf 1204357)) (node (lf 164929764409380) (lf 1026932871938015284) (lf 164929764409380) (lf 164929764409380)) (node (lf 5436448781) (lf 138000521674774) (lf 5436448781) (lf 5436448781)) (node (lf 8121147447) (lf 972874286602321942) (lf 8121147447) (lf 8121147447))) (node (node (lf 647199) (lf 102265050841116) (lf 647199) (lf 647199)) (node (lf 105015642841239) (lf 1116992771199778870) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272265) (lf 134702926528574) (lf 15101272265) (lf 15101272265)) (node (lf 3260681) (lf 882806693040783396) (lf 3260681) (lf 3260681))) (node (node (lf 972878685320429704) (lf 1026926274868150312) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 141300197744825) (lf 9150566950839874437184) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564843680) (lf 7231871349203642138632) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3359035) (lf 999907980739330118) (lf 3359035) (lf 3359035))) (node (node (lf 2885984291) (lf 8486367059599694495788) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 8412724223781565628506) (lf 1646665) (lf 1646665)) (node (lf 136355080077512) (lf 828750301761896460) (lf 136355080077512) (lf 136355080077512)) (node (lf 3375473) (lf 7674755370644922777670) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630683653) (lf 704523) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511117) (lf 1053962166686400564) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465227) (lf 138001058578458) (lf 5436465227) (lf 5436465227)) (node (lf 141303956299993) (lf 1071984264730230806) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10403094675) (lf 119857237147676) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 8486367067296275890234) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 134706147754094) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 1071984265669754916) (lf 3195157) (lf 3195157))) (node (node (lf 981886983818403986) (lf 15435874344) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4765294659) (lf 1008916274136924232) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 936849886690279432) (lf 15772442787) (lf 15772442787)) (node (lf 3260741) (lf 999903583229689918) (lf 3260741) (lf 3260741))) (node (node (lf 55528357437477) (lf 136350985551916) (lf 55528357437477) (lf 55528357437477)) (node (lf 128106595147973) (lf 1130494775062216712) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444022773874507946) (lf 909828289194442764) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3539321))) (node (node (node (lf 581639) (lf 1026906483658653724) (lf 581639) (lf 581639)) (node (lf 1958059) (lf 8633913996089433210934) (lf 1958059) (lf 1958059)) (node (lf 101553310987325458780586000) (lf 134705744969760) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105581) (lf 1044925284241145888) (lf 2105581) (lf 2105581))) (node (node (lf 1237015) (lf 981879282806915112) (lf 1237015) (lf 1237015)) (node (lf 9224218816401005428890) (lf 136351925076026) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376087639) (lf 138004280098878) (lf 6376087639) (lf 6376087639)) (node (lf 3277089) (lf 101166882308138) (lf 3277089) (lf 3277089))) (node (node (lf 103914386186389) (lf 837764092583641132) (lf 103914386186389) (lf 103914386186389)) (node (lf 55530505183301) (lf 9150593979034708475980) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 1044946173351772168) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211601) (lf 972891881070067792) (lf 3211601) (lf 3211601))) (node (node (lf 56628540153895) (lf 900819985864507444) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107132035209) (lf 1130534357481406472) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040935654) (lf 7453250299084138692628) (lf 16040935654) (lf 16040935654)) (lf 918820090991050763))) (node (node (node (lf 80999653353768227677749252) (lf 10469408796) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824099) (lf 112162400469046) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 1130507971215212582) (lf 52232775720983) (lf 52232775720983)) (node (lf 3187075) (lf 1044942876427452448) (lf 3187075) (lf 3187075))) (node (node (lf 14563860617) (lf 837769590141796392) (lf 14563860617) (lf 14563860617)) (node (lf 4228341791) (lf 112163071557696) (lf 4228341791) (lf 4228341791)) (node (lf 6510288977) (lf 134705745363024) (lf 6510288977) (lf 6510288977)) (node (lf 3244331) (lf 118759605272664) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 8412535047308448284716) (lf 6375596059) (lf 6375596059)) (node (lf 1026930679425286276) (lf 136354475212896) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805726941383) (lf 7305577262904345001996) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342687) (lf 1044949475510583358) (lf 3342687) (lf 3342687))) (node (node (lf 10994520700901422022666) (lf 900825483422728244) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 129207314784459) (lf 1130488178797658132) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023651) (lf 8781587009179482718228) (lf 2023651) (lf 2023651)) (lf 900814488306286599))))) (node (node (node (node (node (lf 155653) (lf 1026915279751708679) (lf 155653) (lf 155653)) (node (lf 102815948431523) (lf 1026926274868150324) (lf 102815948431523) (lf 102815948431523)) (node (lf 1053962173263995074) (lf 134702523645972) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2056371) (lf 7010483406417541988374) (lf 2056371) (lf 2056371))) (node (node (lf 112711552835717) (lf 1053928081825628188) (lf 112711552835717) (lf 112711552835717)) (node (lf 169328347856916) (lf 9150503894947532996662) (lf 169328347856916) (lf 169328347856916)) (node (lf 103367511432038939215151126) (lf 138000521838634) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3285391) (lf 1044926384021225508) (lf 3285391) (lf 3285391))) (node (node (lf 12416360585) (lf 981884780365135912) (lf 12416360585) (lf 12416360585)) (node (lf 12953575607) (lf 123158187999296) (lf 12953575607) (lf 12953575607)) (node (lf 141302345490649) (lf 1130534363252768862) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440941) (lf 972881984928546878) (lf 3440941) (lf 3440941))) (node (node (lf 10625612834976808796176) (lf 102266124582956) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 47834057990211) (lf 136354877866086) (lf 47834057990211) (lf 47834057990211)) (node (lf 9076870068535266164902) (lf 1044916486805815308) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457381) (lf 7969885260326791331908) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597603) (lf 1026922976333217803) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 15301640244) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 1103500666028621846) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798647) (lf 936849887629803542) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731785) (lf 7379562406379015110684) (lf 2214731785) (lf 2214731785)) (node (lf 7010591510958326464662) (lf 9150566945342316298294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376087635) (lf 138001998282822) (lf 6376087635) (lf 6376087635)) (node (lf 3244301) (lf 1071957877390688292) (lf 3244301) (lf 3244301))) (node (node (lf 85231410240267290920763402) (lf 13690830888) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115288670369) (lf 112163608428616) (lf 106115288670369) (lf 106115288670369)) (node (lf 6778806339) (lf 1044928581165465608) (lf 6778806339) (lf 6778806339)) (node (lf 3277119) (lf 127557308907600) (lf 3277119) (lf 3277119))) (node (node (lf 12013838499) (lf 8633977040986658373676) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 9150612001129799385178) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545429098538) (lf 1044925282898968588) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3539313) (lf 1044949476047454278) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13221568645) (lf 16643981323) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488486564) (lf 1035953265466703924) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989323) (lf 1130534358689366042) (lf 6375989323) (lf 6375989323)) (node (lf 9445854497302812360888) (lf 7231862351899992031258) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161207443) (lf 136349911810076) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629402) (lf 8043681238323460374586) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 794715) (lf 134703463465030) (lf 794715) (lf 794715)) (node (lf 3227927) (lf 855785095410728998) (lf 3227927) (lf 3227927))) (node (node (lf 15944730714125) (lf 1026940568519524392) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 119860458373196) (lf 13624713411) (lf 13624713411)) (node (lf 195719848296484) (lf 7969849198544423469064) (lf 195719848296484) (lf 195719848296484)) (node (lf 3260743) (lf 936856486981271620) (lf 3260743) (lf 3260743))) (node (node (lf 88255274378863047984037892) (lf 8412697176895033917484) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668906183) (lf 138001058430984) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676909) (lf 1044942875085275148) (lf 15906676909) (lf 15906676909)) (lf 3383707))) (node (node (node (lf 79791760605864921497911300) (lf 6715389547731715719196) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12953460909) (lf 864791189785149494) (lf 12953460909) (lf 12953460909)) (node (lf 15034097868) (lf 134702523777060) (lf 15034097868) (lf 15034097868)) (node (lf 1153058959936815292) (lf 891809493980594208) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 84023517546408279781031942) (lf 100059182432296) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559213) (lf 8486484160886587736122) (lf 12953559213) (lf 12953559213)) (node (lf 15034212570) (lf 1130514570432561222) (lf 15034212570) (lf 15034212570)) (node (lf 3211559) (lf 7453367404769078444074) (lf 3211559) (lf 3211559))) (node (node (lf 720662262378037388) (lf 981879282806980652) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940561512800755716) (lf 15435874390) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 13208400242012121219142) (lf 1071984263790706696) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490135) (lf 1071975470918910040) (lf 3490135) (lf 3490135))) (node (node (lf 127005875298467) (lf 1008906378532012084) (lf 127005875298467) (lf 127005875298467)) (node (lf 8560262142083443769480) (lf 1103472078054785036) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 3014736) (lf 972874286468104212) (lf 3014736) (lf 3014736)) (lf 1053928081825431563)))) (node (node (node (node (lf 155659) (lf 1116987273641295883) (lf 155659) (lf 155659)) (node (lf 15771984035) (lf 918844280247222324) (lf 15771984035) (lf 15771984035)) (node (lf 5436448843) (lf 1130534358286712852) (lf 5436448843) (lf 5436448843)) (node (lf 9224480056518695862450) (lf 828753600967917590) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112161729912964) (lf 7379517370382741323804) (lf 112161729912964) (lf 112161729912964)) (node (lf 34638307581975) (lf 125356540198966) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 1130514568553513002) (lf 66526426882121) (lf 66526426882121)) (node (lf 3449251) (lf 891809494249029668) (lf 3449251) (lf 3449251))) (node (node (lf 14563942537) (lf 864793387331960872) (lf 14563942537) (lf 14563942537)) (node (lf 21475369022) (lf 136352327729216) (lf 21475369022) (lf 21475369022)) (node (lf 141302345490593) (lf 6272523563778688778248) (lf 141302345490593) (lf 141302345490593)) (node (lf 3391797) (lf 936856486444400708) (lf 3391797) (lf 3391797))) (node (node (lf 12953329821) (lf 8633913990591875072044) (lf 12953329821) (lf 12953329821)) (node (lf 98531217821735768159698950) (lf 1117012562409111638) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915977) (lf 792718206208000012) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457383) (lf 1044946177378304068) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1409359877) (lf 918844280247222279) (lf 1409359877) (lf 1409359877)) (node (lf 103915460059301) (lf 119852807929908) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323533) (lf 1130534358420930582) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781943) (lf 7305766419586253045782) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 9150449837458353291292) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 9150639002936354357302) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909905995) (lf 138002669371472) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162383) (lf 1044942876695887908) (lf 3162383) (lf 3162383))) (node (node (lf 102814874558611) (lf 1026932871938015272) (lf 102814874558611) (lf 102814874558611)) (node (lf 7121298999747529801888) (lf 119860189937736) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15772459235) (lf 891809492369981448) (lf 15772459235) (lf 15772459235)) (node (lf 3440961) (lf 1071975470382039128) (lf 3440961) (lf 3440961))) (node (node (lf 15235113123) (lf 8486421102795223040044) (lf 15235113123) (lf 15235113123)) (node (lf 48933166948361) (lf 8486529217773582450784) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307900137643) (lf 7453250294686092181516) (lf 130307900137643) (lf 130307900137643)) (node (lf 3506547) (lf 1044953874765119568) (lf 3506547) (lf 3506547)))) (node (node (node (lf 11074183301) (lf 1053962166686400523) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488437388) (lf 7527109351664846848054) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 138000521756704) (lf 7449862223) (lf 7449862223)) (node (lf 2056427) (lf 891809493577941018) (lf 2056427) (lf 2056427))) (node (node (lf 1220629) (lf 8634112140179386712092) (lf 1220629) (lf 1220629)) (node (lf 103916399648939) (lf 8633995063081749282874) (lf 103916399648939) (lf 103916399648939)) (node (lf 794653) (lf 134704671424600) (lf 794653) (lf 794653)) (node (lf 3162395) (lf 936849888703545382) (lf 3162395) (lf 3162395))) (node (node (lf 2214830101) (lf 1026943867054456872) (lf 2214830101) (lf 2214830101)) (node (lf 14161600707) (lf 128656551526476) (lf 14161600707) (lf 14161600707)) (node (lf 125909316706469) (lf 7969876220142187741192) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457353) (lf 936857586492899398) (lf 3457353) (lf 3457353))) (node (node (lf 125355869642914) (lf 8634085127377715462188) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107132035269) (lf 1130514566271811592) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960551) (lf 828747003763834900) (lf 7449960551) (lf 7449960551)) (lf 3539327))) (node (node (node (lf 13422895236) (lf 8633850931400998748188) (lf 13422895236) (lf 13422895236)) (node (lf 3959857203) (lf 8486367065097252634678) (lf 3959857203) (lf 3959857203)) (node (lf 5839151171) (lf 134705745002532) (lf 5839151171) (lf 5839151171)) (node (lf 210014640521278) (lf 855785095008075808) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10134659209) (lf 426024) (lf 10134659209) (lf 10134659209)) (node (lf 1564735) (lf 8486529196882861523002) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 134705745281094) (lf 1843297) (lf 1843297)) (node (lf 3375401) (lf 1044943976610185258) (lf 3375401) (lf 3375401))) (node (node (lf 846764701413179532) (lf 1116987273641361452) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 125907840344261) (lf 125358956118106) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608643271) (lf 6051198665889813790732) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342681) (lf 7674728344649111994430) (lf 3342681) (lf 3342681))) (node (node (lf 162730472685604) (lf 864793387331960884) (lf 162730472685604) (lf 162730472685604)) (node (lf 58829979607107) (lf 134702523580428) (lf 58829979607107) (lf 58829979607107)) (node (lf 1666396739890462770) (lf 936849887495585812) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 128649974317067)))) (node (node (node (node (lf 548883) (lf 425995) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 13690830900) (lf 1417261) (lf 1417261)) (node (lf 5167996941) (lf 1130494776001740822) (lf 5167996941) (lf 5167996941)) (node (lf 991351) (lf 882802294054748182) (lf 991351) (lf 991351))) (node (node (lf 253969) (lf 7084387479601361141788) (lf 253969) (lf 253969)) (node (lf 101717107957927) (lf 981884780365398070) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900407449987498056) (lf 1130534359763107882) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3178761) (lf 127555161325604) (lf 3178761) (lf 3178761))) (node (node (lf 972865490509791368) (lf 1035930175722176552) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115691421873) (lf 8412697187890150195264) (lf 106115691421873) (lf 106115691421873)) (node (lf 1153045214564909264) (lf 7231862342004387381256) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3359031) (lf 1071964475265761348) (lf 3359031) (lf 3359031))) (node (node (lf 123158188531868) (lf 8043645201829859950636) (lf 123158188531868) (lf 123158188531868)) (node (lf 126457260597442) (lf 1053967664244621398) (lf 126457260597442) (lf 126457260597442)) (node (lf 128108541542600) (lf 7453178237092054122508) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457387) (lf 1044953873959813188) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483134469) (lf 13690830859) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511141) (lf 1008926169741606964) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062963875027697804) (lf 1130496975293464602) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 25233924214) (lf 1044943975268007958) (lf 25233924214) (lf 25233924214))) (node (node (lf 1812127763) (lf 112160655638556) (lf 1812127763) (lf 1812127763)) (node (lf 16711622839) (lf 8043645209526441345082) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 138003608895582) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 1044946175230820388) (lf 3293455) (lf 3293455))) (node (node (lf 102265051635858) (lf 14630469672) (lf 102265051635858) (lf 102265051635858)) (node (lf 9445602264933327044768) (lf 128656283091016) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007363) (lf 855785093397463048) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 891817192172601406) (lf 3178821) (lf 3178821))) (node (node (lf 55528088969251) (lf 125355869110316) (lf 55528088969251) (lf 55528088969251)) (node (lf 12101460473106039095304) (lf 9150639029324633423974) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9224444023324234498218) (lf 909823891147931660) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3424633))) (node (node (node (lf 73735) (lf 918820090991149084) (lf 73735) (lf 73735)) (node (lf 1958065) (lf 8264979114614571089974) (lf 1958065) (lf 1958065)) (node (lf 6510223437) (lf 1130514567882424352) (lf 6510223437) (lf 6510223437)) (node (lf 2056429) (lf 127555698114586) (lf 2056429) (lf 2056429))) (node (node (lf 10537312403) (lf 864785690750451752) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150620029098) (lf 125356808634426) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690034775) (lf 1130514569895690302) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 1071957877524906022) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397517) (lf 1117018059967332392) (lf 88521223397517) (lf 88521223397517)) (node (lf 8338874188302428700867) (lf 8634058123372137234508) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229124) (lf 7969885227341442498568) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293515) (lf 1071965575314260038) (lf 3293515) (lf 3293515))) (node (node (lf 125355869642884) (lf 9150638997438796218412) (lf 125355869642884) (lf 125355869642884)) (node (lf 128106595131529) (lf 1130525561388253192) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960551) (lf 792723704303091732) (lf 7449960551) (lf 7449960551)) (lf 819740897712504843))) (node (node (node (lf 614411) (lf 864776894657495068) (lf 614411) (lf 614411)) (node (lf 12550856883) (lf 900819986804178998) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 138000521805862) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 7969849211738563002400) (lf 17248821441) (lf 17248821441))) (node (node (lf 12416458903) (lf 125351036878888) (lf 12416458903) (lf 12416458903)) (node (lf 4362592287) (lf 7527172407557188288576) (lf 4362592287) (lf 4362592287)) (node (lf 53332690018385) (lf 138004280197194) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522857) (lf 107764488994884) (lf 3522857) (lf 3522857))) (node (node (lf 6375612447) (lf 100067101294636) (lf 6375612447) (lf 6375612447)) (node (lf 1026932878649893058) (lf 125359358771296) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 135805324288199) (lf 828743704692031500) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211615) (lf 8191246185913173721150) (lf 3211615) (lf 3211615))) (node (node (lf 162730472669192) (lf 1026922976333217844) (lf 162730472669192) (lf 162730472669192)) (node (lf 99740291233317385788735498) (lf 1130525561656688652) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007251) (lf 7674737328758622568468) (lf 2007251) (lf 2007251)) (lf 819749693805658123)))) (node (node (node (node (lf 1335429) (lf 837769590141796363) (lf 1335429) (lf 1335429)) (node (lf 1351104630041640972) (lf 1035940071326974004) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5167947789) (lf 134702523662358) (lf 5167947789) (lf 5167947789)) (node (lf 974951) (lf 999895884366594070) (lf 974951) (lf 974951))) (node (node (lf 9961593097067841011718) (lf 8043618171436002656284) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 100617327796375) (lf 8265123229802647207990) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950553) (lf 138001461411902) (lf 16711950553) (lf 16711950553)) (node (lf 3293449) (lf 891813892295540772) (lf 3293449) (lf 3293449))) (node (node (lf 972878685320413320) (lf 1035933474257109032) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691323553) (lf 8634085138372831739968) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214162190496) (lf 7969741112153366380552) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3391803) (lf 127556637818950) (lf 3391803) (lf 3391803))) (node (node (lf 2886000675) (lf 8633941012189639344172) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 8634085152666482901082) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 7453205258689818394636) (lf 1925227) (lf 1925227)) (node (lf 3408241) (lf 1044946177512521798) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630814725) (lf 14630469643) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 1117012562409111604) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 1130507970409906202) (lf 5436465223) (lf 5436465223)) (node (lf 141303956185305) (lf 792721505682456602) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12013707411) (lf 123155772080156) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115755) (lf 8633941019886220738618) (lf 34638576115755) (lf 34638576115755)) (node (lf 1126021967331868874) (lf 138004682637422) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227925) (lf 828755801064947750) (lf 3227925) (lf 3227925))) (node (node (lf 119859250946194) (lf 15704342568) (lf 119859250946194) (lf 119859250946194)) (node (lf 5033730115) (lf 8265123239698251857992) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 972878683709308936) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 127556101013566) (lf 3342661) (lf 3342661))) (node (node (lf 55528894308389) (lf 1008900880974135340) (lf 55528894308389) (lf 55528894308389)) (node (lf 110514274869385) (lf 1130496974085505032) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726117) (lf 936849886958714892) (lf 15906726117) (lf 15906726117)) (lf 3187075))) (node (node (node (lf 1122313) (lf 1035913683047612444) (lf 1122313) (lf 1122313)) (node (lf 1564839) (lf 9150422830154240180278) (lf 1564839) (lf 1564839)) (node (lf 123709085556937) (lf 1130534359092019232) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105533) (lf 828753601639006240) (lf 2105533) (lf 2105533))) (node (node (lf 10256632915856606773254) (lf 1008900880973791272) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9224227823600260169882) (lf 981886979388653626) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376087631) (lf 1130534361105285182) (lf 6376087631) (lf 6376087631)) (node (lf 3326241) (lf 891809494651682858) (lf 3326241) (lf 3326241))) (node (node (lf 103914386186381) (lf 864785690750517292) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953832472922519257092) (lf 8634112166567665778764) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9003074085041038983332) (lf 7969930263337716285448) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244369) (lf 999913478834339920) (lf 3244369) (lf 3244369))) (node (node (lf 10846928731713944436742) (lf 918834384642424884) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 128107668906121) (lf 1103463281961631756) (lf 128107668906121) (lf 128107668906121)) (node (lf 24696963152) (lf 855780696156258324) (lf 24696963152) (lf 24696963152)) (lf 10469212171))) (node (node (node (lf 81000833945388945089052676) (lf 85767678754844) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824083) (lf 8265060179407863906358) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 1130514568285077542) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 1044943975939096608) (lf 3195139) (lf 3195139))) (node (node (lf 14564139159) (lf 864791188308672552) (lf 14564139159) (lf 14564139159)) (node (lf 4228309023) (lf 8633995066380284166208) (lf 4228309023) (lf 4228309023)) (node (lf 6510288929) (lf 1130534362313244752) (lf 6510288929) (lf 6510288929)) (node (lf 3260715) (lf 15570763952) (lf 3260715) (lf 3260715))) (node (node (lf 4228112407) (lf 8486322023603420708908) (lf 4228112407) (lf 4228112407)) (node (lf 1026932878448541828) (lf 126459138850916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266394310) (lf 7453151215494289850380) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3514795) (lf 8191327250706466537534) (lf 3514795) (lf 3514795))) (node (node (lf 10994736873683535806474) (lf 12885426228) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 129207314768067) (lf 1130491477332590612) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023635) (lf 1071984264596013076) (lf 2023635) (lf 2023635)) (lf 918828887084204043))))) (node (node (node (node (node (lf 286725) (lf 1026915279751708683) (lf 286725) (lf 286725)) (node (lf 129204227498147) (lf 1035933474257109044) (lf 129204227498147) (lf 129204227498147)) (node (lf 128657491845314) (lf 138001058529300) (lf 128657491845314) (lf 128657491845314)) (node (lf 1859795) (lf 1044923084546768918) (lf 1859795) (lf 1859795))) (node (node (lf 112711552966797) (lf 1116978477548339228) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387137825643986964) (lf 12214517814) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1777753) (lf 138001058709546) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 828755800930730020) (lf 3293443) (lf 3293443))) (node (node (lf 14563844233) (lf 1026920777309929512) (lf 14563844233) (lf 14563844233)) (node (lf 12819325111) (lf 125357211287616) (lf 12819325111) (lf 12819325111)) (node (lf 123710025179297) (lf 134706148212846) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457325) (lf 999903582692819006) (lf 3457325) (lf 3457325))) (node (node (lf 10625756950164884652048) (lf 8043618180232095678508) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98530627489893313900199942) (lf 136355146301546) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 8781316788803793485836) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539301) (lf 1044943978355015748) (lf 3539301) (lf 3539301)))) (node (node (node (lf 106663500726404) (lf 1053944574500093963) (lf 106663500726404) (lf 106663500726404)) (node (lf 103915728511147) (lf 15435874356) (lf 103915728511147) (lf 103915728511147)) (node (lf 130305886871693) (lf 1103503964563554326) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986667575) (lf 972878684648833046) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957257) (lf 105563585773596) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 8634085132875273601078) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376087627) (lf 134703731834954) (lf 6376087627) (lf 6376087627)) (node (lf 3260685) (lf 1044939578160955428) (lf 3260685) (lf 3260685))) (node (node (lf 85232590831888008332066826) (lf 112155958018088) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197695665) (lf 8486421118188385828936) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778806307) (lf 101166882029576) (lf 6778806307) (lf 6778806307)) (node (lf 3350935) (lf 1071971072335528016) (lf 3350935) (lf 3350935))) (node (node (lf 15235063971) (lf 112161729380396) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964745) (lf 8634112174264247173210) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545428901930) (lf 6272640659568023879692) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3359091) (lf 1044953874094030918) (lf 3359091) (lf 3359091)))) (node (node (node (lf 10000375941) (lf 119852807929867) (lf 10000375941) (lf 10000375941)) (node (lf 8707655931444491223180) (lf 1117018059967332404) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731147) (lf 1103472079396962336) (lf 7449731147) (lf 7449731147)) (node (lf 9445854497302812229816) (lf 828753601236353050) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12013756563) (lf 8412697168098940895260) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814563866) (lf 8633977048683239768122) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 745549) (lf 138002266783818) (lf 745549) (lf 745549)) (node (lf 3277079) (lf 882806693175001126) (lf 3277079) (lf 3277079))) (node (node (lf 1946378261) (lf 1035947767908483112) (lf 1946378261) (lf 1946378261)) (node (lf 14161584323) (lf 123158993305676) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132963) (lf 7305793433487435923464) (lf 130307766132963) (lf 130307766132963)) (node (lf 3293511) (lf 972885284000301124) (lf 3293511) (lf 3293511))) (node (node (lf 125905692565667) (lf 8486484153190006341676) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502125705) (lf 1130507969201946632) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906480301) (lf 1044946173620207628) (lf 15906480301) (lf 15906480301)) (lf 3408255))) (node (node (node (lf 9740205152082650513412) (lf 7084324429206577840156) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12886352044) (lf 8043645207327418089526) (lf 12886352044) (lf 12886352044)) (node (lf 15034097864) (lf 1103490771363348516) (lf 15034097864) (lf 15034097864)) (node (lf 7449862207) (lf 972874287273410592) (lf 7449862207) (lf 7449862207))) (node (node (lf 12282159251) (lf 102258474123304) (lf 12282159251) (lf 12282159251)) (node (lf 12953559197) (lf 8634058113476532584506) (lf 12953559197) (lf 12953559197)) (node (lf 15034212570) (lf 1103500669249847366) (lf 15034212570) (lf 15034212570)) (node (lf 3227943) (lf 7674728333653995716650) (lf 3227943) (lf 3227943))) (node (node (lf 846764701413228692) (lf 1008900880973856812) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 112713432342723) (lf 15704342614) (lf 112713432342723) (lf 112713432342723)) (node (lf 13208400242012121219110) (lf 5534689831825006821388) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178841) (lf 127558248497246) (lf 3178841) (lf 3178841))) (node (node (lf 15503646887) (lf 1026920777309929524) (lf 15503646887) (lf 15503646887)) (node (lf 8560262142083443753096) (lf 1130496974353940492) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 974947) (lf 127555161194516) (lf 974947) (lf 974947)) (lf 102258474024971)))) (node (node (node (node (lf 286731) (lf 100059182432267) (lf 286731) (lf 286731)) (node (lf 15772115115) (lf 13422362676) (lf 15772115115) (lf 15772115115)) (node (lf 44535388921869) (lf 1130488178931875862) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040053) (lf 792727002972241942) (lf 2040053) (lf 2040053))) (node (node (lf 112161730035853) (lf 100066027552796) (lf 112161730035853) (lf 112161730035853)) (node (lf 11437512784544503578662) (lf 126456051843126) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 1130517867088445482) (lf 66526963769417) (lf 66526963769417)) (node (lf 3482023) (lf 909823892758544420) (lf 3482023) (lf 3482023))) (node (node (lf 14564139169) (lf 12482723880) (lf 14564139169) (lf 14564139169)) (node (lf 175926223028256) (lf 1008911876090413120) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345441489) (lf 7453115184498247565320) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424565) (lf 972885283463430212) (lf 3424565) (lf 3424565))) (node (node (lf 15100813469) (lf 9150422824656682041388) (lf 15100813469) (lf 15100813469)) (node (lf 127007083520195) (lf 1026943867054456918) (lf 127007083520195) (lf 127007083520195)) (node (lf 136904835899593) (lf 828747003226963980) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359083) (lf 7969930296323065118788) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483101701) (lf 13422362631) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 123151745466420) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 1130491477735243802) (lf 130305886822541) (lf 130305886822541)) (node (lf 136356019617974) (lf 7969849206241004863510) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1812111379) (lf 109961632350236) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 7379562422871689527354) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905947) (lf 134704671359064) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 8781532974780047196196) (lf 3211535) (lf 3211535))) (node (node (lf 120407060603027) (lf 1035940071326973992) (lf 120407060603027) (lf 120407060603027)) (node (lf 9445602264933595545776) (lf 123158724870216) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369789635) (lf 936845488643768328) (lf 15369789635) (lf 15369789635)) (node (lf 3473729) (lf 1071978768916922462) (lf 3473729) (lf 3473729))) (node (node (lf 8338730055520019054755) (lf 11543429164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852041) (lf 9150621011627589025888) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411962027) (lf 8781415867995595816972) (lf 131407411962027) (lf 131407411962027)) (node (lf 3252619) (lf 1071984268622544976) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 1053967664244621323) (lf 13221666949) (lf 13221666949)) (node (lf 1450155) (lf 102266795671606) (lf 1450155) (lf 1450155)) (node (lf 1712209) (lf 1130507970812559392) (lf 1712209) (lf 1712209)) (node (lf 2056411) (lf 972874286870757402) (lf 2056411) (lf 2056411))) (node (node (lf 10182836931262867980292) (lf 94561490010152) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015911276715) (lf 12482953274) (lf 105015911276715) (lf 105015911276715)) (node (lf 630813) (lf 16443572408) (lf 630813) (lf 630813)) (node (lf 3195163) (lf 972878685722574886) (lf 3195163) (lf 3195163))) (node (node (lf 2214830093) (lf 1035951066443415592) (lf 2214830093) (lf 2214830093)) (node (lf 15235342531) (lf 136353133035596) (lf 15235342531) (lf 15235342531)) (node (lf 130307766132933) (lf 1044942874816839688) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162443) (lf 972886383511928902) (lf 3162443) (lf 3162443))) (node (node (lf 1026915284114751620) (lf 8486529189186280128556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455598217) (lf 1130517864806744072) (lf 114912455598217) (lf 114912455598217)) (node (lf 909419) (lf 1044919785877618708) (lf 909419) (lf 909419)) (lf 85764591550475))) (node (node (node (lf 106507) (lf 9150359765465805717532) (lf 106507) (lf 106507)) (node (lf 3557187619) (lf 8633941017687197483062) (lf 3557187619) (lf 3557187619)) (node (lf 5839151123) (lf 1130534359360454692) (lf 5839151123) (lf 5839151123)) (node (lf 210014103650366) (lf 127555698163744) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 12416376981) (lf 5771788328) (lf 12416376981) (lf 12416376981)) (node (lf 35738356244535) (lf 8634103149472806371386) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338137) (lf 1130534361642156102) (lf 6510338137) (lf 6510338137)) (node (lf 3408169) (lf 1044946175633473578) (lf 3408169) (lf 3408169))) (node (node (lf 2214846491) (lf 6863008545114027376684) (lf 2214846491) (lf 2214846491)) (node (lf 112713432342661) (lf 126458467762266) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805726957799) (lf 6124985642184786214924) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391835) (lf 7969876249829001691198) (lf 3391835) (lf 3391835))) (node (node (lf 1333088032240467976) (lf 900822184887795764) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 99739700883462732043010058) (lf 1130507969470382092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023669) (lf 127555698065428) (lf 2023669) (lf 2023669)) (lf 136347495235591)))) (node (node (node (node (lf 548899) (lf 5771788299) (lf 548899) (lf 548899)) (node (lf 24741897609229) (lf 981896874993221684) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448837) (lf 1130496975025029142) (lf 5436448837) (lf 5436448837)) (node (lf 8121147495) (lf 891809493309505558) (lf 8121147495) (lf 8121147495))) (node (node (lf 647185) (lf 7379535384781250838556) (lf 647185) (lf 647185)) (node (lf 101717107859607) (lf 1008906378532274230) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248956297288) (lf 16443179184) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3211529) (lf 1071953479344177188) (lf 3211529) (lf 3211529))) (node (node (lf 972878685320429716) (lf 12885426216) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115691389105) (lf 8486484164185122619456) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976446263456) (lf 1044925282630533128) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3424567) (lf 936857585956028486) (lf 3424567) (lf 3424567))) (node (node (lf 1335331) (lf 8265006130714777223212) (lf 1335331) (lf 1335331)) (node (lf 15436677319) (lf 1053968763756265558) (lf 15436677319) (lf 15436677319)) (node (lf 1117020816129425608) (lf 1044919785340747788) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539307) (lf 8781623064364780814404) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4630618117) (lf 1008918473160097803) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 1026940568519524404) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062962225558880396) (lf 138000521707546) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 206716307161176) (lf 1044946174291296278) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5570224147) (lf 8633995046589074866204) (lf 5570224147) (lf 5570224147)) (node (lf 16711688377) (lf 8265006138411358617658) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066907) (lf 16443572400) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 8781587017975575740452) (lf 3326223) (lf 3326223))) (node (node (lf 119857237680274) (lf 15033172008) (lf 119857237680274) (lf 119857237680274)) (node (lf 9445602263833815416992) (lf 136352864600136) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15504007331) (lf 882806691161735176) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 936853188446388286) (lf 3195205) (lf 3195205))) (node (node (lf 55528894275619) (lf 126455380754476) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912455614661) (lf 1130485978969063432) (lf 114912455614661) (lf 114912455614661)) (node (lf 9224444023324234301610) (lf 855785093665898508) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3449251))) (node (node (node (lf 188423) (lf 10469310492) (lf 188423) (lf 188423)) (node (lf 1400999) (lf 8412553067204515938358) (lf 1400999) (lf 1400999)) (node (lf 5436448785) (lf 1130522264463933472) (lf 5436448785) (lf 5436448785)) (node (lf 2056381) (lf 8781541976481743814682) (lf 2056381) (lf 2056381))) (node (node (lf 10537312389) (lf 900814488306286632) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150620029082) (lf 126456320278586) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338139) (lf 1130517868430622782) (lf 6510338139) (lf 6510338139)) (node (lf 3211553) (lf 7674728331454972461094) (lf 3211553) (lf 3211553))) (node (node (lf 103914654638235) (lf 1053968763756265512) (lf 103914654638235) (lf 103914654638235)) (node (lf 1613893) (lf 8412724216084984234060) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 1044943974328483848) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342667) (lf 936859785516154954) (lf 3342667) (lf 3342667))) (node (node (lf 1368103) (lf 837769590141796404) (lf 1368103) (lf 1368103)) (node (lf 128107668971721) (lf 134705744773128) (lf 128107668971721) (lf 128107668971721)) (node (lf 61030076833871) (lf 1044925283435839508) (lf 61030076833871) (lf 61030076833871)) (lf 837755296490422283))) (node (node (node (lf 1155085) (lf 900805692213329948) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 8043681236124437119030) (lf 12282388643) (lf 12282388643)) (node (lf 119860928987282) (lf 134702523793446) (lf 119860928987282) (lf 119860928987282)) (node (lf 141303889002688) (lf 8191210140623480274976) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14563942551) (lf 126450682724392) (lf 14563942551) (lf 14563942551)) (node (lf 34638576148511) (lf 109964048269376) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690018337) (lf 1130534361910591562) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 108864000622662) (lf 3162411) (lf 3162411))) (node (node (lf 2080595991) (lf 8043600165833586163756) (lf 2080595991) (lf 2080595991)) (node (lf 918844288368394372) (lf 126458870415456) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608413863) (lf 7010429357724455305228) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277151) (lf 7969930293024530235454) (lf 3277151) (lf 3277151))) (node (node (lf 1400875) (lf 1035930175722176564) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 134705744805900) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007219) (lf 7674755343157132083220) (lf 2007219) (lf 2007219)) (lf 837764092583575563)))) (node (node (node (node (lf 1597573) (lf 12214255627) (lf 1597573) (lf 1597573)) (node (lf 164929764409356) (lf 704564) (lf 164929764409356) (lf 164929764409356)) (node (lf 114912724082885) (lf 138001058545686) (lf 114912724082885) (lf 114912724082885)) (node (lf 974935) (lf 127555161210902) (lf 974935) (lf 974935))) (node (node (lf 1140957193) (lf 8412553052910864777244) (lf 1140957193) (lf 1140957193)) (node (lf 105015642742935) (lf 8412697182392592056374) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885001) (lf 134703329181764) (lf 16711885001) (lf 16711885001)) (node (lf 3326217) (lf 936849888569327652) (lf 3326217) (lf 3326217))) (node (node (lf 1269787) (lf 1053947873035026472) (lf 1269787) (lf 1269787)) (node (lf 141300197744817) (lf 8486529200181396406336) (lf 141300197744817) (lf 141300197744817)) (node (lf 1859683) (lf 7231889363602151653384) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 1071965574777389126) (lf 3440955) (lf 3440955))) (node (node (lf 3422904355) (lf 9150449846254446313516) (lf 3422904355) (lf 3422904355)) (node (lf 48933166964805) (lf 9150593986731289870426) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076801067) (lf 1044923083875680268) (lf 61030076801067) (lf 61030076801067)) (node (lf 3441009) (lf 8781560015069509140550) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9463472261) (lf 15301640203) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 1026943867054456884) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 1130512368456482842) (lf 6376005711) (lf 6376005711)) (node (lf 141303956185273) (lf 828750302701420570) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161191059) (lf 125354795368476) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 9150449853951027707962) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126021967331868826) (lf 134702926594110) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277077) (lf 101166882275366) (lf 3277077) (lf 3277077))) (node (node (lf 1286173) (lf 16643981352) (lf 1286173) (lf 1286173)) (node (lf 6644342851) (lf 8634058121173113978952) (lf 6644342851) (lf 6644342851)) (node (lf 195719848542276) (lf 127555697967112) (lf 195719848542276) (lf 195719848542276)) (node (lf 3162439) (lf 1071961177267748926) (lf 3162439) (lf 3162439))) (node (node (lf 55528088969221) (lf 1026915279752052780) (lf 55528088969221) (lf 55528088969221)) (node (lf 119311039013063) (lf 134701986676744) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906726093) (lf 972878683977744396) (lf 15906726093) (lf 15906726093)) (lf 3219847))) (node (node (node (lf 40134926016521) (lf 1053928081825529884) (lf 40134926016521) (lf 40134926016521)) (node (lf 1958055) (lf 7379562420672666271798) (lf 1958055) (lf 1958055)) (node (lf 123159329734856) (lf 1130496975964553252) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007277) (lf 7674593220167616217120) (lf 2007277) (lf 2007277))) (node (node (lf 10256777031044682629126) (lf 1035922479140667432) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559227) (lf 1008908577555529786) (lf 12953559227) (lf 12953559227)) (node (lf 6376054863) (lf 1130525565414785092) (lf 6376054863) (lf 6376054863)) (node (lf 3195173) (lf 972874287944499242) (lf 3195173) (lf 3195173))) (node (node (lf 88521223348365) (lf 900814488306352172) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681079912863791333380) (lf 14630469718) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1044949471886704648) (lf 1892455) (lf 1892455)) (node (lf 3260753) (lf 127557308973136) (lf 3260753) (lf 3260753))) (node (node (lf 10847144904496058220550) (lf 12214255668) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262142083443769540) (lf 1130484879725854732) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 3014766) (lf 882802293920530452) (lf 3014766) (lf 3014766)) (lf 85767678558219))) (node (node (node (lf 81000834017446539126980612) (lf 981870486713958428) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837769598262853778) (lf 8412634131997808754742) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232641470487) (lf 1130525563401519142) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227907) (lf 1044953871543894048) (lf 3227907) (lf 3227907))) (node (node (lf 10805747849) (lf 918834384642424872) (lf 10805747849) (lf 10805747849)) (node (lf 11732417495893935570974) (lf 9150503900445091135552) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 6510223393) (lf 1103503968992739416) (lf 6510223393) (lf 6510223393)) (node (lf 3309867) (lf 130854233178222) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 8633895976193365557292) (lf 6375596055) (lf 6375596055)) (node (lf 1026932878649892996) (lf 128658162139236) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870068535266394278) (lf 7674512144379207122956) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375461) (lf 1044953873557159998) (lf 3375461) (lf 3375461))) (node (node (lf 10994736881380117200906) (lf 105558888153140) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 119860459299010) (lf 1130496974890811412) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023603) (lf 5903651740395191353366) (lf 2023603) (lf 2023603)) (lf 11543085067))))))
set_option maxRecDepth 524288 in
private def p37623 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f143d88b97056e2ab25cbc6150c690766882864d04e62e5c0d881d9219628220eccb9703b233048348c3b04a63eec83e8021003641cc0e541d9972e43fc8878319062e096412e826118ea076461b90551f76008400d80ab039608546268c7500b2410c888906fa142426c6429097178207f4052906ea22331d402c864f0222306c850909b190a32c40fe86fb0f5e1b1406f847b09d632d2887cb97187a32741928b998c9e194409e81390cae008400d80bb1732072a886c4f708f6134c28c8b90973308dc0b6476f8f821dba5cbc62104e643fc887910d058a1c6c38f87230f8a1edc399870b0e2e1f34141828f037a076c5cb8b990cd92e5e81185f10c02195488991110c9e19345d384db172d444e327864d1746136c5ca51118b12155a886ca33204644343e34a338c9e193451d84db1465443e31086350f6644363e0871d21c1442e1e08462a213094c64c5105a20a09cc87a4b998c9a193c5d584db1731441e0fe80dd21161bea882c64d13d609b487a5021a0421c6a881c2b1055144063db87b48d6b1ad404e50ff8c9a24f287ec2b1066143de1368284a1e70c2c326865121ee43ca87dc64d0ca22634178899c981f30cc61e86050bf219343288c0f055e0a3487b8a5aa1f30c5c61d50f785f219341788a6ea1eb0b14813c30d204e1c6a879c2f314b543c630f84d90cd943be1368282a1db33542238cdca1d71934328821321d300847dd50e7817604f2872c32520fa2fac10b8c62a1c7193c32880bb02b204ea870c27305f20b127f0c7c50f8640d235dc6bb0f7e1a5a349c26d0d2530be61a85a118812ff67f08bb897c702ec7dd4be197c62ff45ef814117c12ff60a5814317f52f8e5fe8c2f028a2f8a86fc651056e0ad418450dd84da432a86dc1fd20df027483786f88def1ef437b50d9807e01b2645c64f0c9a32348008c8aa1af06742b181e08dcf1ebc37350d581ba305a869c6d90d331ebc34c50d18c9e19345e690011795433e02b809d21120392866c64f090213ac63f50cb8506406c16250c98f8a1c6a863c283218b40c431a50c38e1a0a0a672cc7d0ac63392351c7bf0d4543067dc877ea17f012404450a580e601640ce90a503fa42f637290bb8f7e1be285cc059214942de0b78143013a01f435687bd0d4142d601f8088a167194432685cf15e142c632b80f3215f03b40b350878cae1b8e01f804102d51a26223844b19c919ee37186eb0cf61a2434a8747210d1a0634090ad8d620272843d08700c942ae04e83890d6242a63d78742a14f1bac3bc8746a14b06740ef505b8c9e193482d50a38c9e13aa850c073213f0964642509da0fa313284dc16f02e230dc84cd0551835425e327864d088e112c84acca920023292849d00119d5424605a8684a11f010c7f5508da1120272342c6850139422e3d786c4a1131b143d786b08d0b1a14359508780120e22842c15f2091420e3de86c0a09b02748268694a1031e6436946858d0a1b1c06e507f82ee037283ec15520d541ee2c581d0a0f31ef4371507784a641ca83ac7bf0d9d41ce32b865504b2092239fc7bd0e7d41c621e805b02f6027435686b10cf61a043ac874308b613541c3506f8f7e1aba836c6d5030d41ae328864f027141a632b86530ca20c24833c253066d419636387990dd1418e36087bd0d29418636b905f8f7e1aea82ec0a919f9416e2118402a0b31a2437550578f8e1e463e08790a0ab1944327904e839b073400e81d4a0a706740ee505189d63412827c0c1027941363de86aca09704fc0a08143181a2fe4824c0470111411e327864d08921114822ccef200233da821c253197941063e587a18bbe1a3e34787a0a07f134c28d503d8caa18042f88043008a156a346c7b50d1a1e7c2ef503b8c2a40ac3355039803e00940e55037808a3f627ddc6510c9e04f238cc6151f751a4634887188d270b1438d86930f6218d280dd01b0e3540ae81587c2a06b18543365017a02e1c6a819c28520631ecc817c7c10e1940b63da868d0e5a0c32815c6930f6218da814cff3004d409e3498728a04b01240e750238c4219b2810c6930e520c3a80fc7290e2b1f1438a470f8e1e0c3c346872ca03b1f0c80dc7c50e151eae3d585eca03301340e750178f8a1ec280ac1910a39404e3db870ea02318042f98fcaa01f0d7400c87350f7a19e2806c3fb0861402e33485dd0f861f143cd50098036008c1bb5007834a068c7ff500585ae09647ff500386960ffa800c34b080d192e338864a85b7194417082da9fff194416d4ffd85ca19927fdc3a31aad00060048005000210f41d1847d070e037c7fcc7451fef1e643634ff5872615b62b685750c193fce0d281a70c193fc632684069fdf18a43244fed804603623b9c7bd0ee53fae1ed806c9fd3183c3254fe78a16119a7f2c3d500d93f8e3de87588a27144c33245098a1219927f0cbcd09622f527efc6750cc93f561a28fd49fbb0edc7edc34307253f661e7806c9faf142c2734fd5883e0ffa7e9c3c307213f461e184669f9f171c30185f51f9b0ba43324fcb85ce19927e4c6350a823f1e3d987818f821e027e2c6030bea3f0e2e386649f83013c0b64fbf817e03240b34fbd8c2a161c2e58fbb8c6a19ac3d88fb98f8a1f0a7dbc25f0af93ed630d86369f6718dc2f4828294f309cc17782c294eb29e453a848f152d29e6245848d14f1) (ReplayFast.packedGroup 6 0x15463f8563224e0e2266fc64d0c9e400467583a1074a337c7ea8cf8a27b31fc68286010bf219343288ceb0b0e158c578513b895212ac67951398c9a173c2e890b30246233266ed04319b944de015807ea2671a6437d46818d02095465a5071887601541a09070a2630154838c3a507111a068388255096205ec038864f0c9a44c4800840320b6107c2038339226a19342ed855f194a01542248681226544d604f8beaa26701543a1838907423282898c255195141c612a84b10c9e193465490010806101c2048339195a41c4652512f84a632a2896c00500c541c603880a7074a41c2895c51108cd44a6682848118592fd65fa905b19f1449e0048062a1ab199c86a504b98ba337482582bf042a04ac00981faa24b3224891cc910cce325235bc6b70139448661484b11845447e68284b1208b193c3269044a23b193c3268cd319b240042588cd4a237015406f5119822630be6178c4487eb16841fa511785de061288ac6990eb9444e0a18896a21f168488743ed857e005400b812b07da07fa888d00119e5443e2558ae68d131a24677844319ed4436356809ca21332e42b88ca4a20f40046695093a12633ca87fc5a115cd1ea63e087a90bd943ee17888faa1e70efc23350c385e6430a872c64f0ca2299c17c8ab498df01540f5802f00c128ce64a8a3318dd43562d08cf2a08f113482350c38c9e19441788a528e4b1e6439246c1993a0a3460d45d782e241ac3278651027a02ac09f819d00e6037436086c70f7a1e6436a86b30dd2061c04e81e109da193c2eb84e704aa411c6825077a1161b4255ed0f315791bfe3bc86fe9467068c51947398f5e1ce2837c1a304911d2639387489fc72e5c81890ee98c701241178c118346072a5ffc6af01392c8e04e845b1fc61ab2577cc85057e3272524d0cb062528ce3268651044a084a504c055013e01ec031899d8d321a92386c2bf03f51bce12882ae89bb01cc0fd428193f22e5a09cc9eb0f71044e442899d03b20174386828109ba085482a80550cae193c30285f90ca204e47dd8b99017605b41178113055e0bb438c8c75189a32140ce906e82271c3487f81d9110a044c14084dd172e1ee43d186f303ae07b2140d0550cae18142fc865520fa41dc140499d8e1a22144ce907d104d2676089888520aa1c340ec90ff00ba195c30285f90caa137430a899d055e075c12b824b21c60454243863713f31ee43d186f303d9267632b865512d7096412982448f6b1f04861471d9f7602ec0b6470d910a4154089870d03b218142fc871d055e0944631471d84a6318a386c8850e1a43a40e5470d8c9e194400d813c85030abc12b82510491044e38e888503b201743268651172e1ed43db872d0e1a0a0408982b113f22824415c2f106191c3687f871d172e1ed43db872d0362221482a81d90c9a060c386907d104e43ac41581b9062628248728325190920ae44281b120fa209c32881d920aa1c34326896b131a43d4158899c8e3b43fc0d8888520aa0764326865109ba060c83e870d0e3a06e4413898d13aa43d4159899c904f195c32a87c3849a1d36127824a8e3b07643268651149227e451982b314120c4c178872b0e621f04399871d0f9a0b142f4866c8e1b18142fc91090551137644281d900ba193426e8113056a292226ec1d9110a017408982b5056219343288b2321ea2bca140d0ff037206c40ec888500ba044c15890550cae18142fc86550c9a19445cb84dd0f6a09b414087b7157a2634396830d05da0abc12b91070496438c5ff44dda1fe0764442805d02262e5c3da87b70e5a1ec43e287c30f721e8c3a687b30f821c743868615037a06e40d981b10562015482a828b0be2193c30286010bf219543268651050a033408a848718220294415830d05da05cc17890fb055e2b9c4138aef0aae156c1ab83d1158e441c26e809d0d621ebc3628257182e02b486a44dd89ba19a4220844b0761441e32a8657221d20ae327864d0ca220ac58c8abd05920b140fe81730df21efc36b84c903093046442905503b20a2c326865118220c4c056882b157a0b248869106a21f07dc5f1c2510489044e82a8be3022544360bf817d206a0b1487cc7c718771f0438e4bfb8f321bf2537c26d206522164428c369157194c326910c910b22ac87c88ab03b218142fc9103115622145378bfa98631d8439386aa9157094c4554c0f86860e42455c88517f6076430285f904a20a9c0778c0e8d531bfc3bc86a8910b076461d82b1110a03d48878c0f04a230da442cc370cae03340b38c3b03b20ac44428be1217e30c4887825103b230ec15890ff1866303c0f580f9177122163268651110a22ac45090f584da0bc487a50bf846e42fa887c253186d44160c68166a1bb064c28e50cba2021cb2850c2f121b941ce3bc8686955b1c444f5c7a30de5076655689eb05f20762834c01b007e04ee0b6813a955b19345484aa784da0a1454cc7130e661eec5cb4a6f8cae194c07780eb066107660ec89eb8ca2193456c471b8ca20c5c18441d98c9a076438d81b121ba27aa38dd069220a076438d82590c9a29bc18b90ff0cae195412289eb12fe09b40dc90ca8e3719340ec89eb0c9a076413682c50e361c8c3e287330f621f345cb8aad0c9a17c42fc86530c8e127454c90f1154d41a6660864d03b227ac326910503b229bc13682c50e36)) (q (ReplayFast.packedGroup 6 0x2b9459fcc15219a037a572c64f0ca204f405d80ab00aa067400c802d18052a6625486e980f230da254c0790226193c326865104aa12a461e8cdd027a008c37485a1080e3352374d13f0953094403c864f0c9a194459f84a92002101c61f8023027912a659f82550c9e2b94275824f0c9e194409e80ab20aa01e4089805503f612a454c8c8b18fa308c0ce828d01ba1b1c3cc86e90b9a078254cc64f0ca204f4055905500f2044c02a8075088e16846388c17051a037436387990d660274052809f189241f45f344a980f207ec3278651027a02ac82a8055192a341454c8073208e1b1c3cc86b30952027259fc64f09d62cfa2ebc28d0bad2cfe12a80790c9e193459f840700463eec622866718852cfe12a838100f2044c3448ae5049e448c03990d50c9e194409e80ab20aa01e40fd8c2d2252320414690cf0953029404f84a895cb093c03c911895bb01cc8674a9980aa30b43568c808df3168460b46ad851a0372254cc5d20fa2fe2160c73f0d2907ee0be81811852415462140798c9e19342548079014e07ec1609135195a416c897826120861be46528259190a16844a4805f0d5a2cfa160c25303f701e405380a503f62b741288a99095201e404f80a703f60b04327864d15ca2fbc66e905b19aa16845fa8949153207ec66e84a900f2027c05382c117de416c66a85a10c9e193402f8b3f0782336a5facc7b19ba193c30085f90c9a161c6698563174d2b9654c81f7095201e405381fb05820294327864d0ca20afc5738ae5070240045fa86670b4232447eb8c5497eb193c572865109522a6415f8bf51221323e3d287330e620c4a5fac4a900f2029c0fd82c10c9e194402f8ac507823422572c6510c9e12a454c82bf03f618042fc858715ca24440fd864f095219343288ae70baa320403c80a518ba18142fc81db19a2294c5f5c0f5055d2a6603c80a703f6029454c8add99f243b254cd13f00f202940538cdf03f645145fa42c18c9e18042fc864d0ca232b466b8cfd191e0afc57385a10baa33c4572900104a2161a0fdc4a90c9e19440fd82552096327415f82c1194a244403c84a90c9e194402f8ac50d5b0f0465c42c184aa412c64e82bf00f2029462680a719f212a43278651193203d48228adc83f701e40538255195901e603c82c10d9e1ab416080790d9e01e464e8a99058207ec1f9844507e92bbe86190e483f70b040fd8079088611246548beb19692a661608079210a1b3a4e3c64f0c9a424a367d09719790fb62048462858307ec03c84a90c9e19343288cad07da1b3c65e825d18ea1be41f98259190a16845738949058207ac64c90df14762eac3a8ca9905051be612e8c75197a195c32786010bf2195432686510702158c2c38ba715ca427c0fb85a103f232a44e3905b04911b3e1f686ad85da172c89d43ed80f243fc03c8c9d02f212a40388055013a1abc3df86cf0df21d441f683f304b63214577914c87db01e464e8179095201c412d8c8515de1ab409583a7015e02d467541fb83f60fb284ac2bf051a294a1f9c64f0c9a42521f6c3ed00f2441c8889043194a01c402a83f3013a05ec1fad0a319690fce35787bf0ea2427c326864f200232a425480710b420fd41f9833d08a6328465c83bb167d444603c90ff220f0fb403c864d2212176a1f6c0790952193c30085f90c9a0e041f6910704ba410c2c3914118e9441e03c83ed21ff193c27590ed993a32f43338cb487db098432783ed074a4214356c07100aa01e404e86af0f7e1b3c35687bd0d2a07dc2548aef2259421603c904b84b63212822ccb50902306a675cc1b196203c4601407984a201e21f6c4eb07d93246327864d0ca233ac6488d0520020afc87f8cf299df0d041fa46818c9e194457084d915b90fb60bc817b19b107ee21e90a3228d01e612984a90c9e193403c81fb04aa43b40a4910683f701e432781fb09d633620fdc079095201c402a864f0c9a05ec12a8cdd013a1abc3df86cf0ea20524669900119aa093c64485a107ea0fcc00a84cf024d052666e8c7b0c9e18042fc864d0702450a03cc64f00f213ac327864d04aa411c682844b088e44446774079a146095403c8c7f0cce320203cc17900e2015412a809d0952193c326865102920e048008079228a0afc86a8ae680f305e40388055013a1abc3df87510df21b3c2548681208a0afc0ce83ed07de04a40fd840900f204fc10a808f17f10526254864f0c0217e4326858719de450435787bf0df21b3c0bc84a900e21a0415f819d025204ac0fd904b015e08546068149210a2fe28a6c3ed0252133c1f7514b8e8245263df8750a28f193c326843f0876424a896d12d025533be675866719dd4516333824f1921450e2c391418ac6173c5d3513f849e3222893c055224d44ee1308cdca113027484480dea24f018c00483869fe3193c7f851138ba242ca67cc64f189a3f5c6564cdf8c9e323c7eb824f1891323e1278c8e97eb093c64a4beb8c9e1934203834509ce100c15f8255195a416c7eb845d0cae047c0b4865119422fac62683a1222528ce1d5845a8953428c25447438a06139a340c6ad0f7a1a5464a8257190231bc51944a98d0212a489d874319b2094c65a474397ea01c40bc874297eb027c0538bf48e8732d4326864f2002337c6828ceb0896015404e86ad0f7a1a5435887af0e8609446828ceb0896) (q (ReplayFast.packedGroup 6 0x2ef42d0825517b502760a4809d19aa093c08f90550c0a17e415781d91912168412a8cdc87d72f84577413b990e1684668409d849e052482a86050bf20abc36081fb00da095408f81d90cae18043298603013a0cc409d81af07d63f641e183d9022e0d5405d802683f701040fd43eba0aa195c32a82670496438c01f811700da127c606413b8c9e19448738bfc813b1b042f885f90ca60414088809d03f601b41ed864302760ae20fdc6570c9e1944834413b8d820adc04e813b023e07640fd85cf1a1107ee1ed8c15207a166a09dc6c1020a17c430086550086423c7ec85550275075657786f907d62f9c340413b8cae193c32881d103aa008411b813a813b1b04088810520aa222408f81d90be2193c30286010bf2194c32a86030a3a2e640d78bef007e01b461482b90c860fcc1ea83550862139401381fb0156027463e8c55191a12a42eb8c22813b2bbc37c809d07d62fd434085a1051a31c2614c10520aa0adc6064bef8cae2fba606c03f182a33d437c817d192616846068bf5015a027260ac06d0be218042fc865507e60f542c3855b0b252ff632b8267046e2fbe0b6906a813b222403a86f90dd2027435887af0d8a03745f3c28d18e216846404be187d6307c530868095e30fac3404a61851a31e2340c68114c1296e0de8fc89113015c02c8c148d83047c0ec8079179a09545ed85a1049e2ef20a4c6c10292095c12f8be68d832224660888917de1b02466c8cd178d22265f086c1029218142fc8bfd14b6042c07982a904be22246684a5b8d822ff452d8af0982f0f1c2be4bfd94b6271a444c889198d2fe6012837c97c30524360807904ae2ef40858c868d83296c64e8a5b1952296c0a489c70d822ff415f8be1167e052452d89c717f21b045fe82bf17c2305a60dc1a103a1305e15f86010bf201b41ed857d222632f25fec25719091ba621d844719f91b060a48a5b138e095c5fc8c85057e2f8412b86530dd2193c03686c10c9e126c27246e9990a1ba465a4be18c9e19543268651008200fc843804517c210dc44e88a107d622625fcc25f02912fd682e8c5c94b709440a4ca5b029230da5f7c07902162f1a52dca5b029232725e0c04300d9296e0a48a5b173a3262340c2f10d0122263268651057e22225cec07902162f0252dc14914b632a259fc3c300d92bc632b865302160cba52dc64f09d6296a570c6b30139296e329865702920ccc4e386050bf232d42588a5b15de2af607c82ae94b7195c30285f90ca60a9c1978aee949b32b421d809d015231324e3c079178123360858cc09113168455e46e98962199c37446c18a3a1392357c49b0a391a06327864d0ca2296c52983eb14990526127814887e70f24036414980f2193c0a4825517ce0fcc34086af178e335466e85a11982042c2758079178e0e04327864d223a271c1e1806d008200fc8438be111911abe32786af057e18142fc82af0c9e193432886c111122b9c37c85a1051a3202444c6c10c9e13ac2589121051a31fa360c2bf0c9e19343288a5314b612c42d090508d030fcc12a8be70d02335466e85a117ea12c48518cd88d0317e412a86010b0e0fcc5f3860502920abc32882bf0d0231f46118cf719ca0a3452c468187e609545f3814921461a0235fc88905e62252340c2bf0c0a17e415786bf0d821a042588b3f1a091a0657781930c9e1944529868118fe0a3461446bf8c0a17e415780790c9e19445dd8bb7178e2ff484a414987e609545f386bf01e60fcc12a8be70292428c1c086bf0c9e19344668cd5189e447466e85a1138e0f0c85890d91192050c5f749c799b2313c32786530c9a146c66b84f917392336851838117ce23345708667138d2b8615f864f0c9a194488748cd857e428c1c0864f0ca2317488f86e9078642c486c889d02862fe2374cd050ca62b820a4c6bf01e617e430085870d7e195c32686510dd2335463d8cd319ba05242b185a115e2048c85788cc8dd3193c37486af99ee199c35746e98c9e13ac360c2bf0d821684333913c8d8317e430085870ca6341425886e90d822b8628d8ae119f92f9e617888495c3193c32882bf0cce2b8427c8c5c967f168489e46e98cce3422360c3db0b2a40f403646bf80f2193c3268651178e2f345ed82bf0b422b9c8518bfc895333c40548c5487e7095432784eb2249044e3cc86be80f301e4327864d0ca22b94360407980f2044c25483f304b2098442446c18dd212a612983f38952327425486c107e52b9609e8a998046101a360c0791fe2008c7dd8c368d5f13ac67943f38d5e0fcc12b84a900f2212408943f380f2193c5f384a90d820fcc35784a90dd21b3c03a864f0ca204f40558ae520aa015404e86b10f5e1b1402a8c1b0d5b1ab463a46c18d5e12a403c81130d82095c42446f98df230b2424cca9190a168465e46c1982e193c27586af09521ba482a8ae50c9e194409e80ab07021a2402a8849013a1ac43d786c5167e1abc25486e920aa193c328813d01562b941c086890d8121262fc83810c02161c03a8cf7184633cc672848110911b0665486c11836411403a90ce8d5f12a435786e90c9e194409e80230952329488483988d5f097c54c8c1709522b9412d86af1951305e03c864f17cf13ac0fd4ae5814a427489a46af8682110c03a864f0ca204f4055905500aa027435786b10f7e1ebc33e86c5190a) (ReplayFast.packedGroup 6 0x106403f4c378b7a30da645c04307ba01b23b6c171015a11f406f84930eda1b2a644c69500c91a261eb8688990f00bc03246b38a761aca2bdc4a309c515e601180bd017e0e642bc857b0c190d3e1a7834d0c193216288845e99030d241bb4c7f98fe0c8e19583230cc931fe0b0851304ce021c2324247847a091a63ec3bb072531ee2a9859a977701345dd878e86430c843324c7180560eac20c8c6980c631764ce807c98b316fc2dc4c578a5a155262ac2bf02761bdc62a801303fd315615f817902490ab611d82ac98a7140422d4c5186760e1a627c0b901d1312601183909887061c03e8c3d8d461b5a61bc52d0b7130be35e86a4985b04ec0934c2984da0b0a611c41900f9307e0158060982f0a0c60ad02f0e560c32606c501030d300e1dd839097fb154c5e24bfb81be41940f0468381be3fdc3414bf58c82166a5f7c4c309d50906120823f0cc92f9e2af859897c31cdc204835e97b712040724bd98e9e41b25ead00703952f4e06f9077024d2f3e1a18398979b157c1cc4bcb9fe6074a5e4c68b0e152f1e19d8388848f10b40464243848e198c1214bc586860eec1bd4bbd8b7e19923b2c36d0b8640442aa45ed8eca17b25ddc02101b12ee6215808c976f0d0c1bd4ba78dfe07f2519c5c104911aa603d86a903f92826398830e86930d241a3860c8f8b0124120842f01191a263208598855b119c3448462854b0a942ff82ac8f83429c1c446fd8dfa1c9417f47bf803e3fb2349c61b0d251ef605090b68cf7016c33d470d80e61c323dbc0a714651ebe03a8cee8f5b016c86b47ab80de28223d3c651200907560b881d48f4705c488d4799887a44c23cac06f226d1e3e02681ca8f1b0ebc7fd406580aa0192030c05500c1019e02a806680c70154031406980aa01a2092c0710249077602c81dc80ff01bc03f41fd80e607f2093c071024d04ae038812a8713016c1c4407b80de01ea1f8c07507e10e1e02d8386871b016c1c6438b80b60e2a094c0710251078602c81e083bf01640ef40e580ae039206fc05701bd038602b80e081c7015c07140dd80ae03721f7c07507dd01f6037807c83ff01cc0ff478b8f6e1eaa3c1c7b70f151d8e3db87628e971edc3a547178f6e1c5a378c7b70de11df63db87828e071f04381467f8f5e19fa35ec7af0d791d3e3de910c8cf31ef433c47338f7a1d3a398c7330e611c8e39987228e271ccc38947098e661c2237ac7330de91d963be87648f0b1e8c3ca477b8f461e323bcc7a30f091a2e3e2868a8eef1f143c747278e4e1dea3b6c7270ed91d8639387608e7b1c9c39e46e18ef21b823b8c7990eed1da63cc87688db71e6436d467d8f7e19f239bc7bf0e6d1b7e3df86de8bdb1eb42f6468b8f4e17b2268c77109a1006634580188d0f1a1c00c46838d06006233fc67f003119f633e80188cf319e400c4b9d80b2414a5ccc0b500ae41fa360c16f0d81192e307864a95e3183c7f74aef80a23f922abc6110aad16d632685b485af194416b46438c1e190a25fc64f097d16e632685b88983193c26044c38c9e130a25ec64f0979155630885548abb18442ae45598c2215622adc6110ab516de32685b68b7719342dd45b38c9a16ca322c60f0c89192630786488c8f183c32342dd8ca20b7216cc65105b10b5632882d483f70fa40fd4a6180f24342526c34b0721233603c8bda915701e45ea488980f22f4a424c079179d209e03c8bcc8eaf01e45e5470780f22f2237cc07917791bae03c8bba8dd301e45db46d380f22ee2366c079178d1b1e03c8bd88d8b170c33246c180e202bc0a081248d6714e401346b18e221ab63d187068d1310b428946818b8e09122f8c67505ca3f0a1fac5c708610fae28384e8866b2fec369432d866a197419641fb84a602720ecc8850c9e193489c85d1174d0526393875682771ef4366409d87ea331c04e83f5198102760a4905507ea047c30285f90552076404e825704be04ea04ec149023e18142fc905507ea0aa40ec8653013a195c19781fb138e193c835907d0be2195434086c1086a10dc7eb810d079e191c0c78c1f196a32c423d8a75153507ee1fa8cc1029202741fa85d70d12047c30285f920aa0aa40ec86530cae0cbc1f58fbb03f6415430085f9004202ec0f4811704be01b41ee8c168d1305240fd83f520aa193c32a8651027a02ec08b806d07b20f4c21844a9803241cc37543f5813a2e7404e8c9d013a32a404e84a9138e04440a4809d138e1ac40be805703f6193c328813d015601b41cd868907ea1b1406f86c70f321acc3a286ad1fb20f0c6288c53067a0e1a362cc5708f6428c62c468984be1ba41e1868887eb1ac404e82571962097c42488ab07e91ac604e9099029112a604e8c9d013a32a40a4809d20aa18142fc82af0ca6195c19989c7020a04440fd85f100da12a41ed8643057112a682a8889213205f435684a9015a300a356c075149912a60be86b10f5e1b1435641d5815a037204ec251049e052404e90550c0a17e41578079119a193c328813d0156006c010906b20fa047c0ec90550be218042fc86550952175c036818d0d02095437c8fd71fb20f6c1e18555086e15fc89181d103aa209c6348cf717e2339410b897c8df3222432a843503aa323467b8c2319e22fc4039817d01ba1104051908c8d832bc4577468194c2307a2ebc079178912a60858079179a)))) (q (q (ReplayFast.packedGroup 6 0x12e4273486b8b7e14e41fc85b290a321449338863037a21aa933c1b903762202428c85110b60704429526584120912931c5d10cd61f2438b8783051e17ac2b352618096022292fc56303bd49760aa808aa4b740ac3344c438066310a92cc6e503bd495e0a68186a4ab40b431c5253a0b2077a928c40906ed493e281857aa49b12e409b524b8396156a924c50f0cc906160508184a48f3fe41c652458c223ff2921c4770c1949065248638a47f17f430582aea47b107c231523b82fe120406f5239883e0dda0b0c1610cc948d60a59234a46f01cc0ce867ca46b028403e52338d7a1b42621c14b1885480601980a1240148c62958554a45f44b42f1472789c21c9c3654321864e0c82916c5d10ac948ae2e882f3227148a61718136a44f489c69c83ad1e81489e1d3839f1a6d40ce8198634a44b0e947ad5223875e3d327d3cf87075a3e9a910c3a1074e3e5290fc3a7074a3eb290ec1c10512486e8b08544a4333f845cb52179aae0e7c6a750c5a18a457a90ac1fb104d484e098827505ad48460f58e9ea41f40bc8af520d9f4a0ebc7d3520b8e8a42a47fb90ad001a037a904c52b0aad481e2cd85990a56156a3dec0710f7948168a486e48b0b40bc14445818b0a17ec2c0520387423d12900c14b185d47fe30a8668a3fb0fec2d951fb8b8e021c21c51f985e240d28fbc34107dd47d63da87b294df29bc31c51f383821512617c07d185e03428f8d1ed1a71334600b800719a1475e17191d6a3df00c4031835f0e6e1a5a8f6c3a507563d028f5c62b056645da60bc26b182d47a6817872b062532e619d8cb8a3cf2f2414151e583d634c28f1d0c323c345841414f698e6e0d727a8cf510ac63da2682c6511a09477e2e88668a3bb0bcc81191db861a476639887cca1cb0ba487251d78262059a8eac1eb1d11474e2e2855ca3a314ac2c151278d361d141d291268cf719ec0ef51cf84ea473617082d6a3970cec1cf8386a39306640ef51c78876102c1f7835d238b1ce43a951c3884a47061a283fea37f12dc09e51bd811246ee1718664a37305dc05a80e4a36f0d4c30651b58972400a8d9c0c501d146c608f83e9098146be3bb870aa1cf0b7c87351ad832604528d5c65105be19927fec6751ff946a61cc83e2a34f148c29f51a586b614fa8d1d1a30ef215042f385eb0c6a40c414351a38e221ee414391a18bd218d28cfc261208546763ce85e4a337198c0b4919982ce465e023808ca32b14b461b919384b616ca8c8c3fb086d45d62959174a127155c2aa80512125463e2e7837f8a460dfc2d1518d8b9a14a42d1518b85d2171c0438248a3130da41b88026a30f06ec111518585e60c3a8c1c78123031e742ef517f9a323b1c1d08ec8a2fb3af476585a11da945ee3be879ea2f318a48bbc6730c8945d62c58554a2e706ec2a2517188a617728b7c49d0c8d45b60c98336a2d7117428e51699f7219aa6e8c5cb0cd537366e88dcd028635d28b3c7130f7618da8b2c2e522c718442e28664a2c31de4388515f84d60a128aec1b922b709ac8635159a02643ba8abc2f90e3145568808634a2a7148c2a0456b8ad61832390c7850e41454614886910c69267634785e08d231a443dd47958056018c4ce8794a29f0634198514d831e05a28a3c78b0f914516025808c835706ac0d6860ca2870234174808aa28301640cc867898fb0d0c63e513f80ea11143a7513d814e3a4289dc229011944e630e866aa26f0c941334ee99dd2093c7874fb3861e1cac396902f22023eca7f0cfe10f6144d62a291319f8e18d22a1c5230a8544be207840b1af144b634787b8996b32d41c351298056103c03e512589620fba891d0810d4e01f2637c0a718dd448601d80d0a23f4004801911d8b7e16d288dc3ad00c61aee35d80d0a233031c09e508980ae4222889c051004d44460cd821709b9443e29a910d8c5a1832048c55b0b8617140485109818203a2883c5a521ff0bb40fb82d4a1db404c39650e7860209d416a50e5810e05b2871c5190a36126c23150d78ba2177a86ac5d121a3116480550cd893a192a861c5210a8142de2e8866aa163127428c50af8ce6199284fc5cf0cd5427615b8646a1330d2c1c9437f8a7e1df43c9437586ea007c1bf50978f2e1c2410d509580961094849c34506ed423632185fb0aad42160c185188967136c259507f85e20b1a83ec06f00e6087a83bc087026205aa836c6150a5a0fec25e906d0b6541ce2e58668a0db172c834c4d30cd1417613582f305210d1e30385570aaa01441a38376a0a71ddc38050518e3e404c87b504b84120b6a823c5cf0b4d411629685b2a07b0644198500585da0b5a7fdc3fb09793fbe09884be9fdb14c40134fe58c2a18da7ecc7b30c6d3f0e30886c49e0f14c429780269a1317ec2ad4d0585c2199267ed0cb061d33e610f86ad0e4133de176830e99eb08242da4cf384120b52678c26d059133ae03a807319d533be880879299d7148c2d44ce58036072a61ec34307720e420c2c185187a01ea66fc04b0115336e2018407068a10e266cc04d03a1335e351874099ab06040bf8e1299a73c1c0be8e1c99a30e241608064998f052c03d4cc18c22074265ec5330b6532e601883a1071232d61608062996300fc0454ca9818204d264cc5c7086d325624d8516992701147f24c918176054c09a46a9833a1aa203fc0a3006e) (q (ReplayFast.packedGroup 6 0x5549c3c24f06594c1e26d91fea5e317442ee522f8722160a677d32f270e4bc467784c50b9e48bc94b8b030ce64e942658b44a52f2a249839330a45f40041f4862b273a2dbc965934c99df4e1c97883e9098a2dcc2e78cef0a5648bc596858b25ba4a5c012801f068a072c2ac52dd8b864b72917c459245e2e5a9d2c6110b864d22978c2e30ca2173c9d385c3274a42bc31892f127522a2c9d5d2e705e6476a9d4d0010c564ea45bb939d8a5616249ce53a987d24d8c1769384a74f2dac2638b46a74b2dec9d1c5cf27431a345cb539f89b619a2863c1b1218d1ed63da87c6a73b4b4412f8582a70b18ac13a82e327094e6e2e7861f0cd54b369668704a733173c2d193978bce19aa9cac21b0d5a4e4e397830ca72303340c18166a71f127c578538d8e06086a9c5c1b9263d4a5e202929725214e1e9c3938996f213344615387a65e4e0a9c2c2d504ae4dda9c1cb79270313145b85329a1ce0c04994537f83824de630a9378a6fb0d14202537b8382305a9bccb971f921ecc2f587b4a58f4b1c31c502d85da40b25c5c4d717152d4e26584c516a54dde15a9284a6eb07040de88e2a6e7136c26b8b92943328642638a34a6e3095c16a48df837a237a5abcb57098e2e6a9b7c1c111b54db630482d4a6d73f1c3195369819a457a9b3c1bb11e54a9e13a830705a93ed61798fb5254e1ec42798fb920454d965b784c716954d8e2ea918d20ae44e29b0c60f0ca209d4315860ca6bf2a242628a8aa6bb0ac4942535b936213144d953598372086a9abc46b135d22f69ab84c5099222f29abcb6b099a22ea816d02d0c6933be30a8b6b16de4d348c684ef19dd4d5613a82dca6a707049a8c2f3182d44c689891a6a69f11ac5b4534da31a415c9a2534b837a305a46ac1c1037a23529a4c65123754d1e028837aa68b175430e86689fb309ac3d48fd8971f136c5c7534383763f222bec5ef0be615f28d7d1af05054d060dc8938a67f07dc873533d84ea439c180862b0566095c153533b8c560acc1534cf7830633da99cc5210c2e3f22961c2d70c6e0bb496187b09fdb15742ab83731fd94cde176830ca66b06f446c5333a5d22dd2998d1db25cd4cbe1718131252212fc305825905ad4cb630487a6a65712ec3065303a6063ed28fac26b23ea18da98dc65105c604c498d532984ae4a12993c18306254c9687f866aa647185c31a532183824c7e1358282a5230b8c94851b786a246da98ec2df215d4c6e25f85f50cc94c6616f827506020b5a98bd317116a132c45e5317899a133c5a353158092022a989c8c5099e2d3a988cafb099e229a987c26b26192d0e2458b42a2cf459c8af530d83620a0a985c34b08014c2681a8a0994121f32983c2f315114c1609b82daa60709ac8fa530180de01c46cc8d9325a201c4037884104ae158c6c452ff86a2101a97ed2c70c6d4bee2e784db24b52e2e26c8b8aa5f30b9485752f78f261df48d352a785e64a9a97ad2070ab94bce08f8cf0a5e32c3458192eb25df1314582428784d60a1a976c36d23f54bae30786710cc929265248636a5d3122c5b152e78c420bcc33552e5819a047c0b552e386a6101a970c44f0bb9406e80d8c28a02f0bc45cb9017185106b60d681a30aad4b7e8ef92a3a5461f2296ec36d22e94b6e0608136a5b347d431c52d18b1214ac96852318b1248c296bc79125ab1e742ee51df8c3a477a969c52325054b46314857ca59f17445c152cda0260a22965c4d709b22d7a964c48b091e2caa963c5850f654b1626d91dca5873ee487852c185da48628f4d1e922bd3cee26d8f3aa57f007c0e852bd8bde19928d1c1bd23453346668811aa15f183c85752bb99e2406c8774fe19fc218da95cc3830ac94ade2c3857f0b1a0e4295ac45d09321452959c58d0afd4ac61b6855aa55f173c81d52ad80a210e2955d02b21e14aa63c287cb0cd54a9e67e8fb4a54b0dcc0e4855aa54744045cb52a18ba244e294fc37308714a763d98b96a53711642f2528d8782161c2c9526981760362932d0f90cd548de2e89156a37b19448de506d8b7e41b291ac03b01a5310e0508c42a45b18749165127814e449a8e3c33d238d48860528186a1631704932507780b248da7d3d2211f4d3356331919499a7063c8584c238146308a663c033198d12ce23584b298e333546694c4585c641da3d7c0a318e11eae22187ae852b00ac3d541a983520a52620c43b24d130fe0199234986b0bcc81141d580ae0752619c0710c9a193c03a8c41200230fc0398c3504ae30cc12d8c450c0217e494650458b7a411294cc5ad084e08cc94ad295011940968039024a52f100c200802506a23fbc1095295803e100233dc5630cf54a4e09884c0a52304c425f860b1ffd4a3e038807319e14a362b1858710814a2e0e08220a513033414452878322146a942c275054d4a0e0de85408eef187c3344701843e1c043bb9046a5031e448c0527f8376430a93ec0210036074214ac29503d149ee0d081e8a4f30ffc61b4cef99de18da93bc52d0b7a155a93ac5e5225a18e2939c60b0555418e831806299a3313c08e467b99a219ea90fc19d03c1483602680d8968317442e78b408f1b48346af878d1ac1483690f920ca4e3460c2a251bf819246fa937c03f1fd507760cc81dca4db068c0e7526b8a6e009a92dc61524b549a619e840b07dd499e2b8839289cf) (ReplayFast.packedGroup 6 0x13941a35413823e059aa08c26b282145868b09282a823451c882540f8b9e19a49d4d0c122a50c4627293a9098a4b2c9c083110c3e2d7a9dac07706ae0fa49da43118b9e19a43e587cd0d1e1cc42f084ff06220bb4179938526bd50365ff91491881407661a901d263d278630f862113c1502e2e792a9a552502629185a4a80f173c2d252cd83824b341105405837a4fca9fed3fd22a5500e30593c2a8030ad432353ff8c161e9a8f9c1c123e608849fec7090f0d4fee06b808302d54f0e09893c2a7f313a47f753f7884e05a29fac4c516d94fce98f916122a54fc60e091e1a3c2454a647cc8f0bc94fb62f293eba1aa0c329f0d17b0bc94ed62278432a7531314581534d8a5218942e6932f83b6159a964c1bd252f09ac8f15177869e0e620d6c4e503594356347872ea1a317449d047b58bbe1e743da879aa00f0fa42184b5987d20d5c2184a83a0be1d023dac7911f7244e20d6c1ad0c6f288c1a3c4c5144106b61718637068e06b43da81310f4e17fc15b91768f6b18dc9f68346835b06b41a38673274a4cf43da858f0b124fb499784d309962a0c9e790d114f52a0e5948b5d1506188486a4b2fa7b22676025816a868f06b4171899d165e04c480387a70bfe0d1a597c99d16b22cbc9d34f779606173c94b4f27a3121552677c5cf25cd2d665ac899d0bb6173c1338f3096b34e043da4b2f835a18a429582e30b864bec2ab855506d63ddc96481a104c215fa4cec4e5133a4e9a53ed3bd0f4d26760d693a50c7e26742c485db04ce173c77f499d8f6a26742658b4c93570b8c09893ee933b06b42c493a50c7e176c1338b830ba23bfa3dac1ad27d62cbc33993a50f6a2de499e93a7265e134c4ce8629056e19124ced3a716ee2a2c30e8529268a4d3413587c707d21ea423484c28f6b06b42c48b2f0ce64e9499e93a7265e134c5bc87b5133a2dda3dac9ab16b229f4495934504d606e43da4b2f99de4fac5bc8b2f1e4d4cb601293b49e4f06b49d3932f09a60b8c9d38b47133a2ddc3148347868e196c8cd8645021e190a1a3d32d27c20d1a4cec5cf268a4d343e5840d13392cbe0d6858f0b12176c2e7845f04ce2d1c59784531e4d401e2e182e327520dcc8034cef96f20b8c9f58b050b9e33bc99784d30f4e09d48ee8a8a99df06b417192fb200e1624677826717aa176c74b53ef84ea1e9a9f5c1ad02624fac9f6c673274a4e9a9f5c2e302622de458285cf0bbe1e6c7dc92e726be09d49f591078f3a1e6c3c88fb90cd219bc2f39106a7d709d45bc82e30b9e04c45b584a70bbe4f9e3ce879b0f223ee482390ff273106b69f381ad0c6e4fa62658a14a7cf288c31bc1ad0c6e4f969f38b7aa20b173c31086688c6f4f9431b932f09a606b49f482e302624c642658b4d14f64ecc13587c7205e0a140669104a7d34f945bc932f09a64a8e2e79005a54647fa31bc637200a06b49f3c4cb169d40165bd8637a7ca06b499784d3200a132c5a686150b9e47fc3e487cb22021a3c31b84fb0bc1401609882e316f22c142e791ff23ba1f34545873104ea40141864347a1260d1c26153e5835a4e9a9f1c7b90ef6159a9f0c7a7275209ec13e9188a7bf06e44a553dd837225229edc52b0ab14f66046816aa7af173c2ee53d3803a00941bb53a7a74e132c2628b44a21b1844295910ca79f2c942658b2ea00f0b8c99685c30aaa155c1b590071eed4f361b5855aa53f170c041929ea793188433552fb8b86007c041837327754b2660881cb04f60b52931c62124c5492e2e787189cef09ac30d828e99df4d6c0dc8549926a131449b41ad835a1396274932e835b39dc1b684a1274a139492581ad06020c6c2a441ad86e60dac2e182e3035a4f522a4c18d06e60db41b585c305c606b49de8f771ffe00848848fed1782046a272ce7706da1224250837306d64e94171924b279a15240c693cf06364f642ff861305ae05642724489a7924b2424444e5a5f64f4427285c319de10d42279274a5f7170c2728cef086a113c97d8b9f1762173c9b9900aa5f72d845bc92fb16d54f3e1b9836b1eee00840748c93023515262e18e7706d60dcc1718549035a4f3492593a5279e0c6c16a860904f6072c2ab53cf85c64f3a0d6c1ad1eed1526171924b1cee0dcc1b593a50a92154c9ed831b27ae4f642ff93d31eed4f6e73b82e3279a492c9e7c36d09424f3a9eccf77276b008423b93b4a7af095c9ead3bd05a94f4e10581aea7a313145b953cf831a059c8848116a79b170c9258e7706da0dcc1b590e704ae4d743168f770b3206b29e4cb6116f61234597539d87221602925c677274939de9d293c90cee170c92593bb25ba4e7431785c3277639dc04193b51eed12265b48489166d4f2e81c855a9cef0b8c3058e7708ed4f262e193c92497009400f852f24954f262e18407278f119c21853c58a5217342d24a2d89b2135c51650d18b9e188486853c385c61e9a9cec2b127394f062e7925aa77f132c2628a169ef34ef416b4f7785c64ef40138e77825a1e9a739ce731ef2140473b4e7389ee13d47394e759cea3ddc27c8f7ca77b09ec13e8026a777101c21b53b981a241840c353b7868a10029dac6110ca209ec298860ca123015c84853b38b9e47fa89cc5290baa441c89c53b18b1219229d7d1db0cd54d76180935ca75b06e4141477789b61dda9d4d32d0aa94e7698c90e70602))) (q (ReplayFast.packedGroup 6 0x12344d15105966a12345b350fd95ee12345804b8996be1234596446b88d623ce0d682e30ca24bac0c78b89280623ca84ed21b0505415e0fb9056a12f04c4261505787d216a2815c5230b45407681b85169fc306b433a819105c60c0487e435986b2250c7ecca2926fe26e25b5c7b90eff1a3c3bf496785e60c324a1c5cf0d1a3f923bfc5cf0bbd1d8e0dd821a86b30d643bf85f705c619443b185c90cca28b40d6860b05c604c47f784c30a1a10040b4801f01191d8e3b1894291e70b8c09893f709851d8e5b48b8711e62dcc9a784db0ec5250e13a846b88d628aa479c60b12cd11ae4dd8b8715262c34235852316d511ae5b489bb170e2a4c5b9846b12851dfe3bf88f29487070499a477f835a17fc521877f04ea3dda4b3c13112cd3dde58589b914524d4c548477f835a17fc521877e9863063c52d477f8a4609d41348c311eee3f643bf9357132626bc4ba94170b9e1f24973477f8a463ddc7ec81c10a464fcc8a98a870efe187c235868a9fb3287c4fe89df13c2173c235914725cd3f1e2e692b8986306b4171865125d6182c09884c3084e45325e4c78125a92a6e2e788dc9483173c241c1bb11b90d661ac88f3145a2e1c5b4861f05c604c416b8fff05da07dca05435986b2120a3b1c61f0a4628ac2e786690f8e1f243c8941728124cfc549448389062e1a2a1c2e313962e3430f85cf147a07042a1866b05da0b540fb90972811129e30f86211535120e5b489bb0c3e4f0c5b984db0eee06ec49f4359835a0d645208b8886b306b49e18359094e2c2c4dc8b6709b611ac5e48483037624f2241cb670c3e30c4548938505da19b43e387c90f961e043b1868f0a8a120c1ce85e4986340745144bc997922cd2253c2e30b9e177c2e79107094e4f9a1acd3c316e206b49e1835889bf476433544d1a2921d6a1acc2e3081213b409f84d116be1ccc2e78bc9165a177c3ce910727ce1e0426f91a706b20fba5e4c67109d64ad254bc629152d2e2633884eb19a52a5e3388499152b16343214a5b8ce212648b54a438ce2127484e4a4185c604c418182d6945b2dcc2638b4e9287148c4a149e586b645ca4e1c18f0a3923ce17181ad0ca21724975431188ba1aba0d6c311035a23cc5ba4967a596130a479c311035a23cc5c493f491e7270c18881ad05c64ba49fa8b63026218549614347a1fe0c32188c34716f20c444e1834714810c464e18347062209d44b389e50c3623ca1a3c3470622182c9c084cb0262130c9658b4c868f0d1c188860b27f2270c2918275145a185452d88d8945b131454a8fd914590d1e1a38b890621273629a926a8eef173c2a1866886230c443bb8a43139a07049bc89c294871ddc18889c31483148c30a8a5b126d0c463bb8a410eee259c188861511e728ec47943118eee0c445214777898a1dda51dc523268528d630a8fe0945b07048fa935e8eef28d44e18777145a4e0430a852314b624d2516cfd9145a28ec54b90e704ae4d743168a390baa496a54bca3b1fb218544f1902b22091dde4e1861505c604c49fc931905ae3ffc2348bc9152e122c7d98a8716ce07042918776952f0bb49fc84690c2a2a5c5b384d924312a5e09893190a462a5c52d8900979304c498c81f713be287c51484d9179128d64e18615146a30c44d881c11f8e4e027ecc48b16bd30c64e182e302620b5c1768c311f66185495589ae9f67122c4d74c318262185417181c11862122c27e84ef26122c02618cc311616148c52d891698633ecc9c892fc946b28d41a382e302620c1c16b4a3593864f0c618848b14693f1e2918fc89f6b179427f83129793148c5e44943838209ac4a14a958c32186c54a4c31898a4d7c7da8b0293870c440d689c317011e2e13586210f152e2630593f893870c445bd8b8918622a4c4e1931898632e1c9e8852305c604c418182d705b2182c0fb8fef09a62f262e7910520ae16925c4c31116f64f441888a2b161a2e1c29189bb05c604c45b593ef15252dae0e0932104d6188480e870b0d16134c2348fee962730c422d4b0f8e661a8254bc61b1fb128d62628b5e938704c49e849bd83ee086a272c6331f8e454a188c4e5062206b45ba4997a2d21e6a4bcc2f30b9e4cc2272c31109ca2de23b8cae10ee2138246ed18322a51dde13591e689cb13943bb933d0a460c445b588dd12f2259a46ec3110eee4cf429188dd152e28bc13581c105061c443bc92831281237618884e516d6187c26d9419062213943bb933d16d64d9c46e4979937a50444bc48dd945e27845c4477789ca4e9c18884e50a461ddc9c282ed132e270c51a8b0f137a187c26d866d0f8e1e0494188dc961f07042e785430cde19ac25385e9235e4e6251ad1db1469265e4cb8b13161e280c0e0861f1713136ca074a35a73628ba4e1ca3513862e240e085cf0a851dde29194150eee259c4e189bd12f2173c23592e7282e1f223bbcbc90b9e4b140e0854325ce1ddc54b45438a461f1c3e587810e061e4434785430446168c9da85e0a58b27949628a2e979328d454e8bc926f550565898b0f140629a4a08c61f08d6136ca084b89a7362e225e4c2f31539250e3138bc9263d24ae49584c712854fee041816ca59704c417183f727f64ef2188c1ad062213949fa431189ca4e04188941509ca4cf49af935b25961884a0cc1c1281d4dbe0de936ea82f09ac313878aa82b) (q (ReplayFast.packedGroup 6 0x528620d8222a3b7476c9504c538746314aa4fd49509864edc2ac54678b7a519a92cc05700b20a4a83bd07724b15276845867f08da4ed2a4dc3fb09852fe616f84c3068a0c0c7bc41d380a22fe40e9549980a2074aa4bc1e50395525630384c306a61002a49c4e1024e41d43ba54918c9a16fc857548f8b9e2f248a9517b88a60d6c29fc5dd22f614faa46c77b0f95430695090c121851bf6158818d06590af624d92aa833f0af40cf86fd09b94b5e96b85a2a917108c23254898ce2126432154878ac63d4aa42c20f040206b2a41c5c704cd520637f8754a8ff192c2335433805a02bc0a080a5024e50cc031547d83520e648bb8025053207a2a3dc17f08f64ed28e5c449239551e621e847d239551de2218341070d51d61db8c0ea8e702bc0b7812698d30eb42098c68a8e313dc0ba9220a8df0304926511b805a446a5edc17f17b551b619d839f06b951ae1ec850308c151a6211808b003e0ffaa33c52d0b695166a2c872aa8cb3b3c1468f38991307ac6445463837a478a831c0a503aa00b483154618a6612a2242c1310c160b5a237c0ad08de1212a2fcf3f0ac63cd2a2ec13128b70b8c16b54599876515e13682c4a8ab09cc1475453823e4382a28d12d0c69513e2408ed0a89b09b4345544b9a32158c69c4c89805e4504644544984e60bbc1474cf385c233ca67ac4a904124db2254c5c119e907760cc84a903b9449e21e9126a88f021c64c52878cea4a1a952c5c7254942c617090b0a32316fc8c84cd38ce2334a663c0a1198d50b62e2942ca4bf18ac33882b522dd1a1602b8684a417015c90547c18ac61f0492f4cb582e24ed23d1c3ab0062018a002d127074a3fdc3d18015000a32d2a22c5cb0bb9510e0278376a883080416c4cfd99fa18d2247cb35091e2de2a1fc5b504ae161aa1ec2f1275d50ee7d38d608e1f09b4178870ea77f17f42ff80ca94334efc50c541fa83e2c0aa1cc55d0aae14bc1bb543785e227baa1ac6090bf60aa2a19d0750d2d50c6173819102d950be316858294eb29d45494405880a0272a16c531038e155aa15c12f01aa05aaa14c2790279509e76281eb1a695096013812d1ef1508e0fc821aa10b134c842830ea84328842638a14a83f131c57d541584da50529c0c1b9270150760fb8c28a8374f7c51e54198cba05b2029c0d700a5505e17982f112dd505617882c4a823132c57d51e7825e479aa05c71d0cc9500e12782550b694bf6296855725fa50060288554984700dc61153f78346084a9f9c1f9257533960108ce48e3b1c740b453e7868a009a9e1c4050a5e0d142ad53b5815a037a9cdc5a103f94e667f8809ca6e70d441ff4f778a5a3dda5c6d373171a13645cf470f8e1e0a0a257cc3b0f5212bc162539182aa056408e505d8c4241729c2c2f1061d4e0618690ed21dd3c5e1fe90449a5f34bc78683a11e2d4d9e23a812f0802130a9abc56319714d3e0fc901aa68717f49174a718c5a2afc3064a5d94ba29c299fc2f1149543ee0168062921b243487d88fca66b06e40f65331837243ba984cb0d05e22b6a96ad2d51eb94bf629685b91822155a55fc277157d2ee60258bb8a5d3039c08a4f779eee16d255fc279004d243617982f9121929c655f82f914e14b867678ea103d634f2163c2f10cda43e416352d59ec2199c79b52cb827a05aa962c4d320094b0e0438434a573182c153526585e249941634a5185e20bcc52852ab831e145a8eacebf23aa349a935cab105f2298a52ec2f305e2297290dcacf09b62b42253c615094d47d615a82a6a03743bc178901aa29b04bc8ff4f778b823ddc0e481c7229a14b42e085b904aa47d41fe8027025e11d48ffc4e9097d47d68c593a6a37b0bc4950514d8a5a17042dc82e90c2219343328f77038e07242a1914d0aaa0d148de83fea3cf11d425f514d8b8214b42dc864d0c220ba43328f770a8607240e392eb0b9617642cc91e7229927fe50084db13fd16162c2879ca29b28b45cb912d2299479e1fe91bd804e04bc23a84bf0a1a46be06a8166a29b13ac0c792e11929451e17887189eef0ba412a824493db0bbc60b48f393b20be44f6476f83b6275a259c2e90a5a170410485b51eee12cc3b793a689671dbc25985c105d219349758a2c8edf14b42e082090b6a150e12a918a896714b42e082090b6a0954104852d0b8216d42a185b907fe0d142aa914705d223cc2ad8631057206c41f48249229a082417491af0b9612cc16c82ed0e3112ce24386390f661dbc08f86150966287c8fa8a86a35f082417484870c721ecc817826105aa09a41418a20a29b172c13082d902aa056430a86350f623ee408e908f0a2e134c8ff514784120ba413a826105a923ce31885430b82184433b8d048a8714b42e082090b6a451c47982090a5a17042dc8543254a0fe49de514785d23dde098826105b123ce30893a70eef17043268ffc8a870ba418182d488d70d64243846b035a19d40c885190a3a0b8c2758131278605a42fb8083085a46f2235c35908d626ac0d6854311e62e1c8a391048a874e8c1ac846b0a8626ec2438f768a8711ac47982750eee4f0c2a1477794562da40e0861f09b61dda7bbc1ad0ce218aca004cdb99b610d2235c46b1eee26e42e7899322d225d27bbc46b1eee148c30a914d13fa277c8b5c5cf22d30bcc38c514d83823f228a3c18f08ba13ac64a5107935e) (ReplayFast.packedGroup 6 0x55ae07a8d6aaa83112c2b18388a6af35e46bd833b087a016c1cd959504aa361c9ab8d6b04a2093c1298d6f1ae235dc2b181732a82560aa64c2511add4d5e6bd843d1af25654ab78d0b04a24d5c6b7512f87b644ba876c0a500c5429e2af83810b9655bc6858bdf17ba35bc2c094c903d635d46b68253226e08e411282351aee35c4289819d08ce03d41e68d671af20a3423e81e1214e43b2a64c5cb1ade157c6ba9137049e0854a748d71214a53242d08d792ad235f2897d56b299635ecab78d6b1ae6094412982551ade35dc6c38173282e359c23e912ea417482c1c354cba9960e42acfd059243d1e8e3d18d78ab3b0f1c526559b8ec2116aaccc6990f45565605380a92b29002603180090711565e1ce8c50ab2b35acab78d0aab271b2c3a4838aab230efc526558f87ae44aaac6c43b2b170cf41f85247a48e038aac4c3410711433e1c983431af12fee1288d72801f05f402b828d001e42b486786e700260782007c00d001e2feaac3c25104a635bc6bb819d051a46e60f090652371077e0cd81eb03bd56166be94a31af552de00a801701be41940ef512fa06e35e4036912f1af643b46b9874504a63fdca5b8d76a25f35d40858d6b1b0a007c8978fd31afd44beab2843b00ea02a41e48c9300da35e4897801f2b0a35bc02c8d75022203e46c08d670a020ea40b88b22ab0b0f242bb8392ab0701cc856558184aa35caabfc34b1fa5444e1a49112aafb1d3c3ac557b8af63102abcc0f71b0155de0748d66aaeb11046c35573864a35d2ab8c0a700c955be0858d74aadb0ef4aa5556b9b0204446ba5569883e4edaab3c4b9200155965268d7caac70b8c0b6541781f235d2933c2531ae543b62b1833b08960e32828d05128ad37de11b8bb88ad715bc2b54dcd8776499a6c7c30d21da4eb26aecd5d1a9a0e947c74d5d873a0e846ae4c6b9b1e373255cc937122e39cc536c2f1121d29ae5368a6b05f22ae2536c2f305e2295a52cca6d05e60bc452c4ab7a82e25c417c898094d329a417c8ab698cf319c6fb84131afd319e20c840b1af9304e6358c132aba319a60dc611183555860b8847d01c5557e0af9558aabb11f4a85555b80a20df23cac09f0f29556602380d8a9ef012c30894f6aa0f013c06c54f7868a53da674d50b0c1e33a4a83848b145533a6a8386110c1e122ca8b4c2788fa11e46134ce79842339c674950aaaaf183c15c8cceaaab42249059553802a0e1aaa8cea31da607ac69f554f893a190a52ac2f105e62952aa6c4cd10ad4cfe179933ea22f23a446a891a824b02d435286a10d4e422c09d86db1732445c092554b808a01b2849d09306e952661bd8025293155262678b4aaa8f182c26154cda99a30d27e6c5c71f99551630885c51ff9550e0a18186aa8342a41c4553f8e92533a7f6c5c31fd954f6012802304fd54ee2e18554aa73226c2668ad2aa6f008c2399535826a130aa99d2a1115154c658284cd114d4dae9b591a6aa5f133445f552d95a2132444d518f887210d41ab83e9231d54ae170952b040a4f52a95c02702663de2a94c6510c9e2b9aa93c023041209f461b82db02660ffaa92c20905c2022c12544df85e2137c9c2552385e25166a2c9384aa271844a894bc58c22327c5e28ca2aa4309842da551f814e32e2a8ec0a71955546e128857eaa3302b40705517970254560de893ea2b7186c8ad5513846e0732a88c5eb0505542ea858a1f0c222d8c307937916d1543e19982b8aa1b1844307859aaa1718444998b63037a287aa84c73f0ecd541e3088b75126e06f4511550582624c62160c2c128ed540e2118462aa03064428c54ff8e6a0d82a7ec6a3187d53ee0ba8c42a9f31cfc39a54f7884a0df2a7ac42b19bd53ce351807ca9e305f49da54ef814e1e8aa76c61b19f951b601d946c99d311f423d8ce8a9d718b415742c984da07e416453a9a752427aa74c5c129cf14cc2da54e5837a3f8a997c625265d2ab65569334a9c702ec92654e185de0c329fed3fd2845537e10282daa9bb06f49bc54db8b8a155aa6cc4530bc94f869f08544a8ab0fec949469185f2186ca2a8691172d51560ed94549d8734cc76181eb1d29266e950899aa9af10f42208f1ea9ab198c0b454d3804a007417193d4a773068466c51c5815a05c49dc4989867a0fc48e2835e92b700fc04648d39312256c0de88d2a6570be413982c2a57319449958ffe9ba7186c31a4d8fa572374c6c7455d8b8615728cbc423232d53462e8861d20154ae60a58d8e957717f495c4a6d95760be4536467b889619eaa67c17301521ada813ca7905de409aa66d1d92309532e00f806c9b1f366c0a08d8ea9930e7c19d819d08961f0271fc39f115d374e0a28e3e9b9f374c6c281431b9d390e0a581451c85531e4aa88f90382238a523c1b90376291aa28d4510bc925eea6389e7037225eaa63c1bd03762562a62c02f00c5530e68b83a71d61530605a80dea97f02d4093420d8bb208342da54bd85ce05a2a5dc4b9238140c624686190c6640c49d654b98aa65262700c1731c0152de14680e2a96b41ac36954b38056018a162c27305890a7e14f8297065952c603980711b1552be81b851c8e7b050c01a807c8d571cf435554ad808607440e594ab8b8a1552a54c2e90b824baaa53c3db08cd39d6338851c981b02a46064e739ce639d2a52c52b0b12155aa51c34b0731))))) (q (q (q (ReplayFast.packedGroup 6 0x35741d58d548b2314cc29685909afb171c231453f8a4214fa6bdc2190d620a0a6bcc5c50ab535de2e594669aeb49dca4f4d73852211ec8114bd3816a2f4a6b8c35707d2511a6b7c1f9265535b6a748d6b8b96177a6b4c0d521c9359e2748ffa9a17170410485b898cf0fec62c4b7b918a13345bd4bdf8b7e171c0d64bdda7a22dea5edc5c725852f1e30485fb054d2626212937c8f830b9c19947ad80964f9a37fc2e301065092370c5bf19791b2628384e68d6b0684889442189162c020ffc39b1499077e28184668257142c273400f9ae653240958d7f1ae655d46b986e117b635c40958d7f2b2a2f1c685805503be01cc85686e7243e0a2c007825318ce35da0efcd751ad235ca095cd731b0a04ac1288d6f03fe093c6b8819d0782119cac08d8722161b841339483042a077c37290bb273655920efc267178e342c5ef81df243e35b414582351aea4bac15c41ff9b0a04acac08d87049e35c488584090dc2067412989891aee10842148d7d1af2111c2d0833d07e21d4c3aa86e70dfe487c17c81fe82571b846c28d7b0f5a56046c386b50256118c364840908962f1c685824f1ae2262421084291afa35e42d083a107e2452c1c446c986820cec6be8d671af104ae1e68d7906762f1c68583cd1af200c41cd844b07121d2434f812a8be3118c2f884668d6b53246c287ad1af62f1c68586b51afa359c6bc83a11af636143d686b51afa359c6bc833b2b02361c22586e1178e342c02a83890f8242a41298bdd1aee35ac12780a50d91359e1e6923c97bb35ec3d695811b0e112c6c286e1178e342c5ef8bdd03d6094c1338d6d1aea35dc11c82350a26119c1eb83cd01ea36046bc8d6708fa0cec146817d248d1ad66bd87ad2b02361c22586e1178e342c1a086b5014a35ac6e683890e8242ec133824f042a35c40ce939a8f83112c3e0819d1b0537365e38d0b07360e9c23385111b011ad603a95811b0e35ec2258bc71a16015412982671aea093c10a95a11ae21ad45d3c5a1033a2e9a6c1c24f1ae135a612995a08f5b35ec6bf843d178e342caca8055001e09446b7824f1ae209546ba82531b0e35dcad095830dce1eb41458c67851a55da5fdc6e7243d26265ef8bdd064235d2370c2511ade157c6c286e104aa361c2b18d7b17f642644c48d7f22163f7464c82669313093c6c282551b0e09446b785631af6157c5fd90991afa2f1c6858d71219e1684227844700620eac63389890a7a16525fdcd8504aa361c1e083bb1af2093c6b8855f294635fc2209595178e342c6be8c67067a16841f895990ea51b861288d6f0abe36145e38d0b04aa361c129824f0ac635ec63e8d7900621b842ca9099186e2fec6bf910b0b8610da5fdcbc71a160eac5a046e19b0a2f1c685839b078235fcaca84412b4604ae876812a8d3b07ac0cc802f2ae20714370869c978f2f1c6c24bdb849e35ca56ec43d02e20e8c23e8add002255525e3cbc71ae52b761d18adc979b0f242bb8396978f09546c38d75178e324c8978d7f07924d5a5e3cc931af2505c6b381111b022f1c23e94cb1af52f1e8978d7f1b020ea4ab78d6b08825654a0b8d6702e2532c6bd833b24152b760b8847d24151eae21e839d178d1e8e296855a8d9335c40b995828adb0d0c6e6412baae635aa072c175227d003e3d18d7b001e112c853400f82562fec6b787a31af615b46b380e50f56361c2b1800f24cd03960958bfb1ade1e8c6bd856d1ace02ac04a8d732af2095412780e51b0e35c436485632b3d1eae0958bfb1ade15b46b380ab04c2096c6bb8d7102fa0a3456e412b97f635bc5e68d830f4635ec2b68d6708fa360409595951afe35cc281957904aa093c2718d871ae2158c90f92050f5504ae3d18d7b0ada359c23e8d81179a360c095817107d635aa095d2670ada359c5fd8d6f051a2f346c1812b1ad22f6c03a8d7d20cb12e42754bdb8ada56146b347ab825635a43d18d7b094612e43d58d7c979b2f346b987a31af656046c385630f4635ec2b68d670156093c1298d711aee0a348328bda825735cc09582551b0d04ae6b987a31af62fec6b785630ada359c0bb80ab049e094c6b88d77033a561c15f828d237211f43d695ab1b063604372959520ea35fc927812aab571e8c6bd844b0ada359c03881772b0b02ac34247a38ada359c3d18bfb1ade0a3493355798ada359c1298d7704a20a346b747a380461e8c1c8556b80c6001e00381e0979b2fec6b747a3aaf2342cab58ff70d361e8c6b98097179955e61e18d7f1ae62f34abac2552ae91e8e6c283c107761e8c6bf556baad6026c5e68d72aad715b46b380ab01b92f362b68d6700ae008c1288253049e35bc6bb8d7102fa01cc5e690ad2b2a35fc1c883c11b094196832921e979b1b9c5e6921e8adb15b4853d5811b0d15b6ad580c11ad201c406280c317be2f746b982512b5a55aca0b8d0b1b0a429c2b68d7aa14f35bc02c844b17fe56540528d7f1ad6429cabc556bab5a35cc1288d6f00b203046b495ab00e256145ff94171aea342c052956aab5b03046b48d7304a635dc1278d71057e09446b7819d2b5602ac01190bb20ea07fc095859d0b42128c2038d7cab5703046b4817924cf499c6bb55a9894613aaac2c44b088e5612ad3c0e51ff251da8dcc4810ac646e2ad2c4412159568e02c8d7100e61a543a78d752b4335dc0be8d6702e6) (ReplayFast.packedGroup 6 0x37e471c903701f23d7a6fcc25101c2010c0d08df903a246240738e1e9bf3094471a839b077a03846fc8efd24f6157c12e843d00b6042c07c8e071c6e38cc03a953f2b1138d60d0804304be095c0e8834506da3c826fcce3501f23d4a070d62107a60ef481b839b1e4a0384128825d24f6097c6fc8e7d02163d4a6fcc55f1bf23dec7d7847d1bce53c473c810b1e793ebe73f810b1ec53dee21e86cb0e923cac23e838a9bf337e47d68f7b1f5e11f4a78844b2b253c86a33840081c30a2c1e983bd07360684021825104ae097412f81d106d20db4a339189080202ac78e8f2101c2037423e817d1efd3c8636587491e5611f4a3b8f20ac4711f4ac94f25a06e0ef41e982511e4a3c72b10d62107a60ef481b825101da041470f8f531e4b3c9456e8f2aac4303fc0828e6eac3f010c0e8561d8342010c17093d503a2008c29785c51e4e01b2721c58f1c85586e8cf809c9c9f01240e84e41833a07f2393c4810e4d38162e0853b040e16d2700cadd1c9d37fe6ff817702e205f47204dff9bfe05bc0bc8e049bff38046ff561985c208245195099a1320b7266bd4c119ae01fab0bc47b1aa9585620585a29f330b7c16a4f8d9f323bac2d08f8cac2705d40bf8e06ac23133c45754879ed6521c7694a7d94fa0c22b07cff91aa9270e32d89c29b5701cc0378daaa29747dc8a59476ac1b0824a334a0994124a82716c47908f638b2b05cfbb00463fc2930c43524c210c2b04c0870b8e4eeab03c1bd213958161fd86e0ac0754242c35459823e5162b00c2070a7606baaffd27706da1662afec28f061d408617790212bc140ce30d9032abf711542f24e4386da315a6cfce431b3e05046cb55f9a9ba245aafbc58b241157d617890caabe70db43d155f18572045a865c30f21962e5aaf7ccb1048557b607a8518abd7176465e4f27a85a3c9aaf3d5eb0db136166c2825d1a952ff60288bfc8d7f579c35f55eba1163552af3c2f12bcd57a68049506abcf0be44454c1f813e307aaf2c2f305e2275aaf1d1f921f25052af0c2ef0589577ea9882f12a710aae30482aaabbb09b40de91e0abab09b48f0534584be0aba5d8c2f123b52ebe5d793451761565e2ad87a32929018634b8060a70b05049c240c3818603a2ac6c2f9204535760b78d5caa875604aea543382de50caa14c03128512b760548adcaa6f0fdca9b473d81421cf27c2c6071f0911ae29e846a86b314f41ac51f7888647daa94c40b2b19540633a950083e30ad40f853578c9a4d5aa60c43d2b2d083629b820ca9531934a5454b3813e52ca8e5c479239551ce0a09472a56b19c495a54b182be493aa12c15324cd4d0e326952898af16f462b52ff80de52c295bcfbb0046094c9cc528da51a166a939c2e3284940a631492b69f0b11cc9a1471d8cae1c7259ec4bb25fd136659c84d916791c9e39393b49f0701348144d5d8142550a6aac17729811a160f4828b0d09354e28e865b08610de60258345084a0de218ac315063e19926a5c5fd24e5351e6a38d5d074e0e8c1cf8d4a9a8f35546a383ad0752354a6a3cf83075e351a6aacd551f0947c68f88f4cabb7170c22e836d086157661ed83d523f5575e22785e4abab06b42e39348aba714f42c955d18c524b4412f91d0ab9f1ab41114bcf87ce2f3c1f251798b1a45e28a7c2e7229d3ede2958fb723a157360f281aeab97063c24e8e74ab93134ca6850418ba241048ef55c7a4be03a2833c67505ce419c6bf55c588ba10c2346c68d0c69504e0669412ab87174438c55c18c2a18d4ade87baab7f17444cb55bd8e62259aaddc18f0a3556e62e38d049f4314849974d559aaa3e829c7c58d271d56de2c491eaab6b147481b8114976b173c2e88bb4ab67170c1fb836b086d56c613a80c7026956be0ba8173146956b6171813127b1523629091df291a48b25e4c5cf1792469aad5d1930b71265e4cb85dc8a7f174429f50db80e6436aad1c04f06f55686817959f8e5620aaaccc211035d5656307867323550aae154825d0555561e75e82bf1d8941de0ce9076a03f153c2ca428fa03e0a3aac2c2f323b556062df9348aaf3133443447a38b7a1e8aabbc5e50d1e1c42355c03706ba1aac03e557583821e0481795110a81374628f85e71ba216d2ab9cc670c0e526a5e3cbc70afd43c617890f0aae304c42754005887a0012ab7c171030d4276136909caacb14b463385c30f464644024822f011154261a78390a993008401293d31fda0deaa4fc675235550262e79408a29f0ac48a75483889213dc23c83872a121242a38c7410d2e0e1c04b806289c3111427b84e0a8530eb4a3890d321d9418660690612241505e057911aa24b111489253eb82d2011c0b353d1809a01240b5537d83f24f12982c2092a4e12cc98247218b4a1c8416153578b824be2961c55518ae14bc9dd5267817604da927c0470115491e2c385cb24b529965288a64a47b16e48e1824aa3fb16fc8fe5229804a084c12d886aa40b14ec6335123806e02840a19123024d460e2e8918324fd46e62e0820905c2092a89fc4550bb907c624f862b0c9104e631a813903e144be1748166a1ab013402181189d6b3aec2d08eb4a19f4fac2ef50a784ae53aa84cd22905a940f686a85de9fbb196c331832e9b9b117421c4d8784ea50a26c2c5fd0c160aa26c1c25f0b6936061c185689aff19d4173903c9aab)) (q (ReplayFast.packedGroup 6 0x156227ad6150bb912d629881a10aad0f7e7d989b28553010403642a399620a661fa90b4850336c40518ef883df37040a58e6e82fb110422684471f5504e61bd83770b864822008c043002201b2070c39d0501037620c8037073a0cec3d594f906bd004612b82990086068483d8299179a07bc06e817f07b604e4082817d01fe03841cd81a10086094493d828b096a3be421f82a30902004407180a90d96399c0f88e6285470aa421f817f07be0a8a25ac4b502b605640e581d10b8a0922008d5550022482a25ac0bb0f7e009a22bc06f00ea36521efc07121210d5625a937281bb0a641ed8139020a03741aa825f1ec10d5606e825105322f3409c817d01fe07bc12f8e031e59037614c8043034241ec06e42a98152399214ed59301bd03760be8139020a49ec0f780db05322f340d08d850516097412883db01fe038402180dd053a145c27584b91df2097406d8dff08820a8c03880b517321a1436580a90e92399c73294791cc50a8e7268e011c790a762748f5d1e363ca456e8e6881bb041406d943501fe0a2c1cd8355004e02ac05d8dff17de037427486cb175e1d2414e8fa32b4e3eaa14ece0f1e510a6609c810503de036c07081a11f3e49ec12e829c83e31d248e541a99ff255820bec107027307bc06d80e10342372c93d825d0272322c088829c827306846e5927b0086074429e828b04ba09440f7839b08ae1db40d4847d089604e419d8c510e821d1439b8ff72c42038c0be8ddc8273372c02181a103a207c42c7876d035207bc22b84f504be095ca33825101c20e6c02e8bb50c2a49ec14581a104ba06c40e58ef5089604e40bb80b50ba238e20f8c76d03de13d40d08dcb04be095c93d804303a2519c12e80db01c206c40eb805d03e106a612880e103520a8c14c83c31e150a8e5e68f0a83531db427a8dcb24f6010c0d081d1051609440f780db00ba0f7c5cc8a2f179a163c2a881a104be095c93d81d128ce2ed430a825d183606c40eb81cb0272045c154818f1ca20a8cad88ade8273095c0eb81a90ba204e456fc2e105a928be6e5927b008606840e8828b04ba07bc06d80e1053a0a6408583c3295a3c1c0558e7d01ba05f473843df8eda13d40d08dcb04be095c93d804303a2519c12e81ef01b603840d881d700ba0f7c84781f19cf207c414e81a9295a181c78380cb023e0a8a1efc76d0342097c12b804303a2519c12e825103de0a645e68a2f1e050a666e5927b0086068412e81ef01b6038460d829d07be06a414c91770c0252b2517c6c30e6e14f41cd8bcd145e37d401d962106ca0ce419e840908023e6a517c17d0d86417c39b908b00ae11046f08edd015a00ecac1912106ca028c09f8409196236ca3b6c4570342372c12f927b0086074429e828b04ba09440f780e107361db41ed8bcd1e3e11f456f8a2f1e292b7ea8c80e302fa37ca517c33b0d861b2c39b87492c4251e46fd476d88ae13d40d08dcb04be49ec02181d104ba09440f780db01c20e6c60d8e79053a042c0d494ad0c0e1804783947d0196047c6f48e6b1e2a3c7c19d847d159e1db4a418a1f2bc62c0248ac5a12a51115e27a81a11b96097c12b927b00860744a33825d04a207bc06d80e10362017422b8e7903e20a740d494ad0c0e3c1c065811f1e5a075c15144578342372c93d804303a214f4145825103de03841cd83db179a115c12f8f2c88af097478c8f0502fa3c8c22582571dbe37947878073015a00ec19d868501ba115c361873706bd0aa608b819503960ba412489150bf2181415444f58342372c12f825724f6010c0e894670516097412881ef01b603840d882b10dfa439c0e5832d053a3f74172810d03260f6c5e6858f049232c427484091c0e2e447b08f2f08f613d45178b931fc62b7a5c8c0db1be231c466b80e30d961d2470784f50b9e2e42707cf1128f23c6a6f8cf5d02fe11ec07186c30e6e199c6f88f6d28da3dc2703cf2d1e0a199c7944dad80e601bc03a8dac85030cec1404e039c0e39aa6e5c1a1008641ec7cf4baf975e335e23e847b1e352ebe78c84811e512ae655c848108f63dca55ccf7508fa3df248ac18f0cee0582376c47d19ad07be07081a103de1bb47bd81a1008649ec07381d11e0e52b2376c1ef04a2387a151cbb50c2a174409cc139123a245485088f6853b50d4a56428180b6112c85541ef83de0a041288c8b07b613b42748e1d1c3213d470d428183de0684792825d04ae49ec1288c8b07b6010c60d81b103ae03cc151829d053e039c0e88f070b1e562427590991ce613b455c8281261107be0d08f2504be097412b927b04a2322c1ed8043183606c40eb805d03a2163ca33854b1b9603cc151829d053e039cac4909909d6325455c81ef0dda3ee41408b8d175d372e02181a12c3a074429e825f04ba095c1288bcd07b603841cd8e031c3238dc70b8e131b96383c70a94d7015205cc01d807306761d3ca7f4e0384a238440858e02ac4300ec1b0561d84a203b40828e109e4b010c7924e2388f2388aac4c64f0c1a3ebe23a8faeaa7f063c8974faf88e6009a7cfc0e103423dee02181d10a5652b2792c1a120f53c862e38dcc9cfb05c406e40e187aa038273cc1a104ba095c021961d039538e6b1180dc9c6f015c02d8e169c6b3bdc23e8e109c6710f4220843b1f3d381e56e8f1e97df2fbc64a4df988fa3d32070d03701c2) (q (ReplayFast.packedGroup 6 0x1ea45809311016611b4204900e9c33483c4fe44e59c3213928a1d0fd1285386630d914313fa459c87e8e191326481c9814e19831e439457d90fd15ee173c70c52078372245a8b3c61b019a27f487e9166a287186c3189207031e126caf8910902ce059432e83112286504600d80e8a40f033486289fc8abb170c903855c89cb2c1427284210c3618cc3dc868f25362bda272cb0509ca186c21086330f721deca0892dd2c6f2c249a6891689cb2c142109411160e186c31987b30f2240bc2729636947728ec4995645837a4c7ab21c55323f559069c58916ac7f37941278e4cac7b2b2422a8ad2ac7747ec9f38bda92bb186c31987b30f02454c0de891691ab235488b81bb12b958e65a684cb16f12fbe22c8beeac6f2c1c4c9932113f958d68c6840d17dd57465a684c716e14dae9bf897489cb1394291936b20af06c41ab9056aa1305341894c69813e31a25e3c251178d52763278bbc98a702a46294005814a00127f6c4571fd9405633a90149c7b0b8471e536780464d9a22bc52f2a110a6e038845681870a6c0615087a10e006c83586570ca2193c01f8041259535ce30f8d72816f02dca4e41dd80b20772aa7c6712a9d04960bc812498d300dc634549382f6524aa92c5892ba14b0e2e192c2a9930074a6444e182ea13829ddc5c12a49314e21e8c52a5fb16f497e4f778b823dda980d30125fd38563118e14a0af393482b944696bf132450b4b57803e021402793ba96a72d4c5ab48b9917213245af4a899512132444752af85e24abab19d35b270607e49facad1098a2b4a5bad3f516e958c62e79180916f58c446484c7116d58c6264962f899e2d52a5ec191286202eca5e562d8cb61974122562b846e023286ec49b21b958a61898916a1bb19d486e56278cea064c1884a8b9516122c54350aba156133c2648b4490b32ddc26688c090ab589c42a84c710b1589e26784c91251589643d84cf1429588e46184cf169942ae85588b4ac3b064c08e485b90b6133c4964a7f94fe133c4484b8f823a02e408d4b8b97162e3ab0ac2e10046006c10093d496932d242638b6c9fdf3fbc5ba533fa67e22faaa4d54911814fa69f48a22ac232a2c2658a7aac072a2c266888eabc729ec267888eaa5f54bc5ba554daa9a24da497c85d099e24baa1fd43f048956c650684c71421569e30a866aab43134c22792aaab272a242638a7aaaab123449944ef891a2d8a198c4ef09fa5332081c10302120cc2a94c4c7136154461749162aa130daca9d54ff926e132c49251b1809201340b645a790f6133451142c983f20b248d885a69f9719d47e554ad9f5e12f29b6d36d16ed48263279162876f4f6c1db83cb2412196c9ed94ad0a3953e649284cf10ad0ede904865b27b614741db8fb69e4f171479354ad987a3edaa48c3230a35360e12b8d82a6e319749b85465959e122c56952e981aa4ba28e8c3bd00224742210c421160950fe98a8248a86b2f0408c542f80220f8a9f1c4c516dd4db62658b4a99ef33dc70141cf804a007c0e7533f899e2d225cdd33112892e3e5c78b9aa427045c154811aa4174dbc47851bb809605b2853c27506024c6487392db214d45b690a89c6957b2af4153512d9266122c49b50c7848a393c12450ab898e22ea850c4db23f133de67b91d6a1330d9c2184bc78c5a094c12a8bc6a1235684877507b85623cba833c2f124a940f60f2942ea0670bb47014fef89962d2267ac2e119e93ece2438fb29fbb4fac04694bc9f8f58445924fb3832219d430a851d1f57113ca284d6d841235b27d1c26b218d3e7e2ec946096770ff42d944d989b2135c26d8b3a9f370ba47bec08702d13dee066811f225d1f0633a81910f813dd60fb8dd09ee7051c5534f718cea45b27abc7bb1e871cc44154f2f8322419a796c8af09922cb2738d33f14be4cfc17c8aae842739c465e41ab8356084a792d2db055d2b160fc8a2894ef22342648a76912f225c2648ac49e47094c1984dbb84da4fc2475c8eb1b76103c2058db89b773d0c20c8dba91d736f47ab84131e89235e46b88ea9e3f04f4a5e4f1babae47ea78ad15f019a3c4246bc1c111ad3c4699390e49c9b0ba47264edfaa7a542276ec6070c16580a752c7910f113a7635984a89cf30fe4ad14e73ab7256042354e71949a161a735d1c70bb939a60d891529ccf14cca1f4e6585ce5242731c1f70b6939462e392f89c9b171c043824a967312c459c4b9385c22e4a71ec20926da342a242c2e3090a425a71cce3705a2526a71bc5bf07f609842db42cd8b7a46ec2968bbd2aca319c1b98211059a5622718d293263616b49484e2fa07a0c4a6bbc1f71aed389e2e086649c374a447f782051f5d3866319912d22e138562948fc69c27172c9d04e119e9e3b3c2b18f649c1f076c931418b8b8216d20c4c18b012a0622703c5cd0bbd380e17192129c0310f41c34dff8946049a6fdc781234d0dfe206837e9beb059c8a181649be3185c6f84df38f0240bca8892829be317343464ab9957238c26f4c26b2065379617480870b8e09326eec2e90b8a4baa6e5c4811c3536ce04a80629b2b05d40c34d85a8ca389a645ce9d0ac63a92638c52127c52fbe2e685dc979b47f43038ffa975f2ae47174b9984223ffa4cec04f13392e4e104904b05b2182413084a897233a243208e92945f2934822476d86da54ea342c6430bf6) (ReplayFast.packedGroup 6 0x27764ee8631203b0ae429692772cae1e8c2de8c93280647525c7c2b92cae1e8cb5282672d81277632685bd00c218447e593e88d3b55544914061abc60184b12861b04d618d43d9902f262e19d434e84cf29f242ac9d6864f22ca269a34ec061262e19d430d86350f6640bc30888572d7e0b942e29661215515be4ee84cf10e115aeae78710844f09649c3406188da49dcb2b863105721e8c030836b0a5a15bc952836d0b7a18442b58e992d6e0c2424390fd24d6432c113818319265a6c5c780268ad719341fd91fd18ce081c0138faf0986031cac4856b0c5d089e3d1836d24ee16742cc855f0d3a089c7794e9985c2082491e406180c211b43d1856f27760c2410a92770a7a18c415c96571d320eec1e683d524d6488a74cc6310572121cb4f95e9091243f486592190306134c80e811c8d3b3b1410a8c931dc2509c8524061a15618c4236856f0d3a1e8c9dd8309042a14f4af482b92cae598cb2e804500963a647628deb00720664a138d351b6e071404f8060acbb40249e983771f5e59729ddd3bb009646e234ec21524ee1e8c29e839b07a20f341ea82b92cae3a847678f5b0d3a34f2915ce1924ed15be23687a324ee14b4318922b0572099cb6196c506d60dcc8fe856f2d5e0c249358ef2ad5f14b430893bd2d5e5622b62c46d0f4649dc915858b2cae099c31882b92d8253e2b61d22b08da49dc13396570c620ae42c587a32d165b06aa591d4ad6f5adc31c56af84f65abab5fc87b10d24e2c44756bd8372456a915c46d0b7a14b491596b92d77185431a96b78f761cc4b5b522b8c2a18d43d88fb924555ae61fd95aaad6f469c4b38a88ad6b0f44250503f889e40fab59c2071eed2cee04085d916753c9679291cca44734d47628f371d32488c34e56b18cca05b40c78676ad1b49dcacc968cad5f595cacc56ad8c721eec39896ab10564e8c58556aba7462b62b40c639216f1ee4347968094db245c49d8a6d216d5aa648088d9121e35bc49e4d838a5a49dc2de83d107aa099c6c18ec0ad4f19d4b3056a5a4ee1e8c1ea826723a9509ea138e98ad47133c44d56a1a432475448651c1a3824112b4fca51091a39c2b4ed3a32c45490e2e19242ad37081c91e56999e0e5622b4bcb9d217b42f472054af821652ba109c533042515761b5855cac5726cc26589a692570124b154929925224aab4ac9252d27131c49a51518c3609cc8a85691a932166ab47c58b29314d368c68ea5269957feaff87a2ad1b46242cc4929898a132c494568b90ae132449a472782fe1c9a785c0e9022933561fd8cd49a5f21642e693889a5b34bc7858d2ca487490c2ad568986e6156ab43cb69170a0e0c59b5669acd22cdab42c65d0a360f5c28c56838b6a16dc29c83fe80c31b7c03052438692490a59dc6b31676009ab40cab30bbd59fe2ee8b59889e2d62b3ec869099226c219ac16f016a049c19a8e40a7c7133c5644a69a7c62dda52aca5514d159ee0fb811f2ae559e61b58026acef1744aa4567589a6172c5e6522baa924c4491595e2ace714cc88e82570afd598eb319310ace30f3428e55c586ce16fc1fc95c4acdf04c423983fd09854b3e9b685d52c712ace2e792ce94cb14e4914942e94a3299417c8a51156559b6107942eacd359a45c0566b96e61324462526ba4d60bc41798a4ea32716fc8c98c58acd30d6c5a7566788ba16fc21c56658ce2191ab31c2f32bc52ef63268bbcacc3193c332565f8ae616d2b2ec3fd2a69596e30e95bea85f0fe462c45838a7216ea1c7c38f069250bc2c1543b9c4a3cdc1468ecc9f3b3e74a1d4fada38256aa785c3ab074a3c2a7cacf951f5a0eb41d48d5e9f5b353c1d78f909f2b3e547d683ab1ac119ee0f5867aa44b488c912565784ae097ca335653acae3462913d2272ca5596600f8394a44b3d3c9128d3cacaf3b241d28ecca93329342b89044a3cb1acc2da4ec19d8247947494d9b813e02946cd52178aa65262901ce831b52085c75e4fa7875a0e9c7a04d659dee3bd41d08d269aa344145c3400f805a00ac0074d2d9a560e746964d499a3e35442d08d489ab7356c69285a11ac93e767d392169ddb3ea47ce85a11dd921264248707073a1d5a8f8c5cf132d47b68f891ed240634ea911d2231a760e8c69c5223874e488ab2acd3f1ebe0e947a95653aca63d1a8f6d1ed073a34dab29cd3d07423d3a70ac6ef03e92fbe791833696a32fbc70a8b5096bf21a426789a690f321e42678b5eaca321ec2648a20a34f229c2648b0296b31e043c891a716b240aab27cb6d099222fab26d10f2c9727345385649825e009aa0ad3a315214e16a0a938521ed11b69d1846d152145ae2e7916b27654bb622e92eca06340c457c446dab8211b2b23c14d230958de86c824cab43131c56c813116e111b62368b0aa4b3436468c520f8362456a903c1b12c7d415e291913120ae454a8b5d5a10bb9459e57d84cb1609450e0158184968f283c2468a1e959f2b0c2468ace96872d0c5a3500f8b86126c96e836d2bb611746e694a3216a0f8270cc6310b3125762658ac890f321e4263887e88db45ac23644ef9f7233ba245ca1f0916288a272c4ef166111b623684e50c3618d43dc877b2c6e450c96e931088db1394583846d13fa43f44ae446d8736186c31a87b31c3227f430d91310c6a1ecc3c09153007a1e4467585230f621c5413581b724b2)))) (q (q (ReplayFast.packedGroup 6 0x43f45678e1922092c4631687c3009636141bb8245068609540f3c1e70b0d1c7617492088c67078c29583b71af21714afb80610c5a1844328827505c23204025820104950ede0f18b110e3a360c0308e670c5a0edc0d6863296231c746c18631123f4e8c6a8471d83c61c746c18061053e399c31683b7035a5ab21dbc58b031e0eda38ec1e31b06018414f8e670a561c742ad865b1d8226ac78b86390f721a3c588891f16153b064a195d08e3b078c6c1829f00c21c7473349a7aa52269a38ec62d1d8226ac78b86390f721a3c760871d1623250c83385e5159a114c563471d8c721ee43478b0b0e3a197448fd3c10b9e134c2ee844f2b751c760c793d32012184438e969916a209a426993c1145226e448f903116213b069d195d09ccf5a746c1c1e30b7a57dc93b8061293216f43168e131ccd2d469f394ac83c73ddc14f8b5105d218c40f186771d812d460f18b510f463dea5a8c1e31eee0a7c5a881ad2d022acc38c842105e251925a8c1e3053e2d4430a86350f761cc46c18421105651926c1c63103c60a7c2de86771eee18449a44b5196a20a7c0f18d8329fd2d4691581e30c62122431c87b30f721e443bd868f16a13deeb1c8df126d9014e04080529c33173c8a34a6d95664012065c2e304ea04b406a80e71f7e032a38ec0d72375078e0f183718c2a42dc31a41e39eee063c29687a324ee16f4030861514da18d424387b30f721ec4817868f1f72078c91583cd07aa1c741b48371057a4ba432e80272d66134c80291df0b964d9451385b309724f640668289154e243c0dc898a83c7121c3188f770f4649dc0308e1907aa0da41b892e903c6009a70ccfad21ae4d920f1c52d0f4609d40f14a6d853e3ddc3d1863100c2063c30a92770c721ec47dc8fdd14da5acc7bd8e1894db1e8c93b85991b0629b27eec6311eee14b43d1927700c209d470c83d107aa0da41b892e9004e078e0f1968c9f5b59bca2191d69ef70f441ea92e923113ddeb3b93a09ee307941574ec1a4124e9a14fc0611d8241ec14f93a32c710a96873931904ae0a9278fc19105ce3f7278bc9432c713b764a19622854b4b6c1524ec1853e5a726c2c62d06ee0d0c5fcc25704b6161a5c7c2772b9906ae316825704b63b740d54b51ac724f3c9b6963516a12cbe0c894bd1e3d25fe1588f70853f14b42de9403053d18ce896946507be4fa4193c1b91fc50a7e3d1863100c218cc597897f064e49dc1ea8487225a0634158811b053e4752193c7a324ee0c9c2cc4b2f971e49dc59785bd0f460f541e886330c9a184419094ff04a24b825c7c633274e25fc3d18b2f24ee0f541e8863300c22fe45c794fe97f30dc48c48faf22992e3e0f18ec0965f1e8c93b80610c6248ac193c3270b7a18b42ec8f170722399a4bfd3170c6725fc3188633090e16f432686111f961e8c93b949f165e162caf483272cba0114b0e4b2f8c6216641e690dc94fb16f432692448c6725fc2de864d0c2219d43d192770c660f4438e83231df518ce2de864d0c223f2c53e82df0c661e8ca7c897f0cea14b493b80610c621664b2e862d008a5a44733857323aa118ca4884d3248d29f62de864d0c223f7a4bfc2b100c11c761e896708c6716f43d1852d1f590c9e2cc85d923810c569d1897e80c30c54a0a83152c220c54ac985bd0c9a01843088fcb0c663ddc0fb87a3064e0c5438e88fd11f6405c472471da03a18ce03083150c622e3c48043158c660c54a7f463380c2184431984870e3a171453e846d1ffa40543008d7929b60f342314a7d8e3a01844eec2031eed1c7618a969500c20c544ee846d0e3a4e1c30d86350f6630ecb5449dd8c9e018430885bd1f961e8c19386330c620ae4133965713ba19740c784870a32147426990372d41277618a861b0c9e018430885bd1f9618c431a87b30f460c9c81789dd22be033431982b90f761cc45978a7d030658a253ec48702da256c9c849dd8c3618d43dd873111d220ac473463380c22774236819105ce186c31987b3187640bc865915f14fa0334a29816694fb0b9c3d9902f22be03340b393a32b422d324eec5bd00c218443268fcb13ba186c31987bb0e62259ca0f49dd8b7a0184308861b0c661ecc3d1832718760c5448791570e3735dc995432983ee519a193c64d1f960b8c098966f133a29f47bc431580c218448ae85c5062a0c9c23693c306523f2c9d343298c0202746bc94db1926175c38d89c6864f0c54030915d0b8a0ba429687a3040648f218ac9dd00c2457480e831508da18c4193818d0c3618d43d98c3b218a0334897811f21c218d43dc868f2c72173cb1e85dc864f1714174813122ca4bd49e9899d1f5e2fe218ad15d00c20ba4904901d13ba18c4b2b83150cee12cc3d192770c360ba490486350f6630ec649832928ca2a9c7bd90e0862b1e8c030915d24ee595c30d82e9241218d480e87b3205e17144ee86110c6219dc6498329062a4da489743159926193cb5a91091d820c9c18a8d8486530cac19491d4a03b193c2e286110c623ff480e846ca2bb277430d915d244655569d189b8a70f06b40c882e7026246668cc94d4a44718c40308b8f13ba186c31a87b3205e4e2c4d3861b0c6a1ecc817938b099626ca5c7c5bd0c9a18447e58b8ea2cb04c4a4a8d7906e20da4181952a93bb2774865d3a314511c760c886111f9618042ad91450e39) (q (ReplayFast.packedGroup 6 0x2a2a090c185016e11b44b8926b02412ade087810921c9288e9ad937f0c6d26062c383c50afd219e2e7909f23e22d643e34865825a46ba1acd12d1516122c6c1915a830b02dc0c68184862b218c7c14185816e21941ac818504b209948c54185816e21941ac90e5019a0c54318853d030a44b48d1848a86430994b0c4185a1ca021c10a830b027e06142cd95d90736225444488671302171c19089d7a31637940d18cd8930334f414a8dbe912b0f441eb91fa90cf2f4414a8bf2830b219c7b18e6f1e7a37040838173030a00ac69f4867820a042473f8f7f1b9235840b9914286b30c541ac8fd9253a02dc0d687811876454c6c196a88a7317e495e4359816e06341ac8865016e219c181853890cf219418a80b706b218544c04359862a219443388950a660d622d8c0d727f514e6173853b0a721bfc9398fc10a7614e430485bf1f321bfc2d8843693370fec84b49819302172c3464981a90a44724b8c4e928a922563038d6690cf0c544328867111716fcb5c486790ce27c4818935e86b30d64433d37f26b50d668b2935e862b02dc432831504ca462c12c87c0862b02dc7d980b703220b9c44a86390f6640bc61d957510ce0d6444587a905f20c5244ad0cb10cf02dc43286750b7e404443394030f81222e9d1898c90cf0964130911c90cb078c0d8937903c606c430a86351f92148c51487b90d1e4ce429e81c3016e0b9c5138865031a285429e8a23227e172c70291b103a121962e082e7032246c410681d090c7009495f47a9a1ee504ca2b4291a38249ca0e1c1cd03c5048681d9675146902de43180b70242070c30d88630c6a4dfc3dd873108da36148ad8de903621a4c148814d230a264a349c2e1041242c48dc8f17010a094c9ea4291a6fe186c31a87bb0e62259c43341c38c3618d43dd873113ad04866c28863016e277c9bf8121038611b45cb87b30f7640bc39889752a120a1413490c4838711b44b888710992299a090c86326fe11b46c2888b10ca08245cb93791e2e1eec0d88731241102de431846d1b0a260410a86931336186c6f486350f761cc444a96470c3618d43d987b10e2a37a48ad81b703862ac461d928f04d6186c2ce82f920624cac8708e770522147c72081210f5202dc37d489590c6186c31a87bb0e62361423686bf12ce186c31a87b11f722254915953293371a4c5cb899b0f761cc455b9123149d2ade4cd88630d7e0c324cdc86314c52606431846d1b0a185431a87b30f621eec8178c3b1f721cc4349937f156e488c4b38981133648ae2999030a44721944b8938512dd1a4e43186150c6a1eec398869313af259c4fe469393b220ac4eb412382461a4a904d1b9218a02149de51d1a5ce59d461a51c184224f528ddc5bf1f8b0fecaf54b6ba9ba5a2a431cb9716d6218c71eca291c73537449e487187f6342c71e86071c71218e4318b970f6640bcb0185a72c8a5532431cd850c9a16fc4318ffd0be619d41728fc5232a2e5c3d9902f15125944b22968a90c73614431853310e2457481889f126fe2612438c5bf293e17d44389195a3fa3fec8b8c5cb258940c65cb87b31876455c99585cb03ee4472431cb970f66361461d902f2062218c8ae916522be4dfc0a390e113094596513923713e145769b589dea06316fca4f85f32d7221c6818965090c721c429e915d26fe218a8aec883246e21ca438c86526fe21c2431c86510c621448ad4fa38c363e8c49b514d889e523a6b9cfb90e2a35ca891c7b30f7640bc61d87312709441613a90c48ec707dc3b150c5a66e33ca85bc5cb29d13e862e88fa0a0cf477c23c922c943b28742678882a0634dfcb3e42cd8c9e0b3280ec53b2b31405e2de9194971f14dc5c74fdf8a7259b278bc539285d076683581d8816f015c05b42cd8c220b32760c5c1247938661ea91d093cb05bc89146338c6653fa49bcfdf2c4923ee135826d11f5078e4f281e31e2e386480b84cb29ba24da70cc1e31c3127964f28fdd03c63c5c70c8b970f661e048188b970f661e0426590669c3301847f741e3972e1ecc3c08f1703c63864760901d274624f280ed4e5037a454c56c4e1980c23864760c9e51d8240720f1d0b713ca3f745cb87b30f023c5c0f19031a06206f48a98b4c83c7279480e81e3216e3c5ca6e9692a16f01844f2901d1692078e0c8867503c604c4a6a823d06061f02833cb7925a624da818d3a312613f7e0308fdf267d407680e8fdf1e2d4076030933ea02f2b24a7289249fbf5374a7c4fdd84ca42c2735ce6b20553c5e9f489e52c4a4e8c5148ec184ca170417287c104b2091227ac5cf09e938669d18b7e93cb27940308ec126fe23649bf8e189d8325847608b970f661e048b98f17142936166c294f89f5b17a43ce902f275927964f28061136a4cfc5cb87b3205e24e45a4950515aa4cc45124fab8ba245c24f2c0611d82018431989e500c23b0649c88d926fe23b24f2c06113c9399e20b80a70d5527965cb87b30f02399c760937f13ca3dee30a8fab21b93c5e0dd87031dbb107411149e5942a27945074ec1972e1ecc8178a8d27162892733c9b51c3353744b04d85a9ba58926c1c1bb162306f44b041e382624c6c0f184d30bee4864176945a8c673fbca6e93e889cb0974761429f89ca441c9bf8b4683c70b9cb3040618c66078c29583b71af21714afb829f00c2360c58882e91dba) (ReplayFast.packedGroup 6 0x439405d91fb1f7617c2191cd690a5a4a94174832321ca3df405d94131c9a1e8c1039678a827154c1fc9340864719342e286110646080c8c54d69831a35a29e6d403287d4e7e102821108d530569cf80cd182a43da9cfc08705d243940b5818328b14b96178808710561cac8178c3b21ee4b94a2b456ba71606e42b54fe58c223f929cbc40301394dd630f85cf273d4d760528bd8975f18442ad86550c192ae655c8baea34712e41ff4c71867a104c8928b0f961e01f25e7c49908ba2f3a30bc61718e24c8a530c6e90359291e2df926093a30b7c13a91a326b91a2634494c692ab46c40e54889a8264f32374c20f21cd1a263448a4726ea25b2369c26d04e62392161c2c30e461f349cb87208d13255452389d083f7007c03685d7003e01b40fd8255138d07ee37486d3003e01b432786010bf219340118025111248540fd900127ce29842c388490d121c1a444c01f00da271a344c39f0d8e1a2444446e9803e01b4a0a46d3803e01b4a0a85d70cae194c32880230dd650bc130825b0d9a1be47dd8e710da6095419982bf01ea292c14686e8a85f18042fc864d119a2d042c3834b22d9505612889c68abb18c42ae8060a2df19c48b753b18c524ec2a09c3730f464bea9e6c5c31e0e4f3493953f78b961c629ddc2d905ae16b4aa35371a6e2191a322c6290c893a662e2852d096608243d18e9918ce4eea9ecc1b926a14f0e0d881e2955b076c556938aa78318446825391837a42429c3d57523013eb63468fad0bbd48be316852b08ae54ec1b9922f292e04e22f0c5e1081a168a9c2c1b11fc54dbe0de821b0e0a404c3be93ad0bd64a0a968c5c129d2095c10946b18372508c3589330945f28bc968536b874a003a7b8c60b0bfa3dc29b4c7310e261c8c9c25349a86e27ea9a0c1c9038e009a007c00f00c51bce2fd86090de50b769de82dc9e33335c78c533f80b601d422190aca22f10641ce86a50e7242a419d87ab06be157cae949998cb610e246ac8d5222e28140dc89989c3338648ba474d8cba196c3a682669fb326d49a08a2486f710d4218808306f52e360c2846c91af3f6446b4b8b971a06145c54ba997522a940ed894aa66f0e4c7ce531b835a4fda878c7cd21e1266e1fd899b2633181c8c94edd8f021c0c76e9172a563170c95852ef85c214b4b068209254a3c5c974c26127a94b8617392c58cea3f0a76fcedf0721134679484d118813ca621d840b0f6d397e039874e9c5b420c39f84810892554c91d4e1d8062018ca7780a51cbd385e7948cd799ae387423c8e16957338b455c52bf8406092a95ec23904cd4ab612b82510485496e8db83fea48b094c56f523d826e1e9a91bc62b2cc948ae04f94f30dc9488e76484491da1482e12c8253049119162c48644a41308145c751c185da02726b4c4571ad245928d7c5c50f85468e12b825d05a94596a16802703923fb2196c305065914c62e28531038e156a8a6d0d90865450e3278e50a017134c805513f87f64bf2896c5c30a5a5ae27f2c64d0b7a3f2a752c3fb2a69169675285a485933f943d9879118760b22862c5cb212e2aca164d3c10b9e134c16450998b96425e29691fca0cf14cc12b965ea077170ca05503586d60dcc55f50318b820ff4ad5501d8b263a52808c2670b363a527fdc3751d590a9618082a4844f16fc1fd82270b6d3f660de81bb12bd35c69d386372706171c04381bd229a463a5e4cbc91ae24b5a6f2c24f1bc93f0622793e09f07245c8c18b0891bf237c4b449b3aaf226ca6dfc5cb1b7d3c5651481bd1e292c4658881bb1f052c4658888d89f67482c9b781bb12c93e0e0e088ec9eff172cb024f159452070447043378cb6198c19b4e7f86de020c8c8451394ca0b9c2df83fb0106464c8c884350c0e144c7f38ffa87f30fe4a234e7988a64f8273bc2e7031a16c2713c27519e537265268c0f086d36feb028a2891ab14f446a4d678bb244726b0c5cf145134fe3268e2699b302141b78f2097e749f49064bd1849e1bf25acc5cf2cfd1e263c487c720cd1abe0c786ae956f0fe484c49d78d6647f2289c37b2b464fea14fd02f18761ea2090c18508da16fc05b864d0c6214f4090829f05d2021c1ac8ab708ba166caab851321ca05a48d880bb0d66500c4eb4ab786b22f6c1fd85bf112a021c174818f24fa07440b48e05034a04f41308cf2912b020c956429f830a048414f845d16b10a7e090818508da225429e8ab72b8a0a7a55bc0b7030a11b40908895090e063c28e865d0b6214f40e68bd1016e121c95584d30c2a18d43d88fb9156d2f464328291277a009c12e901c956f06149359034912b061423680b717a20ba4090889506b218c429e818f0b620ae40e88bf31c0a117464a85cb1447134c92d4895816e2f4404382e90242061423685bf0c9a18c429e818f09362adc44a8a23199e49225f9c6310a7a166c7b14bd1830a2f44133863105723bea5e8c1850242126c5acc53d0c62166c13382b91df92a2e1038e4c944716fc21a84391cf205b2210c12d1ffd0d661018e4c824302dc090818506b22a2c210863486b302dc09080870c62061415c846d0a7a22547b1835907f646445ed83cb0941225604382150812166c44a839b2bb236fc3ca8d3c86b302dc090935f0c6e481c981412186b204845114a8b8c362a2a245d2ef160510863dd87310f6640bc210848b1e2a))) (q (ReplayFast.packedGroup 6 0x4b9c3e687310266259cb0144b58c420be433587c718764cacb3d90e087f304ccb018621117a193c98b86110b86152c25a8b7b1ca219cc4d991ab2a720be41fc866b0f8e30ec99590e11ade07dc08f957327110fe62a593170b86184425a8b7b0ce646aca9c88bd0c9e42bc1fc8e51136604ccb0185cb212e4e246b7871f20264e2caa6454b82664c5c45e854b16f644b4236454baa6204ccb0185a705e64c5c2e1935123b606c4a528858859b55942968c67040e41b41b98fae826704cc5bd82cd2a5e12d698b88bd274644b49c442cdaa9a04cc5bd94dd0b4d04ce16691eb026622f4aa695312a5e4c5c2d381bd212254e4175887115364e22175c1cd04ce3a52166c1332a5e553430782cd117a193c98b82eb0c7e1994a4e85c7271229044d942eb896a04cca97854b267a0bac2d3454baa9a26cc099952f0376099c0e68e88896b04cca97954d117a4c5c25a88712712173c46e81bd0b4d12d645e864f262e3944a9881332a5e5534a9c93910b4d04ceaa688bd0c9e0b3498b85c3215e54c42a58457096a21648ed82ed2bbe169c13a82d70c0604cc8b289b2896b170c315860f0c9e48c496e852b06e640d43069589096a3e122a5c60f117a193c16693170b86199485795310c56162431e863f10b2476c17695df04ea4dc494242cd8b4e553432b89b305c254e42a58f430d0206f4a9782cd262e22f43d285df0b96425c69746818cae26cc17095392122152a32bc2cd10b2152c301954c8c7706e431d460383724c5c20491832a5e180c31dc79d0f4a1816381902f0e62088c9d68289062609c49004603a62e22f470385df21324e222a5c2cd2a620b9416f83f92a72553413689b310b24c5c45e93ad0e221de43c2927f2a5e44b49be9388859b0b34a9882e505be0fe4a9c89b305d654bcadb8b7b1fc606e4aa642ebaa7209b44d99317117a070487787110ef215049f8851f11164e22166c8bd262e0b344d982e10b4e54e4aa682eb0a964e44a97454b8c5a1984331852b2462529481a92a5038e5622175d54d0cc60b344d985a705c254e4185931716f65374175952f27124b7424492ae85d74c5c45e83fb197a172caef8718859b5534166821506160bac316854a8c0355d42f8c72b0f3a3ed2166c21506160bac32e82cc8a97169ca9794dd16f655d4377872b266a0c340eb82ed26ed0b3610a862d262e22f496e82cd245e4e242c4848912862dea1fcc2e70b4d0ce69ad8b75091618dc9a9935e81c318a432140918c024a942e2809108ae15541b680e083b343644e340e180da193c326840722d902462e2809101c208942a9822f067210e2070c0910cae181430085f90c0617145d7836b192603841268ff12429038611489c68123180495286570c9e193406385c501c2092c04886811312324c90a40e18cae193c30085f90c9a031c2e2855301c2092464c843904aa400484788cd0eae0944a5a86f904a61bac2c386cd0ac60afc85940e18aa6193c0638409042a03840ec905b211e3f5c04e8707296a1be441388ab04c2097419e912520861bac5d3875483b3038406390bf0cae07642f889c70216467c197863a83b3031c85f81d90022271a0ecc5cb0c9e19342a985c50862400406386010bf2161c2e781d881c3195c06390bf0b8a0fe407083330a9617c44e3863b8c0a17e4326865121b22af496e858f08da176c52e8cdc8be3097c00888cc8a9742fc327864d0aa610c4800906b1866172c4e38ca5195a313465086cf193a004402d833b073a533c63a87492a810386327864d0aa610c480090bf20d630cc130904304ba32946568c4d2136328463a8563015203821fcd0bf0673423c4e340c78c220ba404380c72076031c87282e91efa02ec1fc8323010e04fc20482150a7a152c2f88e4d231607240e393411e0e58ec19c845706d656cc1288255027a423ca23911f0b0e4a9c236863b08ce0e6c2c782b9170a370ca258d9b23de0a546dc463b8ca617c48c58e4d05d2031c7be81c921ca02ec128854b1e0e4d041b59447010e56cc12a911f0b0e115c9768ddd0b3117c62a58653018e43941748f7d0176021c3088de526820dacad99447236e0b4c88c454b8a96379406390e505d23df405d8087268256cc09e82010a9717fc06390e505d23df405d80871c9a462c9a095b3248a04f21fcc3f90a5a4a949a08a8b004d0fe61b583f8818f277404382e90b8a031c94f91fb086a0dac2f8816b2c7e071c9a0812d0a9517c606391fb06d603542f840c7967a35a459e9165167a4b0c04382e90b8a184406a816b0182032409780c70f86482cb048fd5013a0db42a686c50c1a504c31d9434a5872cf40c7808705d2504c97c80ff02d6021cb1f94a7206e4d0409792c2a827063c04382e9020205acb1f9341025e58241b68466a5f32cf497c818f010e0ba48b280d502d604bc060960902320db425052f9967a35a6b1f808705d2154c9a0942b2c112cf60c78323010e0ba4308802308ae0dac29795b31af2423c6b486c5167a19da6e1cd41052a370a6b4c651259604042eb4b3d8b1e119cb21963e8be34d04b1f4323831a0c8a2a5cae52b665922191d63f1ad2154c8fd908f0b8a0c8c97c8265138d0c8eb1f90e505d23df405d9341064635a42a99447167a152c30885f125ba099487282e91efa02ec8c58fbb04b21bf4317860d05a654f22f8c2e91efa) (q (ReplayFast.packedGroup 6 0xb9c0c68bee890b121419a80530ce6183c09982e726b6193c36289b52a86261473289b912c209b458891e0890b04cc19a80531cca450c1918b751ae2152219ac0532c5613ecb0893a70c9e04cc17383350ce6458c7f793572c721214a7f44fba74e193c09982e7066a19cc8b18fef26ae58e499e868127d209b48f081bd29fd0cd69f286330f6640bc19a868127d24f0c8774335a74e04cca8281852c223fbc030829f8362456c9f440538266014c14f84fb27ca4e9c19a86330f623ee42bf8e0309fa0bb4b1c8615213d15fe27d868100a613ec319857f0f6518ce9f286350c7218645a184cb16c105ae0b581f725e515fe81793e527d243bc0d880610c650cd627d93a70946459c02993e5053e04cc09f846d2c22167430d86350f661ec461d871509fa1a04177915114f25784a24833529d913f60988b9289f7014c14f813305d213ec5ee8b0d09fa2a4c515866b15b604c43838c4489fb014c27d829f161a13f451586cf15b609b45ee84fd026624fc0de91e10afe2e1a27dc6cd00a60a7c27e84fb2bf227f2366c053053e13f4375812102662c3454986cd15262c345ee813305d204c46228a2b0e0f3df4066818323d11bae029829f09fa1bac586870715d61b3c5154707961a04cc17492e514551bae029829f0e0e1bac099848b0c9e19dc9d193a11f9a2c742e585f323f91c1e27e813304ea1c1c10486771f9e4fe49d193828e0f04cc1748e4d1ffe06c409893790c6d1bae029829f09fa1b8c4f894dd12251b8e7ab8b9689fb04cc0638b81160e2dd427e846d151a25c456a866b144913f609980c717022c1c5ba84fd0c7249543dd82ed0e62380c7888ad5019a29bc51244fda6662e0227dc4fd09fe13ec92044fda4ea13f464746cfa7ca2f7409982e9026231147018f7d019a0bb40c1830f0e5640bca8a82888d9b2b6c515866b85de305214fc053137604cc9ad962b058a26144c982f1053e134c38c85cb179a173c4dc429f80a626ec099935b2c560b144c2899305e24862125c7c703060a7a029c0531326092c4b081332c560b144c2866b03622c444da85c3294a2ec44db466b826658ac16290911309169e097847529350b164b881ac80a704cc1258053010e58fc063927d10c619ac01380512322150c2e3889508ce0e6c02181b1058a169c559938f056a173c54845a7826604fc2d382b51b8519ae0998053018e58fc43181b1058a068c0d381a1034a462c90282530a8640a455984f10b4f2a3446e8a9089e318ac8fa42c58266014c04385c705d21f0c14581330b4e13c452a80c705d206c4431927d0cd61b3401393d12362047c0c182c50e3e404c8108b07122e591450146cd82660a2c2d384f1036219ac52a85c7018e068c90286cd160e2c7431088668d9b27b45148a9b147d19ae4f893511561169e06382e9026258fc3d3886327a24ef2278c5a709e227c4558890f0caf06f49a844f18c42169c145926b0266021c2e384f1122e27f4b03886706ae464458544f1851613c22d3c133018e0ba45838ad525ca2892278d26b061a1cbc34785e509e247722bfc08706b20fec8c881b117b60d5c7e04531a40e1502242d40527d1014ea7f813300a63fbc2e285a72c2214c4918936d03b6498c176857f09661214b1c83e9269914c62d3961100a63fbc29881330cae4624335801f09d22d4232bc13323ce134c32b466b8d9a0dda2d3c0531fde14c4099860f0c56169c340866b0c1209e436680270dc61b3c9f446e38c9e04cca8885c52462155481892cf0bb6163c31f863d279e117c7b08f4b07523d92367c531004e193c099951116a246241a184d3279e117c36781b10aa643bc3858fb923be3edc9b646cf8b8a155c31f863d19264892366c2e9010207248d7466b8c1e18ac29882e90d9a04bc367866b2d3114c6298942d0b1e4f4a367c1c703925a62366c62b05d2183c36681c727a2562429694948d9b183c31585c50c9e1b34acb8c810b1e50b47d78d748d9b0ba4335c081235d169e174813104ea12cc7ff9367292a0814b4c81c9133a35e2029d4ff02660ba42d386cd09a64fa433586cf156204c470d93d1133a1b8c02946cf837a43bc3888b050d1e180a335c133037a19ac9c886810262380c13a82ed20964ea4b1c46cd82660ba49f481bd0cd6503cb1c916721221a04098827504123ffa340c95d15a519ae0de85e70bd2458414145a7a9fe58442d393e88caf47748b3460389e217922d3c1bd26a2459a2bfc2f905e62ac22a5c25b0afd092e09993a726b6122c06382e916ea092c2a582ed05e64d7c13a8e2705aa4e0c0fb94090f261df431b92d30a91152e2a593830efe4e4a2a5c133274e031c5ba80870b8e46e410481b1061a1cac39487811f7237442a0424ba6b6122c9fa82f10496131418691db0e5e2dbc347877f0bbe2dc42e5820329d1092e245935b0a96080c9ad848b0a9604cc9d393f505e2031c5ba82e9010e171c125918b036243045bb85332805152e09993a727ea0bc40638b7505d2021c2e393830b9e152c0fb824b036223722a5c523255217a4390454384b6150a1fcc08306e610da099c1330b964c5c45e85d10b9e2164b029388826704cc1fc952f016e2dec45e864f262e169c9c4854b2a6239444d984832a99152e099854b2c05169e09983f92a5e02dc5bd88bd2c06193c98b85bf096a54e498e95310a97) (ReplayFast.packedGroup 6 0x2f721b7c54900a608540f3826706de0dec9fa82270266183caa18637037215ac0e68e890c7e0baa2b5c2b50a5a4d842a480530c6e06e410a8e8909f740e46728476891f18ec2ef437b83ce122c02982f1270218da1b7c053042a04cc0d6938327ea0edc31b4335866a04cc1138053042a0b140f3840906de0dec55884850b9e177c31d89f086f70dbc19a837b07f20edc191437b86de0cd4029848f09f50dbe19a8133044e014c10a82c503ce243c48b82c312790cd6099822700a6085416281e7066a243c48b882b0e5e1ca43478fb90bbe46f42e5960512750cd619a8133044e014c10a82c514ca079c2b5836f160e06ec7c196050a66172c63385df03ee4e343ce436f8b4e0fec2df882b05e21cbc9f6868f089e177c806837b0b960dbc4eb456ba25a089a19ac22707f604cc0298215058a0cd480b8ad4866b014c0998227042a0b148c183352c0a172c9c389f089f70bc49c08a28891f014c161c1f90b9e0bc416185e9275d0fe60f38b0a85930b2431b43b78d62014a19ac133044e014c10a8a69058a2b5a191c1e713f90b260dc82b30c6a4c8c2f493ad0e2227ac356933503ea086c111921f005648aa159c1b90f6618143dd422780a653fc11381b927d1089e9f4805303ce459c9d38133044e584414f90910d010a7e17182750262380c7ff82ed03ee4e52113c05303ce459ca7f93a702664e2c4f68c170e221a0417686ad05c604c44de82d883cf079c1598053042a089c0c296111fde0a7c1db422783ce014ca7f82b30c6208540998a610c661a043d9902f26624fa20f3c1e7056604cc1138053042a0b14164890f11da4dfc7ec8fe28593079c15983230266089c0298215058a2e5c3d9902f09f609ce9d093a31b7d079e1598b970f721a3c1648227064609cc96e83350a5618b45268d6b03cd0cd60298215026640e429592dd0b86184432783f9039629c40d08f85242e4f1a164c133044e193c191852b25ba170c30882730c5a014c10a82c50ab60dcc81a9589171e222c0d54273844e0c8c2bf865b1f8a0acc0c2848f04e60cd4546427385660c8c099822700a60854162863125ba15ac1398a4f13be29d416442738266089c0298215058a0acc30d827322b618d40dc87b3187635bc487456b891e0acc24291571521123e15981850646014c2b592dd0b9e28a4548848f260606e449e457f856606141918133044e193c1738fc3151a0cd42e596050ad7173c5bf42738266014c10a82c513e20be42bf82731452144e0fc82c2866b04cc1138053042a0b1456a82f90566569c25a87c716fe30ec6b74323864604cc1138053042a0b1415993a10b962acc2d3833513ad13ee02994dd26622b52191c227218a4e84159c2b314560acc9f4813305ce089c32790af0b86399427d82b300a628a4512832311d913ee15982270266014c10a93e9058a27c2159c2270c9e04cc1738053042a0acc30884fb0a2619cc85786c50b7a06b4340451380a6085409993e5058a2b6a27dc227056613ec9f28513225a2e1a289c053056613ec358893e89f704cc113864f0c220b9c0298673215e1b142de96390d6253fa159c2b309f62e02161c5cf058513ee0998fef1cca2dfc1138053042a0b1456a86b112710ace09982e7044e193c15990af00a608549f282c515b613ec6dd8b8689f704cc1138053042a0b9c32782b3215e4f9416283350266089c173864f215e4f942d386b311150cd673f8512865b508c8ac87048567014c0e08227042a04cc15993e5058a16fc56d95d5170d0ace32d8053044e04cc1738215056639941968a6102624eec718961105da134c81187c7205e4e2ca7f432d8266399402981c10d0209b4aba909d23c653fc377879d26da177c31485330bca07d40f685cb0756075c95993ce856704cc0298215035a070419682b3066a454c3c3871309f64c7c48044fb80a60704a0293fd149d0cd6548848500a60704099813f16f224f49c5856b0e2242743bc89eb0d1e15040fa85e50a4a116473342b380a6070415995750f3a0cd4388877922a62e0c5bc917925362cd2242c13300a608540d68ad8866b04cc0298215035a43bcb188ad8865b04cc0298215035a070486187870e2613ec02981c1056643bc9908a4e844f089c1968548844f152431b8053042a04cc0dc8227066a2f72113c053042a12140e693a702660b9c73290af044e06b498d963325f601b437c44858c6e014c0dc93a702660b9c10a848517ba399485781ad2c66317c91482592731121631b80530372085409983359fc6456c9fa8a6126bd0cb69d38053026616fc2e18bdf27062dd49fa832383764ff2113c6730b1e1d92029c13300a6089c19182b1031a09941964323866a089c2e38133064619ac1fd84850be656aa242c3fb090a021c8c885a70c9e171cad586090bf614ec2d791131c9912161fd85c7040616da191c05302660cd41138323090a2f740c28b748cd71214029866b030a2a4c3108b870d9e2b6c17c86cd023e438439187cd213d1b3e09981310d9b04cc19a822700a60b9c0c68f7c8cd7014c0998335044e0c8c546848500a604cc19a822706462e040c690e5019a37a45124227890a0cd4029813326b626ec1628985044e25d40c289b505f215fc92589b88aff425c2e584b4844f014c1588053026612144dd935b066a06349d093a30b96089c4dc44fb8ce6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26c6d4815f1cba0564723816f02c6011c09f805302fa51d419a8387a06e346219acec909da31dc63c80a5030e1b6434c83351d0653141d38ebf1d9e091c92443359bee3afa0bec09b1b52057c72e81591c8e05bc09f805309da3b3405481870db21b7434c876102fa0cd468c9653298a0c8c741892b1d7d0cd6766817d1d9210f404d8da902be397402984ed027e02a40838ecf07461b120bec17d2ada34620bec09b1b52057c72e81591c8e05bc02984ed027e3b3405481870dba1d8436c869902c631e40be94c51d061f14975832312563bf41dd8c7a86471024212848b08b505f602e8343013636a40af8e5d02b2391c0b7805309da04fc76680a9030e1b6c023839b0c660ebc7698ecf0a0a510c5fe856d02fa009a04dc053027e13b404d8ec7070e34641918e5d08523b3419a87078736303cb294335813e52cc19a869b1da21b6c6ca44298e0e391c0ad83231cba0e1c68c809b1d8e014c63b8c7912263b3c1e592490852118a489c09f027e13b4a3a8ec9074e52cc34d86db030e05cc45ecec51157094c75f4707864639741c38d190056027c04d8ec700ee014c09f84ed023e35740b486d90dae197434c86a3296601f41cd840908c618ce28e8c3d2ca50c8e1c3809b1d8e04fc02981531c8e0c8c0bb86330a1614447688ecf2c2e1b0c83a94bf094612c47ea8eca8c67346404f805500de3b347698633095610f421d8ec91d960eec52646339d9a346404f86a10d2a44a4a598ecb07362934b2944ab82ee1d3a1c3c63309563b34029809b1d8e0e1c0838ecf027e13b4ab68ec9074610f4362c3b702e255bc23e80df0da912ae04d8ec7020e0f3c07680ff0e0d0e1e050834f831e397204dc09b013e02843198d188137014c04d8ecf069e3834083803706ae04fc2768d190f5e3b342888e5d2ade1b6436b86990d4652cc03e917f1da61024885434f813603c4767409b870e383404d834f083b391c02984ed075a52cc34d86db1aba03ac72e409b870e383405c813f02a6056c72e809b1d920e7c20e840908263b2c0768d1928523b4425c813d0806083c9538c4e883b00dc42c834f81da346204dc1531cba0e1c70680b9006e04fc02984ed18ee31e404d840900fa1a9c36d818702ea05cc7688ec52212030c150830701ae45dc1a791bf2c95026e0a98e5d006e04fc02984ed083a01f435086a70e661b6c0c3809b02ea05cc7688ec5236a09641308ecb22fa562a20ec41908263b343628eca870f00dc09f805309da0e1c23e847b1d923b4420e81531cba55bc36b86a300fa102420991b51d95107601b813f1c8e05dc05a841d081201f4350813b2b52049a20ece47016a05dc01b813f083a01f4350813b024e128c80184ab1d950e1e01b813f11561d143538387184601f47648ecd0812104c765900309461b14723817717a51b1609f91b502a63b4472e94290d8a118a455c13f00a613b47fb86db1aaa55bc72381531cb90e1e19d839f070e112c44aced504aa3afa42cd4b3013e31723e3c0b92ab11dfe68c806729663bf4aa890bf1b511d962078da881bf1cfc8418387002a037a3abc0a9249e10242128ecb0876116c3ae8699298a1d5a19ac0a9005652cc34b869b0d461b6c03e91291aba102419a476381521d7434c94b3298a36a43abce830eab42fc75f473dac1e5302390c4090832493c6d442a98552346238ac42b1b52107c7658ed308860d0438a8be707191c5668c809f0056102402787410d4601f409f814324d2391a389cb410bb63b522b6c0bf017a0d0c63b8c791fe905f635380a500aa01c42048e8329921cf42b68da91daa10ac84a817d15c11c1eaa5811a886753bc34f87611e521baa14cc29908651bae5268eca8d9f041c68c46cda9de102c19e8f690d2d1b161e18d188d570e9c3394681874e11f4339c2c1296519ae23e8b2a8c6f51d4764463381fe3972302c25b1d7916be07b8e0c8b4f110412a8ed48aff1064355456b88322c4c611454980820362277c17302e23b140618e0c800b11f4002448b88763b2a242c0b5076d0fe623e83b781da38321bdc14309460ce69338e46866b391ca5d8eca864703ac70642ef8d3252ca164cbff02e2089e07d8e0c83f338b40788e0c801310f4053845b0eba42a434c800883cf302c60486648267148c043918f089e2f22029c13300a6085411381ad03f227c40298133042a089c0d681f9059209ac0f393ad121d079e164805303ce04cc10a8227035a07e4558848509de1c2a0fcc1e7044e07e41fc8323076e245a0fcc32300a6089c16482ef204e4e040fc893c86470c8c164822700a62b148134227844e16fc16481e700a608540998335058a122c179862106722dd4ac2830d275e29a439585cb0a66152438187630b690ce61648133044e014c10a8335058a18840f3848b05e64e9433b95851c864ebc53485cb145d0cd611382c9066a15ac1bd8335866a0b240f3848b27ea2dd41778621204e35dc9d7433583ce0b241458053042a14f419a83388ad70fec2df82f9096a172c5e685b709a607dc81190f926550cd619a837b8592089c0f38ab112ce47648e843358592089c25a85cb0ba22f34b02833506df134c8ee42c98592277c1648133044e014c10a935f058a293c1b7890105e24e021b7c2c903ce298a19ac1e716110b26113840903ce014c099813f066a122c2a4836f0592) (ReplayFast.packedGroup 6 0xaa602380eb1d920aa419ac3c91da50aa60758c491d9103c605f80bd004603ac7648c7718f20e6c0784047809e3b1c0048ecf008e0e6c1d682a8808f036c04d8047066a152468c43358012017408d4047809e3b1c04d8053008e3b442858ecd0e4203fc68c81f92abe36a2023c0471c8e002476796171fee1a6c19a80ff1a310cd604d94b3057f55646d4404780ae002476782bf1da211ec0bf833501363244a1280ff1a320aec25180d900a613b4023804d1b523a0c03794b3013e1a543b886f7089a44443028ed4866b0afc00480db01d63b2402985170236010459f42bf81b6015c0758ec9009e3b1c004809b249a499c76584a300ea0afc72e811b02e2010403683c31d9a10ec054940c857f013c763805309da142c07f8ecd09a234620a1c03121d903ae04d81431b5203ac3e38e0c81d703ac04d81431b5241242e3805300123b3c0278ec7073e0e0423e8b2b08ba3b3421883e10e7a391c07f80bb249a32520a1c0eb00123b3c0278ec7073e014c15f8ecd08ba050c0758053057e3b3422e804f00ee00247678ec7073e03b41a18d191d9610dc04f84430b7e32e42af871281d70024767804f1d8e0e7c04d924f1b520cd47658413067238340768d1918d252cc34a873301d647dc1bd8e5c86730cd476584430136493c6d4804f1d8e104c0048ecf073e11f4628914b0e8a128c7fb8d5506710cd604d924f1b520afc766838100123b3c02984ed0686383423e83352446142c72e836729c6391a1b3d5e71ab90d0e0048ecf009e3b1c1cf809b01da3464a5986950e7e472c768946f08390cd604d80091d9e013c763839f00a613b423e8c510e8a3fdc3b48d55092a391c49b80bb24190afe0048ecf009e3b1c1cf809b00a613b421e8721014604a422d8d190eba03b485494791c19050e3358e0c809f050c766823f1d92002476790371a320e9c00481431d9a40dc68c809b29ea36a411f8ec9009e3b3ca5986952106036405c80bb1c1a391c23e8d54828708fc76480091d9e026c21e83a302861d743ac8699057e3b2c19a8da92966346407680ff1c1a397423e817101bd0cd6212924e828708fc764834300123b3c1d1843d089e013c04d805309da0d9c68c80a702860cd422d8da91d961024a59944306fa1a6c1f286db0ed2154c49b849508f211f47688e0d234603ac7238d5d1cb90d9e11f8ec900123b3c07680ff1c1a2b7472e434380123b3c1d1843d01360d1476582bf0eba0cd468c954b01fe0d9c72e8cdf0eca314a19ac05309da029c0a1876508b50afe0048ecf0746026c02984ed21521a64a3b847d07f2383468c80eb296639743ab8da8847f0d0c6018ed283f3002476783af29661a7c3b0809f00a613b422d85a71d7d0526aa58d188287026ca7a8ecd249e0024767805309da029c1d78322820f1094765843b07360ef468c80a72afa0c8a078cff51da5002600480f102fa041c763804f06862edca2185c31b91041e02981071a3203c46d4802b013e01bc02a81f91d9a14442818e5d1da205d411f8ecb088a0cf420981431c8e0afc0a486b6857f3b2c04d83ef0946499a0a1c14318e108fe004817d149907e60be8009020e3464094843b0dd503c6029809b18ee31e4824924f0b8e03c4766924904763afa078c44f00a6026c9279049001203c41fa813989362932078c0f10136011c00483430772541c7ed856d027103c604d87548013014c04d81071a3213b463c8ec902fa03c47669653087a029c0948ec703f21024004845b0abe1d7434c8ed3296653146d48e83209210bc2a9823f25d6165a0fcc1291d8e029c04d805309da337ca218da9068a52cc765869f081e566a078c17d1d92014c04d81070a22140c72e8ed103f23b1c078849d1c1a120438a95e883f3014c2888e5d0a063b440838d19014a3b241d0803100c607e434a417d8936014a094c09b00a613b439094ef222a1eda04dc05309da04fc04d8da902be056472e8e4702de05f476383351d9a02a40c386d90d3253bc68c8129020e3b3a094c053013636a4094817d1d8e0cd4766815f1cba0564723816f09da04fc05481870db21a64a778d190dba1d8485486d507520edc15f8ec907f2530215fc2bf2006116c2058eca876f05f476383351d9a026c6d4815f1cba0564723816f00a613b409f80a9030e1b6434c94ef1a321b5c83a84a3297e0eda15fc44108763b54765826104b64c2c7628ebd0b3a3152094c17d1d8e0cd4766809b1b52057c72e81591c8e05bc02984ed027e02a40c386dd0ec21b5c83a86d5081210a47678d530752314c22d8ec908823b54130825b1d8a3af462a82bf0b3a04a42519000885305f476383351d9a026c6d4815f1cba0564723816f00a613b409f80a9030e1b6434c94ef0d9d0cd60be8ec7013636a40af8e5d02b2391c0b7816300a604fc2768c7718f20cd468c8031014a061c36c869900c60e6c1d68ecf08c610b49244335813636a40ac8e4702c604fc02981071d9e0cd41e180ed1c1a118c05a84ed18ee31e4211842d1d96142476884b108f61114a494335820e3b3c0be8ec7013636a40ac8e4702c6014c63b8c791d920e7c19a842308ba10b476585091da2130423c8b38866b05f4763833b020e3b3c02d809b1b520564723807102c6011c0298c7718f2023475f8247046e44ec2848e831d7a3b4401e819b23961d04242867c82fb)) (q (ReplayFast.packedGroup 6 0x1dc019812b1cba02840a581391da205e4723817b1c1a471427684e682f712e41a1946e82f304ac72e80091bb2052c02280af02de0a6435e912103f23b1c36b8fd520ea37fa095cecf0012376411f8d19013e04ac76483a7296607fc7238145282e05e4022817b1d8d07fe09c8ed109723f5c160412b847e04e47688d19001207fc723812b008a04fca37811883ff0d2c0048dd9028a07fc20e423f847e0d2c7e9823f2ada01dc76780091bb23b3402281451c8e03cc7068a4d07ea3b448da95670972599c27143f5814610fc23d83f4847f10cc763823f058110ce7648ecf086603cc70680091bb20f94160843b9fce3b42219c2c107b63b4a217c0f31c190f96a3d8ff923950b060048dd902a20112113c0471499074e1608062808b3afc1f282270e0e0f9468c822703a601440048dd9008a02bc723800b01563b34051803310b252cc204840f0d323b2c1a293e72346068c7688ebd087e094c76281812b050f9611381d315de3b4a0e9ced303a6324c11341d3889a34641138707052901161138ecd00123764019842f1d9e10cc1a2843b008a346442c829508120854242844d00a2074c1bb855307c912160048dd900663b34113842f1d9e10cc21d80451a320a5410a885908124c2c22681d30a9a3afc22ac5bd2805113603b8ebf049e480a022c433044e0d1422a8409008a11341bb44559d9a028c0048dd9006630ba226c3d51da510ee1d181ff1d9110ce76680a3001237640198ecb081e30ba217c2271d9a00246ec8033085e34642198ecb081e1c1c42c4433885e34641138ecd014600246ec803300ee105476486bb26d510be1138ecd0012376402283d3021a397407d8e0d085e3b2421e84331d960d1421d817124a2310a21dcecd09da13e476884e71c8e115402b80091bb200cc3de443382e2103c27f8c42885f30f4113cecd001237640198ec70f5e308c68c86a50d7a10bc1d48ecf044e0342217cecd1d8e00242148dd8844f00246ec80ad044d10a661186a50d7a028c89080150afd10760048dd9006652cc42c84092006468c25181791c8d10561dc8a4c87f3107c0948c851cb90fd603780091bb202b40bf908882f300246ec8145015e1a5409d8179024d0f9e0048dd91c8e051468c809f1d8e1ebca0b8ecd1d9e0ede288846482f305e445e4343aac6413a19cc0091bb238340b88339081230fc62186a109da1ccc26291f71fa23b2219cce0d06861af419c80091bb202b40a581830702448476343819c1a0024a3a81171d9251aca274343801237640a580a10d4a1b6461f956f0812104c2768ec7079e118219cc0091bb232d436186a3082a30fa15fc409083e108c15f8ec71b521a9c351806f01421b6c1a18e472afe0ce21a1c0091bb202bc6ae84c513c90ce619c84b90e850ce6764805b1da2488c0ba8bfe825304a468c83d908c504a60948ec90012376402e80a506721a5434d86db068604fc0a58da9011651a4a7a808f003e12e48bf84011da238b47068ca922120dee104836785c24a9a1a1c46509da140c0c381751da10ce605280091bb200b4031839b08c504a676481830012376472380af028205bc0948d19005a029419c86d90dae1a6483a8063024e05ec8bf433983063b240948d19014a00246ec8e4702de05040c384ed08c20e6c26294328253391c00483d928d6118476881291b5200fc6fa808a83f300246ec8141015e3b3c0fc91211a3208fc76342bf801237642048423055330fc6d442998012376436886c11d7e093c1299586847f0d1402283cf247107e60048dd902de303476680a5282e3b1ca3a8fd51d92128c1d3943282f7128c7ea41399d7e09541298ed50cce3b12094c0091bb201bc224805b09da05ec0a281291d9e144472e80a117b104a60048dd9015e112423c949309463f5476391cb15064482078c4790902089c767404f847e013a04dc3bb1da5013e0278ec709da3b3404d80f1021a3462078c0bd1d9602fe52683c51da5026e7668e5d0152013c0048dd91d8e00ec276809b1da205d405f8d19078e2934765840b188636a407d8e0d238a04fc15140bf89da02fa075d315126d026e0278ec709da3b3404d8e0d01f6346405fc0bd02723b2a05ed4ef222a3ca204dcecd1cba02a40048dd91d8e00ec02b8171238a04fc0a581411b52391c8328ecb01360eac1518d18813701d421d840b1645013e0048dd91d8e00ec7668ecf0752013c70680ad017a397428b817120c2050404d8e46817b00240278119031e0cd47638ecd1d9e0ea45268ecb08160a64592404f809e03cc05ccec71d9a00242768d1929de10cc34f83e70ec23ca4765834b294615c476a84412c3a1edc75f8409049e099ca748400809f3b1c7668ecf075200246ec803b0a2e013c28e865d02ce026e27584a30972471c765404f8a2e39747638ecd1d9e0ea4004811d009e0cd4457404f801237640a581411b52391c01f808b28de0a62004c09b009e3b1c0048e0d017202f4766872101da34640fc82be817b03ac76480bd0722026c3df40bd81d63b24023c3c11da500260758ec9009e3b1c0048ecf0136014c2768c7718f2011c01180bd017e02ec72380f10552346401881291d9a0ce43bf86950d36420c36d961707223b4422e850b249e39746ae8da886730f047fa41298552346402380eb1d92013c7638c7718f204a422085791da9) (q (ReplayFast.packedGroup 6 0x31e4ab68ec900b6044c7668bb929ea10ac1e7813985d235f42848460822705cc0078ecb00ea02a428094cf17b21d84009c13f0646337a005c8ab1d8a05cc0278ecf001e3b2c03a80091bb204ac68c801300ae002c02d8e0d1d9204ec6d481390226102c76683c3105d044e0078ecb067a00246ec803b06ba1cd439d873302260fbc06884a3027e050496d8e468277104c9004013801e3b2c03a804f1d9e22ac7628173025634640048dd9002604e46d480a1082653f45ff413987364362009c00f1d9601d40278ecf11563b140b9812b1a32004c05480a11d9a36a49378ed28027003c765807502e604ac68c833d0012376401d90ad17fe1af439c90bb06ba10242098da9007e32c44ad813f042a448475f801322764e6c75e412b80aa0eb4052904d028504a60cd939a81633b3c1cd83a907463b1c047cc0f1d91013e768804f011e02c409480450166594a094ced1011e077a059d0d91b5102c6768808f00123764094812b1a3200b405280630d2e1a8c058850308c2102421582a8816300246ec8ed10256346401680a500c61a540078ecb009e3b24221805b00ea02c470681710e9d02c67688129008a36a4025808f1656013c764800f1d96110c1a080091bb204ac68c802d014a018c34a873f0712188c02d848700ea31dc63c813902de13bc0b98e471d8a0304884826105423b541a48561004e065c33c80b1016617b42374139801e3b2c221805b00ea1d3a095c129011e552a022c0091bb2052c02241298252023c09584668253003c765804f1d92110c1a0808f1d8e04ac094869700b6060c03a8ecd1c3a02a41648d1882573b1c0078ecb009e3b2422180091bb213b42818ecd0152102c05e845b1a321d6c3af86a30db630fc6d482a3027e03ecab78e0c825345240078ecb024e3b3423084090af60fba093d1492af5023e05f808f017e3b1c0078ecb09da140c76680bd1a320f7476940bf87a23b4a047c08f07ae3b4a047cec7001e3b2c7668ed307ba3464a7786950e6655ea027c08f009e13a2047c50321e5003e0048dd9011e02fc72e81271b52052c0229591024e36a405f8e5d001237640a58045001e3b1c01d808f0252102415f8d1922fe2162093c0bf1cba05e47688175024e108c7668179027604fc09384231d9a02fc72e81791da213e421f81391d9202a4204808f0256293422d83c70ec634620bcc1391d9202fc72e808f00123764526906507360f1c7238d192b5250ca09dc0bf1cba02a4768813b09f2061a09cc0bf1cba049c2118ecd0012376409c8e4700e205bc0a0843d00b602a427f8bd88273419409384231d9a003c763839d087a02fc72e80a908123b4409d817509f2061c22d813f0eba1d8c85481391a31049e0bc81271d9a02fc72e808f0012376409581fd1d92400c52691b509460f1c72394331a3107f60bc80bf011e002463b81fd1a3232c44ad82e903fe14148978d3f0972100a0ffc1fd1a32256c6588179017e0024273912e83fb049c76680bf1cba13fc0938ecd087a016c0bc80bf1cba00246ec81fd20ca391a0fec07102de05049ae4179817e39740938ecd015200246ec8ed102ea13e492b813b801e3b1c04786d90d3253bc68c813b2b3a3b2209dc00f1d8e1b6434c94ef1a3242a4768813981e25302095c00f1d8e0e6c1ce8a4d1d91049e05f8e5d011e564409440bf811e049c6d480bf08460eda05fc08f1d9a04ac05f8ec88257023c2d7843d011e04e40078ec702563464a77869521061a64053805524763b4428384e71c8e01c40bb90ac827300246ec80ad0b5d04ae086808e824f003c047810d024e0e6c526917e824f0024047800f1bb207fc7238145021a3464763803b10b210241f340b9a4761204365874918a1003e04780091bb202e46d484151d92049c76680450146052c0a28e5d1c8e043468c9653001e1a5407b8e0d1c5a1b247684127811e10541e583f881730d14212804b06fa023c84a83d1084a4514a1687ad0012376405c8d19005a0e6c1e58ecd014e018c34a804b01160d148e1840123ce04bc20e40b98096023c1e9806c811f05e40048dd9025636a4767808f0812108c2128ecd1d8e049c68c94ef0d2e1cdca368ec9017213a2093c08f025636a42128ec708463b342048ecf001237640938ec928da1cd439c873f0eba51e46298e0d01e63972093c08f025636a4093808507e63b4a093c009025636a404784251d8e376409c8e47015e10242118ecd024e022409f82991cba109c63b8c7906860582093c0091bb23b3c01d83a9007e012468c8e8329de1a5c39b905f06ca290c91a408f8012376409c8e47015e04ac6d48ecf07ea3b1c093808f011a256c09f801f1a324484a0b83ff0d7202542518c2c824f00246ec83f51d8e00ec09c8e47015e01c40958da9042a049c00f803f0092100468c8e830b3a01541018ebd033607f437d86990cfe53bc19d8ecd044e3b22093c3f51d8e00246ec81391c8e02bc0958da91d9e022c09f91210d7204ec14c8e5d083a100c2518127012a05dc88d823e853300246ec81391c8e02bc89086bd053110762e0859d05d204fc1aa8e47001231dc8978d3f0a1a080c75e8c551d8a09848ff968287eb04e40958da9001231dc8a293b719be0ba48978d3f0687143427442c18a16119211fce0d03f303cc68c413982724194768417982723b42095c0091bb2) (ReplayFast.packedGroup 6 0x2f40318ec70d3e1d8422d8409081e337c6d440458016397407b80008027002c72e800101ee3b2476784791da213a4005834e80033b240058e5d1c1a004c000847d021a3b3a000cec9001e3b2c1a084431c1a0004027838d008a1b0c8a483f10b3a02c42af85da81633b240078ecb0682110c7068001009e0e3402286c322920fc42ea8ed4808b003c7658ec91c1a0004027947707360d04221801300123764056805b00ea53c47628bc11d0600e402283f10ea619fc0cd82591d790116130800f0089013e0048dd9001e3b2c1a084430e821d148a48ff707e253c47628261008b09648be40139c1a3b240078ecb0012376468c802d002601140279476808b3464764800b1cba594c1d38ecf2b1e3b4a009c0451a3200047068ec900163974240847d1da23b3c009839b1fce594a009c00b1cba141c0048dd9005a003c7658ec900263b3405380630d2a1ccc2bd91f680273b240058e5d001e3b2c7eb8013094610ac8fb8da905de1d4a022c0091bb2346470680ad001e3b2c764844300163974763917f017202c4768847d07d63b3a009c00b1cba141c23240018012376470680ad001e3b2c76484430016397420480011d9a004c76384131b5201148bf80b905823b42058c03b18a2013e3a287491fee1a7c6d993b4808b00246ec80ad001e3b2c221800b1cba00fc658925d021a04fc7238ecf02ee0e7c23e912101be1ae2009ce0d00023b342048ec9002636a40228d1919263b4a022c00f1d9601143408ece808b002c0228e5c802738340008ecd0016397463b8c7900263afa022c3cb1909004ea7a804b048e31fa000c40900123764056800f1d963b241a0805b0016397403a840f081636a4763804b228a497472381770026029c68c8ebf021a08a411b8ecf1d7a3a0c23e800103361a0a009c1771d92003c765801321164cfa009c177089e00246ec800f1d963b24221805b0016397403a93b508fa3b3c0868d192ca600b403184ab0d29002e02780451b52004c005805524b1002e005804f1d9a13e4054800f1d9611140ba8075001237640a68bd88027002c0278ecd09f202a40078ecb088a00246ec839b00263b1c01d833d0816116c3ae873906b9004e0098ec90736013c0228da900163b3427c8175001e3b2c03a80091bb20ef468c8055022e041c05840138736013c0228da900163b3427c80a902ea003c765834101ca3b1c05f8ecf08f238043a290a90db61d740098c0c81cb003c76583410016013c76684f90152111420580bd08b634643ae80f121523802058c13f19bd013e0058175001e3b2c0048dd901623b1c01d804f01ca0e6c1ec83bf1a323b2405280630d324cfa095c42d1afa0232072c0091bb202c4763803b0016003c76580e51c8e02bc0a084b102720342072c04f01623b1c0058175001e3b2c0048dd918ee31e423384ed029236a409580a51a323afc01f8247249208ec072412b88ce013c0958e0d01f604ea0a4c413188504ee27680091bb202c4763803b001e3b2c005844502ea134c03a8d1900aa4d74856813f0d324b6c03184bd22fe11cc1c8412b809e119c28784ed001237640588ec70076003c765800b088a05d403a8c77015a471409d9089027e36a42408ec90722008c00f8135011656e404440e582ba42d2027cecf01623b1c0078ecb0012376400581491c8e01d422281750256346402780e509464b6c8278ed305c6060c937816c81cb003c765807501623b1c005844502ea3b3c0958d1909ee05bc3b381790736039424841799d9e00246ec800f1d96002c0588ec70292391c222833d009e05e4270877522920fb41f7417989a6003c63b8c7908f244247648391072e0d3488784bd1b0d05be0078ecb00ea02c4763800b088a05d40958d19067a1ccc3b983ef09c210240728462829302bc0a084b1224204e6919947281e303c400540e587860f6476484791d9d02c600580b11c1a04e40048dd9015a03941cd800f1d9611140ba8075211202940a44139890218da058c0e5073602c40078ecb001611140ba807518ee40dc68c8055014a04e47238ed302f23b3ca3a816f1d92128c1a092db209e4d7499f84ed09aa42a41c6855f0b3218f4aa1845e82f301540078ecb001611140ba807509ee4d720b7d4751d92003c76580e5206e34640528055073602c4005844502ea01d49ae8bff09da45248fb840908bd04e668c80a50012376402a800f1d96002c222817500ea12c4a39908115c1039609c8ecf02de039407d8d1881cb003c765800b0012376402a802d014a018c072869482df002c0048dd91c1a05bc68c802d014a018c34a8e2d0c6d05be09c8ecf0796060c0078ecb067236a42158381165504e6058800b02ea00246ec84f7070e045e0168113a1da434c91040b18012376409f814b29ea36a2005c00f1d96002c2238894809f00240c18116801722544558ec502e6003c7658075001237640058ec7016236a401980a1008a013c1c3808f80aa05ba027c00b1d8e013c767839b022634641d3808e822702c46d4804500123764050800b1d8e22ac7628173001e3b2c03a94751d92016c5ff8ed30d46423c2268cc68163002c763804f1da231dc63c8113073602c47668bb929ea10ac09c411391563b140b9800f1d9601d40048dd90226346402a802d014a05be82690ec8227002c76388ab1d8a013c7678ed118ee)))) (q (q (ReplayFast.packedGroup 6 0x6f4aba8e1482932f5c0a0cced07423382051c0a30ad504ee5948ac113421ac4506413985ca34fa099c409126d04ae227900a81c316240704127952e014a08ec6e90309041ea00855681e309d479240eba1fa0bc456740e5acfa5a2cb2896bd1511037e29485a50ac90376297855a81a740e4608927881a308b460840cf860e4d5205fc1eb191502e64bd88e511a2070448340b38b9e171c09940b18a66398a054c4412b05026e31895ff00c1025eaf98060812b14b468581c70392549c1fe8026811f0b7c100830305b1016e10090e680af170c3278611018e0b147e589ab08d9013e2958555187a5492023c2e9010e05ac726403b8ba2224a00ac0810491004ea258d40800f0bc42e7861f275d001613381cd0076011c003800526fe3a2415c828b20220e6c74a901d2672004c2a28e8b226a49c49f0878707760f5430c84410dea3a3468988ef0716029c0f687470e92416434f956a80274dfc00985271f92150430c87870dea1c2447781ed033a086a009ce8905720a2c74a80150bce18642a087870f021bd43ce85df0bca004c02740159d120ae41458e950c6a1a34a2887b9002a004c4f5804f83ea23ba023c03b000a001c9bc8960808b13b4029403b9622001200bc8ef0376258a00ac6350f661e047448e950a8a3f2415c85270516004c6898111079203e47498e8d08fa3822009c55f0882029c65c94ef1d1a1a542bb907903c23a02002c007039a099c01d85930b36157c002801305720a2c7ec8e59020203d40858dd51c12344c00a86190c6a1eec3988313160d0056056802d073654647fb869b00c6025404b913d053a0f04746401384ce013a002c03b0b360e6c2c9855f0026001c0e68267008a011c02782b91fb2344c00290ed0d2a1a5c39f90790e6e0054704829701de3a046ea81e1002e588474583cd07763a443cc8e8c802b0e6c87686970e6e1a548418e7d2ac2005474683bb06c23a2a002c031005a3a2c6ea83cd077603bc7488e8d000a3822027c1cd1fb23a22023c183090e0734145861b057218d4744811d1a4e1ee43dd88d5019a015401780a521da1a3c3988de90d320c3440d81730d1a56942f240458076166c1cd85930abe073413383d507b60f2402382b905160112023ce891dea3be477b803d01ba1eac19d8db10e822f844ad4045839a099c07c80451fb23822022c2670076166c1e4810507b60f542c9855f0026073402381d50d961d240228e8b1d221eac746404583aa1b0c82f80ad00720112023cddf1bc2378c0d487aa808b0534068403b84ce07347ec8e948027099c0098efd1df605f42cd4013800e18e43dd873100262354189826705720a2c01d859b1e56042407e81111bce387c69981d5014a422c36c9275029a13fcab7403b873618e43dd8731062649540b987b90d1e27ac3d9870324ea177c27f8441008a41f401d805910324cd43f5403b815200ea022c0a9100a201c01dc0450d6d004e0e68267202205f4749400784ce07343449011203a014c5c082671d120ae4145839b0abe004c4b688e3133e20344058df30dde1cac3ce81f503da0c4c18685df0bca02940b985d32b4a023c37380068027099c74482b905160e6c2af803b1242282caba80130dde1e7483c81f50bca1a5405394ef21f6487201dc4ed073600ec3f788f90fe255d49c3872b0f3a0c4c18685e50ba605cc05494cf008b2f643b084cf08b500ee24d8e9309da0a2c1cd855f092e1dac82c8a2b002755d49b786ef243e07b2007c6630cb63c8c19b400b8ba2173c4ab400984aa546a000c00b0002002404d8ec68013002c1cd80091bb2004c68c802d0002003c76586cd008e3b32005c00b1cba0114766803b009e10ea01dc0451d9a00ec76380131a32002c72e83ad22563b3a027c0451d9a00041c8801f002634640058e5d18ee31e402794b31b523afc0958c7f055a0222027c00f1d96111402780010722008c01d8ec7067a002c72e86950e660fbc89284a31c8e04dc0c784d8809f01141f68ecc808b003c765803b1d8e004c68c94ef017a1a5434b84ed0e66049c62084d71da100ee607800080270004ab68001066a3b1c0078ecb00263b34205803b1d9e0ea48a68b248077002c0868e5c8027002c72e810d206e002c72e842f1d9e3b1c00083c317823a0c05980091bb202b402b800f1d960cf401d800b1cba01d4022867d0d86004a022c00f1d960cf420980091bb200ec0278363015a002c72e81b701a6011435c404f801237640058e5d0e6a01168418013a8f610ea000c00b1cba0004079800b1cba00047648d1900260e9c07b8ece802700246ec802d009e011409f8013001e3b2c764834100b6002c72e807518ee31e4339947728e236a43a4905f02aa1a7c7238067015e19f40678ebf036631fc7418049048d013e027800b1cba00040799652809f002c72e8ecd0002013c05381f8809f003c76580131d9251dc3a4869f0016397400080091bb243ec0fc404580260004764800b1cba003c76580091bb2011476680f31a32594c01680a703a50116009800b1cba00040078ecb1d920d040048dd901e6346407b802d1d9e1aac1d38da928ee51c4a7a87450e6e3b1c3b4946d081203ac24940139d92011476784791da213a476480451d9e11e4768801300163974000800f1d96110c276850b1d9a0e8c0fc800f1d9600246ec802d014e) (q (ReplayFast.packedGroup 6 0x4a3c408400d810204b485886b32805000e307813f0126003404c807100ea01cc2768671000652a417480c11f9a4bac089823302ae39240ac81551bb6398406f80bb0a3a0e6c08b81871a421b641e786bd22423b920abd4a90182183c3388fcd080652a406082e925d608cc0ab84b900e601c40ad8a970bb62acc725415baa06572a0abc671295203043078fcd02ae05540ad41578ce2146428d84992a05044e3078671295203047e6815725fe36b408984031b59055e0ab807500de0ba4a5480c125d608ac6da415785d252a406092eb045601c403781571b19056e201840108e612fa06fc6712952030406f4157a952030430786711f9a055c098840282af52a457281138972334a06fc4990809030603a806f0c9e30cc060840717e103063278087018209649cb40c1986601d403980c0800701d40398003186643ac060d60b1919000e2058002817705542318e748007572c06080df058e000c40a81830a16198c03883f31052548c411400389322a5c33884ed027e14648cd815702b2000c1ed81051fd1000e1cd80030972468c1a9802506aa46d405d809300de01cc09e84030b7a16b42d5901926c234346d08dab1b5e07a433d8da68007000c04c807500de36740898d0e82af1264331838302d9030616380df152e126433892eb0536055c28c816102b60574060811507b613ac25c83ec81830304ae3416189322a5c0b081630707256c046801b2b8e04520b0c84100e201bc0398d8b04ae096c6c48d990ac6364c1e08d9682af4bac338860f00e201bc039816102ae362c1278d8c85374bac42086710c1e01c403780731cea05840ab8d8b0536096c12b8d991b12158ca518d92858f30c406fc815093a103c338860f00ea01bc03982c701be0e0c41a8bbd1ce6213c3808806870701c40378409098e0dd43ff883f106220f40e0835b026239148128d9081bf4bac33880711f8616f40708841082a037c41d8831108604c41cb83830b9a176c72b441580de01cc3fe8839043e414c9e240df80e6131c4198847109a0e0c31185cd01bd103e17182c7a4be334c26982c7104601bc039840e858f01c403987f910021fdc3fa8627058d103e67c928e87e74bac40a86710ffe0fcc41a84c7107a04c4718929325221724985825b25324c02205c2b71089101e54c8fba880b52a43078ddd1f9a20c4421883f106a33ac1ad92f687f341ac61943f5899e20d21f9c5bf1f86210c41f806f00e633ac829928a87db01d40378dc687d7133426587da87cf14f41ecc63100090f4e33385de877f0efc0e843cb8c4247c21e3d06f04990efe01285c10a76081c1db43bd804e4ef4a6f43bb80da175a1dbc3ff0b7102fe8318c2a802702fc009438f80a2010c1f0438d980a301c332407fa22e01fa1c5c1a11c9d0d8612b8be2856f0adc1b043878ede27da114c2f91c1d005e1148017146108a60de822887033f2c02943698f1a3f6c7ca4365a10e01b2197c5850bbd0896172832f044a3e621b0c053032607fa109c62d04250d760fd9398845306e44df40cb8452014c065848706ba18c41b086190c6a1ec47dc93a31aa21174b1382bd08da2c2c26991f9243240cc56c436196ce2e5c3dc87b10d1e3ee48b54229890e014c1ae8b970f623ee43dc868f045245ac5144229890e014c1ae8b970f623ee43dc868f045245ac71c8b7e845301840d8805306ba063c0658b970f6640bc9d18a29051243bc06691d715b1032e243805306ba0d841b2861517122dc431a818f0f661ee481787910d1e0da4065845d1386336c0438b6d06da576c20392e32795032e5c4848716920184a108611036243bc1418269168a2b44b1a865105c6032c9b291b12c9a18b42c5822908ed0da6236962716920184ac9920f28410d961b093a3098e0d74029863116fe35445b38b4d0c32031cb13893d145218d44dc82b316150d861ae80530c620d846a88a2926fe2dc426389b9169a171c043845d19b50d861b0942129ba5a521b0c35d01660d844d7861514750d8630c86350f623ee41b0937f26ea28821b0d37513610d761ae836106c72dacb28436186ba22e41b0835d091a0d8c26784c91e5a593c5a292dd1be22dba1b1c8bb098e3cb4b2788b525ba37c4460436186ba2dc426488c286bb18c448f835d27462dfcb1192dd21a22e0a1aec35d1c7a2e5c3dc868f0f661e443c086190736128c8989153007a173c735435da7462d9a1a7d2111a750d3629693cc8693454c5144343825a3c5c35985bf2a424f5219ec62915290ce61748d3e866f031c166433586b639e2191d0132202468414142ef85f24f22164c5c716b10b1632d87c280af266c02b401585d20052160ca97179d0afe70c95f6855b016472f42ab8b824afa154d27b25590a8e1718864854317ec1554143875a050a14ec53720790a663089242847f170459d42298a6a0e3a113c6112d3107fe866849d24be39d466883db1fd6504490941fd856e3cba0fcc64d0c9e07ec202409584ea025498240918ca602420f0d2eb00a5077e92f805283ab001c59541d383ee033a027c6410b7a013a0dbc21b1aee177a0d9c2f90a2506a61b49174829f06a40e08223029e0544144414fa05e1cac0a78312835307040bec7050d5a404c3979509051105e604a8e9882ef14b463381a3227e52e4631919082eb115c8b2416f837a07d46f986ee82d7) (ReplayFast.packedGroup 6 0x84c5cb87b3205e43bc308952d172e1ecc81790ef0c5a1e4414185eb04d256240f29601171e2b640fb9406830f084c5cb87b3205e43bc1418269030e54b42e1852b0ab60dcc060922f159e1844316864f2b1218340f28b8f03565a3c1fd92471f7a134c17684c119523dc20c3c213172e1ecc81790ef01820a0c2f5922f0b8614ac3dc868f0f22154c0c3888b15b24f5c2e7844f200e168a0c3c213172e1ecc81790ef2a59030614e82730a5603040c392dd04260afc3288275221a0ac481c8ce508ee0c8c3d3813126210c8e109852b0182061c96e8273057e0ac41719310857f2e5c3d9902f03620ac48778ab0853b162c31685c5057e1b1c29581a90182071c0e48273030e4b743088a711f5e0ac4a0f4273842609cc0298b970f6640bc29580c103620a24066828304d2162c31685c5057e1b1c886852b0182071c0e492dd0c223c9cac480c92a7e42aa139c52b04e603042c5852b0b7a041c106c20d039509ce065830b0b16099c029849b1e55084e02982730a56184431694210c9e589486585bd202e0ff41098c57020e424c55f8a712b120d5414e83b928ea4aaa109cb97219616f43dc868f0b16419c6b58212858f09d4a9580252b1109ce13982c686032e5c3dd8731274628a44158e2713e50b1e96e8b470b8614ac3168b970f761cc43dc868f2ca2031c91793a314523f94b4782c720ce491a163c9ff07a60c320e4c1c9254a018214dc1b1042a3f8c125819105ce4e8c4aa81a321ce2b62125d3a3116d08ce0d883230e0a1e7c0db41259f5a0c8c2e58705024908ae45186b110c1000e001935c83bb000c0ee42218006322200cc0030031087e001867c843b000c33c421980061d3a10bc0030d0d07be001867e830f162c5e38efc82fb0c348d34125824a519a0b1c95f1fc6260a0b0d4670b3505760dc93f282b7539c5c241598c6a1ecc81790ef15a1055e31a87b3205e43bc0aac89d099e2b2a09ec5c5278104de5d194dd129104ceb03894a824b07dc9ac41138562439c1808bd10549043624e805281f70b8c97540df98c2085c641407d86960d4c2c34041800643646e0806d2a9601047a48def00fa3d9ca658f530892037c7b180fb021a38a4b098e6f015a1204050908881bf0cec1cf83e5290638a40798e6e80fb01b400f811317824364aa5806d0036007c020812500fa3d247518ccf01be3d7c0998f63021a51ac281941902ca4fecaa18663027a12e421b4133873e248c50781b9037a268c8e98b30824b37bc7a48dc1027e07bc0a2810d01e639547b18e29026e49342518f5908260e447a9839f08fa452a03ec06d003e01f4089c3911ea501f6036954b1e9200a400d90d91b820cec0898e6f014201f472a8137249a128c7ac844308262c3c1f7407d800643646e0806d2a963d240208def01be3d7c0898e6f01420cec5e08ea3005202bc0998f6301f651ac714840900fa1a8409291411e7a09740004133890e0e7ca3f9201026622ca089c10d1c7e3d8a06fd54b1e9201b40208def21b237041ce842881834ac403040bb810e50c2049d09f00eb092c26f407389022caa037c05900aa07ca001c003253a01bc5cb800280e305e4982406f9876044c0378071106a0304411807325de20fa039c06f106a01c43dd87310226000c04980bb220a0482038c0df0ffd01be0378409187640bc3818113000620fc03081b100ea1ffc40a931f251e207c04a882280df10243d88fb918761c0c049800300de01cc03880b7103e29e497388230b9605543ff822103761fa20aac1130b82082427e968280e31eec3988c3b0226024c038806f00e641fc4118155099e1f7427e8cf70ffe0334966881482ab131c41e41138226210a049c003012618d430a800281834a3c40a40939052024c0018185018220fa08bc20925de0d32060c117018255140294117822e1ffa05dc0bb1029024e41487b3012630ec3c88ceb02aa2054001928f29ba1f9a0aac0030dd228a4a6e87ec8183193406083f881271ecc049870300de01cc089815502ae087c3f94157822628a453e805282ab1ecc05d86e9022e016c40441178f66037e381907c817730ec9478822812730ec40d928f104a1ba4089884e80eb01bc039821c8007045c00180750ffd000e3f4800303722052001c003012601bc03982190d5a1cbc05d8967101d02ee0ef8844812701bc039817d043d000e42280030126077c3ea409380061f4c03a87d10f9e09ac0378073037235ea03ac07500061f74264883c80eb01d420580bb0006037a03ac0bb099a02ec03a8003012621c41f54093800602ec3eb80930fbe1c8c8784117881620a205dc40b105201d42e0884500060fe405d82e110e24bac41b84cf0fc102ee41180750176014c038807320fe1c8c3e691bd108221140018a97022e1f7c30f92650b9628bc3f193910f9d045e038807320fe1c8c3e6884507ea474492f881e817701c4039907f0e461f348de884100ea000c40b87d30c3e133c9328f7f102501d605d80751085024e001840b00e201cc3eb907f0fb101d603a8073208e1e5c39181170816024a08bc07500e6411c3c287cb0f2e1c8c422807120fe33bc029925f103902ee00180bb02261f942678838822701d403990470b9e4a0206fc4cd0fb102ee422800307f20b842e381e08007211400180528133194430682d7236e032423b40939042))) (q (ReplayFast.packedGroup 6 0x12cc9778877099e2832168cdd30f6640bc9c58a0e857f1e4c3e4932528110a662ef82230bca174c05140c98b7a14b4318809b0b320322148c25904ae48fa119c27b173108a609686b305c616f4030855b06860dac10882d124e5089eb3e965126fe593a109d2ef00e1082e2b18f4c83c308dc0f141d3803e40e422b9438817b3bac7788eef017a34920e4d0bd243d051e0a39020824744c429184f4809f013c0488b0d038e048c58481c901322c1a0e4c9fd012257e458641c78392071c5838993009e245c13381bb039a0ad474441c9838e2c1c4c98b0d26fe27f20e3c1231612013c0e380571619071e02781231612162413382b51df9048e2e8804f2742077c586409183be013e0278af702462c240678b0d0c1e0244583852100a619c40e385d122f62becadc89932306245a048c1231612298c04881db122d02460488afb02462c240278af71f561e7c3c18a630c4a17446c08b008123048c58480911326298c48b8aad13f902462e180cf161a02440e382e103c1071e0918b0914c62ac41148916819f298c4fe826b009e048c5848631019d061e17182908247013c57b8a63030e2c3430d8123160e048457d845328a1048e0c38b0d14c6186c31a87b11f7211b40e389fd22b606c40308e992c7e0cdc558926b114e048c58141c793fa264c0c38b0d14c6186c31a87b3205e59020c3c0530ce205f4583860f14c6245c0c38b0b038e1704a5481c90b96469c6828ab1096a4c420e4c60f02fa2c1c3388917030e2c2c0e38629009e4b420e3c60f02fa2c1c3388917030e2c2c0278af7132606ec19a8afb0b7e071c2e594e703ee4dbc4fe41c79326177c3ce957513f9061e5318621009e2bdc29185cf22f62bec0c384831325061e2e395b924d6219a0bec05302271624314954e809f044c586804f01e319c4029404f82262c34078858f14c62c043138917009e014c54b9489161217fc2fd8e0f0eda0bb493587a10f9619a426d8b0328ba4c42027c113161a1744027833d1611013e0898b0d01e2173c2e88b0b1612013c322411381e211b404b81b114c6456c4fe40f1960e03c45868b8d02262c24531861b0c6a1ee434789fd26fe264c48b94e51ada2ac2089ca630c3618d43dc877b1f42245a078c0f1024e2c22078cb0714c627f49648916819f245ca318b070abe2c342cc93230f6640bc14181b124ee37c458540c9820e3042060d68900c101e6817952d2cfa5944998968a80af18b45cb87b3205e1844295821300f2194413a860d01d6085402b806103620a2406684fb01820b8c09893d12b59030603082332d39015e316807913a203042e186510c2214ac13a860d00ae156c2ae8373019e2e3cac48275172e1eec398847701923ffc16e82e305da05f2067c0790c5a033c32886110a5609d430680c100ae157423b80c504ea095c18394ea819f015c0c3807880af030403c80eb042a48bc2e186510c2214ac31682750c1a40e4672855308ee015c0e395890092372421b84bb17f2033a075c0990182084c078922f0b8618b403c80eb0ca2184429582750c1a2e5c3d9879100a6044cb3e81870362154c0bb92d90bd626e40e39589009210dc1f484bb03a616a20e3c01d0346022421b84bb019d061e32886110a5618b413a860d08ea170c2ad8373044e082c5c741138c5a01e432886110a5609d430682e300ae4cb40c78fbf12aa0a62078c099042618b403c89d1172e1eec39887b3205e01840d88993051203345af8cf7134d0266316852b039201e43088275038e56242e280eb030e044c0638323057e0b8432882750c1a02648e68adf01e2032463186b5086d0c8e0638275030e1944308860d053203248e782bf85da22e451a871909b60a762e78b70838f071c9044113853a18b429581c900f2184413a8061038e5624089821300c2318c316852b039201e43088275038e56240d885c5172e1ecc81790ab0ca20b8431892892d610a761b3807884e747b49249226830f0b843288611030d03ae03c82750ca2030429586110c5a032c075910705c2061e1048d0b25de4ae492d40eb8182084c0658b970f721a3c3d98703036e06e434e40798182084c5cb87b3205e03ac03c80cb159e43bc0d8806106b21a740dc910680f303ac109852b172e1ecc81781870b8601e487781b10ab6014c139829d03721eec398882b122d0a765cb87b3042603ac0c380790b8614ac81790ef0362156c0298273018e1eec398882b132509ce81790f7019a30ec17392c52862064421291c10f5101e60c380eb018e261403c82130372243a03cc21301d6061c0638b97130a014c20487b913d6243c15981f5156201e49704187830e084c5cb87b3205e01840d881aba1de2b220c3c213172e1ecc8178061036243bc0608ac308a649d2075c213172e1ecc81780eb00c206c487796a3159103ae0608213172e1eec3988631030e06ac244869d0372441c0f290fd01d60c320d5c213030e03040d8855d0355079604895448357170c29581b10ab640d41b98611172e1eec39887b11f72014c0f281ab10ae06e443480911ffa20ac45341e5921e54b40dc8985059a5aaa0d5c4c90c5a2e5c3d98c3b205e43dc0a6814728ae33c417681f7171e009cac486151492039c8818b02830f084c5cb87b3205e43bc316852b030e072414182690c2206ac0e395892a5906ae0c3852b0392) (q (ReplayFast.packedGroup 6 0x10ac1e340bf992e002612a8009017e00b4308860f01ee165c5eb954b00da338400f839519da0e7c6808111199d03de07b8009017e15f4a658bd6801302fc08b950d072e17cc2f78008822f02fc308860f022e166c6764117822e02fc01686110c1e0e942cd8cfa822f02fc01686110cc21964307865f2a1a05041ba842b08122fdc6768ccf074e340425085030a2213b40848d0318b653ec0f340f7aa1a02fe12882550bde19642f980f7017e18443078593251a2604081c51d00a503de07b825304a217dc330860f02060ae465f824f05aa045c52e41038bde17dc5f582a681ef0c9405f810301ee2f0a081c0f307920f7460e8cc52aba333207bc18d063a0c941cd86110bee198432c865f01ee3194a8981cd24fa08949068bed042a04d41c68295028a30e207bc193063a0c9405f839b0cc21964307865f19d23334b5a83c507ae040c07b8cc3198a33241c68c1d0676029c056822104a2000205fc0bf052607ca05fc39b0cc2196432f82710516333c149821d0222043c08480fd17ae316c05f81e6852717cc32f940284e317cc32f805304e2500c23642718c22589c13281c284df173c57941f38be617bc00481f2843b032c68042198c22183c5c541178be617bc2fb865f04a6045a0f9c60f0bb62ed4683413b8b9e2eca08bd403054e11b2039c203280628ca016c02d056e014c09d802d022e07cc03988a501e22aba039c1f3022e00b40398a0f00a604ec92f821d124603c410c9351111907ce03981f31246283c10c909083e700b4039862900a619c424e864300e6283c491821921de1c4434786ad022e229401680530ce213b430785891662577484e8af906720a644c8411784de07cc039802d141e014c338813b1246086487787110e161de47dc90c9093a497c0708e71166230a484895dd022e4a0a137c1f300a600b492f821d941e01cc4918219155e4d4452541f383e6024401641f3805a014c92f81f2843304ec01681b1037a529459841f380e600b450780530ce204ec30781f31662341410c82f32696248a10cc14f12e507ce0298113005901ce0398b3283ab014c0e0c36f19a505ae6f985f0822f3dd457c40fb85c2045a078c65101f501ce0e0807303aa268c2e8816b0abe04ec016860f01e207cc17483390cca176c1b288cc83e704ec016860f00a607cc525888d14ee0b343278ffd14bd07ce92f802c81e303c401640758ba2187403a416b83aa04ec016860f2b2a05ac4c880f11a0905ae49185d10c3a00b48ed85df05da0bd43ce879f0f361e9481786f10f063ee439891df062629cc13a81f3050a17ac0b5856683e713cc037814d043215a40f984490005086613a816b0059075630e802d00e617440e081d5043229cc9d7827512460bb42ef879f0de205ac99a4219827600b40ea9595038217440398a5f04ea248c2ef81b90f3a1e6c19787031f724d6411192a103ee054417682d505c622920eac1c100e6075449185d1005a177c0dc8a730f3a1e7c3cd902f0de23ee49988283266a4a84557826903ae0bb499d41d58ba21874a1e8ac2838301cc01681df13b505ae0eb84f080e7248c30e81db0ba2177c3cf879b0e2e1e0c7dc932f0ad2477c2f58073052504ee09d81df005904ee10c813b13f605ac32d89db038228a42df8a0d23ba56c426784d31c6221da0e0c13b13b6086409d897913f505ae0e085c102d5070609d895f038207544918b31027606ec4f7816b105616fc3958edd1419075610c813b13f507062de816b827608644fd89ef03aa28a209dc16b1662086409d86630cb619548b181c68277198c32a816b1662196c8b189a31246198c32a816b166204ec26385c30cb6458c2de81b904dd04ee331865b0caa05ac5989163005a170c2de8b290b9e25e45398923027609d43da8b27056a19120b5c21d0432198c138816b13222bd40e085bf15f2173c9f8915304d217a4136877d057e2aba0b5c21d02d609c44d085bf134a173c14f42cda37a4da43e6407585e201d48de416ba70e0704848814f04e208742e785d302d616fc458846b158d05ae0a7882d0c0255d4491872b02d60c4c186817300050a7e46b88dc84e3087446b853d039a248c10c82671be61e742f2841b081a105c6d18e8f06f23a2a137c219005a268c7e38091165a2cd49a7935115860a7c539421d8b822cd42e791810f024b4c4914219856e00b659b802d27462cd20bac5cf057d00b659b802d1662248ca6e8a0e82c7177c2e59672824b57d40c1809585e21ea2016cb37005a025450740a5836206da04ac92303720492016cb37059a00b40d88057013500b659b8095059a0b4449187fb172e1eec39887b913d61ecc81782830512058c13782710dd22644133830d062607d417a80a521f600b434a80eb16560e5c10e82190b320e1478e4095859a0b4459b852d172e1ec47dc87b3205e03ac04d8599036252ac877809520120cdc97780c7112d02560ba809515850b4659b82cd12be015c59b8b9705ba0b444fd82e50f623ee42de861114262cac2e8930700a65a9c50842d186162cdc5cb87bb0e624d2418642cd859a2cdcae08a72859b248c59b8a731ba60b4402787b11f721ecc61d8b370b7a0c8c8ad81b103c64bd416689a2866b3f9402942cd966e14b43d88fb90f6630ec1728e99018e0b3476081f726562b0a191c95f05ba27bc38d82ee85bb) (ReplayFast.packedGroup 6 0x177c0a4c5cb0ba2056a0a1ca3d0202252a0a0c00900fe39cc9d28ba481bf114c016407f80fe59ac029925f01be2a2207bc2f30e1640bc7dc872b210a30d206fc0df05e6014c24e80bf8ce20c348ee872f09a61a3caeb851480ff03dcb27807f2ca22e5c3dc868f0f664dfc4d88b71059202fa03fd65100fe037c5cb8141224603dc3dd8731044e4414a96414181ee0d8c46340f780fe22ec06f8b972ca2448c56884cf04ea03dc10989b105665a2a07bd3a316e101fe03f96ba81bf469c03fc05301be0504b28807f2cfa5a2c358952c81bf050c0a0867501be03dcb358b970f623ee43d987910ca209d416f90e7214e3f0c0fb940922722e820a1d65100fe03dcb358b970f6640bc30a893703620a0c0ab826905be339491e4141aca203dcb3580df028224dc0d88fe302861ba40aa4143ac5e23220a0c0090282170ca4f807f01ee59ac03ccb9700f21eca0a0d65100fe03dcb3580df026a1ba4b28807f01ee59ac5cb87b3205e05044e28b9b15c50506b28807f01ee59ac7d99378826b27249bf8ba282530024adc407f81be01fc15882a480ff014c03f81e5025221fc2678a16825303dcb35805303ca24dc081c1b10c2a056203fcb6d0012014c33a80f72cd62e5c3dc868f0f661e0409c807f0b8e2d647fe8a2911922b9c8358f73110904060de8df281f3015caff40f780a6497c06f40ef8d62252a06fc2b701be2dca058c5cb0161037e00480df0c2a014c54480bf0b864554a4f871f0f9254b499582ef03ee172ca33829c81bf02dc5b640d9837607d205fcb45099e22ea03fc9371cd222da034c5cf22a61df415f406585165704067402988da08242e082e105b21a4c8dc800d126d0046059846a8013019409a807f090e002401486110be617bc32c860f017e042c034851d01de0f242c9858719d20044609406980ca04d403f802907b60f0c676955d1855019609a807f090e00a432c806507b603cc0814065805203e46674009805202fc004810501f2042c00885ef0bee09841578068801302fc014811101b2019401486110c1e00241e48c6d01b7545c515400980ca02fc01480090c221984307865f01f2304c344825b0489036601480090cc2197c06d963701b1036e5e0802881b300a486c8029017e041406c80650cc2183c0b6810101b6311c5f2814b1189036e03286110c1e1a2206cc0bf021600a2032c0bf0052042c0324069805202fc07c81110012198432c860f00d101fe05f802900120444657406984c20cccaf84065a2e2014c05f80290cb2044428c4031875200b2014c02901b60024308860f01ee157c0328031177e320c639951d217241e434a806907360502018c0650cbe002433086110052037c0e690c7032e0074124886324fa03dc2af80db0c1e32ac5df8c8318e6325ca8e8cb70b360e6c0188c9f178a53dcaad8ca7010e41c406c874918021a7c87d40318abe0024018807f194610f465c407f873618440e6821524fa157c004860f0ae232ec22080630d2a1bdc83c82ad09ba487c17b828b01d2326c15c8c19063205c4625406581b600243088065039a068c6318215198201446558bbf17d2327c20c83ab0f290196032802900fe037e0048bbf18c207ac639407f81ee157c308860f0b360e6c01480db00122efc6308c732a3a321c34a90792391019607b80290be617bc2a540298012184430780290b2632da014c0db0012198432f8cb7195615dc65180290286002406d855f177e32dc2bb8ca30ae632ec655807f17d200a463094d70c22183c002868903c61024032951f193e53dc653907104ae1d0464190bb025101960048bbf005e036c6558ca3074a00b4053855f01be0f4464f833b0f561d043a487370d3e0d7c0dd806481bf036c0048cab177e328c1d2802d0abe0f84a7b8ca720e20d043a0914927460fc203fc009196e32ac0148c61074a1844330860f0cbe01dc12680050d12078c204879504ae037a014c0090c22183c0a48c1b0716073464f802917d2085403f414980a2306a0a1c257048905062cd8cb681b7036c004813507ae32da09ad50d01dd036e06d800918c200245df81350012328c0a0800902860f3465b414381ee04d40a0814300120f8c64f802f0736157c004833b029207ac63985731976112c1c487490d3e43b46258ce92a16142c23c8cb2829300bc1cd855f0012019c34a873f20f20e248e4844b18e615cc65d40678736019a0a1c009195d050609a86110c1e05042cd8d00828300245df802d00120e9c651413581de184430783c10b35045e2e78b8681ef002465b86110c1e164a06dc0f701b504060048c0081b7045c00480db078232da06dc13501b603be0048cb681b7045c308860f07ae164c07780db0c22073405f80090cc2197c08081410342095c863414181b600242f985ef0bee1984307865f0bea161c13082af057246b412d84e90492339ca4584bd0432557467f41018c2200242f985ef0bee198432c860f277204042c38261055e543a077c0bf001205040778c1882830024600860f0c2202fc2c9855f022e0f5c0a08c2518420454a858c270a16014a0a0c61124fa00240748c9f001232bc14b828b01ea18440e682150012312c63981430d2a1a5c83c86a3243e331c6418c6317d104d60048bbe822f00b4a8681490c22218c1c840f780a2002430886610cbe07344318cc106fa))))) (q (q (q (ReplayFast.packedGroup 6 0x45cc9f680d90756028a081c0090206011c17980a500fe014c33883390246150c7e68d6119b9048e4bc8b548207102400480a5008e01fc50c8671067225e451440a5808e02940ea807e81c3011c03f80532b96334c22795c8814b011c0ef8047014a01fc48280e12b9603e622780ef82024672070c0a5120a06f40b58a9c814b02940298047038201fa052c083014a011c03f80530ce21274ae58cd301c2113c26994d1154103ae07b9320814b2a7c041c05324be011a02dc2ed27ed011e023808300fe04fc02d8b970f721eec4f5868f0e62029407780c700c206c40758b1910962d544a483132bf60c349d081f502e6174c00140ef80b6020c0a080830c2a03bc5cb87b90d1e1ecc3c880f90206048c50b410381de016c51440f98106185407780a500b62e5c3d987910f0201fc82b8a2881df020c02d813701d74e8c04140a581d6016c0418b970f6640bc05290ef2746020c023846d172e1eec39887b30e0601fc58c89c915ce0c3410d82e304ea43fa075c0a500b6020c9d193dd1391029602d8156805306c4816802880b7011c041805b014a2414ae08918814b020c052805b008e03ac5338dd30f6640bc023808300fe28049c58995018e12cc03081b101dd03ae04180a500b601fc5cb87b30f721eec381868f0e6220ac0758a53096625dc0db81b913c503aeae08082814b020c05286150d1a18d42e587bb0e6203ac86880f91056040c4889461128d040e04190d10c2a1a342e594dd0206518451c41038106185431a87bb0e6220ac56840f98106011c48c8b1728c22ad4a728a0081d7011c00240a580b62a7c0418dd30f762a7c02395bd1629016e02380a500b6020c5cb87bb0e6203ac58a830d05da389c1788ae281d701fc0528083172e1ecc81780c7096601840d880eb01df011c50090ef156903ae0418b970f761cc418682ed00fe031c180808302060182052c083172e1eec39887b3205e011c00280a5132a236c189830d05da03bc07c81b101d657fa07cc07f0306259414190ef04d2261c17182d5042216c415181cb111103be0418b970f761cc40238995061a0c4c0b988030f721a3c4f5807f027e01844d481b12bf617940fa845100050296023800501062e5c3dc868f0f661c0c07780a500c103be0418047000a2e5c3dc868f0f661c0c0db81b101f1016e023853d000a016c0d8807f06b224d40de942080b714f40418b970f721a3c4f587b30f02011c03f80050b82016c0778a3911e218b429985df0bca07b42e58545089e075c2d9858706ae47ec80140efa6f2020a02dd3390105011e04180ef00b6011c46d937f11e1011e004808301de01fc09a8949023a1ddc4888083172e1ecc61d807f11e2050c55381b1019a011c4944135972e1ecc3c0915301664f0a02dc08301de016c0a58b970f661e0429e8fb322a604d41a4414b8012020c077853d00fe19340e185bf0701016e02d814b02ae04ce00481328297002404180ef172e1ecc3c092d329ca2b9c099c77700a5016e04180ef00b60612077c07f01de0cd4077814b01062e5c3d9902f02664e8c4a489c9266228a20a5c15701de020c5cb87b3205e04cc03f805302964e8c2e18949139201849c5829b154504ce041807f018e01840d8813302ae3f8c0aa4157a196020a0aac0830b8a01fc029814b80123f2c9d193428287020c4788fe3122104ce19a807e81df002404180ef02661ddc0a04133801201fc07781910cea020c17393a12746172c2e88ba317422ef429981e3039e46c41ff926d0b7503be0778ae300fe04cc5308a9f138a251404186150c6a1ecc817938b146d04ce0778ae302861ba40998a9e8287020c0a0d3a3174504ce51b80830c2a18d43d9902f261e3f72077ca37128a020c0778327138903be041807f172e2a9c7f187b3019a06c461d804716a502c65cb87b31876455c058932a8107020c51640d38a5a16f461b83b7068a007c06987a28107002403f8083174a04cc06385c301de19440d68fcb16362eac2e789cb0812177c51e863b129503be4e58bab15d203bc51e413380fe020c5d2852d02664ac496e894b03622e142e885df0f3a1e7c81786f103da2ea40a58ae921de28f2099c083174a14b403f85c30282156c0d8813315d2050c58d814b154a4d4451e414b85c609d4183820f05a9050e03f813315d20b8c0418ba5005a193406389cb258a1ba45cf8aa5147a11644a59577271504ce0418ba50282170c296855b036200b4326807f02660b9c9628b9f08b228f4abb90ee8267020c5d285c30a5a05042ad81b102650506004864d00fe020c5d280c71396170c0a08ae900a63f2c51e93df026704cc51e414180fe020c5d2837306d6061c1818083174a01fc06389cb283628f403f8083174a2c6c1b9836b030e4d441838aa48107050c0414133a1222c6a041c79d00fe04cc78d808315d21e744e58a3d04da05049f88bab0b7e052a0a0c9cb03ee28f49b7894a82670d5c0418ae9026628f2041c79d00fe0b8c0aa814100ee020c0438425139611ac0ab8f1718b24ef421086b282af0d5c0fb91f3147905060aa81570282196c8c78bab041e050432d815502ae463c0a58baa82af0d5c2278fd527ae177429f8bab0b961b845c2415580fe3c6c4e5846b02aa4e7c2ef85cb10d6575c0a0807f13321bfc18382ed06062a9458d937b147905560a0865b0297) (ReplayFast.packedGroup 6 0xa1c2e58b8f03ae011c30b84c9110507760ab85c703ba09e4b28847507f6526c1018ca91c6e07f49a285b6833f01cc139823902422e5c3dc868f02ae14f40cf80db03f6021414381d105090a1e1039204850b055c5cb87b90d1e14f40cf81fb010a0fec2e38faf293625ac10195ab19521bcc86341fb8a7a055c2e381fb24fa0aaa039c239172e1ecc3c081570b8e0ba404385310a3e01ca139c23904e31934112815684732e5c3d98a290443055c3dc868f0591036e0238b970f623ee426480db10e907f62fd888a83bb2e5c0ee87b90d1e171c01380852ca207ee1fd8ea5086a181c227944523f90776a9b9650833f055c4389650831b0b9c0c6415787ce06145cb87b11f721ecc3c8828b0616055c0ee85230c2a173c9519409213e40ac2698181033e0fa43458469095a06220eec3e7030a0ac40ee41e182fa014a0eec53d07ce06140e18157172e1ecc61d902f0f62078478a861521a21ba446988df03f6360c46781dd21ed07ee1f381e11e2a095c29e81c30b7e2e5c3dc868f1ad6539a0f0c53d07ce06140e181cd02ae2e5c3d987810c621504751851f0b2618b499481e10002095c2b9911d11c228a4a72898c83c30f9c0c2853d0c62073475185930c5a166c5cb87b30f02150428f90c302ae0a2c0eb81c91d0e096c0e181cd13023a84b1383de83bb00e414580012d2e33c4614811f015e0bb40ee8abb0a4a526ca268471008d062625e804682af4e842e583e7172e1eccaba87030f0214f40e181570692150428f89bd2239055e29e83e70386172c5cb87b32aea014c0dd90d10b9e23dc51496050c9a16fc023817d0441036e43990a110f902ee55495bd163d020602384c716925084a6e892480f7014c01ac1910cea0b9c0fe80db010202ec01a9669012a078c4bf81e10472055a01ac08101b602ec1ba81fd032213b410a813f0616166c73d8ce30312055436b86a303f63714050807b006a00ac7568bc11a9d07ee11e8f128103036c01686750b8a5514063871d02d62cbc04090d904e207ec1bb846307222122138c2b10775036e24d950101b6428caa240db8936540426990dd089e589c0fe80d901b609c40f1886304e64b049cc427389a6055411c92c10f81036e0d881e301b509c65c0948f170d050e0a181d0848b475c02342418b9e0c349d7872b0e5e179c3c8868f0bc108a62638046844b014c10cc5c702a904260de8ea3044a3ae4084810f1cb504260de82251d723a8c10c853d06ea10ac6d2810901fa375c70580ad2401089681b802d037a51d4a614219805a06f41ad854504321e1c37a81f4843306f4016835b081214f47fd8219037a00b41ad853d044a2fd474d42258a7a10241ba4219805a01740de840906b6089429e837504310896a3a910b1d59086610c8d1484431324428421d91aa23f448d88e9252e247210ccea9074e3aaa10bcd4707c200b2109cc0f1d15002600482c684230024a3e4139801204e20f9c0090671079e0048ede83ab002418a41cf801234fa0e5c0092d4d070600496b0831b00245de417d80123f2a0bcc009179505ce004958082e30024aa1416b8012527a0adc009257105660048fcc82af0024a05415580123ff20a5c0090481050e0048ff282830024332413780121832081c02d012a01e42a992272c3a029423640c18012492413985532ca90296b47839680f3029404a806100f2031c2048b970182277c4ba80531fca033c1598900818302545cb87b11f721ecc61d902f00f2014c30a80610b8614b406087a31fca033c97382f3186a172c67e84d328ce41140c181f7083e109428d932b28321974066816922be08a44f8407980120254052852d00c2170c03c888b00a62e5ca4f87bb019e56f45444079812a0294296806100f2384c8fe407980f20254052852d00c2222c0308b970f76011c0298a8909920794ade88a6814b02549d1846d00c228a430a86350f6640bc548893d271626e40f28052812b040c0708137014a11b407080b7005a040c04a80d701aa1acc0668b970f661ec43dd8781205e3ee4398814122be4b9c2e594e1095227c20a0c12113be29ec14285eb234902560048053016e063c2368137067244bca0c95c1016e0ba423685c113be4de45cb81b10f6600348178c3b012a293a09bd5c122b9048e92982168207029402740e1814a00a60278a2507b200a43718ad480532a3430d802922b5029607080a5030a2a340c28fd922b5038602980e1017602945cb87b3205e048c09b93a3001203343bb818502062aaa09bc0090ca202ec0c8867505ca05b412081e28247038405d81910cea0b9409180cd02da07843e082ed2432134c231851a824703845cb87b3205e02ec0528185154e295c081d3c3050d02ee00481910eee19d417285c701763f340438f9b2d4e2d5c87481d10f85038600480a501b2038417281030b8e5a9c26480468207061449b81b122b629fa070c1851122232c1358b970f661ec47dc8fa3001230ec30a867505ca171c09496a7113e011c8ab958d05f24cac2cf84ae81b300243bb40a5830a2892048c67500a501fe4388178808f029403f8091008d029615b804680ff0364052804700fe05f451b40d9814a038451c4083893248da03fc0a500fe020c4f1407f814a01fc09f810312ca23c4051c2f3275647742e9830d0e561c0c8c3872f0d1e1cb437887810c06)) (q (ReplayFast.packedGroup 6 0x30617281cb00a502062e085330406500c2ec826280f3010406080b100820304040804100a601e413a80030b82030413c827704d22e5c3dd87310f6640bc326815501b20a0c0d8893703e608fc06540d980b6281441589f481970ba414181b10589030603c860b000614cc8ca800300f20304326827504f2182c31680410196021c174835903aa4b2a065c0410269031602d804f144a048445f40c18082000c02985bf0a6619343189193000a0fec0be8226814b01040584079808201e405280b18c62070c00240a5814a000c2df85330c5a193409b8b970f721a3c02980db1ad614cc88e960508ee031414840a580062e5c3dc868f0c5a0104318859b02c501e60018057000614cc31680790133014c2e08b970f761cc4020864d00b6055456a882b160d01e632681371a164dcc1708d0b0412056a02bc5330406359a020c057008101c681c855c8083014c00185bd0a66500c00180410cea04e400185bd00f214cc038804101323f9481c80a51822010c058817701c902c62de80790aa600b423183911a5902960018e1328cd02660c98675000616f462b8107013230440e992fd28ce0ddc20f85cb0a3a146c2438a22813303640014041800616f4299863105720104a018efc808301c401680030b7a01cc0208b970f7227ac31882b900f206c4299855308aa0264a3385711f4e07d204ccb970f761cc424386310572068c631809918221e3c02181028133033c001961924d60c32020c0030b7a01e40398071005a18c415c80410aa618e43dc89eb036214cc05294031aca01740fa4041805a16f43268c5700823d8c77e8267046a303c0604071800614cc2de858b020e06a496e807901324ef4038820c8133000c2de809913e202c44ef4099800616f403c81b10132185431a87b3205e4c7c5274099800616f49c28079abee01e2001c00300a501de99b802c800701dc0c986750196000c04c80732d3a03f402380e7172e1ecc817870302ae28a44dc815183720a240a8822282af2e5c3d88fb90f721a3c0ab40fd972e1ec47dc87b90d1e1ecc81784c901fa055e9d9903f27ad032e00181570ca20b7c962969c8133055c03b81e50b8a0b940e58003049501de0ab846d00ae0dc2001c15700e6061403b8175005a00d409f84ed2746032c236806103622e5c3dc868f00062bf47d580991641000e5cb87bb0e621ee44f5927506264e840fa84412b5e000a0bac175089e032c93a417582ae01dc01a846d013205d4536407782ae061403081b1172e1ee434780770356179422790dd08da015c5cb87b90d1e179486893a30f661c0ca508b5c835701dc0ab93a31ef611b4868805713a501de0c2815700c206c40399555005a2e5c3dc868f13d61ecc8178703274653640fa85e514520ebc99892c704462b34066818f00ee558a0c2cb970f6640bc0ab80730812031c0c293a314524e2c99882b315222b647f081c6830b055c063955482eb134c15e40e782ae193c5cb87b3205e01cc2e180e708da4b140be82df274603f64368a2926622282073c15701ce117424d900f2556134c0ba900481cf055c31880fd0b86015c2cc85db0aae3fb407382a10562099c5598f3081fb055c2e184ed094618c40658057072e16642ed818517762acc8028fb11ed63ea46fe844901fa1c9c71d418582ae015c2ed864f02fa099c0ba8f3080070154001417582ae015c5594157a746016c5bf413580b6593a090d12315a9047609880b680e7011408e807300ae434449d411d80b624e205bc2e327a22f52039c073016e04740ab80530cea06440908fe5219623ec09a831103c606c48ad890082af047403980b700a619d4090815711ca233c42988e70da613240d980471452193c2de814119aa58920abc8fb026a589ca7c413580f206c43a8412180b604d208ec07300b60474029815701c2589c090415785ca17140f281cb10a9047603d8072816f01cc02d811d02ae04fc01a80b71299055e08e807300a6194410c94f88243016c42d411d80e6016c08e8053026a0b7c32892c529f10476039805300b60474090813581c2589c0e141218cea4e947f281e30362456c9d1890a823b016c47a8fe5219502de03980b7006a12cc9d18950816f02dc9d1885e816f171407d4073819e5704480405b816e016c0ab8b8d030a01cc0678a7b172e45a42e887bb0b962d2c398946129c22b2205bc05b016e055c5c681ab09fa08a202dcb970f661e0403981570242016c564811d169a454c2e781b1228e24dc09a804e823b384c090807321a22d2c0ab805b15922e5c3d98c3b29d207dc08e8c29142904760ab859d024201cc02d8ac9172e1ecc81782f1009e01ec49b81b10239016e8688b4b0c2a2e5c880815705c209d40ba8b4d1c4e016ca304121824206ac0ab82e9172e1eec39884c7008e54140988e03009e0bb490c84d3061e386c0c193ea835706aca6e890f172e1ecc8178c3b0242055c0298035009e06ac17481248357055c0908b9700a600d402787bb0e6220ac4f8419f90562b5a090c0731b0904760398b4d142a04740d5407380e62e5c11087b280e701cca6e893d0242067c1388073172e1ecc02786e30202243a0cfc37b02ad0026316800881b7117455b407380e609cc11c812102ae067c17081d7045a077490280da83af055c0cf82e100e608e409081dd1c0a081c13b853b035e) (q (ReplayFast.packedGroup 6 0x19d480a818506664adc0be8247007e46b483d9108830b50c480a8191006a0c140c2845d12b6023400d8f0a830b50c480a819105ce059c86c8463235a10b482a817c801f003c0a040d9898a131c06c41818736116a031c39b00c500b61d9802c82f70ec40164177876a00b20bac39d005905ce1d1802c82d70e840164163874a00b20adc3a7005905461d5802c80bf017c0164135875a00b2098c39f005904be1d7802c808f130402341218986011a08ac3fd008d04261fb8046820f12e402340e7896e011a069c131008d033e23980468137193c0234095806a3c7a044c2e3025d021617087a6801301e408a8107010a0524004912d00e5002602980850292041c090852b02b60454327808904324a940738979219e0314176800901f902260428149020e056c04480c10bbe1e74381902f02a20322044c053010a0524083815b0b86102406985df012a04d431d816b013502160428073153606f406440858a7a0454327810700a616fc1fd8089043221c4a9b8163010a33648c884350b364d1c084844f019e27c417893ec82c70a1c1fd8faf097a015c26990410265022608380530a7a04541fd8163005a166c0b9844f02ea464486c8089003e0e447ce8503263212f20bac3570a7e46ec099417387f6291a0b1c10700a604541fd85bf08ba49820adc1150b96425c001412182b6045489681030b32176c1cb81211f51056e0998053022a0db4aed956507d201cc08192812319055e1b4802c80ef46a403b41559d623a142b18eba825f09f42104117825e011a001c003022d05260018b808277000c0a44139800609ba09ac003045504ce0018b84824b000c344412180065a1a08ec0032cd10456001966a820f000c989410380062ed207ec003261103ee0018b6881cf000c58640e580062d3a06ec0031509036e0018afe81b3000c5ad40d3800621ba067c003141503260018a2a818b000c54940c1800626ea05dc003133d02c6001898e814b000c56d409b800622b204cc0031381025e00188e2812b000c443407f8006248203cc003127d01ce0018b8680e3000c23593a51701019600185cf13a901862e1836b01b9016e25f80468083479c02340298ba204ea001c00300ca2e5c3d88fb90f721a3c0208a2713e200a496f91bd25e2134c027844f250e014a001c05b0052000c0638061036201940208fe321a22b5a02dc065172e1ecc3dd902f18761cc403880d900ca010402d807321a22bb2039c02900060ba4020805b024a434458f4071805201ec001c029000619343188071000a02c42df81e080e300a400183350c6201c40208b970f721a3c3d9902f0e06000c04d81b12cae019403982b9000206dc06d896903b62562038c0710162000c2df80710052193431881e1000901c60018041013601c45cb87b90d1e30446b5946680e3000c2de852d0052500c03883050df901c601480030b7a18c4020809b0a5a041c2cc80490086013480b805300e2126c0c7811502ca05ecb4240718052000c2de86310082026c024804d0c9a0702032c02900060194038809700a612cc08e8079041e034a03cc4b3016e16f4171836d08ba373494f8c63068501c603f807104ce09540e6802905c6000c0f1817310d60c7c19585b1030d01c6020802900e20254318859300fe0194001807300f2073405881731dfa3b0c18d806b1fbe061a04ac25703d20974a69407f800608242e0802909fa01e47ee8265231600541df40798c62010402d8b970f76164c03882b9017617447b582551df901c6001837b00e101960018065012a0dec032809500e3000c37483d880cb00a41718041000618c42de852d096601c4064859928ce041c9744029800602642e0802901f601e449b81b100ca01fc5cb87b3205e43bcb51889880ff185400180990b8200a407d807900ca24dc0d886350f6640bc87793e280f3014c001802900f2025c04c836d2aca4bbc0d880651e4208bc5cb94670f66172c81790ef2436401203cc0410c62166400180290a5a019404c85c1008249dc0d8805303ca03ec4458b970f661eec8178731009e43bc0cf921b25bd00a6014800302660262014c029018a2e5a014c0030052026471382ed172e1eec398805b00820c34ae18b1e8053016c014406580b602944408041148a01945cb87bb0e620264001864d2b860bb471380d9099e089450d406580ca21e4032804100e601e450e86910add01e604c800300f201fc0208065126e49ec2e080730c620e1c00080c1057101e6032893703620104039805b148a01e44f3406581320104001864d00e618c4032965700a6079497782b9172e00043dd80cf1e860e1a032c05b13ce089403240e1a63e43bc52740dba63e43bc4b740998082016c04c80db21a2291206dc099014b000c052852d1116594204cc09901b6038402d804100e606e486889ce81c30104001805b1fc6456c8688aa90dd22bb206dc0a501320c2c0398041172e1ee4347877b13d61ecc8178703000614b404d888b0362011c7f181b722b60a0c2f580db12fa1ba44c540dbab864b7c2e8922d0302136c17f872503ea449c2f140a580823dda04cc041172e1ecc3818631000a1ee43478003013606c40db8b5f225a59f203cc1db13f24c8a020c04101320292020c0530082016c03c80e1013218c4b138004819714cc1078d668133000c7cf80990005) (ReplayFast.packedGroup 6 0x497c0018071009e2a1c17989331c1e044c5b2407b80e2014c0278b6300f62a1c1798a1f269624ca03dd25f000501e66cf8dce80eb187430f8b6480e706f40144071856e000a032c0651a9e05d46ab406f9f4a05ac6af406582a2058c7c3405783d200840744047800238447a8847b1c45003e42e84cd129d0036a518188801311f45b240079a6a3ce40ad81351e6a3f6c79940059a7a3d1c0b58f4e80070324004800500f6000a002c00d000a001c0398079001e019404b8138801f003c35880c0801f02c40dc832e800f001c001400580060014003c00f00a50016001800501220632002c003000a025402940058006047c19a80030292049402980a500f2027482892bb0202157c17c82fb0dde1e7403780470bbe07b42f280a717f602a2001c009000603040018085014a001403980c905d2013c03a813305e20324acf8c3b185207dc2ec94e8800b173c0278003010a032405280c101fa0ba407d861f0125000e0278003018a032400280a505e24e0403c4005800a09d4039808901c9000e06480570182000c00390ef205e1cac0384007800e16fc00181b900fe0bc441590cf0e5604ec61d941c80e3000c415804e80af001c00180c9018e09b40a483590362478c02b8132800f000c039800701920ba42e380c7010e09b40a491e103621f0a003c073000601c404b80bb000e026204bc0730d620322038c07f0586025a001c0a500e2000a062c0cf000a01cc02789790189033e06480a5009e03140678979204e56149d5807303ee42dc09940cf830e4d42065c5230196177496b879d082237ea065c41706fd02f686381a12c5902366de8e53028a37b203ec12f1a25011e0de81f4802b04bc69c4005800a16f4001400d800601c400a82e327de003405b804704ce0ae40c38e88808f0b8c0068005000616f40d68071032246640018071002900d6398870901190016029800d000a00d4038807d008e196c0c8808f017a56a494340bd8a060644871408fab521462046c347043500d6328817d0069011e17180d30f4e0b8c0698233008e003413e802727d60644002407d801a02f42e4807c80e3196c00685bf00e1018681c806081130b8c12082ed098e034c16b4085801a0302001c07d000604cc2e885df0f363ee48ef84db01f5000e03e800d018201e4328805302fa013c26380e5019218ec2ef80cb000501f6069865105c6050403e808527fe0b8c023823300b614349f582a3004d0216171808527fe0482042c07d0ca20b8c0a0800d010a016c286816927d602247ff93bd02120232044c2e3252a042412c8f78810b0b8c9ff407d801a06b417194851ffe0b643049520808f033c08a8120806b00340024015817a034a006c07d025a003412c803500e617041298261002900d603e8047006a003412c80d3010a094c8c584c701ba25e406d4085860e0036006804184022b7a006c07d01a6011c01a8275001a013c06284a523b900360238041019201f4169827504d2034c01a8149001a1f24042807319ea172c02792e7018902163e480350a46131c0428e4d03620a0c38584a70d1502162e780db25ce0372006c041019201f4169827504d2034c0a49013001a01cc2918283098e06c4726878b01b9003680980c904d201f498685c1001a46e203ec047022202f4171944100fa2e4c12c808880fb045c023c04700fa05c4047867680fb011c06982e300fa0b5c30584e900b501f603e804701a60224167808481130bb403980d305c63ffc30585ff0c1204841f4930b04c24d8c12e8587026501f602380d305c608240f982d9060619da023c0410292036402380b300e5005600a8e9c808f021c0b883210ced010602080c70179010602384b305c61944069804122c619dc28693eb04024a9c0448fff05b20ef430585ff04c2094c12e812100fa040c15c8efe808f011c047c0d3011d011e01a80c701b1010606982e3008e010402d860706a217141de9341133a156a023c0d3008d045e0698111831e3e6a05ec4c701c9027604e81250b26073480e82b7026602f412a812504a2055205ec255049e0e64a5182b70266160c03981250b9a3aea04ec0350011003e00782b70011003e066867528620644173803502ce003c28d80bd20b63eec04e801b011a117412981d8817b003c06694312a02126c33a81910a3605f42168462801f03340c882e702ce0614a1880bd022e126c08f803505ce064433a90d9026e05f4007831704b200d40888261023a05740c38e96823b00d433a8fe5031a058409291450239057603983031ac2019409c815d00f104de32690eb2c16586c37c88270b4201ca08bc1850a06572a088c1cd0092170c04640bd819a06142818d7f0222572c0c882e7019a059ca188185006a064433a82e706664adc0be825504a2093c28184ed21ba453cab891bf2b52045c08381370bf618bc2dd80bd0b3615d42a7855102f2061e06480c1037201e20bcc1791d6e3acc0ba8eae82f301cc6b08065065a04e205ec5bb00e616049ce8c0f20724f6c0928eb5017904de01a825504a2093c0f38179026e161c2dd827f0b32040c0d294c90ab2049475d4179806a05f412a82e70cea061c73b818d258a05e44e6859b024a040c75d4187806a0954127892b228a061c7f28591024a047608e8eac830f172403985471dda356c0b58f8c830b064417381672862)))) (q (q (ReplayFast.packedGroup 6 0x3d020b5c13102b634da0b4c0b3019201ac6498bc11a11059e027808523b623020b0c12d00a50576059805282ab045c003414f810a2302037c06f1f210536092805280e301c40ca40f180e20872001c0f10005044e089800282930cf40014147aa9e000a0a2c1ff0005050e038874c82830b04001413da2de000a09dc07105d504e603892bc826f4ec400141338d0a000a096d2370005049e0388a50824b572c001411f9722000a08ecddd0005045e038890c822b01c435f4111ab8e000a086c07114d5040e0388a5881fb01c446a40fba952000a07bce75000503ae52d800281cf01c493540e580e24c42071d2eb0005037695a800281b7334c00140d9a11a000a067d0df000503263258002818b0ad400140c18932000a05fc49d000502ee3218002816b18fc00140b38ce2000a058c629000502be03888a8809f01c402740ab80e20c22054c071140d029603888e8813f01c4502409d80e22c7a04cc5890005025e2c68002812b01c44ec409380e2099a048c58f00050236320800281071924001406b8c8e000a033c07104ce07347484063824e000a01bc00300a6572c001803700a6003c04288bf056a000c038804b010a013c031811305e6383c460403780a600dc001867101de012c2f2879d2aea23640f9893d0b9e02cc065892480c7000cae58048809b021445f404b810a215a024c085111d00f60388b00806f014c00195cb003100be03889d923b627a2015c0712bca23ca00fc071009e0bcc4ef4019810a21ea007c095001e007c7b0400f80963d7c0178e9f001e00640de85cf1ac2172c0df81b503761704702803700020164015834f1dc616d403583d5079239043598f451e9a1bec055833b03dd00de001804b1ebe16340f4825d010613a496a40198006003c0258f5f0b1e163400f8f610052000c0388f6100963d7c2c7858d005e3a7c00c811f0ba2291458f81b9139e3be487a8aed04a633d200fc2551df1003e02580910006012c24f8f5b1ebe163c2c680192212389401b800f2b9600f423e8f4d07320f2400f9269023100f6038807516022d9417995be801f000c038804b1ebe16342c7849f1eb600648848e25006e003c7a6847d16020cc44a0400f800601c4025849f003244247af858d0b1e3d6c71280370792046c08c804f02a60bccb2d800e806f241c481890908f611f4a46402f8006012c9c7800300963d7c2c7886324fa0064665802f2212571c315849f006e3d741cc857b071e039c0a140378006012c24f8f5b1ebe163c431803708f20e647a6403796ca3be4001804b1ebe163c431825504a23d840008399041500be001804b1ebe163c017927b1c4a218c0e68019093e3d6c86a81d10346069c01e8f5d073241947a6847d006e176c2e095aa807b3b8c0008e25042a05fc23d80370bb6167472086fb04c2422ca1d80e2806f2d942e88f60805f000c0258ccb0c56127c86a814303a206846a540199ebe01c404980191dc600ae1278ef8803308540158e9f0096394c0cd8019005e000402c834f1df20f541e4804d1e8a3d34129803d06763cdc0f786fb0e1900be00180710056012c24f8f5b271e00bc1b0865d05c2191c315825d03d2015c79b80251c4a29441cc8df8805f000c0158e9f0096163c9c785c10bb63d8401481bd1ac1006600181f7042a00ac025849f0032000401786470cb619741b0402f800601c42ff862b04ba0b6c4868f368033000c025849f00563a7c0cd8f5b1ca601640318695005e34ec1ea83c9009a3d147a6803d067641dc00c81f129a100be01780668057000c025858f10c649f40e68049004e065c0d18ee3006e00aa031c6f720f21c3472083cb173900de03880030096163c93e88630092009c0d0800100b2068c7718197039a0ef410a849f1eb6394c1ea83c91e8a3d3419d804d006e07bc10f86fb0e821c348e58f371eba0c2492f84e8806f00dc6de82371df1013605a80af1c4a03b46f6402b842a012c7298d3b1df208dc1298dbd1e6e027c015870d2266018a024c0030096127c7ad8e5300d60144024804d1a763d146de808d1bda027ca0b409180a6020e04180028097000c0868003012218a4323865b0cba012c86c8bc10f860256038809384ce3be2025c00301222bc47ad8d3b02b63d342bb8001026a3d149d8855f17fa2edc74f834f009647246de90790d2a307a048cf5b012602540488d3a812b024cb2c806c81273d347ad815b1a7604c47af8c931e89024609a8fdb1e89022601293bd040a2b7a043ceb91a2e056c758408580a601fc04289df000612740388003009e0bcc05f4085800601c4027807b010e0bcc1358085011247746c784db0136024c08980912b0a26da049c0710006013c8ee84d304d60bcc30f8671093a145407b8519089e4c7c0c191852bfa1cb439481db03d61c5c3a58d7316fa417454b848102ed024600186710226458c1708071009e0bcc70793ab15ae172c5598329204d02260018071009e24e40899585127502160388003009e021c3388089010a127407588d8811301c432b804e810b01c4001804f010e19c424e94f901ee04a48af8085121d021e001807100fe24040278087151a044c54791db0ba249ac0448975099e123a044c0030ce204f2043c00300e201fc480804f0ce2053c9c88975149e04a4af14085829a051a03fc1df000501ee001805300f6) (q (ReplayFast.packedGroup 6 0x176c5598f8080bf173c0f98a2880b7014c0898a8e80af131c04d405580aa290c09d40559fb204ea026c5cf0195011e0cc8122807f214409d403d948a254c04e93d9139d00ee0e680b9010d00b60bd8c6f005900061088000806f52bc0004033abda0002018c0cf000100ae0828000804f042c0004015816a0002009c08d0001003e0008015004e004c04b810b013202342af8375001e085c2bb802b006600dc01d809304a6093c10a8081261600c46a18d1f1a92072414680f51a2100c602c812f1f263db47738f89033a168422390a50392017c018403b9a5604bc78640379dae04bc68d4033800200ac009808d012e026400a83751e1e000400980970216005404c8375001e00ac0468f97004e085c2bb8ed91f1e353405380550882157c04982531dd208540408f6f033a4c2c7c585a1039200c617e90da80570004009808d012e042c0138099002a0dd410b8577001e00ac01881511a6234746b1809304a6093c10a80811a464c2c0ce8d59122a52049cd4031804e00da015c013012e009c0188036802b004c04c802b002a012c0268019037a008a00ac0530002004c04b80270216026405a808d0306145409484d3002a0734049806700fa047a015c14d004f004c04b84630002004c04b80b50162009c0158129018a02ac1ae81e6805700040099137012e113c0858099011a060c01981cd00563a4c09a8d12806700040098099039a025c89b8027089e060c109802b991e03f2013c0010026025c7f3808d030603d4013913700563c6470b8cd71b9500ae2278c8f0079009e0008013016a025c04680f5018a3f9c09480ab01ce2ae403d40138002043c0094023810a006402790911135004e0588012801f025c2b88463001d00860de804c803703949a89624802f02fc03b40158002031405c94cd01f9004e0ae80ba801f000410b808d00ca01ba000c001000f02fc0294001802e003c029845d000253e400a80da8003005c00780530192000404881cd07b60f04096801b1df6004c8ea800704be097423c81708037000404940178002024c00b81731df5005e000809302fa0e5c77b4015801e142c0a2400f82fa00040498efb001e005c00a8053019200c4649800101263bd200bc16100a603240488009000d004e00081cd0126005c74440098166134c28a4007800207340498e890172477407e400182c20002002c00b00ea265c227812529f100060158009000e015c000817d042a00cc01f803b04aa03a40118399000a004c08b816b1dc2517c2ce90a480270004a138013020500160be8009000a00ec07480230732006c01091b304aa00cc015910900ae04e411a81d1004e024402d403b806600ac0048007000a015c01d91d51dfa024493e80e8807f00cc015800902fa015c12d80e900460e641278ef302ae040a019c02b0012442417082d70bfe04f4029402b8012442406180ab04b20b6a004c007000a05f402b800905da02ac13082e104a600ac08d8259023200cc038815302be035406b824904860ef42e28862806702cc0648129031e0244a5882430362216c860892e80573bec015839902ae38d45b2400980a600240be85db04aa001c059806b0bfe33cc08c80330077045c779403381f600140648091000e015c5f991d48013001c002817d00120e6402980c90782046409287be80573bf48ea809110c5002602b817d0012014c059806b0bfe0102003c00502fa015c003825504a6093c01580330076002456f85ff04f601ac04181430122587a01dc005079205e2004c0010012049c081804709a64102004ce2128be3cd40048f38806700ac003824f04a605f412a805700020854076910901e603a40b28c6b0046585408a83991dc239b479f945f1bd636dc01d80af014200cc4bc86a88057001c002803f047608f4013802b00a5016ea438b6502063cec02d402b81b60374045402789d202cc29c813c800f001402b808902f20f6c1ea8053016601ac2fc85ff0bf6001c06e80eb0b8e038c66c843901e603fc218823120ca06bc9df95a90212009a003c053016600140bc83db001e0f541e480910112085405e82430a3a096c12c802b01e6001a015c25900ae00040be8203040205ac081802b021a06f464540bd816600fc357808a811305e40ae800507b6010c1e483d500a613b403585f9012207440d181a5032e003c43182150296147428a828101e6134cad4808905760b8416d93d5020e09844758e3303021d6c85d84dd1db502260be82150156001c8208102800f3ce479a8db71e661bb4710400582fa001402980c90b2a17140b4400582fa005400780530166001423182530252039c003400582fa00540078397000a014c2eb80b302f21654a8894f50aa6407c02b91d5049a0b840558154802b113c00a4057817a095c1288057016204dc035838b2c59015e0b0825103d209740ba825f00ae00740448ef71df605dc77985d1020505de79f81771c5505ae005816a817b058412b82a9016204dc035865b0cba094405e416b822e3cfa002c16b000905f6058815d00d505ce0b9813102b6003c77a90371a4d05e6064805282ef11f4093415780023bfc2b18ef6802b00540ab417583d200941cc41638166146200ac17502c631f400a8f4e82eb05d4018812f1a6d05d67a381511a7905c67aa86671e69058e0b981631a7905ae0b58d39026a) (ReplayFast.packedGroup 5 0x1c3c80d818303ee146407b84d3089e19bc33693d70b96179c30f807529d215045ca400b80a6012c00080990122005406381f3023a176c005904300fe07e2000c053004602cc00e8001036201fc00b800d0252006caf1400d828e184c05885fd017e01fc055802f0019005e0a385f90166052c0588027031e0564174886302da556c0158016801b02cc070870b1f7219b495084d316ca00cc55c84db001900be03f80e6804700040d8803b004601fc01d80ab003a00040a380b1207200bc6088ce5039a024c93d86130bf617f406d8041007e419480b85db04c500fe06d811109a6063c092802f036200fc09080cd0056465c144801729aa1c2cab48fb920e64792020c18f017e02cc047403f831e02fc0598df52b6a54ea01dc0bf0166000401d818f016e023c069403b828e02c400fc07f0091007603f801f003900be0218051002d00760298147016202fc00081b100fe00bc03590c1003a27a2017c07f00a6051c058802f13c200ec6b093ae807701fc0298147016200ec017c0a5005e02a201dc053028e01fc4f080010bf200ec2e593ae8077315c02880b328ce03448b18c10805f476c7078094804f051c2fc811c800b014c05f8162800301fc000801f000900964f482f301510016002800100a602fc0a380b100fe00bc707801d815200268ee93ed089e0022002c00100a6051c058807f11ca0294ac288f6800301fc0028001009e0bcc4804001800a01bc0298147016202fc03f8001021a040c09381bd020214843c48eb8800300141768053028e17fc020800500de014c0a380b1017e01fc0498001003a009c015895b2ac600ea00ecec303d20074012837d00ed00ee037803e8003024c0a385f9016202fc03f8001004e00ac075806d007600fe042803e80770b8c9fd40019d860504000803b010e0bcc07e4005800a014c0a380b1016601fc02a812900c901560378054800b01bc0298147016201fc038800529f203ec09280f1089e4fb2038c1470bf602c403980711d4e06f478482551f02093c0c5802880e302fc059807f0156094c03880270056023c12c82452bdd01ce0498071004e00ac4ad807300f601e403f80ab004e051c2fd85ff017e058c13082590f4e41942dd407b81263c22039c1470162024c038895b0056009c2fc85db0b92038c03c8ea700e63e0203cc07f01560b2c1718079007d01be02981470bf602c405f80b324ee536c06c81330126170c01b806f000a01c62728f0880df014c02782f3016602fc06c85c3028e184c03f95e300b6049406d85d1025501a630f80688093013c0249585029d01ae52291db013d019e08e805280cb02ac073816701f6))) (q (ReplayFast.packedGroup 4 0x240008099003d004e029800100263c14781813102b63c0400e8d28801f002400080990022053c063806700ae2d2a004c053004600040098015001e013c0b184d323ba0022011c001002600140058015001e014c07c80f6804305740a4401d82ba00da00dc07f006207e200cc02126a1002603f8a8c800b0034029807f00220004002809900260022008c0010026004402740158b2a0002008c01500a5001603f80110002013c4f393ab0ba229140278011001e026403f800513cd00260278025001227a200ac61d0ba2435c717879b0306058c7dc9068802300440278961003204fc051807f13bd004600080150032017c00c804f219e0bc40f989f1145200440658a14802f0244000400d91da002e03f804f0002002c480826b0c420bcc006830f299a2824afe872b0e5a1ca402c8199205e1c5c3a5915f20ba00e40bf80ad2392011c3729079296e1b7c34a8d7308fe12043458525067e07140168215012e024401e400d830600161b780048017002c027935111d9002e029800b00020054009804f0096240446c88ed2122243c1718275006a1e942f290d7089e24ec007851c8017000400a800b11da003448782e10252073c00b8939009a24f200bc8ff125a24c4493827500d10036029804f21de1c2c7dc87110d1e1de400a801305e2) (q (ReplayFast.packedGroup 3 0xbcc18681eb051d002e00080c1000a013c0778101089e1cac99380f6800f001c0008045009e0014008848700420026006800302de2eb403f8aa923ba134c06d8018800f001c02780091a8a094c6984009801a0014008816f0002000c00482ed00420bcc6988aa90126095471380291ac500260008003001a0084002801102de0bc45764003802e000602780110006002400080990036014c005811d2a91002e00782f30015003e03f80090022016a005c009000202640088003000a01fc005830d27da1cac06f902f15024e2c4d64003801201fc0298001013200442e1800f012601841c980150006040c0558012802b) (ReplayFast.packedGroup 1 0x9e00040318011008a000c00480048007017400080630006001c0088053001a002c04e807f000a2aa49a8826b0c42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37623 : (runProg 6 (evenMask 217) (s37623,get4 s37623 0) p37623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h42 h46 h52 h56 h63 h64 h76 h84 h87 h90 h106 h107 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s37623 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4219 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1051 87),(R Z5344 u90 90),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z6126 u24 24),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u121 Z2958 121),Z7179,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z290,(R Z4946 u90 90),Z290,Z290⟩,⟨Z1296,Z5459,Z1296,Z1296⟩,⟨Z2207,Z6448,Z2207,Z2207⟩,⟨Z3322,(R Z7490 u24 24),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5092 u42 42) u84 84) u106 106),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1580,(R (R (R Z5608 u42 42) u106 106) u107 107),Z1580,Z1580⟩,⟨Z2472,(R Z6694 u52 52),Z2472,Z2472⟩,⟨Z3527,(R Z7697 u24 24),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z725 7),Z5222,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R (R Z5777 u42 42) u106 106),Z1765,Z1765⟩,⟨Z2662,Z6897,Z2662,Z2662⟩,⟨Z3776,(R Z7796 u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4371,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5374 u42 42) u90 90) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1953,Z6206,Z1953,Z1953⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7248 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z336 7),Z4975,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1386,Z5483,Z1386,Z1386⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6504 u24 24),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3372,(R Z7527 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z602,(R Z5125 u84 84),Z602,Z602⟩,⟨Z1643,Z5643,Z1643,Z1643⟩,⟨(R u57 Z2509 57),Z6823,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3594,(R (R Z7721 u24 24) u52 52),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z840 65),Z5247,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,Z5823,Z1822,Z1822⟩,⟨Z2735,Z6947,Z2735,Z2735⟩,⟨Z3829,Z7823,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4571 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1121,(R Z5399 u90 90),Z1121,Z1121⟩,⟨(R u7 Z1987 7),Z6272,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3117,Z7298,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5016 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1464,Z5521,Z1464,Z1464⟩,⟨(R Z2345 u110 110),(R Z6536 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3422,(R Z7584 u24 24),Z3422,Z3422⟩⟩,⟨⟨Z653,(R (R Z5158 u84 84) u107 107),Z653,Z653⟩,⟨(R u1 Z1672 1),Z5698,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6847 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3644,(R Z7741 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z882,(R Z5283 u107 107),Z882,Z882⟩,⟨Z1850,(R Z5988 u24 24),Z1850,Z1850⟩,⟨(R u126 Z2807 126),(R (R Z6999 u28 28) u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3875⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4919 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5432,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6358 u24 24),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u126 Z3206 126),Z7428,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z517 u12 12),(R Z5069 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u126 Z1535 126),Z5559,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2423,(R Z6622 u52 52),Z2423,Z2423⟩,⟨Z3495,(R Z7643 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z692,(R (R (R Z5198 u42 42) u90 90) u106 106),Z692,Z692⟩,⟨(R Z1736 u42 42),(R (R (R Z5754 u42 42) u106 106) u107 107),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2625,(R Z6879 u52 52),Z2625,Z2625⟩,⟨Z3696,(R Z7762 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R Z943 u23 23),(R (R Z5318 u90 90) u107 107),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1866,Z6040,Z1866,Z1866⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R Z7121 u24 24),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4239,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1058,(R Z5348 u90 90),Z1058,Z1058⟩,⟨Z1924,(R Z6162 u52 52),Z1924,Z1924⟩,⟨(R u121 Z2962 121),(R Z7204 u24 24),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4952,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5465 u42 42) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2247,Z6460,Z2247,Z2247⟩,⟨Z3326,(R (R Z7512 u24 24) u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z588 76),(R Z5097 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z5612 u42 42) u106 106),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2488,(R Z6712 u52 52),Z2488,Z2488⟩,⟨Z3534,(R (R Z7703 u24 24) u52 52),Z3534,Z3534⟩⟩,⟨⟨(R Z781 u12 12),Z5229,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1788,(R Z5789 u107 107),Z1788,Z1788⟩,⟨Z2694,Z6919,Z2694,Z2694⟩,⟨Z3786,Z7803,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4431 u42 42) u106 106),Z35,Z35⟩,⟨Z1105,(R (R (R Z5378 u42 42) u90 90) u106 106),Z1105,Z1105⟩,⟨Z1962,Z6224,Z1962,Z1962⟩,⟨(R u121 Z3046 121),(R (R Z7255 u28 28) u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4986,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1390,Z5494,Z1390,Z1390⟩,⟨(R u46 Z2299 46),(R Z6512 u24 24),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3378,Z7539,Z3378,Z3378⟩⟩,⟨⟨Z623,(R Z5140 u84 84),Z623,Z623⟩,⟨Z1651,Z5659,Z1651,Z1651⟩,⟨(R u57 Z2518 57),(R Z6830 u24 24),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,(R Z7727 u24 24),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z851 65),Z5260,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1829,Z5830,Z1829,Z1829⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6961 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3835,(R Z7832 u52 52),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4603 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1126,(R Z5413 u90 90),Z1126,Z1126⟩,⟨(R u7 Z1995 7),Z6304,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3121,Z7337,Z3121,Z3121⟩⟩,⟨⟨(R u65 Z431 65),Z5032,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5532 u42 42) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6550 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3428,(R Z7590 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u46 Z661 46),(R Z5168 u84 84),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u65 Z1695 65),(R (R Z5711 u42 42) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2589,Z6857,Z2589,Z2589⟩,⟨Z3651,(R (R Z7746 u28 28) u52 52),Z3651,Z3651⟩⟩,⟨⟨Z909,Z5288,Z909,Z909⟩,⟨Z1854,Z6000,Z1854,Z1854⟩,⟨(R Z2821 u120 120),(R Z7032 u52 52),(R Z2821 u120 120),(R Z2821 u120 120)⟩,Z3883⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4927 u42 42) u106 106),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1235,Z5436,Z1235,Z1235⟩,⟨Z2083,Z6380,Z2083,Z2083⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7441 u24 24),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R (R Z5075 u84 84) u90 90),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R u126 Z1546 126),Z5564,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),Z6642,(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3503,Z7663,Z3503,Z3503⟩⟩,⟨⟨(R Z702 u110 110),(R Z5203 u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1741,(R (R (R Z5759 u42 42) u106 106) u107 107),Z1741,Z1741⟩,⟨(R Z2638 u52 52),Z6885,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3729,(R Z7767 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5322 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1871,(R Z6058 u24 24),Z1871,Z1871⟩,⟨(R u57 Z2941 57),(R Z7127 u24 24),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4151 u42 42) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4263 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1067,(R Z5355 u90 90),Z1067,Z1067⟩,⟨(R u46 Z1929 46),Z6176,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7238 u24 24) u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z298 u69 69),Z4960,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1364 u28 28),(R (R Z5469 u42 42) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6484,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3339,(R Z7517 u24 24),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z592 76),(R Z5107 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R Z5621 u107 107),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨Z2498,Z6756,Z2498,Z2498⟩,⟨Z3568,(R Z7709 u24 24),Z3568,Z3568⟩⟩,⟨⟨Z800,Z5235,Z800,Z800⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R Z5798 u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R Z2713 u120 120),Z6924,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3803,(R Z7810 u52 52),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4475 u42 42) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1110,(R (R Z5384 u90 90) u107 107),Z1110,Z1110⟩,⟨(R Z1971 u110 110),Z6240,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3071,Z7262,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z395 1),Z4998,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u76 Z1426 76),(R (R Z5511 u42 42) u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2310,(R Z6520 u24 24),Z2310,Z2310⟩,⟨Z3385,(R Z7550 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z635,(R Z5144 u84 84),Z635,Z635⟩,⟨Z1655,(R (R Z5666 u42 42) u106 106),Z1655,Z1655⟩,⟨(R u121 Z2542 121),(R Z6835 u24 24),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,(R (R Z7732 u24 24) u52 52),Z3619,Z3619⟩⟩,⟨⟨Z864,(R (R Z5269 u42 42) u106 106),Z864,Z864⟩,⟨(R Z1839 u52 52),Z5848,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2764,(R (R Z6982 u24 24) u28 28),Z2764,Z2764⟩,⟨Z3858,(R Z7851 u52 52),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4904 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5422 u107 107),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u56 Z2033 56),Z6320,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7355 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z5058 u84 84),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1487,(R (R Z5543 u42 42) u106 106),Z1487,Z1487⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z6568 u28 28),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3445,(R Z7594 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u46 Z670 46),(R Z5174 u84 84),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u65 Z1703 65),(R Z5718 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2599,Z6862,Z2599,Z2599⟩,⟨Z3663,(R Z7751 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5301,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1858,Z6014,Z1858,Z1858⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7072 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4937 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1245 57),Z5441,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2100 57),Z6404,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3302 126),Z7454,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5080 u84 84) u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u63 Z1557 63),Z5577,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u46 Z2456 46),Z6656,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3510,(R Z7680 u52 52),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z710 7),Z5209,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1754,(R (R Z5764 u42 42) u106 106),Z1754,Z1754⟩,⟨Z2645,Z6889,Z2645,Z2645⟩,⟨Z3742,Z7777,Z3742,Z3742⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5330 u42 42) u90 90) u106 106),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1894,Z6080,Z1894,Z1894⟩,⟨(R u121 Z2950 121),Z7140,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4289 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5366 u90 90),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z1937,(R Z6190 u24 24),Z1937,Z1937⟩,⟨(R u57 Z3021 57),(R Z7243 u24 24),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4968,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1376,(R Z5477 u107 107),Z1376,Z1376⟩,⟨Z2285,(R (R Z6496 u24 24) u28 28),Z2285,Z2285⟩,⟨Z3353,(R Z7522 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z596 76),(R Z5119 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1638,Z5628,Z1638,Z1638⟩,⟨(R Z2503 u110 110),(R Z6808 u28 28),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3579,(R Z7714 u24 24),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z814 1),Z5241,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z5812 u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6931,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3823,(R Z7817 u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4539,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1115,(R Z5392 u90 90),Z1115,Z1115⟩,⟨(R Z1976 u110 110),(R Z6254 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7285 u52 52),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5012 u42 42) u106 106) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5515,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2336,(R (R Z6528 u24 24) u52 52),Z2336,Z2336⟩,⟨Z3412,(R Z7562 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R (R Z5151 u42 42) u84 84) u106 106),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1659,(R Z5672 u107 107),Z1659,Z1659⟩,⟨(R u121 Z2550 121),(R Z6841 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3635,(R Z7737 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z875,(R (R Z5273 u42 42) u106 106),Z875,Z875⟩,⟨Z1846,Z5968,Z1846,Z1846⟩,⟨Z2770,(R Z6993 u28 28),Z2770,Z2770⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4913 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5426,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u56 Z2047 56),Z6340,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3200 126),(R Z7400 u24 24),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z5063 u42 42) u84 84) u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1497,(R (R Z5547 u42 42) u106 106),Z1497,Z1497⟩,⟨(R u63 Z2407 63),Z6592,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3471,Z7608,Z3471,Z3471⟩⟩,⟨⟨Z683,(R Z5193 u90 90),Z683,Z683⟩,⟨Z1715,Z5733,Z1715,Z1715⟩,⟨Z2610,Z6870,Z2610,Z2610⟩,⟨Z3689,(R (R Z7757 u28 28) u52 52),Z3689,Z3689⟩⟩,⟨⟨Z919,(R Z5314 u90 90),Z919,Z919⟩,⟨Z1862,(R Z6024 u52 52),Z1862,Z1862⟩,⟨(R u87 Z2864 87),(R Z7097 u28 28),(R u87 Z2864 87),(R u87 Z2864 87)⟩,Z4071⟩⟩,⟨⟨⟨Z267,(R Z4941 u90 90),Z267,Z267⟩,⟨(R u121 Z1277 121),Z5447,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,(R Z6412 u28 28),Z2194,Z2194⟩,⟨Z3317,(R Z7459 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5086 u84 84) u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u63 Z1566 63),Z5594,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2463,Z6680,Z2463,Z2463⟩,⟨Z3519,(R (R Z7692 u24 24) u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),Z5215,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1761,(R (R Z5770 u42 42) u106 106),Z1761,Z1761⟩,⟨Z2651,Z6893,Z2651,Z2651⟩,⟨Z3756,Z7788,Z3756,Z3756⟩⟩,⟨⟨Z1032,(R Z5336 u90 90),Z1032,Z1032⟩,⟨Z1903,Z6100,Z1903,Z1903⟩,⟨(R u121 Z2954 121),(R Z7165 u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4221,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1053 87),(R Z5345 u90 90),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z6128 u24 24),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u121 Z2959 121),(R Z7191 u24 24),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z291,(R Z4947 u90 90),Z291,Z291⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5460,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2210,(R Z6450 u24 24),Z2210,Z2210⟩,⟨Z3323,(R Z7491 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5093 u84 84) u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u87 Z1581 87),(R (R Z5609 u42 42) u106 106),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2485,(R Z6702 u52 52),Z2485,Z2485⟩,⟨Z3528,(R Z7698 u24 24),Z3528,Z3528⟩⟩,⟨⟨Z758,Z5223,Z758,Z758⟩,⟨Z1773,(R (R Z5779 u42 42) u106 106),Z1773,Z1773⟩,⟨Z2663,Z6898,Z2663,Z2663⟩,⟨Z3778,Z7798,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4383 u42 42) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z5375 u42 42) u90 90) u106 106),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z1954,Z6212,Z1954,Z1954⟩,⟨(R u57 Z3032 57),(R Z7250 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4977,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1387,Z5484,Z1387,Z1387⟩,⟨Z2295,(R Z6506 u24 24),Z2295,Z2295⟩,⟨Z3373,(R (R Z7529 u28 28) u52 52),Z3373,Z3373⟩⟩,⟨⟨Z609,(R (R (R Z5128 u42 42) u84 84) u106 106),Z609,Z609⟩,⟨Z1646,Z5648,Z1646,Z1646⟩,⟨(R u57 Z2512 57),Z6825,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3596,(R Z7723 u24 24),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5248 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1823,Z5824,Z1823,Z1823⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6948 u24 24),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3830,Z7824,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4575 u42 42) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1123,(R Z5401 u90 90),Z1123,Z1123⟩,⟨(R u7 Z1990 7),Z6284,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3118,(R Z7305 u52 52),Z3118,Z3118⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5017 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5522 u42 42) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2346 u110 110),(R Z6538 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3424,(R (R Z7586 u24 24) u52 52),Z3424,Z3424⟩⟩,⟨⟨Z654,(R Z5165 u84 84),Z654,Z654⟩,⟨(R u65 Z1689 65),(R (R (R Z5708 u42 42) u106 106) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6848,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3645,(R Z7742 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z884,Z5285,Z884,Z884⟩,⟨Z1851,(R Z5990 u28 28),Z1851,Z1851⟩,⟨(R u126 Z2815 126),(R Z7000 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3880⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4921 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u87 Z1177 87),(R (R Z5433 u42 42) u106 106),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6360 u24 24),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u126 Z3208 126),(R Z7436 u24 24),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z5071 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u126 Z1536 126),Z5560,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),(R Z6624 u52 52),(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,⟨Z3498,(R Z7647 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z695,(R (R Z5199 u90 90) u107 107),Z695,Z695⟩,⟨(R Z1737 u42 42),(R (R (R Z5755 u42 42) u106 106) u107 107),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2632,Z6880,Z2632,Z2632⟩,⟨Z3719,(R (R Z7764 u28 28) u52 52),Z3719,Z3719⟩⟩,⟨⟨(R u87 Z954 87),(R Z5319 u90 90),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1868,Z6044,Z1868,Z1868⟩,⟨(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R Z7123 u24 24),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4245,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z1060 87),(R Z5350 u90 90),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨Z1925,(R Z6164 u52 52),Z1925,Z1925⟩,⟨(R u121 Z2963 121),(R Z7213 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4953,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1341,(R (R Z5466 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2248,Z6468,Z2248,Z2248⟩,⟨Z3327,(R Z7514 u24 24),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z589 76),(R Z5098 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1606,(R (R Z5613 u42 42) u106 106),Z1606,Z1606⟩,⟨Z2489,Z6713,Z2489,Z2489⟩,⟨Z3563,(R Z7705 u24 24),Z3563,Z3563⟩⟩,⟨⟨(R Z784 u12 12),Z5230,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1790,(R Z5790 u107 107),Z1790,Z1790⟩,⟨Z2695,Z6920,Z2695,Z2695⟩,⟨Z3787,Z7804,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4455,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1106,(R (R (R Z5380 u42 42) u90 90) u106 106),Z1106,Z1106⟩,⟨Z1963,(R Z6226 u52 52),Z1963,Z1963⟩,⟨(R u121 Z3048 121),(R Z7256 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,Z4987,Z387,Z387⟩,⟨Z1391,Z5495,Z1391,Z1391⟩,⟨(R u46 Z2304 46),(R Z6514 u24 24),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3380,Z7542,Z3380,Z3380⟩⟩,⟨⟨Z625,(R Z5141 u84 84),Z625,Z625⟩,⟨Z1652,(R (R (R Z5663 u42 42) u106 106) u107 107),Z1652,Z1652⟩,⟨(R u121 Z2535 121),(R Z6831 u24 24),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,(R (R Z7728 u24 24) u52 52),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z854 65),Z5261,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,Z5833,Z1831,Z1831⟩,⟨Z2748,Z6975,Z2748,Z2748⟩,⟨Z3837,Z7834,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4633,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,Z5419,Z1127,Z1127⟩,⟨(R u7 Z1996 7),(R Z6306 u24 24),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3123,Z7342,Z3123,Z3123⟩⟩,⟨⟨Z436,Z5043,Z436,Z436⟩,⟨Z1476,Z5534,Z1476,Z1476⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6552 u28 28),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3430,(R Z7591 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z663,(R Z5170 u84 84),Z663,Z663⟩,⟨(R u65 Z1698 65),(R (R Z5712 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2590,Z6858,Z2590,Z2590⟩,⟨Z3654,(R Z7747 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5290,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1855,Z6004,Z1855,Z1855⟩,⟨Z2825,(R Z7042 u24 24),Z2825,Z2825⟩,Z3884⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4931,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u57 Z1239 57),Z5437,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z6386,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7443 u24 24),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5076 u84 84) u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1547 u90 90),Z5570,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),Z6644,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3505,(R Z7665 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R Z703 u110 110),(R Z5204 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1744,(R (R Z5761 u42 42) u106 106),Z1744,Z1744⟩,⟨Z2640,Z6886,Z2640,Z2640⟩,⟨Z3730,(R (R Z7768 u28 28) u52 52),Z3730,Z3730⟩⟩,⟨⟨Z973,(R Z5323 u90 90),Z973,Z973⟩,⟨Z1879,(R Z6060 u24 24),Z1879,Z1879⟩,⟨(R u57 Z2946 57),(R Z7128 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4165 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4271 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1074 u69 69),(R Z5358 u90 90),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1931,Z6178,Z1931,Z1931⟩,⟨Z3018,(R Z7239 u24 24),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z302 7),Z4961,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1365 u28 28),(R (R Z5471 u42 42) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6488 u52 52),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3341,(R Z7518 u24 24),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z593 76),(R Z5108 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5625,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2500,(R Z6795 u24 24),Z2500,Z2500⟩,⟨Z3570,(R (R Z7710 u24 24) u52 52),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5237 u42 42) u106 106),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5800 u107 107),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6925,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3805,Z7811,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4483,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1112,(R (R Z5386 u90 90) u107 107),Z1112,Z1112⟩,⟨(R Z1972 u110 110),Z6244,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7263 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z5000,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1427,(R Z5512 u107 107),Z1427,Z1427⟩,⟨(R Z2321 u61 61),(R Z6522 u24 24),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3386,Z7551,Z3386,Z3386⟩⟩,⟨⟨Z644,(R (R (R (R Z5148 u42 42) u84 84) u106 106) u107 107),Z644,Z644⟩,⟨Z1656,(R (R Z5667 u42 42) u106 106),Z1656,Z1656⟩,⟨(R u121 Z2544 121),(R (R Z6837 u24 24) u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3620,(R Z7733 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z866,(R (R Z5270 u42 42) u106 106),Z866,Z866⟩,⟨(R Z1842 u52 52),Z5853,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2766,(R Z6985 u24 24),Z2766,Z2766⟩,Z3859⟩⟩,⟨⟨⟨Z87,(R (R Z4905 u84 84) u90 90),Z87,Z87⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5423,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u56 Z2042 56),Z6324,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3195 126),(R Z7357 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R Z5059 u84 84),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨Z1490,(R (R Z5544 u42 42) u106 106),Z1490,Z1490⟩,⟨Z2401,Z6576,Z2401,Z2401⟩,⟨Z3446,(R (R Z7595 u28 28) u52 52),Z3446,Z3446⟩⟩,⟨⟨Z679,(R Z5178 u84 84),Z679,Z679⟩,⟨(R u65 Z1704 65),Z5726,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2602,Z6864,Z2602,Z2602⟩,⟨Z3665,(R (R Z7752 u28 28) u52 52),Z3665,Z3665⟩⟩,⟨⟨(R Z915 u90 90),Z5303,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1859,Z6016,Z1859,Z1859⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7080 u52 52),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4938 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5444 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R Z6406 u24 24),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3303 126),Z7456,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5081 u84 84) u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u63 Z1560 63),Z5582,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u46 Z2458 46),Z6664,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3512,(R (R Z7688 u24 24) u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z713 7),Z5210,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1757,(R (R Z5766 u42 42) u106 106),Z1757,Z1757⟩,⟨Z2646,(R Z6890 u24 24),Z2646,Z2646⟩,⟨Z3750,Z7778,Z3750,Z3750⟩⟩,⟨⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R Z5332 u90 90),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨Z1895,Z6086,Z1895,Z1895⟩,⟨(R u121 Z2951 121),Z7144,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4291 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5367 u90 90),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u46 Z1939 46),(R Z6192 u24 24),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z3022 57),(R Z7244 u24 24),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4969 u42 42) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1379,(R Z5479 u107 107),Z1379,Z1379⟩,⟨(R u76 Z2286 76),(R Z6498 u24 24),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3355,(R Z7523 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z597 76),(R Z5121 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1639,Z5630,Z1639,Z1639⟩,⟨(R Z2504 u110 110),Z6810,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3589,(R Z7715 u24 24),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z817 1),Z5242,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,Z5817,Z1818,Z1818⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6936 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3826,Z7818,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4555 u42 42) u106 106) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1116,(R Z5393 u90 90),Z1116,Z1116⟩,⟨(R u7 Z1981 7),(R Z6256 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3103,(R Z7292 u52 52),Z3103,Z3103⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5013 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,Z5516,Z1447,Z1447⟩,⟨Z2339,(R Z6530 u24 24),Z2339,Z2339⟩,⟨Z3413,(R Z7566 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R Z650 u69 69),(R (R (R Z5152 u42 42) u84 84) u106 106),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u1 Z1663 1),(R Z5673 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),(R Z6843 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3637,(R Z7738 u28 28),Z3637,Z3637⟩⟩,⟨⟨Z877,(R (R Z5275 u42 42) u106 106),Z877,Z877⟩,⟨Z1847,Z5980,Z1847,Z1847⟩,⟨Z2771,(R Z6995 u28 28),Z2771,Z2771⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4915 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5427,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2052,(R Z6342 u52 52),Z2052,Z2052⟩,⟨(R u126 Z3201 126),(R Z7409 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z493,(R Z5065 u84 84),Z493,Z493⟩,⟨Z1498,(R (R Z5549 u42 42) u106 106),Z1498,Z1498⟩,⟨(R u63 Z2413 63),(R Z6596 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3472,(R (R Z7633 u24 24) u28 28),Z3472,Z3472⟩⟩,⟨⟨Z684,(R Z5194 u90 90),Z684,Z684⟩,⟨Z1724,Z5736,Z1724,Z1724⟩,⟨Z2611,(R Z6872 u52 52),Z2611,Z2611⟩,⟨Z3690,(R Z7759 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z926,(R Z5315 u90 90),Z926,Z926⟩,⟨Z1863,Z6028,Z1863,Z1863⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),Z7112,(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩,Z4079⟩⟩,⟨⟨⟨Z268,(R (R (R Z4942 u42 42) u90 90) u106 106),Z268,Z268⟩,⟨(R u121 Z1279 121),(R (R Z5454 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,Z6416,Z2196,Z2196⟩,⟨Z3318,(R Z7466 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z581 76),(R Z5088 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u63 Z1569 63),(R (R Z5598 u42 42) u106 106),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u46 Z2465 46),(R Z6682 u52 52),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3521,(R (R Z7693 u24 24) u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),Z5216,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1762 u106 106),(R (R Z5772 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2656,Z6894,Z2656,Z2656⟩,⟨Z3757,(R Z7789 u52 52),Z3757,Z3757⟩⟩,⟨⟨(R Z1044 u23 23),(R Z5340 u90 90),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1905,Z6108,Z1905,Z1905⟩,⟨(R u121 Z2955 121),Z7166,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4205⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4229,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1054,(R Z5346 u90 90),Z1054,Z1054⟩,⟨(R Z1922 u69 69),(R Z6130 u28 28),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u121 Z2960 121),Z7193,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z292,(R Z4948 u90 90),Z292,Z292⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5462,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2212,(R Z6452 u24 24),Z2212,Z2212⟩,⟨Z3324,(R Z7499 u52 52),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z586 76),(R Z5094 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u87 Z1584 87),(R (R Z5610 u42 42) u106 106),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2486,Z6708,Z2486,Z2486⟩,⟨Z3530,(R Z7701 u24 24),Z3530,Z3530⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5225 u42 42) u106 106),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1776,(R (R Z5781 u42 42) u106 106),Z1776,Z1776⟩,⟨Z2664,(R Z6899 u52 52),Z2664,Z2664⟩,⟨Z3780,Z7799,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4399,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1103,(R (R (R Z5376 u42 42) u90 90) u106 106),Z1103,Z1103⟩,⟨Z1957,Z6218,Z1957,Z1957⟩,⟨(R u57 Z3033 57),(R Z7252 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4979,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1388,Z5486,Z1388,Z1388⟩,⟨(R u46 Z2296 46),(R Z6508 u24 24),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3375,(R Z7530 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z620,(R (R (R Z5138 u42 42) u84 84) u106 106),Z620,Z620⟩,⟨Z1649,(R (R Z5653 u42 42) u106 106),Z1649,Z1649⟩,⟨(R u57 Z2515 57),(R Z6827 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3610,(R (R Z7725 u24 24) u52 52),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z845 65),Z5254,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,Z5826,Z1825,Z1825⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6957 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3832,(R Z7825 u52 52),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4583 u42 42) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1124,(R Z5403 u90 90),Z1124,Z1124⟩,⟨(R u7 Z1992 7),Z6292,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3119,Z7312,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5019 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5524,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6542 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3425,(R Z7588 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z657,(R Z5166 u84 84),Z657,Z657⟩,⟨(R u65 Z1692 65),(R (R Z5709 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6852,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3647,(R Z7743 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z887,Z5286,Z887,Z887⟩,⟨Z1852,(R Z5992 u28 28),Z1852,Z1852⟩,⟨(R u126 Z2816 126),(R Z7014 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3881⟩⟩,⟨⟨⟨Z164,Z4922,Z164,Z164⟩,⟨(R u87 Z1210 87),(R Z5434 u107 107),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6362 u28 28),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7437 u24 24),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z519,(R (R Z5073 u84 84) u90 90),Z519,Z519⟩,⟨(R u126 Z1541 126),Z5561,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z6632,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3500,Z7661,Z3500,Z3500⟩⟩,⟨⟨(R Z700 u110 110),(R Z5200 u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1738 u42 42),(R (R (R Z5756 u42 42) u106 106) u107 107),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2634 u52 52),(R Z6883 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3722,(R Z7765 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z958,(R Z5320 u90 90),Z958,Z958⟩,⟨Z1869,Z6046,Z1869,Z1869⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R Z7124 u24 24),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4247,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z1062 87),(R Z5352 u90 90),(R u87 Z1062 87),(R u87 Z1062 87)⟩,⟨(R u46 Z1926 46),Z6168,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2964 121),(R Z7217 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4954,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1358,(R (R Z5467 u42 42) u106 106),Z1358,Z1358⟩,⟨Z2250,Z6472,Z2250,Z2250⟩,⟨Z3333,(R Z7515 u24 24),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z590 76),(R Z5102 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z5615 u42 42) u106 106),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2490,Z6719,Z2490,Z2490⟩,⟨Z3564,(R Z7707 u24 24),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z796 76),Z5231,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1791,(R Z5794 u107 107),Z1791,Z1791⟩,⟨Z2700,(R Z6921 u24 24),Z2700,Z2700⟩,⟨Z3789,(R Z7806 u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4469,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1107,(R (R Z5382 u90 90) u107 107),Z1107,Z1107⟩,⟨Z1966,Z6232,Z1966,Z1966⟩,⟨(R u121 Z3059 121),Z7258,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4989,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,Z5504,Z1392,Z1392⟩,⟨Z2306,(R Z6516 u24 24),Z2306,Z2306⟩,⟨Z3382,(R Z7544 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z631,(R Z5142 u84 84),Z631,Z631⟩,⟨Z1653,(R (R Z5664 u42 42) u106 106),Z1653,Z1653⟩,⟨(R u121 Z2538 121),(R Z6832 u24 24),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3616,(R Z7729 u24 24),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z856 65),Z5263,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1833,Z5838,Z1833,Z1833⟩,⟨Z2755,Z6976,Z2755,Z2755⟩,⟨Z3840,(R Z7844 u52 52),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4635,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,Z5420,Z1128,Z1128⟩,⟨(R u7 Z1997 7),(R Z6308 u24 24),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7346 u24 24),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z440,Z5047,Z440,Z440⟩,⟨Z1478,Z5538,Z1478,Z1478⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6554 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3441,(R Z7592 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u46 Z665 46),(R Z5172 u84 84),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u65 Z1700 65),(R (R Z5713 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2596,Z6859,Z2596,Z2596⟩,⟨Z3656,(R Z7749 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5294,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1856,Z6008,Z1856,Z1856⟩,⟨(R u56 Z2826 56),(R Z7058 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3886⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z4933,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u57 Z1242 57),Z5438,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2097 57),(R Z6394 u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7444 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R (R Z5078 u42 42) u84 84) u90 90) u106 106),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1553,Z5572,Z1553,Z1553⟩,⟨Z2454,(R Z6646 u52 52),Z2454,Z2454⟩,⟨Z3508,(R Z7671 u52 52),Z3508,Z3508⟩⟩,⟨⟨(R Z704 u110 110),(R Z5206 u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1750,(R (R Z5762 u42 42) u106 106),Z1750,Z1750⟩,⟨Z2642,Z6887,Z2642,Z2642⟩,⟨Z3732,Z7771,Z3732,Z3732⟩⟩,⟨⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R Z5327 u90 90),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨Z1888,(R Z6062 u28 28),Z1888,Z1888⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7132 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4175 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4275 u42 42) u90 90) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,(R (R (R Z5363 u42 42) u90 90) u106 106),Z1076,Z1076⟩,⟨(R u46 Z1933 46),Z6184,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7240 u24 24),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z304 7),Z4966,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1369,(R Z5473 u107 107),Z1369,Z1369⟩,⟨(R Z2267 u12 12),Z6492,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3351,(R (R Z7520 u24 24) u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z594 76),(R Z5110 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1634,Z5626,Z1634,Z1634⟩,⟨(R Z2501 u110 110),Z6798,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3572,(R Z7711 u24 24),Z3572,Z3572⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5239,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5803 u107 107),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6926,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3806,(R Z7813 u52 52),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4515 u42 42) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1113,(R Z5390 u90 90),Z1113,Z1113⟩,⟨(R Z1974 u110 110),Z6248,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7276 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5002 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u76 Z1430 76),Z5513,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2332,(R Z6524 u24 24),Z2332,Z2332⟩,⟨Z3388,(R Z7555 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R (R Z5149 u42 42) u84 84) u106 106),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1657,(R (R Z5668 u42 42) u106 106),Z1657,Z1657⟩,⟨(R u121 Z2547 121),(R Z6839 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,(R Z7734 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z868,(R (R Z5271 u42 42) u106 106),Z868,Z868⟩,⟨(R Z1843 u52 52),Z5864,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2767,(R Z6986 u24 24),Z2767,Z2767⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4910 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5424,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u56 Z2044 56),Z6328,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3197 126),(R (R Z7360 u28 28) u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z5060 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1495,(R (R Z5545 u42 42) u106 106),Z1495,Z1495⟩,⟨Z2402,Z6580,Z2402,Z2402⟩,⟨Z3469,(R Z7596 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z680,(R Z5181 u84 84),Z680,Z680⟩,⟨Z1706,Z5728,Z1706,Z1706⟩,⟨Z2607,Z6865,Z2607,Z2607⟩,⟨Z3668,(R Z7753 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5308,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1860,Z6020,Z1860,Z1860⟩,⟨(R u63 Z2836 63),(R Z7084 u24 24),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4063⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4939 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1274 121),(R Z5445 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),(R Z6408 u24 24),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3306 126),Z7457,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5082 u84 84) u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u63 Z1563 63),Z5587,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2459,(R Z6668 u52 52),Z2459,Z2459⟩,⟨Z3515,(R (R Z7689 u24 24) u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5212 u42 42) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1759 u106 106),(R (R Z5768 u42 42) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2647,(R Z6891 u28 28),Z2647,Z2647⟩,⟨Z3752,Z7779,Z3752,Z3752⟩⟩,⟨⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R Z5334 u90 90),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨Z1897,Z6092,Z1897,Z1897⟩,⟨(R u121 Z2952 121),Z7153,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4315,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1099 u24 24) u54 54),(R Z5368 u90 90),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨(R u46 Z1942 46),(R Z6194 u28 28),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7245 u24 24),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4971,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1381,Z5481,Z1381,Z1381⟩,⟨(R u76 Z2287 76),(R Z6500 u24 24),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3357,(R Z7524 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z598 76),(R Z5122 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1640,Z5634,Z1640,Z1640⟩,⟨(R Z2506 u110 110),Z6814,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3591,(R (R Z7716 u24 24) u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z823 1),Z5243,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,Z5819,Z1819,Z1819⟩,⟨Z2719,Z6940,Z2719,Z2719⟩,⟨Z3827,(R Z7821 u52 52),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4559 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1118,(R Z5395 u90 90),Z1118,Z1118⟩,⟨(R u7 Z1984 7),Z6260,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3114,(R Z7296 u24 24),Z3114,Z3114⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5014 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1458,Z5517,Z1458,Z1458⟩,⟨(R Z2342 u110 110),(R Z6532 u24 24),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3415,(R Z7568 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R (R Z5153 u42 42) u84 84) u106 106),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u1 Z1666 1),Z5680,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R Z6844 u28 28),Z2560,Z2560⟩,⟨Z3641,(R (R Z7739 u28 28) u52 52),Z3641,Z3641⟩⟩,⟨⟨Z879,(R Z5278 u107 107),Z879,Z879⟩,⟨Z1848,Z5984,Z1848,Z1848⟩,⟨(R u126 Z2803 126),(R Z6996 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3866⟩⟩,⟨⟨⟨Z141,(R Z4916 u84 84),Z141,Z141⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5429,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2067,Z6348,Z2067,Z2067⟩,⟨(R u126 Z3203 126),(R Z7413 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z5066 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1499,(R Z5551 u107 107),Z1499,Z1499⟩,⟨(R u63 Z2415 63),Z6600,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3475,(R Z7636 u24 24),Z3475,Z3475⟩⟩,⟨⟨Z686,(R Z5195 u90 90),Z686,Z686⟩,⟨(R Z1734 u42 42),Z5743,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2612,Z6874,Z2612,Z2612⟩,⟨Z3691,(R Z7760 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R Z938 u23 23),(R Z5316 u90 90),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1864,Z6030,Z1864,Z1864⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z7119 u24 24),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,(R (R Z4083 u42 42) u106 106)⟩⟩,⟨⟨⟨Z269,(R (R Z4943 u90 90) u107 107),Z269,Z269⟩,⟨(R u121 Z1280 121),Z5457,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,Z6428,Z2198,Z2198⟩,⟨Z3319,(R Z7472 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z582 76),(R Z5089 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u63 Z1572 63),Z5604,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u46 Z2467 46),Z6688,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3522,(R (R (R Z7695 u24 24) u28 28) u52 52),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z722 7),Z5217,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1763 u106 106),(R (R Z5774 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2660,Z6895,Z2660,Z2660⟩,⟨Z3763,Z7791,Z3763,Z3763⟩⟩,⟨⟨(R Z1046 u23 23),(R (R (R Z5342 u42 42) u90 90) u106 106),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1914,Z6112,Z1914,Z1914⟩,⟨(R u121 Z2956 121),(R Z7172 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4231,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1056,(R Z5347 u90 90),Z1056,Z1056⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z6132 u28 28),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u121 Z2961 121),(R Z7200 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z293,(R Z4950 u90 90),Z293,Z293⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5464 u42 42) u106 106) u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2242,(R Z6456 u28 28),Z2242,Z2242⟩,⟨Z3325,(R Z7502 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z587 76),(R Z5096 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u87 Z1590 87),(R (R Z5611 u42 42) u106 106),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2487,(R Z6710 u52 52),Z2487,Z2487⟩,⟨Z3531,(R Z7702 u24 24),Z3531,Z3531⟩⟩,⟨⟨(R Z780 u12 12),Z5227,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1787,(R (R Z5784 u42 42) u106 106),Z1787,Z1787⟩,⟨Z2665,Z6900,Z2665,Z2665⟩,⟨Z3783,(R Z7801 u52 52),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4407,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1104,(R (R (R Z5377 u42 42) u90 90) u106 106),Z1104,Z1104⟩,⟨Z1960,Z6222,Z1960,Z1960⟩,⟨(R u57 Z3034 57),(R Z7253 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4981 u42 42) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1389,Z5490,Z1389,Z1389⟩,⟨(R u46 Z2297 46),(R Z6510 u24 24),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3376,(R Z7537 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z621,(R (R Z5139 u84 84) u107 107),Z621,Z621⟩,⟨Z1650,Z5658,Z1650,Z1650⟩,⟨(R u57 Z2516 57),(R (R Z6829 u24 24) u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3613,(R Z7726 u24 24),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5258 u42 42) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1827,Z5828,Z1827,Z1827⟩,⟨(R (R Z2743 u54 54) u61 61),Z6959,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3833,(R Z7828 u52 52),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4591 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1125,(R Z5406 u90 90),Z1125,Z1125⟩,⟨(R u7 Z1993 7),Z6294,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3120,(R Z7322 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z430 65),Z5030,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5528,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6548 u28 28),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3427,(R Z7589 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u46 Z659 46),(R Z5167 u84 84),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u65 Z1694 65),(R (R Z5710 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2587,Z6856,Z2587,Z2587⟩,⟨Z3649,(R Z7744 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z897,Z5287,Z897,Z897⟩,⟨Z1853,Z5996,Z1853,Z1853⟩,⟨(R u126 Z2818 126),(R Z7025 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3882⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4924,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5435,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6374,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u63 Z3231 63),(R Z7440 u24 24),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5074 u84 84) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 Z1542 126),Z5562,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6638,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3501,Z7662,Z3501,Z3501⟩⟩,⟨⟨(R Z701 u110 110),(R Z5201 u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1739,(R (R (R Z5757 u42 42) u106 106) u107 107),Z1739,Z1739⟩,⟨(R Z2635 u52 52),Z6884,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3725,(R (R Z7766 u28 28) u52 52),Z3725,Z3725⟩⟩,⟨⟨(R u87 Z961 87),(R Z5321 u90 90),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1870,Z6056,Z1870,Z1870⟩,⟨(R u57 Z2939 57),(R (R Z7126 u24 24) u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4135 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4255 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 Z1064 87),(R (R (R Z5353 u42 42) u90 90) u106 106),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1928,Z6172,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7227 u24 24),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4956 u42 42) u106 106),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1363 u28 28),(R (R Z5468 u42 42) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,Z6476,Z2259,Z2259⟩,⟨Z3335,(R Z7516 u24 24),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5105 u42 42) u84 84) u106 106),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5618 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2497,Z6725,Z2497,Z2497⟩,⟨Z3566,(R Z7708 u24 24),Z3566,Z3566⟩⟩,⟨⟨(R u76 Z797 76),Z5233,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1794,(R Z5796 u107 107),Z1794,Z1794⟩,⟨Z2706,(R Z6922 u28 28),Z2706,Z2706⟩,⟨Z3801,Z7808,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4473 u42 42) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R (R Z5383 u90 90) u107 107),Z1108,Z1108⟩,⟨Z1969,Z6236,Z1969,Z1969⟩,⟨(R (R Z3069 u107 107) u127 127),Z7261,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4992 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,Z5509,Z1393,Z1393⟩,⟨Z2308,(R Z6518 u24 24),Z2308,Z2308⟩,⟨Z3384,Z7545,Z3384,Z3384⟩⟩,⟨⟨Z632,(R Z5143 u84 84),Z632,Z632⟩,⟨Z1654,(R (R Z5665 u42 42) u106 106),Z1654,Z1654⟩,⟨(R u121 Z2541 121),(R Z6834 u24 24),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3617,(R Z7731 u24 24),Z3617,Z3617⟩⟩,⟨⟨Z859,(R (R (R Z5268 u42 42) u106 106) u107 107),Z859,Z859⟩,⟨Z1836,Z5845,Z1836,Z1836⟩,⟨Z2758,Z6981,Z2758,Z2758⟩,⟨Z3854,(R Z7848 u52 52),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4679,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5421 u42 42) u106 106),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2030,Z6316,Z2030,Z2030⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7349 u24 24),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5057 u84 84) u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1484,(R (R (R Z5542 u42 42) u106 106) u107 107),Z1484,Z1484⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z6562 u28 28) u52 52),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3443,(R Z7593 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u46 Z667 46),(R Z5173 u84 84),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u65 Z1701 65),(R (R Z5715 u42 42) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2598,(R Z6861 u52 52),Z2598,Z2598⟩,⟨Z3661,(R Z7750 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R Z913 u84 84),Z5298,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1857,Z6012,Z1857,Z1857⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z7066 u52 52),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4935,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1244 57),Z5439,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2099 57),Z6400,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7451 u28 28) u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1554,Z5573,Z1554,Z1554⟩,⟨(R u46 Z2455 46),Z6652,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3509,(R Z7676 u52 52),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z707 7),Z5208,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1751,(R (R Z5763 u42 42) u106 106),Z1751,Z1751⟩,⟨Z2644,Z6888,Z2644,Z2644⟩,⟨Z3735,Z7772,Z3735,Z3735⟩⟩,⟨⟨(R (R Z993 u24 24) u52 52),(R Z5328 u90 90),(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨Z1893,Z6068,Z1893,Z1893⟩,⟨(R u121 Z2949 121),(R (R Z7135 u28 28) u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4181 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4279 u90 90) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1082,(R Z5365 u90 90),Z1082,Z1082⟩,⟨(R u46 Z1935 46),Z6188,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3020 57),(R Z7241 u24 24),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4967,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1375,(R Z5474 u107 107),Z1375,Z1375⟩,⟨(R (R Z2268 u12 12) u42 42),(R (R Z6494 u24 24) u28 28),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3352,(R Z7521 u24 24),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5117 u42 42) u84 84) u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1637,Z5627,Z1637,Z1637⟩,⟨(R Z2502 u110 110),(R Z6804 u52 52),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3575,(R Z7713 u24 24),Z3575,Z3575⟩⟩,⟨⟨Z811,Z5240,Z811,Z811⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R Z5807 u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R Z2716 u84 84),(R Z6930 u52 52),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3809,Z7814,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4527,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R Z5391 u90 90),Z1114,Z1114⟩,⟨(R Z1975 u110 110),(R Z6252 u24 24),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7281 u52 52),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z5008,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u76 Z1439 76),Z5514,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2334,(R (R Z6526 u24 24) u52 52),Z2334,Z2334⟩,⟨Z3390,Z7560,Z3390,Z3390⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z5150 u42 42) u84 84) u106 106),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1658,(R (R Z5670 u42 42) u106 106),Z1658,Z1658⟩,⟨(R u121 Z2548 121),(R Z6840 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,(R Z7736 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z873,(R (R Z5272 u42 42) u106 106),Z873,Z873⟩,⟨Z1845,Z5964,Z1845,Z1845⟩,⟨Z2769,(R Z6992 u28 28),Z2769,Z2769⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4911 u42 42) u84 84) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5425,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u56 Z2046 56),Z6336,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u126 Z3199 126),Z7382,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z5061 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1496,(R (R Z5546 u42 42) u106 106),Z1496,Z1496⟩,⟨(R u63 Z2404 63),Z6584,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3470,Z7607,Z3470,Z3470⟩⟩,⟨⟨Z681,(R Z5183 u84 84),Z681,Z681⟩,⟨Z1712,Z5732,Z1712,Z1712⟩,⟨Z2608,(R Z6867 u52 52),Z2608,Z2608⟩,⟨Z3670,(R Z7754 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z917,(R Z5313 u90 90),Z917,Z917⟩,⟨Z1861,(R Z6022 u52 52),Z1861,Z1861⟩,⟨Z2837,(R Z7093 u52 52),Z2837,Z2837⟩,Z4067⟩⟩,⟨⟨⟨Z247,(R Z4940 u90 90),Z247,Z247⟩,⟨(R u121 Z1276 121),Z5446,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6410 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7458,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5083 u84 84) u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1565,(R (R Z5588 u42 42) u106 106),Z1565,Z1565⟩,⟨Z2461,Z6672,Z2461,Z2461⟩,⟨Z3517,(R (R Z7690 u24 24) u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z716 7),Z5214,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1760 u106 106),(R (R Z5769 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2649,Z6892,Z2649,Z2649⟩,⟨Z3754,Z7787,Z3754,Z3754⟩⟩,⟨⟨Z1023,(R Z5335 u90 90),Z1023,Z1023⟩,⟨Z1902,(R Z6094 u52 52),Z1902,Z1902⟩,⟨(R u121 Z2953 121),Z7158,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4331 u42 42) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R (R Z5373 u42 42) u90 90) u106 106) u107 107),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z1951,(R Z6196 u28 28),Z1951,Z1951⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7246 u24 24) u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4973,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1384,Z5482,Z1384,Z1384⟩,⟨(R u76 Z2288 76),(R Z6502 u24 24),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3359,(R Z7526 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z599,(R Z5123 u84 84),Z599,Z599⟩,⟨Z1641,Z5638,Z1641,Z1641⟩,⟨Z2507,Z6821,Z2507,Z2507⟩,⟨Z3593,(R Z7717 u24 24),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z828 1),Z5245,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1820,Z5821,Z1820,Z1820⟩,⟨Z2732,(R Z6944 u52 52),Z2732,Z2732⟩,⟨Z3828,Z7822,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4567 u42 42) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1119,(R Z5397 u90 90),Z1119,Z1119⟩,⟨(R u7 Z1986 7),Z6268,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3115,(R Z7297 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5015 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,Z5519,Z1461,Z1461⟩,⟨(R Z2344 u110 110),(R Z6534 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3417,(R (R Z7578 u24 24) u28 28),Z3417,Z3417⟩⟩,⟨⟨Z652,(R (R (R Z5155 u42 42) u84 84) u106 106),Z652,Z652⟩,⟨(R u1 Z1669 1),Z5683,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6846 u28 28) u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3642,(R Z7740 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z880,(R Z5279 u107 107),Z880,Z880⟩,⟨Z1849,(R Z5986 u24 24),Z1849,Z1849⟩,⟨(R u126 Z2806 126),(R Z6997 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3868⟩⟩,⟨⟨⟨Z160,(R Z4917 u84 84),Z160,Z160⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5431,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6356,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u126 Z3204 126),Z7418,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z5068 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 Z1530 126),(R Z5552 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u63 Z2418 63),Z6620,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3489,(R Z7639 u24 24),Z3489,Z3489⟩⟩,⟨⟨Z689,(R Z5196 u90 90),Z689,Z689⟩,⟨Z1735,(R (R (R Z5753 u42 42) u106 106) u107 107),Z1735,Z1735⟩,⟨Z2613,(R Z6876 u52 52),Z2613,Z2613⟩,⟨Z3692,(R (R Z7761 u28 28) u52 52),Z3692,Z3692⟩⟩,⟨⟨(R Z940 u23 23),(R (R (R Z5317 u42 42) u90 90) u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1865,Z6032,Z1865,Z1865⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R Z7120 u24 24),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨Z270,(R Z4944 u90 90),Z270,Z270⟩,⟨(R Z1282 u90 90),Z5458,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2202,Z6440,Z2202,Z2202⟩,⟨Z3321,(R Z7484 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z583 76),(R Z5091 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1574 u23 23),Z5606,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u46 Z2469 46),Z6690,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3524,(R (R Z7696 u24 24) u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),Z5218,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1764 u106 106),(R (R Z5775 u42 42) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2661,Z6896,Z2661,Z2661⟩,⟨Z3775,(R Z7792 u52 52),Z3775,Z3775⟩⟩,⟨⟨(R Z1049 u23 23),(R (R Z5343 u90 90) u107 107),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6124,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2957 121),Z7173,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4215 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37623 ok37623)
