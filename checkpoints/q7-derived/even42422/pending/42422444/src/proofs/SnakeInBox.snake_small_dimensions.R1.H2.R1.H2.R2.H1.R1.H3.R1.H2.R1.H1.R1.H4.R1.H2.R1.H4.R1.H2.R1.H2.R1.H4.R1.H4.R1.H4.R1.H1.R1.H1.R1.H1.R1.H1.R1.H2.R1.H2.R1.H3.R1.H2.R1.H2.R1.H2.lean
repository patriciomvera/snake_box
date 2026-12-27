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
private def s37623 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 128657491050507) (lf 8781623070961850581072) (lf 90117)) (node (lf 164929764409356) (lf 1053962171115716652) (lf 164929764409356) (lf 164929764409356)) (node (lf 7449747535) (lf 1117021358502264918) (lf 7449747535) (lf 7449747535)) (node (lf 210014103650366) (lf 909823891147931660) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 112711552966797) (lf 123157785837626) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802102669479) (lf 125359358771252) (lf 135802102669479) (lf 135802102669479)) (node (lf 15034212570) (lf 138000521674774) (lf 15034212570) (lf 15034212570)) (node (lf 3195179) (lf 127555698081814) (lf 3195179) (lf 3195179))) (node (node (lf 14563942537) (lf 15032811560) (lf 14563942537) (lf 14563942537)) (node (lf 106115691389089) (lf 8633941019886220738618) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407277777095) (lf 138003608895582) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457381) (lf 8781541981979301953572) (lf 3457381) (lf 3457381))) (node (node (lf 15235063971) (lf 1117018059967332392) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 9150611986836148224064) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023669) (lf 972874285662797832) (lf 2023669) (lf 2023669)) (node (lf 94561490010119) (lf 999917876343980120) (lf 94561490010119) (lf 94561490010119)))) (node (node (node (lf 1597603) (lf 109961632350248) (lf 1597603) (lf 1597603)) (node (lf 103915460010125) (lf 119858981683252) (lf 103915460010125) (lf 103915460010125)) (node (lf 15034097864) (lf 1117021365481701482) (lf 15034097864) (lf 15034097864)) (node (lf 3547567) (lf 7674584206371291693076) (lf 3547567) (lf 3547567))) (node (node (lf 5436088337) (lf 1026930676673052744) (lf 5436088337) (lf 5436088337)) (node (lf 136352328261814) (lf 8633913996089433210934) (lf 136352328261814) (lf 136352328261814)) (node (lf 1153045214564843680) (lf 1130496975696117792) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522871) (lf 7305676349792728727578) (lf 3522871) (lf 3522871))) (node (node (lf 120409073868947) (lf 864793387331960872) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 123157785264186) (lf 1597507) (lf 1597507)) (node (lf 1117020816129425608) (lf 1130514569895690302) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3482023) (lf 891813892429758502) (lf 3482023) (lf 3482023))) (node (node (lf 55528894341157) (lf 6863008545114027376684) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502125705) (lf 1117002666804428872) (lf 119310502125705) (lf 119310502125705)) (node (lf 2040053) (lf 7674728314962298044424) (lf 2040053) (lf 2040053)) (node (lf 102258474123275) (lf 936857586492899398) (lf 102258474123275) (lf 102258474123275)))) (node (node (node (lf 13221568645) (lf 119858311430188) (lf 13221568645) (lf 13221568645)) (node (lf 1958055) (lf 112163071459380) (lf 1958055) (lf 1958055)) (node (lf 52232775720983) (lf 1130514566271811592) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244303) (lf 936849887495585812) (lf 3244303) (lf 3244303))) (node (node (lf 7748434236364146507923) (lf 128657491460202) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 8486403093894271664182) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504007363) (lf 134701986922534) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 972874287273410592) (lf 3227973) (lf 3227973))) (node (node (lf 846764701413228692) (lf 1035933474257109032) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 6778593349) (lf 9150639005135377612858) (lf 6778593349) (lf 6778593349)) (node (lf 131407411765419) (lf 1130534362313244752) (lf 131407411765419) (lf 131407411765419)) (node (lf 3416479) (lf 7969876238833885413418) (lf 3416479) (lf 3416479))) (node (node (lf 10847144904496058220550) (lf 8633913990591875072044) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262142083443753096) (lf 126457528238166) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136356019617974) (lf 5903624713299868942348) (lf 136356019617974) (lf 136356019617974)) (node (lf 1116992771199516683) (lf 7674728344649111994430) (lf 1116992771199516683) (lf 1116992771199516683)))) (node (node (node (lf 79791760605864921497911300) (lf 128653330300980) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 837769598262853778) (lf 15034056756) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101272265) (lf 1103500665357533196) (lf 15101272265) (lf 15101272265)) (node (lf 3211553) (lf 792723704437309462) (lf 3211553) (lf 3211553))) (node (node (lf 10134659209) (lf 900814488306286632) (lf 10134659209) (lf 10134659209)) (node (lf 34638576148511) (lf 1117012566570106934) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108474179749) (lf 138004279935018) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260753) (lf 882802294994272292) (lf 3260753) (lf 3260753))) (node (node (lf 158331889238032) (lf 128656551526440) (lf 158331889238032) (lf 158331889238032)) (node (lf 47834057990211) (lf 123158187917376) (lf 47834057990211) (lf 47834057990211)) (node (lf 909419) (lf 792723703497785352) (lf 909419) (lf 909419)) (node (lf 125354795368459) (lf 972881984928546878) (lf 125354795368459) (lf 125354795368459))) (node (node (lf 10994736881380117200906) (lf 9150485875051465343020) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306155323595) (lf 1117019165116268646) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056411) (lf 6272586616372495335436) (lf 2056411) (lf 2056411)) (node (lf 1116998268757737483) (lf 7969930296323065118788) (lf 1116998268757737483) (lf 1116998268757737483))))) (node (node (node (node (lf 155659) (lf 1035953265466703883) (lf 155659) (lf 155659)) (node (lf 103915728511147) (lf 1053965469650599980) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989319) (lf 136354476015736) (lf 6375989319) (lf 6375989319)) (node (lf 141303889002688) (lf 936849886958714892) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 918828892453707908) (lf 900825489059938368) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135802505322647) (lf 1053967664244621364) (lf 135802505322647) (lf 135802505322647)) (node (lf 141302345490649) (lf 1130525562327777302) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375405) (lf 8191210135125922136086) (lf 3375405) (lf 3375405))) (node (node (lf 972865490509791368) (lf 136347495333928) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115557171377) (lf 981894682412384314) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143526599) (lf 138004682637422) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424615) (lf 1071984265669754916) (lf 3424615) (lf 3424615))) (node (node (lf 8338730055520019054755) (lf 819749693805723692) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166948361) (lf 112163608510536) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007219) (lf 882806691161735176) (lf 2007219) (lf 2007219)) (node (lf 837764092583575563) (lf 130857454403694) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 1409359877) (lf 15033663528) (lf 1409359877) (lf 1409359877)) (node (lf 8707655931444491223180) (lf 1053942375476805684) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839151123) (lf 9150639029324633423974) (lf 5839151123) (lf 5839151123)) (node (lf 3227913) (lf 7674593213570546450452) (lf 3227913) (lf 3227913))) (node (node (lf 3422724115) (lf 14631403676) (lf 3422724115) (lf 3422724115)) (node (lf 32439015923739) (lf 864791189785149494) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181475939) (lf 134705744969760) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 972874286870757402) (lf 3473723) (lf 3473723))) (node (node (lf 981886983818403986) (lf 119859250151464) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 5033746499) (lf 1035947773545726010) (lf 5033746499) (lf 5033746499)) (node (lf 136355080093896) (lf 1130534361105285182) (lf 136355080093896) (lf 136355080093896)) (node (lf 3424627) (lf 999900283486847014) (lf 3424627) (lf 3424627))) (node (node (lf 125905692565637) (lf 981884785868062764) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455598217) (lf 1117012567778066504) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121147495) (lf 7674737322161552801800) (lf 8121147495) (lf 8121147495)) (node (lf 125351036878855) (lf 1071965575314260038) (lf 125351036878855) (lf 125351036878855)))) (node (node (node (lf 11074183301) (lf 1053936881274535980) (lf 11074183301) (lf 11074183301)) (node (lf 12886352044) (lf 1026926274868150324) (lf 12886352044) (lf 12886352044)) (node (lf 65426780905495) (lf 1130525561388253192) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195157) (lf 7674728321559367811092) (lf 3195157) (lf 3195157))) (node (node (lf 10537312403) (lf 128657894113386) (lf 10537312403) (lf 10537312403)) (node (lf 12953559227) (lf 123158994010166) (lf 12953559227) (lf 12953559227)) (node (lf 1876069) (lf 1130507971215212582) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 855785095008075808) (lf 3260743) (lf 3260743))) (node (node (lf 2214846491) (lf 109956934729768) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 1008916280579260480) (lf 125907840311491) (lf 125907840311491)) (node (lf 9224444023324234301610) (lf 134706148212846) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3441023) (lf 1044946175633473578) (lf 3441023) (lf 3441023))) (node (node (lf 127005875298467) (lf 864785692227010604) (lf 127005875298467) (lf 127005875298467)) (node (lf 1486246156383641610) (lf 125358956970084) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 206716307161176) (lf 792714907673067532) (lf 206716307161176) (lf 206716307161176)) (node (lf 102260353220619) (lf 8191246185913173721150) (lf 102260353220619) (lf 102260353220619)))) (node (node (node (lf 13422895236) (lf 900819991501799478) (lf 13422895236) (lf 13422895236)) (node (lf 1387137825643986964) (lf 136353133035572) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066955) (lf 1103472078591655956) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195173) (lf 101166882144278) (lf 3195173) (lf 3195173))) (node (node (lf 12416458903) (lf 123156845396008) (lf 12416458903) (lf 12416458903)) (node (lf 11732417495893935570974) (lf 8486529194683838267446) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 9003074083391570215076) (lf 134702926528574) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359063) (lf 127555161325604) (lf 3359063) (lf 3359063))) (node (node (lf 15100813469) (lf 126450683002920) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768159698950) (lf 1116998268757917760) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960551) (lf 7231871349203642138632) (lf 7449960551) (lf 7449960551)) (node (lf 136349911810059) (lf 972885283463430212) (lf 136349911810059) (lf 136349911810059))) (node (node (lf 102815948431523) (lf 1035940076024807468) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323589) (lf 126458467762262) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056381) (lf 1044919785340747788) (lf 2056381) (lf 2056381)) (node (lf 109956934729739) (lf 8781623064364780814404) (lf 109956934729739) (lf 109956934729739))))) (node (node (node (node (lf 548883) (lf 1117019159478976523) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 9150611975841031946284) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465225) (lf 1053968771272491110) (lf 5436465225) (lf 5436465225)) (node (lf 3227907) (lf 7453340366678639755276) (lf 3227907) (lf 3227907))) (node (node (lf 253963) (lf 123158188490816) (lf 253963) (lf 253963)) (node (lf 9076653869361651925142) (lf 1117021358502264884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345490593) (lf 1130496975293464602) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522861) (lf 1044946174291296278) (lf 3522861) (lf 3522861))) (node (node (lf 972878685320413320) (lf 112162400288808) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 141300197695649) (lf 9150485882748046737466) (lf 141300197695649) (lf 141300197695649)) (node (lf 8781695141208057757862) (lf 134703463465030) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3441003) (lf 882802295128490022) (lf 3441003) (lf 3441003))) (node (node (lf 55528894275619) (lf 112161729183788) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912455614661) (lf 1035940077903855688) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023603) (lf 127555697967112) (lf 2023603) (lf 2023603)) (node (lf 94563771711499) (lf 972881985465417790) (lf 94563771711499) (lf 94563771711499)))) (node (node (node (lf 2483134469) (lf 136349911810088) (lf 2483134469) (lf 2483134469)) (node (lf 1450155) (lf 112162668757044) (lf 1450155) (lf 1450155)) (node (lf 680005) (lf 1130496974085505032) (lf 680005) (lf 680005)) (node (lf 3178765) (lf 855780696156258324) (lf 3178765) (lf 3178765))) (node (node (lf 10403094675) (lf 128656551936106) (lf 10403094675) (lf 10403094675)) (node (lf 1414162721943142426) (lf 8486367065097252634678) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913024067) (lf 138000521789476) (lf 6913024067) (lf 6913024067)) (node (lf 3375425) (lf 792723705108398112) (lf 3375425) (lf 3375425))) (node (node (lf 103914654638235) (lf 1053944574500093992) (lf 103914654638235) (lf 103914654638235)) (node (lf 15235326147) (lf 1035951072080609338) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 1130525565549002822) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375481) (lf 7969876236634862157862) (lf 3375481) (lf 3375481))) (node (node (lf 125355399856260) (lf 9150404810258172526636) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107668971721) (lf 8486529204579442917448) (lf 128107668971721) (lf 128107668971721)) (node (lf 974935) (lf 1044946173351772168) (lf 974935) (lf 974935)) (node (lf 128649974415371) (lf 127557308973136) (lf 128649974415371) (lf 128649974415371)))) (node (node (node (lf 188423) (lf 105563585773620) (lf 188423) (lf 188423)) (node (lf 3557187619) (lf 112163608395828) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038389123694614) (lf 1103463281961631756) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3277079) (lf 8781587009179482718228) (lf 3277079) (lf 3277079))) (node (node (lf 10256632915856606773254) (lf 1117018062383415396) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559197) (lf 1117004869988712502) (lf 12953559197) (lf 12953559197)) (node (lf 1603336999258325028) (lf 134701986955306) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162443) (lf 1044942876427452448) (lf 3162443) (lf 3162443))) (node (node (lf 2080595991) (lf 1035937872303685672) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 9150485886046581620800) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906726093) (lf 792710509358055432) (lf 15906726093) (lf 15906726093)) (node (lf 94568469331979) (lf 107764488994884) (lf 94568469331979) (lf 94568469331979))) (node (node (lf 162730472685604) (lf 8633941012189639344172) (lf 162730472685604) (lf 162730472685604)) (node (lf 129207314784459) (lf 125359359623268) (lf 129207314784459) (lf 129207314784459)) (node (lf 141303956185273) (lf 7305577262904345001996) (lf 141303956185273) (lf 141303956185273)) (node (lf 1053944574500093963) (lf 1044953873557159998) (lf 1053944574500093963) (lf 1053944574500093963)))) (node (node (node (lf 614411) (lf 1026920781068402742) (lf 614411) (lf 614411)) (node (lf 34638307581975) (lf 126450683002932) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126021967331868874) (lf 138001058529300) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227943) (lf 999895884366594070) (lf 3227943) (lf 3227943))) (node (node (lf 14564139159) (lf 1116987273641295912) (lf 14564139159) (lf 14564139159)) (node (lf 12819325111) (lf 9150639002936354357302) (lf 12819325111) (lf 12819325111)) (node (lf 61029808136231) (lf 134703463399494) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211615) (lf 936849888569327652) (lf 3211615) (lf 3211615))) (node (node (lf 1335331) (lf 128657491050536) (lf 1335331) (lf 1335331)) (node (lf 126457260597442) (lf 1053962172457893952) (lf 126457260597442) (lf 126457260597442)) (node (lf 3014766) (lf 7969759126551875895304) (lf 3014766) (lf 3014766)) (node (lf 3489988619) (lf 936857585956028486) (lf 3489988619) (lf 3489988619))) (node (node (lf 15771984035) (lf 123156845740076) (lf 15771984035) (lf 15771984035)) (node (lf 1062963875027697860) (lf 126458870415446) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007277) (lf 6272631652368769122316) (lf 2007277) (lf 2007277)) (node (lf 15034056715) (lf 7969930297422576746566) (lf 15034056715) (lf 15034056715))))) (node (node (node (node (lf 1335429) (lf 10469408808) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 864791188308672564) (lf 97318390243469) (lf 97318390243469)) (node (lf 123159329734856) (lf 1053967672163516516) (lf 123159329734856) (lf 123159329734856)) (node (lf 3318163) (lf 1044946173620207628) (lf 3318163) (lf 3318163))) (node (node (lf 2214731789) (lf 1116998271174115392) (lf 2214731789) (lf 2214731789)) (node (lf 12953526455) (lf 981886985562439734) (lf 12953526455) (lf 12953526455)) (node (lf 141302345375905) (lf 1130512368456482842) (lf 141302345375905) (lf 141302345375905)) (node (lf 3473717) (lf 1071984264730230806) (lf 3473717) (lf 3473717))) (node (node (lf 10404224882845061103626) (lf 1026920777309929512) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9445602264933595545760) (lf 1035940076964331578) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136904835916005) (lf 134704671424600) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375473) (lf 127555161341990) (lf 3375473) (lf 3375473))) (node (node (lf 29139809902597) (lf 1026915279751774252) (lf 29139809902597) (lf 29139809902597)) (node (lf 119311039013063) (lf 123158724788296) (lf 119311039013063) (lf 119311039013063)) (node (lf 1859795) (lf 7674701293364533772296) (lf 1859795) (lf 1859795)) (node (lf 1035922479140667403) (lf 936856486981271620) (lf 1035922479140667403) (lf 1035922479140667403)))) (node (node (node (lf 4630814725) (lf 864785696924631084) (lf 4630814725) (lf 4630814725)) (node (lf 1400999) (lf 1026922976333217844) (lf 1400999) (lf 1400999)) (node (lf 5973254165) (lf 138001058430984) (lf 5973254165) (lf 5973254165)) (node (lf 3293453) (lf 972874286468104212) (lf 3293453) (lf 3293453))) (node (node (lf 12013723795) (lf 128653330301014) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 900819986804178998) (lf 105015911276715) (lf 105015911276715)) (node (lf 15772459235) (lf 1103500666968145956) (lf 15772459235) (lf 15772459235)) (node (lf 3522881) (lf 7453250305681208459296) (lf 3522881) (lf 3522881))) (node (node (lf 88521223348365) (lf 105558888153128) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 8634103149472806371386) (lf 14161633475) (lf 14161633475)) (node (lf 1630361895557480490) (lf 1130525565817438282) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3473785) (lf 855785095679164458) (lf 3473785) (lf 3473785))) (node (node (lf 30239321546787) (lf 981886984891351084) (lf 30239321546787) (lf 30239321546787)) (node (lf 8560262142083443769540) (lf 9150620998433449492552) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986667575) (lf 8781623031379431981064) (lf 7986667575) (lf 7986667575)) (node (lf 1026920777309929483) (lf 127558248497246) (lf 1026920777309929483) (lf 1026920777309929483)))) (node (node (node (lf 40134925950981) (lf 14631010356) (lf 40134925950981) (lf 40134925950981)) (node (lf 12282388643) (lf 1035937872303685684) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882121) (lf 138000521592844) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195163) (lf 6272586621870053474326) (lf 3195163) (lf 3195163))) (node (node (lf 84023517546408279781031942) (lf 94561490010152) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244535) (lf 123159933534262) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108474425509) (lf 1130512369530224682) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342667) (lf 828753601907441700) (lf 3342667) (lf 3342667))) (node (node (lf 6375596055) (lf 14631403560) (lf 6375596055) (lf 6375596055)) (node (lf 1026932878448541828) (lf 1026932878112227392) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906480301) (lf 792716006916276232) (lf 15906480301) (lf 15906480301)) (node (lf 105563585773579) (lf 15570763952) (lf 105563585773579) (lf 105563585773579))) (node (node (lf 1400875) (lf 981894681472860204) (lf 1400875) (lf 1400875)) (node (lf 128657491853515) (lf 1035953272311824484) (lf 128657491853515) (lf 128657491853515)) (node (lf 9445854497302812229816) (lf 8191020978444014092300) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 119859652853771) (lf 1044943978355015748) (lf 119859652853771) (lf 119859652853771)))) (node (node (node (lf 9887652990688889487364) (lf 864793393506025530) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101717107957927) (lf 125358956118068) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 1130488178931875862) (lf 1826911) (lf 1826911)) (node (lf 3424553) (lf 882806692101259286) (lf 3424553) (lf 3424553))) (node (node (lf 12416360585) (lf 109955995041832) (lf 12416360585) (lf 12416360585)) (node (lf 175926223028256) (lf 981890284365807674) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400242012120989734) (lf 134704134488144) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3514795) (lf 1044939578160955428) (lf 3514795) (lf 3514795))) (node (node (lf 3422904355) (lf 128657893703720) (lf 3422904355) (lf 3422904355)) (node (lf 44535120453701) (lf 1053965470992777280) (lf 44535120453701) (lf 44535120453701)) (node (lf 974899) (lf 882802293115224072) (lf 974899) (lf 974899)) (node (lf 126450682626059) (lf 1071965574777389126) (lf 126450682626059) (lf 126450682626059))) (node (node (lf 1417261) (lf 1116987273641639980) (lf 1417261) (lf 1417261)) (node (lf 1062963875027648652) (lf 1053967664244621398) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7449862207) (lf 7305676342096147333132) (lf 7449862207) (lf 7449862207)) (node (lf 136353133035531) (lf 1071984267951456326) (lf 136353133035531) (lf 136353133035531)))))) (node (node (node (node (node (lf 155653) (lf 136354072559627) (lf 1071984268622544976) (lf 155653)) (node (lf 1351104630041640972) (lf 1117012565899018284) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 125359359737956) (lf 5302214727) (lf 5302214727)) (node (lf 17249018081) (lf 127555161128972) (lf 17249018081) (lf 17249018081))) (node (node (lf 94568470126724) (lf 1026922980091658298) (lf 94568470126724) (lf 94568470126724)) (node (lf 105015642841239) (lf 128657893703732) (lf 105015642841239) (lf 105015642841239)) (node (lf 1835231) (lf 134702523662358) (lf 1835231) (lf 1835231)) (node (lf 3244331) (lf 1071957876451164182) (lf 3244331) (lf 3244331))) (node (node (lf 14564139169) (lf 125351036878888) (lf 14564139169) (lf 14564139169)) (node (lf 141300197744825) (lf 9150449853951027707962) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407277777063) (lf 16443572400) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539301) (lf 1044946175230820388) (lf 3539301) (lf 3539301))) (node (node (lf 12013854883) (lf 1053968763756265512) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 8634112159970596012096) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056437) (lf 127555161096200) (lf 2056437) (lf 2056437)) (node (lf 94561490010123) (lf 127557845778520) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 106663500726404) (lf 13691486248) (lf 106663500726404) (lf 106663500726404)) (node (lf 130303739076749) (lf 123157516566580) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 8634112179761805312100) (lf 1728595) (lf 1728595)) (node (lf 3383707) (lf 1044925283435839508) (lf 3383707) (lf 3383707))) (node (node (lf 1204243) (lf 1035937875927810120) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 9150422830154240180278) (lf 1531963) (lf 1531963)) (node (lf 1153045214162190496) (lf 134701986873376) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3359035) (lf 7453250302382673575962) (lf 3359035) (lf 3359035))) (node (node (lf 102265051635858) (lf 900822184887795752) (lf 102265051635858) (lf 102265051635858)) (node (lf 4765294659) (lf 1035930175722405946) (lf 4765294659) (lf 4765294659)) (node (lf 136355080093924) (lf 1130517868430622782) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539313) (lf 909828290939273254) (lf 3539313) (lf 3539313))) (node (node (lf 55528894275589) (lf 7084369473998944649260) (lf 55528894275589) (lf 55528894275589)) (node (lf 128106595147913) (lf 1026940575230492744) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007269) (lf 7969876220142187741192) (lf 2007269) (lf 2007269)) (node (lf 105557411659787) (lf 972886383511928902) (lf 105557411659787) (lf 105557411659787)))) (node (node (node (lf 10000375941) (lf 123156846313516) (lf 10000375941) (lf 10000375941)) (node (lf 1958079) (lf 105558888153140) (lf 1958079) (lf 1958079)) (node (lf 48934106488855) (lf 1130517864806744072) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 127555698065428) (lf 3260687) (lf 3260687))) (node (node (lf 1220629) (lf 136354072854648) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 8633977046484216512566) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15504007331) (lf 138000521805862) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 999895885037682720) (lf 3162439) (lf 3162439))) (node (node (lf 846764701413228684) (lf 1053947873035026472) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11953940559313576148996) (lf 918844288031850560) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 129207851638955) (lf 134705745428568) (lf 129207851638955) (lf 129207851638955)) (node (lf 3359103) (lf 1044942877098541098) (lf 3359103) (lf 3359103))) (node (node (lf 88859811120682653817520134) (lf 9150422824656682041388) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 128656551526486) (lf 1663051) (lf 1663051)) (node (lf 2039929) (lf 6051198665889813790732) (lf 2039929) (lf 2039929)) (node (lf 864793387331960843) (lf 7969876249829001691198) (lf 864793387331960843) (lf 864793387331960843)))) (node (node (node (lf 9740205152082650513412) (lf 136349911810100) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 29140480991253) (lf 125358016593972) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711950553) (lf 134705744805900) (lf 16711950553) (lf 16711950553)) (node (lf 3244321) (lf 1044925283570057238) (lf 3244321) (lf 3244321))) (node (node (lf 12416376981) (lf 112161729118248) (lf 12416376981) (lf 12416376981)) (node (lf 4228341815) (lf 1026943872557416502) (lf 4228341815) (lf 4228341815)) (node (lf 9003074085041039229124) (lf 1130534359763107882) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3342673) (lf 891809494249029668) (lf 3342673) (lf 3342673))) (node (node (lf 158333969637406) (lf 136353133035560) (lf 158333969637406) (lf 158333969637406)) (node (lf 98530627489893313900199942) (lf 1026926274868330560) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909415) (lf 1044925282630533128) (lf 909415) (lf 909415)) (node (lf 126454307012619) (lf 127556100948030) (lf 126454307012619) (lf 126454307012619))) (node (node (lf 11611234467) (lf 119860459044908) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082829) (lf 1117021364139524202) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056379) (lf 792718206208000012) (lf 2056379) (lf 2056379)) (node (lf 112163608395783) (lf 1044949475913236548) (lf 112163608395783) (lf 112163608395783))))) (node (node (node (node (lf 286731) (lf 1053967664244621323) (lf 286731) (lf 286731)) (node (lf 97318390292621) (lf 1117015864433901612) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 1035953273251348580) (lf 7449731143) (lf 7449731143)) (node (lf 3162371) (lf 972878683977744396) (lf 3162371) (lf 3162371))) (node (node (lf 139275) (lf 112163072213056) (lf 139275) (lf 139275)) (node (lf 135801968320663) (lf 1117018059967332404) (lf 135801968320663) (lf 135801968320663)) (node (lf 123710025179297) (lf 134705744887830) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391789) (lf 1044939577221431318) (lf 3391789) (lf 3391789))) (node (node (lf 972878685320429716) (lf 837769590141796392) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115557105825) (lf 1008916280176607290) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805726941383) (lf 134702926594110) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457383) (lf 828755801064947750) (lf 3457383) (lf 3457383))) (node (node (lf 1351717) (lf 837764092583641132) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 119860459274312) (lf 48933703852041) (lf 48933703852041)) (node (lf 2056439) (lf 891813890416492552) (lf 2056439) (lf 2056439)) (node (lf 864785690750451723) (lf 882809992917844030) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 2483101701) (lf 125354795368488) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486540) (lf 1116992771199516724) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569923) (lf 1130485978969063432) (lf 14698569923) (lf 14698569923)) (node (lf 3260681) (lf 7453250299084138692628) (lf 3260681) (lf 3260681))) (node (node (lf 5570207763) (lf 15034056860) (lf 5570207763) (lf 5570207763)) (node (lf 1414164371814629418) (lf 981890284097372214) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6778806339) (lf 1130534359092019232) (lf 6778806339) (lf 6778806339)) (node (lf 3522875) (lf 936849887898239002) (lf 3522875) (lf 3522875))) (node (node (lf 119859250946194) (lf 123157785034792) (lf 119859250946194) (lf 119859250946194)) (node (lf 13356277955) (lf 1053962172055240762) (lf 13356277955) (lf 13356277955)) (node (lf 136355080077512) (lf 134705745264708) (lf 136355080077512) (lf 136355080077512)) (node (lf 3473779) (lf 127555698212902) (lf 3473779) (lf 3473779))) (node (node (lf 94569074278532) (lf 1008906383632285740) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107668906181) (lf 1026943873765376072) (lf 128107668906181) (lf 128107668906181)) (node (lf 8121147479) (lf 7969885227341442498568) (lf 8121147479) (lf 8121147479)) (node (lf 125351036878859) (lf 127556906319946) (lf 125351036878859) (lf 125351036878859)))) (node (node (node (lf 13221666949) (lf 1116987276057837612) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 1035933474257109044) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 134705744773128) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162391) (lf 7674737328758622568468) (lf 3162391) (lf 3162391))) (node (node (lf 10537312389) (lf 136354475507832) (lf 10537312389) (lf 10537312389)) (node (lf 12685107373) (lf 1026932877441138742) (lf 12685107373) (lf 12685107373)) (node (lf 195719848542276) (lf 1130514568285077542) (lf 195719848542276) (lf 195719848542276)) (node (lf 3293511) (lf 882806692772347936) (lf 3293511) (lf 3293511))) (node (node (lf 2214846487) (lf 119860189790248) (lf 2214846487) (lf 2214846487)) (node (lf 125907840344261) (lf 8412616123096857378880) (lf 125907840344261) (lf 125907840344261)) (node (lf 9224435015574619766954) (lf 138004683096174) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3473791) (lf 7969930282029413957674) (lf 3473791) (lf 3473791))) (node (node (lf 15503646887) (lf 981890283426283564) (lf 15503646887) (lf 15503646887)) (node (lf 12175328513094792527882) (lf 126458468597862) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 25233924184) (lf 828743704692031500) (lf 25233924184) (lf 25233924184)) (node (lf 119859250151435) (lf 7969930293024530235454) (lf 119859250151435) (lf 119859250151435)))) (node (node (node (lf 106507) (lf 112162401124406) (lf 106507) (lf 106507)) (node (lf 169328347742228) (lf 14630436916) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245066907) (lf 134701986775060) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309861) (lf 882802294054748182) (lf 3309861) (lf 3309861))) (node (node (lf 14563942551) (lf 1026915279751708712) (lf 14563942551) (lf 14563942551)) (node (lf 106115691405495) (lf 8634103147273783115830) (lf 106115691405495) (lf 106115691405495)) (node (lf 9003074085041038983332) (lf 138001461411902) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424599) (lf 1071953479344177188) (lf 3424599) (lf 3424599))) (node (node (lf 123708011454621) (lf 15034171432) (lf 123708011454621) (lf 123708011454621)) (node (lf 127007083520195) (lf 123159933616192) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040943847) (lf 7969741112153366380552) (lf 16040943847) (lf 16040943847)) (node (lf 94560953106439) (lf 999906881227702340) (lf 94560953106439) (lf 94560953106439))) (node (node (lf 129204227498147) (lf 1053954474534322220) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724033677) (lf 128657491050582) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105589) (lf 8781343810401557757964) (lf 2105589) (lf 2105589)) (node (lf 1035937872303685643) (lf 1071984267817238596) (lf 1035937872303685643) (lf 1035937872303685643))))) (node (node (node (node (lf 548899) (lf 1117021358502264839) (lf 548899) (lf 548899)) (node (lf 103915460059277) (lf 9150620983040286703660) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436416017) (lf 1117019166055792742) (lf 5436416017) (lf 5436416017)) (node (lf 3260675) (lf 1044942875085275148) (lf 3260675) (lf 3260675))) (node (node (lf 647199) (lf 1026926278626541632) (lf 647199) (lf 647199)) (node (lf 9076626847213796245654) (lf 7379535399074901999670) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 141302345441489) (lf 138000521707546) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375413) (lf 7969930271034297679894) (lf 3375413) (lf 3375413))) (node (node (lf 1269787) (lf 100061329932328) (lf 1269787) (lf 1269787)) (node (lf 141300197630113) (lf 119860459159610) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076843046387410583718) (lf 138002266783818) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457387) (lf 891809494383247398) (lf 3457387) (lf 3457387))) (node (node (lf 29140078370853) (lf 94563771777068) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502125765) (lf 1053954476413370440) (lf 119310502125765) (lf 119310502125765)) (node (lf 2056419) (lf 1071957875511640072) (lf 2056419) (lf 2056419)) (node (lf 119858310512651) (lf 127556101013566) (lf 119858310512651) (lf 119858310512651)))) (node (node (node (lf 4630618117) (lf 94568469397548) (lf 4630618117) (lf 4630618117)) (node (lf 1450151) (lf 102260353220660) (lf 1450151) (lf 1450151)) (node (lf 679957) (lf 134701986676744) (lf 679957) (lf 679957)) (node (lf 3195149) (lf 882802293920530452) (lf 3195149) (lf 3195149))) (node (node (lf 12013707411) (lf 136353133330552) (lf 12013707411) (lf 12013707411)) (node (lf 11584834533905444192282) (lf 8633941017687197483062) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7181459523) (lf 134702523777060) (lf 7181459523) (lf 7181459523)) (node (lf 3408193) (lf 1044925284241145888) (lf 3408193) (lf 3408193))) (node (node (lf 86322065875085) (lf 1116994970222805032) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 1053965470590124090) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545429098570) (lf 134705745281094) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3408249) (lf 7969930279830390702118) (lf 3408249) (lf 3408249))) (node (node (lf 1026915284114751620) (lf 7084387488397454164012) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013001) (lf 8634103157169387765832) (lf 119311039013001) (lf 119311039013001)) (node (lf 974903) (lf 7969930263337716285448) (lf 974903) (lf 974903)) (node (lf 136347495333899) (lf 1071971072872398928) (lf 136347495333899) (lf 136347495333899)))) (node (node (node (lf 319495) (lf 109961632350260) (lf 319495) (lf 319495)) (node (lf 3557187603) (lf 109956934729780) (lf 3557187603) (lf 3557187603)) (node (lf 1777753) (lf 1130484879725854732) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 1044953870738587668) (lf 3293463) (lf 3293463))) (node (node (lf 10256777031044682629126) (lf 1053968767111741542) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12684992669) (lf 123157516828726) (lf 12684992669) (lf 12684992669)) (node (lf 195719848296484) (lf 138000521838634) (lf 195719848296484) (lf 195719848296484)) (node (lf 3195211) (lf 1044943975939096608) (lf 3195211) (lf 3195211))) (node (node (lf 4228112411) (lf 1053952271081603112) (lf 4228112411) (lf 4228112411)) (node (lf 1026932878649893058) (lf 112163071639616) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906726061) (lf 7453115184498247565320) (lf 15906726061) (lf 15906726061)) (node (lf 10469408779) (lf 108864000622662) (lf 10469408779) (lf 10469408779))) (node (node (lf 1333088032240467976) (lf 9150449846254446313516) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 129207314768067) (lf 126458871251046) (lf 129207314768067) (lf 129207314768067)) (node (lf 136904835801273) (lf 7453151215494289850380) (lf 136904835801273) (lf 136904835801273)) (node (lf 1116994970222805003) (lf 1071984267414585406) (lf 1116994970222805003) (lf 1116994970222805003)))) (node (node (node (lf 1155085) (lf 1035927980323160118) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578662) (lf 128649974693940) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1126021967331868826) (lf 134705744871444) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260711) (lf 127555161210902) (lf 3260711) (lf 3260711))) (node (node (lf 10805747849) (lf 100059182432296) (lf 10805747849) (lf 10805747849)) (node (lf 105565935583414) (lf 7379562422871689527354) (lf 105565935583414) (lf 105565935583414)) (node (lf 13208400242012121219142) (lf 138001998282822) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3277151) (lf 972878685588357156) (lf 3277151) (lf 3277151))) (node (node (lf 2617548835) (lf 136354072559656) (lf 2617548835) (lf 2617548835)) (node (lf 15436677319) (lf 1117012567241195584) (lf 15436677319) (lf 15436677319)) (node (lf 24696963152) (lf 1044928581165465608) (lf 24696963152) (lf 24696963152)) (node (lf 102258474024971) (lf 972886382975057990) (lf 102258474024971) (lf 102258474024971))) (node (node (lf 15772115115) (lf 1026915279752052780) (lf 15772115115) (lf 15772115115)) (node (lf 936861435992506508) (lf 128657893703766) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007229) (lf 1044925282898968588) (lf 2007229) (lf 2007229)) (node (lf 125358016593931) (lf 8191291226307494019142) (lf 125358016593931) (lf 125358016593931))))) (node (node (node (node (lf 1597573) (lf 100066027552808) (lf 1597573) (lf 1597573)) (node (lf 130304007577765) (lf 900819985864507444) (lf 130304007577765) (lf 130304007577765)) (node (lf 123159329734856) (lf 1117018066946818148) (lf 123159329734856) (lf 123159329734856)) (node (lf 3326211) (lf 1044953870201716748) (lf 3326211) (lf 3326211))) (node (node (lf 5435957261) (lf 112163609083976) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184567) (lf 1008908583326662710) (lf 136902151184567) (lf 136902151184567)) (node (lf 1153045214564909264) (lf 1130514567479771162) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522869) (lf 792721505682456602) (lf 3522869) (lf 3522869))) (node (node (lf 102814874558611) (lf 1035927976698888232) (lf 102814874558611) (lf 102814874558611)) (node (lf 9445602264933595480224) (lf 1053954475473846330) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 128108608659657) (lf 16443572408) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408241) (lf 1071953479478394918) (lf 3408241) (lf 3408241))) (node (node (lf 55528894308389) (lf 1035922479140732972) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107132035271) (lf 1026930672914841672) (lf 128107132035271) (lf 128107132035271)) (node (lf 1859763) (lf 7969849198544423469064) (lf 1859763) (lf 1859763)) (node (lf 1053936877918584843) (lf 972885284000301124) (lf 1053936877918584843) (lf 1053936877918584843)))) (node (node (node (lf 9463472261) (lf 900814493943660588) (lf 9463472261) (lf 9463472261)) (node (lf 1564843) (lf 1053944574500094004) (lf 1564843) (lf 1564843)) (node (lf 565269) (lf 1130507969201946632) (lf 565269) (lf 565269)) (node (lf 3326221) (lf 127555161194516) (lf 3326221) (lf 3326221))) (node (node (lf 14161207443) (lf 136349911810134) (lf 14161207443) (lf 14161207443)) (node (lf 105015911211163) (lf 981894682143948854) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 134705745002532) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 101166882226208) (lf 3547567) (lf 3547567))) (node (node (lf 103914654638221) (lf 119859652853800) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235375299) (lf 9150611983537613340730) (lf 15235375299) (lf 15235375299)) (node (lf 131407546245323) (lf 138004280197194) (lf 131407546245323) (lf 131407546245323)) (node (lf 3539321) (lf 936849888971980842) (lf 3539321) (lf 3539321))) (node (node (lf 56627600613411) (lf 1008908582655574060) (lf 56627600613411) (lf 56627600613411)) (node (lf 7969930299079227113608) (lf 9150639012831959007304) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16712130791) (lf 1071984263790706696) (lf 16712130791) (lf 16712130791)) (node (lf 1035927976698888203) (lf 1071978769453793374) (lf 1035927976698888203) (lf 1035927976698888203)))) (node (node (node (lf 40134926016521) (lf 15033663540) (lf 40134926016521) (lf 40134926016521)) (node (lf 12282388627) (lf 1053952271081603124) (lf 12282388627) (lf 12282388627)) (node (lf 8120901705) (lf 134702523580428) (lf 8120901705) (lf 8120901705)) (node (lf 3277083) (lf 7010456384819777716246) (lf 3277083) (lf 3277083))) (node (node (lf 12282159251) (lf 819749693805658152) (lf 12282159251) (lf 12282159251)) (node (lf 4362592315) (lf 1026940574022533174) (lf 4362592315) (lf 4362592315)) (node (lf 125909316706469) (lf 1130514568553513002) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178833) (lf 1044926384021225508) (lf 3178833) (lf 3178833))) (node (node (lf 6375858207) (lf 15034056744) (lf 6375858207) (lf 6375858207)) (node (lf 1026932878649892996) (lf 1035940077366984768) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1067481769849749676) (lf 7231799291609604079624) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 13691486219) (lf 130854233178222) (lf 13691486219) (lf 13691486219))) (node (node (lf 58827831877675) (lf 1008916279237083180) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053962173263995074) (lf 1053967670821339236) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 9187586568371679461560) (lf 1044916486805815308) (lf 9187586568371679461560) (lf 9187586568371679461560)) (node (lf 1026926274868150283) (lf 7674755369545411149892) (lf 1026926274868150283) (lf 1026926274868150283)))) (node (node (node (lf 95118293049477) (lf 900822190525055034) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091751) (lf 126458467762228) (lf 105015777091751) (lf 105015777091751)) (node (lf 1576312102153994270) (lf 1130494776001740822) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3457321) (lf 891813891356016662) (lf 3457321) (lf 3457321))) (node (node (lf 14563844233) (lf 13690634280) (lf 14563844233) (lf 14563844233)) (node (lf 21475368992) (lf 1008911882130030650) (lf 21475368992) (lf 21475368992)) (node (lf 131407277777123) (lf 138002669371472) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375461) (lf 1044942876695887908) (lf 3375461) (lf 3375461))) (node (node (lf 11208532131) (lf 136354475212840) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 1117015865776078912) (lf 48933166964805) (lf 48933166964805)) (node (lf 811059) (lf 891809492369981448) (lf 811059) (lf 811059)) (node (lf 128649974317067) (lf 127556906254410) (lf 128649974317067) (lf 128649974317067))) (node (node (lf 24741897609229) (lf 123159933452332) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 1117018059967332438) (lf 5436465227) (lf 5436465227)) (node (lf 210014640652382) (lf 7453250294686092181516) (lf 210014640652382) (lf 210014640652382)) (node (lf 126450683002891) (lf 7969930299621600002122) (lf 126450683002891) (lf 126450683002891)))))) (node (node (node (node (node (lf 286725) (lf 125359358771211) (lf 1071984269159415896) (lf 286725)) (node (lf 164929764360204) (lf 1026943871886327852) (lf 164929764360204) (lf 164929764360204)) (node (lf 6375989323) (lf 126458871365734) (lf 6375989323) (lf 6375989323)) (node (lf 17249018049) (lf 855785093665898508) (lf 17249018049) (lf 17249018049))) (node (node (lf 112160656171140) (lf 1053944577855930426) (lf 112160656171140) (lf 112160656171140)) (node (lf 100617327796375) (lf 136354475212852) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827034) (lf 1130514567211335702) (lf 1827034) (lf 1827034)) (node (lf 3260715) (lf 7305766419586253045782) (lf 3260715) (lf 3260715))) (node (node (lf 14564139145) (lf 126450682724392) (lf 14564139145) (lf 14564139145)) (node (lf 106115691323553) (lf 918844287629197370) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805324288199) (lf 16846225584) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359079) (lf 8781587017975575740452) (lf 3359079) (lf 3359079))) (node (node (lf 12013887651) (lf 1117019159478976552) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852101) (lf 9150620994035402981440) (lf 48933703852101) (lf 48933703852101)) (node (lf 2007267) (lf 1071953477465128968) (lf 2007267) (lf 2007267)) (node (lf 819749693805658123) (lf 1071975470382039128) (lf 819749693805658123) (lf 819749693805658123)))) (node (node (node (lf 1089541) (lf 10469687336) (lf 1089541) (lf 1089541)) (node (lf 6936768500368374268044) (lf 1026920777309929524) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 712787) (lf 9150621013826612281444) (lf 712787) (lf 712787)) (node (lf 3178761) (lf 792724803814735892) (lf 3178761) (lf 3178761))) (node (node (lf 1543675923) (lf 1053952274437324872) (lf 1543675923) (lf 1543675923)) (node (lf 34638576115755) (lf 7379562420672666271798) (lf 34638576115755) (lf 34638576115755)) (node (lf 1859683) (lf 138000521756704) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 7969759136447480545306) (lf 3391803) (lf 3391803))) (node (node (lf 119857237680274) (lf 112162668757032) (lf 119857237680274) (lf 119857237680274)) (node (lf 5033730115) (lf 123159933567034) (lf 5033730115) (lf 5033730115)) (node (lf 128108541542600) (lf 1130525565012131902) (lf 128108541542600) (lf 128108541542600)) (node (lf 3359091) (lf 936849888703545382) (lf 3359091) (lf 3359091))) (node (node (lf 88255274378863047984037892) (lf 7379517379178834346028) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311039013061) (lf 1035947774485250120) (lf 119311039013061) (lf 119311039013061)) (node (lf 2023543) (lf 1044942874816839688) (lf 2023543) (lf 2023543)) (node (lf 13690634251) (lf 999907981276201030) (lf 13690634251) (lf 13690634251)))) (node (node (node (lf 11074117765) (lf 1026915283510263852) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176731369638) (lf 119859652853812) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 52232641470487) (lf 1103500665089097736) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293455) (lf 7674701299961603538964) (lf 3293455) (lf 3293455))) (node (node (lf 3556941843) (lf 125359359230052) (lf 3556941843) (lf 3556941843)) (node (lf 9224218816401005428890) (lf 9150485880549023481910) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15772442819) (lf 134702523793446) (lf 15772442819) (lf 15772442819)) (node (lf 3211591) (lf 127555161292832) (lf 3211591) (lf 3211591))) (node (node (lf 846763051944411276) (lf 1116998268757737512) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 112713432342723) (lf 900825484362317888) (lf 112713432342723) (lf 112713432342723)) (node (lf 9224444023324234498250) (lf 134705745477726) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3383707) (lf 1044943976610185258) (lf 3383707) (lf 3383707))) (node (node (lf 10847144912192639614982) (lf 7379562415175108132908) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1486230763019452426) (lf 136353133035606) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 206716307161176) (lf 6124985642184786214924) (lf 206716307161176) (lf 206716307161176)) (node (lf 900822184887795723) (lf 7674737351848366751806) (lf 900822184887795723) (lf 900822184887795723)))) (node (node (node (lf 9740205152083120300038) (lf 837769596718497846) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 169328347856932) (lf 126457528238132) (lf 169328347856932) (lf 169328347856932)) (node (lf 16711885001) (lf 1130534357749841932) (lf 16711885001) (lf 16711885001)) (node (lf 3277089) (lf 792724803948953622) (lf 3277089) (lf 3277089))) (node (node (lf 14563860629) (lf 94563771711528) (lf 14563860629) (lf 14563860629)) (node (lf 4228341791) (lf 1053965470321688630) (lf 4228341791) (lf 4228341791)) (node (lf 9003074085041039229092) (lf 16443179184) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391829) (lf 936845490522816548) (lf 3391829) (lf 3391829))) (node (node (lf 158333969637392) (lf 15033090088) (lf 158333969637392) (lf 158333969637392)) (node (lf 98531217785703672605851654) (lf 1035933474257289280) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927759) (lf 792724803009429512) (lf 7449927759) (lf 7449927759)) (node (lf 128653330300939) (lf 891820490170613828) (lf 128653330300939) (lf 128653330300939))) (node (node (lf 12550774955) (lf 123158993928236) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 15034171478) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105595) (lf 7305604284502109274124) (lf 2105595) (lf 2105595)) (node (lf 112163608395787) (lf 8781587035567761784900) (lf 112163608395787) (lf 112163608395787))))) (node (node (node (node (lf 548875) (lf 1117018059967332363) (lf 548875) (lf 548875)) (node (lf 130304007577771) (lf 8486529189186280128556) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 1053967671760863332) (lf 7449862223) (lf 7449862223)) (node (lf 3187075) (lf 127555697999884) (lf 3187075) (lf 3187075))) (node (node (lf 253969) (lf 105563585953856) (lf 253969) (lf 253969)) (node (lf 7010591510958326464662) (lf 1053968763756265524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 141302345490641) (lf 1130534358420930582) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440941) (lf 1044942875756363798) (lf 3440941) (lf 3440941))) (node (node (lf 972878684649324680) (lf 864791188308672552) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115288670369) (lf 8412616119798322495546) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870068535266394310) (lf 138001461477438) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359083) (lf 101166882275366) (lf 3359083) (lf 3359083))) (node (node (lf 29139809902627) (lf 864785690750517292) (lf 29139809902627) (lf 29139809902627)) (node (lf 12101460473106039095364) (lf 123158994157640) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2023651) (lf 936849886690279432) (lf 2023651) (lf 2023651)) (node (lf 900814488306286599) (lf 891817192172601406) (lf 900814488306286599) (lf 900814488306286599)))) (node (node (node (lf 4630585349) (lf 126454307012648) (lf 4630585349) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 864793387331960884) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569875) (lf 1130488177992351752) (lf 14698569875) (lf 14698569875)) (node (lf 3293449) (lf 7674611227969055965204) (lf 3293449) (lf 3293449))) (node (node (lf 1812127763) (lf 125358017052772) (lf 1812127763) (lf 1812127763)) (node (lf 1414164371814629402) (lf 1008911881861595190) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6778806307) (lf 1130496975964553252) (lf 6778806307) (lf 6778806307)) (node (lf 3277119) (lf 127555698114586) (lf 3277119) (lf 3277119))) (node (node (lf 88521223397525) (lf 1026922976333217832) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624713411) (lf 1117012566838542394) (lf 13624713411) (lf 13624713411)) (node (lf 1925227) (lf 138004280148036) (lf 1925227) (lf 1925227)) (node (lf 3506547) (lf 1071957877524906022) (lf 3506547) (lf 3506547))) (node (node (lf 125355869642914) (lf 8412535047308448284716) (lf 125355869642914) (lf 125355869642914)) (node (lf 119310502109321) (lf 1053965471529648200) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121147447) (lf 1044943974328483848) (lf 8121147447) (lf 8121147447)) (node (lf 126450682724363) (lf 972891881070067792) (lf 126450682724363) (lf 126450682724363)))) (node (node (node (lf 13221798021) (lf 100066027552820) (lf 13221798021) (lf 13221798021)) (node (lf 3691421747) (lf 1053947873035026484) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 138004279656456) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211543) (lf 7969930269934786052116) (lf 3211543) (lf 3211543))) (node (node (lf 85771907383428) (lf 1035953269090599012) (lf 85771907383428) (lf 85771907383428)) (node (lf 12685107357) (lf 1035940076695896118) (lf 12685107357) (lf 12685107357)) (node (lf 195719848542244) (lf 1130525563401519142) (lf 195719848542244) (lf 195719848542244)) (node (lf 3342663) (lf 127555698163744) (lf 3342663) (lf 3342663))) (node (node (lf 4228128799) (lf 123158724673576) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342661) (lf 8486403099391829803072) (lf 112713432342661) (lf 112713432342661)) (node (lf 9224444022773874507946) (lf 5460866824533992112136) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3539327) (lf 1044949474168406058) (lf 3539327) (lf 3539327))) (node (node (lf 126456052375714) (lf 1008911881190506540) (lf 126456052375714) (lf 126456052375714)) (node (lf 120410282221763) (lf 128657491853418) (lf 120410282221763) (lf 120410282221763)) (node (lf 141303956299993) (lf 7010429357724455305228) (lf 141303956299993) (lf 141303956299993)) (node (lf 1026922976333217803) (lf 1044949475510583358) (lf 1026922976333217803) (lf 1026922976333217803)))) (node (node (node (lf 221195) (lf 119858982518838) (lf 221195) (lf 221195)) (node (lf 1499191) (lf 15033090100) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 138000521658388) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162407) (lf 891809493309505558) (lf 3162407) (lf 3162407))) (node (node (lf 12416376969) (lf 1035922479140667432) (lf 12416376969) (lf 12416376969)) (node (lf 12953575611) (lf 9150611981338590085174) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 134703329181764) (lf 1892455) (lf 1892455)) (node (lf 3490135) (lf 855785095276511268) (lf 3490135) (lf 3490135))) (node (node (lf 15101075617) (lf 125358956118056) (lf 15101075617) (lf 15101075617)) (node (lf 13423403202) (lf 1026940574693621824) (lf 13423403202) (lf 13423403202)) (node (lf 16040935654) (lf 7231889363602151653384) (lf 16040935654) (lf 16040935654)) (node (lf 94560953106443) (lf 127556503601220) (lf 94560953106443) (lf 94560953106443))) (node (node (lf 129205167038635) (lf 1117004869317623852) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323533) (lf 136354072559702) (lf 130306155323533) (lf 130306155323533)) (node (lf 2105581) (lf 828750301761896460) (lf 2105581) (lf 2105581)) (node (lf 13690912779) (lf 1044946177512521798) (lf 13690912779) (lf 13690912779))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117021358502264843) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125901) (lf 9150638997438796218412) (lf 130303739125901) (lf 130303739125901)) (node (lf 1513254010252492816) (lf 1117021365079048298) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3285391) (lf 7969885229540465754124) (lf 3285391) (lf 3285391))) (node (node (lf 9961593097067841011718) (lf 1035933477881299008) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 9076653869361651826838) (lf 918836590779252790) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622460577) (lf 138001058578458) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391797) (lf 1044949472826228758) (lf 3391797) (lf 3391797))) (node (node (lf 1270031589404983306) (lf 119858981683240) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 7121298999747529801888) (lf 123158994042938) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076870068535266164902) (lf 134704134553680) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539307) (lf 936845490657034278) (lf 3539307) (lf 3539307))) (node (node (lf 24741763391493) (lf 119858310578220) (lf 24741763391493) (lf 24741763391493)) (node (lf 128106595147973) (lf 1117004871196672072) (lf 128106595147973) (lf 128106595147973)) (node (lf 2056403) (lf 7231979435594699227144) (lf 2056403) (lf 2056403)) (node (lf 1026915279751708679) (lf 1071961177267748926) (lf 1026915279751708679) (lf 1026915279751708679)))) (node (node (node (lf 2483200005) (lf 819749700650844204) (lf 2483200005) (lf 2483200005)) (node (lf 1564849) (lf 119859250151476) (lf 1564849) (lf 1564849)) (node (lf 729157) (lf 138000521560072) (lf 729157) (lf 729157)) (node (lf 3244301) (lf 891809493175287828) (lf 3244301) (lf 3244301))) (node (node (lf 14161191059) (lf 14631010390) (lf 14161191059) (lf 14161191059)) (node (lf 105016045559979) (lf 9150449851752004452406) (lf 105016045559979) (lf 105016045559979)) (node (lf 7181459491) (lf 138001058660388) (lf 7181459491) (lf 7181459491)) (node (lf 3440961) (lf 828753601639006240) (lf 3440961) (lf 3440961))) (node (node (lf 103914386186389) (lf 900825483422728232) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161600707) (lf 1117015865373425722) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545429098538) (lf 1130534361642156102) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3424633) (lf 101166882308138) (lf 3424633) (lf 3424633))) (node (node (lf 125355869642884) (lf 7379535393577343860780) (lf 125355869642884) (lf 125355869642884)) (node (lf 128107132035209) (lf 9150611991234194735176) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986798679) (lf 1044949471886704648) (lf 7986798679) (lf 7986798679)) (node (lf 864791188308672523) (lf 127557845844056) (lf 864791188308672523) (lf 864791188308672523)))) (node (node (node (lf 581639) (lf 13691486260) (lf 581639) (lf 581639)) (node (lf 3959873587) (lf 119860189790260) (lf 3959873587) (lf 3959873587)) (node (lf 5973401673) (lf 1130496974353940492) (lf 5973401673) (lf 5973401673)) (node (lf 3326231) (lf 1071984264596013076) (lf 3326231) (lf 3326231))) (node (node (lf 10256777044238822162438) (lf 1117019161895043174) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 864795044787617948) (lf 1035927976699150390) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 130307766132963) (lf 138001058709546) (lf 130307766132963) (lf 130307766132963)) (node (lf 3244363) (lf 1044953871543894048) (lf 3244363) (lf 3244363))) (node (node (lf 6375596059) (lf 1117002666804314152) (lf 6375596059) (lf 6375596059)) (node (lf 918844288368394372) (lf 119860459208768) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906676941) (lf 792714907404632072) (lf 15906676941) (lf 15906676941)) (node (lf 100066027552779) (lf 114361558761552) (lf 100066027552779) (lf 100066027552779))) (node (node (lf 162730472685576) (lf 918844286689673260) (lf 162730472685576) (lf 162730472685576)) (node (lf 119860459299010) (lf 128657894506602) (lf 119860459299010) (lf 119860459299010)) (node (lf 9445854497302812360920) (lf 7674512144379207122956) (lf 9445854497302812360920) (lf 9445854497302812360920)) (node (lf 112163071459339) (lf 7674737355146901635140) (lf 112163071459339) (lf 112163071459339)))) (node (node (node (lf 9887652990688889487364) (lf 1053942378832674870) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11437512784544503578646) (lf 136347495612468) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1126021967331803290) (lf 138004279754772) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3309863) (lf 1071953478404653078) (lf 3309863) (lf 3309863))) (node (node (lf 12416458901) (lf 102258474123304) (lf 12416458901) (lf 12416458901)) (node (lf 1581121) (lf 918839889582620730) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219110) (lf 134703731834954) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3318163) (lf 127555698196516) (lf 3318163) (lf 3318163))) (node (node (lf 2885984291) (lf 125359358771240) (lf 2885984291) (lf 2885984291)) (node (lf 15436669122) (lf 1026943873228505152) (lf 15436669122) (lf 15436669122)) (node (lf 3014736) (lf 101166882029576) (lf 3014736) (lf 3014736)) (node (lf 105557411561483) (lf 999907980739330118) (lf 105557411561483) (lf 105557411561483))) (node (node (lf 129205167022243) (lf 1035922479141011500) (lf 129205167022243) (lf 129205167022243)) (node (lf 1062963875027697804) (lf 136354475212886) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1941693) (lf 6272640659568023879692) (lf 1941693) (lf 1941693)) (node (lf 126457528238091) (lf 1044949476047454278) (lf 126457528238091) (lf 126457528238091))))) (node (node (node (node (lf 1335443) (lf 102265050841128) (lf 1335443) (lf 1335443)) (node (lf 103915728511117) (lf 112162400288820) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027423944) (lf 1053968771675144294) (lf 14027423944) (lf 14027423944)) (node (lf 3449251) (lf 792716007721582612) (lf 3449251) (lf 3449251))) (node (node (lf 2214731785) (lf 109961632464968) (lf 2214731785) (lf 2214731785)) (node (lf 16711622839) (lf 8412553067204515938358) (lf 16711622839) (lf 16711622839)) (node (lf 1013431976446263456) (lf 1130525562596212762) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3359031) (lf 7010483408616565243930) (lf 3359031) (lf 3359031))) (node (node (lf 120407060603027) (lf 1053942375476805672) (lf 120407060603027) (lf 120407060603027)) (node (lf 9445602264933327044768) (lf 1117004870257147962) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835915977) (lf 138004682702958) (lf 136904835915977) (lf 136904835915977)) (node (lf 3441009) (lf 855785095410728998) (lf 3441009) (lf 3441009))) (node (node (lf 55528088969221) (lf 1053936877918650412) (lf 55528088969221) (lf 55528088969221)) (node (lf 114912455614601) (lf 1035937872303800392) (lf 114912455614601) (lf 114912455614601)) (node (lf 1728691) (lf 7305793433487435923464) (lf 1728691) (lf 1728691)) (node (lf 1116987273641295879) (lf 127556503666756) (lf 1116987273641295879) (lf 1116987273641295879)))) (node (node (node (lf 10000343173) (lf 112161730035756) (lf 10000343173) (lf 10000343173)) (node (lf 1958059) (lf 1116994970222805044) (lf 1958059) (lf 1958059)) (node (lf 1531272257321074708) (lf 1130511267736879112) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3162383) (lf 1071953478270435348) (lf 3162383) (lf 3162383))) (node (node (lf 12013756563) (lf 15034171548) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 1008916279908171830) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369789603) (lf 1130534359360454692) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 882802294725836832) (lf 3178821) (lf 3178821))) (node (node (lf 103914386137229) (lf 123158187737128) (lf 103914386137229) (lf 103914386137229)) (node (lf 8338874188302428700867) (lf 8634112156672061128762) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307900137643) (lf 1130534361910591562) (lf 130307900137643) (lf 130307900137643)) (node (lf 3187075) (lf 7453367404769078444074) (lf 3187075) (lf 3187075))) (node (node (lf 56628540153895) (lf 8412553061706957799468) (lf 56628540153895) (lf 56628540153895)) (node (lf 8560262138234951729288) (lf 15034056790) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16712130743) (lf 5534689831825006821388) (lf 16712130743) (lf 16712130743)) (node (lf 1053942375476805639) (lf 130857454469230) (lf 1053942375476805639) (lf 1053942375476805639)))) (node (node (node (lf 9740061023700435124228) (lf 125354795368500) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12550824099) (lf 1117002666804314164) (lf 12550824099) (lf 12550824099)) (node (lf 1549304248486510664) (lf 1130507969470382092) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3326235) (lf 7010483406417541988374) (lf 3326235) (lf 3326235))) (node (node (lf 12215050386) (lf 837764092583575592) (lf 12215050386) (lf 12215050386)) (node (lf 4362592311) (lf 1035947773277290550) (lf 4362592311) (lf 4362592311)) (node (lf 130307766132933) (lf 1130517867088445482) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211601) (lf 828755800930730020) (lf 3211601) (lf 3211601))) (node (node (lf 1318945) (lf 125358016593960) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1053954475876499520) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 7674521149379438624776) (lf 1957999) (lf 1957999)) (node (lf 10469687307) (lf 882809992380973118) (lf 10469687307) (lf 10469687307))) (node (node (lf 10994520700901422022666) (lf 8412616112101741101100) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128657491845314) (lf 1117018065604640868) (lf 128657491845314) (lf 128657491845314)) (node (lf 9445854496202495295672) (lf 8781316788803793485836) (lf 9445854496202495295672) (lf 9445854496202495295672)) (node (lf 1035933474257109003) (lf 7969903274725300846660) (lf 1035933474257109003) (lf 1035933474257109003)))) (node (node (node (lf 112710479093893) (lf 112162669559866) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015777091735) (lf 128657491050548) (lf 105015777091735) (lf 105015777091735)) (node (lf 15034212570) (lf 1130496975025029142) (lf 15034212570) (lf 15034212570)) (node (lf 3522857) (lf 936849887629803542) (lf 3522857) (lf 3522857))) (node (node (lf 14564139157) (lf 5771788328) (lf 14564139157) (lf 14564139157)) (node (lf 106115691421873) (lf 8412580091001303466042) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108608643271) (lf 134704671359064) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391845) (lf 8781532974780047196196) (lf 3391845) (lf 3391845))) (node (node (lf 11476967587) (lf 1035953265466703912) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 8486529200181396406336) (lf 40136939708425) (lf 40136939708425)) (node (lf 679987) (lf 909823890879496200) (lf 679987) (lf 679987)) (node (lf 136347495235591) (lf 972891880533196880) (lf 136347495235591) (lf 136347495235591))) (node (node (lf 1351104630041640972) (lf 1026940573351444524) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 1053968763756265558) (lf 5436465223) (lf 5436465223)) (node (lf 210014640652350) (lf 8781415867995595816972) (lf 210014640652350) (lf 210014640652350)) (node (lf 125358956118027) (lf 8191291228506517274698) (lf 125358956118027) (lf 125358956118027)))))) (node (node (node (node (node (lf 548869) (lf 126458870415371) (lf 548869) (lf 548869)) (node (lf 97318390292645) (lf 1035951071141085228) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 128657894621290) (lf 7449731147) (lf 7449731147)) (node (lf 17248821441) (lf 882806691430170636) (lf 17248821441) (lf 17248821441))) (node (node (lf 112161729912964) (lf 1116994972639232058) (lf 112161729912964) (lf 112161729912964)) (node (lf 105015642742935) (lf 1035953265466703924) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025179345) (lf 1103500666028621846) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309867) (lf 7969849206241004863510) (lf 3309867) (lf 3309867))) (node (node (lf 828750302433935496) (lf 128649974415400) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 141300197744817) (lf 900822185827434554) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608413863) (lf 134706147754094) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408231) (lf 1044953871812329508) (lf 3408231) (lf 3408231))) (node (node (lf 15235113123) (lf 1117021358502264872) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 9150639008433912496192) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007251) (lf 855785093397463048) (lf 2007251) (lf 2007251)) (node (lf 837764092583575559) (lf 1071978768916922462) (lf 837764092583575559) (lf 837764092583575559)))) (node (node (node (lf 872488965) (lf 14631010344) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486564) (lf 1035927976698888244) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 680003) (lf 9150639028225121796196) (lf 680003) (lf 680003)) (node (lf 3211529) (lf 828753600833699860) (lf 3211529) (lf 3211529))) (node (node (lf 1812111379) (lf 1117002669220626504) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 918839889314185270) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 1130514567882424352) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 891809493577941018) (lf 3440955) (lf 3440955))) (node (node (lf 119859250954395) (lf 102260353220648) (lf 119859250954395) (lf 119859250954395)) (node (lf 6644342851) (lf 1026940574290968634) (lf 6644342851) (lf 6644342851)) (node (lf 1117020816129425608) (lf 138004280098878) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391859) (lf 972878685722574886) (lf 3391859) (lf 3391859))) (node (node (lf 125905692565667) (lf 918834391084875820) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107132035269) (lf 1053962172994764872) (lf 128107132035269) (lf 128107132035269)) (node (lf 991351) (lf 8781532959386884407304) (lf 991351) (lf 991351)) (node (lf 14630158347) (lf 127556637884486) (lf 14630158347) (lf 14630158347)))) (node (node (node (lf 13221601413) (lf 1035922482765021228) (lf 13221601413) (lf 13221601413)) (node (lf 12953460909) (lf 123158187737140) (lf 12953460909) (lf 12953460909)) (node (lf 52232641372183) (lf 1130522262853320712) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326223) (lf 1044939577087213588) (lf 3326223) (lf 3326223))) (node (node (lf 1243022085866012676) (lf 126458870857830) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9224227823600260169882) (lf 119860459126838) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15772442787) (lf 138001058676774) (lf 15772442787) (lf 15772442787)) (node (lf 3227975) (lf 1071953479075741728) (lf 3227975) (lf 3227975))) (node (node (lf 846764701413179532) (lf 112163608395816) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 125907571876035) (lf 981894682815037504) (lf 125907571876035) (lf 125907571876035)) (node (lf 9224444023324234498218) (lf 1130534363252768862) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3408255) (lf 7969903260431649685546) (lf 3408255) (lf 3408255))) (node (node (lf 12282290339) (lf 918839888643096620) (lf 12282290339) (lf 12282290339)) (node (lf 12175328513094792527882) (lf 15034171596) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 25233924214) (lf 6272559594774731063308) (lf 25233924214) (lf 25233924214)) (node (lf 112162668757003) (lf 7969885257028256448574) (lf 112162668757003) (lf 112162668757003)))) (node (node (node (lf 13490004101) (lf 864791194482769974) (lf 13490004101) (lf 13490004101)) (node (lf 169328347856916) (lf 128656551526452) (lf 169328347856916) (lf 169328347856916)) (node (lf 136354476007624) (lf 1130488178797658132) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326241) (lf 828753600967917590) (lf 3326241) (lf 3326241))) (node (node (lf 10805764233) (lf 119858310512680) (lf 10805764233) (lf 10805764233)) (node (lf 4228309023) (lf 1117015865104990262) (lf 4228309023) (lf 4228309023)) (node (lf 9003056068993060733092) (lf 16845832368) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473749) (lf 972874287541846052) (lf 3473749) (lf 3473749))) (node (node (lf 12953329821) (lf 125351037157416) (lf 12953329821) (lf 12953329821)) (node (lf 98531217821735768226848774) (lf 1053947873035206720) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909391) (lf 828753600028393480) (lf 909391) (lf 909391)) (node (lf 136349911810055) (lf 936856486444400708) (lf 136349911810055) (lf 136349911810055))) (node (node (lf 15772000427) (lf 1026932876770050092) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871693) (lf 125358956118102) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056429) (lf 7453178237092054122508) (lf 2056429) (lf 2056429)) (node (lf 109956934729735) (lf 1044953873959813188) (lf 109956934729735) (lf 109956934729735))))) (node (node (node (node (lf 286739) (lf 1053968763756265483) (lf 286739) (lf 286739)) (node (lf 103915460059301) (lf 8634103141776224976940) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 1117018066544164964) (lf 1712209) (lf 1712209)) (node (lf 3195139) (lf 1071957875780075532) (lf 3195139) (lf 3195139))) (node (node (lf 647185) (lf 119859653607488) (lf 647185) (lf 647185)) (node (lf 9076653869361651925158) (lf 1117019159478976564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025113761) (lf 1130494776270176282) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457325) (lf 1044943975268007958) (lf 3457325) (lf 3457325))) (node (node (lf 972878685320429704) (lf 900819985864507432) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 141300197695665) (lf 8633977048683239768122) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266394278) (lf 134703329247300) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391851) (lf 855780697364217894) (lf 3391851) (lf 3391851))) (node (node (lf 55528088969251) (lf 900814488306352172) (lf 55528088969251) (lf 55528088969251)) (node (lf 12101460469257547055112) (lf 1026932878649098312) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2023635) (lf 972878683709308936) (lf 2023635) (lf 2023635)) (node (lf 112161729118219) (lf 936853188446388286) (lf 112161729118219) (lf 112161729118219)))) (node (node (node (lf 1409392645) (lf 128653330300968) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488437388) (lf 900822184887795764) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119860928987282) (lf 1130494775062216712) (lf 119860928987282) (lf 119860928987282)) (node (lf 3326217) (lf 101166882127892) (lf 3326217) (lf 3326217))) (node (node (lf 10134659219) (lf 126457528680550) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371814563866) (lf 8412580088802280210486) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 7181492323) (lf 134701986906148) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 7969885237237047148570) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397517) (lf 1035930175722176552) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 1026943872825851962) (lf 14161584323) (lf 14161584323)) (node (lf 61030076801067) (lf 1130514570432561222) (lf 61030076801067) (lf 61030076801067)) (node (lf 3252619) (lf 7674728331454972461094) (lf 3252619) (lf 3252619))) (node (node (lf 1026915284114751620) (lf 8633895976193365557292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 1117015866312949832) (lf 128106595131529) (lf 128106595131529)) (node (lf 974951) (lf 7969903241739952013320) (lf 974951) (lf 974951)) (node (lf 128649974415367) (lf 999913478834339920) (lf 128649974415367) (lf 128649974415367)))) (node (node (node (lf 73735) (lf 102265050841140) (lf 73735) (lf 73735)) (node (lf 3959857203) (lf 1116998268757737524) (lf 3959857203) (lf 3959857203)) (node (lf 103367511405016791359471638) (lf 1130534357481406472) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227927) (lf 1044949472692011028) (lf 3227927) (lf 3227927))) (node (node (lf 1237015) (lf 1053967667600113764) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 1053954475205410870) (lf 12953559213) (lf 12953559213)) (node (lf 1603336999258325028) (lf 1130534359494672422) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424585) (lf 1044939577892519968) (lf 3424585) (lf 3424585))) (node (node (lf 6375612447) (lf 1026930672914726952) (lf 6375612447) (lf 6375612447)) (node (lf 125907571875973) (lf 8633977051981774651456) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906726117) (lf 6272523563778688778248) (lf 15906726117) (lf 15906726117)) (node (lf 10469310475) (lf 104465954111550) (lf 10469310475) (lf 10469310475))) (node (node (lf 22542605918217) (lf 8412580083304722071596) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206375243971) (lf 136354073247864) (lf 129206375243971) (lf 129206375243971)) (node (lf 141303956185305) (lf 7231790286609372577804) (lf 141303956185305) (lf 141303956185305)) (node (lf 1035930175722176523) (lf 8191327250706466537534) (lf 1035930175722176523) (lf 1035930175722176523)))) (node (node (node (lf 352267) (lf 123157517402166) (lf 352267) (lf 352267)) (node (lf 30239992635415) (lf 125351037157428) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 134702523645972) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211559) (lf 972874286602321942) (lf 3211559) (lf 3211559))) (node (node (lf 14563860617) (lf 1053936877918584872) (lf 14563860617) (lf 14563860617)) (node (lf 12953575607) (lf 9150620988537844842550) (lf 12953575607) (lf 12953575607)) (node (lf 61029808365639) (lf 138001864065092) (lf 61029808365639) (lf 61029808365639)) (node (lf 3277145) (lf 891813892295540772) (lf 3277145) (lf 3277145))) (node (node (lf 123158188531868) (lf 126458467762216) (lf 123158188531868) (lf 123158188531868)) (node (lf 126457260597442) (lf 1035947773948379200) (lf 126457260597442) (lf 126457260597442)) (node (lf 24696963152) (lf 7453250292487068925960) (lf 24696963152) (lf 24696963152)) (node (lf 3489988615) (lf 1071964475265761348) (lf 3489988615) (lf 3489988615))) (node (node (lf 12550758563) (lf 119858310856748) (lf 12550758563) (lf 12550758563)) (node (lf 130305886822541) (lf 125359358771286) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105533) (lf 7453205258689818394636) (lf 2105533) (lf 2105533)) (node (lf 14631403531) (lf 8781560015069509140550) (lf 14631403531) (lf 14631403531))))) (node (node (node (node (lf 1204357) (lf 94568469332008) (lf 1204357) (lf 1204357)) (node (lf 103915728511141) (lf 837769590141796404) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085556937) (lf 1035953273654001764) (lf 123709085556937) (lf 123709085556937)) (node (lf 3293443) (lf 7969903243938975268876) (lf 3293443) (lf 3293443))) (node (node (lf 1140957193) (lf 1053947876390813760) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 837769592020877366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345441441) (lf 1130507970409906202) (lf 141302345441441) (lf 141302345441441)) (node (lf 3424565) (lf 1044953870872805398) (lf 3424565) (lf 3424565))) (node (node (lf 1270046982769172490) (lf 123157516566568) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 9445602264933595545776) (lf 1026932877709574202) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870067985174806694) (lf 138002669437008) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3285391) (lf 972874287676063782) (lf 3285391) (lf 3285391))) (node (node (lf 55528357437477) (lf 123156845461548) (lf 55528357437477) (lf 55528357437477)) (node (lf 110514274869385) (lf 119860189904968) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056371) (lf 7305766411889671651336) (lf 2056371) (lf 2056371)) (node (lf 1026915279751708683) (lf 891820490707484740) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 4630683653) (lf 837764099160358956) (lf 4630683653) (lf 4630683653)) (node (lf 1958065) (lf 123157785034804) (lf 1958065) (lf 1958065)) (node (lf 729109) (lf 134702523547656) (lf 729109) (lf 729109)) (node (lf 3260685) (lf 936845489449074708) (lf 3260685) (lf 3260685))) (node (node (lf 10403111059) (lf 126454307012694) (lf 10403111059) (lf 10403111059)) (node (lf 103916399648939) (lf 918844287360761910) (lf 103916399648939) (lf 103916399648939)) (node (lf 15504023779) (lf 1103489671851704356) (lf 15504023779) (lf 15504023779)) (node (lf 3473729) (lf 7674593220167616217120) (lf 3473729) (lf 3473729))) (node (node (lf 103914386186381) (lf 112163071459368) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235342531) (lf 8486529196882861523002) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545428901930) (lf 1130517869235929162) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3449251) (lf 127555161374762) (lf 3449251) (lf 3449251))) (node (node (lf 1368103) (lf 918836590108164140) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 8634112164368642523208) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798647) (lf 1044953869933281288) (lf 7986798647) (lf 7986798647)) (node (lf 1026920777309929479) (lf 1071975470918910040) (lf 1026920777309929479) (lf 1026920777309929479)))) (node (node (node (lf 1122313) (lf 10469687348) (lf 1122313) (lf 1122313)) (node (lf 12550856883) (lf 1026930672914726964) (lf 12550856883) (lf 12550856883)) (node (lf 8120901719) (lf 134701986709516) (lf 8120901719) (lf 8120901719)) (node (lf 3162395) (lf 5903651740395191353366) (lf 3162395) (lf 3162395))) (node (node (lf 10256777044239291965446) (lf 1117021360918298730) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564735) (lf 1116992771199778870) (lf 1564735) (lf 1564735)) (node (lf 128108474425541) (lf 1130507971483648042) (lf 128108474425541) (lf 128108474425541)) (node (lf 3293515) (lf 792724804888477732) (lf 3293515) (lf 3293515))) (node (node (lf 4228112407) (lf 13690912808) (lf 4228112407) (lf 4228112407)) (node (lf 1026930679425286276) (lf 123158994092096) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676909) (lf 7674512142180183867400) (lf 15906676909) (lf 15906676909)) (node (lf 102265050841099) (lf 118759605272664) (lf 102265050841099) (lf 102265050841099))) (node (node (lf 162730472669192) (lf 900814489246040108) (lf 162730472669192) (lf 162730472669192)) (node (lf 128656552321218) (lf 136354475901048) (lf 128656552321218) (lf 128656552321218)) (node (lf 9445854497302812360888) (lf 7969660049559096819724) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 105558888153099) (lf 7969885260326791331908) (lf 105558888153099) (lf 105558888153099)))) (node (node (node (lf 1206973497100812292) (lf 1116992773615976502) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11437512780695877238806) (lf 15034171444) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1126020317460381850) (lf 1130534358286712852) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3408169) (lf 855785094336987158) (lf 3408169) (lf 3408169))) (node (node (lf 14563942549) (lf 105557411659816) (lf 14563942549) (lf 14563942549)) (node (lf 21475369022) (lf 864793388808405050) (lf 21475369022) (lf 21475369022)) (node (lf 13208400238163494748198) (lf 138002266718282) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342687) (lf 1071957877390688292) (lf 3342687) (lf 3342687))) (node (node (lf 2886000675) (lf 126458870415400) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 1035951072483262528) (lf 1646665) (lf 1646665)) (node (lf 974947) (lf 855780695350951944) (lf 974947) (lf 974947)) (node (lf 125351036780551) (lf 127556637818950) (lf 125351036780551) (lf 125351036780551))) (node (node (lf 1053944578930204834) (lf 1053936877918928940) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1062962225558880396) (lf 1035953265466703958) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1153058959936815292) (lf 828753600296828940) (lf 1153058959936815292) (lf 1153058959936815292)) (node (lf 128656551526411) (lf 1044953874094030918) (lf 128656551526411) (lf 128656551526411))))) (node (node (node (node (lf 1597587) (lf 105563585773608) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 100061329932340) (lf 130304007577741) (lf 130304007577741)) (node (lf 15034097868) (lf 1117019166458445926) (lf 15034097868) (lf 15034097868)) (node (lf 3482023) (lf 792723704303091732) (lf 3482023) (lf 3482023))) (node (node (lf 5435957257) (lf 119860190478408) (lf 5435957257) (lf 5435957257)) (node (lf 16711688377) (lf 8486340043499488362550) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564909216) (lf 1130534358689366042) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3424567) (lf 828753601236353050) (lf 3424567) (lf 3424567))) (node (node (lf 120409073885339) (lf 1116992771199516712) (lf 120409073885339) (lf 120409073885339)) (node (lf 9445602263833815416992) (lf 119859250380858) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 136904835899593) (lf 1130512370872401982) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457393) (lf 882806693175001126) (lf 3457393) (lf 3457393))) (node (node (lf 29140078338053) (lf 1116987273641361452) (lf 29140078338053) (lf 29140078338053)) (node (lf 128107668906183) (lf 1053952271081717832) (lf 128107668906183) (lf 128107668906183)) (node (lf 9224480056518695862450) (lf 7453367386077380771848) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1116987273641295883) (lf 1071964475802632260) (lf 1116987273641295883) (lf 1116987273641295883)))) (node (node (node (lf 11074084997) (lf 94568469676076) (lf 11074084997) (lf 11074084997)) (node (lf 1564839) (lf 900825483422728244) (lf 1564839) (lf 1564839)) (node (lf 52232775721031) (lf 1130512367248523272) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211535) (lf 855785094202769428) (lf 3211535) (lf 3211535))) (node (node (lf 14161240211) (lf 125358956576868) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029098) (lf 8412616117599299239990) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15772475619) (lf 1130496976098770982) (lf 15772475619) (lf 15772475619)) (node (lf 3195205) (lf 891809493980594208) (lf 3195205) (lf 3195205))) (node (node (lf 720662262378037388) (lf 1026926274868150312) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 9150620990736868098106) (lf 1613893) (lf 1613893)) (node (lf 131407411962027) (lf 134705745363024) (lf 131407411962027) (lf 131407411962027)) (node (lf 3219847) (lf 7674728333653995716650) (lf 3219847) (lf 3219847))) (node (node (lf 10846928731713944436742) (lf 8486340038001930223660) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8560262142083443769480) (lf 125358016594006) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781943) (lf 5682263784414951669772) (lf 16577781943) (lf 16577781943)) (node (lf 1053942375476805643) (lf 7305793463174249873470) (lf 1053942375476805643) (lf 1053942375476805643)))) (node (node (node (lf 9740205138888510980100) (lf 126454307012660) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550824083) (lf 14631403572) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930377) (lf 1130514566540247052) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178785) (lf 1044923084546768918) (lf 3178785) (lf 3178785))) (node (node (lf 10805764245) (lf 864785690750451752) (lf 10805764245) (lf 10805764245)) (node (lf 4362592287) (lf 1053962171786805302) (lf 4362592287) (lf 4362592287)) (node (lf 130307766132901) (lf 1130525563669954602) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244369) (lf 101166882258980) (lf 3244369) (lf 3244369))) (node (node (lf 1297071879269629968) (lf 126457528238120) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 56630687899719) (lf 1117004870659801152) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449960551) (lf 792718205939564552) (lf 7449960551) (lf 7449960551)) (node (lf 14631010315) (lf 891817191635730494) (lf 14631010315) (lf 14631010315))) (node (node (lf 10994736873683535806474) (lf 8633977040986658373676) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912724082885) (lf 1053968770332967014) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056427) (lf 6125012663782550487052) (lf 2056427) (lf 2056427)) (node (lf 1053947873035026443) (lf 1044946177378304068) (lf 1053947873035026443) (lf 1053947873035026443)))) (node (node (node (lf 112711552835717) (lf 119859250954298) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107859607) (lf 136354072559668) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034212570) (lf 134701986791446) (lf 15034212570) (lf 15034212570)) (node (lf 3162411) (lf 972878684648833046) (lf 3162411) (lf 3162411))) (node (node (lf 12416458889) (lf 14630158376) (lf 12416458889) (lf 12416458889)) (node (lf 106115691389105) (lf 8486367067296275890234) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726957799) (lf 138003206242392) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424613) (lf 1044943976207532068) (lf 3424613) (lf 3424613))) (node (node (lf 12013838499) (lf 1053967664244621352) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 8634103152771341254720) (lf 48933703852103) (lf 48933703852103)) (node (lf 1666396739890462770) (lf 936845488643768328) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 136347495235595) (lf 127557308907600) (lf 136347495235595) (lf 136347495235595))) (node (node (lf 164929764409380) (lf 1035947772606201900) (lf 164929764409380) (lf 164929764409380)) (node (lf 6376005711) (lf 1117019159478976598) (lf 6376005711) (lf 6376005711)) (node (lf 210014640521278) (lf 101166882062348) (lf 210014640521278) (lf 210014640521278)) (node (lf 126458467762187) (lf 1044953874765119568) (lf 126458467762187) (lf 126458467762187)))))))
set_option maxRecDepth 524288 in
private def p37623 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17842ef8adea29b093c13391198d361aec39d90c2a1ef17a42f280e301be0c620dcc1b9219717842ef85e316551a8e2f182ff05e506e62ef81b90d46062c8948a288d47432c8a681b90d4608ec2ef8ab305fe450c2f485e7044e28a44d7824f03264462351c5df037228a42ef81b9049e0ab435187450e62430c57885df0b06162c2f285d908c62b92865cd0d0bbe06e451485df229a06e4559824f055a1a8c3a2873121860a7c57850c38b4e171a0dcd14d0bbe09548a7818b0372446452641b9a29e06e468690c3192a08d480890d5003a005c86581aa8373453c8a1915b06020bfc11d823f0486330c0dc8c93215a404400e8017014606ac0fc90f71949457628c850ea1ef330c029909f22ba1a0687b90f119a643b461a81df013a1a028aeccc300a617840828c8121ee43c46698cff03be1a0c397864f01a611042428d00a2b7453c64b8ceb061a45562f085e30256049c2f4801d002e02c48aa81aaa2b3110423c849f17e5455610c8146a29f16cc12a914322aa455c15686a30d4e1d1439b86930d3e0994139819b037a453c2c185930bce456c8ac85e10bbe30428adc5e10bbe30328acc51909c9455e2f085df14f945562d985c70e661d04352908ea2a70e6c20e5151846a339a8a6d14d04aa45028a7c5df0bc230528a6c5df1452093c8a0507ba0f61a8a8a5c2990521452639b87348c8b191404a514785320c628a1c5df0bc225c2372c7410dc944fe127826698f30bd42ef85e3228644fa550cc8f192e165c2c585df0bc631e414b827122862a828a2c2ff1929450e17185df05b62aca8a0c2ad20ff0bdc83f86a2a27f0b74550513d849e099289dcd21080e34a289cc5df0bc607dc89bc01d202144d6058812aa2670c3486a8c5903f632c2898c5e10bc602c40998128a11f095417182ac8e871d143a1908e8c47093c311512f992214c464d512d81624042895c5e3053e0a741795129849e4462893c1df0d03025486486808cff1cf433f5125807601a266cc5e10bbe336c82b8cd8a24705dc27881c48ce31cbc33851218cc618a63978628a23f17842ef8c4120ae30fa88ec051012a437c06c511b8bc2111c2428ccca233099483a82aca22f1d14351511584ca444e84585c68d2b1a541324d2f999613c469746338e7e18ca888d00d0df542de2bf90b70df5443e0228082a1f701bc029817721f6077c886c66f22171cfc340510982d60c7a883c05321f5441601d8082a207178c2ef8561167943762f480e701c20502336c5e9007600f40a24619880e102c697460d8cda19d430686190c4a1b2c86e51018c82025286ed0dd00c143fe04a83650c821b1e39786c6a1fb19d437a86caa1f705dc0e050b38bc2177c85950f98bc2121287bc06f21eb08ec66950f3a1aa3292878c1490296324c877d0ad190143b62f085df080e102c875ccf720ae33ca874d0571a61439e0568614a1cb017400180d0a1c700fc82046158c2a0252870c72f0c9d437e327872f0c81185630a8642a1bb001c1b2464b8e7a192a0cac195033a06644cc50db80a200ac04e805d214f02548538624a1b309ec17946158c2a194406850b9a17219b286bc15101a1435609790c4a1a7146c0d850d18e7a19b2867c2352195433639f8658a19717a42f3823b04551b0e39e86c2a1931cfc31f50c78cbe0582862c5e30bc2049a861c5e90bca178c17990c1846a0c7a85fc6510e2e19ca85ec0d100ba42ee32590b98e7a1892324c73f0c9142de3a28724a16b02846a050b387c60f62858c6190ce942be3a3870f8e821c3a856c5e30bc242a20d6c1ad003206d2855c177037d42a605b812aa14f1cf431e50a58086020a851c5e10bbe102420290a19a6a415c69e509f846a342284ec5af0bfa426e3a5871f8ae2187e30f871ea133179c2c98583007e0104274461d8e6a187438e8570a12f169c84285fca12b006c01081aaa127010481750118bc6178409546a18b4e4042310c6210d41188e15686a30c461cc42e35075a0ea1a8a848d07d210b42143a1508f8b4e17fa838d0710d454236133908b8e6642263a08694a10f1cd430e86b505ed421631187310b91420e2da835f089542068248022a0ff188c358507d8b6617fa83dc6230d620be283cc6b10d3b1d1434e46978d2e0be430e86b4a0ef1d0c83ac7450d251ca6394857ea0e701240d750718e8a1cc2837c16b09451ba63a286e8a0db1cdc34b506b8b26161481050698aa2419e1e883f0a0cb17ec2b787430e8a1c62831c5b305ba09ca830c017003e0d5282fc17f02fa415282ec2c120b708ec82a505986660f5282bc33307b9177630185dc858b178c16582c4a0ab178c1625053859e17da828c37f1b59413e364904d8e2e1942825c36f09fb13f4282859ea09305fc0c0859ea08f177c1ee50458b76176a821c01f019941061da8068a07f16842ee503d891e108281dc3af00d140e639e86da893312642fb5037891a17da81ac6070bed40ae196902aa0670e44818c32b06dd40be1d48068a05b123c240502b87be0f52814c39d06d9409e2ac85950b0e409616985f6a04716542c3902185a217da80fc5c7099a407639986fd8e821bf280dc5950b0e40662ac85f6a02f012c0a35015816a02fc0a050138b4e145c2ae90118b8e17f4807c731201b1d143a1500b84821432804c5ad0b91401e12a82d905552af656984591579) (ReplayFast.packedGroup 6 0x73c673912b14fa305487ad11904c927fe11f8cc31a1217a42f085930b16179c2ef85e306ba13c428b8c11165243d40ec853103b633dc4ff90b3045544ee32c8ccd85ae15748de4659997a44ec65e8ceb02a601b402780950c7e1cfc32c823d22e6045a1e4cccd079143ae1538271153118f62f085df21d50f2631e8cbd230e463484f8cf300da013c1e4809502aa1b4e87c8d00879318fc39f86d321ea177c2f0905719ee01b41e4518d997a44ec8c3c63d197a177c8c4856c8c7b32f42f085930b16177c1ae863d230e08fc84f85172382330a8c3ccbd0c7a44ee2f084851a4b33ac68485f91a0118f612185e11a4a0e04874806d009e32f404a863f0e7e196431e873d0c4a07648b991a0a1d332f4850c23d19a534c66808447190132f61198cbc9a4b12146924cdf8bc2177c2f18d3119be351c82b82a7230a34e21e5c329079534d62f085e3164934960a981551a4933361fe90f921d132f611a85e10bbe32f469a8237227633348c34d35997a178469a84851a4934d665e806d009e17842ef8155046e34a404a863f0e7e1b4c6668d1f20ae34841188cd7079314c41e44ccd9a5233242f085930b16177c1ae91c2997b178465e84850bc2177c11b90a31a8e102c203918d1a6932f687c8237197a33342fc8cce997b054c036804f046e02542f085df0bc6472c1ae9057197a471415390bd165532f60a9806d009e025431f873f0da6196465e90a1231e0f128e5c5e10b26162c2ef85171a6a470431f873f0cb2054c0368cbd054e045a8e4c6c5238f1cfc36950e98bc2177c1ff83fb21d146868d081189a6b34c42fc8d34a38b17e41188cdea387145c8e0c4f10ac230428dfc23119ad46ee02791baa37b090c69450df812a437c06951bb80be001c1b150478bc2411a8dcc563220546de58d8569163146d62f08ca5205a33ea8d9c5e119ba40b41188ca099bb08c466e51b18462338a8d7c5e10bbe0f74196848107b20a9c11b8cfb216640b420b85e90226050c2f18cef06fa21ea8d6c387082946ae2438480997b18f439e862519c608e466790e5197919d61388674967b33346a385930b16177c2f18d310a2e13c459e4d29a13e34a203cc02700f146a63148682a34b0fec02783292349469e02791a587020d9262cc09718b1468e11a8cf6a343000c02f519f892a10828cecd47088e323285ec5f92179466e66b919999be17e467146478c8e0252850c5e10bbe42828cbc04f01a54656083912fa25e327a1e5c5310795464e16c815ea32318a436f518f854e004408c518da0ae34e230cc6191a6a100c69e518b8c7a02528c4cd050a0233ca8c3d0571a3d43a68748d38a30b14c459547278e821c9c2bf518385b6242a8c0c2dd230145462f085e315560b8c57c50e5809e073c015805c997b338c8a88cbca17b14c469c4675809e439437a8675037e003c00290bca1cb013c316865321c9428e20690a2a30317842f182db15311ab638b86aca2ff33ac1388c8098f331e458050c9802a0254864860e8d0f1bd4343515182fa4542360c72f0d8145f60be822a8d9b1abc366517ba186422c89e5179808a08448bbc17d035545d631f8094a073025420a90390c7945ce66982a719d543662f190d8a2df458c17d51518bbe178c10381f6a297013c04b807500be450e314863483bb0a9c0ee473584660a5a340c06f03b919ee8ba90c2824f457c39c4107954245bc0dc805722a2452c08381f9215a013c2f485e10b2e162c2f18127202245540588147042219ec14b82d70d42330c6528cd302ee1a0233dd151228606e455087352296041c86187390e4219ec0db81d0a29742b42f485970b16179c86a90cf229545be8a88aa122e643548b751738e6a2a8485691510372450c02b85e90b2e162c2f381070b4e45cc14b81b7047208b4898810908a617248bac7390e4219ec0e851738bd2179c8b8c23b046a089a34ac7410d29455e80880b1028d454655090ad0e6a45440dc85970b16455c14b82331961455e11a8cb0a2a32a848a89137035545462f085e3002e04aa8a5c297047208cc1154735a2ae1cd48a5513385b60bda39ad14322ae430c39a87370d6a062c55090ad0372177c0ae915121aa45bc89c917103260bec5269133061a334a8b8caa1031643548b785e3037242b48a885df133a27048a0829913a1455e8a1818b154242b40dc85df0bc6041c86a915122ae064c8b789c1142a450414d89d0a2df17a42f3916d845e4566118822ca2a3165c2c591510521041e55081b900ae177c8ac8107053a2a428acc1b91542015c083829d0532177c2f18b8722822d028a5c1b91542015c08390c30e6a1cdc35a82990bc2177c2f1914b05ee0b6c595514b8bc2177c5b8512d8466089a083d0ad225a041a8a2c7470d4b1d0435250f78e2e1a1264ac24f21192a865508c9298cf17942ef915895432a848a28aa10372165c2c5914b1542325487b8c66a2d71b8c357863a954308d4550516986560db2550cc9518ce06e42cb858b04660a3c0718aa08c731a1c37a8638992b06e464a829922d603a48b48aa10466324a8b5c5e90186050464a81b90532177c2f18861112e22148a0c24f05b64502887c219221d45a611a8c92a2cf059c0a0516582da128a8b1d1490d69453e16d9128837306e486582e3229d458634c915f8e4219ea8adc017007604a60a38128a29f)) (q (ReplayFast.packedGroup 6 0x8e461880ff19a911fe6508ceb19420aa463c847f0ca20a9c65e8c970552328463c8cab08fe19441538cbd1995334e0bd81b0999b036c0604ccb854e164c2c58069076a14348dc8d088ca308e4669463d87f6101c6a0447f8552328463c823919a60a9c65e82390bca19442f080690c7a1784230847e8ca319446694cbd8bc2178c336887e995709041544ca7a16a32aa650c2330551321608380ff18750aa664282a919d5327601f8068990b0aa46428c3519cd2cf62ef85e3054e2cf261ac10701fe30d264bc39d00d1324e2f485e501fe0c5a321c643012932162f285e905520c6c63c85970b1632146808c8d81da0a5a642c5e90b2e162c2f2828f19030c5c6804c7d99f60fec04a80a1194931e60838c3498cb03fc6864b3d8a6231e231ec4a308fd186623084a2855308c415443c9874601a2154c1070bc20f2411b8aa1055218f430c8c3b1a4234a42988d0d01fe12140838c3b0bc2177c59e839d00d219b446046198bc2186415385970b160a5c2f085df0bc631945958c5d0a6209c46674c65854e17842f18a988c7b0aa411b863d1a4234a42988ca68c7b162c11b85930a2e0aa4550859707920a5c2f182a70c7a332c6428d3d1a5e09c454f463d855208dc55083c921f218f258fc86505ba21e231ec2a70b2e162c14b8b1f0c7a34040b68d34963f165c2c58297020e17842f18c2f185643ac61d43c9855208dc55083c90bc2177c58f8d211a5214c486e88c0967b17842f285df0942301a58fcaa1054e17842f190dd10fd19462f28b1e8c3334f42fc86188c7b0a9c31e85310bf22cf231ec58b0b26145c2f28d470ca218f458fc4a1163d2a868978aa0963f17842f182a7164919462fc8d4a8c7b0ed4292909900d10f2608385e10bbe178c61d8c41189e0a9c8c242a9846e1784242919a820f041c2f085df0bc6316432841078552041c31e83c90476090c62a4651963e18f611a83c98ca233ac328863d07913166095863f803e0f7231ec2a9208e007c8088c928c33121469c43c98c7e0f2411c86510552315408343c9855217841e486510c3218f431f8651163e196403885e10bc604ac0518c59215a013c04a86410e5e193c0278c8116532ca466146198c7e194415481070c3208e462a4c5d98ba323262accf719a614c4684461998ca1784242863f0ca22c7c8568c590bc2178c09580a306ba18640278c97012a1904397864f18fa18fc3288b1f215a17842f1812b014631641ae861918a9325e2c5835d0b26145c0388d3d190a34e469784470ff5315667b917f190234c4038911c8c7f194431f8b1f0bc2178c095801f0ca233cc8c483748c7f090462a8c650ca2316411e863f19ed319615485e1079312141e44c59813a43cc62c463f8652100c03885e10bc604ac05190ad009e025431f86410e7e1cbc307864f19a6319463ecc7b2236034a632c5e10bc604ac05880a3009e05dc00a802918d931563288b1f8552324a328c2a9020e17842ef85e3046e194464b8d290256007c58f853107ba348258fd1bf0ca308cc15485e10bbe178c64e865120ae0f7464c801f0255194664e82370bc232f424282310bc2178c09580a3215a0aa4083804f07922c7c62a8cd9199632140bb827101a2194438b86730abe071262ac5e10bc604ac05190ad0552041c0278071080e14c465f8c7d04e2034432887170c86025404e80971942435462a4b1f85520f242f085e30256028c856804f19c6351c632806f2146194438b8643163e025264ec5e1090a08dc15485e10bbe33341ee801f2022327c2fc8c9c999b08dc1ae82a9020e186465e8231233201bc85e85e10bc604ac05190ad05520f24646919d199e09c488e8b1f813a025c58f4cbd84620aa48ca4c8980de4472632c04f191a2ca46674c5d8a6231f2594c27101a12c7e65590d518c927fe36186248793055c0ad8c89215a3272154c5e10bbe0aa404f83c9163e316467d90b32346090c84f89ff19e608ec669853112e2016c65e8ba6963f08d41e4c2a9013e02741e48cdd046633341548097013e0f2458f85e10bbe2ca462e8d29216634842988ca712e233341e48d290552025c04f8b1f18ba42cc69085310bc2177c02d8ba70736349a653ccc91a5217842c9858b0bbe145c68f84f118212ca666681d90552027c1e48b1f013a17842ef85e3054e2cac594835d20ae34942fc853119be40b46534d258bc22ca42f18ccd054e349449450a18e4634de35d86b905f53496154809f07922c7c2f085e300b62c241cd8d4a9653178c2f08ccd054e0f242c9858b0a2e2ca449483c90bc2177c2f18b2b0ad2333c154809d1956165c2c581bd1a3a2a64691c0e9052d3336154809f079202746668cdda36a3492666d1bf0552027404f91b3079247148d84b1f8bc2164c2c585df0bc633ec6918d4119ba0a9c59585310ad234dc59490570466145a1e4c5e10bc60f2411b90a119d60a9c58f8cf312520aa42f085e300b62c2465ec39b1a092c7e11b90a119d60a9c154809d194a027c8da85e10bc6339c0748d31163d0f26154809f046e33ea154ccbd0552196466682a9197a196465e8ceb21d20aa41e4863d080a1b4a680d18122a10f2615483c9197a100c2048cf7235e3402874c2a9197a43a432cd0ed1a110aa61e48cbd0bc2177c2f18cfb0cb244ec684823f198627fc31e823b19a614c459589710552) (q (ReplayFast.packedGroup 6 0x153c6805043807e0edc034502f8c4a018232bc3b10cad1b4e01580608a17131c3694509803e02cc05a83750a12142c2cf4335866e0cd42cf5019892a10626a5c33106a9351e6a3830b86260c2c2fb4d47827612641248081083d08a610f8228837f05cc87290b9037d35060c980c69a7b0e541b74c6789c214aa389c04918ce1c4a184c3090bed34ee01383871a73017c69ad14300ed34c62a8854a9a5f41e417b4d278972138a692c2a7036a19fc692800f03c13496153815302310a5610e82949a430c8c1b14d1f815e037268ec01f06d9344e0b08d0d80ee342631986609a0312e42a54cffa242058267bc1b50229339e12782aa99c7009c02e4ce184ca337e8448cdd8d660bda66cc39506d9335e2708c7699ab034c85f81c4999f11dc2424223844608842fb4ccb89da14a265fc6bf068532f622380d899571b448634ca7a0be06aa650c32b06e9324e2768374990b41240d94c818c361a4a63ec32306c908a61f68086844b08a42fa822498f719c436f4c7786560e541ab4c6d8aa217da376c34b0aaa41ac271457f8dda15fa633c01d0199319627081ac98bb0fac0434c5586560d5a627c68703bd1d162a9822a8c7301d431c81de8e831ae417c433186620cbc2cf473f808a088c1f780868d5b1a7434946578ba614a214ac4210cae1072146c28d0b220a52342d0fd06c90ba634286ad05d11cf600d90428c4716b4311460d80aa183239bc14b21b5077603781dc8e5f027c8d643cb80e20f2a396c05522451cae035914a8e53178c82e41b9829606e2390c14b232d1c5e1fe91a680f301ac03c4713809206aa386c38b20a10186027806080bb013c02e4063809e018a02fc04f00bd01960278064837f014c0df41df80de077a08ac06d02290466036811886cb01541b2407580d601d21e3c071078d0d8e02a836286d301541b4436780aa0d9a08bc06d022d070e02981c2838b014c0e241c180a6070206cc05101b1034e02880d281ab014406a40d780a2035a068c05101a10f1603883c480ef01ac03b41e180de0782384c7370e511bfe39b87088dd71cdc37546cf8e6e1b3a34fc7370d3d19e639b86788df31cdc37f468b8e821a2a308c72f0c211b4639e918a8c171cf430546bb8e7a1b4235cc6bb0d711aae35d86aa8d371aec34d46918d761a4233ec6bb0cf91bb637c86ec8e171c8438947058e421c2a380c7210e01186e3a2861a8def1d1438646f58e8a1c12357c6af0ded1b8e35786e28cd71bd433546f38e2e1bca377c7170ddd199638b86648c1f1cfc30746bf8e7e1afa334c73f0cd115fe396857e8e4b1cac2bf461b8e4a15fa00ac61b0029185e30b80148c27184c00a46118c220052307c60f0029182e3058014989b014c8554c49815a014486b45dd8b421772623c5a1208913962d184e48a8f177c2a342c18bc60b022eac5a10ba911ce2f084728a97177c2a544758bc211d223bc5e108ed11c62f0847089c7168c27144eb8b4613aa273c5a309cd13a62d184e88a93177c2a4454d8bbe15322a2c5df0a89175e2d085d68bb716842ed45d98b421762163c5e3058d0b0e2f182c2857f178c15f45838786160a621c107223d3106199836c987f041c6274c3d820e312261dc107188d30e60838c42986b041c6204c31820e30fa617c107187930b60838c309857041c6174c11820e30aa59ec10718592ca60838c3a9543041c62646d98aaa17da369c4c500451a3e34c865b8e421a3a32bc3ed093119462ac82268c9f181c16790188c8315641f8463d8916120a18ed0f70cb50c5618e85ef0629160e11a809488ff17842ef856318210aa635786d8836b1cf432b4095836a34341548095036a165c2c590ad052217942f48c80836b025461a8095036a31e4082847f012a08e467f824118aa319c369447f812a43bc15441b5812a33ac04a8cf70552025485685970b160a5c2f285e9063631e407c8105036a160c034847f076a1754150447fa15a194487781570c7a11fc0528c6c8c7b01c463e447f82ae1904397864f165106e605280d0812b08cc1548095215a165c2c58297020e2cf486281671a0104a60838c38812b0aa404a8d210462044c85685970b160a5c0dc8cd70a6208dc694409584620aa485685970b160a5c23f81b500d208dc08981b90bd2164c2f2859502520c6431e8189012a40bc1ce83b302160cf40588022836b00f40da4095a15a17a42f38249045a44c401d810b00d2119404a463d8bc2178c89a8aa0825311fc2c1858b0bca03e4082863d036a01a41da85d502520a820dac5e90bc2178c8ad412988fe0a7c31e8129022606e40da85611a9506d61da8c65213214aa094c47f01f2160c2c985e7007e438c81784e30bd217842f181b1036a007410c81288c7b11fc07c81130372455431e8d0101f242b414f80948c7b17a431e40958076319469d8c5d02ae33842988c77194e029404a4c6580d2160c2c9858b0bce0f241d7851709d2148a550c5e90492086431ec14721890256328807118ba18f404a86410e5e193c0688271197e14c4667465180a2014c63d447f822606e40838c41046e313c298823118610aa623f82a904720904550447f8ca234343288c8508fd2cf66328c3a8ca3194423f82a90b2e162c6558c9301fe039c1488241167a3472649c47f195632846494cab994231e259ecb3d1a251946154847f020e) (ReplayFast.packedGroup 6 0xdec6c4508da11a171a961c3811f594b061c58fa0a57f3f641c48ff6a57b0df41c18fe6a5770e0c1c08ffea573068413592b7a40e134a0dfc1cf037d4ad63a190c2a56736b41bd8da4a227444c90252b18b0630d2957c11f04ae0b02956c1cf1de14aae39992a9a1124812953cff507163fda952c61b0e614a8e36486c7209a440400480d2a54312dc272529f8a5614a425b84e8a53b471c337529b894e132a28ad08904d5144628a858d0a214a661be8f98a52f169c2fd529587a21512949c55901020fe2948c32907894a3e34a8732992b32542e5528d8342134a945d2871b154376009800521b949de1669276a51300b402f83430d7e189a841c42521054a1e1c083871f2d486e2de829b243533861268ce0a50b422435982faa17b0c8c85e5283839e3602940c7cf1f77481c1324fa59f4a13c47dd51818bc6460293fc5630bf549f616e907d24f70bdc93cc6b90e99201e1698806a4ef047c0a05275839e3b7a939c4b70a2546ee31586c9070246ea306c60d038149c612b926f85960b02936c32306f60d8a935c173038149a636086d4a4cf0f94932c32d07a9498e235812aa4c3020c92fc2cd0bed497619d859ea4b711b482c52598176037292bc113078611d292ac6f70d2520461648810a4a705b408452518bc60b242fb50538c0e414a927c375077949362bd8268a4970d04924c4a90995491e9238701099a15dc2bd85c7211609a2923c6990e7209a4922c5790b8d490e121909ea4831c6c2ba523f8bea050c91ec1412477010c04352398972340491bc23d0a8948d61e883f6a43312dc90c47eb89ca138c02687eaa313158425491890a6548ce25486fb0dee14ca918c55f095e14ca917c2d30ab20204115522d868e0d3c011522b832e0812914c2dd05f1489e37e92258e3615c2911cd671e3e0df479052219e163c8c2988f2ca43f1be438e521d8b76486e30285d6a433146c2715217832e134a90ac4630bb1484e0b6831ea423105c251520fa01a17f2906c55d0bf9482e133869b0e761722904c5a30aae17da903c7010d3148161268266a407064c900c24d222947fe836913ca3fb0b8c35051fba292171a8fcc4a9099913ee27d859ea3ef076c158853523eb1c2c354462184ea18842e351f38b5a09d42e486218c421cea8f8c167063147be0b48142a3db1c243a451eb808e021a0c2c185030e167a8f4c08705a602128f3c05302e6182a69ec32b1a79479604f8ee4a3c7082c04351e18b5e17f28efc30d04913d067a082311ed13d2e7a582311ef91d0e3a18730a3bb134c8edd01d0b8d134625484d0a23f447c29a51d98c3e1ce285ad0b506c5475e0138076a3ab027c1fd90dea1cb027c87251d3a0ae41648e8c5510a8d473e05e812aa1bf014486f51cd809a008a8e5c17503f61a028e2c5bf0b3d022627485550aae02228d1c0b701b945ce29a912f85ae076415f5091a0da1ad2408c2eb04ae0afa404c2e32121201e04081468fff158c2b847f588c617723e7c4a709991eee27a87ad8dea1bea3ccc463093d1d8e30285f68e2b15842fe435b8ec61ffc3dd88110f5a16842f0835b100e17da1adc06b00de0d6c404855723461e6438a869104010d6e1ad85590fe90d6e3cc835b225e1fd23d6c06d00de0b343d687cf049e0ac4354865b22e50d6e38a869106b546fe14f85d8900f180c40351af86660dba8c4c4cb22871be438847798af613421adc06b00de1de21a9c35300360d6a89ac61f0ae9203e38a869103fd1fee02383e50fd70cb41aa47dd8baa163427247bb8f761ccc8d747bb8fba202438787bb2246203a3ddc8070fea1f74404870f225e1ffc1e887bb067e0d043f547bb8fba20242d3806d0ffe1fec22b85c50e62403435286fd00de132c252857b0ec61514158855d0f9e1eec2fe47dda35e1ccc34586a50e1e201c3fa91a30b461f748df85f70ec644d48a147dd80da01c403786070fba468440791c10f3246243e791c385b60aba8c4c06d00d601bc8c48762a38301ac0378200a34701c4037854f234546fe2f087fea37b020408f8144a36b169c25c83d108e246d42a251b98aba17ea8dac55d236711e42fd51b1849a0b7413a432f8b321394271804d065e0d52834c6f70d111fae3f5841720d146be8c684570ff546b6353906d227d469e0f682c4a347203c8d0c5610a6d467625c85448f770b5c2f082cd023e0b042c482570bee1eec30382dd0fb944d6036806f2269466e0b58318a3330b5c160519787a211c28cac11f08e5463e25e8022a31b169c2e4518b8b461b628c4c4b9010217bc2f681ed0a9608b46f083cf0352069c08d8022a30f12f425d8022a30b16342745181859617da8bfd16305f145ce035806f05a608043cc515b8402196c354515585ae0be28a8c1ed0a8d452e07e8140a2870b343e7513b83da0afa89ac7ad2263093c158512f8aa215544078809224701c4037911a8ef3080c0cb8778a23f4524388511b895214e2159c25505c60aca88cc017035543de195839306d943ce0af8d0900e943be0238084a1db0f641ee832d07f143ae02481b0a1d318cc36250dd86ca27fc03050db8c9618c286bc5a30361431e25f8544a17b00b41be8365216b27fc02f4d41806a3502855c03b0109428e05b8122a13315641fb505d88c2127281dc04120754146058812d024518e60bb8638a08b026c01980749a03)))) (q (q (ReplayFast.packedGroup 6 0x50ee1b68512a6f315549bc54398b4615549f35437a71a0b7493d54358ac250ce30e90c2a22b062c88a54318d2a1d1aa0fc5bd04ae0b34a0f542f8ac216c42fe542d8aee17f2a15c2cd0d1a1ad40ff820503b201cc15f9155028d50a60ff865b284f1adc17b542588ca311aa11c68b03fd50860c993b0a83f0afc11c9410a777204417593baa83b0684a0ac5a72829506e19683daa8332dc45008c0d15be505e0d08ce0a82b430c80f87330af61a52a09c1a123ba4a342bc8fbaa6c34d842e55411853a4c82474c1a1033623a2a07ca0327662b82a06c5bf0986167aa05c1a1033623c2a04c239057d50162cc858f280923b60cd88eca80f068447354058392145aa01c59b057d500680e85c4a7ff030c90253d7895e4f5a9fec19312e94f3e9e784d0a7f7095c17882bea7f315a491890af23c14fde2d085e304ae16f42cf53f5a0da4ec29f9c29926414fc60c981fea10f421c2e353ef84ae0b1a9f6c2dd19c1476e8ed9248a7d706840cd88dea7d30d045c953e78bc6497a9f2c04d06ad4f8e17d845302ba12729f0c5690b5e17ea9efc197203d4f762c085850a194f6e12b881105d616f414d8239051d4f662de829b051d4f5e1af84590b921ce438284f2a2ab05748aa53d5894e16a480f53d3849a16dc30d518f89d613941a8918ea7a30b5c17b53cfa40e09aa9e6d27b27194f2e166811f27934cbc239859d04760b029e3c59b0e514f1622b845b17314f0e237859ea78312a412685b327621a6434987010c3610c426853bf83424a3e9479008a75b178c9d653bd8b921ccc37e908909a210ec13553ad859a047c9d653bb84724c829dcc15d05f54ede89785fca76b16a42e353b383424ec61268264a65f0b34997525d86724972996c5ef26594ebe164876297df115c5f753ad88e6161c2fb53ab8592095c17582c0a753011404253a5849a4e929d3c45714d94e960c58264a747066c3e753a186660f5a3a0c7410e994e7e09282c4a51f0934947539d86720f729cdc2cf0ec54e6694f84eaa72f044c8985395849a09a29c9c34b25254e460ae82f8a71f168430185f6a2df45bc2e4538d8b660b742fe538b8186044c0a2538986760f729c3c40f0add4a9625785a9254941d683a8ce6a70b0b6c861907119cd4e0e19d832d09c5061e0c3817d09c94e069a18748a6ff115c22d8b9ea6fb116c5d6537ba0ee17f29bcc34b24314dde2b19096a6eb02dc092537385ba28a29b8d28f0b954dbe20b849aa6db1ccc2e553658a3212dc9b252cf8a324b3a9b5c70f26d31c6c2b7527f8b5e49fa9b3c4a9263d4d962dd850ca6c7158c5c153618a2a1cca8a1c4a92286492a9afc2d725694a169429204a6bb006c0d8535b8b0217da923c19b248d347e68f810e8ec716843b15359a26241d489e5143a28614e23a1c7430b914d5e1af84f2a6ab0b6c59d53538a2e143c28e836ca6a3105c22f849aa69f1474287534d869613a29a5c561212d4d2602683f8a5574aac80453478e161d2c2fe534586a206a42745343a292430a9a0c56323c14cfe1a883f8a67b1ccc861533b8736145c29153398162033299bc17d03614ca68a285fca6231c2c91852ff8ac647f267fc09d19fd49862f19260901316cc40451b58aa246d2689c0991a254b262d792c8a377027c8dd52f9813a0582227c5ab089d4a9e20792a6a5a7154c97c52bf80a64b4a95ed2bd257d1e660b48798a5a3026c03b51bd805e01d269dc2cd2379327e04d8d3a8797100c1e5472b804e1caa0c1c1832621326e1fd92fe993300bc9684c9185ba41f20dcc051037101e604b8078991f01b42ef85e100e2326c82b8c9900de324411c8c8f047a327c2c9858b265146762a7919ca6674ccc043533587b20f5c0108339232a07da999c01b07ad1836278860ca663047c23a532f823e4cb6239859d20a94cae036806f22614ca6278851706b54c9e0d08202a64b030c135532382d61282990c257051d4c7e0cd84cca6334c643d885510f494c662b093190f0601c4035806f263b0804344931b8dee468298cc5570aa61eac3d89123262f1c3c9125315832e1f3a989c01d002e06c2988c27903994c3e0bd81cca61b0f54680530b8972153c27253098aea47642e550dd8b3a0a4a85dd0bb00bd347e68f81108c1b437430652d782ee071295dc0490199113e22b8425089d4a9e1c092d6976f158c2b08bb68e1b4a9c6da870d1b6d4a9e95d92a6a60f0d044a35305a44e134a931c0bf24c54c0e0be81aea603130c01150858b4e421297fc32507894bf6280836ea5ab4b54789448188da120297dc551098a0f3c2a24845a5f64bf4419819b10894bf60c9819710b94bee40b882b0342206297cc1ed044d4bde2b185fd0e921a7c37f82730af613d23ddc4a70f9e158c3dd52f5808e020a952d2a50b8d4bce27881c0a10b42142fd4d13805e344a978c66f03814bbe84385caa5db42c40e052eb88da0492974c1ab09d14b9e2108493892617da879c09921e54b968278368a5c7168c82952e1885e167a96fc58f0b3a0a5a96ec3df08394b6e0ac844701a54b661ef8354a5af3f641c38ff48ceb055c33a413b827617da96ac1cf1dc54b4e03781770c1d4b4604c807699ff33fc02e52cf896e138a966c7390b951abe23d86af0ca94b2e35c82f686130c3c18452c98ac613ca963c56305ba4782962d2c51b160e247cb52c58706) (q (ReplayFast.packedGroup 6 0x16eca6954d58c0612143cc54d38c06117ca68c51d0ba94846301845f242146fe3018463237d533e166811f05da0b02a07c341172932065708c81281d53360b484a2a9970b340c385e30ab64e3a5f2c4170c31061e5f2818717a2300c08f94cb0b3a529ea538476a9972f940c3945f18054ef656f93bf14014c06260930097cb2f949de8a0903425054a6553bd97ca532c2d388e927792f965f28a82a7bf047c1604be5932e2f942d393df12012f965f28a84a7bf12a49ef47438b4e1d0a966d2cd09993eee23c847489a33eec26854cb97ca061c60d8be51842282c54294cb0342095c573824d0b6650bc5fa54cb97ca517c60454c98d161aca8b5d16b08294f3e35d8630a59b1c0496653bda77a10d421b93cea5d307640ff501d8b8a40748fc4be5a5d22f940c38c02a41f483c38c53cd85ba15849e64be597ca4ba460346f38c861bcc23d541fa44e47e25f2d2e9283e4f6c53b89fb17ca2b640d085b1049a50be25484250c361bec34984d1087609a2a0fd2e9178e4ba4a64941f05ae29dc4fd942f034215841f954c996d6531c4fd43f389521d1c3a586fd0d161c3c30f84d1040a14cc1f98572a98f29dc56c94c7282d50bea178be4a98f0b7456c4c818b72093464054c580fa051aa53c11f059a0f34a539452a80f066ca0353f583424fd2384c24d0b721c22a61c11f0e5153060d09488a15f158485754bf82260502903d207263d52f688891f8a15f52dc857860087e701cc19f83c307e552ee8ba91c7193541de83b93b0a97316c42d98a1ea68f4d1ca5bc4a90a6952d62b08534a967066c9e054b1a95247e299ac11f266a11d2a57c19312f952b62ce945ea9571674394528d83424a3410194a98d221c0aa53c0cb00fa0512a2fc11f28bd52962419194a9470f9c0a154a1849a527e0d0949d9f7647e2850d0a10ae9526e2ba9499a9020bdaa4bd21f0ae90fce20783f2a92b4244133542b981a280426986f92855524e25785b70abe52460de84f4a91f4ec40c9894ea91b0d04528548b833652261269280a90f0cd41ba548589c601340d54187a5d2061aa40c61f0d6d51fe2b19432a8fb47642ba54318ae21c6ca188718a8970f0c1f8544187860cfc1f854318e1e40348b94187830e29da9f0c04702894f2e91684e2a78f15849c6520ba8a61ca28a5c5af1739417e166811f28b10cbe081914a830f482c0c386052872417c5ea93db178e4f2c23c832f0b760a7c2eb505fa41614640c3860528724f6c5e393cb08f22f54197c9e517a62b244ad93e1049a064ca184187a0be061ca409441065d34de010944a865f0b349058bc7279611e45ab832f0bda48fc0ae8d3717a616ec9e34d37a7c234dc3a653c78bae040c2ea432fa78e51f41975441a41614642b08bc7279611e45e9909b27c1417e905818729020b3482f948528721584a3f505f8aaa0b34a20835120bd51fe28c856d04921ca4a3f859d086a11dc7b783cd06a2514aa42d43928ca417c2b09484a9030b340c38b79180e4f2c23c945924fa2b92a2cc2570e51061e905811f030e1814a1c8bc6830f047c5e3920b059a155408f94652872301c5b5856128b2521427184e50692062c0c3948128a60afc56c82d719c15206a1c94850b7a5204229829d0bb5521628c85d1049215b47ad5481823e5194a2c943928fe047c2aa811b27ee138c1a4842ea8ff14642e782490ada3e12905d20b14c2482c5eb947f023e52049d5920b17aa2b2412685ad279611e42b092970e8e1d24844914904ce10dc2e454838ac24e069c09296a90352049058bd6a90351fc90593cb08f20b3408f8bd516ae158494b927d0e9a2b2435c825723320bda197c7eb065e11daa3fd20b178d51f6394944104ba097c916547b832625caa3cc19312e151de25b84e6a8eb115c5de5473810e0512a38c5610add51be00c802106a947162d184b72389516625e84bb28b1417e16693c70aaa138c272834920be5162a36c34909d1447e88f85c6a67f155403e933ea8d316cc2fe54658aaa006c03e8351289d4bde2d992f6a87f158435053c5849a16b4139520ba4164ba624193caa41729dc974834b175e0d441a4946f0b4a4f1406192e9067e30242e487330dca10f42be920aa78b1554974834906a20b349e2818728ca50fca1c946906060afc2cd825d03561392a34c2cd28d1061e0c39458a78b0b34a1f92e906a20d24a1c84d709c251c4181946d28de16449e29458a8e34ba41669465287e51a61a5846728d151bea2c944b803a10bca25546d847251aea2982bea78b07bc0c44bafa78a2ebaa34c1670282468c08554658aaa50fc974834b06a20d24408823927e616fca2c8529030d51561b68510a87f1824a1c4baf975e11545fa52e9a8725194304855525d2513c9bc943f0b821554a27945500fa512ca2c5467a12a13a2a2ac2cd0b3a515421754658aaa5194974c021003612ec97454658aaa0f74a31c42107e15186257855f0a69517e1668728a87f0a64a1f545d8ac24212a2dd45305815166166945328af008ca2ac11b0e51514e12e825f0045475603891d4a8a316b42d58aa8a89f0f741fb544d865a0f5aa25c5a30bc6097425e859ea1cf014487351e18ac24a5a8b9c4af0ad245cc8f054498a32176aa23d41f05ae511693d85fca7e70bac9f9544383260992a20d3c709c550fe9d5881105d604bca1ec2310629) (ReplayFast.packedGroup 6 0x169ca6e556585a205ac0a345138b7e144a55ecabd15cd0f6e1ed8094aac712f40d384e4aac304740648144aabf3c740e78d86aabb008c08d945a999b0324666537b85b64dec89e555b83b607faaacc45708b62d1292ad2550a69553e127954e8333066489e5537832654daaabc1d919cd5556a3d8a7eaaa717bc0a3555185ba0b6c4d0554f85b60ab2a76c11d29d955368ab85f6aa9708c411b8546aa3b12e4272951d2a93013427152d180664b42aa3c17d03ed52162cd817f290955160ed9358a233007488c5157a2ae050aaa1c32d004555061ed84bb065a13a2a9fc0a501a554f629881deaa77411c04a433986720f529c3c4b9270d1a5e34b8264a9bb16c4a6e51b18b6646c2a9cc2db05f154de17b9091227954d61e683f0aa670f4c8ce55319afe3d9c1be8f70aa5f0a84086552d885a04741eb8476aa5713c485e55298b1e50eaa8ac5bf2a32167aa7fd4ff2a29549e16d8a92aa4b00a402f5183aa2e460c486552383260742a90c19322795446a888faeaa3f119c088551d8972152c8bb84e4aa330964a8c4c5d808e3172a8dc0db02114e1e9c38546aa33096c011551785ba0b8c490551596060b8c55a55139e4e3bcc0e78d8e855f0b6c2ff9145055d54467d985f91f1d543e0958144aa1b11e49c0550b81020fd2a84c2db26520abaa83c2db05ba2a5aa82c169093953f69c694fd0bf9540e22d8b06aa030b6c15552759e1a49d46ba54ff85ba53f616d8aa2a9f70b6c15591450c0153e634f8748a857169ca1554f7853a0a3a83ad13d05b641d2a79c2dd143941de83b938ca9cb0474a7a53878aa653940d481a7270e12e42a9854b046e53cc1e98023023a10b4a7ac48308e553ce9178bc6a9d70b6c9a053878972154c2a582d30b46177c2fb94e5034e06a49e0938709c60cb4a7583d4a9db10b423953878aa612e42a585df0b460b4c2fb94e5278206a40d3938f0aba15ac29494ed270d53c616d88f4a9df145438d5387979e430c8ec9386a9db0f4ca75c023023a10b4239849129d303240a05387890a05a49c3905ca9cf0b6c35054e585a608dc11354e185b23382a65ca1905c628b294bc2d30972154c0f6854729c24a5ca658bc6a52f532c94b855305a6177c9c78bcea99712e42a981ed0a8e4f0611b922ea52f12e42a981ed0a8e08dc0f684b90aa6151c9e0854b07aa0cb427194e705a6532c27485c30542062c115929703da0b4c2298243057e092ca7252978aba090c161812f0266169c2e38731201a0444871849d08f24a5aa73c1ed05a6095c12182bea9cb4dc452f54cb8b864f042a985a30c1246029e0c4b90aa607b42a394e5299607b425c85530a964f049a283cf28a5539616994e1823e090c16154cb8b462f1ca2fc5530bbe414a9e0c2d321db0bb415f43f389a2114c87683f2a4c3158483250ed830e181c0b5849f09460b34242811f28be050c2c4807d07da4982535c16929c90fce2688a6b20be061c1f993c1182a53849bf43f3a86a29ac9e0825720be0fca56fd0ed07e929ae56f84d1299629aca6a8a00a9972b7c268818702d2535422d941d2996296c23c94e5882e4172a65d4cb1499538e2b082dd0d4153860b48417090a4172a6ac5a7086a476aa56c45b08ae275aa54c45b08ae2e5a56fd3c114d652a42548adf14fd29ae166811f14d61ca29e0c187059a178c9c7816929aa52b49e052b7a56e0992a6bc1d929ad537e08f8476a9bb16bc5ff54a995e22e1c16e94a8a9af0f0c29c54cf9426068454754a9942a2a445789417170d529e2548532a77b424c24e5147830e3206303816b059a0bac8a344d189a2529c12b94a919024ef2a65d27d145132062c482cd0bc629ac2ad8c810bed52a68f784d0a77b4ef453e54a7a8be1344a5382cd0b961ccc3878561269644bca5b54a794fa507450054a38e7250be30f8beca8330b7417b51ef8ac218748c64bed8ac215c2373c19703fd134637384d10b120b342f18bed0ab617dc5e78c81830e1674166811f232a11dc24883d70286006c0434bed84ae1624125859d030e0b342f18c8102d6181c2fb91ef27823054a158a0317da0684a1753c1859a047ca518476a3df181c0b58a9114ea28ac25484250b72186c37d924b17ca2972640c257049632045358adf09523052535c59d14d532065278a9114ea28ac2548561084a16c4a674adf97da109464044d1a996061c2c891bf09a2095c8f794a916e22b7c16e9418a3df167453e8a6b823e529a268c1870b2246fc0c38257049647bc268470982d24842268c4a914d6535c26889ef1352272c212870889a3068426881a127822aea535d4d7095229ac5108a55084a16e485b924a8e131c242b087492719533e8f6938ca6af157c9ab54a9830e47be16685e3271e167408f847707ce47ba9b4c6fd26d14cd62b0941ea15f1584407c197283d13461a084d08dcf1b9ca658bcf17c60b3408f905503b20b0416b933508f242ba373c6e7101e517c60a5447a9520812407d45f07e70b345018bed0b62158453f81a107e617f416b82bf03b2203ca5b542b8b6216cc56b46e7830e1b9ca6794d48dcf061ca2f944717d628045b8842529ae2e9c1a0942b018610f43738701242e25c2a15ca012856068453e5447a8be061ca6b8561288e489c9255447968e2e5c2d89437288e2aeaa6dd2790bf953668e386dca9af180c2429350a9a7))) (q (ReplayFast.packedGroup 6 0xfec03880a1074640ec0348dcf00365adc6e280531b9604140768dd71b7a0e140a59038ad6f0e8c283836ead6b01bc88056b3846e3722b58c3332051473619891ccad5f03ac6eb56ad81ba36f2b55c4011bb95aa61868dcaad4f027c03056a581fe372ab51c3972cd15a866eb81051b955a7e1ef944cad3b31046e9569b859a051ab4cc0ed1b955a5e11a8dc8ad2b13c4191840b06d146b68d6958ead27086462e44fb89fe13ea97ec39525f9424617b909128855a46b488da307023f82b48c37906fa36ca9aad35517012ac65588aaf05c62bf2558c2dd05b62a7254fcab105ba0b6c54f568faaa2268c17189b299732ab41718afa98d332e421b8c6899a7168c669568d8296110c06b568b814a1852b44c06f0c295a1e09c9682ad0b01341ac568380860332b19c0470b4658cab40c04b019958ce1969632acf75a042d0967aad03168c2d08457183659fe0cd897aacfb115c5cd567b88ae2a12b3cc5a10542346ab3bd0df237659d60088362ace73bd479581cf1b2159c623185d4acdf0b6c16e8a9aaa4f0b74a93566d91ee4fac49f514b8b62452a8c9c0ad0c6a18c431b90e1036a19946249193023159ae1c083791b4959a60208068accf1fac1a941b386ae00840d956658b3a11da838d00920e2401a914d229192140962ac9024a92b093ca4a56638b4659862ab9052acbf1b1c1b2565d8d9a57fa8c7c555231d596e010801f04c159662aa84e2aaeb12dcaba5657803e10acb2ac12308ed594e9a08894a8035004924518987f20fd419f83c323115946165965103d251aab28c0230242516ab27c01f03da097c68082c502420f52a9cc1ed0596021411654db85b6536ca9c5591ab2254e2b21c5a32c8531de2d18ced18ee33c2b26c2430a8d592e04f90bc8ef31bf434ac7790d29592604f8cf8ac8f08cc2875645814a03520e1c173039e070a900c5ad24014ff64808a81032e265a474c8e927fa2812b21c219035959062bd8264ac7f0c6c150563d8b461684295563b823e4eaa4ffc9ff2b5558e61f1841cac6f05ac24f50b7a16e132ab1ac14f1a251af636186bcac670f941ac563187d643bab17c63300ed58b60ab953eac57027c390517f8b5a45fab14c5bf052d0ac612781db056152f6a5e8714ac4f154cb12c4bf0a8d588e0cd917aa92316dca48511f895e157c88f5621a2c2548ab0fc0b125d5587616c82f6a96352c4aad561b83d20b12b0cc19b2829585e2ab84e4a92f525c269561587a24cc2ac6c1bd2b19584e6c18f19039e3ba2b08c3fd08023de2b07c5f5028558360108019059a51aab05c17b21d549a619283c724d20d0a4dec03b010d262e4de898b03362372b04d24b08b65002b03c2e304aa0aaa9e1c5e327864152b02c5ad0b8d13ae2aa84eaa4770f8c91d56038ac616bc8325601879a0cf2558caff05c62ac2306c40b0c1957fe0a680a10c8d41fe80382d920fd48a693c9228abfb006c03455fb86f60c8c0bb840b0d0957e64c08909034223c2afbc193032e2a2a8ecd1d90ae926b6afb8a25032626b2afbc19b032e2622684c099193234240b255f58056017aaf9cd6307063bfaaf8c0ad01a557be056811483e315ac0f88546abdb0b440a1508b88b216ac2e2908b288557ae27081b2abd3170c2954e5b829a396aaf3c27101ad57968628b3cabc7009c02f42ad84aa0ab2143c28704fe0c52af0c06f00da3782aefd093094557760188076abb700fc0d881ab2bb3155c27155d785a6154c9c755d5876a1082ae9c603094557460508160ab9f12dc28c84e4ab9b0ccc1ba527ba4f64d02acfd1ed08ee513427352f18a9e567a95fd2bf25e1572e1e88476ab930b2423b832d05da516a0d9c04d0365571e0e481aaab8b17b427251ed8b3211dc19d83d68de347b42ff447b88f6045486686f0ab87177c2a88762ab8315849b491f8a43f15bc90f84caab7f1c143a555bda68244443e755bb8532059c18a42e988c254120bcc2a502f20ba4340536ba6d614caadcc3e3083d56de0f981e5030d56d62ac8248ab671a1c36b55678052029c04e81152ace017aad8c18306ea521c0108281039956be0ac84412a7d49b6204926cab5b0ff4221926cab57100c1948362ab530e448b455a7814e052408a55a5871234e2ad1c0b725d532f60ac8cbca1b7326486d81b8ab430ecc243841aab3f12e42a35591ab221acaacecf2704e23e42817c1cf205d566e0cd9280a17702740dc80292175566625f9150889b047c2ce82c088530294214844cab2f3e542788f8cab2b047cac9c2cd05815646352958f849e0ab2ac6c25504e5112e212844aab170df47f155898d4a0aaa8ecd1d90b8d561e9c694f920c55616127861aab07359c2788d8aa05f00ac8f3902eab03095416c8272a2770b2c89d557fa2a207b4a0151518aa645423ddc5af0f75558e0409098a647181c99153458ab24d12969c2cb25a548d62a892348f33180c3cc51bd813246f2979c5572ac54a8e2de8603053a485230ac0510c2946ee02892a28d0b13c434292f2a16b052ca9f4721870e00b402f4003a3760e0482687210022000c85a557d8aba15baabdc04b06a955e60f282c2a2ff45fc2e35495a92a54e2abbc5472aeb08e428b557385b65112ab8d2bd1b6d1a5e12782db0d2d55be2c78591018155b627584e509760d52ab5c2db145d55a62cd858d0521559e8668626a9bb) (q (ReplayFast.packedGroup 6 0x101c2988325078e1b5436b86710d0e4b5c17181e0801f19ac6ed8dd10e5a5acc6ee80d9001e1074342840b09fa35341188dc7197a0f841f48dd31b9e14c41be83c723920d92342c3290646374c6de8dce801f0e9c6e7832309fa35341d38dcf005a0ddc20583650d9a18bc007464f883a193c21040d9ad2a376c3968dd109fa353485c8dd31b7a373c1be8dd11bb61cb485c8dd31b7a373c19196b31bba102c33584fd1a9a013c1b286850d8e08d46288dcd1b8208c404e80d89b7b0e9c96e4c519ba21cb4b598ddd0816376c33584fd1a9a314c62881cf046a09246e18dcb1b9a086c10b849908420ec41d380e91bae373c6de8443064609c40ab92e4a173374439696b31bba102c33584fd1a9a0ca487e809d1b8246bc1b286c52216092411881f91b8e05dca9e468588161a140bb90b8a35f13f46a683770706108424a8dd6a1fb01c4b598ddd1ba2102c27e8d4d009e08d41248dcb046207e4b678dc70c8a313e2988177189d42e61188dc69bb308d4b67472d9ba237541fe84fd1a9a5b0c027800b046637141188dc7046e372c11a8ddd1b9a5b3cb5a86710e5a09b46dfc2712d59335633892d6997b314c62883091b9519ae1198dc509da376c33582371bba13c46e88cbd235e33546ea9153206642641244cd58462376c11b8ddd046637142788dd109da32f48d78dd309fa35346e38cd50a62101c016838724d213242924cbd9bb608dc6ee839b072a373c1188dc709da57346ea84012d8613f46a68dd3064a14c41e396c70da919ae1198dc509da376c27e8d4d046e377411a823109e2374469e8dcf005a19ac29291af1a0232f46ea91530aaa0fda65ec4fd1a9a0e1c5db466b9bb613f46a6837707363754b6184012da2003eafd800e8c5b073c0b9802b2d4e0694335862c9913070c01590b889fb13f46ed4c7d8462372223ec3fd02960dfc221847d001a59da27ec4fd1b9111f61bf847c8e430e8c283837289fb08dc6ee8dcb09fa40ecaf38dd5074654aa27ed03b1b9e5a646de81051bae13f422195fd1ba113f6af38dd51bae0e14b528dc108025b0cb4c8dbd029657f46e88323237511f60a5844323750f2e1fe837918f9046625c84e881b3371c0a696b481270cac97e400fad523702005c0931ba2002c20590fc801704640078dc50126374427e8dbd01b20f2c6ee84f100165a5a06cc119001e37140498dd109fa36f4051808d1b925aac11b823101b237746e3865309e25b321e5c119001e371427e8dbd0146090c11e8dcd1b8e055c1388c888233003c6e287211bb2024c6e884fd1b7a110c6eb81192d8637546e484872d5608dc118847d1bba371c27892d7253a0f2a08cc0931ba213f46de84431bae1c846ec8119029618f46e04119ad2e13f46de800f1b8a09c43908dd9023236fc65e80711ba642fe2368484997b13f4b578dbc879704646df80931ba211b41e58dd28e431c846e480931ba25acc6ee84f10126374427e8dbd014608c411a8dc71b9a09c485f8cbc8233372408c82371bb904666e480931ba2003c6e284fd1b7a05440518231046a371c6e682a704e21cb408c866ead5f028c30a409389fa36f4049800f1b8a09c4b4b56ab89fa36f411a8dcd046609c46e24093803e024c1b64c9380be001600281c48e43003c6e24093ad563534049904d0c561c846e4808f19255aae1ce8dd51b92324cb50c2372d551c866ed839b072a1c846ea4093ad42024c6498dc8ad4313f46de80a301a1324e27e8dbd00a2007c1198235046237146e68dc702ae01bc64991012d8637541b6839b1bb542fe85f92d6992719c464992d689fb13f487ed6b31bb913f6b6a80b71b7e01b405d80b918a631446e482332dae5a84b4c8d4d1bb643f427e8dd0a1fb3714029840b22ea5b0c04e8dd51b8243f4b5756a1adae37241198dc500a602dc6df96d500da5ae48ba96991b96353404e96a0adaf02dc6df8dc9046a37341188dc7054e5b540518119a19a0462b6ac0b71b7e054cb4bd6971b995ae620584072d71503606c904f2b55501612c940528195b4e2009100ada3014c6e3806f0c4a1b446e596cf9b9a055c6de814d2d4303a46e0565f881613c41b2552b9b9e374419183fd00aa0ddcb6182371bba54ac6e08233046208d46e28dc71b9a13c40a6965f2d695a561198dc4aa5737441fe8dcf2d865a946a682332a563712af3c3b52bcd57ee04e805ea1fb13b41ae855d2d4a35346298c511b8a1444afd81cf1b96370c11a91df0436081c10b8dcd1b8e12640bb842101d20e9c6de8dcf04e2110c0e290fd2d2957ee2ae8dc509da372c8ef823103f2589c6e390fb2bf614c46e7969f1ba5579eb5095fd1ba25a946e08dc9046608d411b8dc51b9a37740a696991b7a110caf351bba3760d8aafed5fd06d95b3685892d68e431c846e756cb87423102b64c6e308295b1e3148720ad87027c05096c2800f017c0038364ad8b0de469056c39b825a946a656c18caa1b341b356bf87323102b5ec3b1233d5aee1fd8325078d4b9697280d6a23b0ca41b24cd586de0cac6e7400f84663722005c15700a209c40059101223a19c400781c4801700240058cd4838305d40e781c0a17342e403056b99ba657346e856b78022004c06990bf0381579e8498dcf00d25adc6e896951b921b2411a904d2bce3732b5bcdcb01fe37046ed801b2d6e40a46ea56b7ad3a) (ReplayFast.packedGroup 6 0x4232b8dc34b1a4d5c6628d92a0ae2f0b6c8b1571586960462b89c2a102155c4624d84a308f20574914516385f2458c861570fa1560892b86c0e9093d5c2e2b590c6a7974bcc9e55707ae16198a6edcddb047e368266bc04d19ad2c7eb838b1eae1743847ea570785b65c1ab84d0612d015c1e171886699c7025c6714a1785ba0b6c50b570585b20ab2b81c89105b62202148c59b05215c0612796ff83365272b7ec24f29395bee1208296adf30b6c93d56f589d204648f656dd8c4e017205cc0b901b95b16171907c9faf05247eb56918b5e5b72805d6c32015559e0a4956688fb028423e56578296035ab1bc3cd2cad577604c95dca73b16649ce43f389920fca268c4c909a14a462019290abe3181cb1b41d3853a074aadac5df2b69578e1fe96c483e3130c0f855d78bbe575aaf0c0972bc549b621f926ca6a3180c9a8558d827254aa693c54f1a4d557603595e0aa53404400f82352a754cee99d852aa97f0b34aae53538b764d4a9cec42b2a51455e2f49156a1bb11bc9ce46af8d5e54fa840c04921013f5e04c81609fab0544af84dab839a09b430a42fd85fa0c1c2fb4da988da0f726d0c58f21b936766ce969107060dfc1bd8da09b3b36ac6ce8389070a36a26cecfd5071636726d5cdab1fad4a2e9458fa0a7c7155420b834b07e148761da83af252547c62078574a017061c2ac93e6994313242914a9185c64dda546c5b72b192a0e32d8204877f0f0465083be949b147490e46eb8dd62a0a514c2d123e1218625b900b24e51ebe0e481888dd721844838a910dd62a342dd87af08f24f8c20794bf145244d48df8a4ca26b324489a874aa97f241c9518a90a7c7241c5488a7382d2118cae94a5b8536375a375c169120e2a443d7847924fe1d2437593e3081e574c229845f14e6420c52d53e38f5e4dce23c9602a183158c8324ff18ac6426c93f4a89a546037253ec60705a243046eb4a67882e0fc251dc61d0b8d267606194be920f1ebc23c92b505ae241c526937305b628ec12b88612b2a29f2483d0c30e72187c3d78479256a1ccc2ba915f0d161bf416b86071fe22184168872d048e29f42f0890714ce462c4ce8a89032e485c0eb8c9f04093fc60b588608f63158c35047af9fe2180c54885a70c0e29342e387390e76187c35c8575081e4f8c7f88607149a180c54885a72dea45bc7f88607149a180c54885a70b8e0b7c39c861f0aea50cc2b387af0f625bde0508caaadeb3fc43038a4d0c062a44b78c5a7210d5bbe2d385c72de61cea7f8cff114e551f62b1920e9fe35bc45268ff128fa2a44231849f02ba4282a3ecff128fa5bba9b7c46126dd5bce35c9418ade316c47f8816d093e114c2318a9128fa1712b77c5b114ce5bbc24d841714b611642e256ef88a61712b76c16909415bae2ac9180add3129ca484ff1881e12840b488609b5736ac7f854258a3a5092b73c51924355b96251909302115b8e0d09280adc315842b18c28adbf15541e6834907ed5b76257856909e95b6e0a7814d0e855b66166811f28e556fe253927f2b7e4b229b4c56126d24922b6bd2370a95483e907856e9ba7158c6e9512780de449ab6ac04b06ad5b4684486b322655b3e0fa818885271684302925085230a4411f8292a57f05dc95f56cd89ba149283cd07904e55b1e16e927aad8715449f341198a9e0462b5cc2550e4d5ace0d086fd21125904266520d894a15dc9068546ad5f35342cc95ca91cb066c4724c5398a6143ab56c11f0909000e1fe8002ad57052c0b052b7849e4adab54c4b91a9a155408c9235008a08440415307a60e2572b53c33506d933fe0a58cfead4b0074010946f231e0d5a888d11124915a863039250ad3b1584a5b51f1853247c2b4cc6c50c4e0d8c047805ead2f10141e256958286010c0a055e7809201140a2539f83b651828fac1ed2c9e4a5c9cf45358a6a47d415555b58aa64e6aacfc4e31a4e12eca27552b80860212a85c5170aba4212a4cd507155152062a5926704594a562a89294a88f00840fb823d25f5506e2638d4ca5fb158c9139314a5cb511c266529d8aa607b4165822ca49b1bf4844924d0999074e23285bd0bb5049e2e3812703a549a61698140a43f012401f810ca35f3c242988f02a33752642b85153847258a287ed4810ae11a1e3438e02a173105c1fc4ddd85920c626edc58f0b3a0a426ecc2410a8d375e30382d1233536aeb4883871b55148625f84b90a4137562ac841c9ba7129c90f41fd83fa1a3c1324dd18aae13a26e7c55d25e13736985959e84eb09d4220907c9b970cfc1e195629b93076cb034dc7ac4e37162ae85709b8703244034dc18906465a6dfc55303da152a6a6c3d11a6132f62a88559030d31f62ac950a98a7166c2c6828e98a30f94a0d472d85a20c6a343cf3703f63ba2342c0472a8519ae166807d2ab913f62a890c683c305ec8e641c186ee310206cc4870841003e247848080173724b4a800f1baa3724b508dc90cd631f46e3800f1baa5b0c27e8d4d009e036403791010ce24b5c136800b046a36fc6e640d99b9637646e4400f9b92376c00782331b8a03641188dc702ee0e6c21096b31bba454c33582492b6a07e40e0866f221654f4b4e41c1849213f46a68c5303824b5c6e1826d042e372c9c782a081b3376c00796b31bba08c46e391530cd605dc11a8cbd1b9a0f841f48dd31b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x36ae068823317e61c8406081d301e60a2c1208e911f0903465f9803f02f6434c0684cbf81423afa624d6c101a503460e980c101f24c3c14580cf17e61c840bd8ddb04da08fc11983b501e6397c01f80d1197e1274242846d1eaa08fc0678e570802333c03680ad189236ac32a80a10d9a3b0475f95ad1d79333e7538e5b1d3532fe2418faf1eea3e0423e8ec281a303e4067956901e609b41bb833d0046028c0588e57199e034424186551f9e1b3465f8ff3281a3ff265fcf6b1f012fce06080f90516033c72f817b2cba4c3c11f900294db1b349364281a09e5a320e9c0fb0181049e205836681830a2c0678e5f02f6453c987823f0182410c08290028183453c987826d047e08cc145837717e632fc0e984430816030469086c9209a10e406b81571c6103068a7803f02f606c4060851f197e074c1458bf314da090411c92f10466397c1bb80572dc2169c987826d02f608fc0c581ab1ea2102c0938151015a158c7bd40c1997e0a2c536817b229e090411c930f007e06c4978823f019e397c0c581b700ae03020e9c2331cbe074c71e8281073a3d9271ec7211ec9060e0529688824f08e40db81830ac6049c1dcc2cb057d074e65f8a6d02f6453c1208239261e00fc0d892f1047e0a2c0678e5f031606dc02b83b921c603067bf81d32006060caed8599230e030408990fe87732fcc1198e3d0503453c987803f02f608fc14580cf1cbe334c80183b903060a04a4385932bb538f639084391c6932fe5f982410466397c71e84391edd2fd629896ba97e729b40bd914f048208e4987803f03624bc411f82330516033c72f818b00ae2fcc7bf81d32006060caed8599230e03040898f85036e43fa5f9c17b229e4c3c01f81b1099209b4119828b1cbe0ddc390823f1ee63d840ab8e391ed2029401b832301a232fc3264a6d82f6453c1208239261e00fc0d892f1047e08cc14580cf1cbe062c14c8811062a400c080816d0e42147c2418ec717e63e1c2208a6d17ea45ec5904bf3a23a15845f94f6b9ed656b47ba4ec79f0a3d842fc8f809bf701bc03580711bf539a61918e689d233a44763514f82f600fc869965c9f9f3f3c88ec44308823dd27e7cf73088e3e027e4cfc9088e11047e34fc99f92110c7e750e9888643a2145ce5f02f60a2c8a7911d02f600fc98780db0362461caed514f851608cc73950ffadc2169c2b18127824e2504497914f1209400eab495da9cd3015420590fe851705ec801930f0466410c1da803f19a6062c0db81b10a3e136473480e701da0a2c1429733090a41747ab97372e73259422b897aae6f19ec6044e699cd208cc8218e5f1cde5cd670e84391cd539a611980e101f239a2801c03f200539ee21f8e7aae6717842cf972d885a5cb2b98c16924d15cb62158022acbb397c0bd911d807e06c425b95daa00705ec8694fef8ab242e27e6c14b01a1397e1d78e5e9eff05ec11f8239007e5cb40d54f7bae660342769c45712c93b3e7a984431cd13a561fe840107f63fba748c47d1ef1333e667905c9d1f110c7d04e8b88165b0406b4e5fa1263b3c72f8e95212603b47d84e5f84663b3c01f817b1cbe06c491680db1ce5397e1198ed306ee0e5c7678e8f1eb24c3c276823f07fa015407f80ed1cbe3a4474580712cba4472769c17b007e090411c81b1065a0d2cb9a4e8f9d1e03b47d34ecfae620eb41cb909306ee3dfc7bd8233047e4c3c1208ecf1da603fc7d34ecf89da3f348019737088638ecb168ecf01fe3e4ab9bced501fe3ed2801c3fd0caa1b347c1844306cd3f367278fff1f9a400c221962d08165b02b9ad2f107ad3dee13683ad072e0ddc0bd803f046608e411f824103620d1c1a592f1245a0f5c0518f7b1eed5a260ab96889ef73dec06a80d10886055c7e84f7b8caa1b347c184432b563deab99c4432d813dfe8498397075a08cc7bf8f76ae635cc41d68397212608cc07080f91ce63e9c7bfcf7f08fa3e0ab98c0f301f23b32b97c03f03615cb60bd803f059651ac0d8801f0976155c9e58068ae37147cb8d511fa4860252754c5a9223d3a7602281b083bf05dc0ef46af888e1aba72ec553098e07ac2a34e5b88fa3aa272bce5702a2052c0ab8e9c9caf395c0a481531cb9395e72d8e56a99b10b406050e9abc643a4822536f88823f52807c2c9057d4026804900f27193fae7f58f430a623f7a988c14f02b2397a905d20b05e54b968278fd4a39317b4a664df980de01ac6fc5161a5224724ad54e85a2c2075a3b3c1ed25e11d060cb92e48e4b1d049a046f1887e1104742452fa022007c82344b587ea4bd41f844b381021564a27419985a622ec2d882d311860b4c37888a7059e226445988630596221c12787670ed21c94252972f11ae12cc25a883122661acc35b90890d4a187c0cc913f0ae215d406284010a5e104c864913102a60aaa392c2d311760b3c44c842510c60b2c443824f0c361ac489946f185a622cc45d842510c60b2c443824f1196230c2d886f111a20d2c9bc972d27c65aa446a872507864c4446b46f18bde0b3c16988bb0596221c45985b1084a218c127889926de11e416d86f1094a12a446b972f83ce3532b96c2d311664de446a834b095e235cb5488c2ae57066c95b572987a213f2b93d6a70a2d5c960899590ae4707ac2638188ae434c2c1a58528ae3f41e417c507b85b241ecb82571d8b5a) (ReplayFast.packedGroup 6 0x5cb423852a18bc248221c8d47707220e9495085ed28ee5d4c2514391a54217b4a3b84a3072221829e5c55727955d4e87b8860850b09e4142810caea30c2c2504dd984723762a04c5ef2811546e064951aae9f0e5c0069272ae9b115c5b053a9a75208aaa42c59b290a1392ba5cc9d021945568aa8f84835f008400d81aeada354844b6410b8216333c087568ba80e23fab3bc047028d454e12b82eb275620449ba9152ab174ac463c4c8d991a0a3a8b7c15d22dd55fe1138e9d045545568aa9276a99b0d141f84ddd85d63772629c5bf046a08dc629548fada244f2a01c29914f94f8616d92ee8a2707242894bed823a53325c7c2d71f092e2e165957e920f241c5f68b8f0c462e2c801818709a24f26229932e9717241c5f68b8f0c462e2c801c853283a20ea5c5d3c917160f44b0a900308992e2e5c58b8ca7932954a0e89d8971705ac1648b8b023e4f16b4a80872bd94cbe0b586070b4e128c88ac40f23b1241e48390c30e72188c88a942f1149445639c861f222a228c0f68dc6a22b1ce430f87fea01307b41649008a1db093488a4907a1861ccc37e8bed0c462e3c48390ed171a4f845d650ed8c462e3c5f6890722362e340f693fd03165054b454907a86a43b4483961912a543b6164855303da5a84804c58921d92fb655f862321861ccc8448a5717da523c4ee4beda186228439c861f20122fb45d9500983da40245d8911b8ad65662804c731201a49fc23c932f17452e3e9e28b8f2dde22225c7cb8f278a188c80496ef168d402608f82cd0b5a430c399870f201228fca0e89c527920b5c22682c3078607640f6911b169d4f268618731201a1a849a087150aba2d34acc8b4ea0131cc4806811f059a324423c93c8971f4f143118b4b05ba2e3c5d18b9b08ae40243a1856108f258545d953c5957e188c9e289a5283a286a9e2c5a7147615742b185611582566456153bf87a61512909c2d3161702040a14a918186044c934472d8c0e05ac39646238c462c4456282e30b662ed45d4974d0d565d2a311c623161659dc5484b0b8c46227a55dc6072425188e585862328062aec12a93bf08ae169c21b908d14a54efe17185a7231a1d0c399873108f21a9434e908f2c0e044c0ec847308465ae425384a92b16588c9df90fb2789562e52896af0dd52aee585940304aa169c55d8437211a2952a01c6231616286cb11890e8c472c2c55f8a5705c64534311958b0186044c168916696172c345498a2f0b660934a0e908d136a21ec0618b0b28062c12ba6c74d0bfa4d0438a855d17722eecb948b94ae970b8c2d9908f2c0e044c0ec8b952d5e2e845dd84250e2a12a4b5c8746952321ec43482e3212e15748c68731201a169c548871511462294b94889aab871cec5d2c6b922652c263a3871495772aec58482e304aa16b42e287330d4a0aac0ec8731201a47f42ae8b8b25fe1c545d28ba7097e474253ec16b14f9549ea9395c3154933fe0158cfeab87549c1718af283ef570c8634185830a07daba4d375052d5d1e0ed86eaae8b1bec37b94b6ae87064c0cb8a56ae8308d418c573f849e527ab8ed71d11f15cf609595ecae7747c49495737a40a5b0606196c0ae4f068495b571d83422382b60d3b9100d4ff616993fcab172c345da8b4b2b162afab5dd65b2d4d5a2e52e93d514b15a262cc859d2e4d59de4538457113959ae3878706a7c3492419f93e0acbb0f3cb6a5641add65b0c1f955c39882145aacec18b23f1562e16c85ad210d55de25f9576aad30b44ae1540f83b2151aa06c5592735500e0b48806a7fb1564040822ca7c310849494e8b85963a2a9abc1ed280636fa226c2cd089a537a998c59d29bd0aee92f82bb2b95497e2a883d10486152215bc54f24be12e463696a91a9a0d440fa82b72e654abe29484e4a54f503c5da51bba6624eb429e932ea29f115c52950fda1fa0bea884c55124a1373e0ec8dcea0470f442a8919708ea408c2168122a1ff154c2fb50e7a65e46540f4972ca1a712bc9ab5043849a030c846500388f24d7a7fec55d28653fce7d18f2709e23eda7e7c60705a244227e4c1bd25ed05962a9854682c7059404681629f0f157c2b84f85859a4aba7bfc3fd06c53dee0a091e9027d3dbe2d48f6e9eeb1bf48449641263d3dbe2af8a3a9d133f247444f6b849a5c7277bc2d3010215641174eef85a6155c9c74ec7888e39ba761c08d00bd39feace8e7e9d7b3af47774ebf8b5a28ea75ec4f11ded3a9e94a8599232d3a1e7e48e869d3707d482a4e9180964f82745c1ed234e0b0c2cd824322a139a685193f32345397e72f8db52b163fd272fd2a72cd636b272dcedf0ba63b9a72bcc41233938f61a596589c6317542c684e69bff12f40bd84e493e3115c4f84ccf807a01a2474c8e927f932fe6ff809b1ea92fce200840d080e3ff2390c35706aa1554950400d807e003403446bdaab211545b4428b86f239a20e9c14b2d15034619183cb0d7a0d0a060c4431d15003611c8bf3007e05ec8698bf30e420a2c0688159076a030407c81d301e6397c1bb817b007e08cc987826d1c623d541ff8cbf088e003406b80a10caa3b045368ebc997f32fc1ff81591bb6333a718ce31026a04cc0d581b10aae08aa006d677001a46ea718c0b10e7a008a6f3c06b00e2379a6edc06d21cd36ae234833881a32fcc1da80c101f203446d582411f65)) (q (ReplayFast.packedGroup 6 0x127abdfc5470a9213141ea56dd8cd25b72970c33125c10cf6b96833ca77f142c9df8022af7b15bcb37c40f1565407680e83f09643115c590431d829202b408a831d03bd32e6b378cb8af77076408996aeaf730d2401157b78ac622babdac4790aba3a9a963c8af11164b1c435434581020d147f757b3897e474411c850eaf3b5e7444557b1874e128abd6d7ad2f5f0b8c16e8af4af5b2a5416d8aa694cf0d142a883cf14cd5eae08f842b07a611dabd4cbd30ad22f523d6c4a709e61eb426657978ac25e5aa83c4c5288e5e42a4cd49905c6541c57b57a783e65e4219ec3d306795e9619996d6af47116ca7f52378aa248dc69857a186822f72bcfc6030bb15e7616e886a98db177c636579b8bc217dabccc5030a8d5e5e2b18c1caf2b0f4cb2a57938b5e51f2bc8c3cf1a615e3e262854ca5674acc7f3578d8a562a82ab8ce7d1f1e09c479252b3a5660d5a7f6cfed2ae15e2e93296d6af130e1c1c08f649fcf3f9cbc48389070a36d2bc4cda507163f8a7ffc01f06ad3f9e7f38fff070e36da306c1cf0c194b0e96092c2af0b08e412092f0aa5f5e146b352c5a58a54babc3c01b06e14b0e7d192c31b1d5e1679083811e495e0e620850123395d6e2858546a5073c5c9418ee69bdb025c04e8dec836713840d956b99db237dc0fd8f0aa57b3d4c7a8837d1ae930069bf8c0108aa2eea959c32b0e1948ce91991f89b7700a4013800a9b4f35e41bc8d7a9b3f35b46d385311b3d36c66d88d730a6236ea7f6d2bd25653d167fc8fed0a623d1294ccc39185e0de4618528b8ac2483a943d28b250e4a646c652c1a58236341bf8d8aa5830e0c960567d9b223ec41c08fa6aa5f54bc7cd5287a50e0de46c4552f9b1e0df47d150b78682109485b54418cee075a869d741063d2ef68698bbca7af115c5b14ab38dfa1c3c9249441294d274698095148f7f047401147bd8b564f5a137c26f286a169c3de87bf1566430c39c873b0c3e1ae42b8857505f6159c4e8529f8ac24a7c8f05393882e4e4a821c14d1a2527460509087029a32aa137c5ad0b8e1cec35c941904de1bac12685ad0b8e1ccc844904313a2510c4a154e3a1162d3aa6bc2e32681410eb779042a9431ae4b0e53ebaf0220ba821d04304de225a821c26f0b5a410c2e387330e76422435c93eb2e6e1baa9f5c26f27d6410c2d685c70e664224bc197310d4a044cb828b1b023e2f329f5c26f17a9410e13785ad16f205a49f59043100d4fae1378b5ca7a744946b352ab83164802954c18b2ef5113e25491db089e47e294fd75b0add47a601390f2a29f116c8a751058aaa11849bc834b27c6105c85c95cd220a0eea5b0c5c30a5109bea71826e8e4f40349e344f788b659f2137c72704de16b42e387390e0a13dc5b0937911154076ae683ba8e4f09bc44985ad0b8e1ccc8ed843b2552214227bc81f29262252137c26f09ee1c9c5b0d55923dd1c9e2d685c316c2171c06187330e724224382920514824de447b9493149513de137816909ee170c5b085ad2ab2171439986fd0e4e201c8f4472796b2492c5a144f7818616b42e38733211213dc90294a11492115c21284a909a2407439344f78b5a422438792051492290c520845709ed47a684493ea96c305a423097132346050409f85ef17ca47a45a4c01701b913ae2aa929f09d509beba685ad0b861714399908929ae4f4c233826f139a291ca10893c84df2d842d685c516922d5c39886e90e721c142e182d3010209bc5bb84b7268a4aac0a291a300d254ba955c0c32556291a9e9d4d70b5a5d342e2873116c210945ab937916ee12bc9e98a46a9af16b4ba685c50e661c3c37e8b6116ea1094254924923f22d5cb5c833f03162beca6b84d0af074ffc3755043a0861baaa50ca43139252845b1501d849a4072a9ac555069254d2bc0c19b27615dfe1db839f075635d47a9964b1ea15df62709292aef73bdc11893fcaeaf06f45255401a526550c63e53eba7d624fc4e7942114914fae8fc92a5a7d659b40cb898ca03b0954516426f884a16b413744f7a03a12a4a00844f83160cfca6b426f895e4a941af84f704de113a23dc09708f5314e1198c52ace317846364003813a000a8c7cde7231d41be303906ea6af0b2c9ab552d803e54b26f3c4bb2ead0a0e0368de681730a0c05c466d8cda005c86285e90bc6178401d803d2a1d09d62d88274ab4b180cb38519382a6464a23dc0332b4905560aa847aab3f1554acf56a580325a92644c1cf191154e62a99538aa3b153ca8e53878aa64e1a869c5b521a5535e9fe94d72ac55de62aa84e4aeef163cb44544f803601fc025944eaeeb0b747c944318952476c218861aa6970b6c9a5577393f6301c0ed8b24aedf1584912560188c205a4bb754f982d6559405895ec898353e438a436b89820dac1a2842b2c015dc62f685ef044d5dbeb8981112346019c7bd576d8432021a8b2c4610c0e4592bb5c60702da2f92bb4c45717f95d9e0b68110aecb0444057810e95a7115c56957638596007c00b81e528d54f7e166945327bd4ea69d48226aec3275cbafc1931291241e2e18906ab1356243a3575d8b4e17f2badc479081e541218cc11300e657b207bc0f701fa0c62bacc2d324115d5e1a49658aeab0a641475273808a01240a35257896e49cc195943a8a6f076c15892570a6d2fb606d80c917d940863039020aea7) (q (ReplayFast.packedGroup 6 0x145a3d7c2590f5d06162df8239047a5a240c24cff847239a4b144bbd97aa2e345de8bd2957705aca7c973c95070a6455d42878972153caa58286892f3b4c59089f114c20c3e0c9917a850f04642e18209092e33fc541830f26160ebc2298ed302ce0a64087828724e90c3e08c930b061e14a267fce7f261633fc2a78119075e0eac24b85df0b460c244ad82332a2539fe24b8bc71506046467f930b075e0eac24b82091dda39fc4ad4eed869e48b4b9694e49cff071c9414cff82324c2c10485c3258e0c3e187854f0b7e15aca99836d2aed2a0e45584979506170c24b84530a9e177c2d1902102324c2cb508cff0a365c24187979500825d9a67fc5c30a520e9c8b24acf8a9e177c97144979506153c2ef85a30c0e04649858497075626bc1858f56892f153c2ef85a320422b3c16484970232208c541860709724c2c10485c30a525e542df80412f8655dc2819275083a5d4423c950a959f153c2ef85a320692a0e14c8208935f0eacbd844978a9e046425c978a861f14a42b5926485fb50d44d7420985fa0824a1a8ace84130bf456482fd158e153c2ef82090b46408424b938703b2046418782fd15062434485938511e52a0e9de849784120bf42e18a8312210bf624b82fd12b51a8e0f39386892f125c17e85ad11f610dc889462d91ee44cc47a44978b461a8c2ab84970c5a09bcaa090530b2602546e89617207604a417f8c78892f1a8c2ab85a304120b4c17e97d3254209bc9c3930b02324a5c0ec8e7f049a0bcc2e182a12076545c7768f911b0e47cc24b8cff1d9139fe47b907111e91a8e31686a3152350d45e646a38b5a1714316820904de0b440b591572eca1ccca1e86a52112481406181410226423c17e89248c5b153c10485a30bbe408431685ad0b8a1cec35c941916a918b62a782090b4616b42e2873302320c3c35282fd124a47f4188cdcf2c0d0c3e2ef9021059a047cbd58e912416516a17ec2090b46480c2ab82fd061e09bcaa0831120422f1a188c593012a3744b0b903b02521a8c63c430f85fa0824901855705a612e408c81e729010bf6316820924064ef417e826f0b860c3c0b385ad0b8e1ccc3529113018649a4089908f16290c3e2ab82d3023e59849cc946f1d225cb4ae442fda406082416992a1277a18b42e1978505fa182494b8119261616b416992a10b8e1ccc352903b06222c848a68a91211d0bf608c820924064c2cbc285ad05a64a842e393bd0e6642242ab862d0b46170c304903b06220bf49ff926885fb40ec2f097e123464a0c18782fd1cfd0c46189831124e94ef62f085570b46170c82993bd04dd480e31685ad24065b74a1a89eaaecb061c0b582d1023e48f691e960eadbb170c1048a830c5a16b42e38733211250844f24a838a9e177c2d190211505598608f91ed1ba20d3c1a382ed2ca118b6316943da86a1baa8abc16b0b4640842c984e923d6455a316c62d0b864ef615084b926165e1408c854f2076552c93a4a8385425e1408c97d104925fa2316c5df0a9e08242d1902114c1082643588ab0b5a171c399908910aa093410485a3104622a4a2185e12cc220f227fca830d3113ee11d943c841309bc98597850b860a8408c862d069212e427f93450696153c2d184fb25825f8c17984532ab25e8c8b1820902ba40ecbe59765004513ee2ef83d1252a35340f580232e5a11dc05e973309f61702104c11906964c2c296852909da5b741048f4ea5830b2c0f694808c5b18b4137811909fe54e417981f9261613242e182a12f0a4ef41ca83a7075e2c7c96053bd8b860a8422997cf2e122ebcaac9163256a057423c93bd02215b7678e81f920763ce4aaf90fa8c5b22a42e1826f09fe18b408c953905e607e4264970905425e14bce97950082011c7768f1d1c7e00d40b9955f1b0e38140d280972db95e56830946f06aa5cb4bca5539aa72011c94e462d83f24c2c08c84c906ee0eac1d383af05425e147798f271f5a18b46c752c796c24c2a27fc26f02324c2c25c85c3258e0a8412497eb2fda0d241a8929509fe5f641798b1f1e9d5f6625c85a328a65f64b9957ed84de046498592c70a365e1412485c305425fa441157eba58e09bc98582492f0a170c150851b0232209cbf4d66924e95f8ebf185caafb30974bec57e783264802963c26f0a9e12e496397e50b4e171cbf1c73b0d725f8a963c5a70b8e1cc480692c6afcb0f44b6b57e3911e506443657e18756119abefc1eb270d4efe03d856b277d5d26ba4926ea583361c78e8f8f1dda4b0431657a3af46549abeec5f7028e05a430457db8ffe257a56bd30b2d9e2b5abecd7852d9d5f5e2e5873b0d7250d45ae913316355f562e587390c3e46dc2d3873b0d7228ec899943526c546de8db85709bb312e4985854f07560ebc1248dd925055f4e303979aafa34c2c08c83af049249d2aafd55f1dd94996932919caf9f526422c9526af9b50d445852e18aaa4b82be5c1eb29015f268c39732a21b44340ef55df81fe577abe3c20d0e5907de25f81f6ae8b5d148fc57c5869213aabb6c0452ed918862d682550c415f0ebc1852aaf43146cbc1566ba46259aca495721ae42046256bd22d0a5116de2db8ad70b6a2bba2dbc5b70b722ffa357c1590d5d5e2606e8108aa63231c2af88c89b4f54c4bc48da6a5c34b8427452a7af424a9a19ec33d00455f062f784a10762) (ReplayFast.packedGroup 6 0x2b5c433883503da430ca0a8c7b0e76062c35c93c490f34fa441985ad0b8e1cec35c8ad704de2c7ca0c85ad0b8e1cc4806887927ce594a9f4d0c30e761ae49f48833163e0bda9f4c83310cd4f9e25f92c6a7a3506442853c5a53a444c03f9452a77b01fc1ab53ada71a5ed4648537f83ea51aa9abc55125c70f44b8552a1ac32209a804c5df0ab240248294833a186528c41988750dd6430c399908927d53bb62ae959885770f446df93570b320aea419c83321861ccc844886f10b65e04414483395ae177c2a8883320a6161430382cf20364cbc8618733211221b442c9781104d20ce56b8833097e3bb456b92a1258e4b8a776c5512d42161c776932fa52a465c97fc55d2a194b8e41b941d109d4b1e86187330d4a47f4b03855d03b24742419cad710661544b5085852fca3bb6776885890674a8426492c7283a20ca963c85f25fe213a950c835283a2132419c8351066211490050ed8b5a43b44f3524d881e570213ad00d0d3a09d28f0c257222546de2b284f48dcf07643735113a7a244ea838c5632dd140d693f843f25913bb6a0e8840856f178415b4ddd898e5b3a6edc54f24711ebe26187ae9bb31314bd34c7b898a5e4215bc5a3056d30062a9948097b70ebcba74b2182a2376a35ec3770d79125e24b895a9597066c90049e797b621524d7c24d049e242a471c8e3135e2c8477689af13cd238e4718c01177a26bc59089e721861ccc37e816718f6066c92680c324ee37724f3c1c717a126be86187330dfa2c844d789e7159637624f3c1c713ce2b2e4718acb180126be4d788e318022ef486187330dfa2c8463d819b23f2134c9f48461265d26be0e388e318022f240b58607135e047cb07821f05da1cb2776cb152c46256a6eecbcd26ce25626eccc7b2c46066c8fc8b1a98f750d44b04bdb838e2f6c4564c0198022f6c5904c01838e22b25edd61910452f2e17597c710212ef612392d296c30a646ee4b2194c2238c42a94350dd62b2e1238553059e1cb411d822693cf50d45ed48e39596279c0e38b61283a238ca0e8b2096c326441368b6121861ccc37e8197262a485c39c915f0d1610d4a1981ff261219ec0eb85670e5e31ec96b4ad795ae208a531c5790e364224a2149e79596071c4f388ad21861ccc844895d179258ec58b952114c52b2e0e38b61038e125c56581c716c32574471941d11f52b2e0e390c30e661bf45b08acb283a485ca4685a7222a4592565d0c30e6642245654b6193ce2c86b0c899095af586442a4acb94c6508456549af823e4eb410484790b124ad416b9592892f2f44b0c8a60869f08fcb09428789ee52b4a0e914e84130b44bcd41c7892e071c25b83911ba2155cb8c8287041226bc56b82d320e255644f5834f26fd2b5e2df916d008e3bb41aa8227065608dc0e5c1cb0a2d27ae22b9502937f0b4c9504497838e12dc1c88dd10aae5c6410485bf0b46178c12b82cb1a96011c0f2822c8723071c56b89eb135e08244df85bf0722061c24b4ad793d626bc2e19435180127ae0e389eb135e082414389bf0b7e0e440c397d68723146c0b4839093d7071c4d78209050e26fc25b89eb09d217b45b0905f2226172c39c861f16422b5c5ae4b61a3de2f324f5c1c7135e0a1c10489bf0b7e2a4482f9113152227ac590d1ef27c22c6a4f5c5cb0e72187c5ae89eb0bde2b5ea2e856108f215bc20796ec93d705a4a3790610b462d84be487bd049611e4a2e86eb13d6250ca718b66937f5f344d7c1c70a9e5c6498582092f06153c2df8ffd2aed1ef6aa19752838f499414387bd05a6170c0e3860920691ef60e389af02321ef24d7c1c724ca0a1c4d78187137e5e5c350974d05b62c824dfcbd516ae4d2c58a49af838e0a1c4d785a70b8e1cec35c89bf2e9a44cc59049bf8b86071c143854f0c1249942d193e6935f26bc14381c71bb2256a4d7d2c7038e170c5d785cb0e721c145de47bd97aa3dbc5e9434f8ac2539a0e3c1c7135e114c3de9265041205a42d385c70e721cc430f900d15ae11e4a82849f081e17b41a784e90b3212ec1eb8471179615bc2fc9340869f54140b4834f137e0ea4a8d918695af169c2e38731201a49fc8f09768937f05a4a82849f074e57124d7c287038e5f540e389ae8f7b0a1c2d385c70e62403439c861f038e26fc56b91b7277a53ac2b18b5316ba1ef45a14b61819659da56bc1c70b4e171c39c861f137e26be932820904ae0b3482f89ae937f4b8c2b849af8b961cc480687330e1e2f2c8b98bcc838f49940b484b902324c2c2a782090b4e2b5c2e384530e661ce439890890c3e40340e392c7074e0ebc4d78347069e0ba4a8d85ef00465f7c23c938124fe15745e58a650a8a11b4a3980c304d645344928193137d071e22985c324ca0464985820916c20ebc1a3834f2a36071c0114b61a9ca1ffc5e541c78972046412b81c695af0a1c93281190b8608240b4930b0b961ce430f8ad72fbe4f145b04ad782324c2c2948dd92fb5071e0e38ad6a9cb5eacabd9276a78b0eac1d7951b24594ef658c93e116b54dd62129584a5c7116c5db5265af6e50ca905c1c9052d40d69508bc6850f082481a9403050e50d45ea428d90224eac11c828ca4070a640b3951ea3e70bbc514515782d60b449e25113a3de2f52838d1ef11610a369ba828ca06b0a1cbe64eed8b7e0d541958e7f847208f428b4e698486)))) (q (q (ReplayFast.packedGroup 6 0x31eca5bc24328d550ae29689b128561d1c2f08ad1296e2a8c1f982cd15da168c2aa9037298654d499f9452a96f1c3c352824f03b65404a5b8ab515da0b44b5dc607231550ae23c942b0bf553f6b5d836ca047178416886072646408c207841715e22b148c58aed26d30d049b445379546536429b874729f914de12794ed0d4a1c3caa795010226076423984752d5e161c2c785990b3a0f0c57894a70a6e2bb44d8934527fa069cbe454fda85653f2a6cc55d0ac2158c578972915dd326eb3a94d9193559d61fd872ea23b01bc3684f818c961b0c22384092cea4b6a75bc02d00be58ac04e8eb69d133e04738d11d1ce210fc73646f18de23a22bc5c1e704595e0e10d8248aed308e411982249fff005c7ff5767a4ba0f52bb2c235077104960928728aea716f4bcf5751809e01546c5574f812e58bc337574d9e421024794573d8a462a82b85c23b046a08aa2ebc5190bad0cf6bd2833caddb07a43d756e985ae02526e1cde71b865a22b6ec2d30ab20204aa656cf8aae45b2b45c239047e0afab44d2f3004606a48c7431585de0c52b3cc557097a069c27456778bc25032b37c47920c959861e8951cacbb155425c97e4ab1356242fe56558bbe153c810561587a25952ae2d18d0e661c3c35295c4ab931574aa09796ab8b51742b084790a6d55de2ae954189724a52a99c4bf04725e62a8fc5552a99546e1a483512a31545e2a983d32dad54362918ee8a9f30924a7c550383362612a7cc52b1dd10a36175828c89f715441e884fb0a914dae0cd8197131d49365e38a77180e1564040819b249a46226e5d3691b964daaa74c2311ded539649e92fd16ed23b6476899aa6b715749ad54cd8dd6066ca6654e3899223a2a03d68b280e065c4ca54cd8dd6068447743198d321a4c32d9117040a0c64ac7431f8bda17d418f5197869a01f491a44c5aa0e0b442a883d100fa48dc91a83f50b32131481e9196a223158488885fc879f0f3cab14c7d82d2020463e950508da050aa39c2d102ce150a9f4c25722754f46620916907ed4d6eb9486eaa693115c22d8948a54b132495252c78ad64742923c5610dd543fe2ef90fe9fdf01fc1a68feea43b4c4c95d50f3874e0fda875c2312b7542162b097bca06b1c1c3a390348c3305a430c5017879e53326eec2cd202d31862859294898b0d5cb6a94c48933422435293e6850f0bf413785511066177c2e184c9098a0a1c169808115a6318420b852b2cf21264403814324e602c4285954b21d531865698c7d07a21544533808105a605a498981b1028639740bf812b048644ea533c07d26910a1e17e84c5050e105c90e4287898a0bf41378c610992377453382869bbb20cc17e826f098a31842298169094617bc2a184c9035a4214622937f28a6008c11f8ddca10b170c17e82a10492115c17994991e9d318617e826f1066491c16984c518c22b4c2e184c902d2150c15081b1258e397420b905d0aba420623c908498c320cc923808105a6131417e826f0aa2177c2e184c902d211848408c6121e6346c24952c78b8613242958fb4a5674494959524785fa491c12485c305423d5a923c2fd098a118490ec4c90b8614ac12482a11eb147a60f593fca1e715441fa83f92cba051a705c11b20a92b4e0f393fc898b20cc26282fd1c162b4c8f485c69c1720cc26280810b860bf4150826f099231847da90f307a248d463e83a508cd318604081f90a5631841bb921d1c1543ce41984c515b229dc954928e898b1314879947295a716b456951e98e761ae439990892e9a4e9cb9b8ad2a1e70bf4419826f294632e443c5081820603f440350178a86311480b4ed38a2e0e7c2874db78ac21c54945966f0e8d311608d94e8898b132456993a711d2480217ec83302ce0bf2184d35d21010bf641993e9098a0bf411d8247245d0bf641993e9098a201c06182fd0b8613241848ed3248e4e9a184c807010207e417a8db70a5648741bb8c61187631147058559061243ae9178ef702fa43aa705cd8f0e56382a630c3ab07624a4a622cc450e5631826dbcdb71f6a3b347c98e0d01f6053487980271b2136de07c80fd1daa3f4470d8db7029a47a2262c2fd098a4f4499e84c90dfa23a48fc4dc18b164d6a262c83302ce37049f48833258e0bb42625017a5f6405c8e852c7a7d20bf44198dc10b4e538a80bc1f50045370617e93e9258e3704a39454381965312262c2d1098e131433594bf202e131c262859b0aa2403c335854307ed537e1e894dea9c7538c2ae8a3aa9c756dc8e854a3890658526e0c5991b814b1e17e93e9258e4fae2a897e4a58f4fac51b92c715b151ce53b93eba83a27ea17ec83327d20bf49e4c247245e08ec39644d1848e1cb217ec833279220cc0b582d12946172c39990890d4a5acc9f584d128e64f9c17182fca94750f49f5c83327d2181c2a8906b27d65206aa5872ca8e750d44e053eb8476090c8e853e991c6062ca0a88e30316169c80f84a90dd64f5426493c510662994530855305a205ac93981f103614d76010935ca7cf44fc4ce958ea6ff4dfca5f53d18dd6507450453c5835a238a43cd0972f6a1d0a267c33f099d20ce4198879278a4f44419826f15ae48040c593e725a70b2c0f692d3253a31ec03f823528d54f9ea0e85ad0b8e1cec35c941910714f462d685c70e761ae49e853c590f22134419941d04de) (q (ReplayFast.packedGroup 6 0x3094291973d033632ec8104ba187be0d4a5cfc09d19552e762d184e90bce167a5cdd4cd24964daa378c6f11d0d2e664b18a69032627b25c4c46d07a92d169e78076877f117c20b83be960f294c0c34ab98aa212d2531c2c904ae5a2c9f946578cae57e23f3d27303551eee3f387ba94a707cc40846578cae57dca05899e93af0aac355874d285a14d232bc9812bee28422c1c01b00d204a400d80690b0608dc63c458393ae294c00d80690bc2164c2c585df003e008453192b10b06415caa18c430a2e4a6432b8c2e94c7006c0348c788caf0dec55086571875275e00d806913ad294e00d806913ae04a42f485e50bc6007c6158a53048608f45948c2d2022549c59e823706360a9c0748a9304e23042529c5930b16177c61f8bb70a2e0cccac549d7846631e24cec5c32f8a071a4a4c603242922762dd94488fcf0d4408c94648f7715548c3946d297d1eb62ae86a08e830b0c160853d2cc91bd6a0485d88baf16ec2eb450d8aae12e494b81ed02324b046a6953889eb064c9f6427384e6294a279c18b11c50ffe0de9621284109ce2798b45113a143437a89d704e60ffc5cf81870fcd0ffeab48b8c84e713cc5a282d107fe2e6c13985df0a9e4e3a139c4f3168a05ac4eb860505a209cc5ce856307fe2e6c5cf84af09ea2c1ca1c8b8889eb093c27a899d23ed1bd62798b450a1a18141ff8b9b113a26fc5cb450d974209cc5ce8563229628ea27ac1db24aa44fa279c273173a158c1398b9d09e60b5c93d44f38a1a41dc55c84f5160e095c279913b13ae15c438d868b03fe076415f82cd113913ce5cf8273173a12bc8a585710e361c7438786ff24624584279450d84e6452ca2282dd15720b5c28684f5160e178c1ff8b9b2ebe275c2ab82cb27d22e7c1398b9d1d522e849c78b988a1b13d4583827322960764a2282d705ba2ae412b83b92ec113d6139914b05b613d42fe8ba50e9913d6139856317390ffe1ff8b07049e09cc5ce959b12910ffe151827322962e7425383ff173e15a44a4819b099a5d1491987ad0df61c0cad586f50cfa1b1436684f5221618bc0dd86810e8257840eb43ff87fe2d141398b9d1292066c93d92fd27da0b5c4eb93e915710ffe4a4819b099209cc5ce850d0f7614940de921b157109ce1ff8b0704e62d1453186050b424574b758b8887ff09cc5a28a5307fe2e6c531894903364574127949d2b6a2e7a139c3ff173609cc5838a531292495e0cd948e84e7495c55c82730aba50da92bd25705ae09cc2ae919aa4af095c1ff8b9b22ba09cc2ae913b07722e7c0ec93172d3945764eb83ff1736294c139855d1caf5acc91243ff87fe1464531cba114c64d0c38e4a639b8a09ca3f4ca3b14c615c23f3cb070d1e25221ffc3ff0b7e12dc2d187e713ae155cb0b92f309c606a45c4951b2e662e5a3f3c3ff03f22e242b9c5bf096e379cb2c83512876571c39043ff84e615743f487e71572395c4eb894914a6064ca1086990d26196c30f900d040a16cc2fe85fb0ae6056c1ff809b2071395e55c8e570a322e84b028733211245740c593b114a5457655c8e570a322e84b02873b0d721ccc84481c714a62274b9b8ef7048e2d1272bc557157212dc139961709c6062c5299201174216ec120925684e7395c5d08a5322ba275c139941d173509ce529915d13ae09cc2a792f103b24c7c2df81f7129206dc0c981ff2a4619e4346531f94a645744eb8ab9263e1ccc844942112914c7e72b8ba12c0a2ae28aece57174209cc8ae9599160e294c98f9365831645ea98fce57174209cc25f81c7252a2e5a8aec50d1caf09cc529867b173625240cd8e5713ae5664583948f2b6a2d1272bc2731292294c33d8b9b201e076472b500f833607fc346906d0df2510c2bd931e9caf09cc25f91d1171109ce139894889835de40e342739cae2d145cf8a5304e61584a1a857117421c6cb7386fd26ce2e6a139cb9f14a609cc2b094350ae22e8438d85bb0dfa4d9c5cd84b722b909ce55c8e57168a294c0db8239049a2e7c2b0943504e615c45d082d705c61c6c38e8b070dfa422433c900f26ce50840e8859b1736275c0c5954684e716cc26082729caf2e7ca1a8ba10b7616842b08a530ae21c6c38c87230dfa403435c9367271a44cc5cd8ab9160e4d942f182572d4d1a3e0c9955b0d1e548233dce5726c914365d089491736241c29590c30e72187c2b8855d0ac615845ce8b9f097e16fc287850d036e3104863855313ae065c33d520b8b3a163c90557999ac23b8c1c18ee6aad755ac51f57958352069c01147358b1a166c39a42c7a8a60b1abc8ce711ee55c7602a807108064402650c3790c6a1b04363832307960d0c2768ca0acdb17b41fc554fa54a59b45248193139d2f6e5ed9218a2b317bc2f691590491551e28c961686af0fd41f8807d06ad53ee17e826ea6d74dacb8e54d998120bf4601539186de3fb2811c1872a8d14de57093c90c0e0b442f0918b15da408c29b8ae0a04726c41f99023154514de43b8ae729be0f442a885df0a6e2ad48108585246d14de17a94ff154628ac568939108f214dc5735391a9b228ac12794fb0c0207643a3874d0d4a1ae4aa781132d5e408c4d8808103324e440a154df87a2537ca15c599246d408e5738af10ac20a8c0fc8ad110ee2b84515942b0a6f14dc8118ab4a69b15549a654c3859612e43b381ed268a) (ReplayFast.packedGroup 6 0xadc42182cb10b62204414847f0966495c46244b38b7e17cc2fa84b7259e573ca8d9345034e5cca23fc8290bea0adc421885b0596220417a88ab1196586423f88c511924de45d7934a88ff22ac45e83d1218e1574b8186a0856f20a415b81f905ea0b542df847e856f07e417a82d50bde0ada23fc85b118a586446596b30cee1acca9182f7036e0b5ca0842b783f216fc45588bd26f20adc2b988c90a322ebc8f788ca879f0b4442d432193f6300ca638b6a862f16ec2ea42bd88ae116c139420b88aa420a044c593268a155c0448de709c60d2c105428ba24a31e2105c0690bc2177c1ee958a8113155c044820b040e138410882bd07f1082e04485e90b2e164c2c585950aae2e741a4903b041608bc82392b08417082c63c40898b264d142f485e10bbe02f42ab828b045a02243288c5120764ac2145c5e90bc2164c2c585df017a155c270828b045642641fc823720ae438c61f8c310466579461682351856145c59484f1054e440a145c4e10bc207e414583172166438c8168095185e30b461a8c3d048608fc1929697213e30ac62786d6862f0a2c05e910f0bd20c842598c7901fe490c18b84d8864302f48878321001a31e2190c55d0bc2177c270855707e2415c2c9858b0a2e158423f428b8bd202f4887855706420a2c18d83cf096631e426cc5970b16177c2f19125191a4de428f826f0ada53fc69444b38482003461f43cfa21e17842ef84e107e2415c8628c8f0aba31e46798cfb194a33bc32c8ceb001a015419183792bfe330c366965e851717842ef84e107e2415c88790c5191e090c84f823f19e633ec65290f119de330c27880a105150c8688782bda1c631e205ec5a305a6020405e951f017a201c1698b0b01620f3c185808103f2132425982bd27fa48bc0d481a72f2a461ca0083211bce0d24b6f8233046e04ac871956323a6145c9fd826f09b210841bb851f054209a44c295831bda4a243958e0689b3179415e922f27fa0b4c05e8b0b0352201c05882330966461cbca83492ac60204b6f823723a6145c6f393931dde14a215ec4b30bca02f440382d3161602c404085a329d25e541a496df2ac6497415e91ce896712cca7480bd100e0b4c58580b101025e54b6f812b03ca12ce2c880bd100e0b4c58580b101024ff491797952dbe5d9409543cf879e12e49a2979523d2008a1e7c349079d02f6351808105a6155c05e933f25260fd41a484b3028a5dec0d3979502361362259c0bd25260d24064864e817b1efc46a87bf2d121efc509808105a6155c2d180c9028a02dc05f811d017a45b4b8584b3205602541a584db0db2167c54785cd2e95284e3df816901020b4c5478a1301e60514040977b2baa424cbca811d2b3d2a3e0b4808105a603d40a2977b2f2a0474259834b0841284e3df8a1302d2020416996890192051408e80b7096604341a5846694271efc46ad77b01020b4c27097952ac212ca3dfc1690616020416985a3003e379c1a484bb2dbe374487188d50db21efc30449859b261cac70748d58bc6543c07a81288f7f147c210977d2ef5193ebca977a8617059c18544d998b25b7c3df430baef62354270929321c6155c185939b048e31e2185d77b100e0b4c58580b12f2a0c2c46a84e12ac6437426c85a30c9e4de4123880705a62c2c058922f202208ecadd85c10b3e0af4b2d464f85a62c2c40380b125264044327430b91aa12e49a282d30616201c58580b1130a4ff408c81eb2f71261627083cf2f290c2e2ef85570b460c2c0f3922e91ab059c6e146fbaa964ea2134c8d50df609a460944ff83d207d41f9426985ae13fc59f8269170a3e1416e8aee8df709a45c284ff167e0bdc358900d17c2304ca6f8c2929ba1c522dbc6b92d8114de29b80c319be44fa29bc08105a6201c0a2815d2e4913fe5478269170a0b6c17b948f0d661a94673958f022607640c588d517c24ff450981db18525abc60942ab85b6020489986b321121a9489f938b2b1d09a646a82690556091c3968c1e84d309a41768b3e84d30aac13485570b460b3c60997d3183d09a66098a8f11aa13fc15582cf167a2bbc2d982e30a6e1aac134908f0186044c8b345378e9a17f42ff855d08f23a9c5f04269984a2cf457782550d36540c13444ff984a2cf46148a8f09fe16dc25495850df6261227fc42517fd0ac6a10819309fd0aae46a8a8f183e05ac1688a1317c20ac4349911705562d840a081130a6d0aae60f8607142630a460882ab167d0ac61588c25167a4ecc5774bb98b46595259ecb3d0c0e307a59ed1f311a926169b3898485632a3c30382d10b4631b46149439167e093c15586a720da510c4c242ab849e076c15882ab02260b5c59e4b6182d6181c16885df0aa2462c8358a8f184a2d8404090092bda2cfc0898985033644a416b948096c3181c0b58be505a2181c2ef918b184a533c5b0950718da2ee4b6a8341035a32da5b0d4df182514de547816b0c0e0b440a3880700e6284c65d85df23163094a6782050d1a41b49d8913d0a6e2d8459f4cbb942630a46088b3f03b6456c1584c11a8720fcc6124b3d8e5a375c0b582d1028203e4061814300e65a543038c111426021c59e8c25034213fc1354b3da872462c59f8b3d04620a9c6164c118e5a375c0b582d1028203e40a186070102086410f8c110b465d644df945f18870f6404a4c11930a))) (q (ReplayFast.packedGroup 6 0x50d4a19902516f215742c29294901f16dc0908257101e07b43049027294a50d4603480f82420b4c9fe90550316047ca0a8a768f7f08b432785b70f7a28dcb0c892a8f7b570c86145b7824202f45ba8c1b0f7a1efc59785b715011efe09080bd18060b4c08f8f8516160b5c0ae91628b6f048405e8bef0b9632542db873a8f7b048405e8c1b16ea300c1378ae329462cbc32c8a808daf2f5c604812105a6047c69d8f851616030c16b815d05f21acc844967f04d51a8e59a8a850cb30b6429b464f845a282c09089fb13ca10644dd89cd05b6193c23c86a10aba3a9c2b08a088c9f08b4505812113f6279420c89bb139a0b6c95a42ad8e8e057424c422d855a273411689970242279420c89bb0c9e062ca718a050aaa573cb7c8a068ca3174c7b9464f8242279420c948f1375173e08e842d2b951066a518186855b0484116841901025dec05e931326ba193c011804d246a13642ac8a6708420ddc01f818b055a173cbcb9425053a158457245cf8b9e0a744c2464f8242106405e977b26ba062c156817d030205ec0bf922f283608d426c93532f2e17342e7cae3283e2b922e6c5bd29ed0ab6090841901021564169916d04da04842e68cb9017a0b4c0c5935d2626173c32780232bce49cc089815d055a1a9c836907b16ea24f4bc08a468c9f048413685cd0316173c65c8559017a05f4a0d864f16ea2de42d98db68c9f538437593351501173e51b93ed15f5173605e82d3023e5dec394935d2bce514a271d2a909991136a598a608833256c090864f17a2155c20c8ac909c64b3c5e981bd25ee0b5c2e69297089a2f541e1966a89c71064564864f17a21efc09085cf245a138c00d84830f79173e09094ed08f21942271c6d706a910663278bd10f7e04842d085bd0cb22c54351859b04b61b5c0118419101e298220cc5e102425d642ab92cf09c6545cbd4856d0a3e17442e78b8d08323ecc7cf83851f6d203e3df80230bc20484bac87bd245a0cac23c8b8d0832203c0c584e1227a1a4c806927f10c22f4a407c55709ca17442e7903b25851b5e169807b03525b3a351c5a10b7a1efc16986d7023a1bd435197c88f7f59e4979851f28dd1bd60d381a92f911b5e2de82d30b421b5c0d395e72e6612e48f646d78b4216f42ab85e10dae5bd46a5851f25e65cb46e646d785a61a8e03d96ce8cb30b4c08f8257252e4154a9691ed03d25f240d48e911ba1193e4ad864f14c22d5c090819b0cb2495c58a811f1f0a095c16b91a7297a2f5232cc19b0aee15e490382648c9f256c564864f14c1194693e8b568c9f066c9f68b568b9b0b8c16e8afa8a1f08f4287422d82422f1c4fd8b6b017a0b4c601822d0b9a0b5c16e8ad904ae4fa415f8c0703b25a7438886f914ee4d9c4b545cd8b9a301ca1794268b9b04845e380bd180602042ac929d03da062c17b86b30d621bf4806920d099914d60f39626845b2dac4fd853503ce27ec5b5853502422f1c59282db017a300c16980810ab208b4917818b2b7a301425f954a8a6b04845e38b2505b602f460182d30102156460385610a6a0764116818b283d14d625493470af214d226cc23d27810f3e03e835107ed0486090855d115622f42b18561118e5ca4464412182420f3c4628833119622f42f088ab0b9a232426c8891281a210c407882889b3048426c886e8b9b04841e788c51066232c45e886f0bc222ac2a884b311024ebc44884d9a71a1d3435c8121283221ba259c5b305c617f43a386a52c0e5eec84743cf824221bc2d988bd0bc222ac2d1855509b212cc465940d0c0a210c928888105c60f3c2fe87470d4a581c8478dc903b2044cb5788c8879f136445585550b4612cc465860524a2220445e85e10ec60f3ca068843024221bc2ae954111923724353906d284220a226cc121115622f426c88cb2cba09ba26cc891024221bc42d82dd115615549f6927b0316573c46342b7ad5212e46a681eb236a0d44b9641218242232c15b88c5096722ac45e94352cba232215bc8290242232cb0c885a82430adc90d8121117a20a444888c51156216c0cd948f110211fc15d9335119111fe0d682491dd10ade09088c51052168415b88bd0bc222ac23f85d10bee59c42ac88c9215e210a23fc4b30242231426c93db08fe216a26cc829108604844628197049206b476f44b38242231441488bd115612cc15d88c90ac2507c0cd885a896722f42f088ab281a224409088c51052220492b885a824320a445e85e1056e22ac2aa8763112212cc6f385cd118e49ec16b970310b6095c16084d902425a2442145cd8aaa16f42d085e1259e4de425b83512a36167cb998dff273912ce2d088bd0bc20adc45585550bee1d8c44885bd0a32173c2e888c724f60b5cb8182570dea4c8215bc85b1052173442182cb110212cc5d2864f0336231415b88ab117a1c8c2b8855d2a8254c2327c5cd10860b2c440948f0965173615b88c70966136441445978326165a26cc19325fa231426c85978e361c8c26dc68b21121ae4102826b05ee410c17d44d9915622f47c385712aee2322259c2b711220b3c16483cf110220a41278843118e22ac45e94430d321c043859315118a59749cf88c8856f0adc44882cf05920f3c440884308fe2314b7388cb22f6064c414447f9102093c42188ab117a068489e86990e021334a4f84a527d6232215bc8bd1156) (q (ReplayFast.packedGroup 6 0x106459843c18366291a1c8c1930616171c9da857928861a648af865b2a46075c0ff820525ae009cba7430b83261ccc26d873a853708b44ad829b0326298214dca61045a06cc5ab8bc702420a6c56482ab291e2c52155c2cd04ae047c7c2905505ae0764a14429b845a06cc5ab895b178e0484a1094e119c21a6458a82d70cb60b3408f92e9058506ce0d9829b045a07e418582fd15922f441558390861706cc116895b0536170c0fc8121160e1a7458a87332112548453041b383660a6c116830b120250744ba430b83660a6c1e08121061608b40fc841921861ccc844853f039750cca1a935a83670a6c86187390c3e193c18583c1092e4de40d984b70b7e31046e281ca836708b40fc8121212a12dc9bc85550b4617841e781ab2a2a05ec9ce81b328c5193e090830b0bc20f0425b93790aaa168c24b85bf045a07e420c84e906a2546cb9987af27d6061224bc30b07821b642f692e305360bf436b864f092e2b8a327c29b07820484185822d03f210642e193790dda193c54d8a23157a5712327c121061608b40fc8419053616b432792010b8e064c39986a51b9224aa376c6d7053613ec8fe8ae48daf0a6c17e83c1045a1b5c9bc85610dd62b949be928f032625e236cc29b05fa0f04090830b0bc20b448c58ae3092e1574b9486d78ac23062327c121045a07e420c8a3705c6193c12a86eb0d47076c262449782420c2c11681f908322cbc171829b2eba12cc3a38c190d4a37221e0c49702420c2c11681f908320a6ca19855d2f2e173c1e08c608a7f08b4b0c9521165d125e18595c928660a6e14d8a850536298409082d1061617843b185552ad2125c14d822d0dd6240418a8a80892f0a6c1858121045a07e45308419146d0a6e18585e102420b4411681f90536168c24b853f0c0a1d8c36c854f030e2c5229fc22d03f204845eb84191669125e185829b092e2f5c29f965d184114fe116829b092e1a3c4bd449782420c2c2f085a305a208b430287630db2153c5ea868f12b50a6e14d8497183513162b089d6892f04845e8956918320c2c11681f908322cbc347897485370484168830b0bc20a6c3b1822d03f22f5c20c8b35092e5cfc610449782420c2c11681f905a2178414d876317ae10641e0812106160b442f0876317ae173c28593ea8783465c262431daab647fc346429b845a068418581f902420a6c5eb84190aa22cd4b7e8c20853717b4116830b02420b440fc829b2ad20c74583811f0e8246ec56482d708f241f43a390892842256a18ec1212ad208b40d08b15049e5acc95b928112b619dc38d8bd30ae216ec25f857503ae07442ae8387036e4d3c5c6429b824208b40fc818703420c7414d83c123f21c0c34d84972762245a24bc22d034252cca588a9a878308b40d084fb15ca30742dd897928421a6495b870122be187c19f8341099a075c0e885710aea2eb42528057036e1574207851d1da60f0214dc22d03420a6cb5984970d321c048fc84d3068230745268bac89f7048411681f9030e2cca24bc121045a07e40c3913d2ede2cca18ec121045a07e40c381a10f9e1c0c34d8497045a068414d913d27662a6a185c30b063a25aa185c96b14ee08b40fc812103260c2c27d8c08861708b40fc853f035a2f1c09082d12ad21d8c185818720465dcca328069185914fe53b822d03262f1c09082d103f214fc60495690ec6061cbb98cad288e08eca9d453f94ee08b40c981f9024213ee8bd9201164a2c1c56c431d978e08b409085510aaa32f46038c03164a0c560cb94b08617181428f86ec845b048411684fb06160a640b3824706290c2e18e84fb0ab2048418586a307a214fc2c296d68a7f0f442268081246a173c2f085592dae166c2c684c70a7e47349fe444d87a215640f38548861708b4090831d09f60c2c22694d88d47113411686a305fa2b9c2d98c210f7e2cd417186d70226423c355874d0e291efe090811f0daf048418e84fb045a0b440b38b0a8d4708b4090831d09f60c2c571844d045a048418e84fb0616306c0b3880701863dac54044fb889a0c74116812113f6282c20c89bb09f626ac17e8a0505c6193ca1f8a088c9f55042ae84b289f708b414c822d0242113450589fb063a059ca1994350aba13ec50444978c0a0b440b390d2889b113418e822d0c0a168409082d113f6178436c8a05201626ecab48a09132e093ca71949c889b048418e822d2ad259dc1858c03249a25aa18ec22d13ca125c5648bc70bc20484168831d0c0a48245e895b517aa11344ad4497978e178409082d1063a18149048bd12b6a2f549ed8b1514c2093ca4e819b12b50c765eb869d0e66422418e8b1514c213cc89e431d978e0484b1d82fd15922f440e382ab83164804530422d824208b432782ab17ae2f1c18e869d0e62403424b8f850b6e0b5c5ea85a70e29125e1558b15045a0aac34e84970e651a765eb94750b9518860a281d9272d125e8448bd714c244f40c581c7092d0c761558bc716ae08b45eb864f024209bc564852d0b5a171c39987310d4a1a742db8b1505b2188480397052b020c748bf45b7823e3a2a155c22d0c9e16dc155828702422dec57386a315ce2dec604812105a6047c69d8a851616030c0ae9284855708b432785b70f7e2dec1558b350dae2a12155cb7b02420b4c1558a848f7f08b4327880f0f7e04845b585e10c12) (ReplayFast.packedGroup 6 0xe740708e67083a02b46628cc707c60fb479190371e521104202815486af03ec79380931e3e0cd46fb8133027a04846628cc71e420dec1ab83e3082e0fb481b8f2908ea10fc5cb435781263c7c19180fb1e4e015419a8df702663a7c036813d008604846628cc7010e3c34114821923c640dc76c8f0b1e5200e40ba926d0d8a125c3074093866a37dc09c8eb502663a7c0a4813d0086048404995a906ae0e468498d6686af3c846628cc7013a0584331862906ae3b64afa83831e1a3c9c114849286af5a4c7864093866a37dc09c8eb502663a7c0a48f250142058433186670c521b8c04983911ace54bcafa83571db25db478643919e4a024c79083fd066a37dc09c8eb5014203ec793837f0721024e04996a31acd024e19a8df702723ad40998e9f0292048479280a102c2199c37186630c5204f466380932bea3b6439f938f06ae5db47ac839518cd0d5e1f284b30829024e02b832b066a37dc09c8eb502663a7c0a481211e4a02840b0866500860ddc373838b1e563c9c244957b19ae190c0498022866b0cd478f865f1ace0d5c75a88291e4a22ac46ac37722d254ba414c8291d3e04d41ab8eb50cbe359c19a8f1f0242331466388d51e4e0e9424983e90839235604b95a91e420e0caf0862b0cca05840a688cb9e3a232611a8f0c90530d5c75a865f1ace009c04b8d0d1fad1b9e25190f72a5d0d5e32f83351e3e04840968e9f06ae0544373848f092a3ca4793936f0c9a4334af746e79ace025c027806b1e4a3cac41486e707fa0fec7908f23072a3102414cd67012e18c48eb46e782a21b4232fc6e710523c9409083351e3e232407d8f272d463c841bf83fd07230e440a596ab0886004432f4829866a3c7c07d83a901c203cc41448c9813205a475a4335866a025c04c86e71acd0cd609083351e4e232473380fb0066359c64f8f25092a232a464c33501ca3c9a19ac8c91cce0cd446a89019d3e0e24af0862b0cca3f5c06f8eb4866b232473383351e420dec01988c511ab03846b34335825a3ad44648e67015e00cc6628cc700ee18dc3328161029e05347948f1d234602e414482f10196521c19a926313a1232601988c9025a232e75a8d0d2d55232674f80ad02a200cc03b8cf70c61231e79682371e192316af080971a6922f69d38a8486c702bcb4140d39ace018caf08f592ce6443c6fb40118d86192c1b1801101a52246050952b07ca3c8c1fd84150dbe18a4afa8890915702840138d3891233b64440d10f1e1921be97295e290c3333c6b3485b87d637dc1ef8f231e56100c194885b19960da242dcd67012e009cb1786c490872edc2b68f2c8c8702d4059832b198a331c82540938c6e0274027806d1db25a94aee80931bee3cb41f587fb17e6190a414d669021d203eb15862f0dc659d46208f228f7f03ec6b3474187061c9e4ff95e08ddb110c13946e781e63ad236cc23d1e151b5e0758e668d3b100411b8f2c8a7f45ac96844fb807a033226dc14d02963c7405c8e668007110c00144b387f63c8a24bc0ad07210f06221839181c2399a1abc0df1ccd0c8631495e085b345d40a5829b81de399a116cf8101ca399a003c3fd013e105436f86c70c52001a0edcc7518e617da0d9c4a9010246242078dca8243048411681f90536061c0ed8a37045a04840fc829b030e076c1ab824d0366510c49541b386ae08b40d9812103f20a6c0c381db15f613ec393869283b706cc14d81db09b60c8424b893c83b70c84116829b06ae0b6483f953703b625e2190c3c106ae0a6c116974720fd0a6e14d855106ae06cc11681f902420c8420c8b6b05ba16cc1c88c032d8e0bdca228c050d66157425f896b0d161b9c2a3439186ae048414d822d03f20c8420c85b303662dac16e94390c125b1cb8d9445180a157433d432185360d5c19084b30a7e0c86190835703662dac5928c0305b216cc83f8dcf28890c860d9835704da08b40fc84c907220c82327c6b3283112ce1e8855105c612cc2ae8ea70a9211e40ec907d228a581a1c8c3910a7f0d5c14d81b315f6506493c93ac87230d5c14d84b30aba158c753972907220f3e23c927c86af0d5c511835702420a6c11681f915b2106454d83cf122e0b6ca9b43cf86ae06cc556439183662dda1abc1b3045a0d5c5b5896b079e0e4460443cf92d608b40fc81b304920f3c29f8b25053604842d0900b14ee064c32781ad1dbe174423f464f853a12e49fb896b045a29dc0c981f91dbe173e84a9119085d14fe0d98b6b045a0b6ca9b8a76879f08b40fc8121030e301c592849714ed0d5e1ab8121053608b40fc841903660f3c29f8afb09f615842b88597146d14fe1e783570a7e136c24b83c08a7f0f3c1ab822d0a7e193a1e7c35702420a6c11681f9083206cc495893d098a25e21abc121053608b40fc841903660d5c495893d22661adc358861f201a15c4a75855d2e5225da1abc3cf02420a6c11681f90832541c0d9869d06ae2dd40cb94e52e5212fc2ae8d4d0ae20764a11871a86af173c1e8855122660b6c35b949b0c3e103c2b8906706ae15741a68c608d3b597414d43cf85360f44090822d03f210641e78ddb165d0f3e1168121053607e420c92fd079e5ca42ae8e57146d193e16d95370dd514fe11684c583b6158416d84c50af2511226dc1b316f10e461c88a76892f1a3c11643cf82420a6c11681f9180a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39c73380071c4e12cc05a8637a07a3ca227dc0b5076a3caa259d5af209e49b21fdc9ff00bd02d679280071c4e00bc2598f2707f613ec05a88c51acd14260398f0d04625ae205ac0b52d463c9479083fd09663c9c1fd84fb0136001c713802f22d601da27dc37f03823c821fdc4b31e4e02d479280071c4e00bc27d8d6707f60ddcb3443fb800e389c0178f251e46026c03b863b0dc60fec20a44fb87162312259c0b5000e389c01784b31ace235446244b3800e389c0808eb501de399c0a58d12836b001c713802f1189054e1ef839d20323ad208ac0071c4e029c31281b502a6045224ec495083d054e0a988ca892f5a6c854447ba16a19341e0c63319310d5e1f183571bee18dc319806b013219947eb8e9f2d620f0423691aa87833c8402a8f292e9a053c8ba439d873a359c1d9841c873b02741ce862b0cca0f0222ec1ed081b0b2c9fd43c1883e121c0b0814f1e510e7604e80071c4e00a402f837708390d8e33090cd022908860038e271e4e088421c8d6700823c7a1abc0071c4e0f8c14dcc991bed0106196804107524b62110c0071c4e0524ae88f2508723c7cad48f210706559a08bcf0d046e08d479685f91e3903ee21f844705363c9a072c2210169037e1ca8f2a81a731041cf8f2a816b3c7c059c0070876389a057c07107f640e2049c0071c4e3c7c008c4391e4d001e04980071cce02bc0088f2501c2359c07d83628023037c790801106da024c39e401181be3c841cd8f2a800f037c79080111e3e001c7938093024233146638357003e02cc05a80b11d3e03941ce8d67005a045c79283c101a61894315864b0cca4dbc1b68f29082e123ca958eb51fae37da1e0c39b2095045e1ce8d6706ae037c79080111e3e3314663811708021424796439d86ae037c790839d07463caa1cec0df1a3a3c82072c0b50166007c06f8f21198a331c1bb80e486af004478f80071e4e0d5c1bb838910c10d5e067809306ae0e7427d8d66873b001c02b810e86af04841ab8f29091e3c940798d6701f65a1c6fb435786ae3a7c0038f2726de4134315839d01e6359a1cec0932bc20d8eb418df686af01440038f2706ae3ca4220815906c6024c82880f31ace0a8c0668043009237dc76c806b2bc2025c31286f30cfe10348e586d91e590d8e1ab8007019e037c7908121093a043c01e8c9686af033c02880df1e42004478f800701264bac791807106ae3ad4087814b007a01a41ce8f2507f60284a5d435780223c7c090848f01e63c94195cc9b1acd0a9e01695fa81bf024c06f8df7054e0d8c73342a78656024c06f8df7214a156409080071e4e004478f837b06ba110c13984171e4a0fc41dd886f1d3e03cc05892eb20b9037e19580071e4e004478f837b02420a9c792841701be0cac09082a71e4a105c0088073000e3c9c78f837b01c20d5c6b38f2307ee025c2018551217a13b4421432b800e3c9c0088f1f012654ac6fb832b1cce038423d8d6686570cac79180111e3e001c793837b08864582195c0932a5637dc1538f2506ba001c793812106ae399c221832b2e9a123c75a83c12c3e3a7a1e0d7071fad0d5e0038f2700223c7c1bd809301c2359caf086250d8649b479495a312010cae04980071e4e004478f837b08863484364904d0dde3f5422e8e9f13ce02c495d42a7800e3c9c0088f1f06f60ff404d8117082a359c36f80e10d8e56b473340df8dda399a008c0111e4a088479080071e4e424c6b38383000e004479290931ace024cb188df704423c840258f272bc2189432580cd015e02c47338e9f08863f52008c2211e42001c793809307fa0dfc15386df0db618a406f8f23065637dcaf08d6701c203cc7338eb50886052c008432b87ca54aa153c2211e42001c793837f07fa0cac1538d668657088479080071e4e03840798e6708fa3ad2153c09f0829037e0038f2706fe024c36386292b56110c1e08e671ace037caf08eb5112237da110c32b19b23caa07dc0071e4e0e2caf0862f0dc6025c20a869d1e1903968258f2a800f001c072815501f63c7c025832b18aa55ec2aa93d081f7048407d8d6701ca37dc04b806b009e08847928495090e3ad4794814f054e3c8c2028325066a0aa43234335878a3c8a153c00702aa3102110c155000e03ec4078d6681cb04840498cc5198e4294a95855901ca3c94249821d1e1903962078121012654ac852800701ca19042308c4081cb03940498043000e0cac1c996812062190c39040e581262202003c121012603ec6b38cc71e4205540728f252a5e0ff404f81171e3e0a9c003841509da1b7c3148f2b2bc257d46fb8ed9214a0fbc2708221271e149a153c1171e3e027c04990ef1bee5784116d6c90c5d03960aa8f210242024c07d84871e5208b478f80e508c6399c223885b2e1108b609084951d6a121c79480fb1ace0274790837d005a017c116862482ab11840904117ac564644397409381263c7c0aa8f25066a37dc09c8eb502663a7c0a480a102c2199c3718661219a0d5c7938385082a10047968243047a3c7478582a7022d0d5e0498f1f02aa3c9419a8df702723ad40998e9f029202840b086630c5258ac3df415581263c7c19a8df702723ad40998e9f029204f40908cc5198e05546b3802d013a0584331862900be0ddc1c48f27083a0fb42494155866a37dc0998e9f027a048407d8f2706ae) (ReplayFast.packedGroup 6 0x471c82683c72c5a3c7412180a98476488201bce671e42003c79180071c4e359c0148037016a02a4ad540b59ace3c840498eb52a5e0e0c79396bd1e5500de01b8d671cce3c840498eb5088e110c7948f27016a0ddc81e952e816b001c7138029001e3c8c79080b51e4a027c02f86250d764a4205acf21001e3c8c05a83eb252237dc19086d4806f001c7138d671cce02940078f231e42100c0498eb51e3e488c0a980371e52110c31e8f26816b024c75a848b083d00de01b8d2101531b24366904d0c5e3b0ca9f4093812602d46fb80fb0152013c9e940a98152024c79280a1001e3c8c202814f00e232aa07dc0931e4a003c79180071c4e03ec79081171e3e326c6b383a10021045e07d8f2106ee02a40a780071c4e0e5c0728d6681f70ddc04980a91e4a053c0078f23065203ec78f81171e4e10fc7bf86c90cca574207dc00f1e460ca405480931e4a02842028c9b082a359c36f80fb0d8e3dfa049c0a9029e003c79180071c4e052478f8037012605441bb83b30732359c790809d00be18a4b8e415182a2024c0078f2302923c7c19280071c4e02a420282891bee08847908161238e0f12110ccc5198e0882144c32519324f3c1e2422186da006c00f81b525ce17bc09b81232302020a0dac3ed1baa021a0b0c00f1e4602a4202814f00e201540b0917482a3003c79181491e3e0c9405480071c4e3a7cad3865d05525a5a049c149012503ee07d80a88293003c79190931ace013c0548405029e01c45cf40e58052034eafd912125f102a60078f230152101c46340a991923c740a6800f1e4601c40038e2701ca3c7c0698df7005e026405a80a9072202ae02781b48153039478f80a91e4e0ddc0a48d67070602aa0a4c0d31bee02d40038e270132039478f88c91e3a05340078f2300e256a4790805522ea3cac31990e30a1246f2069c0e51e3e02a47948cc5198e05241bb80d31e4a3174b1883eb02a105264648f1d029a003c7918071000e389c0a48d67009e00a404e81b5a14e57ea0a4c0e51e3e232478e8f29198a331cb518f2100aa05247928c5d2c620fac1d4815185a6375481b841a829305340078f2300e25bda072c0a9066503660ba953c81a73c9c1bb838506fe3c7c055d1691e4102a607280d30152036405a80ab2a5d036679480d301b102ae8928df681533ca406980071c4e05440da8d670052027402f86270c6602a4243841b07d60a6a054c0071c4e3ca40da8d670052027402f8625001e3c8c0728f210806015403880a91cce052c36840a99e52054405a8df7008e034c13980e51e42003c79184030652001c71381b51ace00a404e805f0c4a1b0c1b285b500aa114c0388cc5198e08840a484db029a3a7c78e80b72346090c1448f2d066213bc01181710c1602a4055857f085108860078f230806015403886d0836b0544069966882c3026404e93d31bed05460a880d302c210820a8c00f1e460394790840306523c7c0a8862700aa05740388f251d6e028416c8d6682c33c7c0078f2301ca3c8420184871e4a028464d84151ace1b8433280ef2d56399a0a8d1c7001e0cd2069c0d3022f0eac79540d381a60ec479540d39e3e003c7918f251e560edc195400f801e05446fb80b52d7e05446fb80d31d6a001c71380b5022e3c7c01b800f073a0d5c6b39223118905460698eb5036a3ca40a7815107c63c940b081b5836a3c840698eb5001e001c7138c41217e0ddc1d6416181a63ad40508160836b034c75a815107c63c940da8e9f00da05241fe80552ded06d685f815107c63c9406982211d6905461b181511e4a034c75a800f000e389c0da83a51e42310492d83ad87423a7cab38d66874b0d8c069800f000e33141d28d67215626f416983ad091249a487f846d07b10eb61d28d67137a42ac1b180d3000e120493443a582a23c941fe805506c6034c75a83a5217e3a7a1d2c06d02922e7a1b1c0d31d6a0544792822181423ca40a7816182c2045c78f800f0cc618a4b158d6704425b2c7904221822e3c7c33186292c56359c3638f2901f6578a0dac1171e3e0ddc1bc8c411e4105460698eb5073a003a069c00f036a37dc06983e30939034e0078f2502a2034c7904151801e1b5c1fe800f06c6045c78f82211ace58ac312864b0c52027c02792db1e52122c2408e9f00da05448804363800e389c05286d68443040400741b5822e003c08081b506ee310491141b5800e003c08b8e270202359c78f80371189054e96d84470caa1b346904117822e37dc05a800f074a054a08bc32d07ca011c1ac800f0ff60eac1f291eb25e61a140038e27022e359c0148377074a3c9404f805f0c4a011c042832d24ce0f5ca76811d0441045e023800f075a01a2007c1b5001e37dc08b83e50125045e08b80928667001c0088e268443154c29682d31b563a7c0038cc524d243fc24881e71e16349478e824329ea5efa08bc117001e37dc0038cc523d6513487782d324d243fc24884828383039c6b34117822e42fc79441b5822e3ca2007cf27000e389c08b80b51e52003c74f846d2056045621c8f1e808311b424b95a2801f003c75a80071c4e02d4053814906c60882007cf270082359c0da8f210706578400781151d3d003e08b800f1e5106d602081b51acd003e00780b4836b07040da404180820ccc81480b4808312cc78f8041016912ce7908f2709f6)) (q (ReplayFast.packedGroup 6 0xb40148ee11c3e0e9c1ca80e31dca3b8c0018e60801300240ca88eb033e240a004c37701a2057427684530012042413f827d00860274afd8c890c5638947878665029a574478a83a708723c42021cd551aca35dc0b9814d038a19cc33280432ba235fa021c3a7087235e2004c0090142026404e8d7f1aa223a40218417010d00261bb80d101c613b40048051015e35646c28d7b0a065a346b2865302e642c40e240af89da57ec64486250c9602bc2818f792d1a39d2057ce652d1a3c4a028c4ed0a02141c6c28c891e3500261bb80d101c613b40048d59029603046bd814b00a205741bb839b1afe100447480af164241746be90bf1abd0026071837709da57ec64486250c52192c00480c7016a141c21a8f10818f102cb4690bd1cd502d6afd86250c96031c73640098c960ddc02780e3074e0e5405a8f711cda052c7e680092da502d636184ed0169034627681ad1dbe35d4015809d2bf6322431280070d86140c2838f5b1ea602d622b81268157057422981ad04da16b415085c71dbe04446ba87390e76553c061804f00560274afd861f0d723dac31482f70f56053451d96d30ae902a602e852b06ee148c27681ad04920ebc1da83a301560a8413680a881573b7c7a88f551ea600e406840a980ba14ac1d7804b049203e407697350492017429583a301f20ed41d7852309da012c0548437009502a67198e351c6e0a041e5405d809600140d682491dd23d64aa782a10152017405580b501f2037e21b8e3a816b06b47ac80b31ce63ba40ca8d832c2609e404e826d016a017c06ac6250c96031e22b9656816b16fc6828d0306ee0e0cb538f76816709fc07696128157115c4b3405d84923d64150826d035a3ba4aa7800505f63b1435a86b701ea03a407f91490c3e38ec7398d830b8e00d405285ab01aa413431580ab00ba027c2ba40ab84923d6476280e91ce60a84002804b035a3ba4aa780a909da09b407f8d8305f61ad48a485c70b5603d471d80a501aa194c85881c31e3209ec7b1815721c2014435b861f13e6064c87e85750f56027cb6940a9835a3ba405482fb0d6a45242e385a9141a52bc54340a984da3d640548d8301f203b471d8e730372052c8708663015625f42d495d123b102ae0d68ee9015628340c98a8681573d646c180f91c7603b473981b90c9a192482680a500a206b477480350b524ed439c873122be07540dd8d4113321e5c13186130962109c30d40a982ba3d640d68ee908a6015c027802b013a024c0848e730186052c05481b704723cdc03780b3016a2a1c2d48a3b23b215941c580aa816b05d40c98a0d0b524ed47b7908d0e72449c2bd8705236d02ce4be87370b52159451d40a980ae584c78c897d0cea16a4843409384da09fc0df8f1880970014025954f0b961cec35c82fb25de053439c861f22be1ccc34593090ae2100404991c12dee014c3d495230eed024e05087950f2e32aa025c1ad049253e40aa8ee6800b09240d6865729f25434090809304923b7c150826d06ee13b4025899f11e2274c3cf879d1eea19dc359871b03ae074417d82f70ae215d404e814d0ace5b4c05586710009012e1248edf054209b41bb84ed0096251452796b3015219dc38d90d103ae15d4312809f2c56549495c404b80961df4484877f2d66395c359871b05f60bdc2ba8567029a5bda054d6b3201e19dc96b81d08097012cb59900f0cee075c037804f0151012e2308ee71dd232c46578863086e10d453f8a691c3e3b84982836b009603241ca855d280a008a054d6b31cae19dc359871b03ae0bec17b8575013e05342008caa812706b432b82491dbe0a845088a8b17022344a478b3b0556303a01bc5f50bda5d0418f40118ac615844c1400f846e591a003c007006e02cc06f8f1e800f024c75a80a91e4a001c0078636800f02a479280111e3e001c6b380931d6a0e248cf8f26801f02a4792803706da006c0038d6701263ad46628cc7001e57846fb8f0d036a351c14a8082801f003c791840500223c7c19286250d760f12054c00f1e46004478f8007065500468b48036800f00dcb5180071c4e3c7c008809302023ad201bc0931d6a00dc07380931d6a00dc7908d6701520e0c0758f268153001c713802901f602d4054800f1e463c84194805501263ad40388cc5198e1c9cad596991bee1b34324812f0c5e3a7c03180a70c1e031c786818d1a8e3b64022822881f703ec0498eb5006e039ca9740fb81263ad4792803701f6027c0e040fb801e3c8c0548f212b561b3431780931d6a00dc0038e272a4a070205ac0a9006e3c840498eb5001e3c8c0038e27016a3c940738d672a5e00a404f83fa816b02a40498eb5006e003c7918f21000e389c0738d6701d63c9c3a08df72c620452054cf2101523c9c21f8f2909063c840548f27087e3ca40498eb5006e003c7918403091e3c941bf81c1000e389c014809f045a017a054c0931d6a03ac01bcf2101263ad473380370152110c0808f2681533c840078f230652100c73380b506d202a432691c7078e14b407d84ed0ad903ee790800f1e460ca42018e67016a0da4054864d238e0f1c2b48f2c8153003c7918f211cce02d4ad583770652100c01b80071c4e029402a80712c5a3c7464e8ed9006a02a41e386d50c2205d411d8f0a8153090c00780a8816b001c713800f1e460ca420186c50d92) (q (ReplayFast.packedGroup 6 0xcc61669456864b0b443b14321956e0c5c434890f017a26940c9855506422a94a478a930bc60b341928ac506574e3c09043258b4e0aac1374321817a26940c985550b460c84562917b02425a8454943218c0a02f4a1c9569134a2a4c3478ac2862f0c8455f8317176a0c7e9518120862f169c1908abf0b8e1ccc2e1831f1696295c18b8b0d229a030c45082d102ce0a6424c814705ae375c8929202862f0c8418b8abe86430c8423c826d120e2ed4450879917550c864508bab04da0c8416b831f1696241c5da829f1bad0c865d5831f169605ac1688a5720fa1d1c8448499161a4ffc93b8ba2863f0c8455f8a57063e5b1c5d8431f86422afc12682dd063e253c84893cd13ba446c5d9432191420c7c82f8ba2863f2c3445082db063e5bc45da431f863e2ecc09095d713ba253cba1948f14ad0c7e0098272862f169c2e3873b0d72095c450831705ae0bac17b8b4a862f56545d142d983b20522155c5c70e661ce4345861f055307fc6e7857085370b8c3514295868e4862144c0b30a190a1625c8d4d02fa5984af5917924690a066f3968884fb08c49fd427b9d0a44f213cc1931d0a510a131ce410ba63932116cd750ba6360a110c19b03ae3dd433b420f83365acca2041d398960716699837d1a55026e04d853e83872e4c58289d50d1e29420e0c2cf21fd06fe207966e8377178c166938f030d06e637e9034836b146418b41b3a9a604820d1ca5305f9067eaa484e4832b095cba4415782ae42541b74191aab20b6c4f5418d9082209c42c97e710d9055e1b7903302ad05862d7944482af0cdc2744155897613a20a9d09522ee4c320a8c20f22ed053e4e182db13a5052617893ee824f073c75e4117935a23cc46d81a11231045608f85612d3a529c0ec83c326624152088c5610ab206ca07dc35106920b3408f945320b64f7a06ac4bf281d03460a196950369031e20096b48183170cb9081c6816b5c540e340b3897236fc0d381a92c9e0f4c01140af8592079417682c28157079440840a98aaa17842d180bd0832408482f826e8143476c375409391760d7c453408f85a6020431093fc811b158c439405d80f608aa028d5831b25010e356913c80270b6c2b080098b625112002c2dd2889000e12481ad008601440028003283a3b7c150826d29f20ddc774950d27aa00242698ee123ba4c14a4b8703072a0ebc2d584010cfa3b8c6b088fd06ce027c0e886cb0d9a42c43178c928013507400484ad203e13342d587030cfa1a4447e81d102ee07fa004cedf054209b477480130aee16ac26687030dfa19f438d85710aea002402e40139dbe0a841368ee90b8e28ec8ec8739002600248af805d83ae23f2028c0050006010ca0a8051035a001402182491dce115c4c940518086000c00281ad08a64b342bb91dd049210ec76f80fd1c3d010e0218003000a012ca0e88e48087553c00180050b56171c51d91d90e661cc439d8401081e1bf484486e90d72023402180c300a250740c881a3240a066c17d90870eda1dac846815d01420534a71857b0afa094c864905d0996185423c832308a1014604680050006017402888d880bb000c0cb80050b56171c39d86b92a9e017417b408d800a000c2d591d9049214ac9b58f5908b20a847c1826d01fa03c408181051c7639cc7628d8321b60e1c1c08e031eda3ddc0238c5480bb00142d588d90006476451d84010f0606b4124805d0a564dac7ac845908260a847c1826d016603f40818e731c76074c762405d800a16ac51d85c70e761ae48ec840106ee553c3c0878300b90146aa78377032e1dc43b78051009616ac2e38a3b210e1cec20086b900bb0bec05096c92bfd01468ec85ab009723f40cb8992808700142e3873b0d72000c8ec8377035a092402185232a1a3d6402582a08087476451d81ad0026010c15082871066580447440438b8e1cec35c91d906ee010c7ac804b8096041422b8f82809738ec7ac826d1b06027cafa80930c4a39cc025864b1f0606e40818ec4808709b4aa784ed23b228ec0218051011a023c02e916f0211023e2008377011e03c4bbf408f9eae360413f809f0c1a3c5a046c35d18f216fc2e3873b0d721ccc37e91d9081e28ec2ae845300960eec47480db067e132c252851704fe0a140e48ce502220cc40b48023069a2b5a028c26d08ae0ddc028805d88c2538a028c4ed1b023dcc04f850719123c5a025d54f08a64ee40844043875e0edc1d1804308ae3dca021c0431ea23da407684431cd5010e1e586c9209a010c02580ed1eae10e4717404b9cde10e470e4043888638e47ab81b901fe3b02009c5c70e661bf476f8ee909a6407c15084ad04da00246b08105074603b47738ee308863982004c4ed0802027c85e962b1dc6189428390d1038a3b5a001c005035a0924025805d0a4614ac276800300120a8413680131d6203d407480ff1c3e39846b080430b56171c39d86b905f64f5a021c0a500520ddcb22904d0c56017c046808f23ca31241cd8ee28027001402580032a9e0bec35986b52292171c2bc85ab086e422400940098492002475d401384ce29ba004c1ad1dbe23a40b488448007017429583770a4613b40258005035a092405480ab01a20a840048d61000657ec31286c321a2010c730827f01c63b5c70f81c5002610e477083a7072a3b9438b8ee280870ddc06a95fa8007) (ReplayFast.packedGroup 6 0xb6c3fc8081017a2034891881507a211341218e108003000409040b78bc6167c160925d017e10ba048c1930ee9022e3e1932b0f4500062d0809100da01c403786030002575c16980b1204a4e3c069821502623a8c099812f1c563ae405b808b1e8e128c1bb80e51ade0ea421c8f3c8263575c05885a10c0640941ec95d70b42180c058902527420b4c9c7821500da01bca96813108da2a2472c8ea100de01b409a845f1d4a110c3f64135ac7229ca098c6032bae02c42d09025026204bc09a41318c06127c250845f2c71034e2d086032bae02c481281312aba37ec06983d91bf504c6098807100d60b4caeb80b1271e0834700413185a6575c058938f041a01b403581311bc504d61ec83d7085611ca05bc6032bae02c405b4131abae02c42d08603204a04c408f83d88263575c62c80d388da1e6205bc45f0bc902c6038806b0bc2323c058860518bd02c62f08081016208ec62140b1991e01c403780b0800301c40378001191e44e4058c52f19b500062bf8000811704bc20e95d2800329cc05b82af07c200040ae86128003117ca698603093e48fc098813300020ed407c903e80030ddc000846d17120cec0108dab24b602c4045806b00de04ac1ec854f0a7a14ec83993f71a9e37c46fc8dfd039a18346fa400180020244038806b1bde034c6a9413188be17d42dc8146816f0f8415794d308be180c9c782830262127c09d8135026e02dc08483b5090a11b42b240b7816e2a2209dc45f29a604ec09e85b9937a021c00b8a89021104ee1ad806d00d601bc6f08239047a377c6f584f11bca0e6c6f44131a71e180c2d0806d00d601bc09d81311bc208c46f14283a71e0d6c30185a100da01ac03795d3027604c46f08283047a08e46f58ddf09e257346f243e18e120abe15787a326321e0c9c782cd0c421e82157c4630c52180c2d0807100d601bc15783e10b7231b4b20880b263a1e5a2dcc06b00de1fcc3c786150fc90f869c786032316153c0da835b00d601bc3c787f7040241a4a3042af88c618a49c792a314e61e6423c82af0b7201c403587c50f9211543e383e107da385a314c60300d601bc16692a30f3211e415785b90f8a1f2422a8629036a1f3430ac341251916e6035806f0c290abe036806f0f161e443c487850b720aba314c2cd0f8a1f24036806b06b60dcc1af8e15026e3aba310c06d00d601bc1008689222e470a30ad15b2655184e035806f0faa1e3c10094c905f515fe14f857e8c0b18fc80845e5abae1684777902500e201bc3f287f322861fda2d4d0c5191d15fe3b4857f02424f243fc457f8f3e15fc40a877f0f6601ac03781930b521a2410145a980e201bc98d457f8afe1dfa2cad32727ea1a322bfc79f02422ee4406806f201e1eca2bed45f0b1244ea2b4d32b0f651596038806b1c3114fe26485138b86000a284c5f90ae1136e26d81b089f716cc94544efa2fa08ba26dc0210aa6131c0f584b28987008ca29961a897701a409444b387aa152a093d0bb1915014609380508963013401f83ba893b31bc63885f6892f3284822448b82f63a72210c23922590a7e14f842085d30b8c7e4404b85d2012c53742e983360ba2240d021024111f638690311fcd11660b5812088a319b40344429a9de15c2210c12102da042a0fbc5bf03ed0f762c1953a85d3064c4f940a188520f742298121084210d422d845704e6105c050855506964f8c9bc95352b9a40740b4861905d217bc6d4814101c203e473c8f991d9611f47cb40a18142115c090845308422fe486187390e62187c806929e8143114c09084210852115c22d8273082e10d41ee94d50c32169c2f780a1282631f44fb44298852115c5e194d5177d10a60e3818b21861ccc844943508a21baa1eec4530242108421485a72952171c399908908b2105c8e48adf01020f7422b8be687bb0d2c9f183dd2712519a22ccbc9038e297c0c58451886e09aa214d4d508ae2faa213d2a110b1108622b94351171107e13386ea88374ab46c6441989721bea202d1f90dd5046e08d8c7b0a161544b26946a87f716eca6843e385a643fa1edc5ad23f50efe8369149248a09921d9c2e328d10eb637e819b0d290e962ac9084874317b48b643378b0e0cda054d4df01510176169805c873b534c1df439997b65c621cbc05322390e562a9978a87234c3cbb4436b859a3112148c58d05210da612d8ccc854f0e2415343678986144a1b1d0d5219e178c2f0812b003e54ea1abc5a325c10d362a993be868f168cbe443378b2a5dda085c7f508c64a8cae98d1f076a41045a4810a866b0a7c53e40d1824220840b483351246208408a92a30f32118c487847905c60cdc06882d124fa24d2068ca7308c64a8c0a180d1224a4e3c68f912b16510cde48783351246045408991a3211e042c355829f0e9a324449a4335822a1684410894d0c06251c16685e32c82462c18b43338bbe17842c183da822b04544a340b384ae02cc8fa41158242045419980bd10410cce4708121066623e44aa941d062e168c2aa8607104208244a54333904225344aa8169066a51fc4a884b7286650d4199855d12a637744914335929a045618b895521861ccc39c861f022a181c47c941d11c2156416790852036254c87f8585265e252a08ac95521861ccc387894b10420ccc49182cd29be04544a943338f7a24d2044c5e50111)))) (q (q (ReplayFast.packedGroup 6 0x28d2284d379229e155425b85bf21861cec35c87390c3e216405e8573286a1bac5dc97a10a1254cca854509948a142417b456583524d140e343bf824244f413580c302d210dca0a83bf100e0b4c58b8147038e08449c3853da86a2c6a1dfd41504ca15e489e83bf125a237415591ef12610efea0a83bf0e3a1ad413285790b8e44f429e89b315fa04dca1a8b008a7b1ce48af82650af244f4185878705ee0bec2b891d903ae0b7c20080008a7705ac1689021028244dc3f344cfa86a2302242c18b077e1a3438e82a8826f1fa41df855d0d1a04da20cc8870d1e20c2000c001173d100e0008caa87c300048174015800200521edc0010c1d0f66000860a87af000436843c5800219121d4c0010c2d0d6e000861080ab015468c433b8a36314c7ac42b385ee223a09bc13725e10abe4c7917b13690ab6978852a851315b496e96d685074c3c210422d8326551210ad62504d108363288f76840746fc09041fd8b8e07ee3999089227a21fa0cccc0d2c3225c209dd72b12e504de0ec93f082670a6440882eb21d60a32098c463024104ae1168d8082030b349c740ef995e07ec6684055886e31ba01ec001224a38340349669007a3e7472180551f7257f47d3840908723ed407781011d024c4476680a5088e026486f407780360db202ac069003604c4892966900d2005c01e80771c863e7468d80551f6210e47da81012b42121caa9813f298a402c2fa812b08da0fda03bc069003601dc098c36d1f4d01de034803d1c8659a47ce8025002e4494706832302623b3404c80771d5a4bac7d58403168a0f1203bc001224a383403496691f3a00f472181311d9a02641918c9d1dea009405384391f6a03bc74080770c62464c8f38f93047e001a098c10108723ed202ac0012cd23e74191805500d200f47218c9d1dea00948928e0d25a20de431a80d108721b047da834301de3a040c780a50c2104be291934d0a5103ee9a681c681cb158446b40d381025592058c0c3011d02465c7944481170ab4a6d4071a9261c1c382870f0e9645ca037c44704e501ae029804f03a90006000933d00d6430c000406d851247d2035c0d30e761ae4035800101ca01bc038806d0ffa022c0f682cb27f60a1a036c18b00d60aec036806b05760f4435290890dfa099405880910af6133cab140718d4a01ac3f787a526561f1c2db875a80df1a94035800100de279c3f785b70f8e4cac3d2406f80de1ff4035800100e2022c8f0828680df01ac15d806d15a602c2036c6a500e201b403791c30f41039606986a501ca132403587a50fde4cac09b40e580d612e4a6193eb0115034e07d878f0f061e4c352806b26561e24a6f875080d704c4097800100d6034c891406b800201c4036806f21861ccc35291c30fa201ac34582010f361d940728800825f0004099880b21861ccc097813182661fda069c7112292034a038c00100e2171c2d3800081631a94995875681231eac99587cc81171a943d3932b0f9501c6038808b0e660244098800105fa1cc480686a501621ee440585ad03321f340f6813b05ae15f4402413b8bfa4d0409d419980da01bc159413b8aba589c1ad413583da530c20c40b1812202c4b31812082631c3c098412f90021a94000813501521d92048c00105fa1ccc352812f0f2e1e1404881c70f064cac3c4875101521e4a048c7332112062c9d8878281171ccc345806b00de0804399870f00e2022c89186a5012204ec0cc8a532c7620020ccc73301161c3c89186a5026a066409086a526561f2c000945f0b0e161499787c683331ccc352870f0116448c09a80010f4e0484a2f85870b0a4cbc3d2413b80e21ccc04586a50e1e448c09d875300024cacb0c87728277000452986eb2c321dea09ac6eb26561f42058c5df016216a2048c0010f36068c3c4932b0f05022e399808b0d1601ac0378133012204d41008782826b04cc3758acf02410246399808b0122294c09780ab0f3504be39980fb8d164702048c6a526561f442a785df0d4a4cac3ab85a30901022e35287ab26561f345298133101501c63d180710f1601ac03781350e661a2c048820280e303ec000807100de04d439987310e1e40348d087df01164fa416b86a1268204ba045c1350e661a9404541358002171c2d587d681f71e8c3da800104de01ac037813b0f1604d43ed83db0d1a1a9c101808b0316071c08c875901f61f6209dc7b5000209bc09d87db07b61a9c04594c30fa904ee00082870fa904d6035806f0b29034e05085ca8003034c0008135063e1d5209ac0010ea604d43a8874f049a01ac037819303f904d609a80010ebd04de3e382890fe504d6000857f0eb204d42a980d3000216a409b82cb05764e3c3f8413780021d5c09a8137024201b403791c30d561d34a75835b01a60004a69875d0b6254242ae867b0ec2495c3a7413780021d4a09ac0010eca04ce038806f2342158498b40d38ed20006000880301a61a2437b91170afe00043f0806d00e201bc8e187d323422054a6f87f881a7000406991c10f3d034e000806d00d601bc0698133023e16dc40a81351bc208f42b08dea826b0004069857f026616dc40a81310e161d2c0cc87e100f6439c23c8c910f8207949fd41338002200a098c07100de4682097ceed06b50396040811f03ca5572069c0010afe1f84038806b0fa615a4354870b1006) (q (ReplayFast.packedGroup 6 0x8060cd896883ef07dc8618733211244f45918be9178202a445b41f7832625a20f7c2cb0655078e166937e83c304840e5c5190b7656920cac60302410616bab8a188293067c8bb4133a11221fc42088592a42209a083c5c3017e000c2df93ab05d62044b1d8cfe817f16fc86187332112168c25b81cb020e178c12b859f016e07e405f81c7031609ac06185cf02660b3408f95e72db104ce0e384852f9902fe2df810714c607dc2aa85e30b4612dc12b859f026613a44ce835102921ebcb99825721861cec35c842f017e415416382cd0401052608385bf0292178c2d184b704ae167c0fb8133133a10bc05d825704720bc4b14414982660784083413383ee041c05b81f90ae615542f185a3096e16fc12b859f212a4464270842f0152078cb99804527a20fdc2378e7f029102de05b81f7039604cc2b985550b7e041c0c285e30b4612dc12b859f21861ccc3878121032a21040f0818b09c20a149b8857b1092078cb99804507ee0f0c23782d90a71078e00c817d01060fdc237814883c3178c2d184b70b7e095c2cf842d0aaa13a41a8834703de1eba0cac5bf020e178c2d184b704ae167c16680a91a6e05a480a87e706ad04ce05b81cb0b7e041c53190c30e761ae43999089038e062c4e3826b018620f48aa89e2816f16fc25b8565020e168c12b81e32e660b2c2ab85e321861cec35c8133017a0484b5d827904020b2c2f182570b3e02dc93783b9032a02fc8bc81e107ed09e605e82570bc6168c2cf90c30e761ae41ab80bf24e2080616b82b283c7069cb76413383c616fc25b8565020e168c12b81c7034e5ccc09981cb038e45e42df84b70aca041c2d18257034e5ccc0c5855721861ccc84488a90bc60b2c2e193252fb9078e206810683934a1c24992c4830b041c12b85e303ee12dc2d185bf01420614a5682cb03da36fca6193c32ecd06160fb81cb0142430c39c861f0e661a2c15481932691041e0fb81cb21861ccc8448107030a02844f5913d0316071c5699349032652b20c2c10703ee072c25b85a30b7e430c39986a52112078c2aa80bd0ae6080489e818b09d20d440908393030a064c9f0893b2a365cccae281c90f5e250c0ec8278830b430c39981cb020e078c1008555096e422489e818b09d204841c980bd067606142f089ee8727422489f80c30d4a0b44b5d956502d60f94b7493e68677041c0f180bd040206142ef85e11396004c500418583c6155425b81cb21861ccc8448201227a062c274951b0d4a041c0fb80bd06a215cc2d185bf0e761ae489989cb2e6607243d781d9030a09e689897a107a2044c7dd950a8403078c2aa81f7020e02f42d190c30e761ae40908201137226d43c385e1204226cc98482f705f6104c20882df080508060f18555096e09e40c584e906a20cfc0fb81cb020e02f42d185bf21861cec35c87330dca1a2c0c989271252546c21285e12e6610f481087af124207640c282fb0402410c43c42798396041c0f190c30e66422413580c3024202f42aa85a3077e0b4429d96bb053232d20f1c1cb21861ccc84481c7031644f408385a30b7e0994589824b17da1bd44db84850a79041e0e590c30e66422408381c70316064689e887c820f07dc0e590c30e761ae42e1833b020e2ebc9a48193295a0224aac819105ed02260449662820f0cec0c58393020e078c9f0888c820f155425b833b031613a41a885a30396093c083951b21861ccc352857f0afa22d2083c5e1020e02244208279104d15fe2aa84b70676062c274951b0242072c127835103ee168c86187330d4a598c2be8841113e422c413457d8b7e5ccc0e487af03b2339c16b975483c7155425b84e92a36072c12790c306a207dc2d185bf0e761ae41cc97330f5e07649c2881f1112422c0f18838873344cc44741e38aaa12dc27483510b46546c2df973303c61eba1c9c555096e0cec0c584e903960d442d185bf103a21fca8d81932e6620dc0e49723286a221219dc1cb21861ccc844913d0b7e12dc19d856504ca092c2d18393034e5ccc43f4393867612dc2b281cb21861ccc844913d0b4621fc8618733211244f42df870f04ca15ec125973303925c8c3d7888503b252d219dc1cb21861ccc844913d04ca092c19d887f0aaa12dc274835103ee15cc4f585a30b7e1784b99859f03921ebc0c297a107a2542c809847905ae11d4851920a8677072c8618733211244f40fb82650af615cc2aa84b70e72187c38784e106764fac44294710ac2103ca2585328677072c0fdc1fb218507de1c981f7096e03ec19d937903960e642f18257238a0a6484a9119085e15f4394811f111515f60e584b701f60cec9bc81f707320a64166888a8733430c399908903160a6489e8af48727146c2df855707322a8425b829501f6069c2b281f706764de42d195152e5a0a645aa41f7839607dc09090c30e66422425b80fb031609ac06182650496146c2df855707322a848e284b701f6069c2b293790b464f2cb9980bf2e6222a20fbc4b703ee03ec28d84b70a9e0d9e0cf81f183e206aa0fbc0a105ea146c124812108c23e0a0e5c121039612dc2d185bf14be178442a943d0a9e376c1e981f71a4e067cb3395192a2a5ccc6d58367072656a4a8241f7a18650f42a787390c3e146ca998dc503ed142612b965100425cca0e5c1cb0a1115a6861873b0d7250d4375913327d2) (ReplayFast.packedGroup 6 0x1a6430f865b111200a409086030b42146418b9701256e2d3c1f1853b138907be08a806f01a2070c57993ed1525070e08380290316066cae7831680df01bc090802903864a8c56041c380de2d340e188a2826f093413390890c9d045609b8115143628fc42981c380520656090814d879e1e6209bc06f14b200a42dd8202826b0b2c09a4101a1620f12045c5e3020101be0a6808b00de0ba4068406f80de041c0148137136a178c41d82cd271e276a09bc08b020e00a40f7887b04da041c01480d129163f2418b82d72a4e02f4199939a811704dc0378195136a26940e189c51076041c014808b0649070e0378137032a5be44da408b8ac600a42f4924313b6022c52d89c4832b158c2768107005216840ca81c305a60f8c2fb856d08a230fa0e1c12110d24a8c0144195832a00a2045c5630b5e022a09bc06f020e00a42d08293026e27140ca9180826f03442b185af24f615c416b82df0e361c7438c87230dfa19e437f900d0d724e8c93f82fb056601ac09b84f903aa1024000413784ae04dc014406f8b5e00a40378563029a070c1048e570566511412b80d105ae15c438e8679026e548a104c1070052070c149814d0ac601bc552825701a215c438d87190d1640349f8934103b20b5c15f82cd1111070e0a6806f038603442b1802925fa15c40c982b30e361c7438c90890cf24034a9082652a464d04579824b036e0b5c9ec41c3829a158c06885970ae105360378029063e286a09bc1b70b9901be06885af037a158c2b8871d0e321a7c37f900d292213e493f857b00de09da083c107022b0c7c0144107822a041c09b86ea820f045450d8107022a4f3451f41378aa2294208ac115062e15540838b430bea17b42f38115062e482401485550a9e2e4c2b093cd056603440e1825728622e4414e85d6822b045408385f5026e27145a181a10aa22d3c2b0949f23f2092c2bc824f0df211bc5794137822a05344ea855113be158409b408b85b6022ca75414d9cae0684a4781150ac2159c0a68551114a0fcc587414d8fc65acc06886b3041e0bec17b814d000104de9b5941e822b15642a98b930ac2489437e936701a1041e14f802987ee00a4083831721861ccc37e870f022a101437585a724925234429844f173504561fb8115020f0fdc0148107286a2e4a083c10707ee00a4090943d0b46155405e81370c0e0824a1a8ba6826f0344861943513be0c2c5a7410787ee00a4a1a88a4805304841fb8029120e430c39c861f062e041c068852b2c3251fc52c85bf097e04dc9e282538ae21574bd941378bbe154c829858714aa4cbc528410787ee430c39d86b9020e04dc1888a3e826f0fdc0148115822a0c5a059d71702ba02ca083c029062e0fdc083889b113e0aec801410780520fdc483825721861cec35c8317026e16dca6f9595020e0af416b9377172104de52a8b47283a444c4ec4115ac320452059c2db27cd00a61fb802921861ce430f87330d1602cc09b825183160aa209bc4b9038e29546e29294816703440c9813680530fdc15b80290316027605f80c080530fdc05982b7082203443c690c30e761ae439c915f0e664224132826b055e09441298a53138a092417b82fb03ae0b7c04e95250052189405b827306e60f641eb852906c23dda059c2b708220fdc25c90c30e66422405b80c10a52062caec913d01664184a6180bd10f502ce14080b3160910464c78539082228fc167854f0b460484be98a5488230bd41fb90c30e761ae4188d56b05ed0ade15b83f72dde132415942b7822a0fdc26482b32c0a104415b8a3f138a48040c581c72ef6222215bc731201a1ccc35283f70a9e0c44900818b11c64e6415b883b0a1b2ee409042b787ee12e4398900d0e661a94167850d017a0adc60081d92c0e21ea188c98f0a7228bc18883b28a734a5c42944119d7e58142ae873325e24674345908903b250840ff8a3f0316238c1e88a5487ef29745ca88a707ee2c442088b511752537c1398bbb0b624f342b0809115890fde453841116a20b6c29b83f713c111be3888749276e5a72208c8a7024229742088b1108de2ee418b862301a214acb95819b227a1a6432d861f0a72278429dc571040a15d42b3809a8a73181c1f182991a3511be52e84111622181c5dd846f13c214e44df8ba88a73034412796ff062d11be3478114882716cc17184991611104617680d10e5a3204562816b05a22974208824713c1104615880730286047c5d443f7aa6e04520a4c54f0972170c060852902910e4e620957486af08ec11c92de868f097474d433b90822164a0e88be8417211c41f820b10750cae2788fa08643086447142eb803642546f3956c85b316d49ba42c79e863d347a48c9b1ae50ace1908a1a8403241489e892e83ef2f040fb8bf7040202f445b41f783ee09a4538961912d107be2f181ee83ef0c7c0fb4279a21a4b5a0fbcad503ee2d94538820117e22f042ac828704d2168430191811646196445b420194e227d41008bf7283a09a413c860317e109e61008bf713ea06840fb8b65291e2c8c45b941d04d21684b208bc0840307dc5b289f517e208049518ad512d213d45384201856609a20fbc29f14e207dc5fb820104d207dc5fb82fd21861ccc84486fd04f107de1348a7103ee27d41678bf10b46155cbe98be8856707dc5384279a27a47e45918a5317f9))) (q (ReplayFast.packedGroup 6 0x216402a80d11186430c399908901de27f4b688b2681df216402a80d11186501ca0a40eb9402507460640e3801a5baa02ac06500aa0a64146405580aa216406888c3024202244f3818b03f5015645f800d0242181c06888c321861ce430f87330dfa070402a8559210a230206cc19b1ee9035605f972081a304849518064819f1a3c4b94065853e019446140cd8aba0352032c0cd00ca048404488a8819b003403285a70242210442c886d115209342aa91fb2d421a9c3a4887f0536581c1d981d90aba4bc44604065906622fa030c19703ad01564f3959d118100962b091f90df211ba007c26d10665bbc449400d81d60334229800f004a168c2c285810bd6168402a80ff01f2018425180e30746148c28b8127001a31a2030c0eb019a00942f985eb0be20ed421b81da801f009402a800f01f203b407f800d0b021624121829700c9003e02a8025020a033c03080c3001e168c2f985a10be231a432b823d044d033e02a8025001e03e4635406180aa009407f806080cb009402a80ed020a003c2f985eb0b420192066c055004a003c0828cfc80cb090c18d971280c34bfc0908055004a17ac082849e805b0e140144025804a033c00785a30b4203442768061005a30cc6688cc12c92441c868862500ca0ddc07b402d80c217c400785f30b46009407781ad2afe05c400c822b26ba4c4c06884ed019e168467c8c3319a2330467296491a0614ac1bb802d19da31dcb19968519ea02048d280cd0d9a31ac3179524805b13b4007802d01b233c41fe90bc81b30ddc2d181ad03f24c4c276800f0b421404683840100be189433f90d1072e1a0496b82e104da037467482a118fe0c040a58ca280c3033c00785a300c206b40be917903f2435c0268cf91866315c67683870e550186030802501b203be0078c33195e073c66040d981a213b42d185a10a560ddc01280cf001e30cc6578cc12c921b4c31290d124d5018606880250b0a16042874025801e168c2d080250a46340a012c0cf001e17cc2f88d0319f2141c6788025022a003c06784ed1866340c2838cf10a06341c67c80ef18ae009465796110b46168432b80612c9633b4b198cf5234a08e43628cd122160362030c00f186600ac0678cf919e20e04014809f09da070c1d58ced06460f2c36286cd0d7e18bc1a1819700c1070e067800f19f230cc6788381005213b41dd963319ea469419486c5238e50d41e340ef801e340c67c802507021cac11c80ee804b003c2d185a10386334c24581ad19da009462b81f9092d070e0268cd2822b08e411340f78a56340a067c0cf001e03ac1d88d0281d758f407140cf819e003c657800f186603ac0078cf101ee003c08a83a71a05045606880eb01ee045400783bd19da00ac1bb84ed001e0c8c0e181cf19ca33042818d0708160d94366862f2bf6328c07a843718d5070e015837709da003c03186250d8643441b2926b081633042818d0680c70ddc0314115801e33f207bc0eb0b46168407b852b1a8503de0078c330052003c1c18cf081d7038c2d185a1073614aa068c00f1a06168c2d08522819f0344075800f019e0e6c68140cf81ee033c071c00f1a05033e07585a30b420ec429180e3019e168c0d68055001e17cc2f88115038605ec11c957e8387033c00785850b0216242f985a10be2161c28b8243052e0a84929823d090608acadc8471038504562d1800f0b0a16042c485f30bd61684b0580f50a2e090c14b963e81c70154007811501c631fa08ac00f18d616842d180550a4613b407583b1022a10dc64341158b464c4c00780dd19da003c67e827f04da03a42d181ad03f2003c6518cc1054e189431390d10c664b5c8de8cd122f2315a07bc00f186503ae014963d03a6168c9ae836c81a3013400785a30be617c40d6935d21ae0d641f584ee80ab3394007c237001e015401485a30b4203442938c4b2cd201a4695801b06e234cc1bd8d43020a346a068c0d1001e01549ee95fd1895003e02a80eb2c7a0dcc2c28581001d03ae02a85a30b4203ac2958d3281d703ac02a80290b4616841c0852b1a7d03ae02a80290b4617cc2f585a10be258f40e2835307d6318c6998d1b0706350c2338487092a03f46a28ca92c6a076a068d63d00ab08cc11b85810bd6161402a81150b461684291933b1da6128c090405580aa08d411985890be6168407582a11a1608c415f80d129fd03ae2c085891a460a3a02ac30d022a01540758c3680ab0edc079805481d70c341bb85a301d632ccb2181ad18b607e439540eb82da0c14186811506ee17cc2f585a10be2049c68c97e1073e0ec407b80eb1a1e344468a849d19060c8c04f80a507c208cc00341278b46168445e97392cf6066c5f78bfa822b049c1078114824f0ddc2f985eb0be208241368d1b041e07bc082810301fa03c46258ca9024e076a107c5850be2552a104c5850be20484104954b04dd08262d1976b048e4f12101c561168104562c28581001e04520f7c0a11a85070e2d185a129b103462c285810b1217c411a80d0822b16842b696e11a91041e2b08c2281a3552c147826e80df079caa58744805300a414f8121020e00a4101806f1112022c579406f840600a403781150242041c95181ef01a2022c0e193ed10d1080e037820301a204540e1948e840700a403785bb0242180c23185d500de045406881c3227a) (q (ReplayFast.packedGroup 6 0x40949238d2882a74f345e640b7811e02dc0ca8054829b023c02a8121023329cc3cc80eb881e4dca05bc08f063e023c05b8055122a2b64539840f019f036492040b7816e0484047814d00a902de05580b7011e0154090860308c629cc3cc81b5081e11e4b018adc816f2b6c055c1212546023e02a80ab011e033c05e80b71799033e05580cf02a603ac52f80cf0b4e03ac04780ab21861ccc38786fd00aa113c37540eb819e02ac0cc80b7a86a033a047c0eb0156033c8618733211202dc89e9435019e023c13790c30e761ae4399868b00aa2dc45008b2b05ee07fc1668257225d03ae05b80ab019e50d4a3c8a00816f074c055c08f019e02ac05b89152dde24ea05bc0cf016e02ac04780eb155658143999089011e033c02a8a452842272c05e9297038e062c08c40eb819e02dc055805521861ccc39c873b0d16187c35c913301d62a6494b89a90552064c51040ebadde033a05bc0cf015602dc2d38a3b0b8e157439d86b901d651fc0d19133035e24a4acc896e835f033ca3f85a714761574b0c81af2b3229ea0d7c0cf0b4e171c39d86b922660a1c58941a3819e023c49d8b6f2b322be4b118a4481d7023c00140b781562b6c06796050e762b6c04796f316d902ae04780b70156033c861873b0d7203ac5b682f705ae4fa416d8b2681d7015405b80cf21861ccc84480bd252e071c0c580eb0233023c522913d15f103ae06790c30e761ae417b82d700aa02f42b480cf038e062c8618733211244f458940b7819e430c39d86b90e664224047800301d6272c17d82f705ae278c08c818b016e5c8208cc05502ba2654132913d049626e416682bf03ea150c1b581ab0f7503ae0478003019e430c39c861f0e661a2c0758251038d03ae067808f01ab000c86187390c3e1ccc34582a903160352055c08f0992000c055818b00aa2b4c4ac819b14bd02ae26480cf21861ce430f915f0e661bf404780550006154c05580eb14f623fc2df84bf0ae215d40e8855d09a6103c0db85450a2e0cfc949905881d7505406740aba7aa033a047c0cf023202ac04788e7283a23fa047c00d019e046402a80eb12e2068ca2f8929019e430c39986a500aa23fc0d7914d0316030c047895a81d7430c39986fd23f2044427940ab819e046405581c321861ccc37e84c9280e47e40758404838700340678119099201542ef93c50aa21202055c0ab0386074c09dc00d0275070e00680cf0232430c39986fd26ce588c595813ba8be0482055c0cf023202ac17e411980aa046428681190386033c8618733211204eca1a89711402548437541c38232033c02a812103861554548413b819e015405e81c7031604ec0e9917b0389074ea1e80ce838b033c2ab80550242070e0069021286a432a0d7c0cf11fe45ec494413b8a1a015208cc00d019e046409d945f02a504ee0068055023205ac30380cf05a250cca1a855d0ac630346058c6d097e238c0d7927307aa4c0c2a6411982322c9c02a813b160e2b6c4fe896d019e169c2e387332112508453c413b82322c9c0e18a5302762b6a0e1c0cf02a750d4606413b94f2033c2d385c70e6642249d28bbc823329e44b680cf02320c3c4fe4119819e0154861914d22f61ccc061818b0d4a023c5e840cda1861ccc35291fd019a581a067c0cf179d034625c854f1a0212cc196801b02a60462067c00d00aa0344607813b017a155406785e3030e40845b98c150ac2280c2b88a7f0b2e25ca067ca03182a2cb40678a7e8277034460784b900aa15540e184e9031604ec59681c516e6074c57093ed14fd074e166825705e207cc15f41c580aa04ec59682cd01a2303c2ef81c48277034460785df00aa04ec16881c5ad76302209dc0d1181e155425c81c309d2062c09d41c3801a177c02a80d1181e02f4501855503862cb4090902114fe51ec09dc13b14fd070e02a80d1181e0d441a481e305da03446078055017a280caaa8a7f00aa03446078b7306a20d240f193ed05e22b82093c5632139034609380d08277523c5b940d18e36015409d973b01a22cb438d8a0314fe093c0e2949f182a15440e141c59406076453f900f12e504ee19f80d1165a04ec53f40d18e36015416681c501a201cc03e808107ca280c1f981d318f634c4a298e0b0a15074e19f81d9251a29fa068c1c503a603442f69189182a07cc06885ed038a074c8c481c31829074e19f840f205651c42b78dd3182a157427e8268838b0154b9d8a0307e6071427f85710aba4bec8f880d100aa59b433582f105ae0bb45708b73282e29fa0e2c0d10bda070e2b881338aba158c10a412794fe03644b9412586825c9a068c00d00aa5904a1c8c0e80ab01544618121254621b406882dd0242118c30182f724fa1adc23c861f23e2126a08ac3410051015602a80f7884e22fa02ac4cf01ee2104861873b0d72015445494c3073221fa07bc8590b4e0aac0c9882681df062c07d40d180aa223a032c2cb24110156090806501de216402a8841104e1a3c43f406581ee03bc303806501a2230c8618731201a1ccc38785e304ae0b24408915323160764b4e9173181503de42c805501a2230c86187332112169c4f3818b04ca07f412582c922320492077c85901a2230c03280ef13ce062c8bd88c114a621fa077c00d01de1554b50805501a2230c86181330e6503be42c805501a2230c03280eb14a6) (ReplayFast.packedGroup 6 0xac414d88e326ba0b7c9af953a85bf11e40ed821b26be1cb2158c18b11c60244534819b12c50a6e04895c117c5083e22a80288123015404888d0839307240d84091841e02445c0420f98360b7c50882d105ea0b84303816b15da2a2c5ee824d041e309c14d8b3b023e57b44c0807305610b7e60d82df05da1342170cb8105c22e0430382d1181e58ec5ee820f184e2cec50889810d1e2a2a170c2e105bf0b7c59d42e18c0e2f2c0f042df8232309c168816b1516104c5768299048e3f3a15fd27700a9024615f82f5000623442db8bfb184e16c49e6856101222bb215fc2f526aa0afc17a935505ed0afe358900d057e309c5fd85b10bfe17f423c855d1d4e2f7215fc6b1201a1c542d88bfa856f0484155c55903b5060e2038271030501660cd8ef505563c1c02c81031d6501660cd802905563c1c8498d6300b2013c77a84c906a656a477f802907be0fac7818df3065203f40788e231cc63264052847b21b618d41ad8449049a12b485b42aba12600a40cd95a92be506eeaa7890d127e23dca44894082bf36741dd8028808704840dd8b630086290c5a9815f1272066c06c8677055606b412481d708fe015c76f80291cb6174c1c49799056745a477042ab82be180c07182aa808724e452181bb0242057ca69804283772d4c52182b3127222342aa8b6702be02f40dd89c90d1e2bda159cb53055f12e40cc415f911a290c5b482b30e6642245a9815f16c602f44e4805501522bdca90893882bf2da42d38b5305661ccc3529089055e00a4521941d139202c40af8af685670abc0148b690d7a4632058d13d227e062c05842af92722da45a982af16c64de4a3f81f6855f0abc99e42ab83362bdcb11913d16d21a64380972b055604820afd60902be2d9a157c0d91485010e5b1819b03ee010c9ea8b68808707dc5b1819b00aa010c28a870720e20aba021c0c3111a05a495192771552526457b804315190abe9518aa885570d049d1802929a607da006c00d0a110a9e00695b0838300340e04293801a0f8a147c00d2db90a3600694fc85030034a8f427f801a0c2213bc00d21fd09ce00697d284ab0034bee4251801a31b2113c00d2041088e0068c84842b0034b20420f801a59c2104c00d2d8507fe006900a83fb0034b5041fb801a4f0a0fac00d204907be006954c83c300348c041db801a414a0e9c00d044507260069048838b00342fb41c3801a167a0dad13f0d32196c0d0955a835f003424981c909c259f20d1c76711e9054ebd08372824b068c05b81530242003413782d1038e155409241a380aa169c2e380b70972071c94a855d0c39054e05b81530972071c0ccd3eb00a9054e05b94350dd6169c2e38733211209bc0e38875105e508442480890241052e15588da816f052c01480ed02a602dc13780ed106600a40a581a30196032428580c3050e430c39987310e76422480686b9033248149c6855d2c3a45445184199850e06620d1c121106605a40a988072dde0666137883305a6116c2e58ac70e6628742db90890d4a02cc54a4153adde0a1c22d936d143a5acc4d3414da5da0ea20a5c02901da02dc1a0845b02420154a28883304de0a1c1a985c50e662a9c37e86a50dca05a45a98425087a4a6c0618b5b24ee0bcc57a97ad211e03347c58fc3022617d419740ed816e00a4076800f801e21c2076c26f01da116c0a68ab10e86425c23c814a829b09bc0af8b588297157402a8ea716b103b628980ed1562116c97740ed84de03162db8054816f0bf427b814d016e054c07680c5029609342d682fd0b921ccc404908911065174090800d0c0e4424507944312fd052e06285ad08f20484303816d222a1282062c2fd10e202de0a6815301da170c014852b016e5e3417e85a7035a059c06287b7022e246451d8d631d66116c02d85672db6100a062c00d21861cc437485a702ce0b447b580c3018a116c0a3812120420fbc01b83ed07ce41bc9918e5f087603c423c835d1fbe36947f18e8d1da2112c0a591d482bf537c02a4153a78a0536090814d01a603b486187332112057c0cc9435001a030ca2f82fd02a62baa0ccc00d0bc6034c0b58607059e051c11188e282bf0534069816b0c0e0b3c0af80c3028e0c8439682d7256a11e420e84a082bf053486187332112034c07682fd229a2a740a9c4f32729034e006816b28be181c167855901a6409404092132fa6513c89b81b122d9053607682fd10e243b400682cf0ab20496be9805482330034a2f40ed81da048400682d10c0e50d437590ff18da4f12076c2fd10b902de2e180b7020a046205bc5c3024a0af489295e9007a03b407f80b6824b03e408cc52b007902de17a8e1b1d2e394c76a80990296057c1e086608157181c090408f88e2122424140618a9e12e43f596d680ab0464030808f016e02ac555805516d6180c231879914e606d423c840f0b6643045b740b7801a02dc014811900c22db4047834101562aac2d9805516aa2dac301964115f20b8c8888b7107c6272c0928a4482330a7c04740b780c2023c02a812129a60a7c08c8b6e80c3053405b808f00c2078453c414d816e053453d409b88be5d4a030c0b700c202ac5104061816e054c4ca88ff05ba50dc2b382f70d661a2c91586b50cf21bf490b949b00c20e1c04d419584aa0a6a0a9c00d011e0b7405b80550242180c1f1815309b2))))) (q (q (q (ReplayFast.packedGroup 6 0x96c5f64061817a071c0d381a92e5a26fc2ab85c30a52058cbca80612a59058e2e1852927064d2403084710ada0044244900481ab022405f80d5038e052c0e3818b21861ccc844947f0401052e07d8145823e015207dc2cd2bce329a06ac121011203541668257028a0d2c20b933f01f615542748155097a0cc20a2c089017e04842e1852901120354166816906d6150c8c780fba2ee4fea06ad0c30e761ae431690c30e6642240a280d50316121489e9435126103560a285550112430c39885c30b4e0354490914d0866561425280bf01f64aba06ac08921861cec35c85c3226650d406a8930828b430c39d86b911be44cc46e4089828a052c04481ef0242181c0b58163177250f44d781a317ca238c0c59201122107be0a2814b024220644d781a32ed6208a0d1c125031643d20b1c0c503dd02260a281630242068c044882282c701d40a2414b828a03140b1821b0062052c4ba421b82c6051409085e30556208a0d1c0c51055058e0a280c502c604840f782c90bc65aec4114163828a04840628163034607be076976b2789068e30394391772238c0c59201286a24720b1c0c512062ee4a1e414b828a052c0189297286a25e20a5c14b02b750d4417414b8aae04d20a2c14502b6052c137814502c602f494b81c703164e1c8c181d9034623cc83a890a8347338447a81a301a7034c1d941a38aba41fc0d14163adde206a0a5c1450296056e47b890d02b64aac092415b84de02d40c5928f08ae010a0a5c14504de5bbc2d3947f1236056c092818b0295056e9bc8910828b031448c80c52dde24fa062c1631066056ca7d80c5028a058c17e81ef154e086c49b41ef82c653ec419815b018a430c39d86b902c605140f79133152907be26481ee82c70a1c0b1830d028a51fc58c84bf02b6430c39c861f0ae215740f38164850f015486187330dfa05140b18287054a13340c589e720be14f2152c14521861cec35c8733211215ec2548b1b16ba22c45e691550186107a143c14511c6051486187330dfa0a1c0b1818b23f22c6c02a963b11610a1e09d815a82c7056c14385df0aa6058c0ed812082c70a1c0ad90c30e72187c0a287bd28fe058c5ad4287828a0a1c15890c30e66169c398900d0e1e10c438a82a52d390ac6861873b0d7244cc5ae4287828a430c39990890dfa056c143818b227a1012143c07513cd05160ad8145050e07942064145828a430c1808732828b0ac4a0a90c30e6658640a286a52112056c41780b105e10516264815b05620514861873303161de419f8055060b07ac91a807f036105160ad8ad302b64b4c18482b1028a00a4861873306820eb440f87bd1039059e2ac83f5277a0fc20a2c14505620a1c861873321121bf40ad855902ce0c140cd830d061e0f44b6b84a5099610ec89f881c861f051418282b10336209a186c45d02b50c16a0a82b082cf051486187390c3e1ccc0ad855902ce42144174167ac320ac20a2c15b0ab2170c1698081060a201c0a2816706c60952182c15b0562430c39980c30192032c28a818b27fa0bd4090808105a6050c2ac841720ba0d141fa94011b52150472e42f582d20482178c19b12610b8620b90168563056c15882cb061a0c1414382e103d60152170c15b0ab20b8412d8859085a0f44ae581e72146497c17a96fb0a910ac61868305050e430c39c861f02b61324158805505e201fc0f581b1061d07ae0f5941a861f056c86187390c3e132415882f100fe0f442ac972d2b9645c40f396d721461cd4abf42f18992056c2ac82f126260e52186c30521861ccc37e815b0ab20b4c04084e3094a01ba15bc5df056d0c262ef82b702b50c1686187330dd60c060ad87390c3e0e9217ac58d27d50b8686182e10e72187c2ac802300fe2164178c3d12c2a0fd42cc840f2afa4a52170d63710b10ac60ad82bb10b105e6168825082b714fc17e90c30e624034399870f04da0bd415882e10952169c2b094832d3a1c54a53847902b605e41e1861b08460b7a170c53f05fa0a6417042e9844e0482170c2e1299a0ac429f947f11da13249e290c30e72187c2b8855d2e52501a170c4c90a7e0bf49e281ad0562430c39986fd0b86133477a84a50a4616fc9dd82e1000e08e428191d111de1bacb1189c085c314fc17e84c90b8606b477a85230b7e14ac86187330dfa133425287cf056209b40db82791dba08f49e281ad1da63bccbb589f085bf11c402a42b1a866157429f90c30e665acc34586fd09924f141588405099a129497491d08563132429f93c50aba430c39996b3032e51fc2b089050dd60a6eb9480548437132413682fd0b86000c10d826d29f60bf456585ad0b8e1cec35c87390e0a58748fe90710aba14d4525421b8b5a09b417e85c70e6607bc06c8a2c83df58148a4826d05fa170c00181ef04da170c17a82a105e65dd20f7c26d0b860bd438e826f0a46058e0f38dc681a752843a6407b95d25bcc5be4075824200c60b5860705a20cd414d807b01a600c495380b711c62a0c190821b03dd00c603d829b01a60d4c19a816b03f20bd42958ed11a5a058c0ed86610c660ac4709809900ea00c40138efb193a3692158c21f1ed901ee14d80290c0e155cb3180bd137e07f455d807b224a0ac42c18355083a0db494c42b1853212ea14dc4612be20a6c87c966285371184af8847922ca103cbb583350232) (ReplayFast.packedGroup 6 0x170c291805d00da0004030807b035a02fc1048f592c260c0c0338dd903c502a611c81cd047e583202ec00103da154c00785b700f62ef4123922f00ba136a03dc5c3007a0314861873b0a460284150807b0ac63ef411b8f588143000422e80a080db000403680b708ba01b405b80a18002294c289406d801e0b3401e80010b86153c25c929700da052429492f1033e52da007c0010142154c007813501e2279c0c580a921861ccc844819081e30004157800f801e000409d80a0801f003c0628893018a1ef4441400f8002003c05093e905ae430c39d86b9018a00f417b87b116f9003e062800e81530314054885c81df299451894eb148103b69d8913d10c902ee9d8913d1341028601e80c5014202eca3f8a8681770284054c001015212e49f588588143028405d80ed018a00f4030819328fe2832076c03d000203148bd920128fe2ba45298b36817702a41578000815300f493240a1807a430c399868b0b86000c39c861f000203040c582a9107a5974420403d807a02a405d403d824200f406280a101da02a42e1976b0005033625f81f3258d02a6000911b0002033415b80a9000103562a984bf03ce552c2b58244819b00f405080c515621eb429a8000814300f406680bf00aa00f409080a104ae00042a980cd04b6096412590c30e761ae439990890bbe076c06d82650316279c149834d01a9036e0628a49226628e206ac2d304ca062c1d040cd8142167400084bf265e000405080cd0bbe095c12d859d0b7e00f406a808105a62b4c13f950e81ab00f407b40cd807a00040908551097e177c2e1923700060f44113833a817700f405f40a1807a028405d80bf8b864f1400140bb817e00042a884bf0b7e177c0e190c30e72187c09082e11b8a12fc8e89729085e02ec1ab40bf8002430c39c861f0b7e00f42e1852b04a50286000809d000212fc2df80a1015304842a990c30e761ae401e85df018a076c58b913316b102862ef81c31b7e0ce41658dbf03da07ea04ec4bf03ce4b1a01ec0bf007901b684a899c807b0484000854f097e552c000803d0c0e0704000854f013a12fc036803d01422ee484a80a922ee00fc0668285031903362a7809d09c200a420e836d1b4d02a60008ffd25e102860b686070002153c693819f014245dc175951d25e20d541ef855d09461284229908081430464000403d80da0af4000854f013a018403680290b860a8401e84e10b961ce48af818b097e054caa592bd00ae075a01ec0290a9e177c693803d1f6a3d64124821722d206ba036c5c30a36048403680a1054211847da40a18142048456780008143000425f854f013a146c1b3406d800212fc2a7851b033e0a549bc809d0142514c03681f0814300042a780a10152115c0668a1e8153115c51940a18002153c04e818b0142169c2e387332112115c9d88a96814300042a79365013b5c6409240018002048203ed39100510006000809d00fa5f3204ec09d0142155c16782730002133a050c09d000209bc05f943528fe234a000c09d00c202a406a8031286a02840e3818b16ba430c39d86b90e72457c98482fb2866075c20096db0001035604e80a921861ce430f80d50aea103c8b2826f017e51fca1a8bde81ab02a404e81c70316018406a9435013a071c0c586eb22f627040448a0081ab00a486187390c3e457c39990890d1650d40eb85750dd60e2ca909361040a2c6c061816900e65a6a054c09d017a01f602a809d0bc2430c399908900c2155403e826f2d76089c164943510921baca90888480fb02742aa80d527c60d2c85c84172ed611848829505015201f423c846908da4e041b4812f230e03ba06ac09d0b860354275855521861cc437480bf0a5215b427294850b1a463c5f680db05220a64124816305ae0a5c11c92f51f121a1c2fc820a81ab02742aa90c30e621ba403085c3014202fc1b985290ada056c38980f1248e03540b185f904160c2ca1a889682c7430c398900d2de2594a06ac16d053200f406a40f1a70240147de8ff91caa102407886af1d31056e04e80bf0ada062c2f08089044e09240978f888003013c000412fa1861ccc84483bf248d0356ba88d911f4e3ef4766840b2db6000204ec09d286a0314467409d80c20354097812121861ccc8448031228e0274a1a80c50dd65484507412f81aa0314076812102d600c43038be5278903562e18003287a035413790c30e661a9484480b1013a04bc2e180d50ab2178c04082d304a904be16980c304d6062c13e8ef681ab035402a85a704de430c39d86b9210e44cc16b8f85013903560628b58813b0314a1a8b388113047c07d406180c2206406a808921861ccc8448061013a02fc39885c3103a058c412882d227a0b640c584a5025e130204ec06102b60354030881902c60224a61809d090a205a0b1c06110450356062882b00c3022406285c300c2240c0b1893f00062574861873b0d721ccc3529089018a02c449691e101a9058e06280610242181c01893c502f20356a1a897e80c3048404490c30e66422403082d100622ee48a3943d00aa1784b5d88e3031644f449240618242022406a82d30aae02f40e381a900c2095c0f08055023e439c82a849122f2050a030c05501aa04842ab80bd038e06a40d3818b0112430c3999089017e01840b19795230e48b419e8011124a44f4a7388f682c7)) (q (ReplayFast.packedGroup 6 0x3d146d881a91fd5080e0b582d102825594303906f04060c6ca948227045200ec92994032345080eab2906f02d600c41778203082e26f404380172f11080eab2906f02d60b440a09125083a494c1f690ad044d00de01b81c483fb4b540b692828107491c04141fb8aba491c2b1829b03e507ae1bb841480bf0ddc02f4029871e00a20edc38d0051071e1bc8028836f0dfc01441a986fa00a20d0c381005105b61c1802882cf0e1c014405b80b600a20adc389005105561bd8028826f0e2c014413586be00a202ac47500a904be23b8054823f0f4402a40ef87a60152072c3cd00a9036e2358054816f10ac02a40b58bc20152049c03122ad023e165872881130154006808f0aba02242db8149024200c40a9800983520b6c004408f811e02260068005011200040888190811f015422681908113064405e800c810700140a4808302a602d418a80010322155403fc00d02420b4403f4083aae60b6c2bc86a280ff09cc02a4059816a181c006800501761cb416b80c500de034412786a2801b056c0ed81c700b20004006965d0009003609080590002071c04984b701ca076c2f0807f05564d1407793cd2336022416b82db0b7e003406d407f8242016400081c701ca15540aa8571016e07ec2cb81fd01dd016602c8005266a065c0aa81c70242156402c80050ac201fc2b8841715661c6a03fc059000a158425484c90a5601fc1e193170a6501fe01481c70242076c2ac8059000a132404181e100fe006c2158471011e123495983f480ff00a4264807e810700a4264963700ff059c207936880b313240ed85e1038e04842a883d101060aac15d9637023e01fc7f7923507ea14ac9f28059081e054c42782db2935047e0f583d12e5a11c404e84791fe207ca041c1c7024213240ed83d1023e00a4295812f081e04d491a91250106006c1b68fed090e50ac2384135867e374c9ab81f2825f0f4455c411f838e04840ed83d10aa2105c25a40e583b61574aa080e48127047c0ed965d038214a40f9856d06e6024c7fc411f83e604840ed834b27c65aa41e1800503824c5c918411d9282292c5be8aff2e022e0a08cc871105606f4466410988fa00a2058c24f049a03da03ed24f00f9028677f8edb09e23c22048c1910342067a03dc11d00a901ce84486a501610016050807b025e0244084812102da16cc039813505ba015417b800524fa1acc35a855d08f21a9434f908f2b02044c0db847314d60cdc0e0409180f604bc2d98073026a024402a811f02da01bc1f980012d8e001493e81f30aba11e49bc919508ea4cb42c7839280f7024408c805500e604d482f810905b601cc09a86eb2a6e01ea048c0910dd601cc09a810905b614dc0b64091812204bc03980550dd604d409b80c31a7605b2048d05f00a9000600080908267000409942018002080a0fdc0010831039600080e4829f00040a740938002024a0f9c00104d107c6000865683df00045cc41e380024a9a0edc0011185071e00088b283830004b7041af800253fa0d4c00114e9069e0008b0283470004568419f800227b20c8c00114d106360008bc482db00045f1416380022d7a0adc00110610556000884a82a700045274149800228f209dc001145504d60008b86825f0004578412580022ad208dc00113a504660008a14821300045a0410780022c72080c001138503de0008aa281e300044d840ef8002226206dc001110d03460008932818b00044b140c1800227e205fc001133d02ee00088f0816f000443140b580022422059c001128902a6000891e8113000443b40738002235c03a800111ae00043758a1500e602440448b4101520b8c1728001034244f434c861f0cb6457c12796e31026261c807857104f6548c102856725ae025c08040a980021bac50a8073012206840448b41049e261ca218459063101ce0008121014205ac30382d101122d04375824f142a261c0c994430d32196c102807305022f8a050c00111ad02260008c210592178c04496bb17c5022600088d70002308430385e3044e01bc2ad407b8002261a037c00107e650e4048406d8002158450a405d8aaa0d240aa404188e6015201ec563020d003e06182be800304848618731201a01b4020800f017a000402e803d177203bc86187332112003c0368041017a071c0c5800117724e1c10882d30aa6177c2e1932504a901b602e90c30e661cec84486a50d7201b406d805d007a0314037947f166d01be007804105a600f406280b328fe2df2030c2d301022b4c03093130362013402483052a1d01b60078075008101862a984c700dd010600780010bbe170c0208003017e15441744041801e000428685c3008200f486187390c3e1ccc844868b000203040c5978500ba01841508007055202ec4cd81bd1311010602080bf00021544020800f0bbe170c17480028083000401e80c10082430c39c861f22ee371497840418002153c25c800f2a96010417795ba8083003c000854f0b8600f406084b9033e14a4022803f0092376c090806d08c205a4084813f00825f02036c00f0002153c2e1803d0182011402485df04a90176007800100da017405a8121252e022403d81f301a101ee94b80fb0a9e0b341a5841721724cfc8bc811a80bb017403d8249046e06b400782cd0002238c10492fb060e0c4c2a181e280f700f400780a10152) (q (ReplayFast.packedGroup 6 0x3bfa040c06b000209247a885d31ed101fe18f800080eb047c8634073822a5caa037c5af0b6207da036c19b007901ae14f800080b301646d281c71b5901867fa81a91b6901660b381a11fb100de0a29592803b073400e80dc8063001c7f98fa5088239ea00bd5cd05bd004e22181f6801b00340098d9702b63f1a009c1550352366a006cfc31b2a05b47df40099b0e3e440b6815b1f1a40c47c54005903e066c44940039b1e3e6c0d48fa2800300340008005017e0024041800305a20484303825103210026000819100de0032002c0890003003400080750005000601b800900260014000801700da02a41004001800602ec06880c500fe06d42aa8000802f000c00b9701000201fc2aa8090802f04040c984288027004c001400980060024009c017024100260018009015605e2004c0030012024c09040098006044c2868003000207c40908107018a00c48d6935901b213b417182e50cee1c6c03580b70ae207442ba809f19aa031a001c00d00b200140098009011e000c0c88107033e0b6c16982930c1201840ae849919b9018616d806080b3004c004808f00060644083819f05b60b4c090805900c35644a4a811301865cc202cc2db02ba12643a380a10e29002600480138006058a004c00300e60024009810705b654dc0624013859a016412b8005031a15842d89445028a4662004c19100070184001815303f60022001c08100260184037824f0006027408d814f023e34048ce80c103b215742d893292a010276001801300c2027489e86990cb6047c9748d00813b004c2a88061032602cc16d913323361acc09986a52aad021e08a84ca8007000c040c01300c2022405e824f00022b4c0c59281013a07ca009c061000a004c04482d30ab202f4040824f000252740c5916c80270014030806f010e02a408d8013018102a6002868f0105021e05984c50175018603781a7029201840808087040215c42cb80d0810f01bc0d381010292021c0688597028615c2043c55103e6158c72b80010972047cb6b406180de02f4000811100c20012037c06f010d01ee08f83f480e701cc043806f00b2001403d93cd034501ee043806f02c501ce06980b101ee06bc039812500f603c484880a880f702c40d78125027616cc0cf807b032a41fcab98001000a07642a78132827702c40d7816b024b049408d85b30d4600140b185510276047c0f994c124720002039c1af01ee034c0588187024a058c2d980730e8e535c38a81f3027600120c3c1af01ee034c0c385370345061e090818701865cc40899140830f44fc84486b32c3903de0d380f7020e05ae9e696c7286e00140f981438aba0a6a069c0d30292021c03781908277154408f84bf09fa152c2ae81d92b11034e0a9813b032207ec06941418ba630ec2c985190a3a16ec61881b718722e8404a90d91cd10416abf817b2ee103ee438927d112503be09b8d60816f066c0eb40af826e362a02cc0590a9e021a050c5b1031902460cf80c503221a3c0834037828a0b34a2c8087006e03ec048824900de0a840f78ede81230b3401b8059010e153c0c3806f02d6051491e405980b2048203dc163032202449f681a280b30164037807b014101662f1822700b101ee16681450e520b340a2834700f600dc12f80232d2a05ac00140a1806e156c043406f8bda00dc037408f806e067c04385ed00df1544037405da12a0172043c1450bc60b340e2808f010e52ac166807b068e0104248969506d6008a043c2cd010e52ac0974087811e178c16681c5006e0284020849102865a54057905528a6039404340af859a4ccc072823b28b5028616694aa811f00dc0c382cd2b6e4154161859b2c9901ee05b80ef025d016601b8002808b07941dc4037828a0b34abc80371d1608ec03d4037806e01640ff80450c1101660a282cd00b20b042ce84830081016602c814500f60ae4047407b85ae00140a282cd20aa16742c8859b025e0f0c9d0824327f208fc28b81f280b3051416681ed05260b0c1768608808b05140574037828a05a49094031806207c429181ad2a1a0a7c0f98037046e07c411980a0806f08dc11883752b9a0a7c0f9978f000a07c42af8f08806300c40064017802e0a7c00640178186181cab2816b05a200c40a08037094201148599011012a005c0438417046a0a2a022c03701865594af884610c0e05ac250822707da107201bc0c302d60b440a082032aca01ec0828461022600c4168816b0c0e44940e08227006e0bfc11d8031008a090c0e1805903c615540f78eea83c714ac10541c38062181c5dc8179055a07c48f581e280b30014176924700da080411680588383177c89c852f223e30b461a853100090416101848714e501160d680450aaa021a03dc0c30406121c6eb810514e605ac16880c302825594101803102d6181c168831b2a52089c11b82330462121c8b28a292d5a498c03d90bf038216342e0854d038614ac282855509ba137c0f782091e0a3c040e38efc84130014923806d063a08020e1c54d000a1444a2a9169212a51dc0f891af058d07060188237046608c414682090386145c2a682610a5207040bf96a509ce082e0f88f08841300c4113823705a2181c104947302f25aec11193010a5607c40e08f08841300c411b82312eda47ac1048bb90a4207c40f1c1e31df508262ad800509aa) (ReplayFast.packedGroup 6 0x3d40c7416f838604820a0cd5d02b63a4a035c06b02dd00160358004823b01ac08e40fb80d603ea000c06b028200020ddc06b0375081e03597ae8117022c000418580d606120e5c1cb000104ae095800084070834000420187f600020ffd5a50001042e085800083f701ac8ac41f3873a00020f8c949000107be035847e83db01acbc141e9913a00020f1ce310001077eba9800083bb01ac95241c980d652620e3c06b2f59070e53980008383396c00041b59dde00020d9c06b230506be0358b1e834f2a2400041a380d62ac20cfc06b153d0676035968e832b01acaa74191abae00020c7d5d3000106369088000830f4e3c0004181a6a200020bdc06b26c505e63cc800082eb1f74000416ba25600020b1c5dd0001054e14e8000829f01ac16a414988be00020a2c4630001050e2ea80008277174400041338c060002098c5bb00010496035890c823701ac433411380d62dfa088c06b1129041e0358af4820301ac55340f780d6222a078c06b126d036e0358a4081af01ac5ad40d380d62d62068c06b103d031e0358892818b01ac41c40c180d60bca05fc06b149502ee03588f6816f01ac52440b380d6250a058c06b16f902b628c80008157147400040a980d6268a053c06b1431028e0358aae814301ac124409d80d6250204dc51f0001025e2e980008127176c00040918bb20002047c06b131901e603589ce80ef01ac4e3406780d62482031c06b1365017e0358afe809301ac12481ad1dc9009e0d98000801738dc000806b004e0124727851d046638a40318217040e147c00a82371ca24d740058d57074600fc725823528d60a742788a9f1c89002e01380630432002c0248dbb012e017c01380630432002c0fc86270c6601e2013ce2100ce38dc000806b0092393c03181f90a3a147c01382370336394401e852d046638a40e78d570746392c118823509e238b47228b7d05ba09e2033c0011c6e0124727851d0a3e08dc0338e510ac625f2033c0010092393c031851d04c6019c21a8dd280cf257cbbd882c80c701ac1248e3680930004727826300c6392c0b68d5720760122031d169009300047248e4f04c6056c6ab81551c9601dc1e4404380d6010a013c001002a048414e80268073000400a8db50ba636ca013c0270002118c5398039008f01ac42840398002180cb88403380d6286493d8a26805701ac50b94ca804f00040908a731099006e000812114e6206a00ac093002a00cc7d94015808e3ec40158ef1003600540cd8561248e15740ce818f032e154c72e8039000e014c013841b1e76151c03383af0746077c2858f991f421a0c051832306b500e600080471f6214740e6823f011e120ca8840158002006c0238fb10a3e14740198fb3007a00040358fb3008e3ec428f851d00563bc400a81130ac62a1c5be8193141a3d548a08b37046a2e2a019c2371ea9006e023809b0002011c2328fad1f62147c28e8015234639f4019803914e601242218fa106ea0e8c00d933902190126035806f008607dc16e947c8073000402384651f5a00548d18e7d00723e84221896480730004035804708ca00548d18fb10a3a147c7d68e7d00660e8c087810d127a04b416e9793105900ce48c89131236110422195be8057000402394250002011c7d8851f26ba005468b802b234616f423280331f5e0dd425880db039100ce000804708ca3eb47d8851f26ba00cc21f83751f4100ce0fb8f550002011c7d8851f26ba08dc1198fb3000e0dd4195402b8002011c7d8851f00564c3c73e935d035a00542328fad243e06c40be818100723ebc1ba90bf1f42110c019856d0aa65b5a01ccf3b000e39f40fc8159088200cc2b6852d03be1a0c12190e12ae2035a019c1f70ac63eca015c001008e345c2de8465243e07240d8817b1b4100567d8806b0122005479d802784623d5200ac1f9004e3bc40238eab02ea0054015800700a6106c7aa83af074602747cc8fa1046a00e41918f8f06b61a0c0ee402b800201ac013804708ca3eb4a12802b084217bc16585d90b7a08fc0e6801d1f1e008473e949906ea3a3a015c001004e3bc4023851f284a154c2b68fb3007a066c9234015800207640fc8027008e119400a8007005617642f685ef084100ae000806b0b2216f411f82c523063e3a00ac001008e11940138ef102ea3eb47558053014218940158d8d075e0e8c04e8f991f4200e419192bf002a29b4b01402b8056018a013c001008e147c9ae9313035a0124011817102fa3cec0198026814319fc86881dd03be13ec626403380d60004023851f26264d74024802302f6001c029817d1e7605c40d684c303f211947d68eab075e0e8c7cc8fa106460274019835b07b61a0c36281dd24da3e3c7d782f32546120a019c0331c1208647aa409d815a029c73e80e11c81009e0fc80471d5636347aa8219046a38247c78097004e07748d4805e8093000402384651f5a01340248f990872390204dc121011f026c0004047800204c4000808f0b7617642f685ef008e449464e916d012701ac048c2491ea9011e000808f188e3eb46c6816d1f42141c003815b1f3222742768cd718aa3bc420d804724d63824868862519c5023e7d680910126023c6c6409381225e1c03440919f423eb40b68d8d02aa3ec481d8f98811f056c8188f9881130084a2981e90771020e7838d6302da)))) (q (q (ReplayFast.packedGroup 6 0x7e406a8fc302ee4e847ee853104f200b617391268017000c0118097015603fc00080ad001a0d4c0af8507003e00b400581671b0235ac6dc80a1046a08c40fc80d51ae24e840bb8daf17ea56cca9e400b800600b401180ad01560034983809701fe00041a9815f0a0e007c0058f7d00723ccc80080a1046a016c06a8f4b1f964e840748ffb03060502016c023015600040168439001500360018023001a00c404b8001015603fc0988153018201440d782088063048400180230156000407f80ad0276025c0ae849b01c611e401881ad0142012407781c0801b05bc000c023015610740018023015604ec0988001001a038c0a9805181820f74146400d8006008c8ef80ab081e03fc056809702ba01440d6800d1dce056c6b040518006008c05681ad0156477c000840f02ba0acc006d0a1032900060018023015640f404b815d01d200048ef800d2f223a247388ec6801b103c85080428003000c0068023027602ac07f800107d207140568fff1b7a40f416980e302460152006c00302a6008c05580ff0276025c17a805101c603040d7800c80a3000c01180ab01fe025c8ef812a8003000c05580971876000461781551861008e00181030262008a00fc0ab0a02107400f404b84a204f42a8811f21e601ea002c003000a054c0cd8871049a0b7402581191a5e418a025c003000a054c0cd8871108a22b42ac9437279a157446796252b32076483f8882808303dc9f688548077051403e40318006054c08b9229032900be05481930249008e0d48142803f000c0af809700b2018200ec09b1c79005640d82dd01a1000e0018009828a0482001c023002a048420b80031046007c0bc40038046005409081630006026c0d683b50736077c0178f57003a49d40048241047e10fc108402f80060282011c0030142008c0db8f568047000c050822906e63d4a00fc015091e042a00ac229000602847ab8015003e02240908163005a40ec00180a11ea1007e101812102c6026c0098008803b000c0d680a100963b7a009c13308f2126a004c003035a028476f811724fa0652001c2030005001e008806f241e103c0e18822800700bc0098009003a001c11481f9006201ac001823701ba007c1ba8023007606cc1068f392b2e14b487d403b800e557c028819e8047004c0019259234607b410b80230081000e018802f00260024001801d007649d47ac809b26260372035c031005e004c114801d047a037400f837504623d3c084819e806300bc00991a305960b042c881f1024100be00991a30172030411d82c4802700240018229003a004c16b80c104860b2c11a802f021e08ec086803100d604b409c80c9019608ac11284c30aae4d72018c13302c6038c0b4809b2b1a08940c5882b2b7a20b2017cf57005e0dd40848ecf03ed004e0908013045215b411b8009026602442c8913b021a00c401dc1b31e9d00c60c8800302c6026c004801d243a49d2009c009000608a400983750242058c1cd810d03861cf2017cf5924ea026c9ae4013803a08a40098121026602442c880448013000c114801d001208dc11a8231007600bc01880130772164412e8091012607ec04d972e8063000c1d182228027001c00981c9033e00c423c8ff0802739dcacb8f8d00263e42017c03b001208c411a8229046e007400381f901c2468c07380dd027e007cbb181af06ea3ce47648f952b2e38fc702808d0222026401793cd0c7100ee00480030076087410f8023024205e40c080848047120c0998dc103e10026001801d015e088c1da83af024204cc048858b0b2216340048181031a15640c38fef07f2039c07983f1042642fc0c4956f01ca008a004c1210266000c11183b5002a0ebc1d1809b015e07e407e8225094608f411d810501ce0022082c23b003a001c11481e703ca08340cf802b0346066c75e40fd826600ec30c8084815f088c0d48003076a00fc1d183af024202442c5809b036205f40bf8171002a4d740fc81d30946126c65f80e708f202bc15182cb058a51ac85f82431d2a07ac36e910b0d023cd2057c22903f203040048ff1033d00267c88f8d1c0a3e2c8748e76800708a4001812102c614942ab820a800708a41118089002a0dcc001801d02421494b66813309ae138414480af083a552c11a80e3001208340e4820f2a2502be1148089002a0dcc0018121025204cc11185252eb258c427096cd003a49d411782cb018203f2044c40f015d007608282390466007409881e90122122cbb8401d840608cc0e6823f0432090400e801901123d4c7ab821b1e9e158c0cf421b9f2a086c741420d80220832082c20304720e4409881e9012217b42f78233020908360d98f94800708340014229826206a404841b7836e05540b680151ea2424c6ba422782ba063a111c1630241086e22181c88213001c7ad84f11ea502be0578108843307340108374834304cc24f40af8432068469e80af1f45086610c802d026e362210ccf9b02ce363a108cfa90bf23e320d0c1b70342363a106c20d1b16056c7cb420d82aa05b46c4420b8266058c048903b193a4612104c20b041204dc0db8d96841736647e2816d1f9508266cd81a11f8d080e0ef8120835304cc090412b8412082c09581a90405082e0aa815b1af508266bc8f6502da3da207ec1b3001101860308fe280170484005801501fa) (q (ReplayFast.packedGroup 6 0x2ac04d808880570574008c3cf0029001e008802b27da00440158003005a001c481402d802200ac16e80032b7a2414055811509a64b2c3814007815a001a015c0bb0022034409093b1038605e407886990d26103c23c861f201a51c4b0196c50166027406680668023004403f88f2804b02ec0ae800121fa158c482401180b20044010c0a100060076005801904d610dc21d8ee718ca3da200cc12100161a64844861f0d6615d417d840f044d0046001801f0022007400c80210596038c13b891112ba25844ab82570049008649280b500d5007605a809710310066090801f016a005c89e8693201a1a6430f8701003e002c16d869720ea05740ec849f031e11e420786010bfe51c42ae85770b6201bcb1384cd17f1005e06881f501e100460908003003e02b42ab801103c22064068881d105a01bc2b1937a8023000c056809b003e02f414981b50ada004484f807f0665000e090801d02660064001818b00fe008400b80e3008221aa00bc1ff0b4a04c42c7814500fe03040158016804307fc2c5813303a604c4010816903ea0b4c9ae81472d0a00b401d4017826603b4349900d0bfe4d0423c81f70072005c378402b80fe06bc0ff807f0b1604cc0fa81c6803b07fc2c580190006062c03f81ad003a00cc0a780ed030e153c0d7802a806701fc00e80c10032000c0ff8131212a00fc8bb9119035a028498785a50b1a163c0bc8033217e376c2b68244806705e40d3847902d2070c01f818b006604bc061802d247609ac01d960f0d265a7c80691b92eb500ce0b4814502663decb729658803b000c00e814b000606b40ff8131212a00fc8bb807f04864bc416b8019031600ac9d8811b24f621ca015c5a502621a4c844900d0d6617f438a82f702f5007600181ff0262425401f91770356583400187130142051406f8f828033000c03f8121028a07fc098858d00320b5c01580230066011484a803f035645dcb068857003a215201fc03f009a00ea022c0030242006416b807f005600cc0ff858b02660192019c1ff0b1a164409881ad26ba0ee40be80512bb600ea00cc12103fe04c40a28003031601fc019809f2b7a0064513403380fe04840ff8131006652e402292472889011603f812103fe04c40228033817600cc05f4045824207fc03f94b90006162c022855d28890116693804d02664bc40a8920922ed00ce93d8fc9014d00860ff858b03690056090800d828a0682001c07f024204cc0ff813100060054010802b004600cc00680db25fa038c047400d899201fc0ff8131004600ac0a2813305ba53cc50f80e3135a0032019c07f024207fc09880030042008c01580150b220514099803300fe029c05b930b02ea1bac2fa80708067000c03f802102420b740578a248047289c16e80be804300540018121028a07fc098807f00663f2400cc0bf002749f4a4d840f00250056001812103fe04c403f88f30176001eb638904800704840ff859100fe001c16b8003036600dc00a400d9e0e1f3c25381b88007001c02d812103fe04c40a2807f0006068c0cf81c90336036425390351e0d000e00382d7024207fc2c88045000e016c09081ff0262051403f80a100060064011802d137a5a6c0064019ac26073400c802106b201f2006c05b0119000e05081ff0b1604c40a2807f0006008c016818d00d2023416694c48007584c0f9800300c2020c16e8194800f016c090813300fe001c006806d018208d407180b9004600b415f808c80db07fc2c581331df2032c0fa8004801b001c02d812103fe162c0988145026601fc03680e303ea03047e884371c8e003439e802d031a5b5403e406d8242001c02d81ff0b4a04c403f81bb00da0044a22406d83fe16340cc400780b604840ff813100fe01b400388230322070c0dd840f293501b60ff858d026201b40648ef903363d8c11b8fd30462059401e40c980fe030411a80b9004600b411d82bf2e1d01b605080b900da032c064807f0182008c0ff858d0b2205140d0824304761ca485f854c819702847b1406d83fe04c42c5856d0ab6061c0648ef900da3f4a064c07f01820b34046405b824207fc2c68131028a04cc985961702ea078c05085550092016c00380b9869e3d8a02dc121026605140ba855500b60b74057c133028a05d42aa81ff0b4a01fc4358093038605e42b181be80b70b5c0ff859100fe03dc0808037040d007600e8373041e016a012c5b1004902a6a7880ba813f2a1c93d80b6813306d4090409783ea23ea049c12103962b32048c1730299023642281ee81132a1c4be80b109ea2832042c115292d01ee09980e280d707d440e4061835a045c041405b826a3fda02cc07f0249015609a80428053076c872802880a3013499b404f80de17ea001c2a700050126aef800280735c34001403182d6000a016c0f90005008e07f8002803f04ec001400d81ea000a005c09700050006001800d0002008c05580ff015a025c2768353003e057c283800b006200e402480a1046a08c40fc80d5274200b46ca8d6d1b3e09e413880e91ab500b602981371fca3f0479f8fdb02ee14c420390fb04f2016c01640499af204dc7b340399e5e04dc6b440318006002c0118097015602b400683531ed2000c01180ab01fe00340568353003e002c04b8fe90002057c2838f311fc2368c04f804f080213b405082351e82) (ReplayFast.packedGroup 6 0x44409080010aaa01fc00180ad000a02f404581c30142067c06081570015003e0008003015a001406b8007800a003c0008003015a004c0908007036a22ba003c01705ba001a00bc00f00fe00040028092800f000400180ad000a003c008807f000e0bdc3599089159a50844f4400f800201fc0908003015a00142aa800f014201741b780170116067c060800a802f01fc0008003015a005c00282dd10e5005e09080010aaa01fc00780170bc6061c00180ad000a01741b780a105ee1ac4806800b056a090c9788873278e234a005c1210006002c7b08f5f02aa05b47ae801d1aed005e0508003015a00140cf80c1029e33ac010400f8242004403f8001000602b4005800500f602f40cf80c105ee07dc1b986b50d62083c7e3869f201a21cc8d8844720f90006007801f000600540058001002e0034090818f081e00a405a8011001a526c00c857505ae44fc133826b0b2e092c01b898b00362c5a014c003001604840c7840f01860afca4d807f0345008e0d48200804306a48c5401d8352012200dc1a903e9005e007801f00fe000c000800b024206a424f847901f5003e00f81a90242000c005801100020054251840f03360212006c011000e06a4001800d001e0014008819b002e0454055801b042a047414980a1035a10d40e0401b8006003400b8115015600140884017835200440068003001e0014b9580170156017c10a8110802f0044006800f0336134c381869b003e000400b819b2f0209ac06188070035005e0d4801f00020034008819b09a61c0c34d86912e56003c05081ad04d6005c03182150189005e1028d091d61003e0068017022a004400e8015033601cc000810701ee134c381869b001e09aa00ec01f002f000c00280ab01ad00360d480050162000403f80a30b66034c001800b0156048400684a308f2103c9308113097e1544aa58043041e005c0d681950381005e0d48293018d004e03f8020800b01fc0118017003a0b4c0028015002613b405181bd0052178c2f3803103460a0c6644029835200140118013002e00740fa80d2804701fc0d48017003a02f40129759004300c4199401d8352005400b801d04da00842ab81e1035e3f22010c013000a031a00ec005003701fc08d4005802e01fc002801b017a009493d82d70666026200dc1a90aae49ec0f081ae800b01fc00a80130022048400d8871000a4fb200dc17901d6070a00bc011000e005c008801b00fe00741ff811a803b006c00881930041006e00b80c5002e01fcb638834802f0044003807f0352008c00d8011002e158c0b0801d03265544a1c89a6803b006c00180a1003a0042011c01b0022005c2b185af002601fc4d6937b153a058416b802304ca092c01b40238ac61c7c34c401b802e158c008801b0006028403f802f085210ec21b808109c2070200dc017002601fc05140178ac6004c008824d037a561c00b83ff00f1005e00883ff035200447e48563049a06f4ac3826d033a50e403b40138ac6004400a92272745004600a812100fe005c0018011015a002c00940178006002c00d8016803f1494001401b803e0482008c07f0036000c00b8a25286e158c543801700360004056807f00222892009c0170046004c513401f8b5e158c3ff90fd0e3205740d0900d2365006e00d80a1099206b4001801f001600a429281210056065c97e90af1dce299437584371c3e012c42f402b8992000c292801b133626447f88479030100a609080030016007c10081150002005c00d84c9031e06842078479226a525c03f89ac8037005c001801f0016006c2b8871b0e321c8c09086fd201a1ae417d815d031e0684207847920ca013c2bb8201010d006e001801f0ac21bac00d829310a9006e2b086eb0aa6177c2b1855d0006007c0fa807510bd005e00d8027017602fc00b808f0036009497e80b6804b026c001401b803602dc05d8003015a02fc3ff871d0cf200a401281d48053005c00d80b70176000c05680bf0ffe1c7433c802903161bfc2b185af0016028402b81cf2d2213e4375835d2f0a07f2014c0bb003602dc00180ad03a2009603f81848037000c05d8115002e077426986fd0e361c0c33e84c9035a02840e081d7026e15d200bc0170006026c05680bf0ac6006c37584af0ae21c7437f80552591005e00b801b8006007c1498046802f02dc3758017022a492437e976e802f1bac05b8003003e02ac2b08017017e15c438d909b0e1e4d04a5382d701b60f0c04a85590389005e1698046802b001c00180151206048401280bb003e002c251881911f6103c10a80a92935005605689050176007c2d785632ae623d440c943911f5001e03f80070006007c00a8017032a02b404e80d1003606cca1c80f0803700a4bc94017824a16cc00180d1002e006c9078029881e05ba00dc00301a2007c2b082930165005e00f81b30bc6005a00ac007000600a4015815d002a006c48c80ad024e246a00dc01f0992045c40d828f122100560ae801f036600540168116802b02b448d801b01d60052015c003000e00a4015891b0ac643f2016c0e3122100ae00180070052062c056811710365dec4884029849a16cc16e802b05f248a4392971f0d661ad4358805302e6422434f86cf240a46c401a8159014a49ac048866f21a25adc334862504ea1114223861b09560c9c0d2802903f2))) (q (ReplayFast.packedGroup 2 0x114c0118009802a00040018221182e01fc574927d08f206045ec40078012001a005c0030019001e001800d000e366c11a8d80800f0054008800504420004001800705ae008c16e8d8115d2028411b93e9007a36e2003c001000600540118011000a088416d8b3680070094000c001000602b40028007001e) (q (ReplayFast.packedGroup 1 0x5400680b100fe004457493ed049a16cc16e82f7039e41e2006c00100060524008800d019e036420786b32772063a003c0070002000c0068011000a) (ReplayFast.packedGroup 0 0x58001004e001400180090021000e02b8001004e000c00380050242)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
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
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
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
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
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
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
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
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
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
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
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
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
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
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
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
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h42 h46 h52 h56 h63 h64 h76 h84 h87 h90 h106 h107 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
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
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s37623 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4635 u45 45),Z7845,(R u1 Z4 1)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5288 u45 45),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1987 7),(R Z5812 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6986 u24 24),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z293,(R (R Z4972 u14 14) u48 48),Z293,Z293⟩,⟨Z1376,(R (R Z5397 u48 48) u90 90),Z1376,Z1376⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z6192 u24 24),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3519,(R (R Z7255 u28 28) u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5081 u48 48) u84 84) u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1638,Z5517,Z1638,Z1638⟩,⟨Z2645,(R Z6524 u24 24),Z2645,Z2645⟩,⟨Z3780,Z7551,Z3780,Z3780⟩⟩,⟨⟨(R u65 Z847 65),(R Z5181 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,Z5641,Z1825,Z1825⟩,⟨(R u121 Z2949 121),(R Z6835 u24 24),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4189 u90 90),(R Z7727 u24 24),(R Z4189 u90 90),(R Z4189 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4909 u14 14) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1119,(R (R Z5319 u45 45) u90 90),Z1119,Z1119⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5848 u48 48),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3339,Z7090,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z343 7),(R Z4996 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5427,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2504 u110 110),Z6304,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3579,Z7336,Z3579,Z3579⟩⟩,⟨⟨Z644,(R Z5102 u84 84),Z644,Z644⟩,⟨Z1659,(R (R Z5552 u48 48) u107 107),Z1659,Z1659⟩,⟨(R Z2713 u120 120),Z6580,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3830,(R Z7590 u28 28),Z3830,Z3830⟩⟩,⟨⟨Z882,Z5208,Z882,Z882⟩,⟨Z1853,(R Z5678 u107 107),Z1853,Z1853⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6858,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4259 u90 90),(R Z7749 u28 28),(R Z4259 u90 90),(R Z4259 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4929 u14 14) u45 45),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5341 u38 38) u90 90),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2196,Z6008,Z2196,Z2196⟩,⟨Z3385,(R Z7132 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z436,(R (R Z5032 u14 14) u45 45),Z436,Z436⟩,⟨Z1496,Z5449,Z1496,Z1496⟩,⟨(R u121 Z2547 121),(R Z6406 u24 24),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,(R Z7440 u24 24),Z3635,Z3635⟩⟩,⟨⟨(R Z701 u110 110),(R Z5122 u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u42 Z1726 42),Z5582,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2761,Z6688,Z2761,Z2761⟩,⟨Z3875,Z7663,Z3875,Z3875⟩⟩,⟨⟨(R Z940 u23 23),Z5231,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1870,(R (R Z5720 u38 38) u107 107),Z1870,Z1870⟩,⟨(R (R Z3069 u107 107) u127 127),Z6886,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,⟨Z4363,Z7771,Z4363,Z4363⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4948 u14 14) u90 90),Z164,Z164⟩,⟨(R Z1282 u90 90),(R (R (R Z5366 u38 38) u48 48) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u76 Z2286 76),Z6086,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3470,(R Z7204 u24 24),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z574 76),(R Z5061 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1565,(R Z5486 u45 45),Z1565,Z1565⟩,⟨Z2602,(R Z6488 u52 52),Z2602,Z2602⟩,⟨Z3692,(R Z7514 u24 24),Z3692,Z3692⟩⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u48 48),(R (R Z5144 u38 38) u84 84),(R (R (R Z780 u12 12) u14 14) u48 48),(R (R (R Z780 u12 12) u14 14) u48 48)⟩,⟨Z1776,(R (R Z5618 u48 48) u107 107),Z1776,Z1776⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6795 u24 24),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨(R Z4099 u14 14),(R Z7701 u24 24),(R Z4099 u14 14),(R Z4099 u14 14)⟩⟩,⟨⟨(R Z1049 u23 23),Z5256,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1953,(R Z5745 u38 38),Z1953,Z1953⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6920,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨Z4463,Z7808,Z4463,Z4463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4675,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1104,(R Z5294 u48 48),Z1104,Z1104⟩,⟨(R u7 Z1995 7),(R (R Z5821 u45 45) u48 48),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6996 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4979 u14 14),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1386,(R Z5404 u90 90),Z1386,Z1386⟩,⟨Z2486,Z6224,Z2486,Z2486⟩,⟨Z3527,Z7262,Z3527,Z3527⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5086 u84 84) u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1643,(R Z5524 u45 45),Z1643,Z1643⟩,⟨Z2651,(R Z6532 u24 24),Z2651,Z2651⟩,⟨Z3787,(R Z7566 u52 52),Z3787,Z3787⟩⟩,⟨⟨Z859,(R Z5193 u90 90),Z859,Z859⟩,⟨Z1833,(R (R Z5654 u38 38) u107 107),Z1833,Z1833⟩,⟨(R u121 Z2953 121),(R Z6840 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4199,(R (R Z7732 u24 24) u52 52),Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4914 u14 14) u48 48) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1125,(R Z5323 u90 90),Z1125,Z1125⟩,⟨(R u57 Z2099 57),Z5864,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3353,Z7102,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5004 u14 14) u38 38) u45 45),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1464,(R Z5434 u107 107),Z1464,Z1464⟩,⟨(R u57 Z2512 57),(R Z6342 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,(R Z7349 u24 24),Z3594,Z3594⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5107 u45 45) u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u1 Z1672 1),(R Z5561 u45 45),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6600,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3837,(R Z7594 u28 28),Z3837,Z3837⟩⟩,⟨⟨Z909,(R Z5214 u45 45),Z909,Z909⟩,⟨Z1857,(R Z5685 u45 45),Z1857,Z1857⟩,⟨(R u57 Z3020 57),Z6864,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4289 u90 90),(R Z7753 u28 28),(R Z4289 u90 90),(R Z4289 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4933 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5346 u90 90),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2209,Z6020,Z2209,Z2209⟩,⟨Z3413,Z7147,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5038 u14 14) u48 48),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1530 126),(R (R Z5457 u38 38) u48 48),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2560,Z6416,Z2560,Z2560⟩,⟨Z3647,(R Z7444 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5129 u84 84) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,(R Z5591 u48 48),Z1744,Z1744⟩,⟨Z2769,(R Z6710 u52 52),Z2769,Z2769⟩,⟨Z3883,(R Z7676 u52 52),Z3883,Z3883⟩⟩,⟨⟨Z958,(R Z5238 u107 107),Z958,Z958⟩,⟨(R (R Z1895 u38 38) u45 45),(R (R Z5726 u38 38) u45 45),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6890 u24 24),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R Z4387 u107 107),Z7779,(R Z4387 u107 107),(R Z4387 u107 107)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z4954 u14 14),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5371 u38 38) u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2332,Z6114,Z2332,Z2332⟩,⟨Z3489,(R (R Z7238 u24 24) u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5066 u48 48) u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1574 u23 23),Z5494,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2611,(R Z6498 u24 24),Z2611,Z2611⟩,⟨Z3716,(R (R Z7520 u24 24) u52 52),Z3716,Z3716⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5160 u84 84) u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1791,(R Z5623 u107 107),Z1791,Z1791⟩,⟨(R u63 Z2836 63),Z6810,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4115 u14 14),(R Z7708 u24 24),(R Z4115 u14 14),(R Z4115 u14 14)⟩⟩,⟨⟨Z1054,(R Z5263 u38 38),Z1054,Z1054⟩,⟨Z1962,(R (R Z5791 u45 45) u107 107),Z1962,Z1962⟩,⟨(R u126 Z3199 126),(R Z6930 u52 52),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R Z4479 u107 107),Z7814,(R Z4479 u107 107),(R Z4479 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4703,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,Z5301,Z1108,Z1108⟩,⟨(R u56 Z2036 56),(R Z5828 u45 45),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3321,Z7003,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4984 u14 14) u48 48),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1390,(R Z5413 u90 90),Z1390,Z1390⟩,⟨Z2490,Z6248,Z2490,Z2490⟩,⟨Z3534,(R Z7281 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5091 u38 38) u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1651,Z5530,Z1651,Z1651⟩,⟨Z2662,(R Z6542 u28 28),Z2662,Z2662⟩,⟨Z3805,(R Z7580 u24 24),Z3805,Z3805⟩⟩,⟨⟨Z873,(R (R Z5197 u38 38) u90 90),Z873,Z873⟩,⟨Z1845,(R Z5658 u38 38),Z1845,Z1845⟩,⟨(R u121 Z2957 121),(R (R Z6846 u28 28) u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4219 u107 107),(R Z7737 u28 28),(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4919 u14 14) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5329 u38 38) u90 90),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z5984,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3372,(R Z7119 u24 24),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5008 u14 14) u38 38),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5438,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2521 57),(R Z6360 u24 24),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3614,(R Z7400 u24 24),Z3614,Z3614⟩⟩,⟨⟨Z681,(R Z5111 u84 84),Z681,Z681⟩,⟨(R u65 Z1695 65),(R Z5567 u48 48),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,Z6644,Z2735,Z2735⟩,⟨Z3858,Z7608,Z3858,Z3858⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5220,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1861,Z5693,Z1861,Z1861⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6872 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨(R Z4299 u90 90),(R (R Z7761 u28 28) u52 52),(R Z4299 u90 90),(R Z4299 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4939 u14 14) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1244 57),(R (R Z5352 u38 38) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2215,Z6030,Z2215,Z2215⟩,⟨Z3427,Z7166,Z3427,Z3427⟩⟩,⟨⟨(R Z514 u12 12),(R Z5045 u14 14),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 Z1542 126),(R Z5462 u38 38),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6450 u24 24),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3661,(R Z7466 u52 52),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z716 7),(R Z5133 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,Z5596,Z1757,Z1757⟩,⟨(R u126 Z2806 126),(R Z6720 u24 24),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨(R Z4055 u14 14),(R (R Z7689 u24 24) u28 28),(R Z4055 u14 14),(R Z4055 u14 14)⟩⟩,⟨⟨(R (R (R Z992 u24 24) u28 28) u52 52),Z5243,(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨Z1905,(R (R Z5732 u38 38) u48 48),Z1905,Z1905⟩,⟨Z3115,Z6894,Z3115,Z3115⟩,⟨Z4407,(R Z7792 u52 52),Z4407,Z4407⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4960 u14 14),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1358,(R (R Z5385 u90 90) u107 107),Z1358,Z1358⟩,⟨(R Z2342 u110 110),(R Z6132 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3501,(R Z7245 u24 24),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z582 76),(R Z5071 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u87 Z1590 87),Z5504,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2632,(R Z6506 u24 24),Z2632,Z2632⟩,⟨Z3752,(R Z7526 u28 28),Z3752,Z3752⟩⟩,⟨⟨Z811,(R (R Z5168 u45 45) u84 84),Z811,Z811⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5628 u45 45),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),Z6825,(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩,⟨(R (R Z4127 u84 84) u90 90),(R Z7713 u24 24),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨(R u87 Z1062 87),(R (R Z5278 u48 48) u107 107),(R u87 Z1062 87),(R u87 Z1062 87)⟩,⟨(R Z1971 u110 110),(R (R Z5797 u48 48) u107 107),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3204 126),Z6947,(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R (R Z4527 u38 38) u48 48),Z7823,(R (R Z4527 u38 38) u48 48),(R (R Z4527 u38 38) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4905 u14 14) u84 84) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,(R Z5314 u90 90),Z1114,Z1114⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5839 u48 48),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3326,(R Z7025 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z336 7),(R Z4989 u14 14),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u76 Z1426 76),(R Z5423 u45 45),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2500,Z6268,Z2500,Z2500⟩,⟨Z3568,(R Z7292 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R Z625 u45 45),(R Z5096 u84 84),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1655,(R Z5537 u38 38),Z1655,Z1655⟩,⟨Z2694,(R Z6554 u28 28),Z2694,Z2694⟩,⟨Z3826,(R (R Z7586 u24 24) u52 52),Z3826,Z3826⟩⟩,⟨⟨Z878,(R Z5202 u90 90),Z878,Z878⟩,⟨Z1849,(R (R Z5673 u48 48) u107 107),Z1849,Z1849⟩,⟨(R u121 Z2961 121),Z6851,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4235,(R Z7743 u28 28),Z4235,Z4235⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4924 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5334 u90 90),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u42 Z2151 42),(R Z5992 u28 28),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3378,(R Z7124 u24 24),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5025 u14 14) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1484,(R Z5445 u107 107),Z1484,Z1484⟩,⟨(R u121 Z2538 121),Z6386,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3619,Z7428,Z3619,Z3619⟩⟩,⟨⟨Z689,(R (R Z5118 u84 84) u107 107),Z689,Z689⟩,⟨(R u65 Z1703 65),Z5573,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6664,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3862,(R Z7643 u28 28),Z3862,Z3862⟩⟩,⟨⟨Z919,(R Z5227 u45 45),Z919,Z919⟩,⟨Z1865,Z5700,Z1865,Z1865⟩,⟨(R u57 Z3034 57),Z6880,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4347,(R (R Z7766 u28 28) u52 52),Z4347,Z4347⟩⟩⟩,⟨⟨⟨Z157,(R (R (R Z4944 u14 14) u45 45) u90 90),Z157,Z157⟩,⟨(R u121 Z1276 121),(R Z5358 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2250,(R Z6060 u24 24),Z2250,Z2250⟩,⟨Z3443,Z7176,Z3443,Z3443⟩⟩,⟨⟨Z519,(R (R Z5057 u84 84) u90 90),Z519,Z519⟩,⟨Z1554,(R (R Z5481 u45 45) u48 48),Z1554,Z1554⟩,⟨Z2590,Z6468,Z2590,Z2590⟩,⟨Z3670,(R Z7491 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5140 u38 38) u45 45) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1763 u106 106),(R Z5602 u38 38),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u126 Z2818 126),(R Z6753 u24 24),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4071 u14 14),(R (R (R Z7695 u24 24) u28 28) u52 52),(R Z4071 u14 14),(R Z4071 u14 14)⟩⟩,⟨⟨Z1023,(R Z5250 u45 45),Z1023,Z1023⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5738 u38 38),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z3120,Z6898,Z3120,Z3120⟩,⟨(R Z4439 u45 45),(R Z7801 u52 52),(R Z4439 u45 45),(R Z4439 u45 45)⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4966 u14 14),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1369,(R (R Z5391 u45 45) u90 90),Z1369,Z1369⟩,⟨Z2401,Z6172,Z2401,Z2401⟩,⟨Z3510,(R Z7249 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5076 u84 84) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5513 u45 45),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2638 u52 52),(R Z6514 u24 24),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3763,(R Z7537 u52 52),Z3763,Z3763⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5174 u48 48) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1819,(R Z5634 u48 48),Z1819,Z1819⟩,⟨(R u57 Z2941 57),(R Z6831 u24 24),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4171 u84 84),(R Z7717 u24 24),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩,⟨⟨Z1076,(R Z5283 u107 107),Z1076,Z1076⟩,⟨(R Z1976 u110 110),(R Z5803 u107 107),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u63 Z3231 63),Z6975,(R u63 Z3231 63),(R u63 Z3231 63)⟩,⟨(R Z4547 u38 38),(R Z7832 u52 52),(R Z4547 u38 38),(R Z4547 u38 38)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4643 u45 45),(R Z7848 u52 52),(R u1 Z5 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5290 u45 45),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R (R Z5817 u45 45) u48 48),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3302 126),(R (R Z6990 u24 24) u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4973 u14 14),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1379,(R (R Z5399 u48 48) u90 90),Z1379,Z1379⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R Z6194 u28 28),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3521,(R Z7256 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5082 u84 84) u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1639,Z5519,Z1639,Z1639⟩,⟨Z2646,(R (R Z6526 u24 24) u52 52),Z2646,Z2646⟩,⟨Z3783,(R Z7555 u52 52),Z3783,Z3783⟩⟩,⟨⟨(R u65 Z851 65),(R Z5183 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,Z5643,Z1827,Z1827⟩,⟨(R u121 Z2950 121),(R (R Z6837 u24 24) u52 52),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4191 u90 90),(R (R Z7728 u24 24) u52 52),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z4910 u14 14) u38 38) u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1121,(R (R Z5320 u48 48) u90 90),Z1121,Z1121⟩,⟨Z2083,Z5853,Z2083,Z2083⟩,⟨Z3341,(R Z7093 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z387,(R Z4997 u14 14),Z387,Z387⟩,⟨Z1447,Z5429,Z1447,Z1447⟩,⟨(R Z2506 u110 110),(R Z6306 u24 24),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3589,Z7337,Z3589,Z3589⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5103 u84 84),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u1 Z1663 1),(R Z5554 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6584,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3832,(R Z7591 u28 28),Z3832,Z3832⟩⟩,⟨⟨Z884,Z5209,Z884,Z884⟩,⟨Z1854,(R Z5681 u45 45),Z1854,Z1854⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6859,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4263 u90 90),(R Z7750 u28 28),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4930 u14 14) u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5343 u90 90) u107 107),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2198,Z6012,Z2198,Z2198⟩,⟨Z3386,(R (R Z7135 u28 28) u52 52),Z3386,Z3386⟩⟩,⟨⟨Z440,(R (R Z5034 u14 14) u45 45),Z440,Z440⟩,⟨Z1497,Z5450,Z1497,Z1497⟩,⟨(R u121 Z2548 121),(R Z6408 u24 24),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,(R Z7441 u24 24),Z3642,Z3642⟩⟩,⟨⟨(R Z702 u110 110),(R Z5123 u84 84),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1735 u38 38),(R Z5587 u38 38),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2764,(R Z6694 u52 52),Z2764,Z2764⟩,⟨Z3880,(R Z7665 u52 52),Z3880,Z3880⟩⟩,⟨⟨Z941,Z5233,Z941,Z941⟩,⟨Z1871,(R (R Z5721 u38 38) u107 107),Z1871,Z1871⟩,⟨Z3071,Z6887,Z3071,Z3071⟩,⟨Z4371,Z7772,Z4371,Z4371⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4950 u14 14) u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1296,(R (R Z5367 u38 38) u90 90),Z1296,Z1296⟩,⟨(R u76 Z2287 76),(R Z6094 u52 52),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3471,(R Z7213 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5062 u38 38) u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u63 Z1566 63),(R Z5488 u48 48),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2607,Z6492,Z2607,Z2607⟩,⟨Z3696,(R Z7515 u24 24),Z3696,Z3696⟩⟩,⟨⟨(R (R (R Z781 u12 12) u14 14) u48 48),(R (R Z5146 u38 38) u84 84),(R (R (R Z781 u12 12) u14 14) u48 48),(R (R (R Z781 u12 12) u14 14) u48 48)⟩,⟨Z1787,(R Z5619 u107 107),Z1787,Z1787⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6804 u52 52),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨(R Z4103 u14 14),(R (R Z7703 u24 24) u52 52),(R Z4103 u14 14),(R Z4103 u14 14)⟩⟩,⟨⟨(R u87 Z1050 87),(R (R Z5260 u38 38) u45 45),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨Z1954,(R Z5748 u38 38),Z1954,Z1954⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6921 u24 24),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨(R Z4469 u38 38),(R Z7810 u52 52),(R Z4469 u38 38),(R Z4469 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4679,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1105,(R Z5296 u48 48),Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R Z5823 u45 45),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3317,(R Z6997 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4980 u14 14) u38 38),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1387,(R Z5406 u90 90),Z1387,Z1387⟩,⟨Z2487,(R Z6226 u52 52),Z2487,Z2487⟩,⟨Z3528,(R Z7263 u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u76 Z595 76),(R Z5088 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1646,(R Z5525 u48 48),Z1646,Z1646⟩,⟨Z2656,(R Z6534 u28 28),Z2656,Z2656⟩,⟨Z3789,(R Z7568 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z864,(R Z5194 u90 90),Z864,Z864⟩,⟨Z1836,(R (R Z5655 u38 38) u45 45),Z1836,Z1836⟩,⟨(R u121 Z2954 121),(R Z6841 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4203,(R Z7733 u28 28),Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4915 u14 14) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1126,(R Z5325 u90 90),Z1126,Z1126⟩,⟨(R u121 Z2126 121),Z5964,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3355,Z7112,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5005 u14 14) u38 38) u48 48),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5435 u45 45),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2515 57),Z6348,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3596,(R Z7357 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5108 u48 48) u84 84),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u65 Z1689 65),(R Z5562 u45 45),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6622 u52 52),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3839,(R (R Z7595 u28 28) u52 52),Z3839,Z3839⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5215 u48 48),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1858,(R Z5687 u48 48),Z1858,Z1858⟩,⟨(R u57 Z3021 57),Z6865,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4291 u90 90),(R (R Z7757 u28 28) u52 52),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4935 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,(R Z5347 u90 90),Z1235,Z1235⟩,⟨Z2210,(R Z6022 u52 52),Z2210,Z2210⟩,⟨Z3422,Z7153,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5040 u14 14) u48 48),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u126 Z1535 126),(R Z5458 u38 38),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6428,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3649,(R Z7445 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5130 u45 45) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1750,Z5592,Z1750,Z1750⟩,⟨Z2770,(R Z6712 u52 52),Z2770,Z2770⟩,⟨Z3884,Z7678,Z3884,Z3884⟩⟩,⟨⟨(R u87 Z961 87),(R Z5239 u45 45),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1897 u45 45),(R (R Z5727 u38 38) u45 45),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6891 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4391 u45 45),Z7787,(R Z4391 u45 45),(R Z4391 u45 45)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4955 u14 14) u38 38),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5382 u45 45) u90 90) u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2334,(R Z6126 u24 24),Z2334,Z2334⟩,⟨Z3495,(R Z7240 u24 24),Z3495,Z3495⟩⟩,⟨⟨(R u76 Z579 76),(R Z5067 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1580,Z5495,Z1580,Z1580⟩,⟨Z2612,(R Z6500 u24 24),Z2612,Z2612⟩,⟨Z3719,(R Z7521 u24 24),Z3719,Z3719⟩⟩,⟨⟨Z800,(R (R (R Z5165 u45 45) u48 48) u84 84),Z800,Z800⟩,⟨Z1794,(R (R Z5625 u45 45) u48 48),Z1794,Z1794⟩,⟨(R u87 Z2864 87),Z6814,(R u87 Z2864 87),(R u87 Z2864 87)⟩,⟨(R Z4121 u84 84),(R Z7709 u24 24),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩,⟨⟨Z1056,(R Z5264 u38 38),Z1056,Z1056⟩,⟨Z1963,(R (R Z5792 u45 45) u107 107),Z1963,Z1963⟩,⟨(R u126 Z3200 126),Z6931,(R u126 Z3200 126),(R u126 Z3200 126)⟩,⟨Z4495,(R Z7817 u52 52),Z4495,Z4495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4713,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1110,Z5305,Z1110,Z1110⟩,⟨(R u56 Z2049 56),(R Z5830 u45 45),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3323,(R Z7014 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z315 7),(R Z4985 u14 14),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1391,Z5419,Z1391,Z1391⟩,⟨Z2497,(R Z6252 u24 24),Z2497,Z2497⟩,⟨Z3563,Z7283,Z3563,Z3563⟩⟩,⟨⟨Z599,(R (R Z5093 u84 84) u107 107),Z599,Z599⟩,⟨Z1652,(R (R Z5534 u38 38) u45 45),Z1652,Z1652⟩,⟨Z2663,(R Z6548 u28 28),Z2663,Z2663⟩,⟨Z3806,(R Z7581 u24 24),Z3806,Z3806⟩⟩,⟨⟨Z875,(R (R Z5199 u90 90) u107 107),Z875,Z875⟩,⟨Z1846,(R Z5659 u38 38),Z1846,Z1846⟩,⟨(R u121 Z2958 121),(R Z6847 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4223 u45 45),(R (R Z7739 u28 28) u52 52),(R Z4223 u45 45),(R Z4223 u45 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4921 u14 14) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5331 u90 90) u107 107),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z5986 u24 24),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3373,(R Z7120 u24 24),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5010 u14 14) u38 38),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1473 u61 61),Z5439,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u57 Z2524 57),(R Z6362 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3615,(R Z7409 u52 52),Z3615,Z3615⟩⟩,⟨⟨Z683,(R Z5113 u84 84),Z683,Z683⟩,⟨(R u65 Z1698 65),(R Z5568 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6646 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3859,Z7623,Z3859,Z3859⟩⟩,⟨⟨(R Z915 u90 90),Z5222,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1862,Z5694,Z1862,Z1862⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6874,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨(R Z4307 u90 90),(R Z7762 u28 28),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4940 u14 14) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1245 57),(R (R Z5354 u90 90) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2242,Z6032,Z2242,Z2242⟩,⟨Z3428,(R Z7168 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R Z515 u12 12),(R Z5047 u14 14),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 Z1546 126),(R (R Z5474 u48 48) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6452 u24 24),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3663,(R Z7472 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z719 7),(R Z5134 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1759 u106 106),(R (R Z5599 u38 38) u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u126 Z2807 126),Z6725,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R (R Z4059 u14 14) u90 90),(R (R Z7690 u24 24) u28 28),(R (R Z4059 u14 14) u90 90),(R (R Z4059 u14 14) u90 90)⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5245,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1914,(R (R Z5733 u38 38) u48 48),Z1914,Z1914⟩,⟨Z3117,Z6895,Z3117,Z3117⟩,⟨Z4415,(R Z7796 u52 52),Z4415,Z4415⟩⟩⟩,⟨⟨⟨Z247,(R Z4961 u14 14),Z247,Z247⟩,⟨(R Z1363 u28 28),(R (R Z5386 u90 90) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2344 u110 110),(R Z6162 u52 52),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3503,(R (R Z7246 u24 24) u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5073 u84 84) u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5509,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R Z2634 u52 52),(R Z6508 u24 24),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3754,(R Z7527 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5170 u45 45) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R Z5630 u45 45),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R Z6827 u52 52),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩,⟨(R Z4135 u84 84),(R Z7714 u24 24),(R Z4135 u84 84),(R Z4135 u84 84)⟩⟩,⟨⟨(R u87 Z1064 87),(R Z5279 u107 107),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R Z1972 u110 110),(R (R Z5798 u48 48) u107 107),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z3206 126),(R Z6957 u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨(R Z4531 u38 38),Z7824,(R Z4531 u38 38),(R Z4531 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4906 u14 14) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1115,(R Z5315 u90 90),Z1115,Z1115⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5841 u48 48),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z3327,(R Z7032 u52 52),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4991 u14 14) u38 38),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1427,(R Z5424 u48 48),Z1427,Z1427⟩,⟨(R Z2501 u110 110),Z6272,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3570,(R Z7296 u24 24),Z3570,Z3570⟩⟩,⟨⟨Z631,(R Z5097 u84 84),Z631,Z631⟩,⟨Z1656,(R Z5538 u38 38),Z1656,Z1656⟩,⟨Z2695,(R (R Z6562 u28 28) u52 52),Z2695,Z2695⟩,⟨Z3827,(R Z7587 u24 24),Z3827,Z3827⟩⟩,⟨⟨Z879,(R Z5203 u90 90),Z879,Z879⟩,⟨Z1850,(R Z5674 u107 107),Z1850,Z1850⟩,⟨(R u121 Z2962 121),Z6852,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4239,(R Z7744 u28 28),Z4239,Z4239⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4925 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5336 u90 90),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z5996,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3380,(R (R Z7126 u24 24) u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5027 u14 14) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1487,(R Z5446 u45 45),Z1487,Z1487⟩,⟨(R u121 Z2541 121),(R Z6394 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,(R (R Z7434 u24 24) u28 28),Z3620,Z3620⟩⟩,⟨⟨Z692,(R (R Z5119 u45 45) u84 84),Z692,Z692⟩,⟨(R u65 Z1704 65),Z5575,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2748,(R Z6668 u52 52),Z2748,Z2748⟩,⟨Z3864,(R Z7647 u28 28),Z3864,Z3864⟩⟩,⟨⟨Z921,(R Z5228 u48 48),Z921,Z921⟩,⟨Z1866,Z5703,Z1866,Z1866⟩,⟨(R u121 Z3046 121),(R Z6883 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4351,(R Z7767 u28 28),Z4351,Z4351⟩⟩⟩,⟨⟨⟨Z160,(R (R (R Z4945 u14 14) u48 48) u90 90),Z160,Z160⟩,⟨(R u121 Z1277 121),(R Z5359 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u42 Z2256 42),(R Z6062 u28 28),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3446,Z7179,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z522 76),(R Z5058 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u63 Z1557 63),(R Z5482 u45 45),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2596,Z6472,Z2596,Z2596⟩,⟨Z3689,(R Z7499 u52 52),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5141 u38 38) u48 48) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1764 u106 106),(R Z5603 u38 38),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2821 u120 120),Z6756,(R Z2821 u120 120),(R Z2821 u120 120)⟩,⟨(R (R Z4079 u14 14) u38 38),(R (R Z7696 u24 24) u28 28),(R (R Z4079 u14 14) u38 38),(R (R Z4079 u14 14) u38 38)⟩⟩,⟨⟨Z1032,(R Z5251 u48 48),Z1032,Z1032⟩,⟨(R Z1922 u69 69),(R Z5739 u38 38),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z3121,(R Z6899 u52 52),Z3121,Z3121⟩,⟨Z4447,Z7803,Z4447,Z4447⟩⟩⟩,⟨⟨⟨Z290,(R Z4967 u14 14),Z290,Z290⟩,⟨Z1372,(R (R Z5392 u45 45) u90 90),Z1372,Z1372⟩,⟨(R (R Z2423 u45 45) u48 48),Z6184,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3512,(R Z7250 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5077 u38 38) u84 84) u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5514 u48 48),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2640,(R Z6516 u24 24),Z2640,Z2640⟩,⟨Z3775,(R Z7544 u52 52),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5176 u48 48) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R Z5636 u48 48),Z1820,Z1820⟩,⟨(R u57 Z2946 57),(R Z6832 u24 24),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4175 u84 84),(R (R Z7721 u24 24) u52 52),(R Z4175 u84 84),(R Z4175 u84 84)⟩⟩,⟨⟨Z1082,(R (R Z5285 u45 45) u48 48),Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R Z5805 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6976,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨(R Z4603 u107 107),Z7833,(R Z4603 u107 107),(R Z4603 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4651 u48 48),(R Z7851 u52 52),(R u1 Z6 1)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5292 u48 48),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R (R Z5818 u45 45) u48 48),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3303 126),(R Z6992 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4975 u14 14),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1381,(R (R Z5401 u48 48) u90 90),Z1381,Z1381⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),Z6212,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3522,Z7258,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5083 u84 84) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1640,(R Z5521 u38 38),Z1640,Z1640⟩,⟨Z2647,(R (R Z6528 u24 24) u52 52),Z2647,Z2647⟩,⟨Z3784,Z7560,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z854 65),(R Z5185 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1829,Z5645,Z1829,Z1829⟩,⟨(R u121 Z2951 121),(R Z6838 u24 24),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4195,(R Z7729 u24 24),Z4195,Z4195⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4912 u14 14) u84 84) u107 107),Z35,Z35⟩,⟨Z1123,(R Z5321 u90 90),Z1123,Z1123⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5855,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3351,(R Z7096 u24 24),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z389 1),(R Z4998 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1458,Z5431,Z1458,Z1458⟩,⟨Z2507,(R Z6308 u24 24),Z2507,Z2507⟩,⟨Z3591,Z7339,Z3591,Z3591⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5104 u38 38) u84 84),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u1 Z1666 1),(R (R Z5559 u45 45) u48 48),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6592,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3833,(R Z7592 u28 28),Z3833,Z3833⟩⟩,⟨⟨Z887,Z5210,Z887,Z887⟩,⟨Z1855,(R Z5682 u45 45),Z1855,Z1855⟩,⟨Z3018,(R Z6861 u52 52),Z3018,Z3018⟩,⟨(R (R Z4271 u38 38) u90 90),(R Z7751 u28 28),(R (R Z4271 u38 38) u90 90),(R (R Z4271 u38 38) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4931 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1177 87),(R (R Z5344 u45 45) u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2202,Z6014,Z2202,Z2202⟩,⟨Z3388,Z7140,Z3388,Z3388⟩⟩,⟨⟨(R u42 Z450 42),(R (R Z5036 u14 14) u48 48),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1498,Z5452,Z1498,Z1498⟩,⟨(R u121 Z2550 121),(R Z6410 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3644,(R (R Z7442 u24 24) u52 52),Z3644,Z3644⟩⟩,⟨⟨(R Z703 u110 110),(R Z5125 u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1739,(R Z5589 u107 107),Z1739,Z1739⟩,⟨Z2766,(R Z6702 u52 52),Z2766,Z2766⟩,⟨Z3881,(R Z7671 u52 52),Z3881,Z3881⟩⟩,⟨⟨(R Z943 u23 23),Z5235,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z5723 u38 38) u107 107),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6888,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨Z4375,Z7777,Z4375,Z4375⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4952 u14 14),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5368 u38 38) u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2288 76),Z6100,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3472,(R Z7216 u24 24),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5064 u84 84) u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u63 Z1569 63),(R Z5490 u48 48),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2608,(R (R Z6494 u24 24) u28 28),Z2608,Z2608⟩,⟨Z3708,(R Z7517 u24 24),Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z784 u12 12) u14 14) u48 48),(R (R (R Z5158 u48 48) u84 84) u107 107),(R (R (R Z784 u12 12) u14 14) u48 48),(R (R (R Z784 u12 12) u14 14) u48 48)⟩,⟨Z1788,(R Z5620 u107 107),Z1788,Z1788⟩,⟨(R u56 Z2831 56),(R Z6807 u24 24),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨(R Z4107 u14 14),(R Z7705 u24 24),(R Z4107 u14 14),(R Z4107 u14 14)⟩⟩,⟨⟨(R u87 Z1051 87),(R (R Z5261 u38 38) u48 48),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1957,(R (R (R Z5789 u45 45) u48 48) u107 107),Z1957,Z1957⟩,⟨(R u126 Z3195 126),Z6925,(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨(R Z4471 u38 38),Z7811,(R Z4471 u38 38),(R Z4471 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4687,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1106,Z5298,Z1106,Z1106⟩,⟨(R u7 Z1997 7),(R Z5824 u45 45),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3318,(R (R Z6999 u28 28) u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4982 u14 14) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1388,(R Z5408 u90 90),Z1388,Z1388⟩,⟨Z2488,Z6232,Z2488,Z2488⟩,⟨Z3530,(R Z7270 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u76 Z596 76),(R Z5089 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1649,Z5526,Z1649,Z1649⟩,⟨Z2660,(R Z6536 u28 28),Z2660,Z2660⟩,⟨Z3801,(R (R Z7578 u24 24) u28 28),Z3801,Z3801⟩⟩,⟨⟨Z866,(R Z5195 u90 90),Z866,Z866⟩,⟨(R Z1839 u52 52),(R (R Z5656 u38 38) u48 48),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2955 121),(R Z6843 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4205,(R Z7734 u28 28),Z4205,Z4205⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4916 u14 14) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1127,(R Z5327 u90 90),Z1127,Z1127⟩,⟨(R u121 Z2128 121),Z5968,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3357,Z7113,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5006 u14 14) u38 38),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5436 u48 48),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2516 57),Z6356,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3610,(R (R Z7360 u28 28) u52 52),Z3610,Z3610⟩⟩,⟨⟨Z679,(R Z5109 u84 84),Z679,Z679⟩,⟨(R u65 Z1692 65),(R Z5564 u45 45),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2719,(R Z6624 u52 52),Z2719,Z2719⟩,⟨Z3840,(R Z7596 u28 28),Z3840,Z3840⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5216,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1859,(R Z5689 u48 48),Z1859,Z1859⟩,⟨(R u57 Z3022 57),(R Z6867 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4295 u90 90),(R Z7759 u28 28),(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4937 u14 14) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1239 57),(R Z5348 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,(R Z6024 u52 52),Z2212,Z2212⟩,⟨Z3424,Z7163,Z3424,Z3424⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5042 u14 14),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u126 Z1536 126),(R Z5459 u38 38),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6440,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3651,(R (R Z7451 u28 28) u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5131 u48 48) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1751,Z5593,Z1751,Z1751⟩,⟨Z2771,Z6713,Z2771,Z2771⟩,⟨Z3886,(R Z7680 u52 52),Z3886,Z3886⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5240 u48 48),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1902,(R (R Z5728 u38 38) u45 45),Z1902,Z1902⟩,⟨Z3103,Z6892,Z3103,Z3103⟩,⟨Z4399,(R Z7789 u52 52),Z4399,Z4399⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4958 u14 14) u45 45),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1341,(R (R (R Z5383 u48 48) u90 90) u107 107),Z1341,Z1341⟩,⟨Z2336,(R Z6128 u24 24),Z2336,Z2336⟩,⟨Z3498,(R Z7241 u24 24),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z580 76),(R Z5068 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u87 Z1581 87),Z5497,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2613,(R Z6502 u24 24),Z2613,Z2613⟩,⟨Z3722,(R Z7522 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5166 u45 45) u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R Z5626 u45 45),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),Z6821,(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩,⟨(R Z4123 u84 84),(R (R Z7710 u24 24) u52 52),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨Z1058,(R Z5266 u38 38),Z1058,Z1058⟩,⟨Z1966,(R (R Z5794 u45 45) u107 107),Z1966,Z1966⟩,⟨(R u126 Z3201 126),(R Z6936 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨(R (R Z4519 u38 38) u107 107),(R Z7821 u52 52),(R (R Z4519 u38 38) u107 107),(R (R Z4519 u38 38) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4715,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1112,Z5308,Z1112,Z1112⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z5833 u45 45),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3324,Z7018,Z3324,Z3324⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4986 u14 14),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1392,(R Z5420 u38 38),Z1392,Z1392⟩,⟨Z2498,(R Z6256 u28 28),Z2498,Z2498⟩,⟨Z3564,(R Z7285 u52 52),Z3564,Z3564⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z5094 u45 45) u84 84),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1653,(R (R Z5535 u38 38) u48 48),Z1653,Z1653⟩,⟨Z2664,(R Z6550 u28 28),Z2664,Z2664⟩,⟨Z3809,(R Z7583 u24 24),Z3809,Z3809⟩⟩,⟨⟨Z876,(R (R Z5200 u45 45) u90 90),Z876,Z876⟩,⟨Z1847,(R Z5661 u38 38),Z1847,Z1847⟩,⟨(R u121 Z2959 121),Z6848,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4229,(R Z7740 u28 28),Z4229,Z4229⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4922 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5332 u45 45) u90 90),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z5988 u24 24),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z3375,(R Z7121 u24 24),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5021 u14 14) u45 45) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1475,Z5441,Z1475,Z1475⟩,⟨(R u57 Z2525 57),(R Z6364 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3616,(R Z7413 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z684,(R Z5115 u84 84),Z684,Z684⟩,⟨(R u65 Z1700 65),(R Z5570 u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6652,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3860,(R (R Z7633 u24 24) u28 28),Z3860,Z3860⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5223,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1863,Z5696,Z1863,Z1863⟩,⟨(R u57 Z3032 57),(R Z6876 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4319,(R (R Z7764 u28 28) u52 52),Z4319,Z4319⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4941 u14 14) u38 38) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5355 u45 45) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u42 Z2244 42),Z6056,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3430,(R Z7172 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R Z517 u12 12),(R Z5049 u14 14),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1547 u90 90),(R Z5476 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2587,(R Z6456 u28 28),Z2587,Z2587⟩,⟨Z3665,(R Z7484 u52 52),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z720 7),(R Z5136 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1760 u106 106),(R (R Z5600 u38 38) u45 45),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u126 Z2815 126),(R Z6737 u24 24),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4063 u14 14),(R (R Z7692 u24 24) u28 28),(R Z4063 u14 14),(R Z4063 u14 14)⟩⟩,⟨⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R Z5247 u38 38),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨(R (R Z1919 u69 69) u103 103),(R (R Z5734 u38 38) u48 48),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z3118,Z6896,Z3118,Z3118⟩,⟨(R Z4427 u38 38),Z7798,(R Z4427 u38 38),(R Z4427 u38 38)⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4962 u14 14),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1364 u28 28),(R (R Z5388 u90 90) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2345 u110 110),(R Z6164 u52 52),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3505,(R Z7247 u24 24),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5074 u84 84) u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1606,(R Z5510 u38 38),Z1606,Z1606⟩,⟨(R Z2635 u52 52),(R Z6510 u24 24),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3756,(R (R Z7529 u28 28) u52 52),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5172 u48 48) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z5632 u48 48),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R Z6829 u24 24) u28 28),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩,⟨(R Z4139 u84 84),(R Z7715 u24 24),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩,⟨⟨Z1067,(R Z5280 u107 107),Z1067,Z1067⟩,⟨(R Z1974 u110 110),(R (R Z5800 u48 48) u107 107),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3208 126),Z6959,(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨(R Z4535 u38 38),(R Z7825 u52 52),(R Z4535 u38 38),(R Z4535 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4907 u14 14) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1116,(R (R Z5316 u38 38) u90 90),Z1116,Z1116⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z5843 u48 48),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3333,(R Z7042 u24 24),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4993 u14 14) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u76 Z1430 76),Z5425,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2502 u110 110),Z6284,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3572,Z7298,Z3572,Z3572⟩⟩,⟨⟨Z632,(R Z5098 u84 84),Z632,Z632⟩,⟨Z1657,(R Z5540 u38 38),Z1657,Z1657⟩,⟨Z2700,(R Z6568 u28 28),Z2700,Z2700⟩,⟨Z3828,(R Z7588 u28 28),Z3828,Z3828⟩⟩,⟨⟨Z880,(R Z5204 u90 90),Z880,Z880⟩,⟨Z1851,(R Z5675 u107 107),Z1851,Z1851⟩,⟨(R u121 Z2963 121),Z6856,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4245,(R (R Z7746 u28 28) u52 52),Z4245,Z4245⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4926 u14 14) u38 38),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5338 u90 90),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6000,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3382,(R Z7127 u24 24),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5029 u14 14) u45 45) u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1490,(R Z5447 u48 48),Z1490,Z1490⟩,⟨(R u121 Z2542 121),Z6400,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,(R Z7436 u24 24),Z3632,Z3632⟩⟩,⟨⟨Z695,(R (R Z5120 u48 48) u84 84),Z695,Z695⟩,⟨Z1706,Z5577,Z1706,Z1706⟩,⟨Z2755,Z6672,Z2755,Z2755⟩,⟨Z3866,Z7661,Z3866,Z3866⟩⟩,⟨⟨Z926,Z5229,Z926,Z926⟩,⟨Z1868,(R (R (R Z5718 u38 38) u48 48) u107 107),Z1868,Z1868⟩,⟨(R u121 Z3048 121),Z6884,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4353,(R (R Z7768 u28 28) u52 52),Z4353,Z4353⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4946 u14 14) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u121 Z1279 121),(R Z5361 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2267 u12 12) u48 48),Z6068,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3449,Z7193,Z3449,Z3449⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R Z5059 u84 84),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R u63 Z1560 63),(R Z5483 u45 45),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2598,Z6476,Z2598,Z2598⟩,⟨Z3690,(R Z7502 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z758,(R (R Z5142 u38 38) u84 84),Z758,Z758⟩,⟨Z1765,(R Z5604 u38 38),Z1765,Z1765⟩,⟨Z2825,Z6759,Z2825,Z2825⟩,⟨(R (R Z4087 u14 14) u107 107),(R Z7697 u24 24),(R (R Z4087 u14 14) u107 107),(R (R Z4087 u14 14) u107 107)⟩⟩,⟨⟨(R Z1044 u23 23),Z5252,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5741 u38 38),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z3123,Z6900,Z3123,Z3123⟩,⟨Z4451,Z7804,Z4451,Z4451⟩⟩⟩,⟨⟨⟨Z291,(R (R Z4968 u14 14) u38 38),Z291,Z291⟩,⟨Z1373,(R (R Z5393 u45 45) u90 90),Z1373,Z1373⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),Z6188,(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,⟨Z3515,(R Z7252 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1634,Z5515,Z1634,Z1634⟩,⟨Z2642,(R Z6518 u24 24),Z2642,Z2642⟩,⟨Z3776,Z7545,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z843 65),(R Z5178 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,Z5638,Z1822,Z1822⟩,⟨(R u57 Z2947 57),(R Z6833 u24 24),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4181 u84 84),(R Z7723 u24 24),(R Z4181 u84 84),(R Z4181 u84 84)⟩⟩,⟨⟨(R (R Z1097 u24 24) u30 30),(R Z5286 u45 45),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u7 Z1984 7),(R Z5807 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6981,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨(R Z4627 u45 45),Z7834,(R Z4627 u45 45),(R Z4627 u45 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4655 u48 48),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1103,(R Z5293 u48 48),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R (R Z5819 u45 45) u48 48),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3306 126),(R Z6993 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4977 u14 14),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1384,(R Z5403 u90 90),Z1384,Z1384⟩,⟨Z2485,Z6218,Z2485,Z2485⟩,⟨Z3524,Z7261,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5084 u84 84) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1641,(R Z5523 u107 107),Z1641,Z1641⟩,⟨Z2649,(R Z6530 u24 24),Z2649,Z2649⟩,⟨Z3786,(R Z7562 u52 52),Z3786,Z3786⟩⟩,⟨⟨(R u65 Z856 65),(R Z5188 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,Z5648,Z1831,Z1831⟩,⟨(R u121 Z2952 121),(R Z6839 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4197,(R Z7731 u24 24),Z4197,Z4197⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4913 u14 14) u45 45) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1124,(R Z5322 u90 90),Z1124,Z1124⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5858,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z3352,(R Z7097 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z392 1),(R Z5000 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,(R Z5432 u38 38),Z1461,Z1461⟩,⟨(R u57 Z2509 57),Z6328,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,(R Z7346 u24 24),Z3593,Z3593⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5106 u84 84) u107 107),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u1 Z1669 1),(R Z5560 u45 45),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2716 u84 84),(R Z6596 u52 52),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3835,(R Z7593 u28 28),Z3835,Z3835⟩⟩,⟨⟨Z897,(R Z5211 u38 38),Z897,Z897⟩,⟨Z1856,(R Z5683 u45 45),Z1856,Z1856⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6862,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R (R Z4283 u45 45) u90 90),(R (R Z7752 u28 28) u52 52),(R (R Z4283 u45 45) u90 90),(R (R Z4283 u45 45) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4932 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1210 87),(R (R Z5345 u48 48) u90 90),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2207,Z6016,Z2207,Z2207⟩,⟨Z3390,(R Z7143 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R (R Z5037 u14 14) u48 48),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1499,(R (R Z5456 u38 38) u45 45),Z1499,Z1499⟩,⟨(R u121 Z2551 121),(R Z6412 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3645,(R Z7443 u24 24),Z3645,Z3645⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5127 u38 38) u84 84),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1741,(R Z5590 u45 45),Z1741,Z1741⟩,⟨Z2767,Z6708,Z2767,Z2767⟩,⟨Z3882,Z7674,Z3882,Z3882⟩⟩,⟨⟨(R u87 Z954 87),(R Z5236 u38 38),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R Z1894 u38 38),(R (R (R Z5725 u38 38) u45 45) u48 48),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6889,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4379 u38 38),Z7778,(R Z4379 u38 38),(R Z4379 u38 38)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4953 u14 14),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5369 u38 38) u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6108,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3475,(R Z7217 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5065 u45 45) u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u63 Z1572 63),(R Z5492 u48 48),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2610,(R (R Z6496 u24 24) u28 28),Z2610,Z2610⟩,⟨Z3712,(R Z7518 u24 24),Z3712,Z3712⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5159 u84 84) u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1790,(R Z5621 u107 107),Z1790,Z1790⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z6808 u28 28),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,⟨(R Z4113 u14 14),(R Z7707 u24 24),(R Z4113 u14 14),(R Z4113 u14 14)⟩⟩,⟨⟨(R u87 Z1053 87),(R Z5262 u38 38),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z1960,(R (R Z5790 u45 45) u107 107),Z1960,Z1960⟩,⟨(R u126 Z3197 126),Z6926,(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R Z4477 u107 107),(R Z7813 u52 52),(R Z4477 u107 107),(R Z4477 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4695,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1107,Z5299,Z1107,Z1107⟩,⟨Z2030,(R Z5826 u45 45),Z2030,Z2030⟩,⟨Z3319,(R Z7000 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4983 u14 14) u45 45),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1389,(R Z5410 u90 90),Z1389,Z1389⟩,⟨Z2489,Z6244,Z2489,Z2489⟩,⟨Z3531,(R Z7276 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z597 76),(R Z5090 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1650,Z5528,Z1650,Z1650⟩,⟨Z2661,(R Z6538 u28 28),Z2661,Z2661⟩,⟨Z3803,(R Z7579 u24 24),Z3803,Z3803⟩⟩,⟨⟨Z868,(R Z5196 u90 90),Z868,Z868⟩,⟨(R Z1842 u52 52),(R Z5657 u38 38),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2956 121),(R Z6844 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4211 u38 38),(R Z7736 u28 28),(R Z4211 u38 38),(R Z4211 u38 38)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4917 u14 14) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1128,(R Z5328 u90 90),Z1128,Z1128⟩,⟨(R (R Z2131 u106 106) u107 107),Z5980,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3359,(R (R Z7118 u24 24) u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5007 u14 14) u38 38),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5437,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),(R Z6358 u24 24),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,Z7379,Z3613,Z3613⟩⟩,⟨⟨Z680,(R Z5110 u84 84),Z680,Z680⟩,⟨(R u65 Z1694 65),(R Z5566 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2732,Z6632,Z2732,Z2732⟩,⟨Z3854,Z7607,Z3854,Z3854⟩⟩,⟨⟨(R Z913 u84 84),Z5218,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1860,(R Z5691 u48 48),Z1860,Z1860⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6870,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨(R Z4297 u90 90),(R Z7760 u28 28),(R Z4297 u90 90),(R Z4297 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4938 u14 14) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5350 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2213,Z6028,Z2213,Z2213⟩,⟨Z3425,(R Z7165 u52 52),Z3425,Z3425⟩⟩,⟨⟨Z493,(R Z5043 u14 14),Z493,Z493⟩,⟨(R u126 Z1541 126),(R Z5460 u38 38),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6448,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3654,(R Z7459 u52 52),Z3654,Z3654⟩⟩,⟨⟨(R u7 Z714 7),(R Z5132 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1754,Z5594,Z1754,Z1754⟩,⟨(R u126 Z2803 126),Z6719,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R (R Z4051 u14 14) u84 84),(R (R Z7688 u24 24) u28 28),(R (R Z4051 u14 14) u84 84),(R (R Z4051 u14 14) u84 84)⟩⟩,⟨⟨Z973,Z5241,Z973,Z973⟩,⟨Z1903,(R (R Z5730 u38 38) u45 45),Z1903,Z1903⟩,⟨Z3114,Z6893,Z3114,Z3114⟩,⟨Z4403,Z7791,Z4403,Z4403⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4959 u14 14) u48 48),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1355,(R (R Z5384 u90 90) u107 107),Z1355,Z1355⟩,⟨Z2339,(R Z6130 u28 28),Z2339,Z2339⟩,⟨Z3500,(R Z7244 u24 24),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z581 76),(R Z5069 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u87 Z1584 87),Z5501,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2625,(R Z6504 u24 24),Z2625,Z2625⟩,⟨Z3729,(R Z7524 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R Z5167 u45 45) u84 84),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5627 u45 45),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6823,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨(R (R Z4125 u84 84) u90 90),(R Z7711 u24 24),(R (R Z4125 u84 84) u90 90),(R (R Z4125 u84 84) u90 90)⟩⟩,⟨⟨(R u87 Z1060 87),(R (R Z5277 u45 45) u107 107),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨Z1969,(R (R Z5796 u48 48) u107 107),Z1969,Z1969⟩,⟨(R u126 Z3203 126),Z6940,(R u126 Z3203 126),(R u126 Z3203 126)⟩,⟨(R (R Z4523 u38 38) u45 45),Z7822,(R (R Z4523 u38 38) u45 45),(R (R Z4523 u38 38) u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4904 u14 14) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1113,(R Z5313 u90 90),Z1113,Z1113⟩,⟨Z2067,(R Z5838 u48 48),Z2067,Z2067⟩,⟨Z3325,Z7023,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z335 7),(R Z4987 u14 14),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1393,(R Z5422 u107 107),Z1393,Z1393⟩,⟨Z2499,Z6260,Z2499,Z2499⟩,⟨Z3566,(R Z7288 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R (R Z5095 u48 48) u84 84),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨Z1654,(R Z5536 u38 38),Z1654,Z1654⟩,⟨Z2665,(R Z6552 u28 28),Z2665,Z2665⟩,⟨Z3823,(R Z7584 u24 24),Z3823,Z3823⟩⟩,⟨⟨Z877,(R (R Z5201 u48 48) u90 90),Z877,Z877⟩,⟨Z1848,(R (R Z5672 u45 45) u107 107),Z1848,Z1848⟩,⟨(R u121 Z2960 121),Z6849,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4231,(R Z7741 u28 28),Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4923 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5333 u48 48) u90 90),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z5990 u28 28),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z3376,(R Z7123 u24 24),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5024 u14 14) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1478,(R Z5443 u38 38),Z1478,Z1478⟩,⟨(R u121 Z2535 121),Z6370,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3617,Z7418,Z3617,Z3617⟩⟩,⟨⟨Z686,(R (R Z5116 u38 38) u84 84),Z686,Z686⟩,⟨(R u65 Z1701 65),Z5572,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6656,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3861,(R (R Z7641 u24 24) u52 52),Z3861,Z3861⟩⟩,⟨⟨Z917,(R Z5224 u38 38),Z917,Z917⟩,⟨Z1864,Z5698,Z1864,Z1864⟩,⟨(R u57 Z3033 57),(R Z6879 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4345,(R Z7765 u28 28),Z4345,Z4345⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4943 u14 14) u90 90) u107 107),Z141,Z141⟩,⟨(R u121 Z1274 121),(R Z5357 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u42 Z2245 42),(R Z6058 u24 24),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3441,Z7173,Z3441,Z3441⟩⟩,⟨⟨(R Z518 u12 12),(R Z5052 u14 14),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1553,(R Z5479 u107 107),Z1553,Z1553⟩,⟨Z2589,Z6460,Z2589,Z2589⟩,⟨Z3668,(R Z7490 u24 24),Z3668,Z3668⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5139 u38 38) u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1762 u106 106),(R (R Z5601 u38 38) u48 48),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2816 126),Z6743,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4067 u14 14),(R (R Z7693 u24 24) u28 28),(R Z4067 u14 14),(R Z4067 u14 14)⟩⟩,⟨⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R Z5249 u107 107),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨(R (R Z1920 u69 69) u103 103),(R (R Z5736 u38 38) u48 48),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z3119,Z6897,Z3119,Z3119⟩,⟨(R Z4435 u107 107),Z7799,(R Z4435 u107 107),(R Z4435 u107 107)⟩⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z4964 u14 14),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z1365 u28 28),(R (R (R Z5390 u45 45) u48 48) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2346 u110 110),Z6168,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3509,(R Z7248 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5075 u84 84) u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5512 u107 107),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u52 52),(R Z6512 u24 24),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3757,(R Z7530 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5173 u48 48) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,(R Z5633 u48 48),Z1818,Z1818⟩,⟨(R u57 Z2939 57),(R Z6830 u24 24),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4165 u84 84),(R (R Z7716 u24 24) u52 52),(R Z4165 u84 84),(R Z4165 u84 84)⟩⟩,⟨⟨(R Z1074 u69 69),(R Z5281 u107 107),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z1975 u110 110),(R Z5802 u107 107),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6961 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,⟨(R Z4539 u38 38),(R Z7828 u52 52),(R Z4539 u38 38),(R Z4539 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4908 u14 14) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1118,(R (R Z5318 u90 90) u107 107),Z1118,Z1118⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5845 u48 48),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z3335,(R Z7084 u24 24),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4994 u14 14) u45 45),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u76 Z1439 76),Z5426,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2503 u110 110),Z6292,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3575,(R Z7322 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z635,(R Z5100 u84 84),Z635,Z635⟩,⟨Z1658,(R (R Z5551 u45 45) u107 107),Z1658,Z1658⟩,⟨Z2706,Z6576,Z2706,Z2706⟩,⟨Z3829,(R Z7589 u28 28),Z3829,Z3829⟩⟩,⟨⟨Z881,(R Z5206 u90 90),Z881,Z881⟩,⟨Z1852,(R Z5676 u107 107),Z1852,Z1852⟩,⟨(R u121 Z2964 121),Z6857,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4247,(R Z7747 u28 28),Z4247,Z4247⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4928 u14 14) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5340 u90 90),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2194,Z6004,Z2194,Z2194⟩,⟨Z3384,(R Z7128 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5030 u14 14) u45 45),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1495,Z5448,Z1495,Z1495⟩,⟨(R u121 Z2544 121),Z6404,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3633,(R Z7437 u24 24),Z3633,Z3633⟩⟩,⟨⟨(R Z700 u110 110),(R Z5121 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1712,Z5579,Z1712,Z1712⟩,⟨Z2758,(R Z6682 u52 52),Z2758,Z2758⟩,⟨Z3868,Z7662,Z3868,Z3868⟩⟩,⟨⟨(R Z938 u23 23),Z5230,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1869,(R (R Z5719 u38 38) u107 107),Z1869,Z1869⟩,⟨(R u121 Z3059 121),Z6885,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4355,Z7769,Z4355,Z4355⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4947 u14 14) u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u121 Z1280 121),(R (R (R Z5365 u38 38) u45 45) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2285,Z6080,Z2285,Z2285⟩,⟨Z3469,(R Z7200 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z573 76),(R Z5060 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u63 Z1563 63),(R Z5484 u45 45),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2599,Z6484,Z2599,Z2599⟩,⟨Z3691,(R (R Z7512 u24 24) u28 28),Z3691,Z3691⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R Z5143 u38 38) u84 84),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1773,(R Z5606 u38 38),Z1773,Z1773⟩,⟨(R u56 Z2826 56),(R Z6768 u24 24),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨(R (R Z4091 u14 14) u45 45),(R Z7698 u24 24),(R (R Z4091 u14 14) u45 45),(R (R Z4091 u14 14) u45 45)⟩⟩,⟨⟨(R Z1046 u23 23),Z5254,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1951,(R Z5743 u38 38),Z1951,Z1951⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6919,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,⟨Z4455,(R Z7806 u52 52),Z4455,Z4455⟩⟩⟩,⟨⟨⟨Z292,(R (R Z4971 u14 14) u45 45),Z292,Z292⟩,⟨Z1375,(R (R Z5395 u45 45) u90 90),Z1375,Z1375⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z6190 u24 24),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3517,(R Z7253 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5080 u45 45) u84 84) u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1637,Z5516,Z1637,Z1637⟩,⟨Z2644,(R Z6520 u24 24),Z2644,Z2644⟩,⟨Z3778,(R Z7550 u52 52),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z845 65),(R Z5179 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,Z5639,Z1823,Z1823⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6834 u24 24),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4183 u84 84),(R (R Z7725 u24 24) u52 52),(R Z4183 u84 84),(R Z4183 u84 84)⟩⟩,⟨⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5287 u45 45),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z5809 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6982 u24 24) u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨(R Z4631 u45 45),(R Z7844 u52 52),(R Z4631 u45 45),(R Z4631 u45 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37623 ok37623)
