import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s23144 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15301640203) (lf 155653) (lf 155653)) (node (lf 58827831877675) (lf 1026943867054456884) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728659) (lf 1103492972131467326) (lf 1728659) (lf 1728659)) (node (lf 3293461) (lf 7969930296323065118788) (lf 3293461) (lf 3293461))) (node (node (lf 1663115) (lf 1116978477548388380) (lf 1663115) (lf 1663115)) (node (lf 12953460909) (lf 116556688949306) (lf 12953460909) (lf 12953460909)) (node (lf 15101304989) (lf 7969885227341442498568) (lf 15101304989) (lf 15101304989)) (lf 3342661)) (node (node (lf 14295474325) (lf 8456192040) (lf 14295474325) (lf 14295474325)) (node (lf 864796144030826654) (lf 16643981418) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136354878750920) (lf 7969732112650693017622) (lf 136354878750920) (lf 136354878750920)) (lf 3416479)) (node (node (lf 12819095703) (lf 8265042159511796252716) (lf 12819095703) (lf 12819095703)) (node (lf 114912455614661) (lf 1103472078725873686) (lf 114912455614661) (lf 114912455614661)) (node (lf 1040503) (lf 8191210143922015158310) (lf 1040503) (lf 1040503)) (lf 100059182432267))) (node (node (node (lf 1335443) (lf 1035951068658057312) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 1035927976698921014) (lf 59926403915789) (lf 59926403915789)) (node (lf 9002984002601856041108) (lf 1103512764549021776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3309863)) (node (node (lf 1302673) (lf 8265096193911231774748) (lf 1302673) (lf 1302673)) (node (lf 1387172460461588500) (lf 12885770304) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101321433) (lf 7010528436916257636364) (lf 15101321433) (lf 15101321433)) (lf 3391829)) (node (node (lf 1777815) (lf 1008922871206674472) (lf 1777815) (lf 1777815)) (node (lf 5033730115) (lf 1035951066711900256) (lf 5033730115) (lf 5033730115)) (node (lf 61030076833871) (lf 7453223280784909303834) (lf 61030076833871) (lf 61030076833871)) (lf 1105931)) (node (node (lf 2886000675) (lf 8486511174787770613804) (lf 2886000675) (lf 2886000675)) (node (lf 14564270217) (lf 1103478676735262756) (lf 14564270217) (lf 14564270217)) (node (lf 1121531563521802424) (lf 7969849217236121141290) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 864791193073483830))) (node (node (node (lf 11074084997) (lf 774704900767809564) (lf 11074084997) (lf 11074084997)) (node (lf 8707655931444491223180) (lf 12214681654) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8120901717) (lf 7969669054559328321544) (lf 8120901717) (lf 8120901717)) (lf 3244337)) (node (node (lf 5435957257) (lf 94561892663336) (lf 5435957257) (lf 5435957257)) (node (lf 9076626847213796245654) (lf 125357748158536) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 13134604257418382426180) (lf 7969876222341210996748) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3375461)) (node (node (lf 85231410240267290920763402) (lf 819749693805723692) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377215173) (lf 1103473177297993736) (lf 125908377215173) (lf 125908377215173)) (node (lf 974899) (lf 828759099465662500) (lf 974899) (lf 974899)) (lf 9060122664)) (node (node (lf 29140078370853) (lf 105557411708980) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449731143) (lf 1103489671985922086) (lf 7449731143) (lf 7449731143)) (node (lf 14093884496544902529086) (lf 891817192172601406) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 475147))) (node (node (node (lf 1368199) (lf 819740897712701468) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 105560230330426) (lf 11879702695) (lf 11879702695)) (node (lf 1117015867454554312) (lf 855785093397463048) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3506491)) (node (node (lf 10134659219) (lf 125351036878888) (lf 10134659219) (lf 10134659219)) (node (lf 105565801250972) (lf 125358553464916) (lf 105565801250972) (lf 105565801250972)) (node (lf 13208400238163494748198) (lf 7305703368091958116372) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3482023)) (node (node (lf 12684861581) (lf 819749698637578284) (lf 12684861581) (lf 12684861581)) (node (lf 1035941177349128326) (lf 1103489670241091596) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859763) (lf 7969885242734605287460) (lf 1859763) (lf 1859763)) (lf 126452897726504)) (node (node (lf 88859811120682653817520134) (lf 954873077803057204) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1513262256791076880) (lf 1103492971191943216) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 3260681) (lf 1071967774337515594) (lf 3260681) (lf 3260681)) (lf 1008911876090232843)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16643981323) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 783720904639398026) (lf 123153758814260) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48933972254741) (lf 1103492972534120516) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293463) (lf 8191327255104513048646) (lf 3293463) (lf 3293463))) (node (node (lf 9887652990688889487364) (lf 7822284264148849655836) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466419) (lf 126452293746746) (lf 1466419) (lf 1466419)) (node (lf 8523620447) (lf 8781623031379431981064) (lf 8523620447) (lf 8523620447)) (lf 3424585)) (node (node (lf 3691175955) (lf 105560230330408) (lf 3691175955) (lf 3691175955)) (node (lf 21475369022) (lf 9150593983432754987092) (lf 21475369022) (lf 21475369022)) (node (lf 109412288176133265261609002) (lf 7969741119849947774998) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539325)) (node (node (lf 15100797085) (lf 123156845821996) (lf 15100797085) (lf 15100797085)) (node (lf 119311039013063) (lf 1103489670912180246) (lf 119311039013063) (lf 119311039013063)) (node (lf 974903) (lf 7969930279830390702118) (lf 974903) (lf 974903)) (lf 109960223064116))) (node (node (node (lf 872488965) (lf 123153758814219) (lf 872488965) (lf 872488965)) (node (lf 11068532857727317475340) (lf 8412580088802280210486) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6376071191) (lf 5534689829625983565832) (lf 6376071191) (lf 6376071191)) (lf 3162411)) (node (node (lf 1302663) (lf 954848891365916700) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578662) (lf 8412670166292385923136) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272273) (lf 828759097855049740) (lf 15101272273) (lf 15101272273)) (lf 3539285)) (node (node (lf 1220745) (lf 1117009263874179112) (lf 1220745) (lf 1220745)) (node (lf 13624713411) (lf 123153758896224) (lf 13624713411) (lf 13624713411)) (node (lf 16040911055) (lf 7453250302382673575962) (lf 16040911055) (lf 16040911055)) (lf 774704900767711243)) (node (node (lf 11476967587) (lf 9150611975841031946284) (lf 11476967587) (lf 11476967587)) (node (lf 12175328513094792527882) (lf 1103489671851704356) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1007725) (lf 855785096081817648) (lf 1007725) (lf 1007725)) (lf 12214919222))) (node (node (node (lf 13221601413) (lf 954848888546983964) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 954863185017077814) (lf 1433647) (lf 1433647)) (node (lf 53332287332425) (lf 7305649318299359805448) (lf 53332287332425) (lf 53332287332425)) (lf 3391797)) (node (node (lf 11879456909) (lf 954857684640038952) (lf 11879456909) (lf 11879456909)) (node (lf 136902151184567) (lf 13422805064) (lf 136902151184567) (lf 136902151184567)) (node (lf 13134604257418382180388) (lf 7969930265536739541004) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3506533)) (node (node (lf 1286173) (lf 11543150636) (lf 1286173) (lf 1286173)) (node (lf 8412670170696942895236) (lf 1103490769484300296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 811091) (lf 7969786163542802956324) (lf 811091) (lf 811091)) (lf 9060171816)) (node (node (lf 55528894275589) (lf 125351036928052) (lf 55528894275589) (lf 55528894275589)) (node (lf 14966989007) (lf 1103500667102363686) (lf 14966989007) (lf 14966989007)) (node (lf 3187075) (lf 1071961177267748926) (lf 3187075) (lf 3187075)) (lf 125351036928011))) (node (node (node (lf 40134926016521) (lf 1008892084880834588) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819226795) (lf 1008916274136809530) (lf 12819226795) (lf 12819226795)) (node (lf 122060556353690) (lf 936849886690279432) (lf 122060556353690) (lf 122060556353690)) (lf 3375425)) (node (node (lf 12013756563) (lf 100059450884136) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956091) (lf 14228111444) (lf 69823350956091) (lf 69823350956091)) (node (lf 16040911015) (lf 7305793440084505690132) (lf 16040911015) (lf 16040911015)) (lf 3252619)) (node (node (lf 4228112411) (lf 954857684640153644) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 1103503963892465676) (lf 40136939708425) (lf 40136939708425)) (node (lf 958565) (lf 828759099599880230) (lf 958565) (lf 958565)) (lf 8456044555)) (node (node (lf 1035923583015338118) (lf 109959619084340) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101206729) (lf 134702926594110) (lf 15101206729) (lf 15101206729)) (node (lf 3195149) (lf 999917876880851032) (lf 3195149) (lf 3195149)) (lf 13422878792)))) (node (node (node (node (lf 1335429) (lf 1008922873824018516) (lf 1335429) (lf 1335429)) (node (lf 95668988559498) (lf 126452293746740) (lf 95668988559498) (lf 95668988559498)) (node (lf 102762974726246480931749908) (lf 1103496271203270726) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3391773)) (node (node (lf 774698310208405636) (lf 8265042150715703230492) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959873587) (lf 109964048269376) (lf 3959873587) (lf 3959873587)) (node (lf 53332690051161) (lf 7453178237092054122508) (lf 53332690051161) (lf 53332690051161)) (lf 3195211)) (node (node (lf 12282159251) (lf 1117002666804314152) (lf 12282159251) (lf 12282159251)) (node (lf 12953575601) (lf 1026937271729553492) (lf 12953575601) (lf 12953575601)) (node (lf 7315742821) (lf 936849887629803542) (lf 7315742821) (lf 7315742821)) (lf 3441023)) (node (node (lf 1843357) (lf 136350985551916) (lf 1843357) (lf 1843357)) (node (lf 13490512009) (lf 1103500666028621846) (lf 13490512009) (lf 13490512009)) (node (lf 2039929) (lf 7969786166841337839658) (lf 2039929) (lf 2039929)) (lf 125353386082356))) (node (node (node (lf 1409392645) (lf 1117018059967332363) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 8265042165009354391606) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375923735) (lf 7674512142180183867400) (lf 6375923735) (lf 6375923735)) (lf 3309867)) (node (node (lf 1695903) (lf 1008892086894460956) (lf 1695903) (lf 1695903)) (node (lf 105015777091735) (lf 1026926275271098432) (lf 105015777091735) (lf 105015777091735)) (node (lf 7181475939) (lf 909828289194442764) (lf 7181475939) (lf 7181475939)) (lf 3490135)) (node (node (lf 14563844233) (lf 1117015860944044072) (lf 14563844233) (lf 14563844233)) (node (lf 14161600707) (lf 125352782151780) (lf 14161600707) (lf 14161600707)) (node (lf 1958065) (lf 7453340374375221149722) (lf 1958065) (lf 1958065)) (lf 10469212171)) (node (node (lf 12013854883) (lf 1116987273641803820) (lf 12013854883) (lf 12013854883)) (node (lf 5436465227) (lf 1103500666968145956) (lf 5436465227) (lf 5436465227)) (node (lf 2007261) (lf 972878686393663536) (lf 2007261) (lf 2007261)) (lf 1026920777309929483))) (node (node (node (lf 7231862348606289805445) (lf 1116978477548240924) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449485359) (lf 8486529194683838267446) (lf 7449485359) (lf 7449485359)) (node (lf 123709622493385) (lf 7305658325498614562824) (lf 123709622493385) (lf 123709622493385)) (lf 3522869)) (node (node (lf 14026940553) (lf 94565113888808) (lf 14026940553) (lf 14026940553)) (node (lf 34638576050203) (lf 8412724213885960978504) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369543845) (lf 8191029990041315360788) (lf 15369543845) (lf 15369543845)) (lf 3457383)) (node (node (lf 10478164980977407000588) (lf 1116987273641361452) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 6912811079) (lf 1103512759717183496) (lf 6912811079) (lf 6912811079)) (node (lf 2023669) (lf 909828290805055524) (lf 2023669) (lf 2023669)) (lf 1105960)) (node (node (lf 125355869642914) (lf 12885426228) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972615) (lf 134702523826218) (lf 14966972615) (lf 14966972615)) (node (lf 3285391) (lf 999906881764573252) (lf 3285391) (lf 3285391)) (lf 136347495383051))) (node (node (node (lf 900799099506311300) (lf 7822239228152575868956) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040583343) (lf 15301640250) (lf 16040583343) (lf 16040583343)) (node (lf 1810525) (lf 7231979435594699227144) (lf 1810525) (lf 1810525)) (lf 3506497)) (node (node (lf 29139004465171) (lf 1035927976698888232) (lf 29139004465171) (lf 29139004465171)) (node (lf 69823350956063) (lf 136354475212896) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892581) (lf 7969885233938512265236) (lf 1892581) (lf 1892581)) (lf 3449251)) (node (node (lf 6375858207) (lf 94566456180780) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852101) (lf 1103472078591655956) (lf 48933703852101) (lf 48933703852101)) (node (lf 2007269) (lf 882806693175001126) (lf 2007269) (lf 2007269)) (lf 864785690750451723)) (node (node (lf 26940786663461) (lf 15435874356) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728595) (lf 114361558278224) (lf 1728595) (lf 1728595)) (node (lf 3211535) (lf 7969876249829001691198) (lf 3211535) (lf 3211535)) (lf 1026930675263766600)))) (node (node (node (node (lf 1597575) (lf 1117009264881107028) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 900819985864540214) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307415701) (lf 1103496271471706186) (lf 119311307415701) (lf 119311307415701)) (lf 3178789)) (node (node (lf 385055) (lf 126454307012636) (lf 385055) (lf 385055)) (node (lf 100067571941522) (lf 116561118134336) (lf 100067571941522) (lf 100067571941522)) (node (lf 1585320401457315920) (lf 828753600296828940) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211601)) (node (node (lf 12416376981) (lf 15435874344) (lf 12416376981) (lf 12416376981)) (node (lf 12953526449) (lf 1117009264277127252) (lf 12953526449) (lf 12953526449)) (node (lf 1941677) (lf 7969876227838769135638) (lf 1941677) (lf 1941677)) (lf 9060024331)) (node (node (lf 1843393) (lf 954857686116761644) (lf 1843393) (lf 1843393)) (node (lf 14564270277) (lf 134702523695130) (lf 14564270277) (lf 14564270277)) (node (lf 206716307144792) (lf 936849888971980842) (lf 206716307144792) (lf 206716307144792)) (lf 136347495333899))) (node (node (node (lf 4630683653) (lf 126452897923174) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 116560447045686) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104419557378146326) (lf 6493929528659879837704) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 3506477)) (node (node (lf 1140957193) (lf 1035913684658733084) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322647) (lf 1116998268758081600) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504007331) (lf 7231979437793722482700) (lf 15504007331) (lf 15504007331)) (lf 3440993)) (node (node (lf 1777849) (lf 126452293746728) (lf 1777849) (lf 1777849)) (node (lf 55531042054213) (lf 1103458883646619656) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857723101360) (lf 7305658340891777351716) (lf 130857723101360) (lf 130857723101360)) (lf 85770967695388)) (node (node (lf 1351717) (lf 1026920777309929524) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 1103478676869480486) (lf 5302214727) (lf 5302214727)) (node (lf 1810621) (lf 7969876242132420296752) (lf 1810621) (lf 1810621)) (lf 100064014286859))) (node (node (node (lf 319495) (lf 7822194192156302082076) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 12885426234) (lf 4228243495) (lf 4228243495)) (node (lf 16711885013) (lf 828759097586614280) (lf 16711885013) (lf 16711885013)) (lf 3359035)) (node (node (lf 1543675923) (lf 105557411659816) (lf 1543675923) (lf 1543675923)) (node (lf 11585104749883086422042) (lf 1026930674659786824) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 61029808365607) (lf 828753600833699860) (lf 61029808365607) (lf 61029808365607)) (lf 3539307)) (node (node (lf 86322065875085) (lf 7822239236948668891180) (lf 86322065875085) (lf 86322065875085)) (node (lf 927851487757353094) (lf 1103473177566429196) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2023651) (lf 7231979450987862016036) (lf 2023651) (lf 2023651)) (lf 123151745089547)) (node (node (lf 56628540153895) (lf 105560230330420) (lf 56628540153895) (lf 56628540153895)) (node (lf 53331750412361) (lf 1103512761998884906) (lf 53331750412361) (lf 53331750412361)) (node (lf 3449251) (lf 972886383511928902) (lf 3449251) (lf 3449251)) (lf 12886007872))) (node (node (node (lf 614411) (lf 819740902544556060) (lf 614411) (lf 614411)) (node (lf 11215841098488869093392) (lf 1032250) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1843421) (lf 7305793433487435923464) (lf 1843421) (lf 1843421)) (lf 3195205)) (node (node (lf 10182981046450943836164) (lf 116553870164008) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 864796144030826654) (lf 136354743648356) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16711999689) (lf 828747003898052630) (lf 16711999689) (lf 16711999689)) (lf 3187075)) (node (node (lf 1826975) (lf 864785693569187884) (lf 1826975) (lf 1826975)) (node (lf 12101460473106039095364) (lf 1103486372243030036) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 8121147495) (lf 972878685722574886) (lf 8121147495) (lf 8121147495)) (lf 1026915279751708683)) (node (node (lf 1333091880732508196) (lf 1008922871206674484) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1745107) (lf 118759604838488) (lf 1745107) (lf 1745107)) (node (lf 3178773) (lf 7969930293024530235454) (lf 3178773) (lf 3178773)) (lf 109960223506504))))) (node (node (node (node (node (lf 286725) (lf 15435874315) (lf 286725) (lf 286725)) (node (lf 58827831894059) (lf 1035951066443415604) (lf 58827831894059) (lf 58827831894059)) (node (lf 1744981) (lf 1103500668712976446) (lf 1744981) (lf 1744981)) (node (lf 3162391) (lf 8191327254005001420868) (lf 3162391) (lf 3162391))) (node (node (lf 1155085) (lf 85770363158556) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 1117015860944044090) (lf 11879686289) (lf 11879686289)) (node (lf 14832803997) (lf 8191246156226359771144) (lf 14832803997) (lf 14832803997)) (lf 3162439)) (node (node (lf 14295408773) (lf 12885426216) (lf 14295408773) (lf 14295408773)) (node (lf 105015575691422) (lf 1032298) (lf 105015575691422) (lf 105015575691422)) (node (lf 61030211084387) (lf 6494001593950499291158) (lf 61030211084387) (lf 61030211084387)) (lf 3441021)) (node (node (lf 14966579351) (lf 8486403088396713525292) (lf 14966579351) (lf 14966579351)) (node (lf 119310502125765) (lf 1103473178237517846) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523800631) (lf 7969876236634862157862) (lf 8523800631) (lf 8523800631)) (lf 9060171828))) (node (node (node (lf 1597587) (lf 123152416636939) (lf 1597587) (lf 1597587)) (node (lf 11068262641749675245580) (lf 7379562420672666271798) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9003002017000365523092) (lf 1103503968992739416) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3408169)) (node (node (lf 1433745) (lf 8412670146501176623132) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 136352327729216) (lf 1499191) (lf 1499191)) (node (lf 15101321425) (lf 7305676342096147333132) (lf 15101321425) (lf 15101321425)) (lf 3424597)) (node (node (lf 12416376969) (lf 1026937269984591912) (lf 12416376969) (lf 12416376969)) (node (lf 5570601027) (lf 9150621011627589025888) (lf 5570601027) (lf 5570601027)) (node (lf 61030076833839) (lf 828753601236353050) (lf 61030076833839) (lf 61030076833839)) (lf 136348502523915)) (node (node (lf 3422871587) (lf 9150593961442522431532) (lf 3422871587) (lf 3422871587)) (node (lf 7969930299079227113608) (lf 134702523777060) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1040507) (lf 8191210146121038413866) (lf 1040507) (lf 1040507)) (lf 864791188308672523))) (node (node (node (lf 13221568645) (lf 85765396955164) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488486540) (lf 12214845494) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510288969) (lf 8191029983444245594120) (lf 6510288969) (lf 6510288969)) (lf 3309873)) (node (node (lf 5436219409) (lf 864785690750451752) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651826838) (lf 126457259802696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13134604257418382426148) (lf 7969885229540465754124) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3391845)) (node (node (lf 10404098780955983101962) (lf 94561892728876) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1026937276696404162) (lf 1103478674856214536) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1007715) (lf 7231916400593078714404) (lf 1007715) (lf 1007715)) (lf 3489988619)) (node (node (lf 55528357437477) (lf 109955995090996) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449862223) (lf 1103490771497566246) (lf 7449862223) (lf 7449862223)) (node (lf 14093884496544902398014) (lf 909831590682116158) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 116557292929082))) (node (node (node (lf 1630343) (lf 900805692213329948) (lf 1630343) (lf 1630343)) (node (lf 12819243183) (lf 1116998268757737530) (lf 12819243183) (lf 12819243183)) (node (lf 14966939803) (lf 882806691161735176) (lf 14966939803) (lf 14966939803)) (lf 3522875)) (node (node (lf 10403094675) (lf 126450682724392) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 126458065109076) (lf 1564735) (lf 1564735)) (node (lf 13208400242012120989734) (lf 882806691967041556) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3359091)) (node (node (lf 14832345229) (lf 864785690750566444) (lf 14832345229) (lf 14832345229)) (node (lf 1646665) (lf 1103490769752735756) (lf 1646665) (lf 1646665)) (node (lf 1728691) (lf 7969930278730879074340) (lf 1728691) (lf 1728691)) (lf 136348502523944)) (node (node (lf 88859811120685952352403462) (lf 1008916274136809524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12396644407632502259728) (lf 1103496269726875696) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3293449) (lf 972891881070067792) (lf 3293449) (lf 3293449)) (lf 1116998269764829248)))) (node (node (node (node (lf 1106053) (lf 1032199) (lf 1106053) (lf 1106053)) (node (lf 783720904639398026) (lf 1035953265466703924) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 51132995510293) (lf 1103496271069052996) (lf 51132995510293) (lf 51132995510293)) (node (lf 3162395) (lf 8781623065464292442182) (lf 3162395) (lf 3162395))) (node (node (lf 95118293049477) (lf 8412580074508629049372) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 136347495776314) (lf 3691421747) (lf 3691421747)) (node (lf 15101321423) (lf 828744804203675660) (lf 15101321423) (lf 15101321423)) (lf 3457353)) (node (node (lf 3691241495) (lf 105561572507688) (lf 3691241495) (lf 3691241495)) (node (lf 175926223028272) (lf 8486529211176512684116) (lf 175926223028272) (lf 175926223028272)) (node (lf 109412288167125515646877738) (lf 828759098526138390) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3359103)) (node (node (lf 1581215) (lf 125355869110316) (lf 1581215) (lf 1581215)) (node (lf 14027399367) (lf 1103490770423824406) (lf 14027399367) (lf 14027399367)) (node (lf 16712130791) (lf 8191327237512327004198) (lf 16712130791) (lf 16712130791)) (lf 1105972))) (node (node (node (lf 1409359877) (lf 1035953267681312868) (lf 1409359877) (lf 1409359877)) (node (lf 11068532859376786243596) (lf 8486367065097252634678) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5973270551) (lf 828743704423596040) (lf 5973270551) (lf 5973270551)) (lf 3195179)) (node (node (lf 1433735) (lf 8412724189696705167388) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578646) (lf 8486457142587358347328) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1013431976714764496) (lf 7969786150348663422988) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3359063)) (node (node (lf 1515669) (lf 116556688949288) (lf 1515669) (lf 1515669)) (node (lf 14161584323) (lf 1117015861346893920) (lf 14161584323) (lf 14161584323)) (node (lf 16040911023) (lf 909828290133966874) (lf 16040911023) (lf 16040911023)) (lf 85765396856843)) (node (node (lf 12013838499) (lf 1026915281496997932) (lf 12013838499) (lf 12013838499)) (node (lf 12175328513094792527882) (lf 1103490771363348516) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 893021) (lf 882806693846089776) (lf 893021) (lf 893021)) (lf 12214255627))) (node (node (node (lf 11074183301) (lf 1008892084880736284) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 8412724203990356328502) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769429) (lf 7969732104954111623176) (lf 66526963769429) (lf 66526963769429)) (lf 3424565)) (node (node (lf 14026940557) (lf 1008900880973791272) (lf 14026940557) (lf 14026940557)) (node (lf 16711622839) (lf 8265096218100487585864) (lf 16711622839) (lf 16711622839)) (node (lf 15369789637) (lf 8781650055176219508748) (lf 15369789637) (lf 15369789637)) (lf 3539301)) (node (node (lf 15944730714125) (lf 954857684640104492) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276495052932) (lf 1103496267042521096) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 811059) (lf 855785095276511268) (lf 811059) (lf 811059)) (lf 3892641803)) (node (node (lf 88255274378863047984037892) (lf 136347495383092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893198023) (lf 1103503965637296166) (lf 13893198023) (lf 13893198023)) (node (lf 3195139) (lf 891820490707484740) (lf 3195139) (lf 3195139)) (lf 126452897726522))) (node (node (node (lf 9740061023700435124228) (lf 1026906483658752028) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16040452267) (lf 109959619084346) (lf 16040452267) (lf 16040452267)) (node (lf 122060556288154) (lf 972878683709308936) (lf 122060556288154) (lf 122060556288154)) (lf 3408193)) (node (node (lf 14161240211) (lf 864791188308672552) (lf 14161240211) (lf 14161240211)) (node (lf 35738356211759) (lf 125359358771296) (lf 35738356211759) (lf 35738356211759)) (node (lf 15503777959) (lf 7674728321559367811092) (lf 15503777959) (lf 15503777959)) (lf 3375481)) (node (node (lf 6375596059) (lf 1026915279751823404) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852103) (lf 1103512759985618956) (lf 48933703852103) (lf 48933703852103)) (node (lf 958549) (lf 7305703377987562766374) (lf 958549) (lf 958549)) (lf 94561490010123)) (node (node (lf 1035927981061849222) (lf 14227767348) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399313) (lf 134703329247300) (lf 14027399313) (lf 14027399313)) (node (lf 3244301) (lf 1071975470918910040) (lf 3244301) (lf 3244301)) (lf 954873081225707592)))) (node (node (node (node (lf 1597573) (lf 1026937272333533268) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 136347495776308) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400518164) (lf 1103500669249847366) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3440925)) (node (node (lf 774704907479523466) (lf 116558702215196) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3691405347) (lf 7822320312737077985344) (lf 3691405347) (lf 3691405347)) (node (lf 53332690018385) (lf 828752500785184780) (lf 53332690018385) (lf 53332690018385)) (lf 3244363)) (node (node (lf 12282224791) (lf 14227767336) (lf 12282224791) (lf 12282224791)) (node (lf 106115557171377) (lf 1035944470984310868) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315742765) (lf 972878684648833046) (lf 7315742765) (lf 7315742765)) (lf 3473791)) (node (node (lf 15100780689) (lf 11543756844) (lf 15100780689) (lf 15100780689)) (node (lf 119311039013061) (lf 1103503964563554326) (lf 119311039013061) (lf 119311039013061)) (node (lf 1693419988264583256) (lf 882806693443436586) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 125351036878859))) (node (node (node (lf 2483134469) (lf 125353386295396) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 8486403093894271664182) (lf 95119232770189) (lf 95119232770189)) (node (lf 7986536471) (lf 7969660047360073564168) (lf 7986536471) (lf 7986536471)) (lf 3375405)) (node (node (lf 1695919) (lf 8486529180390187106332) (lf 1695919) (lf 1695919)) (node (lf 101717107859607) (lf 1026926276613275712) (lf 101717107859607) (lf 101717107859607)) (node (lf 7181492323) (lf 936849886958714892) (lf 7181492323) (lf 7181492323)) (lf 3318163)) (node (node (lf 14564139157) (lf 1035953265466703912) (lf 14564139157) (lf 14564139157)) (node (lf 15235342531) (lf 126452293779558) (lf 15235342531) (lf 15235342531)) (node (lf 1941713) (lf 7969885237237047148570) (lf 1941713) (lf 1941713)) (lf 1026906483658555403)) (node (node (lf 15235080355) (lf 94566456573996) (lf 15235080355) (lf 15235080355)) (node (lf 5436465223) (lf 1103503965503078436) (lf 5436465223) (lf 5436465223)) (node (lf 2007229) (lf 1071957878195994672) (lf 2007229) (lf 2007229)) (lf 1035927978913873974))) (node (node (node (lf 1105927) (lf 85770363011100) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 1026920779055136822) (lf 3154468903) (lf 3154468903)) (node (lf 136904298930389) (lf 7969741112153366380552) (lf 136904298930389) (lf 136904298930389)) (lf 3359031)) (node (node (lf 1450129) (lf 1116987273641295912) (lf 1450129) (lf 1450129)) (node (lf 11585104751532957909034) (lf 9150593976835685220424) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9003074083391570215076) (lf 828752501322055700) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359083)) (node (node (lf 1279072873654419468) (lf 94566456131628) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 6912794691) (lf 1103464381473275916) (lf 6912794691) (lf 6912794691)) (node (lf 2007267) (lf 936849888569327652) (lf 2007267) (lf 2007267)) (lf 116557292929064)) (node (node (lf 125355399856260) (lf 954868679756480564) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040714439) (lf 1103489672254357546) (lf 16040714439) (lf 16040714439)) (node (lf 3293443) (lf 1071964475802632260) (lf 3293443) (lf 3293443)) (lf 9060728890))) (node (node (node (lf 106507) (lf 8264961085922410414108) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 15435874362) (lf 1450033) (lf 1450033)) (node (lf 6510321749) (lf 7305766411889671651336) (lf 6510321749) (lf 6510321749)) (lf 3522881)) (node (node (lf 29139004465157) (lf 100064014286888) (lf 29139004465157) (lf 29139004465157)) (node (lf 69823216705591) (lf 15033417824) (lf 69823216705591) (lf 69823216705591)) (node (lf 16711999717) (lf 8191246162823429537812) (lf 16711999717) (lf 16711999717)) (lf 3473785)) (node (node (lf 1302683) (lf 105564659515436) (lf 1302683) (lf 1302683)) (node (lf 44535120437257) (lf 1103473178103300116) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007253) (lf 891813892429758502) (lf 2007253) (lf 2007253)) (lf 11543085067)) (node (node (lf 22542605918217) (lf 868404) (lf 22542605918217) (lf 22542605918217)) (node (lf 696403) (lf 134704134553680) (lf 696403) (lf 696403)) (node (lf 3244303) (lf 8781532989073698357310) (lf 3244303) (lf 3244303)) (lf 1035937874518523976)))) (node (node (node (node (lf 1204363) (lf 116557293273172) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 12214288438) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330671253) (lf 1103500669518282826) (lf 121510330671253) (lf 121510330671253)) (lf 3162407)) (node (node (lf 81605370723245044590002182) (lf 10469851164) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387172460461703204) (lf 123158187999296) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1585320401323098192) (lf 7010510422517748121612) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3244369)) (node (node (lf 14563860629) (lf 868392) (lf 14563860629) (lf 14563860629)) (node (lf 869299194305118384) (lf 8486529217773582450784) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676909) (lf 7969885235038023893014) (lf 15906676909) (lf 15906676909)) (lf 100064618266635)) (node (node (lf 1008911880251736208) (lf 9150539918246993887276) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 13490495625) (lf 1103500666297057306) (lf 13490495625) (lf 13490495625)) (node (lf 16712130777) (lf 972878685991010346) (lf 16712130777) (lf 16712130777)) (lf 9060728884))) (node (node (node (lf 4630814725) (lf 136347495776267) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511117) (lf 123157516910646) (lf 103915728511117) (lf 103915728511117)) (node (lf 1777753) (lf 828744803935240200) (lf 1777753) (lf 1777753)) (lf 3522861)) (node (node (lf 3288473613) (lf 85770363551772) (lf 3288473613) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 1116998269160849472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876069) (lf 7305766414088694906892) (lf 1876069) (lf 1876069)) (lf 3490145)) (node (node (lf 14564139145) (lf 136347495776296) (lf 14564139145) (lf 14564139145)) (node (lf 11953868501719538221060) (lf 1103464381204840456) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1007735) (lf 7969741127546529169444) (lf 1007735) (lf 1007735)) (lf 85770362912779)) (node (node (lf 29139809902627) (lf 1035927976698888244) (lf 29139809902627) (lf 29139809902627)) (node (lf 6375989323) (lf 134702523793446) (lf 6375989323) (lf 6375989323)) (node (lf 134156258083004) (lf 7969885249331675054128) (lf 134156258083004) (lf 134156258083004)) (lf 105557411708939))) (node (node (node (lf 581639) (lf 8412490002516081475612) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 954868679756480570) (lf 7449468967) (lf 7449468967)) (node (lf 15101272265) (lf 7305703361494888349704) (lf 15101272265) (lf 15101272265)) (lf 3391803)) (node (node (lf 1812111379) (lf 109955995041832) (lf 1812111379) (lf 1812111379)) (node (lf 12953559213) (lf 1035937873914544200) (lf 12953559213) (lf 12953559213)) (node (lf 61029808136231) (lf 7305658332095684329492) (lf 61029808136231) (lf 61029808136231)) (lf 3162479)) (node (node (lf 103914386186381) (lf 8412535047308448284716) (lf 103914386186381) (lf 103914386186381)) (node (lf 8486430125394151096454) (lf 1103475376589717516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023635) (lf 7305793448880598712356) (lf 2023635) (lf 2023635)) (lf 125353386082344)) (node (node (lf 56628540203047) (lf 1116998268757737524) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750363153) (lf 134702523875376) (lf 53331750363153) (lf 53331750363153)) (node (lf 3178761) (lf 999907981276201030) (lf 3178761) (lf 3178761)) (lf 12885426187))) (node (node (node (lf 1155211) (lf 900805692213379100) (lf 1155211) (lf 1155211)) (node (lf 11215908654132681310224) (lf 1035944469373550650) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1810645) (lf 7674728314962298044424) (lf 1810645) (lf 1810645)) (lf 3227973)) (node (node (lf 10182981059645083369476) (lf 125351036928040) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105565935550638) (lf 15301853284) (lf 105565935550638) (lf 105565935550638)) (node (lf 2040037) (lf 6125057705276382412822) (lf 2040037) (lf 2040037)) (lf 3219847)) (node (node (lf 10671579287) (lf 9150449846254446313516) (lf 10671579287) (lf 10671579287)) (node (lf 12101460469257547055112) (lf 1103489670777962516) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 991351) (lf 999900283486847014) (lf 991351) (lf 991351)) (lf 1116987274648551468)) (node (node (lf 1333088032240467976) (lf 1026937269984591924) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14295916739) (lf 134705074077790) (lf 14295916739) (lf 14295916739)) (node (lf 3195157) (lf 7674737355146901635140) (lf 3195157) (lf 3195157)) (lf 109959619084299))))) (node (node (node (node (node (lf 286739) (lf 868363) (lf 286739) (lf 286739)) (node (lf 90067113590792198824411146) (lf 123152416636980) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132995625029) (lf 1103512763341062206) (lf 51132995625029) (lf 51132995625029)) (node (lf 3211543) (lf 8781623064364780814404) (lf 3211543) (lf 3211543))) (node (node (lf 80999653353768227677749252) (lf 7379562406379015110684) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953460881) (lf 125352782102586) (lf 12953460881) (lf 12953460881)) (node (lf 1826911) (lf 7969930263337716285448) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 954848892909928580) (lf 1026926274868150312) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581121) (lf 16644030584) (lf 1581121) (lf 1581121)) (node (lf 61030211084331) (lf 828753600967917590) (lf 61030211084331) (lf 61030211084331)) (lf 3473789)) (node (node (lf 14966841503) (lf 900814490588217388) (lf 14966841503) (lf 14966841503)) (node (lf 13490512069) (lf 1103478675795738646) (lf 13490512069) (lf 13490512069)) (node (lf 974951) (lf 7674737338654227218470) (lf 974951) (lf 974951)) (lf 3892740107))) (node (node (node (lf 1597603) (lf 1117015861950873696) (lf 1597603) (lf 1597603)) (node (lf 11068532859376786292772) (lf 105565330604086) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9003002018649834291348) (lf 1103512765085892696) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3457321)) (node (node (lf 1695889) (lf 8486457122796149047324) (lf 1695889) (lf 1695889)) (node (lf 30239992635415) (lf 12885934144) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305049) (lf 7969759128750899150860) (lf 15101305049) (lf 15101305049)) (lf 3473749)) (node (node (lf 14563860617) (lf 1035944469373550632) (lf 14563860617) (lf 14563860617)) (node (lf 5033746499) (lf 1035951068054077536) (lf 5033746499) (lf 5033746499)) (node (lf 13503516619794991923246) (lf 828755800259641370) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 85770966990876)) (node (node (lf 6644097059) (lf 1008900882987483180) (lf 6644097059) (lf 6644097059)) (node (lf 1663051) (lf 101166076616740) (lf 1663051) (lf 1663051)) (node (lf 1007723) (lf 8191327239711350259754) (lf 1007723) (lf 1007723)) (lf 900819990092513334))) (node (node (node (lf 10000375941) (lf 819740897712603164) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 8265096208204882935862) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8120967257) (lf 828747002958528520) (lf 8120967257) (lf 8120967257)) (lf 3326257)) (node (node (lf 9731940489) (lf 900814488306286632) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 13422641224) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13134604253569890156580) (lf 8191246158425383026700) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3424613)) (node (node (lf 10537361555) (lf 864785690750517292) (lf 10537361555) (lf 10537361555)) (node (lf 954873085387358340) (lf 134702523547656) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1007699) (lf 7305703376888051138596) (lf 1007699) (lf 1007699)) (lf 100064618266664)) (node (node (lf 55528894308389) (lf 475188) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027448523) (lf 1103492970520854566) (lf 14027448523) (lf 14027448523)) (node (lf 14093884496544365527102) (lf 936853188446388286) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 123154362794042))) (node (node (node (lf 1122313) (lf 10469408796) (lf 1122313) (lf 1122313)) (node (lf 16040468655) (lf 13422362682) (lf 16040468655) (lf 16040468655)) (node (lf 14161633435) (lf 891813890416492552) (lf 14161633435) (lf 14161633435)) (lf 3244351)) (node (node (lf 10403111059) (lf 136347495333928) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244535) (lf 14227947604) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007335) (lf 891813891221798932) (lf 15504007335) (lf 15504007335)) (lf 3391859)) (node (node (lf 1302559) (lf 900814488306401324) (lf 1302559) (lf 1302559)) (node (lf 44535120453701) (lf 1103496267310956556) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108019663920054450) (lf 8191327236412815376420) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 136348770959400)) (node (node (lf 127005875298467) (lf 1035937872303685684) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448521) (lf 1103500667773452336) (lf 14027448521) (lf 14027448521)) (node (lf 3326217) (lf 999913478834339920) (lf 3326217) (lf 3326217)) (lf 105562176995392)))) (node (node (node (node (lf 1138821) (lf 1032203) (lf 1138821) (lf 1138821)) (node (lf 95669055742090) (lf 1117018059967332404) (lf 95669055742090) (lf 95669055742090)) (node (lf 102762974726248130400632900) (lf 1103500669115629636) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3277083) (lf 8781623070961850581072) (lf 3277083) (lf 3277083))) (node (node (lf 6346382602072256233604) (lf 8486367050803601473564) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3959857203) (lf 8456585274) (lf 3959857203) (lf 3959857203)) (node (lf 123160269275294) (lf 8781325796003048243212) (lf 123160269275294) (lf 123160269275294)) (lf 3490121)) (node (node (lf 10256632915856606773254) (lf 13422362664) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 21475369008) (lf 1026937270387376212) (lf 21475369008) (lf 21475369008)) (node (lf 109412288176132714901618730) (lf 7969786155846221561878) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3383707)) (node (node (lf 1843359) (lf 126455380754476) (lf 1843359) (lf 1843359)) (node (lf 114912455614601) (lf 1103492969447112726) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712130743) (lf 8781623047872106397734) (lf 16712130743) (lf 16712130743)) (lf 425995))) (node (node (node (lf 2483101701) (lf 125353386131556) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 864791192469504054) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376022039) (lf 7231790284410349322248) (lf 6376022039) (lf 6376022039)) (lf 3244331)) (node (node (lf 1695879) (lf 8486511165991677591580) (lf 1695879) (lf 1695879)) (node (lf 11437512780695877238806) (lf 9150539929242110165056) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1859683) (lf 855785093665898508) (lf 1859683) (lf 1859683)) (lf 3408215)) (node (node (lf 1777813) (lf 1026943867054456872) (lf 1777813) (lf 1777813)) (node (lf 15235326147) (lf 1035953267077333092) (lf 15235326147) (lf 15235326147)) (node (lf 131407076245678) (lf 936849887898239002) (lf 131407076245678) (lf 131407076245678)) (lf 85765799510027)) (node (node (lf 15235063971) (lf 9150620983040286703660) (lf 15235063971) (lf 15235063971)) (node (lf 113263322349706) (lf 1103492970386636836) (lf 113263322349706) (lf 113263322349706)) (node (lf 1711434936395595868) (lf 891813893100847152) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 954863185621057590))) (node (node (node (lf 13221666949) (lf 1026906483658653724) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 8486511180285328752694) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865737) (lf 8191093033839028895752) (lf 66526426865737) (lf 66526426865737)) (lf 3473717)) (node (node (lf 1187977) (lf 1026915279751708712) (lf 1187977) (lf 1187977)) (node (lf 16711688377) (lf 9150539933640156676168) (lf 16711688377) (lf 16711688377)) (node (lf 15906676933) (lf 7305586274501646270484) (lf 15906676933) (lf 15906676933)) (lf 3359079)) (node (node (lf 1279038238836817932) (lf 1008900880973856812) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1026937276696404100) (lf 1103500665089097736) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 679987) (lf 882806693040783396) (lf 679987) (lf 679987)) (lf 105557411561483)) (node (node (lf 125905692565667) (lf 8456192052) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972619) (lf 1103512761730449446) (lf 14966972619) (lf 14966972619)) (node (lf 3227907) (lf 936856486981271620) (lf 3227907) (lf 3227907)) (lf 7114014731))) (node (node (node (lf 9740205138888510980100) (lf 1116978477548339228) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819226791) (lf 14227767354) (lf 12819226791) (lf 12819226791)) (node (lf 120960373571738) (lf 999900281473581064) (lf 120960373571738) (lf 120960373571738)) (lf 3440961)) (node (node (lf 7748434236364146507923) (lf 12214255656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356211743) (lf 126458870415456) (lf 35738356211743) (lf 35738356211743)) (node (lf 131407143297191) (lf 8191237155624174780436) (lf 131407143297191) (lf 131407143297191)) (lf 3408249)) (node (node (lf 4228112407) (lf 94565114003500) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453641) (lf 1103464382010146836) (lf 44535120453641) (lf 44535120453641)) (node (lf 958517) (lf 7969786164642314584102) (lf 958517) (lf 958517)) (lf 819749693805658123)) (node (node (lf 1035927981531652230) (lf 15033172020) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15101206673) (lf 134703463465030) (lf 15101206673) (lf 15101206673)) (node (lf 3326221) (lf 1071978769453793374) (lf 3326221) (lf 3326221)) (lf 954873077803057163)))) (node (node (node (node (lf 1204359) (lf 1026937269984591883) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 8456585268) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530437) (lf 1103503967784779846) (lf 119311307530437) (lf 119311307530437)) (lf 3490077)) (node (node (lf 774704907278172292) (lf 123155772080156) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282388643) (lf 8265042170506912530496) (lf 12282388643) (lf 12282388643)) (node (lf 12986944728738600517712) (lf 7969732107153134878732) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293515)) (node (node (lf 819742003734659206) (lf 15033172008) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559225) (lf 1117009263874359380) (lf 12953559225) (lf 12953559225)) (node (lf 7315693613) (lf 999900282413105174) (lf 7315693613) (lf 7315693613)) (lf 3506559)) (node (node (lf 1581201) (lf 8412670155297269645356) (lf 1581201) (lf 1581201)) (node (lf 14027399365) (lf 1103512760656707606) (lf 14027399365) (lf 14027399365)) (node (lf 206716307161204) (lf 891813892698193962) (lf 206716307161204) (lf 206716307161204)) (lf 126452897726516))) (node (node (node (lf 4630618117) (lf 125352782102539) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 900819988146356278) (lf 130303739125901) (lf 130303739125901)) (node (lf 12618104422856315781190) (lf 6051207670890045292552) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 3391789)) (node (node (lf 7600842271574581133446) (lf 1026906484061798428) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642841239) (lf 9150620994035402981440) (lf 105015642841239) (lf 105015642841239)) (node (lf 15369789635) (lf 972878683977744396) (lf 15369789635) (lf 15369789635)) (lf 3375457)) (node (node (lf 1515657) (lf 1117018059967332392) (lf 1515657) (lf 1515657)) (node (lf 15235375299) (lf 1117019159881777254) (lf 15235375299) (lf 15235375299)) (node (lf 1941681) (lf 7969930273233320935450) (lf 1941681) (lf 1941681)) (lf 85769020735499)) (node (node (lf 12013887651) (lf 1116987274044571692) (lf 12013887651) (lf 12013887651)) (node (lf 6376005711) (lf 1103512761596231716) (lf 6376005711) (lf 6376005711)) (node (lf 1941725) (lf 7231979457584931782704) (lf 1941725) (lf 1941725)) (lf 1116992772206690358))) (node (node (node (lf 73735) (lf 774704901304713244) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 1035927978309894198) (lf 4228243499) (lf 4228243499)) (node (lf 15101272277) (lf 8191102041038283653128) (lf 15101272277) (lf 15101272277)) (lf 3408183)) (node (node (lf 1712273) (lf 94566456066088) (lf 1712273) (lf 1712273)) (node (lf 11585104751532957909018) (lf 1008916276150272072) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892455) (lf 7305649324896429572116) (lf 1892455) (lf 1892455)) (lf 3391851)) (node (node (lf 10537361549) (lf 7379517379178834346028) (lf 10537361549) (lf 10537361549)) (node (lf 6912860231) (lf 1103466580496564236) (lf 6912860231) (lf 6912860231)) (node (lf 2007251) (lf 972878685588357156) (lf 2007251) (lf 2007251)) (lf 116553870016523)) (node (node (lf 125355869642884) (lf 1026926274868150324) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040845519) (lf 1103496269324222506) (lf 16040845519) (lf 16040845519)) (node (lf 3318163) (lf 909835988728627270) (lf 3318163) (lf 3318163)) (lf 8456192011))) (node (node (node (lf 221195) (lf 8412535038512355262492) (lf 221195) (lf 221195)) (node (lf 35737416605737) (lf 868410) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510321693) (lf 7674701293364533772296) (lf 6510321693) (lf 6510321693)) (lf 3547567)) (node (node (lf 46732801187861) (lf 105557411708968) (lf 46732801187861) (lf 46732801187861)) (node (lf 96111964126363120197550110) (lf 126459138850916) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2040039) (lf 7969930269934786052116) (lf 2040039) (lf 2040039)) (lf 3506553)) (node (node (lf 1302679) (lf 8412580083304722071596) (lf 1302679) (lf 1302679)) (node (lf 48933166948361) (lf 1103475377126588436) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023543) (lf 909828290939273254) (lf 2023543) (lf 2023543)) (lf 954857684640038923)) (node (node (lf 26940786663433) (lf 16643981364) (lf 26940786663433) (lf 26940786663433)) (node (lf 680003) (lf 114361558327376) (lf 680003) (lf 680003)) (node (lf 3260687) (lf 7674737351848366751806) (lf 3260687) (lf 3260687)) (lf 109960223342664)))) (node (node (node (node (lf 1335435) (lf 116556688949259) (lf 1335435) (lf 1335435)) (node (lf 59926672416805) (lf 954863182198292534) (lf 59926672416805) (lf 59926672416805)) (node (lf 9003002018649834406084) (lf 1103500669920936016) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3227943)) (node (node (lf 1187979) (lf 136349911810076) (lf 1187979) (lf 1187979)) (node (lf 1387172460461703188) (lf 125357211287616) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101321437) (lf 8191102043237306908684) (lf 15101321437) (lf 15101321437)) (lf 3342673)) (node (node (lf 1237129) (lf 16643981352) (lf 1237129) (lf 1237129)) (node (lf 1597507) (lf 1026943867457142880) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 7969930271034297679894) (lf 1957999) (lf 1957999)) (lf 9060171787)) (node (node (lf 2617548835) (lf 954857687458938924) (lf 2617548835) (lf 2617548835)) (node (lf 14564335817) (lf 1103473179177041956) (lf 14564335817) (lf 14564335817)) (node (lf 16712130745) (lf 999900283755282474) (lf 16712130745) (lf 16712130745)) (lf 8456142859))) (node (node (node (lf 9463472261) (lf 8456585227) (lf 9463472261) (lf 9463472261)) (node (lf 6936768500368374268044) (lf 125356540198966) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510288981) (lf 7305586267904576503816) (lf 6510288981) (lf 6510288981)) (lf 3178801)) (node (node (lf 5435957261) (lf 1116978477951549468) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 116561655005256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 55531981545509) (lf 7453340366678639755276) (lf 55531981545509) (lf 55531981545509)) (lf 3514795)) (node (node (lf 972878684649324680) (lf 8456585256) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11953940565910645915652) (lf 1103466580228128776) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 974947) (lf 828755800930730020) (lf 974947) (lf 974947)) (lf 94560953106443)) (node (node (lf 55528088969251) (lf 1116992771199516724) (lf 55528088969251) (lf 55528088969251)) (node (lf 7449731147) (lf 101166210834470) (lf 7449731147) (lf 7449731147)) (node (lf 69826438225983) (lf 7969930285327948841008) (lf 69826438225983) (lf 69826438225983)) (lf 109960223064122))) (node (node (node (lf 1122439) (lf 774704904928591900) (lf 1122439) (lf 1122439)) (node (lf 7449600047) (lf 1026926274868150330) (lf 7449600047) (lf 7449600047)) (node (lf 16711950553) (lf 7969786148149640167432) (lf 16711950553) (lf 16711950553)) (lf 3440955)) (node (node (lf 5570207763) (lf 426024) (lf 5570207763) (lf 5570207763)) (node (lf 12953559197) (lf 109959619362888) (lf 12953559197) (lf 12953559197)) (node (lf 13208400242012121219142) (lf 7674593213570546450452) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3285391)) (node (node (lf 121506572230797) (lf 8486322023603420708908) (lf 121506572230797) (lf 121506572230797)) (node (lf 1035937878814244998) (lf 1103478675124649996) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2023603) (lf 7969876235535350530084) (lf 2023603) (lf 2023603)) (lf 125351036780555)) (node (node (lf 88858040197222780681601030) (lf 105561572507700) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12396644407632502259728) (lf 1103486374122078256) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3211529) (lf 1071965575314260038) (lf 3211529) (lf 3211529)) (lf 954868679756480523))) (node (node (node (lf 1269899) (lf 10469457948) (lf 1269899) (lf 1269899)) (node (lf 11879702701) (lf 116555346772026) (lf 11879702701) (lf 11879702701)) (node (lf 1810589) (lf 7969876220142187741192) (lf 1810589) (lf 1810589)) (lf 3260741)) (node (node (lf 10537312403) (lf 7114014760) (lf 10537312403) (lf 10537312403)) (node (lf 105565935550622) (lf 136354877866086) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876169) (lf 6493992586751244533782) (lf 1876169) (lf 1876169)) (lf 3375485)) (node (node (lf 12819095707) (lf 864785694911365164) (lf 12819095707) (lf 12819095707)) (node (lf 12101460473106039095304) (lf 1103496267847827476) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 8121147447) (lf 1071957877524906022) (lf 8121147447) (lf 8121147447)) (lf 94567060717612)) (node (node (lf 1333091880732491784) (lf 1117009263874179124) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14295916691) (lf 122058139721822) (lf 14295916691) (lf 14295916691)) (node (lf 3227925) (lf 7969885260326791331908) (lf 3227925) (lf 3227925)) (lf 15033491552))))) (node (node (node (node (node (lf 548883) (lf 16644104312) (lf 548883) (lf 548883)) (node (lf 90068884478223274941366282) (lf 1117015860944044084) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734814781461) (lf 1103490773510832196) (lf 46734814781461) (lf 46734814781461)) (node (lf 3277079) (lf 7969930297422576746566) (lf 3277079) (lf 3277079))) (node (node (lf 9887580933094851559428) (lf 105563585773596) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 864788446912544912) (lf 1117019159478976570) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510338127) (lf 8191327221019652587528) (lf 6510338127) (lf 6510338127)) (lf 3260743)) (node (node (lf 1237015) (lf 1035933474257109032) (lf 1237015) (lf 1237015)) (node (lf 175926223028272) (lf 8412724220483030745172) (lf 175926223028272) (lf 175926223028272)) (node (lf 61030076604459) (lf 7674593214670058078230) (lf 61030076604459) (lf 61030076604459)) (lf 3506557)) (node (node (lf 1302685) (lf 116559775957036) (lf 1302685) (lf 1302685)) (node (lf 110514274869385) (lf 134702523662358) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798647) (lf 7969885243834116915238) (lf 7986798647) (lf 7986798647)) (lf 105557411659787))) (node (node (node (lf 7158066364012550996100) (lf 123154363039840) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786292748) (lf 7822284278442500816950) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6376071239) (lf 828739306377019400) (lf 6376071239) (lf 6376071239)) (lf 3522857)) (node (node (lf 1433739) (lf 954848890023739420) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 8265096213702441074752) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305041) (lf 8191120057635816423436) (lf 15101305041) (lf 15101305041)) (lf 3490133)) (node (node (lf 14564139159) (lf 116555346772008) (lf 14564139159) (lf 14564139159)) (node (lf 13356277955) (lf 1117015860944126048) (lf 13356277955) (lf 13356277955)) (node (lf 13503584176538181550126) (lf 7010528444612839030810) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 85764591550475)) (node (node (lf 11208532131) (lf 8486529189186280128556) (lf 11208532131) (lf 11208532131)) (node (lf 1486230763019452426) (lf 1103486373316771876) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1007675) (lf 8781623050071129653290) (lf 1007675) (lf 1007675)) (lf 12214255623))) (node (node (node (lf 11074117765) (lf 10469310492) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 8412670160794827784246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8120901705) (lf 828752500516749320) (lf 8120901705) (lf 8120901705)) (lf 3375413)) (node (node (lf 1187981) (lf 11543085096) (lf 1187981) (lf 1187981)) (node (lf 12953526455) (lf 136352864600136) (lf 12953526455) (lf 12953526455)) (node (lf 107598678076771388835266596) (lf 8781541968785162420236) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457381)) (node (node (lf 711654513434574986) (lf 900814488306352172) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1026930679425286276) (lf 1103489669972656136) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1007667) (lf 7674638258362913259556) (lf 1007667) (lf 1007667)) (lf 100059182333963)) (node (node (lf 55528894341157) (lf 116553870164020) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027448519) (lf 1103496269055787046) (lf 14027448519) (lf 14027448519)) (node (lf 3162371) (lf 972881985465417790) (lf 3162371) (lf 3162371)) (lf 125353386082362))) (node (node (node (lf 40134925950981) (lf 954848888547082268) (lf 40134925950981) (lf 40134925950981)) (node (lf 11745452199) (lf 954873077803057210) (lf 11745452199) (lf 11745452199)) (node (lf 122060556353738) (lf 909828288926007304) (lf 122060556353738) (lf 122060556353738)) (lf 3350935)) (node (node (lf 14161207443) (lf 8456142888) (lf 14161207443) (lf 14161207443)) (node (lf 35738356244527) (lf 136353669906516) (lf 35738356244527) (lf 35738356244527)) (node (lf 16040911047) (lf 936849887495585812) (lf 16040911047) (lf 16040911047)) (lf 3506547)) (node (node (lf 2080595991) (lf 11543199788) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964805) (lf 1103500665357533196) (lf 48933166964805) (lf 48933166964805)) (node (lf 991349) (lf 828755801064947750) (lf 991349) (lf 991349)) (lf 9060728872)) (node (node (lf 819750800901554310) (lf 1117002666804314164) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15101206735) (lf 1103503966308384816) (lf 15101206735) (lf 15101206735)) (node (lf 3178765) (lf 1071971072872398928) (lf 3178765) (lf 3178765)) (lf 105561572507659)))) (node (node (node (node (lf 1204357) (lf 1138814) (lf 1204357) (lf 1204357)) (node (lf 94569476931722) (lf 125352782102580) (lf 94569476931722) (lf 94569476931722)) (node (lf 102762974726248130400632852) (lf 1103512763743715396) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3375389)) (node (node (lf 702640716170477700) (lf 109961632350236) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3557187603) (lf 136347898544186) (lf 3557187603) (lf 3557187603)) (node (lf 1843297) (lf 6272586616372495335436) (lf 1843297) (lf 1843297)) (lf 3162443)) (node (node (lf 10671546515) (lf 1035937872303685672) (lf 10671546515) (lf 10671546515)) (node (lf 12953575613) (lf 9150611997831264501844) (lf 12953575613) (lf 12953575613)) (node (lf 1941613) (lf 891813891356016662) (lf 1941613) (lf 1941613)) (lf 3408255)) (node (node (lf 1581213) (lf 11543593004) (lf 1581213) (lf 1581213)) (node (lf 14564270279) (lf 1103496267982045206) (lf 14564270279) (lf 14564270279)) (node (lf 16577781943) (lf 828759099868315690) (lf 16577781943) (lf 16577781943)) (lf 116557292929076))) (node (node (node (lf 4630585349) (lf 1117018060974129252) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511147) (lf 109963377180726) (lf 103915728511147) (lf 103915728511147)) (node (lf 5570617367) (lf 7305577260705321746440) (lf 5570617367) (lf 5570617367)) (lf 3260715)) (node (node (lf 1433759) (lf 9150593952646429409308) (lf 1433759) (lf 1433759)) (node (lf 105015777091751) (lf 954868682575216704) (lf 105015777091751) (lf 105015777091751)) (node (lf 6913040483) (lf 891813890684928012) (lf 6913040483) (lf 6913040483)) (lf 3424599)) (node (node (lf 12416360585) (lf 1035951066443415592) (lf 12416360585) (lf 12416360585)) (node (lf 13624729795) (lf 1117018059967381604) (lf 13624729795) (lf 13624729795)) (node (lf 1958097) (lf 972878684917268506) (lf 1958097) (lf 1958097)) (lf 900805696441352220)) (node (node (lf 11476983971) (lf 1035922480751755308) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 1103496268921569316) (lf 1695823) (lf 1695823)) (node (lf 2007277) (lf 936849889374634032) (lf 2007277) (lf 2007277)) (lf 1008906381149601846))) (node (node (node (lf 13221798021) (lf 1035913683047612444) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 9150593966940080570422) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769417) (lf 828753600028393480) (lf 66526963769417) (lf 66526963769417)) (lf 3506485)) (node (node (lf 11879456905) (lf 1035922479140667432) (lf 11879456905) (lf 11879456905)) (node (lf 136352328261814) (lf 954873080621727816) (lf 136352328261814) (lf 136352328261814)) (node (lf 15906676901) (lf 7969669061156398088212) (lf 15906676901) (lf 15906676901)) (lf 3424615)) (node (node (lf 1279072873654468620) (lf 1026915279751774252) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1630279) (lf 1103503963624030216) (lf 1630279) (lf 1630279)) (node (lf 111830139851395718072385586) (lf 891813892295540772) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 109960223064104)) (node (node (lf 94569074278532) (lf 900825483422728244) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714443) (lf 1103478677137915946) (lf 16040714443) (lf 16040714443)) (node (lf 3260675) (lf 972885284000301124) (lf 3260675) (lf 3260675)) (lf 136348502523962))) (node (node (node (lf 79791760605864921497911300) (lf 100066027552796) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040452263) (lf 15033172026) (lf 16040452263) (lf 16040452263)) (node (lf 122059885199514) (lf 1071957875511640072) (lf 122059885199514) (lf 122059885199514)) (lf 3473729)) (node (node (lf 1220629) (lf 1026920777309929512) (lf 1220629) (lf 1220629)) (node (lf 69823350956087) (lf 15033253984) (lf 69823350956087) (lf 69823350956087)) (node (lf 9076870067985174806694) (lf 7674737328758622568468) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424633)) (node (node (lf 6375596055) (lf 1116987273641410604) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964745) (lf 1103466581033435156) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040053) (lf 855785095410728998) (lf 2040053) (lf 2040053)) (lf 94561892663307)) (node (node (lf 8486322024707295297670) (lf 15301640244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1008921229322158224) (lf 134703731900490) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3162383) (lf 7305793463174249873470) (lf 3162383) (lf 3162383)) (lf 1008916276754251848)))) (node (node (node (node (lf 1335431) (lf 1035944471588290644) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 136347898544180) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510599237829) (lf 1103512763877933126) (lf 121510599237829) (lf 121510599237829)) (lf 3522845)) (node (node (lf 253969) (lf 125354795368476) (lf 253969) (lf 253969)) (node (lf 12282388627) (lf 900825487046672448) (lf 12282388627) (lf 12282388627)) (node (lf 1585320401457348696) (lf 6272640659568023879692) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3178833)) (node (node (lf 1237141) (lf 15301640232) (lf 1237141) (lf 1237141)) (node (lf 12953559217) (lf 116556689129556) (lf 12953559217) (lf 12953559217)) (node (lf 1941733) (lf 7305793441184017317910) (lf 1941733) (lf 1941733)) (lf 3539327)) (node (node (lf 1843345) (lf 8486457131592242069548) (lf 1843345) (lf 1843345)) (node (lf 114912455598217) (lf 1103472078994309146) (lf 114912455598217) (lf 114912455598217)) (node (lf 1693419988264583256) (lf 909828291207708714) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 136348502523956))) (node (node (node (lf 2483200005) (lf 1117019160485757030) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511141) (lf 900819989488533558) (lf 103915728511141) (lf 103915728511141)) (node (lf 12618104422856315781142) (lf 6124994647185017716744) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 3457325)) (node (node (lf 1187857) (lf 1026906485403975708) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 1035933475868033088) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789603) (lf 1071957875780075532) (lf 15369789603) (lf 15369789603)) (lf 3408225)) (node (node (lf 1777801) (lf 125352782102568) (lf 1777801) (lf 1777801)) (node (lf 1613893) (lf 136347898544234) (lf 1613893) (lf 1613893)) (node (lf 1712305) (lf 828753601907441700) (lf 1712305) (lf 1712305)) (lf 1116978478555529244)) (node (node (lf 15235113123) (lf 12214255668) (lf 15235113123) (lf 15235113123)) (node (lf 7449747535) (lf 1103475378334548006) (lf 7449747535) (lf 7449747535)) (node (lf 1941693) (lf 7305793455477668479024) (lf 1941693) (lf 1941693)) (lf 100064618856502))) (node (node (node (lf 188423) (lf 94568469331996) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 900825483422728250) (lf 7449468971) (lf 7449468971)) (node (lf 14564368585) (lf 828755799051681800) (lf 14564368585) (lf 14564368585)) (lf 3424567)) (node (node (lf 1204243) (lf 100059182432296) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957843482) (lf 9150611991234194735176) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 61029808365639) (lf 7674584206371291693076) (lf 61029808365639) (lf 61029808365639)) (lf 3457387)) (node (node (lf 12684861595) (lf 100067101294636) (lf 12684861595) (lf 12684861595)) (node (lf 98531217785703672605851654) (lf 1103472078054785036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007219) (lf 1071957877390688292) (lf 2007219) (lf 2007219)) (lf 123154362794024)) (node (node (lf 1368103) (lf 1035933474257109044) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 1103500667370799146) (lf 1712209) (lf 1712209)) (node (lf 3326211) (lf 936857586492899398) (lf 3326211) (lf 3326211)) (lf 900825487650652224))) (node (node (node (lf 352267) (lf 8486322014807327686684) (lf 352267) (lf 352267)) (node (lf 35737416572945) (lf 16643981370) (lf 35737416572945) (lf 35737416572945)) (node (lf 6241820701) (lf 7969849198544423469064) (lf 6241820701) (lf 6241820701)) (lf 3178821)) (node (node (lf 10182836931262867980292) (lf 475176) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115691372703) (lf 15301689444) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892553) (lf 8191327227616722354196) (lf 1892553) (lf 1892553)) (lf 3539321)) (node (node (lf 1564831) (lf 8486367059599694495788) (lf 1564831) (lf 1564831)) (node (lf 48933703852041) (lf 134702523645972) (lf 48933703852041) (lf 48933703852041)) (node (lf 8523817079) (lf 936849888703545382) (lf 8523817079) (lf 8523817079)) (lf 1008900880973791243)) (node (node (lf 26940786647049) (lf 1032244) (lf 26940786647049) (lf 26940786647049)) (node (lf 679955) (lf 134704671424600) (lf 679955) (lf 679955)) (node (lf 3293455) (lf 7969885257028256448574) (lf 3293455) (lf 3293455)) (lf 1117002667811340360)))) (node (node (node (node (lf 1597579) (lf 1026943867054456843) (lf 1597579) (lf 1597579)) (node (lf 59926672416781) (lf 1026920777309962294) (lf 59926672416781) (lf 59926672416781)) (node (lf 9003002018649834406036) (lf 1103503968455868496) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260711)) (node (node (lf 1187975) (lf 10470015004) (lf 1187975) (lf 1187975)) (node (lf 11363716796102272647188) (lf 126456722931776) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123710025179345) (lf 828755799320117260) (lf 123710025179345) (lf 123710025179345)) (lf 3375445)) (node (node (lf 1515671) (lf 1032232) (lf 1515671) (lf 1515671)) (node (lf 4765294659) (lf 9150612004428334268512) (lf 4765294659) (lf 4765294659)) (node (lf 69826438324327) (lf 8191327228716233981974) (lf 69826438324327) (lf 69826438324327)) (lf 109960223064075)) (node (node (lf 2885984291) (lf 8412724198492798189612) (lf 2885984291) (lf 2885984291)) (node (lf 14027399305) (lf 1103475378200330276) (lf 14027399305) (lf 14027399305)) (node (lf 16711884985) (lf 1071957877793341482) (lf 16711884985) (lf 16711884985)) (lf 100059450884107))) (node (node (node (lf 10000343173) (lf 136348502573176) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486564) (lf 126456051843126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5973385289) (lf 7674521149379438624776) (lf 5973385289) (lf 5973385289)) (lf 3211569)) (node (node (lf 3288473609) (lf 819749693805658152) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925142) (lf 123158724870216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 59930162274341) (lf 7305793435686459179020) (lf 59930162274341) (lf 59930162274341)) (lf 3539297)) (node (node (lf 1269787) (lf 136347898544168) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 1103472077786349576) (lf 125908377182403) (lf 125908377182403)) (node (lf 974931) (lf 7969759141945038684196) (lf 974931) (lf 974931)) (lf 94567328481320)) (node (node (lf 55528894275619) (lf 100064014286900) (lf 55528894275619) (lf 55528894275619)) (node (lf 6375989319) (lf 1103486373450989606) (lf 6375989319) (lf 6375989319)) (node (lf 14093884496544902529118) (lf 882809992917844030) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 1105978))) (node (node (node (lf 1237127) (lf 9150359765465805717532) (lf 1237127) (lf 1237127)) (node (lf 11879702699) (lf 1035933474257109050) (lf 11879702699) (lf 11879702699)) (node (lf 16711885001) (lf 8191147077034557440008) (lf 16711885001) (lf 16711885001)) (lf 3473723)) (node (node (lf 1812127763) (lf 123151745187880) (lf 1812127763) (lf 1812127763)) (node (lf 12684992669) (lf 123159530176596) (lf 12684992669) (lf 12684992669)) (node (lf 13208400242012121219110) (lf 828759098391920660) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3309935)) (node (node (lf 10537312397) (lf 9150404810258172526636) (lf 10537312397) (lf 10537312397)) (node (lf 1035941177416278150) (lf 134702523580428) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1859795) (lf 7674737337554715590692) (lf 1859795) (lf 1859795)) (lf 125353654517800)) (node (node (lf 88859811084653856798556166) (lf 13422362676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1513254010252492816) (lf 1103490772168654896) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3227913) (lf 936859785516154954) (lf 3227913) (lf 3227913)) (lf 1008911878707740736))) (node (node (node (lf 1400971) (lf 85769020981276) (lf 1400971) (lf 1400971)) (node (lf 12953460911) (lf 1117009263874179130) (lf 12953460911) (lf 12953460911)) (node (lf 15101305045) (lf 7674737322161552801800) (lf 15101305045) (lf 15101305045)) (lf 3293509)) (node (node (lf 14295408787) (lf 136347495383080) (lf 14295408787) (lf 14295408787)) (node (lf 105565935485086) (lf 15436071014) (lf 105565935485086) (lf 105565935485086)) (node (lf 2040009) (lf 828752501456273430) (lf 2040009) (lf 2040009)) (lf 3391869)) (node (node (lf 14966579355) (lf 109962706092076) (lf 14966579355) (lf 14966579355)) (node (lf 12101460473106039078920) (lf 1103500665894404116) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 8523800679) (lf 7231979452087373643814) (lf 8523800679) (lf 8523800679)) (lf 94566456066059)) (node (node (lf 1400875) (lf 116556688949300) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 134706147819630) (lf 1728707) (lf 1728707)) (node (lf 3277077) (lf 8191246189211708604484) (lf 3277077) (lf 3277077)) (lf 15301640199))))))
set_option maxRecDepth 524288 in
private def p23144 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c242d647038e0e16b237fc6ff0b591b9e38285ac8dc71c0c2d6454f8dce153a2ebc6e30a9d00262eb80088ba7174c00445cf8b9e00222e6c5cd0011172e2e580088b8f171c0044e9b80b23bf206fc0df00ae3a6a777c3c71ddd3ae62b68eb88b87168c2e1420980fe0822713c0631c4d025603d809483cf01840f343ad81020eb20f7c06103dd07ae03081ea83d301840f441ed80c207b2108c07f0421082e03f820a841b01fc1064e2180fe3882107c07f041d107e2b9841e86b7018c1ad411580be0452046c07b0119024e03d809289a715c426944258ae61092210c573084110762b9841c884715cc211407180ba01c22d0c56f0b41051e03e814686bb018c1ae435f80c60d7a71bc32f1c6d38be0208e2e8c7f034431f4e1180c23842788c64d0c6f1b8431b4eab817e3aaa76cc2db047d3a160b48059054e3b62048c07b042602421b0c06306c118be250861d82f21232306c62f0c190bd612c805902d20bd430e8e848ccb16e418d461d8c3a1ba4332460b8df2182a0eac1d503c53c3e011834a9e1b13fc1674eff834e09bc0308efe9e1705d405a4f09804a0d2a783c1a703a5388e03f8e229e0b09ac2964f0380ba0104038412382460b12780c39100e11b7675280888bff1b742ff4eff89d207a2341c6830bb53bbe030838b1ddd0eae19283aa9dfb094c74246918df61a4277dc07f04be02d277cc28301690ade15b83029def29d453c8ef58a3e29ca779c06104c202d2778c37307b9000e137800280030a9c00045f7805202222f7c2c5023e0af204dc09b0bee1acc36f85268b93026c2e485ee8be7026c2f985df00dd3bbe275835e9ddb12a41f74eeb89e2074a1d5c50707553ba62ef869a9dcf17bc04d46e58e021b942a74ee585d223a2747c48f07c5190619384190689188602a81f3005a01aa17ac2d105e900162ef8640800713b4296400180aa0004359862103ba00140018e8e800301542f18609000118c635986309d2b01fc74a467b8dd219ea771c1a904853a96752809a8467011c11981a9039d3b2603f8ec89dc33b2c1864edf81920a1a759c04b1d653b7602a80b9010a01b476dc5df0bd53b6606f810c840b0b441024ed784c60bfa76ac07704093afe2b38ebe9da709d41864ed18e1e196e380865a8c5f1b743174ecf82fa09b417f4ecd8d3a199c2f6435980c60f1c19383589d971bbc3364ec9835e099c1084ec78b2a3b162d686ed0e021bfa761c64d0c4b1b8431246078136181c0364ec19c96125a75fc5770b291bbe37886ee9d7b17dc04d46a18e021a8275dc56d051a0a722e1c5810912170a75cc28d05353ade0be83029d6b0a4417982d48e171c343858e6e8bf717ec37d85dc9d4303147504eb3834e073a315c56d051a3aca2f8c09b0be218aa314c6f90c51177e37485de9d5701640fa8eaa9d670a6c72e82d48cb31c3432c4eb181620c0a757c56d05361a5c2ca4ead80f60242755c02b00d53aa616083028bd31bec2f4463d8c7a09e2744c54f1d121b02753c6fb0c55190e02c86429d4b17bc37c85e69d4702ec10d82789d4301ec01e808c9d3f17cc04d46438342077a000c06b0002043231fc0411c6517d62f486fb0c7d174604d85d10be917562ea86428c071be43014e9d89ee01c2746c06b1d07026c303ce830bb517462e886070219023e03d808e8c373a3430d4e9b82ce043274cc6f90c353a5e121824700fe09a474ac1a904211a0e37c86828be31bec2f84e9386220bfa748c0a1050d187e30386dd0c3d3a3e086806b0c063a3637c85da9d171bec2fd4e898e1a1b8a743c5d50c411b5638086d483ab188404d85d50bed07460e8801103a93a160d081dc8c7b026c31e8e838df217ba740c0a101460c0a73fc06104da069c0f44e7d8aee170470cce190b2539ee031832706b939e60098e1b804a073a1cbc043072d1bf637e85ac85fb15dc70d42fb85fa02bc17d4e7781620bfa72ece5d0cb106c60d881b30ac939d60ec8d089ce71164738c56f059a1682737c5771cc1395672a86588d2f1bb4324c7010c91176637785d90cda0c1a2e4c5c90d2e0f7a736c0d5033539ae2c28351086939a62c6856f05961682164c58d0ade0b242d04e67892e15ac1f986b90d46103a732c5830b85398e33486538e1a194a730c5a30b85192e32583090bb219b272fc70b1cbb1c343234e5b853a06b62d681ad0c95396614581d905511a8e37886a29caf318462b82d11889395638686ea9ca7034c1434e51886a1a7c355c70d0d55393e378864a841309a41044e4d892a392e37786f10d7139262c182ef0551391e2b5843f07e61032722c00f00460d12660ccc1043636e2721c2db12cd390613c861b0df218f271fc2db0b7538f603183589c771b743034e398b5a1b140d6c6f10e0506ae0d581ad0ac938de03183cb06b1334667b8cd1085633ca71ac09f0152066a719c05d073e01c2718c0af033538be02e80cf00e138b602e839b00e138ae25385ba872f0174068839700e138a602e83c7071a0d6a713c3c7071a0d62712c5ad060e1bfc380866a9c4709ac1064e21835e082270fc5670b2a130c70ec6ed0d871c043614e1b8b2a170470cc6eb1c2f1c3438545978ace15f42cb4e1587f60ff40134e138b4e0a4417282d29c2306bc13381ee952b11142238a94946311142238a309c1f07640fc45938ace164a1bcc35106f1) (q (ReplayFast.packedGroup 6 0x3f127d4c4731f513c3e0078f0e845714540e18275045540961778308a04711547cb5021809202526eecdd318de0da46ee41ad8ada06b280fc6cb0c4e07e280ecd671aea141c6be501b8dc6393c14d501988b2168280bc567089e11d47b350158436327a809c1c3099140463818496a01f11742d0500d8a9e402e353840ca0131b5c37684450b25401e37686491d75401626190038d8e1932800c28b053906b60d68eb89fff1bb47fec6491d713fee25884c29ff3103c7fbc29d1feb1944354401d801a00740e74ff39eaa09127f8c6d30a113fbe1228fed801a00740e94f739ee614227f5c5a70dad3f963288fe49fd30a3472d4fe7805201b476d85f69f0b3e143714f999f3210327f2c6f70b293f8e13381af03d108861308fe0836f15b432486d704420a820dac1b5036e15927f0c1a703d11c1e38382df011d3f7e02c819d0b8d3f760698319050d3f6e03c83bb0d79351e05f80c11a8d3f660be81469faf034c7eac17701693f4e0698fd182f202d27e7c3d306bd0be66d68dc102ee098c18882f88e171c2c3754fcd9c3a16527e5c2151da93f2601480869f8f098c1434ee99dd20f7a381c6bb0e053bf601c8efc9f8b01fc13480b48bf70dd4204806d0bf603e27e1c5191d593f062e585dc9f7f13440e94fbd8496067c10a82069f7702cc05281e9002201c20bdc17b01ca04527d0c3cb1f413ee60be826905f1135e26b84349f6f07646b74fb5895e130a7d9c3f3087a103a7d8c69d0d813ea61f98fa89f5f12242e18fad892e3eae35d87149f5310f42e1840f0d461c427d3c47f08393e9607181469f470fe420e445388a63e5a7d0c32f06b53e7e28b85ba9f3b15bc1a6c2df0a3216ea1a1c34300260d327cdc04f06993e6635387029f2f11ec1fc841e9f2b14447b44f9387f2108a7c8c2e905ad3e3e1a084249f1b0a2c17782aa8a171b9c369850a8c671b343194f8b8cba393c75d4f8788823e1c2074f898d42122435b84949f0f1a9c37a85929f0b1a8c2074f838aee164a7c0c26905fd3dfe25b84b5004d3d9623a8f649efb0fe42334ef984fa3be27bdc57b0b26064e76583088313064c0c480b49ef3040420f415181ea05427bbc63b04513dd62208f669ee71b4c3734f718b5a14ec2c94f6f8dfa0a3432c82d89edb0a0429c4f6b851a0b620d4c1a904153da603c80771ec13d9e76285929ecb01d4039814e9ec71bbc2c94f618962142a75bc2691d6d3d7e03d80c701693d7600781ce9eb70c9c1c18e3c9eb301240474f578096074a7aac57103a51a0e017836906ae1a0c0364f539b7236ec1ba8db69b730da41b78db89ea3033c716c0431c593d3e0b682a702193d3605e8035011103ae0a380eb08cd3d2e2ed806e9e9301247564f478792123274dc1f31d353d1611d85ba9d0b120c2dd433386660cc42b2461f854e3a1430f81dc82c7058c0474f43862e16ea7a0c3c706b53cfe13180d306220a1a6f0c19d0c42186c0ee4dd5876e0ecc6f08dd509ce0e141ad4313862616ea79ac02906e63cd279ec3771e7701b479cc5e50cce0f8a79bc5350b753c2e02f8f0a9e6b3c9403644c7895e131a799c0b307dd0b46022808e82830b440b481409e6308ec78c42b981c2045215ac2b9056a1592797c3d106c13cb61e8835e9e5717f42f54f29864e0f4471e4f2783220b847154f258bba17a40434f23851a0b4a719c0d11c65190602686409e430f1c71e4f1f89ce0d820f1c61f03c53c7671d85ce9e370f1c1f74f198a6616ea78bc3271c793c5619383449e2700941a34f018ade16ea77ec40901f13bc607c8ee78bfe173a76ec2a305f13ad6023808e9d3b177c0374e7d8bae191a120c03d011d08f612085b7047939961938385069105860b0808c8e1b09c4180470989a20d22383c0cb1d591c1619383488e030584196c1630b750cae196832b0ac91bfe38186bb09290b0e06a83ee85770aec2ae82c28dbb01cc36e420580ee081237dc0c11de10eae03c83aa8df301cc76e42fd8b460bf2378c05d1d391ba60318f008bef01cc2fb462b8b4e18aa370c5a71d691b7e2d18e7c8db7168c732406f80aa01ba035c05500d501b602a806c8a1b1694286450b8b4a142a284c5a50a1113162b484c4898f15a4263414180ea05020eec05903b902260398088840f01dc103414380ea050a1abc05b06ad02160398084875301e41d441e180b207820f1c05903c5077e02c81de821b015c08643a780f20e9a043c073010d0a7e2b6829e853b15b414e42a18ada0a82209c56b082510462b58410881f15ac207429b8ada0a6a2cac5670b2916fe2d185be85a7169c16942d98b4e0b6216bc5a705ad0b562d382d48b33159c2cc440d8ad610322e0c5a30b8117162d185c4899315a426444c18ad21302261c56909851b3e37886ce8d5f1bc435746898de21a2232bc6f10cad1b1637886c48daf1c0437f46358e0218d2308c7010c21173637485cc8bfb1ba42fe46bd8df23b9a2e3c6f90b8d1a3e37c86da8ceb1be434746738cea19ca331c6750cc5194633a86508c7719d431d46278cea189a30bc6750c2d1aee35e86ba8d631af435846a78d7a1a9a346c6bd0d19185635e86148da71b8436b46d18dc21b42345c6e10d151b1e37086c68baf1c342eb46cd8e1a1b4a34ec70d0d99199e333869c8d03199c34046b38d661b7a2e5c6fb0b9519e637d86788b5b) (ReplayFast.packedGroup 6 0x404e1f78e06a00f19241504f2b81220d8c056809f00c63cac1f78cee9e5702441b1836906de40fc6758f2b200e410c66b500780c2337408481f31f831d8c7cfc5990dea1aec24c4f2b80c233742688c5519ad3a960488363015a027c75283ef19cd3a96096809106c602b404f844307de378a6cacdd71a0f0da46e64caf83ea36aa384c01900161c225ded04f20a102461b1810900c601741a98bbd18ca0ddc8318dd901223394104c41908c102465de806306a6017463283771bb2418c6ed805f1a1e01846b983db06c6042405480ef0056036468385db0bba178c30185e91d1617547a78dc1041232bc0489037029203e420184608123018c0308d73013e002c6d69047049a024413c420980ba018c632802b01de02a402f8017010e17dc0a48213041240dc6ca82171b59341e02e806318ca01846b986211a9e317e2689042977b2ef41a9813906e60ddc1b180631bfa018c0308d870032002c1a384d11ac231560f98750989b15342a08434988b15c47cf47198e321af2613c5770b7d2ef6221835300ba018c3ebc13919011c7e1748e6e86a70d941b6836b021201741a98c7d18c61c7c1fc847b0266108a3a2c0ad00320eb238fc05d06ca0db41b58c7d06c61182266c325074d0d4e1b1810906a6118426642e785ce0b4a266c36b09990d4e1b58353099b37b4824435386c6133420b835306da15cc2dd871f0e8a0b7c3eb87508fdf1bb43f5c64905351f5e05680ab0152027c0058017050e073c246806100ba315462681f118bd1d1620b871f1c691cbe0e28eb88e43401c2cc471f8ae6153e18a85ba882b071c28a84c886a70d941b6857307b20f6c1b180a9013e018402f805d00a600540058c4f1876318c20c8415082e30ac390854f06a613342dd82db05ba02340a38c27188a00c40a5808702ce3a92266c019001613341a3454f87b6017402f8c3b185603642018e350292153c6138031010e3cac07c454f815a00640aa83ad08d90d4e12d824d18de14c462c41098e8a341c2cf810908b20d8c031805d0032002c1a9906b18c90d4e1b1805d0032002c1b6836520c90a4e8318c648213341c397906909fe162422c87eb07e615ac21d87ef0b3e41b438f874500c6018402f805d00a60064005874f09ea13ec80987f1069207642578d73189e34145de8d7106a60304084854f005e0a4c7e0806c8e5f13fc02f8d070b3e018415d82e30e5e10ec3eb87ef08b21fac8368671061141be2398496a0db11cc35d84968e5f0b3468384590e5d41a622f87a4a027117c3f94e678a2a404a397c72f025a341a397cd0708be1cbc3a280190016399c8348c2c9ccf1cbc683843b0fde1fac674c4731ccd1cbe6838ce9031e117c3a280631bda376c1b6872f0fd541ae1b6837309f60d246e54ce99a0e117c67487eb031e1cba674c05d0032002c6749065a0d2318a674c74500c601741b28c64985b018c616836d06e633a2616c06300ba30bc1b28c2ca0c70db41b98dcaa097146c2dd504980c60174643836d1c11341e6f68d069cd30fcc2064d079a0e1d14031806100ba002c00b8c871b1638241b6906303e641046b24d07a0ca39a427f8d070e8a018c02e8019001613ec825836b06ee0dc41a38c789a0f4124683506989f60d22824c4ff2091419e2158cfa8d070c7c3414d0789fe341a830c06300c20174628904d9a7207dc6b54d078e8a205c03180610fd641346838d72a09b018402f842b1a0a341e0958f96902f018c030805d06d60ddc6284745a0c20b2c3a29065102e02b404f84ff07de018c030805f1a0e10ac6c25049887a10fc3f74817902e13d4221906a902f13d427f904c8e8b4184165881720ce13fc3a2502f83e207cc62e4d8da0060a6a3a2c06100ba002c00b84fb03a61d146298d891a7614dc297802d205e35b46c681f7017e0944706806a8e8b002c00b84fb03a613d402e8745209207cc8348c84a09301746258d6303ea41b23a2c0630e8a1d840ed870d0a5e41c429b904920de36ea838c06300ba322426d8c80a0df002c00b81d300c602fc8248d61205e1884706c00504f11c36054806300be347470382a709b637e43868e0ca0d3018402e8c530016005c29b9068a0db002c00b853709f6074c6a4506b8f5e0764410506998ba07c48208c4aa0971e9427a904a8cf319e419d5067859a4182832c7570886418e27f874e9b030bbc6c05061902e37b482fc05f00c637a46ed842b1a2937b605680a90919205e2cf80ad015201842468d7b102e02a4056848d0b3e018c6f2852f1bb6136c6f648178b3e02b4054845f08b2123400c800b09ea13ec3f9881710560d2419c8dd08e5f1cbc07a8788a0bb0bbc36d905b860e41663398716a0af120c1a25055845a0a1a829c47d0b754146030805d189e35a40fb8d36a09f07d40f98d40a09b1e94825c1d90fe541261a8874ea08f018c02e8c65208b07d46d650438016005c0e9504189f6074a81fc0ad013e0fba7f9c5b31fe540f67318308a077067412d81de9d3b3a7434d467b87620e9c19d867b0d2540e61e9835a856f09b415b503781a60c440cd84a1027940d61d485250d661a5275ec05702de3af2819c0c702aa0232073c0e7022905660ac8fa4a0630314038502fa05e1d6c0e08790a05f071c0e18740a05b400c14e502b8a960a7a814c339204f12c42604ff98a7e15047fc4fc582ee))) (q (ReplayFast.packedGroup 6 0x93475587190bb51f7e2a787d70412017c0318d0f01b20d8c3a88ccf1bae03040488ddb02de0ed418580ab0152027c188819b02921f7c76e810c8fbf1f5c2a7806306c60824015805f1a1e1d446678dd7018203640308d730c0a38ec74585e101f2188420187091a9d0c2e02f80631a1e01846b980530576370412c82a70e361742048c54f00c60d8c02f8d0f0ea2333c6eb843b00c235cc24281090122209462a830b05c60a9c15d87ae8617018c6d68dc106221f7c1858ecb0b3131563eb80630a9e0d8c3a88ccf1bae1214048806119ba35ca3a8c20900be153c02e80ef0279153e2a787510fad30ce04f80190016023c1a2814920a1205e00c800b20251d4640b83630032002c1a384d119e61d42383ccaf013e002c0b187068a9f1f5c10480630a9e04e4830454f8a66153a618c339087e37f22a7cc2f094e018c618854f186530c609c8c309867205c0318363015602a4030805f02723d4c6188c331a36361c06c8eab0bb6180c7a78df7207e38ac7ab8d331dba037a619c363015a027c1ba83ef00c6017c68b84a3085237fa40bc53702720d8c03180190016205c830834709a231546195061a0c20ddc1ba8dfaa0c337f41b98e06800305b40005051880603e2823c06300c2411c6b94cf399e6018c830904383e635127aac0630016005c7aa8baa990701dc0d085ca8faf082402e806301de0d8c00c800b0fae31fc6418c8106e231e4809cf9706893f06018814b01f13d5e054801502ae051a795c019001611fc1a24c8380ba018c09c8c648faf1f5c02e806300be30f425184a9190610a464047d780ba018c632805f187a3cac3eb4f458b263f041bd4f2b8852335e2218cd68113086c0444cf18a6e36aa666c0ab013e0c4c7a282868413333409c820899df06740ee4ce78ca20a82666cccd06c60824667c4a9207d33361048ccd025a339a666cccd00ba08241b6812d185533361048063025a339220bc0190016105c1a24c2986a2361a104c05f185233bc666836f041204ac6674209841210c4666ccef00c6017c678812b199933c61048cef085233c278cc5950d2e0a72678c063025633c2677cc2900c6082402f8cef1b7337642188d1299df018c104805f06de10a46874c298412018c02e8c2918ca109c6354c2f86c640fa614c12b0412018c02f805d185e10c46144cdb80c6336c677836f06da378a677cdd906ee375a618cc1306ea301a616cc1110430dcc6034209986233bc1b7836d185a2084104812b1bc508266168209104230c4677836f094636160958de8899314540e382a1200613226afccaf181933be61688211862018c6778d5f06ee04ac6eb4d5f80c604ac6ec4cf784a6190a677c209185a128c6774cf583e63782679c27303ea4182677c0630256376a618c821185a30c40958cda99db1c2c75f4cdb80c601746328c6b06d631a2618cc2d0412128c6184cd59fca4002657c019001615cc2b88348986301740958c6c90430824616805d1862208424f813318d920866168209186232bc66a813308aa0d9402e8c6306c6208266acc2d186201747954caf986233b46164c31841230b4618836906e60cdc0318cd5093e32ba66ac06302663652618c209185a0d8c0318c31093e04cc22a882120c63732657c1331bb530c61b18455104204cc6e848218032002c1a242099862335410483511041082666d8109185a0d8c1048c31185a335466d8caf00c201746778c4f18c60d94634853709e231643ab81f12086311a677ccdb026630b2657c3630032002c657841909e20d22675c1f31aa532be1b4836d00c601843ab81331b2a35c429b8cae99b733546188c2d19b60db41b78ceb19dd336e05680a900ba336c2468c8699df0da41b680611c02360c29b8cdd1b713356616812d19a933b6031805d0266319266ac06300ba335466d8c8099ab33541b180ad013e018c66d8dfd06e6404a66acc310212209466a8c2c99d7018400b8f5720921d5a670c5410539336e6188cd78212111c4124cd5888e0d8c056809f07de006400583450832205c031805d002e32047ab8cf51865205e03180611b0e205c6c24c339ac20ddc6af4c2d98620d8c031806100ba00640058c3319b630bc66b8cef185a33841a384d119ea3352670cc3300c6335c677806300ba30bc1bb8cf1185a0d8c8284cd780c630cc67984a319ad1c1e3838f1899af30c4619805d00c630bc0308cdb0a6e33746704c33986630c41b18ced207e335a66ec1f50ead335e1b4836d19d6337462f8cd699bb018466e8cf583e61d5a676c36318660da41b7836d19da128c2508cf499db33dc67690518032002c22a8344834b06940d185d69f3f164c752c5d70dd530ce02e805f185230ac09c842b186530c61b180ad013e017424780911d4a3e7c1f78c309f3f123c7cf46258c9a18940fd5037896214442614f9f86c602b404f8ea507de3e7a7e0c68d0de93e7e048805d1f3e110c6424f9f80ba0244795c13318d13a967958f9f02663a927cfc0911f820dbc7cf90368003096400050379f820dbc1b48f2b01220424030801720ca20dc81b906920a23d5e2688f56a0d338042978e04a0cb018400b84f11eae41463b19049a09207cc0fb8d890a6e35b2824cd3b1ac607d429b8d48a06f0dbc1b180ad013e018426d83ef1b113f0622180910212018c0308e071b0e14dc6dd81f51f81) (q (ReplayFast.packedGroup 6 0x34b27dfc51115d53ece2888af89f57144444b4f878af21652776c0f51ff23bb21e7c3c5079d3dde27889f09edf07147da4f6b878a0eb2621cc4308213da62b68f6699d312246744f63891240427b0c32f07960eb27abc5110dad3cde2d284b10a2238e671c84c28fdf0a2c3f74f3582720b02795c50b0f253bb668c859286a7168c1a94e4b892e392c2c94ee18cba15dc7b14ccf85ca333a76ec0910ff13b2e04887f69d8b0bbc6674eab8ace15b43cb4e5d8af640220bec26902fa0bfa715c0d100e13886077829c9c330a2c14f4dff8a223d826f0cee10b2537762a6829a9b7b160c17785c09b2b169425985790dca34726c9ce5d1e4536262d3856d1fd1358e75d86971d7d333666687109abf397c2e04c558b261bb432486a118a934d67fa840e9a671fbc2cc4d2d8c964002659c5a319653476376859499c31b5c37186ed1c9e33842ca4d1b8c8e0a6a68cd0070dd9345e206843506ca1252686c30d1d96165266dc3f319b5342600981d2879f0f3c29c4d019ed6397475c470b8e16164a679c35109b91436259851f0a1933c62e18fab20dd337607a86e899b703d42bd8f8699af1aa43289000999f064c2cb4ccd8dde3afa664c5670ad627f2659c6d70dda3afa3c4c0910f1132be2bb8e1e990703d42098ff50541142e2b4850a98db05cc0cd4c5f9da21702285c5a50a22142a62ac40f1887153414e4c418b4e3dba285c4b10a1530fe2d185771ecd30ce7628598985f0b3c5fb4a158b46169450a4bbd877a40d2435c5af1fe519ee190867a8c3f096430f477b81a61dea21cc57b08710226019808890ab016464148438a2240a2413c0cb1f851cd605e80868e67098c7eb46f9817a3cd2102c25504090eae1dc83aa8c8700a437c42fd8ace0bf215bc3b10c8506060c082b68e530bbc36d46e988e63eca0b1c0c702c517de06786e889cb02e42fb423b89ca08ea01ec03d206108d61338e20841708d4105463380e601dc39a87290c661cca105c8271d5a0044009820b01660eb2420c07500ee3daa413c0a3014a082c40bc025075908a6114878c90230fe40808422900b168c373477388a212aa114c51704522002319cf69038e3ddc36c42298a32143c03980770ee6071c40282290c663da23efc1c30a2a3ed23ebc26103d91ebe010800f03a5058606381608ef70c640cd4757834e07aa3a8c56305811c9606580928e33012c082443988820fcc21c470d88fe107a384c5850af6160459a4241867224320eec19d04b20772062c0c504811c1e1fc84688e0702f41db86dc882f15dc20b464386420e9a2a7c4e72071120682681f5208510ce219848110aa071442d44818382070c4354433908221340e38842869b146414342f989020d3211dc5590aa6157c0d8826103d10236024808c841311042228810812308ec17c80910412017c030854f06de34241b48d1918be34040ce836d1a3a14dc686824d03ea3aac21985da8a9f017c02e8c4106d630fc2a784a3084e310a2a7c42719ad14d60fa824d1d1910ce74c835103bd105e70c85be86a71c0c24d41cf839e134a18ac5730ade118217cc2f9047704e411d42f9841208ec048836300c20be41b7836906da357c18a83531b12380479581990322105c6de80bf1d5607d412685db1d32317c6b18de1033a0a8c38681de882f02ac0548061002a14d466685bb1fba332411b8147209234d40a5872486a70d4c18a84a305f202441b4836f0862380a1a9c20901de0d8c40b4315812210c40488353082e0d8c17c836f06d2357c104836d01b208ec030810909321afc3398315185e3624700854f0fc610cc79b8dbd1d56176c3018f4f0611153e0308d89063236f40fa8762886702a404f80190016415c0cd43158152027c18a87e303360b7c3bd8ed30ec5105e412843102110d4e1b180ad013e0fbc04882f906da0dbc1b48e0100c2362410480ef06c610c421985930dea3e5c35d87091ac607cc24c875685f30244215836300ba024417c8c8506ca31f410480ef102d0be60488363015a027c1f7805d094610c4643423b80ba08ec02f8c3b012210c411d805d0122153c6348cdb00c2017c63684a106a6042441284170f5e0aec17182f8882f0424412805d00be30ec0308c4f054e0be6676882684770be405f80b901220db41b48363047636bc6d58707195108ee29b82f9017202441b68363013e018c0058cdb1b2a2fcc65984170a6a16ec11d816085f302441b6806300c20be43218d951aee188462f8d528c87082417c809106d201843218d711d5633c2321c20900560be4035853718be2ef217cc5dd05f2153c104809106da017c68880d906c63a2c01580a90032005400583451866100c65980f91f8205240a38d2c8a9f0d8c056809f1dda017410480ef0617017c09e42f981220da40308d7106da37342f185d50bb63a64055806300ba005c29785371bba36ac26d825103ea09e432182130416364a048c363015a027c03187d70a9e1d4404890631dda375a048c75100c6153c3eb80611ae60d8c0058017199e375c06080910bb618847df8d4e8123153c3eb820900be018c68780d906c61d446678dd7018202442508ddb02de0ed418582e30c06043415182f900c601846b9805303ea093438c40918fae153c03183630412017c6878751199e375c06080611ae6014c0488ddb02de0ed43ef8dad208e) (ReplayFast.packedGroup 6 0x11b26d3c047018e3ab26d2cda70b7a3692857d0af13692ab6556899a9f1b160c7c6512385d20c220e7c32d14b6145c0e75121a19e11b258ac2e90b852ab65568a7f162a27f46c9c2011b25447e1748a18a09f0ba436f4ee589122a0a5dec02b00d9242e2838bbc91e723cc48082e512152ad60e08d0091d72ad477288ea8f8b1f14623904f1a6d44761fc9104a237247c4fb81c11a6507e60e081f8a21b070475c4e478146028417f4a0993fe28244f484731c8d33b688c8538942727640e0893b040223fa4ecc9cb0402284a481cebf184e33b437689d90c920a6c0e08902a15f2cdc1008a8e940b084c86185670b321bb450281c1123d281650a8a05221a1b5a849c15b0b7526be24489a2852f0a5414b49a580c202ac849497792e226944bb8ced1362147c4d6497792ee25e24d2c417132125c64b889a5136a26bc86185a7221a42ba88cc0a3014a14b26cac5671b29296e19680c71e911f163e28a5a852f0a5c013511787920fba55ac2ef05e623d2543c26f03d117162df85c50afe2a1c1748ab4a22b29dc75c89f4a22735e46aa81f318d50cb616f85170ae20cb2888c0c119e90b6616c89dd184e276c1468a6293bb276414689dca21f0ba47308ed105ad33b620b8ced1deb0ba477a4a6187de14e216ccaa31d7e105c376865b05b22776530851f14bd27664ee89d89deb3bd453a4a8b9516147c543510d88e62ba23e2c1f703e2313a3e1c7c3087a1f12885c43d103534ce4fb8a79160a0a346994c5f85d2317c16b4c418ada310252dcd69209e3162195c2990655289e52d82f3144d442632b8710a20f0ba43de510588fa119a881c2cb0579364e75c82e91b253ffe7ff8ebe9cbf397c6de4b2392620764591509380be02a417f82ba999b165475f909285fb0ba417e4c27999a309a880c00b00320174031834b074543fe2238a92a15b071c85650fd82520e8a87dc263060135762d185a5162d33066608d5ca1f309d46a450f7a0b21702738c45d1ce1439e3ef90e7045543d619c8ac6a1e711cc5704e5d8ace3972854d0a909851c2e2bb870a9ff714447fd50f18a2a14444d84e1d9c3a1662877c0c304a218f27cfc57d1f3d0ef61de83a69ff7164c70ece1d1ff5383e7fa84108c4f1b2c3138e0ea0e3071c83850ed9f5a3982838d07112a543ae3948e5f9cbe415a874c10108b2107a4bbc51f12ed14262588508a1cb071487250e78c761b2a872d05720063fea871c1c721c336347fd4ff18dce12c47f850df83b2137a86ec28b038e401414d50498672277a823d04720913cde2b48f36a1b702c41f74c3f8ace30fa7c4c4491f12391a70dc04f1c360d12863d0c708d9436613a905ca1af11cc4f550d5814a1232869c6d70e1e16fa868c5a30b4a2cda867c3cd0759433621e8af09eeb15ec7ba50cb8a26255a826cae50a26261a7b8d04d13e53d9e0088025068915067b886510536151c2a08f66a1932bbc28989888fd302443f45065851615f41544ad384ea0c1a502ca051412281c832841695972b2c21e844521912b2e565844115a52b2e584844715952b4e21f8ad2a193110c56641cf804a004c25a81cea18f0f342464c338ace30ca72dc56d1cb53dc637b8f70a18b0ca41d650c39606144c4c950a589064292860cb010a26264285fc4830202115c2124e2187e2153471050bd8a2e3c0285dc1c10535416e6de82ef20b542e62448445082d38867108422a14b116485250b78382415a85ac66b0619185e30b815299d310f467450b384360a82858c475113542be2bc909ca15b3afc855ce1f0dda152c3f550a98a823632853c0ef0876346668c8598a14b040421246178ada184c30b8e4f0b5a151c14e50a3916a145442e502b85de170a465c1c7038a232a2b2ce4f205512e62c784b90ac942860648538a13f071c0e288d283cb157c2ad81e49d8f159c76341e583ca13ba84ec5671ecd426e70e8592a133070c46e509788f60fe420e8f97065201341a350518a2e414284ac577212715e457f506d896641b24c0c447130142460e0892c90b71444289885aa11f227423a8af0a11b2bac23a8896a11703bc7cb5089953611d4443508793da11d44325085809e012c211503f8a2e40fa841c51115c142060e08224a0ff071c8394f6d8a323db22ecc5d90b293f362888fcd204d402e19c884320161b22461c1c7038a230a83ec1e709dd41ee19c8ac4a0eb194483a507988920ce420646c58d8a19b283bc51f0afe16fa7cfc28b1f3d41d62a0829aa03715b480d50738382248a7fbcff7082541c60e288d4a0df12242df506d86a2111c2c986f30da21372835c28b0b0e175a6b5c1d906a235aa679c4b30a3e33ca68bd00305411ac635d86b10d4e160468b4891889a112c4484d1787e6122468b506999ae1ba27e0c3f31a6b34d48004cf1891233c27ccc56b1f311fbe3f7859693bb3f044ee50659412147c5015051a07e4142830c1c720af0a2c14d4ce799ce16b2828d0430759411e2889046a07f0094009903ea08702cc0529042a09b144c4a4504995ee14544c750478a26262a821c287079d40fe19a8329039d40e626984fd068940d6225903181ea3152814c0910f49225644a8893202311d456f489588e611dc44a5009a0060a7a7fcc273047d3fce2258c549fd30f142554fd78a222a7262acff918a93f0e0f883069f83147c4eb4d2d85de)))) (q (q (ReplayFast.packedGroup 6 0x1c743c18da50e3a04242ad8ded0f0611f4234813f0ffa16347d1858f003216443be910b0f861b8432d866b22451e0e00c8e348e3b006471a858f0ab61c7239bd05922451c7621d8f791049163e38e878302121ff42ba858f0e6e206423983f3086a1ed635786b9092d1ac622b8eca8b1f1c743c186b102123b2c22b878302121c7400c877d015a02a4246858f0b7e018402f86b1107e1ff440c8cf105c604e415d45bf907e02ac05480610f6a0c046c0458f8f06042438e883f00321df43fe87371032163c3da82ef19e1163e23985750b1e20dc26d8fad0b7d1cde38e878302123b2c22b86b1815a02a42468109107e1ff42ad806300c2017c3588e091b16347c40c8e610e2a1aec5098f790e6d1e0e3c1871d1f861ff2419c06300be36e23c1c7fd091216342c587b70122404422f84891072018402f90151ce91df63fe87e30f06042238ec0190e3a1df43fe878389121f9239cc4731cd240e424d471d8efa1ff43c5871d08ea1ff43be878b091215d439c85928e3b15d43fe85930dee19cc18686f50d76126c06180530612093c0b883b50dda196c38e80910b911df63fe80190fb21e0c88d85750b261bd435d8a130e731ce437686490ece154423e87d31d7244340e2877d10660b7c825511b8e160ba43df47838f361c2c1748782a22b1bdc33986f50d761264061830c89bf03641fb843683b7076c26f51058f8a1d4a7bcc4831ef143fe030805f1b160a9c68f4019803202a400a818f028d006605680a9091a156c00c83ad08dd43a622287fca18b03d4800471d90821c7285ac4570ffa206c37480f5031e1ce2859c291055142061f98434a0a3136c20b504380be0a9c68a503f81ea063c39b46b187e611cc031806100be01746c58d1f1c12398438787150d421aec358840d092a1fdc81cc33707ae0e8a730c5751cc216fc15384db0f6a163c41b50278122404273ace750ecd40560318061091210c421488390ece07646c3501189121fe2807c4571af13f1e2158d3a9f87122441f4fb185ba051a7d1c4890f6d392e239844b1c953e2623b84129e9736f48848e489e47018c0308d73086235ea77ac5a7051a175a737cc4f09b63192723cfb109c1386e0168fdf1e9537a614882e50551377628481b903fe08fa6eac6a11cd120961048819087a2092276c4ed150d369624190e88a1314442844da188ee40426c9c511204d022605d80888847168c2114d9188f63e8a6afc58d0596403a2e8c0570ba134fe1d88dd4964f0dcc017806c843f2c9c0dbc5a9043e06dc85a4b278dae1b8c3358e4f21660c3255dc0f51d752ab622a870c951b064c2ca426584ca3f4a509c475092d27662398f88936337a42188dd8935b0f141f7415782ae25ee16f903e92ef12dc6c8497385d2357c75c4225840208924b8cebf12df0ba40c94903888243fa0abc19102ad1bf62bc8fe482af1bf40ab8811887604047cb46fd9596055a31dc28d12e11716077902282af06440ab44238b4e1694546415782ae446c4c941cf867e0fec211415789e2073c4088156839f063c37e85c5154618ec89481ce8dfb055c0c78f830dd6385c37e911d090a105c7378ef5120625ca37ec18f0a2e410c862463b94ee0ba431d86691c2e170a31dcad3123918ae0ff8f228b8b25bc4bd895111a626b44d882e90afe12cc28f85c10e1e1c4438b86490d9e19cc75c8fc309bd073e5418a071b262c9a0abc15721a2063c66490c11c0a16b431d81cf1576285c4da893f215e09d484042d985d22b4a0e7cd3f02ae43440c790c1199238143718e4f09e211f428b82d90abe073c26981b92229073e70d81ce85b325dc86890c11992381437e86590dae1c3c882846d090a04fc2e282d915163e4417489d9142618aa0e7c18f02ae13c44bb81cf066e132c6c8820f08c2281429889771c0a430486882731d2244d47238aad142611842468da51b412ab666485ad0c761b8c7278aad044a3e646ee89d89c0b2b9c2398af09b23145c81c4d3f831e41424d7d1350a7125de4d789769a6734cc6f84cab9b1e405469e4c959b7e37442de8dd2941302048974a05940a364465582191a912816502821504363292502cc95042e34fa4b8c2e905a9055e0c785990dda1a8427891370a2e38140ab8aa512e22814242910508c2157c89d84d3066e247c7e38a0882af40fc702847d227a147420b848502ae11aa89ece05226e11f428b853921b644f47a3846aa27b055c81fc5710a2e414a702d137079f145c1e7903e9c0711cc54c4d339c0616f47024a05940a34ca89dc1b91a6544de0c79135207e3a4423e85170ae216ec0ab9136a273097c1065137891a11aa81fd03f075944d60599134a1b7028486d50f99aaa32d410d8db0995b36a4656821b1a953f1e0e090f89d2302bc7484e479c8e3f1a89ac0a5050d1cd601a8734a267028c0598a60a26308046804f5d80423d72897c329004d40e60088025207144b61408246a25709a41085129934624c40e08a06a24f141c103512585ba3112849c55f09a5204624188109d5b192c14d4da798d636c40fa8d78999315b46644a639d7229da52dc2bd024e0b12196c26d03d1073e1968da7039d14b6138852c85b30b644bb41cf94b6073c28b857109a6157c23e8a6302aa11a2531c47d219e3ab24eec3d106b50b6616c8903157208045314903882e27744814eada126) (q (ReplayFast.packedGroup 6 0x2e8a2fbcc6d029205543218a0716ad0d5e007828306ae01c42fb83a1026a04743434a078ade15cc58f8a07087a11144fe4a07963e15bc5038e1a963f15c42b78b3d1c36110458f81c512612cf62b8856f0ae610f42228e608d0f2fdc5c3842b17d91a161e9836086af0d5c29b8b4a86af15cc2b88f0f1e6a0a04141827d04262d1c1eb907f02222cec00a801b004215442ab853116a20edc1ab84f703d20b14160873302720e8c5a683d108522d3a1abc3d720fe044459d82a30ae215bc28084d521222d2418f83570d0a1a1c2f48e3b1e9a037c2188b39167a10ac5a7815518da12845a650918222005400d85b10aa2155c2b7857309d60b14160873302720f445a684ab15953cd6140800f20fe044401185710aa2155c2b7857306c60d242808b4706ca0dc45a48b4d09d63cd283fc56f059e2d12503c441140d3b3676683dea0bf0d0c605486b804a004c435505986862d826c2c0491b0941462b885730685410e2728b60a07f03043be8b27175140e6177911ea04f292454082e5155d405646c88c31209404616582baa013033c7fcc04300e13fce00880250691395623b8ae29c27122421a47e38b2e3954709445188fe11447c747298fc61ca27f8c2550ba13fa605c8fe69f8711e423646258c4a0a7a14cc02500460a627d1c5191e013e7e28890e49e77426c6c94f1d8b562ada789c47508e6228a76dc2e921ee448a147c28f01e20a7276cc4750dad39462b88e509d873b6c272484581ea2112744c36d18251fae7448b8b17120304341454b8fd6152c2624e93818202fc5f14e89971e14dc5c241a3833a068c14d4e85975e14dc5d041e1833a07cc0f04e758ade15cc56546798cf21772730cb0f038a24a2500c57d1fca415a4a6c0c11e75237e46f8a0103862532465c8cb2122267a728c23903a139062a5829a9c6b39042b885731c6a2322720c5710ae641fa71ac1c51329386e2b88573160e24840e289f89c1b013c6f6cf0903a530f628a8c3c9bd33a242604ddd86ea0ddc60541df849a077a6dcc0c1164d36962be8a8c961322bc07a8b088e0b010c3824d858ae215cc3824d8181ea212a6b1c343168d347e2158429182934560e28ffe99e3161c86f41f99d8607e2183c2e51c260c1c0ff8ff899a315cc16f8e84991f070c81b4c3d838e14f25fec0111e252ade0e2853c84cb0f541324a5f83b242ca02dc05500ae016c61e4a2b8aee14548564a0d8ae611ec2dd496b88aa10924adc96b1286071446048439086113484d4873809a107241fce6907e63942169c2f305220b4a05dc21b0176390241ccab714be0bcc515483384d6084240dc58703b237a23f2c3c706bd1f8e82c90248fa715ac23b86d68f873c843dbc01300e11ece49a88e5038e234a3d0c1c1038628323cdc79b137207044ad479b838a070c4a0477d805a01b2042c02901090d661c083588ee700a4036473f801e1cfa16ac29105a91d9e03b8075191d1cfe011834686570094011832a882b402420a47398d0217b2133c8731096076445641af835e099c0f3472387960cbc1b0423b84760884269471d8652433a02cc05700b20ab238dc5191db109be13781ec8917122c7f484668e2703bc6b1453d8e2614f48544713a1561652383c0f508ee315235ac0bf1c1a01ba358c56d1f3d1a561d883de8c8b11fc1f48772866b157c234846d066a433a318c6d10e2517ee3288eb88be712c436386d31bba130a2dfc5691fe1163e0b9814689c718c434a44df82ee3a4a21bc0550be50c3e03f807b047a1cfa13cc0c304f20f7c333864485e300ac2fd4259861e16ea0f1c47b0e0d07560ec84e2834b35e41538dc682133aec7fa86e8815b02fc037405383e6386a00cc7fd00320424029879b09121e242bd84571c961e3a029c019021204e421d87fd0b321bac70b86ed0d42024405680a9091a014c0d281e303a9069621d80530ffa166437686a1012202b4054848d034a075685a87f8834b16643758e170122018c030805f0912170c6ed8d7b05c6414415d87b309ee1e92029c7fd0b321bac2bd8567015a02a4246806300c2017c02989a504b23e8c38d87b70f422ff420b870b1a2a376c6bd911504ba0f04178842f20a206940ea42598ffa16643758e170dda19242bd806100ba078c3f290570372378413987c50ecd078e03084890efa170a084c0190272006421d80ad015212343fe81091d563f0c3cb81e30d6220620f1c83f0b021c8c030805f00a611cc1f984970d6e1ae435a86a10d5e385c73486e9086e10d42e18039207e137c17187e30e720aec2df410980321ff4084845f204d006600c80ad015212343fe806300c2017c2c785a30e3a159c2bb87c31f061bac70b84890b8638246c58d1f19a243fc12c842f20a203640b6810d034a078a3e1d0e90e3b1ff42c784890e391ce621785810912168c23984970d6e1ad43508e17034a39a42e1831f1e3a3d3a2c7c09100321fe42c780910ff21ff4031805d088a166437686f50d421aec7cb87391035006609580188b1f13fc41f40198f86163c00c87fd0fa6111441f8e73020238d23e9c0ad01521234419905e8f87163c3cd80ef0ffa206c37486a90ca23aec3e9458f815a02a424687fd0b1e122408488251b091e0e2398ff28efb410c6bd458f815a02a4246858e8e3b0424403458f87f211ec23480a9002a3de40a340198ab6) (ReplayFast.packedGroup 6 0x3845038b7e81db2de41578e9b16e5038604c856f0502047c09c82cf054601fc11880b5005a01541418213140e2f5c5c88077033e03642fb810d0c0a3a9c2e580e10ef631b40bb8b9b040a300a070c31d0ae215cc045834b181a0c7c1908c131ec2306a06bce89183902662b9800f00fe011411880b504fa0a041098bd1033e2ddc04c814902aa061c5cc80db05fe2fa4102860d0281026603f807b016a00b4141827d050202640908f0b02ea2fdc1d780d7033502662b9800f00fe01141188bd100f602d4032828304fa0a0409e80e10952066c636817717320264008808e81c32e1c032813d033e01dc02a821317e62d44070819b18da05940bc817717322fec5f483b504aa17c410240e180aa12845fd83b501da176c07040ed97f605bc03b86bd0862095412982571e462fb45f48bff07a61cca022c15f008903862b885730efa2c9c1b1834317d501fe05a802d0372003c2d982830502146412280e103c2030403685db0c0603b45af813916ce281c0c8856f059e0a8c08f807f16a6037c5aa40ed83c20304070822c80ff01fc7ec817301da31b20f0c0e1047103b62d885510aae15bc2aa82cf0272047c162848b1de5038605a85710ade15cc1b185370a62140426a80ed16ca30840708bc709d6043e608836920bd038605c80e081db15bc2b883630a0214c405a80c106e60ddc1b680ed021e15bc2b885010ae618840f084eb0686301a0f0cbbb02722f22087c2131d8503b626a8b6b16c613ac5ac80e183e6188430d903a816b15c42b780b501da03841eb810f06c60dcc29881e10a01043e07080c1016a03b42b88fed04fa096c0878b61164e179433383df075e0ed41d98b691eaa3f4a087c0b5021e03b212dc0e1042603047f340e181c2096a116c2131fcd0386076822d016a15c42b783630a0214dc29884d503c22f54610836904ae0384608425b816a08e611c853716c908e61098fe881db02d41098b57017203b47f341e789262c7a076c5710ae609cc1b18e8506e6079a05ac239069202d4076836306e636145d440ed816a0d2412d8239046215c42b980ed011614c47328325175103b605a80630692096c11c8231173e01dc03d8055001e15cc13e804516e200ac076801100922ea419283d304ca13b47af8bb3173a01b40b283b504a63a0a192cb9f176a3d841db8bad06420ea2076c283011d02d629880b4808b011408240b5869208e45d5836d04b608c45cf828304fa0d5c0768bad064a15c42b98343016a3d6427b815502be07a45cb8b71173a00ac06d806d10aa1772076c0490ae215cc0764357847208c45cf8bb504ae0d245d5836d0766096c03b807b04fa2ea4017831f07522eb43a28357079a3f4a1d4c6950a0e1a6434883a886af2ecc1ab84df174d0d5e02a81710c0d0d2611c82731d09096e11c827301823a120f3c343175107861b18213045a41446058bd3181e0db412b8c07208613ac7b085e71782302431481a1224d043e116886b0ae215cc027834a81fb013408240ed86520d2a070cf6118320c8448540b58ae215cc0088f08803715c42d982830a323be477d807b1fdd003e00d812b001d006e007835705020a0c2b887af174600b405a801500363be41d780fd025a066c5fb80d7891e0f9c58f8bf2816b02c400780e101c62e642b887af17460d5c00a801b004209f43998099970e15442ab82bf17d2079c5dd81f3033a187a007c10f0bc204842b887af06ae178400a801b1df20f945a883af0046003c04c8baf16e200ac5f783af0ae215bc2b9834917520dcc0f08b268133155c2aa80ed0502035c2b883570bc209f400a801b1df20f945a880b50046003c010857304b630bc1a4809883c317943338e8f08c102661d785710ade09cc29885010fd602642ed877d0c422c9c1b68bc109d6301a04cc56f0ae2140426a83af0c0619d434781e1172a02641e584eb178a0adc5e0409989aa154c2a8907d0546043404c816f02da149c385891106da2082488c5710ade2b5c48881c513cd2e5626a8c0f179a1a0c2758c1683c33a6430181f31e9e078481d8cf7054630147dc8bd88fd713545ca8b890fd62c9c27585db17063a640f9903a985f0d5c01683af17df0d8c5becee900d9096e1ab802d01ae178413e801500363be41f28b510046003c0108b8f16fa176c12d838f182210c460f83cd09ee30640f48079064a3f7c5e3425b875e01542b8856f0ae60d2460585310a02308426a868318220f2c1e884eb1832307c5e3816f04b63f6a5bec3570046003c2b8856f0ae61df43108363178e0d2428084eb18160da46084b51818204e45f943e58ade15cc1f283e708c1178605a835700ca15c43d780d705022ec401680e50546044409e8b910bee043471d85e116a201b4060853718392d461ab8023001e15c42b98363069214dc6068373183917de1518099012e05b467a8c03055e2f22072c56f185d02d61ab801500360a0c13e828101ca17dc05a810f8aae1554087817301d917de2b7857307ca0f9c56540e5887615c43d78015003616c410985f7091e12ac7e983d1079a0ebc072811f167a2dc45be802d163d2cf60158b1f182210ac5c74b1f81823cf2072c43b00ca15c43d780d7004204f408880e503ce2e645f98ba317da2fbc5dd807501820ddc19280528bef15bc2b98acb06c615c43d785570aaa17dc076811f140e))) (q (q (ReplayFast.packedGroup 6 0xc2c077806101ee0aec2bd80aa81ef1f641718a8c815733543d440458156201a00ac0ab002a1e5c07b87fd08061fa422d804481ef0fcc239844b0b321bb4350840f1cd200e437a86bb091e0054054809f00be2fe424d81051b721774745819b02921be407b80d901b6322c0aa8cf8802b1fa400a89a50031328e030805f05760b8c7bd4bf98af6392a4d2c0ef08b60c2a412c0bf1bc10416031805f00ba30ec2188c64808b017c4d240158fb202ac3f48ca30ad6100c1b1805f00ba005409e8105008a05240c887fd104a11cc6358bf9196a087c3214ca38876328c62a847308b61ff2651c45b0ffa04243e741a5834a344a648c4551f4d26960c88104815726943ec80ab015213fc1808c9109ea328c1778edc9947024403087f31f6e1d3a648c4ff205132262c585a0990f0fa429c4c8588fe12aa629c1f718a5320e2bc857d11e10c2e02e830a848b09a41224c818906109263fc0cd026e3fe42124c7d807e01c246fc8cb11bd31ee10a8c9298430104610807101463f840d38eea98f301cc03c8c90984313f46104c6d82ee066a617c04103a530860208f0698330fa487e43ed8596163480c4047808e074a103c3ed0a7106860d08253040d305e2b6847701ea339a607cac315c60ce457a4c09895e07142624c05a0e2239c0e181c512a52fbe573847711392f661ea853897af01dc1258e9e97ab01dc0398ca2965f43c44d48513165d2f4616f889c8c3f187c18445f5811217d47514bcd8ace3382535d03914d52f060668f02976b35546d881f11af12eb60fa8240973707a47f1826104792a060e28ffc820b002c00a805d020927362c882ce84db0f2c13683489107273444180f515012e5e02784d11cc90416082813c972b391407e4b7f94de11d443e4b7985ca0b52434c47310d12a2614681c515112dd61468a8896e729b42258a6e96df14445814b6b8e0e21f22dbcaf3113e279c57443358b7216dc19a84d294fb2a644e88707110d21fe770863a853f27cc43f80f514f903967fa829e81c30384072455d873e14e2122c55d0aae158c12245e18bc211b25b4c4571c6e38f41e88b5096c70bcc2e1410385e61b6a07fc0ff0206009a5acc47320f12d562c0906e844b144c112415188ee05425a9c475029d13361dc84cc92230e2448845278aa6149a3b9c0b90ee51c6e140871a943f146450f4b5188f63df23b3c0730ecd2cf60658f58964f15ac7ba4a978ad64032544c51121c115062b68540950b0edc8774a5f88ee3bb252ec3af1a7d28a628990e2943f0b6c89649e788ee40d2488c3c70585242e0638f5890d70e0478d4085842e02123a8c28d1d490d1e0248329068d09ae13581a88693156c3a8409b82e216f404d415f8692057c1b7836b06ce31ea1a4c34910d60dd41b88c7e90d737ec1bb8c7886930d246fe42938526375a293c5590ac2149a42ac26d03d920e622b8f8e9043195c15447eb89121ca23e1c58906a212bc0ec84e08ef7161c52f42b99d8216620eac58906a20752073c0e70572107a3a2c56719651ce62578cf08e1715c482546b38a3238fa292c6b30a491b9e7b8909c86930d2470343a985b60ea235ec0f51f111a466cf8cb7042e36ca074c0e90b1d02ee0f880ba8667144428a897881d703ac23542c389520b0a14cc29906651a3e146829e8c530afc160826d036118862b58f848c3f398c154461b8afa3b1a0fdc62303f518360e284c2806b00d419d8739010d130e2b686e70b5a1b1c32884c28c1314540e386c30c92130e72084c28c0f25bc7c146038ce6448a2fec4450b3117de0c1848c8be313a413745e1828e05fc23342418482245a041c083042e32aa2e5c3331c79090612089128b7f11dc641454385ca0bcc54b453580aa14d2260c6e30a86130217fc2db05fd149e199835c87cb07141f282a089db112c84e44df838a0a3475744b98a2216fa245c56d1c490f9680184c487bf02041e68fd08797156c2b182be87530a0418d4357990e32242de8c768693057c1b98c8081f317f407c4325855610a436d431d85be0bfe28c8a0c830b061424642a78ac2156415e4295876a05c435e427184e23f52141c3631c6d006e017801a845b097c82a401b86e6006a0d8c1b103d10346068822c84b703443e14173864e05ca0f2c29503ca12e2056c1f5015909561d883dc83bb0a9c0ee4245836a084211cc3890fc908b61c687b71c5108161c58f2083c30e1c7fc4173870a153a0b2c41f1ef23e920afc15f18fa0db4700415f86ca0da464241418a2a264a076c83915120b9452a40e594a62acc1728a8481c3038451482f314b9038617782e9143d037e41c82ef05d2288204cc4af09c1006e0608e9d0d29003e007809901be04e408f8b4d167610ac2148b49169e018c00d40df801e2d1404cc2810132037c09b80e481bf0a042b78099059e04745c3805d085610a45f68bfb003705e400d4099826a026405ac13717ed026602e811d0aa2155c5c382bf085610a40bb8bed17f6006e1e8801a80ff0ecc1ef400387a6000a007c2810ade026416782a300fe08c403d80b5001e16c42a88557050609f4109812b0272047c070848f031a064406f84df058a3bcc1d783e709560f4459e8b910bee300c60e80d901822f5c03b8ff081bf2dd45b680df0b1e2dba06fc19f0546037c30286091d4e3a1c10280ec81c3026409c812b016a) (ReplayFast.packedGroup 6 0x1f4e27e848289db365454f448395360cec2be8a9d0b4a14442768a98867715f42418a9506763472241c4830d0316444e0452187f244840f14483953a120c290433ba17e0cdc3618d9305ee2a72191c5a51d8d037680089d4801315f42ca86ed0c92400450080370dd6194c14580590daa16942b3851109623e547e681bf01ba1f4c372828f0646002434084470675037601b85950dda1b542d2856709623e547e681bf0dca03741918ee71df90a461458290996b071482b45d98afa415c2ec81f120c932ce1a884e099472cf429c4c8b8fae09bc29c4b1d8fae07b41379132938313f40ab48c383ea2c723f7d00113dd1d6e2d28c328b2f230c80a81c31289148e100851f0a110a4614889c0887314442cb86eb0b4a15f414584051ed10a961f9857d096636541a884e1054a10e2290c75b13a113762898ed8897b186c23884bc86ab12cc290835509b9076e259852303b51d4e37686490dd6388451444bd8fde0cdc25e875286630d74198841c98f315b477a40858172021261dc07518f10c962c08324843f15b410f40bb849a02ea60bc5a51ee513062b484c090b701547464535817e14d2276c47309d918ce42d86328973169425c408384e6020a0b2c3f902c928a62b6906a835b169c0d64819908627aa3fac28b14511d6e2cc86ed0c921b0c2d284b10eb6364a1d6c4451031038e07183ad01623e943fa45d7866e364a202c56709623f3420285d68f1f111c3c74bf9884630ca5a0d0b115dd1fa63f48912948b11142208a44933f11144cf4b319caa2262594c86508ee27aa592c89b08ee2b9245ac9e711692c7612686b4960f0bbc46b47fd9f7e2c72076c2db0a321ff438d40df81be03b247ec5a70b4a23f2511ca2315c12b5e8798aea889716946ae844b16512b3e589844b16492b3686b89ec958b2a941728a78954f28ec2398a38951b21bc23a8a3a9503227c23b8ae894d72a6423b888694d3245423a8846944711dc44b409b8786026a42dc85b214528261f98e12939b28e423b886e934b244c23b8846930311044f5497f8a26246a3cbcf130f2e2c1a490c44113f5236e222892c918b1ff411f48a18cd60c2243dc0c7048521ce0718f9687b725fc2898ac487b3113c2cb86f70ce61bd435d857d061211d417582ed1bc2126c1ed83d90c7915160e087ee81ef03dc2a2840c90d30bec0708dc68fc708043f148378a26226a417c5a70b4a25b2138c27110ce11d44fc45b7888216da17bc341217d044e16382f702260aea416c44508822a9a415d0c90896413240cc4411141204e57685ab202e2262403d0db1cd91ff675a82428ff3122450947f788f216ea1e5cb1b0dd22c2a0d8c3cb03611fd60f183cd01c51fce01f8e2a8fe3360449040e387f211ec2f080e308d91fa623989148fb3028486a47cf886611d446f42bd866e39a2091c123057916de222892088d716dc4fb440187fe10041d6858f08d51f2e246817f08d91f1e3c4819b21391efe11f804704851ef60078e908337066c56047ad90e6107a2e5c3c70b9509c623b8868832f065c13847a988ee336a3d2c5a30b4a2cc2072c3f301ea039420740a9891202a23cbcf1308ee22aa3cac47513c5064e0c98abc8f23008c2c7478f88822b3a2f9c5110be5150e3c78a230f1e150c52b478f94d60b9481c8a36836b06d410744df89be107a3c5c87b08ea29a23c4c88f08ea2afa3b1c0a31c611d866858cff03ee30ea160c2c111b51d6e19b87539c421ac2160c1c711890a5e14b82c08ea311144c0474f888a278a0c3c13d030e04523a4ce1d13e5189e2bd8ec681ff070c3ef82750c4d002e00580fe87bf002c1ef4271801609c23a0c00b1efd099600582648e67002c504429780160a5a392c00b1f8917f60058fd28bf7002c399453f80163d7a0c4c00b0311009e005802689bf002c70a430b8a2a071c60b42b98bf61b2a104c7252142024a0cdc5111589064e23b888e820b0b9418440f79f3214fc84e40ab838a12bc145906b1a35027e74a87c481232b3487a8ad680c7169c53240199bb235e426d8dea8017002c00c406183e22d02005c1990015017e23d8f92808b07cc68140179d32176c05640158a363342005c06100be011400b801500160b2c22b809f00c6005400582cb008a017c00b8457013e3aac0488797105e20643e784af07e616142d3872f051a39f2048c05f002e115c048879110261f1c1f9828d1b2a20b2048c78b0af2005400582cb008a017c00b84570122027e75587630e821d6c3b087530e923e1c2bc84af07e6169c3a8409189be1efa031c05f008a005400582cb10561e5441b857b0b2a1bb454087ca80c3005c00a801902563e5c04f405f89fa005a02ec2df047d011627b801781221d3c3c48017038a1fc427880910fb2011488387f8808b005400582cb1d9602443ec87f303263e1a00bc01500161e241658ecb01221d3c00b84f10fe23c7479b87f4802f1e240488ecb0fe63e1c37686491d721ef2005c05d012201143fb87a50f12002c00b9041002a167c048874f00c6018402f84fb09ea1fc43f981c503b234e47e38cfa8153111415c409f88b60fa427e910080bb3c3400a4045939a005600a87d9008a02ac04f878f0ffa17f437b86730412018402e830d04e6328c3d687ef0372441204fc7e90152027c22b830b0202066a055c78b008a15ec02f87e908b6)) (q (ReplayFast.packedGroup 6 0xc24172829e80b3016428d857d01ba16543768649001227cc80080ef140206e40d181db199e29d20d1c4570682134c2af842080b309c400489f301ba084c0d185ab0afa165437586530516016437b86730dea1aec37686490c22226c5778af70612343465a8445092e126c17587c7090e09e20d1c57d0b2a1bb432489f303460a4644d90c515c9068e2be85950dda19244f9900101de1b0c377889b15de2bdc23a81a309810a3e2a4841084e3064400480dd0afa16543758e1715de40ac58140dd80122a8201bc44708822782004c0dd006e002413889810ffe0d041fd845084e3111c27e874e8217111c53340dd8216002406e84fd09e215f42ca86ed0c921bcc3688271218a0a42085c009006e0374147857d0b2a1bb4324900101de1644085428f8afa16543768649200203bc50081b9051e0eb486282a5888a2b7a147c43b03b60d0441c84210b6a424a0edc447088a2afa0c3c4fd159500de01b8009030e13f40ed4187830e00dc00484f109fa0a3c38382918afa165437586ab0de61b4444782a511310a3e2be85950de61b44138cae3157a0a3c2598cb2830f064401b8009030e037401b88950012145c2be85950dda1a8432485a50b22280480081b909e225dc27e84610b220b3c0f58d79051e0af4138428f95c60764489427189a6373c25684070d61061e0c381db89e215f42ca86eb0d561bcc36889eb13be0a944f8418789fa002206ec681001100de06e8009006e15f42ca86eb0ca6271446e881b1eed00de004857d0b2a1bb43248591200203bc01b810b88a20b3c0784037830e15f406e85950012169427e84f104e211c43c4881309661d4c19b857d0b2a1bcc36881db096628043768649200200dc14586eb0ca61a2c308810b06a20d54270837b03b2209442d87271eca1d62138c57d01ba002427884fd030e16543768649200203bc23d805f039e0cdc290813f0afa1654376865b16f21bac329828b021616947b4851314021924800803700b21bcc368868b0c2221f45328a730f8229bc0a783d90966076c678870306f1061e00482f7020b16440ab4009830e041400489210a2216941388b290c3509c60c88441088a27e2004c00908822b82082c18701ba09c408289ef16520cea082c307020a15f42d28a231ed104162be85950dda19248008a01006e1bac329828b00b21bdc33986d50b4a12c47ca82910fea06fc358828f07ea04147bd85cd05d618b43498ed50a120ef46ff4271832209c2155c81913bd09c60c382ab05da09c419d89ee85db0aac0c382ed0b4a15f43cb8f69060f420c3838faa85db15f42ca86ed0522368466842ab855627bc155857d01ba165437b86730dda196c50081b905da0ff428782df060e29c2176c2ab030e15f42d28ad71ed10aae0a481870afa16942888291159a3b1a148c57d1ff63cec01d85950dda1b547ca84b10dd6194c32485a5051640040df86b1087201641fa83f71de1042e176810b0555061e2be80dd0b2a1bb4324818705220e6c400848320450e6e2be85950dee19cc1cd899f1da6236a1cdc57d0a2212c470f844511bd0a462c882cf0afa1654376864905221f74241847f08aa0e6a148c18701ba0a441fe85a50afa14447fd87cf0c350a4614883fd87fa253c3f189c887fb15f42ca86eb0ca61bb43248a0107fa1f8c17285d911990ff64ad90b711f5061e2c882cf0afa16543768649097a10ec0c3880107fa120e07787ee87fb11fc1cdc645084a0e6c078418781ba164416784bd090610ec2be85950dd6385c08081911ef232041fe8337030e3f341cd870c897b164416784bd08aa137443444bd81ba20b425e89ef211a15f42ca86ed0c9216948008f6901de13b4109857d0b2a1bac32986ed0c9218642ec82e514e113b622b8f96897b0374416857d0b2a1bb432485a50a223cec25e84ec905b0a447628afa900311fc22a857d1f9a002419b842507f61ffe22389de8fbb115426ec57d09ba3cea3cac79510c51c36223870c8f8f3d941ec470d95a240ac56c46198a2215f42d287c71f7e3eac3ff880107b1120e241800909db421c19d4483888a2baa19dc5a50a22186a148c1010afa3cec0d1c33700bd03c623f8c7f0c89037619d81a301ba15f42ca829115321bac35586f30da2110427e80f108ee13c430c4291852215f42ca86ed0c9213c424183f109d9120e55680ef0905037606e833b0afa165437686490e1a275444590c515511c3628885a514d6186a322c4550e1a04f41fe818d0229037606e81a287f711fc22a841d07f6306432284f71e5d037622a85c50afa1654376864901ba1f4e7e684dd866e36420e5c5a509b9068e416833b039503c62be85930dd61aac37986d101e2273c3e989d281e312ec2be85930dd61aac37986d10dda19242d285672002415c36b80370a2613c430c90c501e22a4c3ee8aab09660d440d18a288c33221444482a51119072e66a89d1097615f454a85930de61b4437686490dd6169482b84f10396422476341cba00200dc2d2851315221f6c54f888709660d4451480f1034713841fa81d91fbe068c30c81ca99ab15f454a85930dda159c84485a51fae1b5a416c4fd105933462d285671ead20b619d90890b4a15f454e85111d8d1f4e15284f113ad120e80089d0867706443e984830afa0cec41685930dd61aac37986d115322a4415284f1153d) (ReplayFast.packedGroup 6 0x13f4053828100a1038e4398f971b220ca40714051814e15c428b8f4300a2066412c814708e21d12053c59102ae0314053811282cb0fe423d816482270144089843b079e21ca12cc445088e2b520a3c44f2191044e2c8805103322b2a028c18f09e201440898517062e2832089c0510502140c0898051018a145c4bb827f09a607a418882a68227140c7228f6700a244e418280c505460a1413f8ff903d2044c0a38311057604846bc91131a5e366c17a8dc683033f0c38e846882233d9c1bd405189e216444e080c500a2029e163851b05b608fc1d4854106f644aa028c051079e062c28b819916a2024e2468f4717b101ee1ed869280a316440ab80c500a2146c16d823f058e25dc89583a880a31644062850312ee083c28b819908c2024c15a8571075a157c2b08559096a18a4088807b0b7209642ac85710abe15843148111054e047408b8051014d01ee18d8181023a045c03d8051004d0ad62c880c50a0625dc107819908c24084502882f031639140a384cb172a0cdc28b88950ae242542a28593027a1bb435085d903020ad418383f1081a23222ecc665077a0fc42e0909c8a8b0e5c2ec416582ca0ef22a0c2db1216091a281c2c7018b1a0406241d583221182062c1d50a8228e40ea8541018a13f42238abc86470c8c4f940c58012151450f80c509e207542a0897703d60a0428189128a8b186c0ea85410a89186e0ea854113d515164898545130d1506220861b03aa15044e68c5501ea21ba30dc9b70a83150430d84f103aa25dc0f580091ee211041408a1f018a140c46e45418c3607542208b290a81186e27881d512ee07ac00486ef0afa1654376864905163c6407a8591108e42dc42b8281143e031427e889108c20c1a2a1c0f51c1e43120eac4fd03a915063ad89f28a071f1409c830683ab075417f800883ab1bbc39384f103aa140c2a0861b0a8614ec2bc857d151a1b722a1c5950dda192485b90bb151a151c76345418dde140c0ea84f10d3a15e48438ec7088e018a281c0090a2e075428185670b321bb42a0885708ea3fac7218a0c8a831bbc4c4450383aa1c9c37785030b321a5c2a045038dde07542cc86ed210e159c7f589c483ab13c439386ef03aa1d442a18503089f113c1ed450394762bb437e90b683ab0f6c39385990dda19247b8874f0de61b44278898d12ae15e40ec81d506a21384281898e8e9f42dc8868a1a8c37262422780630f12186c4aa4541838242dc54685408e4f1bbc2788c8314d21c4c47e8ec68e2725fc463470d888e2992381cd5518d607dc6d846ef8332002236ec61b149a113c519469d93ca113c5014543888a1a7206fc54306a2037a36ac5b9048d1ac67348a6c8d3b111c4f1469380c61e2461946459a9635bc0f88da88527269407b82928c4716ac73489128c3304f40ba81148c2303347fc45e7873211822eccf5119da3fe22e2caaf1da62672049c093223208222e0c5ab081a41322dbcfe30f890c3e23c8468836714bc0af407b80f60c1c18740a783661d0405381e8861f28141874549906e215a290c48118a207c462d4513950610f453f450988e6261a276c58703b2391c3ef42698a32028c13e8269118913760e183fc898316dc498843d1251024620380908283050457d44bda12e21ca24dcfb3160107be05981ee890f05d407343fb8936121c1fd449b9bde31c41b78df0890f0dd41b38c728907120c17982ef14b1120e50d82e9144911465458a8e8897160c2e088210e2110462d190d2880f101c2088b0e8873409c51382e905de2872208c33915f1101e19c8ae687fb15a471c43fb98ee0da46fb43d98b46112a1ded0c708d10eb628b84d287370ce456f4205840a13ba1bdc517096e134a19dc33b189d0d5673f822106350d06009835c867735cc1b68d76860f0c1c8178c4b03ea3522183cd6d18a634ea035c24d00d50bde497892513b224e2176c37506de372a035c0bf03ea001613d800500d50bae7a981f51b060da46c342e79362344a149cc3f12550a4614982911a0e31a215ecde71bbe141c6cc42958d3a1a7a148d06306ca318a13bc0b31d6107f631181fc84072a446798a9e834715e42bb8ace81e715ec83640f184060b9a004c009148203cc0c880f1001221bc4db87a9147103c607981a3001216444db8a4309fa0b3c50d871301e109c6524847710f1068e0d180091479068e0d180f3001209c40c889cc84e311542bd87d2839f1bb40ed40f3801209c40798471154e2a3417b8101039e148409f8a31144a26dc50d887f148503ce07982770012291213bc00904e203cc51c89b70b321bac2bd83f309e228fc2598c79143503ce00482710b4a03cc8658c3309fa28c2079c00901e6111451d40f38426002413886810b3221bc37686f50dee289451d87ab0f4e26dc30886bb0ce6284c184830d093612141da88ed02e2093c13b82950bce0a4407986dd16a604fc0f142918b321bb43088d190112054a138c00903462a9c54681010af63e5c02f843b066e3cec51e41a38012068c2b385a50dc61bbc0edc57b0b29068e2888a3c80b3217407a8998801300244f9857d00b216543768649131e42dc004891a81bb2b942398aee80b3002413880590afa16543768649052227ca02cc0590afa16543768649001227cc2e2900080b3037400489f30afa1654376864920021bdc339827100b2))))) (q (q (q (ReplayFast.packedGroup 6 0x76485b827503f1150639b8b148a07140c1d4452785e61dea112c27503820894788910c8a430334716450989f613f4282c50500a22b1a282c4fd14ca14240dc84fb09fa13c475c86510dee1414563450989fa277a282c5951d7e15e456d4503832a0b3a0efd0cd15cd067612681f119dd02ee0ce80bb03e2077a03fc66700fd0ad615a901513aa07044ba431d932a41cc4fd419382020c740c983cf88763e5a0c9c4bb208e0f3c0c9909912910f3e29e874884b3096400442c1879e0b02263c1c7098d13b62b68ce689bb139c7e7407f86ca01fa240c675056d0116022848109ba07c4290842b186d1376624842b1869120624081f703ea419a1e1cd8703e23582022c3c3085633f40228c38899723ac47944bf835e1f5c11e44b781463cca1e1c5211a890f061e183c11bb512ce1ae8dd881e703cc6a644ad9fca0a82235cf811dae090a208c2e307511036208840c88ab1f941af8fcf135d073628d84b7039a134a227c87b1189112622190ec852f122414b444783820392206cb37215e2cd42598c16852f160483b863119e504960208125052d0f6e45b8a0f01ea2c42110c1a704410f664cd80f510bd0aae28a82aa879f07140e189468737071479b437b8b463d8a0d8c58d0ade06c415d43358a2a0cd21bcc3f3087e402a19ac1c707f90c961f98585152d0c8e22483f3091239aa18bc50913110bd625d8c0e8557168c0e3856905550ad625d8596827b184409e4221950e088429c40ed832a03b2062c0c50fd10aae371856507f9068e0d18c12854f00946844259831e0962152c4bb0527074407b42858a2a137213fcf371481096612c80a9037214f42888a01148109664db857d015206e42ca86ed0d8608ee81b89f2815301440548afb01ee01440548a9d1d7e055e4b78a708283385c3298324815308ec0a080a902ae09fc2d3862704b22d0213fcb7f14ea29bc2d28e5c81531444581823b01ee3afc37b86730b5609fc89180a9153509fe2d580a914dd08ee091814182822a040a0827f113e0a1455b823b01ea244a142c5110f522b9213fc9eb13e616942888b26828309fc2d58141165109fe75f86ed0d4219243a2851113e62b9444d80f5054212fc621425981c610ec2cc87210dda03bc36185d700bd08ee5e6853b0a8e3c62101c4af09d9072e2b48de88137097404d41b78b5606da076c28101d9039623b80e4815715b405541a386d230320c9cab7187a231a0abd0870af60c8a082c28b051a23a207bc0f7020a247c0288afb16de2ada0a3cb4d17ca07dc5d840f7831e055c07b8199020a0bfc75f86ed0c92051c0c988f71576211a0c9cd15038a2dcc52f887c82af03dc0cc810500a242343a282ff0ffa055c84189e71f55055e45a8b0c828f29b468a891282832adc4d28744820b27dc07b81051d7e1bcc2bb82db0a320a044f982ff0be6147c4f884f70555041602889ee81ef014407b8105028e050461e8ab711a9051e4fb810581ee041407b89491d7e1bb436188dd191e27ca082ca2b118e28ac68a896681ef014457d80511316014448b8ebf0dda19244f7910d14e103ce62383691a9d03c682489ea818b2b5c78e8acc80f70e6c575405189e213f4082807b09fa01442238ac880a313f484a807b00a23afc37986f70da219cc0ab820322461c3203dc07b09fa145c0288147018a03c419b84d306f612d440780f681e342542c986f50d761bdc33986f30da21a2c376856716062bcc57f8aa51016203444f8ac9039612cc1bc835101e6284c1848d0d09c23d140b881f5150903160a3807b09fa014406282a3032642542c986f30da21a2c376865b0c920cdc5818a7913ee2bfc5528ac91d720a34259837906a203c427091111e89064e28b84d30abe32420a3d0950b261bdc33986eb1c2e1bcc36884fd00a2051c0ab8203224629bc77b8b5482af2a848918a74828f01ec091c45501c503de005805e80f703dc03d810b88820a9203dd09501ee165437a86bb00f62ba456f87f9112501ee84a80f70b2a1bd435d86eb0dda1a8444a807b0a360fcc734833709a612b4235815718f227b43fc886481ef425402880f70b2a1bdc3398123028e064c89184fd0215064e27e8902828f13f43c74123888203de03d8123212a164c37986d10a3601440a384fd09a60cd4256813f047603dc5928b31150233cc0c940f78b261bb432d80f714fa29b40d18ae88477164c376865b047629ac5948a8108ee18ec43e423b8b261bb432d86eb01ee29f40ab81a313ee0fcc63c41a385d221fc7c886df0a0a27ca0abcb6b1389051e028814702ae29ac540860714d9055e19b90950b261bb4350805114fa1ac43038ae8828f42540a38a6b164a2cc454084770a3e413c43e4147866e164c6ea86ec824701ec28d85710fed01ee27e8157112a048c0a3807a8247068c4158122828f014444a82e317f2166437b8673112a41347b890310e2629f4569885682470f6476340f7a13a30fc2d28a151aba40c445d407b81ee031428b897709a615842ac815700f6048c7dd8a8703d208ec0518a6080f7014407b81570a2e134c2c88acb0a4e118403d880702bd03de0ab833700a2164456585990dda1bdc32486a10ce6051c07b904d1ee2170435e854d2176215a0abc51700a215c417087f6828f188c14940f7912a30fc14980f70b89044e0598e76814f12042908c4880a3) (q (ReplayFast.packedGroup 6 0x1fe05880b306223cfc1a6822f046211aa01cc08901f235c40038d7500fe35dc09b8d7906e2013466c8039081219ea03fc137072e045c6bc8d7101120e3404e8f031a6e01fc0268cd901b2015c20480071aea0c8401c807901720cf406385d30b9e17542ff80fb038a046a063c0071aea0c840268cd9081200e405c833d01b206fc0de80fb0c02175408d40b9809a336406c80570812001c6ba8321007201e433f86770cfa17542e385ff01f606ec08d4089811205d46b980b91af2109c6bd80c701a63d1c6bb40d39ae602e46bc8089023a313c1b7804d19b200ac060806d0bb619d46b98007099a35d2063cd73017235e42138d7b0112001c6ba83b9091e128c6bb836b01a6013466c802b129902e609080899ae63414044842b026e35e2050c3d50a5902266278d051ae610c42158d7b1af205e425080891e8e0cea044c04d19b200ac0038d751ae60ee40448d7701822df200acdb901820052044c09d073a0216251911680ff00f464c403580fe36e200ac5e50cce1a52003c035011200d46bb8015006a031c1d980071ae202146278db90bbe030402a809d086235ec23183df1a46092403a81671d3d025e0268cd901b2031a042c137006900566b9838f1c6d001e01a804d19b2005464c80b91ae60214003814b1a46048468284310251021601a83c507260b0a00ac0350732012404e808f1e920ca41a28015068d00d604280351af502160428013219d021638e8d71009a33640508d2301b6021464c8d79013a023c0a48efd0bf2182c0a1809702ce0bc468280d3823a313a042cd790102034c62781691ae60dbc3b9808501430e94050812882d30e9406980a11af6313c141816881a7034c1978e271af2013466c80070296348c08e8d05085204a62318d7a81f302740f040d39ae635e408e8316814335d401acd79084e3d846b9403187de11fc1a140079aee02f40268cd9006202846bc80d31ae20dc42048735006a17ac00380f881a702846bc8d77017a013466c8031013a04a4193816b1aea0ec404380d30bda0d8c1bb8667189e0f8402186f1092627746bd416b82520c9c0508d791aee013466c803102d635ec24983b5163e313c0218387202505ae0948283013a164c0b4c0810ee6118c042c0851a4504a60508d791aee013466c80311ae60dac1d980d2822f047468240a1826e013466c8031189e028408b40b9870638da050cd77189e1be46b880bd06c60cec141832714ba3f242f6866707c2123c73d84f5064e2da42304085809a33640a580db0bb6177430585e9010a050a044c3c5073a0b0a042c04d19b2052c04e816b02d235ec6b783cd0e4a17ec042404d85b209ac026809d014235ec2518d770252313c04482d0814306a42148d78811306a46bc83770ee6179433385dd0bd202e4026848f07ba0edc1d88d7d1aea020404480a11ad106a62e28597035219046b841a9809a14fc2cb85c50262313c15b83b1035117160988c4f1ae617146bb833b07660adc6b880c104d60134247809d1eb2326479c87728b8b12a4026459788b6013215bc04d091e0ada2c9c1e1189d02166b380851ad114fe2548d7684d7064402641178ee602e4792404d822e01341ce838b04d635e208dc5370a5e35a46be82511d45045e08b8d05023635c40968d79009a10ac1c28d72856f36e42f286670df5046e15b8d7b025a046a15bc129056e35da168c2d119310136096804d1ae2027429f84571aee31f415bcc4f1b72176c33a82b71aea0f3430e453f9af6046e6bc811708523412026c11b1af2013413544578792187208dc11b08c2099627d8342809b046c0268f148237046c22b82651ae614fc71b8b508a7f3ca46c84265823609946bc44578236364408d8d79070a09aa0d4ce371ae9046e22b84191ae2046c6bb8403035235cc0988e37189e35d41b9802f09cb36e41908678835310646b8811b1aee100c1b2831f0262313c01786791b71046e04e81a91e36445c6b98d7b09ca10c408d44e59af635cc2138d78862f10ac68241a9a01e06a421d8d9084d735cc132c42b05b106a61ca809d10d635cc20c8d79222e109c6bd40d3817a3b3404340c782423412050c3b7076a35f41328d7a813b031c04e80a50142028c2fe8d69019a313c13581a91fd101fe03f85e4816f1a546ba40a19af6028405180a50a7e32640698d690352028405180a501aa35dc29f8c99019a313c1da826b016e3b3427241a98426086c10b81a91a6d0b6608b8d04818f031c64c41a98352359a135c0d51aee02941b1826b1af20dc41b58d711e2e35ca135c26b014a0b647ad8d7085b303546bb8373019a313a135c0d5019a0cea044cfe90112084c10b8d3704d6359a08dc11b1a090ae633582d8844b1b143ef40dd838e0ae47da40c5818a0c5c2cb87e901ba164c1128acc862f0c5c56645c1a03e1f7a18bc471112a449456b80c5038e03745ba8592818b164c18b85c1018a1bb22e0ce0502161662062c6491c0a2b3475c81b900a203122d3c58d2205165e7018a9a8b2729bc2398a6c862f0c5c44a858588e23e722bec47f12d50a3e353828e860f13ec5604045808a0c1a2bcc91d13ea07044c8456988f212aa02ec51900b915966e984db1ae10f661ec89508ac3355c6d9821b196d15663d985590f42427c4a84559926a1e844d445458b5a41d476342a98b060aa488486da83f3) (ReplayFast.packedGroup 6 0x32241648337053e13fc27d82f303a20b444d38983119e071417b42d189f60cdc09e805919120b24168813d053e13ec0e882c9191201640cc833705e613fc0e084c915820bde2218d5485a323c4168893285e7293458d89a105a30a2c0e38414853f13ec14f84ff06850a7e16d829f08f61c2a14fc52105b60b2427f8fa30e7e106c30c420194aa2c4c45c8adb07e611dc21f8d34827b32244f84059991204f402c89f0827b04f41008c8900b22b8a100c059191203d40c78898831b22e407a8b1282eb0634456413d81de04f202cc0ef027a0bdc0a482d102ea32241648059125607640038e110eae07ac3eb82f100220b6c4418161133a32ac1008b1680b30bdc0a482d102ea32241648059000e076414f851f124d0a7e17b82d102ea0b24644814900b2001c0ec8199018a2b7c2448b550e2a1aec24b844309fe243202cc5f110aa1d5c0f587d705e2004416d816100b2147c6e4856105e625a202cc9f3053e01641798cac85ef0b442d080ef0ab6322416482f7031e0be42f88e1110aa07ac3eb82f10022199416d8161083e2164453851f0d210be60c782d102ea03bc00381d9027a212217bc18f05a205d42d080ef0ab6322416488a910a6107c0ec85b9000e0bc642a87d706350b460cc82f101ea0b4417b843d031e22c217bc2f101ea0b440ba82e7031e214a173cc890592076400381ed03d602bc0598021004a12341b0811505cd0bc61688175033227b447383f309fe13ec4f48a0f0f860a545ac42d183320b42170c1d9038a001c3ab8d5485a313fc168817507e6168c170890d09f602ac56042e185a203d40ba83f30806031427d82e1031e168c45580ab10950b8621f84890f6a0c8a168c403018a27b421e82d105b3147c4f942d189123eb45aa417581de05d409ec4fb0b42156c27f84210e7e0b2409e811d0c3105d61648a3909f613fc1a184fb09fe0b245178a3d087e0ce46e74157937203d443a410182020664071c17501c610ec0ab857b0c4e151c50a908b1e31055e2bd81010b2a0b4428880eb153a055c57d42d195422c0c4b78a7482eb110457281750882357407185110c4d05d62208d5d02ea038c58690830c4d05d6075810182160f3c077810102ea11142bd84ad13d9038e071819105a1038e21d80e305a20b640758a2285b316ac0548b25150206e42588cae85a30b4421d80e301890b4640880c485873aec53742b799d631a2154c28b21d60bbc82e81f105510a7628c81d0851f3ae4537424b88860d4a0cfc24b033e3f2a141c4af066909ce2578cb5038a4012137c27503861702112c22515a509ae153835c84af071415083e5051e193a128c56d091606b42d682730372198c315823e84931b0c0e2854a846f345c11b408b85be022a11bc515098d08c63ab84be845f15ec421408581aa021210ec5a50809060623c818083fb11dc2a141e788ea086c10e861683c303ac560419d8ace151200bc02d002e06720dec281143e1c6c01e85b68377147c4b940f781ee13ec27882cf037607340f5800700122c8c52741bb89e213ec28d84d10376001c0de8051149e076457e41bd80a224c20ddce110fae09bc25f805d194503de07b84fb15e106ce2688f59143d03de4f680f70372280451d41a987522154003405f9b22429c02f418d81ea2b7a0bac1b9015105ae2cf8c5882d3071413a860903f9059e1f68ade82c7192465a413d9ce61164166813d0ab610820a1c6030b59045e27d89c0820b27cc28f8a1681d703ac07cc4a7094a03e2075c1990ae2145c0828f27020a03ac7b5897b0f22045a075c57105f20414251818d01d5041608284fd1782134428b81430a72137428481b302720a420a1c105188a08dc0c882e0820b13ec082412998ae363c0fb8d3c823712d4269410580a213c40824117894e128c1f38401061d04165828b0103322bf4551851f0afe3b6c53b40fb9b66355c0fb8c6e81f312742b440db931e147c4c640d385ee243a063c79b11ae22fc0e388ee8173301449b89ab0382283a05bc559174502c621e85a30ad63d8a04ec1d9000d025e07a88aa8117022c121409587f60d5c69983691c1216f4705408998de07d46d9407f9cde31ba036c3851cf50136082829c8073234c49d88ff0ab244c4472401599a6337c0fb8c2a800f00e4627807f06c6013466c802b011200546b883811aee030403685e50cce001c05b4015802a35e403f8363009a336401c8c4f005602240038d75081213941c58d76802b01fc1b18039189e02240038d7507120e0c6bb80151ae101fe04b8d7700fe02546bd817909463d1a03fc0971aee022403f8d710072313c1ba89111af1025604b8d770112027471e8013009a336401c8c4f177602c45de8773017e32646b48163104e1c0479880948163001c6ba83bb00fe35c419085db0cea0e9a04bc0071aea01fc6b88039012e313a04ec07f1ae200e46278089000e35d41e38d77012f36e424085da80ff013466c8039189e00ac044832706b238f46bb83af07a235ec03f81e71af101fe04483271c7a153c73d8097024202241e88d7b0072313c1ac8d77018235f41d784d500aa001c6ba80791a0a05bc04e807f1ad2094404d85d11ade0a8c13b409d8072313c0608d7d000e35d403c8d67203a095c2928ebc80ff35f404483d11af600e462780c109aa01540038d7500f2027403f809b1add))) (q (ReplayFast.packedGroup 6 0x1cc40e817d0cc218540a8879c82fb03dc178417781ee3d94307865905e103de0a280f700ea01dc0b38f650c1e1964176416782061cc207bc1770fb61f0403a80771f22198430a865d1c9e1e340818731101201d4039815102fa03ac0b380f682fb2024081817d103e205427f845d097905f639787591012040c27f845d097a1d520aec103052e1e4c07589ec82b713d4404414582ee1f6a081c80902ee0644107814502060b0c0ad82cb00ea01e40398077196234ac6cb815d02fa370c174820a82b7051408182c300f201cc3b7815b05960554658415b80ea01e403b8c3b1a5208cc3c2874b038234820a2c7c10206051417d807500f201cc0da87b905ca0b546988cbd0cbe056c0ae86d3188a20d47ca883c836b040c0a282fb00ea01e403982e91a62055465e414580ea1eec3f387e10f461b84331871716c5040e03a8145090a08340da82290f761e8c3708ed1020508a60da820d028a121403a807704521e1416e878084530b0c0a28485041a06d411482c900ea01dc8878d010afe160c0e3880309e61ec2114c07500ee0b843b741b5828a1214161820f036a0b9a107c2c30ee21eec03a807705ed06d6106807500ee06d45378f910cb60ae43ac41b5841a0b0c0da8235028a0f34107866b0e1e2c543a5822915a5083e03a807300ee18d432d8f910e9608ac122420d858606d411a8145079a1f9c3bf87d5041e0834114c2e30bee4042106c07500ee083416b420f8faa1dfc3f380750f720b9416a820d8cb619ac5698768836b0b0c10682c300ea01dc0da877105ee1eea0dac14508c601d403b81b5041e0bec3cf82ef1a4d083e03a807705f106d6242807500ee08a20a2c077028a06d41078073194e0574161820b00ee05140da83030f760c3c17d879f05de368a187c2cb1b390c0e16181b500ee0b9c03a8581221e0bde3c38d0103821d32173c07500ee1dc43b7877f0453160488741b5836a0c0a105c15b041508363bf87d500ea01dc3ce8ab50ed106d626a8145041e01cc03b8723036a0c3c244815517aa109c1a88ca508be1fea105c07500ee1dfc3ea879d1a02071c85e8834836b051410784d50e460554039807717aa136c64b81b51d9e32820dac2f7062d051610782c30ade01cc11a8e2302fa0834057814508ca06d42c6858b022a1c8c401820b05ce08a418b8c9b09b632ea18bc5bd0fce1f5417287b88453331c2188c8c841711f4105815b1e01083e1618229041a083c059881684531d9c2b782290e010c3e03a80770fc220a45378c5f0afe0c0e27a880285f30b2c69242f780e601dc1658c9e853f0a7c3ce42f390821f02178c8410f390bb67c887c085cf327466584db19890b863b682dd8b06443a164c7bb0f3e1f5486c874a82ef05dc16482d188ba0082164c17705a220ec7ca86d90cc60b243e842d181d620c2164c8410f310a7e7c5884082ef2024164807900ee05dc4f6882914de208c420865f0da614347ca880309e6207a0bbc07900ee05dc39687cd08ea142c122c4fb0f9105de0bb84fb048a11c423a829f0c661caa122c07900ee091479589f2848b01d403b8c4082ef13ec010904705b6167c2cd83a9050a09a40bb82451d92048475442c98ade0b741149052858711f47ce42ab94e62a7c8918afe853b181c248871e8293052405440bb89b602ea14bcf650e550a3e16189ec850b1464140844e848f3b8c123427fa10a074a101c28f13d906a65bb85ba8087109402184de808f069c023416583820714465895b0212265209ec1c50382262a07ec4cf05390086166802080b3153c7a08f6c8043016446e80fd0b4613fc27d8059027a16842ad8c89059206640c789ed091209fc0e8802102ca12bc1018443035207644a088610f36145423a83fc84071e5414289468353362c69d8f2d18520b020b2c9b9158207641a884431b0e3cb46c5402180420bc207ec4ff09f6016409e8c89059227a44df8a0f06a2076410181a912a500862dc81eb03da00840578fb103320ef202cc4fb02ca063c164827f122e13ec0e884ff02ca2b040cc813d0592016446f80c708860b9a02cc4fb09fe0594560819901fa04f402c8c8905920a5c14581d905ce18941ba8d4c852f2b045298a4b06a212242218d611e5a359213fc2db075205dc134830282cb09fc48f827f059232242d08059027a13fc0cc855b01fa0bdc0b28575122a0aac179829711a109fe1648c890b42016409e84ff0332156c07e82f702ca071413f81c50516076417080070c4a07bc1764165921a059451a8add03b20aac0d4898482cb07142b68511206e1b2c36386511c32201451b40fd8592148427f84fb0e7e18640c780fd0332062c0b2429f85b63e8a0f7c35d06be00940f7413d89f616842ad8199053e0bdc09e805919120b24168821303a20be452a8b2d01720a2c28a8ba51cb50be61558af485ef11c420e80c485a306642d0857519120b444978939119e0bce16d848909fe3e8c1d4890d08e20b8c22442d1833204f402c8c8905920b4452a8a51149a25740e28a210d1e191c70b84110b850b460cc813d00b2322416881c51c3219343639037164204f416881c500b2386432786a7053e322437482f31b222c4a179c13d05a2071402c90070e1e386432786a70dd20a7c64485c305c60ea46c8899685a304f414f819900b232246c88cd707950a7e0cc813d00b2) (q (ReplayFast.packedGroup 6 0x1a6c2ef8db90efa2ef4064812b023e2db2064c5710ae62fac7068ba2817b2e4c08f8bfa816f2cec046c11f1689021e24983b50ae215cc1f1836306ee0dc46b1408382ae291a030c08300c22cfc0fa8b9c80c307dc0304083801e2d0c5d081f31771013e00785710b6616bc0d3804e80a7003c0418b5d16ae08545ad403b81aa1c9201bc037168e00ec59f404f8f7e0742019c04f0ae215cc6f6400f801e00cc02980630ae215bc2b989871322262c117898e806715c410981d1006500de017802d175100ce019805300c614dc01b8f51007a2d845b28371026e2d9a01bc213006614dc01b80530ae215bc29885010aa6154459c8b3f0ab2021c277826105263b7a043c571042615bc2ac857301723afc37680531b0a2d1c12081fb027a27ba01bc05300c615c42b9803716ca0dcc82c403780a615c42b785310a0215cc01b8baf010e13ac6c28bc7181607cc120408780a6018c2b88573021d00de064805300c615bc2b9836d06e60ddc01b8c2d18260754046403780a615bc2b985af1b0a30340ea8208806714dc0a58213006e06140198bf2806f084c0a5825f1fba02dc02980630ae62e8c5fb844d1c6a00da019c0bd00a615bc2988213029615cc230848f030a02dc5d18bff00660edc1f086990bd20524043418584be3f720a5c0530ae215cc1a1814b00a615c42b785730122040410990470482076c376864903f61e9461989ef038206120a5cba904322f4a029c05303ae098c130819b023b15442ab85ee80a70c6406080531689030608e839107421a1a029c18f06320d8c2d885710b6615cc2d78053174639440e887af0e322d7c109858f0352190c0a58b9880a70664188831906c616c42a885570b6615bc2b985af140e2fdc2f3838f073a04b40908beb17da2fcc0d48b87057e0c7c1d980c101b2014c341800709aa1f5a0ebc00f1ca502de2b8856f03a202da0cdc00f0f7a15bc167857103a22e8c15a80c721f602e41778be880c7018c27a81de80c72b0c4ef806303ae24340f0839b1581018e0ef830703ae27cc48680630976066c30642018afe076414582ef0c3d078627d81de83af2b244ef85ab03be075c27d8ac104e624320ebc1d703be07841008a190422357c3c542118b0a077a100c1df09f62b04146890d0b563dbc0e28d8c83c3077c27d8ac10b562594146890d058236347b741d783c2075c0ef84fb158224343ef86c10d9a077c27d8ac11386148c4f941d783be13ec560890d0fbe1b2c3288213221a074450c858d03ae295c738820083af1f7c365865121760a240ef822504de0b8c0eb85a683c324340ef83070b561f7c13986c10ca6149c4e141df958e085c0ef81e10ace018c25d81db0dda066c36b41df958e085c2828ac103b61bb4361821103be08ea108cac70a0a0844560421d851a087210bc2170a0a2b0210bcac703b61bb425d856700c6066c36b80c503261e22108cf1d1219080e0ed86ed018a026e2b386d70b52169404d89f283bf06e40c880a8839b116c1d140ab815616a4139410b8216077a03cccab00f231ec65441bb9c9a16620dac8df040506360c68a10824b04ec09240e3822213ec08b81cd09a206e427880e315fa06d410b8a16836b298c324866b14ee2c140da81bb154506d68918ab881c706e466686ed0dee192433982111d72017c07181b4842f15fc4ed89cb020a3b6a108c9f3138a0aac4fb89d10a3e0bf2107c4dd0a7106ee2bf81ba841b26f40ec88e4839b13ec0288b0501d613ec0288af109f601440888aa30a8229da047c8c5106600440478246836700f450f411189fa25ec16d828505b625ec17f81b304d204420d9c4fd07520b1c27d897b01da03ac28181b3039a08347b684b7042108360e6897b106603b2088d12b1d2a0442100c1c705960fb45d280c5028906360c68200828b071c0a2420b9cb6153431042059e063fe41d6411b867e046a0fdc6c30c1203c473388dc836b2dac536419d83a202a20c2c0c51d7216ac29e80eb14e1026e0ce853b0a8e3aba039c073013505f6039853482ef01cc21b405380e6014a0b5c0730ba1059e03985c882c701cc2e6415d80e618f20adc3d5030905466e684d11aa5053e26d8dac829b116401041458a2a130a081c51521b903de0ec8163038a07ea079c16b18b9020e041821904362f3a041cb9f042e2e8203cccab010608646a040778abe081203ac247185d01ce03981cf0cb60bcc3c64073828a03dc039876b01ee01cc39e816701ee01cc03a87771eca184c351880900ee1db41f68cdd0ee901de07b807302ce01d43bb8f650c26393c4048cb509f61de203ac07301ee202407587791abe1db427a828b0e7a200c65a81d90b0e12bc32686470d8e1b443298f6f09c20ab42d4842f015501ce03b8167101201d403980791eca053c0a6875908ee03bc229875480f3184c727807700f21d1c404874320c213ec3ae407782ce01d4039807704ea03cc11385ab029e18543388ed281e718dc3378ed280f3202427d807901e6071c0e0875c80f301e403980770e8609d40798223097618e430a815c81e71d0c039815b1006439c3c9407981ee05440e8880902ce03dc081807900e60fb416584f509fe2e946a88c931f420d1c75080f30fda0c2c560415189f6202207bc15101ee1f520a8c0f702061cec07b880902ee0544414845301de0a7a0a8c0f700ea) (ReplayFast.packedGroup 6 0x40dc5814003868609046da40018002000c007801b00c6007c000800917e6008c5f68367072e2faa011c0010012096c5f9400980c6007c1b5837117da00245f5400f801e16bc2ae401f800204d405a80008007000c00dc1350001005e12685f4801300042b885730e09000e2978001026e2fcc5fb800900062fb2004c00102e60e445f5800586e2018a001c00117e60dac06080628003013c00b8001006a003c2d7853907aa1872000c04f0002000c2aa81810399000e01a84630002013c00785af0006008c29c83a3006a0f5431740038006013c27b8035001e16bc1ca853907aa3c12001c00f0b6215c42d985af0aaa006c28e8005000607443d7824302aa1782001c035090a003c2d985af167e08fc0014005801216cc02784f7006a16bc00d80a10a3a12140078033047e00140018ba0800b00d40bf8029003e0012014c02b005200b45ab815916e1007e00785b30b5e08fc02783631186014c0249032800b0014030804f06c62efc5db824f173a00b410a86b4801301540278001000a13dc01a801b014205fc09f8363001e007c0118e93074600dc0048bc3178e2efc1d9824f02ce001c0b6812717050026002804f06c615c42a885570ade07d412688c3015a084c2f185d504f60c1401c8a5b001100de02780010746001427b8035003602841b1800f17c62f7c5ee8bcf17720ecc129816717b605b40938b84804700d40bf804f07d23d1a00fc02b005e00a45bd815916c1006e01a817f009e003c2d7853907d23d1c01a401787d2115c01a4005809e00141f4803509ee3d1c057804f000a0fa401a83c90b6215540f480251ed61f2a002c001009e0d8c01a8485001e15c42d985730b5e14e427b8eff0a3a2a1c6458fe3047e00440128003167e2ebc5d08bab1a8e2e7c5d1805507660acc1578b81174e05b45eb85df069640fa001c5710ade000a000c04f006a121400785710b6615bc2d7800109ee0e2c29c851d000a3bfc7f18b3f047e000e0018558800b003c2d7804f071614e427b80350142047401a81790002003c2d7907f0332024a000c04f07160002001cc2701710006027800f070a0e3c27b8e930b5e14e4011803507a20d8c2b8856f0ae603240018723003e0a9c01b806100de179433380570982003c749804f06c600dc030806f0bca199c2d78539091e00040028255181500160278363001e3a4c030806f0bca199c2ed8e990ae215bc00d8695178e2ebc5c7824d1186077400b8005042636942ac4001971a2f1400081971801015e0278363183a1a5460d4023806a0f4400785af0306015c29c80c90006007c011811500e6056c08e4073832e047202bc38b009f01ec027806300e60dd402b407b810e013c0318073006a128c00785af00f5021e73a804e80f714e40b98ddc80e7013c03185710ade15cc8288b470202101a027c073169a00d42b9856f00f62d240319051168e0d940278b4a80f700d400785af062a127c107407380e600d4007856f0ae6021c03d804f17c901ee039807b010f003c2d7820e80f700d4039808707a216c42aa8e37093e1f2a039c063006a12142b8856f0ae60d0c046805706e60da42038c11093e03140dd807a80af018c2b885730686023401a856f0186013e24f8460806b15c42b98057009e018c0398035068602360d1837506de301a043c5710ae60d0c6068eef175a2f2201ac035078e013c2d885551c7a0cbc23340738272021a027c035073a00d41f4856f0ae6042c01a852f1846035c60983bf011a300c0b8800f17ca093c02b80bf06c6015401a8c2509ee01cc08384db005e2f240bb8fe3009e02f2046c0d7006a0fa4043808d1846304c08f84311721047e2d885550562043e0bd8468811b15cc0464107872a303206bc38b0069021e01a808707d20e742b98bf7011b15bc0854087801e2f6c02b80350ae215cc031834317d60da45f68eef175a001a002c0bf0009015e5a7808d1676015c2148b4c80af2d3c0468b3b006a015c1c484311691015e2b785730952118201ac057010e003c06b81071d26043c5c78b91071e0e645c580351711043e0908087023e2fda083c057010e041a06bc057010e003c2d7853909ba035c083cb3b02422d3206bc06301ae04845c7836d1715030e6038c0b06da2d1a00dc00f17c62d0c00d8be0816f139c2804057801e16bc29c857101860a9c06481d104263bfc02b8c1f169e2f9c60a8bcb049a0db41d981f504f1015e02b816f086202da064c3d31e3d02de0078c1117be2d245e180b7076a09340fa815c8187021c00785af0a7214742b885b30ade030c03084e91fc6000c11f80c90ab202e420b843117be07dc5a440c9976610c45d540c38ade24742b88107018615bc280800f0b5e14e428e80c9122a42e448f40c988b615a2061c00f0b5e14e428e85710ade15cc29484f70a5613a403180c30ebe24d449188e1126e42e4383892d03122132061c56f0ae6030c494876512760de4062847703122142061c5510aae15cc12c82c505c61b7c495822f127902f60078146810f16c421d84ab010e281c05e8429176502f621d80870ae616c4255856f001e2b2c27b85710b5e14e415386851a3d02de00780bc810f003c05b8087017b3a4c0618b42816f16c421d84ab001e16bc29c85710ade15cc60f84271596304427b83d306c2281c1538bae810f02dc1bb80bd010e)))) (q (q (ReplayFast.packedGroup 6 0x2d405e85a31db202ba064c0c302b603ac0c2803f020a02a40bd84ec801327b408e85a3029604ac01f80a900120c2c10581870345030e01f8cc9015205ec06181150286041a061c17b1992056c01f80a901861b8c351817301921ba20b9c0a9007e056c6c4817b02b6146401f80a902e5030e0bd8cc902b6146401f80a9018605e40b9c13d01ea0ba40b98250818705ec01f80a9019229bc37180eb1c9e068c15081c5018506d605881268213076422540a9815205dc08b80a902ee03ac0ab815f02b60414084810a8153038c05441b3881e3fd414741ab81ea021a0bac17519c50416082815e827b04f408a41a98516160c30f419d9b7e03fc6e0419b81ae31920cbcdcd18d2065607f8dd682ff034441f40c9819203d40834081810211b20bcc03f1b1105d661580ff19c904f608080f5018102b60a4813d038202b20b3c15b02ba04942d18144827312240658a12815f19ac057406386fa018a091c36500c504461b5806281ff0da403140f986da018a07bc36f00c503861b9806280cf019c031406980d2018a06fc37500c503761b3806281af0ddc03140d186a2018a065c44300c502ee2c38e58816f16e413440b188e602c2057ced3015d01ee075811f0ada13c40cd817f0e12065a037c0f519d1010e35f86731da602fa01fc1790246059a00bc2ef1141000e1cb839f1c6600fc09b8021000615f4852880680070e5c05b800309ea034429b839f0c7e38cc0088137004207ac01e806309f6019400b807b0086018c27d843f00de2a6203dc02106a202ec1e1843f153209d403d40bb86a235ac3cd8d4480f725644ca80f71295005e03180bb06a2005c21f88c9048201ea00bcd611b0e36ec00b8cc2817724cc4678925067210fc660406f932e2c2c0e1827505ea350a021c135176900360ba89ec800702dc27d84f50a5e14dc1cf8e330c7e00f402f8011001a00fc0378b9b026e010c1cb80d101760bec00140bb80c6037c21c8c3101c1000e01e8003026a1912001c241000637cc6ac8d7f1bde02ec65c40b78b1a0b2c09b85a0813b042c0ad80dd02b9026e0ad84fb13dd02560ac84fb153902464e889f1136e03fc4a4408f93da29bc46f81ac810b02140ce8006810b070404e80d680f701ec6db407789e213d4027c1a30136056c05f8a89021500de027851901f200da027c18f011e017c17f8111050214641a1804f08c202da027c2ff0222023c04881a30136364c364868d0a5e0f5c1a1805f00c60a0402783a901da06540428139058e3c6c56581af012a0dfc175813e809f14bc04781110a020b6c28c82810196231488b8f1b135a01dc027912a80ef06bc75b846f0ab60ffc03b40cb85b60a0428c80cb1d2d017e16d81110a32017c0d940b78a7202dc039408f811e026a082c0f502a5023e0c7828105b614640478f6d07d623140ff8c8702ce13dc08881a30972062428f817f020a2a2409f408f85b61464140818f032a023a0d3c24b00c500260048b088347002457c4033801200ca0cec0090419066e0048ee4832f00242064105801204120c9c00907b106260048afc830b00242ac4183801215e20c0c0090a250246004809082ff0024228417b801243420bcc00917dd05de0048b2e82e700245e84171801243020b3c009211d057e0048ae682bb00244c8415b801227d20acc0091545055e0048af082ab00244284153801222720a5c009115d052600489fc828f0024498413f801224fa09ec009133504ae00489a2824f00244da412580122c1208fc009151d04760048b2a822b002458c410b801229da083c00914fd04060048a1681af00244af40c980122202061c00911fd030600488bc817f002448e40bd8012254205ac00910d902be00488e4815b002449440a98012126a04dc009160101d6610812480bf00f4717807480a30c7407a84328013017c02880ad0012038c04d8f7121921e0c07a8548813700240718051218602a4826405f8d020022028c0090d0202b400480510372080c04d805f210d026e0ed809b0dd902b607580088153002407180090b22270400480eb0012014408081b90152017e268805e815315dc2d190870dcd002605680af015206e475f80090dd902be0c880ae815b02b457d40098d860022057c053015d002605689ef00123ffc53840af8526076c3768649036a1bac70b80ad0f4a159c82386d715f629c414e8a9c815b076c37686c3015a06e481b8a7513e62c0c68a891a815b02b4054805385be014a056c2a5015e073c0ed86eb032602b405e80b50a2226cc4b7896c816b02b44b38193039e02b42b384230dae076c37580bd0c921b0c05a89711d7626cc4ce840b1b2502f62118567066625f44b1894512f22a6436b8577043902d64a180b512a502b60e78609015902d64b88944815b27444e289f705d202b446e40af89760672056cebf0dee19cc569894881430a8c2418ac4812710fc0314087810e087c30b408d806a074a043c5ab036e054c30986151c9e19c415081e70619014e28c805280f7356c10d8cbe80e7057c1d1806280df16d436a4061838e08da000c0010531015e00085ca80ab000435940538002414a027c00103c90126000832a807300041894037800238fa01ac001035500ce50b828d151d00b6148806280530a2c1778eac80470ba4128401fa0c2006e177864a801f0ce4031400995f6) (q (ReplayFast.packedGroup 6 0x22027c47b1cf60cc200dc04f0036014400a8adf018a00e406584391f5d014600480151532013c52489ff051624ac27d8ae1038a10e4756401b803624ac00a804f003627fc21c80091492014405d84f51625014600486550c9232d427d8ae0803727ac004805100be00ac27d801500122a641548479090a0a2c177858108ba12ac00d83d720ae409430f866d0cd207640f986570d1205045858f8d09f210c4031405f80a2244c00a8a9900b3006c65a40519472013e00a80091532013c4958d5f15be150447c404f8012013c6af8ade809f002401c80cb09f613d40278a130d6e1ae432486af002a032c54c8ae100a227fc2a089c680a30714397829b14f60344626404f89122ba2015c00909f6248a00ac009059a0052010c0d1210100560048015010e0b440628021087600ac0278adf07e606ca015c00909f6002402c801511fa021c16880c509fe01dc0c780a9004210ec02883f300561a7c355806b0b02122402f8435028a0344499406b90a62aec480405f80121aac70b8015010e0b4406280770152008421d809d0b0212245aa88c1119e135c63c4051801201dc054801511fa021c16880c500a10166004818f0152005447e808705a2031427f80770c9e1a9c019802b00a324944958923013a0a0c464402b801202a4010843b00f1005600484fb0012005427f8077031e02a4010843b010e00ac04b805100b20cdc73d8d4f01a222cc2df8b0a80b30024015807709fe008409b805480a3002405482d1010e01440b24055813e3532028c0a9010e0142015c00900ee021c16880c509fe063c0e887af1f360a9c02f871900b205d402a809d07b5005600484ff00ee063c0548087060a071400a80b503a21ebc7cd82db00be0a0438c8ce318c60d546d5802b00d6001a05ac0090152071427f8015010e0d0c6a64015801213fc03b8021066e005409b809f866e311c05a80e10472354a04bc07703790056004807709fe0744153805f00b200540164081801e095a02ac1990152021c04b8ade809f06640c780a9010e1fc200ac0090042013c0c780a9002a021c25480c507ae15b421d84fb017e01541a9848909321adc350806900f339a466e800f109901a64648515124501560548a6f10960a34060404f80120b6c00a8087004212a4062818f087613d414083a90a5e0b8c3f280810012146427a84fb0096113c1208fe30aca372a00ac0090042063c00a813709ea0a041d48055016e03b47f1809e802b002427d800909ea00240e887e5004204dc04384a9018a0f5c054856d0a6e00543e2832d1fe602d482388df034e02e200ac00903a21f940c5802109523d1c0968121026e063c2cd85370a5e1f1407d80150ec20c6c0278235078203640b6825d025201e415182bf021a05ac074860500d23a9c6238c591cae067a03cc1d10f8a08d4054808703d600447f98161016a02f403c81c501ea265205fc18f0152214c480828d017d030600480a9004210ec0438adf11be039205fc0090152008421d80870172039449540bd83a2063c21980b48007000c00440b59a9e353407f8c468163003c7fb40af868609046e640ad86b600b2054c00909fe002427d88dd010e27ac00484f5015a021c16889ed018a008421d80a900120b444f68087018a0b34010843b1cd21a943638e6713ee02744a440ad810e03c44f740a99416283c053c581091205fa04ec009004210ec1d482e31f5d023e06d8992810f0534004408586ba00b2040c92f1f5e24e203ece7b0fca36fc0708dc480f701ec03e8c7301be37da03ec0dd01fe31da03dcdf118e203dc6f7406798c2371c07b80df1b8239ec6df404f98c2352c0fb8da8809709940044043801213d41af403f920a23bc49b8d2d11c100e627f8008806713ec004c00901c6013a004c00902b2013c075812502ba00cc01c815702a6010c09c403989fa013a01bc07d010100ce4e0804e804731ac6e780ff1bb100260c7803f00120bfc01181670345008e2788037004606241828009006600e473c84fd1d660d7405f804b083204cc0988007005a01ec29b852f0112019c035814e8097008c01c801d006613f428b804b1eba1d0473c835d010a021c1028e2f19d9021e2688072810b008c0758009006613f408b90db1e8e3e940f140398046002427e851702360d740c480bf007203440c182c71a9d00e6004802309fa03ac28b8b1d02360d740c48039010a03446a740398012008c27e80eb0a2e2c74019811b06ba04bc08c813308f6145c01c804480670024011851701d6062427e803302360d7423d8f97017e021c01c813b058e2c7406880a6810f062406881831a9d01ee0688c648067008c0dc8117007e05c40ad81ad00f5008e00482ff031205dc0d1800905fe0272004c009020200cc4f68149015202c2004c0330046002401b80a9010e070405681b50255021e01980c5199202a40d6811f14de06041bd403383320022011c009033204fc66480a9018a051c260837a801305640af815b001202a4019851905be0644062817b024a008c0854033801202a40198117032202a4062808e806705ec2398087203602c40194087822e0612004ccc9015200fc061815f0192002405780bd016a0304276808703820552060c5a30a8e04fc060843d088d02d6054813d0b4602d205ec127032633a205ac03f035602c406040af8202) (ReplayFast.packedGroup 6 0xd0c001802f003a01c4009835d0192003200ec02f014a3a041af800d81420072003c00500be00cc00c80c500ee0104003800d004e008407180630036229410088a88043001421d8021051641a4058803c8043001421d89ed0062160401f800f08261a7c70b86ab000a10ec81584890042030201fc7eb017900c65088a0f03b2161c06886e9052a0262013c00d018a001421d806b006227b46748026806302045298081006201bc01e400d818a001421d8079123e00fc00784130d52194402689ed00d23ea2003c04100ee006406280050876010c003800d00f2011402380f513da02fc3f5891e808f099c427884d0b1203440078087107d011642288d6801b001c0628005087600340358083001e011402389ed014e26fa023c00f01ea092413388790d5a03442c08a08808b26ec07a8876801b0764006818d091201143f580c0808b0aa40754043803204540f64041813a001201ecfc1149500c643a90691155009e035891f137e294c1388080804701f4630401d9b7e048c6e0401980a20012008c19d18c1001601c8019002200c4002853700ee1f94044801d01a200cc00181d100460d0c5fe80df03d6011448c401d800a01dc3f28ddb1bb202d42ad80890852343c253810e8023128c002c077006600bc01c80d7003202d42ad8031003a001401380890022031c08682ef007a09041a18dbf1b9e09dc088835f1b95009e01c8019005e00e401880d7003a001404480110066031c086804321b20aa4048894e803b3c0c00e8e791eba01040398026800b355408880051a9e39ec6a64043890a15a201ec47b190a107c20e848501de0cdc39488d7117e23c403088ee8063022401c80770062000c017803d011e033c8048111000a019201ec033008600f400c40439e06010403981d2807b000c28c85390ad20f5401e8f05047900c603b804301ae00bc3f28023006614dc28c852f016a0064103855b07ce00c41a18bfd04fe03243e280668087010c04480f3035e00cc01c80770a32011c0f7803d1916017459e8022808702240218230804703740114011807201fc00880b501e2023a03fc01100fe14dc017407f80ee0044002811101ae033c804806580e20d046e540118022010e07880b4802300cc0088a11123e2cb405a810114aa3e7c5994011923e019403f80b30146247c0198039008602d408081eb0eae2ff4008807101ba1c0a03fc07f03da022608080b480ff247c032c00703b201fc032891f006600e400180b5020226fc52980af01a207140b489610a3214e426e8bc11a9d01fe03f80390a5e035c017407f923e1f1403f8033007209aa03fc007011201fc26d90448033030c00c8003005e03840888005016a04046e5804304ee03e2070c521018700640198077016a035c2ad802f0fca037402590db17fa1cfc23d87ad1e8e1ccc233401980ee00e404780190a5e13740178dd901ae048c2908dce811f00e429b802f01ae033c80480711b9e004c09184b2803300e404780d7005e1f940118533016a04040708b1d096e012c86d801908f6039c06181a511e1023e6f58039007a000c29c851901fa43e404740e19b4e1d5c38140d781ae03dc036819b1bb1035e070800501ae318a070cdcf01c231aa07cc1111b960f4c1e88dd1192a124c57940f7822203e463540df88f6121a06ec0dd18ca037c6e540dd81ba03dc6314117824a045c06b811118e5049663a8df501ee37e208bcc7701f237da075c0e301ea03aa066c03317f902860508117148501ce01280a51c7a00cc06a80cd17fa01ca033c11d00cd047e00d88a481e701dc3eb4015802a31b201fc015007d025600a80948123005404840a1802a0282004c0f30011044e00a8112823b0054265411b8362002208bc0150905045600a8762821b005415a410b85960022083c59d001104162cd80088203163400440f18b160022076c015156103ae00a888c81d3005451240e5802a2412071c0151531036e00a888681b300544e840cb802a2a7a064c01505f5030e00a8300818300544eb40bf802a236205ec01513a902ee00a89088173005448340b78b3e002205ac5a1001102be00a8a2c81530054559409f802a23d204ec45f0011025e02f8342810b006c451407980362122035c01b10e101a600a8b0711b1018e00d8866805f002427f802f012e375a017c015001201ac71b8069000e018c22c8085014a0ebc1e883d31e0637946348b971b9a00bc03c817d1b5e08b415e84fb15ca41ec57b407980d605bc03c40978012018c04280a51e0631a40dc806b08b20d3c07f819702a23e6a042c00909f60024031806b08b23e6c1538e3d026e00b203cc1211a2101a6004806309ea03f41104063801213ec0048d5300d6117403c88df010a31a40318009002a01ac22e8459018a10ec5f88bf5012e121424a86ff0d6e143c03486a11cd213d422a8194812f3794043c489123d018e00480151aa601e40428c6900d6117446f82b703ee001c6d78261050e1f6403180b8810b04dc03540799aa601ac0428daf00f204dc634407983ee01e2042c00900d613d413e8137001201ac22c8079056e001c0f480251fe6021203cc00900d61164057406b801213d46f18079010e01ac634408780f2010c1ae80a50f6d01e66eb8de301ee31a406e85211b9901ae06f8e7b1b99018e2448de480bf1164004405188ba))) (q (q (ReplayFast.packedGroup 5 0x32a000c001001e0252000c03300120044009800f003e000400e8a3c803f003c57d4013803e003c0088013123e00cc010800911dd008601980e5000236f43878649218a014c426401f8012007c48f800f002200cc4d580a903f2294a00fc00f003e00cc48b401f8066007c00780091479007e000800f00220a2c0ec8f4b0129007614582ef0211004e005802b001f002c00780e300260004008857f003a07144b98a6c803b002c00789128027003c0058ae8801f00240078a43000215fc0088013038a003c07489731435004e007800911d9003e01c858700220a2c1f9800f015623f2008c8dd013627dc00484bb002a036403b89b71b7a1c44367873913e10036005801b1151002e00480a10072004c064800d002211ec005841d084a158c02b801c8017003423d801100920fe401b8f97019a002a00ec7f300f5004e064805f00ee00e40278013022d005603b801500022bd200ac001123200040658015000201644f8401991c602e400f88ce802f01dc5284015800201dc51f40018a3e00040048a4080030b642bf85a30ada0a2c00b84af00020bbc00e4001802e0004055851f017500060068019002e0a2c28f84d507e20fcc071847b083e10741fa83f701de000419b806d205a03bc257857f1812131401c81c9037e034400a900100b6193432381630da2196431684e103420b4c04f401da07a3e3439483090cd610b4372400f801e12bc04983f3064a16ac0e540198032005e28f801703b2007401980ec802f005c01980e4802f0bbc145856d0afe168c81e8e491f1a1364394842d0dca005a00ec2ef035100662578102800304640004015825e0002009c135000100460838000801b02dc000400982160002003c0db00522192002c865108e071444b4001800a01440004003801e2bea000c0770066000406a8005013a00041f78005013a001c00085370a5e08e4001805f08760f140258055001a1f1407d8fe3025200440098c6518ce002428383ab09c63ef2009c0ff03ee36b2008cc6303ee36aa006c005013a017c000804b04720f5c12080d301a2372a000c0050242001404e800700be00041af804b0059000600080b30226046a003c1370009000e0198001054e00140808fed00ea027402f8f9b06ba00b40908001020214dc07e81d101aa000c01a808d000e0aec089803b01160052003c1e91fc6022c08a4003800209b47f08348800301dc002809d0006000400380c9023a008c00840078066025c0024001800e00cc000805303a100060198005012e00640018033001a1f1429b8005020a00b4000835c801b07b40f580b3096e00945fe80ac8007001402f809d0066) (ReplayFast.packedGroup 2 0x1c00580f50102004a005c0010022213c43b80591171001e0058b30800b002c004801b001a001403540038016021400780110012001c00b90c5003a191c0018e17002a36f200bc001002d007600883f303f9001e0048875116e001600280068027002c000811f0022247c42788f101ea34b2007c00100ee)) (q (ReplayFast.packedGroup 1 0x540018933002e0a2c82d8e5f03e23d2a001c00900060044007800500b2000451f40058012000447880530031000e008800f0002000c004800500ee) (ReplayFast.packedGroup 0 0x7200cc03b800115fe0024008800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23144 : (runProg 6 (evenMask 217) (s23144,get4 s23144 0) p23144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h43 h64 h76 h80 h84 h90 h93 h102 h107 h109 h116 h117 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s23144 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4531 u38 38) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,(R Z5397 u90 90),Z1032,Z1032⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6578,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3418,Z7808,Z3418,Z3418⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4977 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1223 120),(R (R Z5550 u93 93) u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u126 Z2390 126),Z6865,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3641⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1604 u127 127),(R (R (R Z5748 u38 38) u102 102) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7211,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3875⟩,⟨⟨(R u71 Z748 71),Z5251,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1845,Z6178,Z1845,Z1845⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7602,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩,(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4654,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,(R Z5426 u93 93),Z1095,Z1095⟩,⟨Z2186,Z6686,Z2186,Z2186⟩,Z3505⟩,⟨⟨(R u71 Z320 71),Z5014,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5604 u38 38) u102 102) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u80 Z2487 80),Z6973,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3708⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5150 u84 84),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u1 Z1666 1),(R Z5843 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2837,Z7314,Z2837,Z2837⟩,(R (R Z3931 u38 38) u102 102)⟩,⟨⟨(R u1 Z823 1),Z5293,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1864 116),Z6358,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z3120 u128 128),Z7656,(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4904 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1125,(R (R (R Z5460 u38 38) u102 102) u117 117),Z1125,Z1125⟩,⟨(R u43 Z2245 43),Z6760,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3547⟩,⟨⟨(R u7 Z341 7),(R (R Z5059 u84 84) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1391,(R (R Z5657 u38 38) u102 102),Z1391,Z1391⟩,⟨(R Z2581 u52 52),Z7012,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3775⟩,⟨⟨Z620,(R Z5193 u90 90),Z620,Z620⟩,⟨Z1752,Z5978,Z1752,Z1752⟩,⟨(R u57 Z2941 57),(R Z7512 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z875,(R (R Z5327 u90 90) u93 93),Z875,Z875⟩,⟨(R u7 Z1996 7),Z6418,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3233 u64 64),(R Z7734 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R (R Z4379 u38 38) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4937 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5517 u93 93) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2289 u107 107),(R Z6839 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3595⟩,⟨⟨(R u65 Z415 65),(R (R Z5082 u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5711 u38 38) u102 102),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2637 u52 52),Z7121,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3830⟩,⟨⟨(R u80 Z692 80),(R Z5221 u127 127),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R Z1817 u107 107),Z6070,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2962 121),Z7548,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4170 u84 84)⟩,⟨⟨Z941,(R Z5353 u90 90),Z941,Z941⟩,⟨(R (R Z2054 u38 38) u56 56),Z6510,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z3355,(R Z7758 u28 28),Z3355,Z3355⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4547 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1070 u93 93),(R (R Z5402 u90 90) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2151,Z6606,Z2151,Z2151⟩,⟨Z3428,Z7827,Z3428,Z3428⟩⟩,⟨⟨(R Z270 u38 38),Z4981,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1235,(R (R Z5580 u93 93) u127 127),Z1235,Z1235⟩,⟨(R u43 Z2407 43),Z6880,(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3654⟩,⟨⟨(R u43 Z509 43),(R (R Z5123 u84 84) u117 117),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5772,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2741,Z7223,Z2741,Z2741⟩,Z3879⟩,⟨⟨(R u80 Z788 80),(R (R Z5261 u38 38) u102 102),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1849,Z6202,Z1849,Z1849⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7623,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4671 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1101 u30 30),Z5437,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u43 Z2196 43),Z6731,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3517⟩,⟨⟨(R u71 Z327 71),(R Z5020 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1363 u28 28),Z5611,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u80 Z2498 80),(R Z6982 u28 28),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3715⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5155 u84 84),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u65 Z1692 65),(R (R Z5849 u117 117) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2857 120),Z7337,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4055⟩,⟨⟨(R u65 Z843 65),Z5301,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1894 u38 38),Z6370,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u62 Z3181 62),(R Z7688 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4326 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4911 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R Z5472 u127 127),Z1129,Z1129⟩,⟨Z2253,Z6799,Z2253,Z2253⟩,Z3564⟩,⟨⟨(R u71 Z363 71),(R Z5063 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1427,(R (R (R Z5662 u38 38) u102 102) u127 127),Z1427,Z1427⟩,⟨(R Z2586 u52 52),Z7027,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3782⟩,⟨⟨Z652,(R (R (R Z5197 u38 38) u90 90) u102 102),Z652,Z652⟩,⟨Z1762,Z6002,Z1762,Z1762⟩,⟨(R u57 Z2945 57),Z7518,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4134 u84 84) u93 93)⟩,⟨⟨Z884,(R (R Z5334 u90 90) u93 93),Z884,Z884⟩,⟨(R u71 Z2012 71),Z6434,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3318,(R Z7740 u28 28),Z3318,Z3318⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨Z160,(R Z4945 u90 90),Z160,Z160⟩,⟨(R u71 Z1169 71),(R Z5525 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6843 u28 28),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3614⟩,⟨⟨(R u65 Z430 65),(R (R Z5088 u84 84) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1557,(R (R (R Z5716 u38 38) u102 102) u127 127),Z1557,Z1557⟩,⟨(R u116 Z2646 116),Z7145,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3854⟩,⟨⟨(R u7 Z719 7),(R Z5225 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,Z6090,Z1822,Z1822⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7578 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨(R Z966 u84 84),(R (R Z5362 u90 90) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u120 Z2073 120),(R Z6534 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3373,(R Z7763 u28 28),Z3373,Z3373⟩,(R (R Z4470 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4562,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5411 u90 90) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2161,Z6634,Z2161,Z2161⟩,Z3452⟩,⟨⟨(R Z296 u102 102),Z4995,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u57 Z1248 57),(R (R Z5587 u38 38) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2455,Z6926,Z2455,Z2455⟩,Z3663⟩,⟨⟨(R u76 Z522 76),(R Z5136 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u80 Z1640 80),(R Z5778 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u62 Z2777 62),(R Z7252 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3883⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5266 u38 38) u102 102),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u116 Z1854 116),Z6218,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z3071,Z7639,Z3071,Z3071⟩,(R Z4290 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4687,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,Z5447,Z1105,Z1105⟩,⟨(R u43 Z2207 43),Z6743,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3524⟩,⟨⟨(R u71 Z331 71),(R Z5041 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1373,(R Z5639 u117 117),Z1373,Z1373⟩,⟨(R u57 Z2512 57),(R Z6995 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3722⟩,⟨⟨(R u76 Z587 76),(R Z5176 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1700 65),(R (R Z5859 u117 117) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7364,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z4079 u38 38) u102 102)⟩,⟨⟨(R u65 Z851 65),(R Z5308 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1981 7),Z6386,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3205 126),(R Z7693 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4347⟩⟩,⟨⟨⟨Z87,(R Z4919 u84 84),Z87,Z87⟩,⟨(R u7 Z1139 7),Z5494,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2279,Z6811,Z2279,Z2279⟩,Z3570⟩,⟨⟨(R u71 Z367 71),(R (R Z5069 u84 84) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1461,Z5687,Z1461,Z1461⟩,⟨(R u116 Z2602 116),Z7050,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3789⟩,⟨⟨(R Z677 u30 30),(R Z5206 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u43 Z1773 43),Z6026,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u121 Z2949 121),(R Z7525 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4146 u38 38) u84 84) u102 102)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5341 u38 38) u90 90) u102 102),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R Z6454 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3324,(R Z7745 u28 28),Z3324,Z3324⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4956,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1175 71),(R (R (R Z5536 u38 38) u93 93) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2348,Z6848,Z2348,Z2348⟩,Z3618⟩,⟨⟨Z446,(R Z5097 u84 84),Z446,Z446⟩,⟨Z1563,(R (R Z5736 u38 38) u102 102),Z1563,Z1563⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7154,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3861⟩,⟨⟨(R u7 Z725 7),(R (R Z5234 u93 93) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1829,Z6114,Z1829,Z1829⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7589 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4203⟩,⟨⟨Z971,(R (R (R Z5368 u38 38) u90 90) u102 102),Z971,Z971⟩,⟨Z2083,(R Z6549 u28 28),Z2083,Z2083⟩,⟨Z3384,Z7772,Z3384,Z3384⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4582,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,(R Z5419 u93 93),Z1082,Z1082⟩,⟨Z2177,Z6654,Z2177,Z2177⟩,Z3488⟩,⟨⟨(R u7 Z314 7),(R (R Z5007 u38 38) u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5598 u38 38) u102 102),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6961 u28 28),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3690⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5143 u38 38) u84 84) u102 102),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u80 Z1649 80),(R Z5788 u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7268,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5273 u117 117),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u116 Z1858 116),(R Z6254 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7647 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4706 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R (R Z5454 u38 38) u102 102),Z1114,Z1114⟩,⟨(R u43 Z2213 43),Z6753,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3533⟩,⟨⟨(R u7 Z335 7),(R Z5050 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1386,(R Z5648 u117 117),Z1386,Z1386⟩,⟨(R u121 Z2548 121),Z7001,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3760⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R Z5186 u84 84) u127 127),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1726,Z5954,Z1726,Z1726⟩,⟨(R (R u120 Z2928 120) u128 128),Z7494,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R Z4118 u127 127)⟩,⟨⟨Z864,(R Z5321 u90 90),Z864,Z864⟩,⟨(R u7 Z1990 7),Z6406,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3209 126),Z7708,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4927,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2284 76),(R Z6829 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3589⟩,⟨⟨(R u1 Z389 1),(R (R Z5075 u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1472 u30 30),(R Z5697 u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2626,(R Z7097 u28 28),Z2626,Z2626⟩,Z3809⟩,⟨⟨Z683,Z5212,Z683,Z683⟩,⟨(R Z1813 u107 107),Z6050,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2955 121),Z7531,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4163 u84 84)⟩,⟨⟨Z926,(R (R Z5348 u90 90) u117 117),Z926,Z926⟩,⟨Z2035,Z6490,Z2035,Z2035⟩,⟨Z3333,(R Z7750 u28 28),Z3333,Z3333⟩,(R (R Z4426 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4965 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1205 u56 56),(R (R (R (R Z5541 u38 38) u93 93) u102 102) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6856,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3633⟩,⟨⟨(R Z462 u12 12),(R (R Z5105 u84 84) u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1600 u93 93),(R (R Z5741 u38 38) u102 102),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 Z2700 116),(R Z7178 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3866⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5243 u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1839 u52 52),Z6134,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z3020 57),(R Z7593 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4231⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5375 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6555 u28 28),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3412,Z7787,Z3412,Z3412⟩,(R Z4510 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4535 u38 38) u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1038,(R Z5398 u90 90),Z1038,Z1038⟩,⟨Z2136,Z6586,Z2136,Z2136⟩,⟨Z3422,Z7812,Z3422,Z3422⟩⟩,⟨⟨Z247,(R (R Z4978 u93 93) u127 127),Z247,Z247⟩,⟨(R u120 Z1224 120),(R Z5570 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u126 Z2393 126),Z6866,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3642⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R (R Z5749 u38 38) u102 102) u117 117) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2720,Z7216,Z2720,Z2720⟩,Z3876⟩,⟨⟨(R u71 Z749 71),Z5253,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1846,Z6182,Z1846,Z1846⟩,⟨(R u57 Z3031 57),Z7608,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4258 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4659 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1097 u30 30),Z5431,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2187,Z6690,Z2187,Z2187⟩,Z3509⟩,⟨⟨(R u71 Z321 71),Z5015,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,(R (R Z5606 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u80 Z2489 80),Z6975,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3710⟩,⟨⟨(R u76 Z580 76),(R Z5151 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u1 Z1668 1),Z5845,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2838,(R Z7322 u28 28),Z2838,Z2838⟩,Z3967⟩,⟨⟨(R u1 Z825 1),Z5296,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1866,(R Z6362 u28 28),Z1866,Z1866⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7657,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4319⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4905 u84 84) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1126,(R (R (R Z5463 u38 38) u102 102) u127 127),Z1126,Z1126⟩,⟨(R u43 Z2247 43),Z6761,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3550⟩,⟨⟨(R u7 Z344 7),(R Z5060 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1392,(R (R Z5658 u38 38) u102 102),Z1392,Z1392⟩,⟨(R Z2582 u52 52),Z7018,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3776⟩,⟨⟨(R Z621 u45 45),(R (R Z5194 u90 90) u93 93),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1759 u102 102),Z5986,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2942 57),Z7514,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z877,(R (R Z5328 u90 90) u93 93),Z877,Z877⟩,⟨(R u7 Z1997 7),Z6422,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3234 u64 64),(R Z7735 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4382 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4940 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5519 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u109 Z2336 109),(R Z6840 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3596⟩,⟨⟨(R u65 Z418 65),(R (R Z5083 u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,(R (R Z5712 u38 38) u102 102),Z1553,Z1553⟩,⟨(R Z2638 u52 52),(R Z7129 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3833⟩,⟨⟨(R u80 Z693 80),(R Z5222 u93 93),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1818,Z6074,Z1818,Z1818⟩,⟨(R u121 Z2963 121),Z7557,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4182 u84 84)⟩,⟨⟨Z943,(R Z5356 u90 90),Z943,Z943⟩,⟨(R Z2055 u56 56),Z6514,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3357,(R Z7759 u28 28),Z3357,Z3357⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4549 u38 38) u102 102) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1072 u117 117),(R Z5403 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2154,Z6610,Z2154,Z2154⟩,⟨Z3441,Z7829,Z3441,Z3441⟩⟩,⟨⟨Z290,Z4985,Z290,Z290⟩,⟨(R u57 Z1239 57),(R (R Z5582 u93 93) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u109 Z2429 109),(R Z6907 u28 28),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3656⟩,⟨⟨(R u43 Z512 43),(R (R Z5126 u84 84) u127 127),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5774,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2744,(R Z7238 u28 28),Z2744,Z2744⟩,Z3880⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z5262 u38 38) u102 102),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u116 Z1850 116),Z6206,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z3046 121),Z7627,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4270 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4674,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1102 u30 30),Z5438,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u43 Z2198 43),(R Z6738 u28 28),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3519⟩,⟨⟨(R u71 Z328 71),Z5036,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1364 u28 28),Z5612,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2501 u128 128),Z6988,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3716⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z5156 u84 84) u127 127),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u65 Z1694 65),(R Z5852 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2858 120),(R Z7356 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z5302 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1897 u45 45),Z6374,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u62 Z3191 62),(R Z7689 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4327 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4914 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),Z5488,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2254,Z6802,Z2254,Z2254⟩,Z3566⟩,⟨⟨(R u71 Z364 71),(R Z5066 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u76 Z1430 76),Z5665,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u116 Z2589 116),Z7035,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3783⟩,⟨⟨Z657,(R Z5198 u90 90),Z657,Z657⟩,⟨(R Z1763 u102 102),Z6010,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2946 57),(R Z7522 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4135 u84 84) u93 93)⟩,⟨⟨Z887,(R (R Z5338 u90 90) u93 93),Z887,Z887⟩,⟨(R u71 Z2016 71),Z6438,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3319,(R Z7741 u28 28),Z3319,Z3319⟩,(R Z4402 u93 93)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4946 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1171 71),(R (R Z5531 u93 93) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6844 u28 28),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3615⟩,⟨⟨(R u65 Z431 65),(R Z5089 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1558,(R (R Z5732 u38 38) u102 102),Z1558,Z1558⟩,⟨(R u116 Z2649 116),Z7147,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3858⟩,⟨⟨(R u7 Z720 7),(R Z5229 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1823,Z6098,Z1823,Z1823⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7581,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4191 u90 90)⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5363 u38 38) u90 90) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u120 Z2075 120),(R Z6538 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3375,(R Z7765 u28 28),Z3375,Z3375⟩,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4566,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,(R (R Z5413 u90 90) u117 117),Z1076,Z1076⟩,⟨Z2162,Z6638,Z2162,Z2162⟩,Z3454⟩,⟨⟨(R Z297 u102 102),(R (R Z5002 u38 38) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u57 Z1250 57),Z5588,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2459,(R Z6949 u28 28),Z2459,Z2459⟩,Z3665⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1643,(R Z5782 u127 127),Z1643,Z1643⟩,⟨(R u62 Z2781 62),(R Z7253 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3884⟩,⟨⟨(R u80 Z799 80),(R (R (R Z5267 u38 38) u102 102) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1855,Z6222,Z1855,Z1855⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7644 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4690 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,Z5449,Z1108,Z1108⟩,⟨(R u43 Z2209 43),Z6744,(R u43 Z2209 43),(R u43 Z2209 43)⟩,Z3527⟩,⟨⟨(R u71 Z332 71),Z5042,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1375,(R Z5642 u127 127),Z1375,Z1375⟩,⟨(R u57 Z2518 57),(R Z6996 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3756⟩,⟨⟨(R u76 Z588 76),(R Z5178 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1701 65),(R (R Z5865 u117 117) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7379,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,Z4099⟩,⟨⟨(R u65 Z853 65),(R (R Z5309 u117 117) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1984 7),Z6390,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3206 126),(R Z7696 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4350⟩⟩,⟨⟨⟨Z88,(R (R Z4920 u84 84) u127 127),Z88,Z88⟩,⟨(R u7 Z1141 7),(R Z5498 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2280,Z6814,Z2280,Z2280⟩,Z3572⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5071 u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1469 u30 30),Z5691,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2611,(R Z7085 u28 28),Z2611,Z2611⟩,Z3801⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z5207 u90 90) u127 127),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u43 Z1779 43),Z6034,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u121 Z2951 121),(R Z7526 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4150 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5342 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),Z6462,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3325,(R Z7747 u28 28),Z3325,Z3325⟩,(R (R Z4418 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4959,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R (R (R Z5537 u38 38) u93 93) u102 102),Z1182,Z1182⟩,⟨(R u62 Z2360 62),Z6849,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3619⟩,⟨⟨Z457,(R (R Z5101 u84 84) u127 127),Z457,Z457⟩,⟨Z1566,(R (R (R Z5737 u38 38) u102 102) u127 127),Z1566,Z1566⟩,⟨(R u116 Z2694 116),Z7155,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3862⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5236 u38 38) u102 102),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1831,Z6118,Z1831,Z1831⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7590 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4211 u38 38) u102 102)⟩,⟨⟨Z973,(R (R (R (R Z5369 u38 38) u90 90) u102 102) u117 117),Z973,Z973⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6550 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3385,Z7775,Z3385,Z3385⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4586 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R (R (R Z5420 u38 38) u93 93) u102 102),Z1088,Z1088⟩,⟨Z2180,Z6658,Z2180,Z2180⟩,Z3498⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5008 u38 38) u102 102) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5601 u38 38) u102 102),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6962,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3691⟩,⟨⟨(R u76 Z576 76),(R (R (R (R Z5144 u38 38) u84 84) u102 102) u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1654 u128 128),Z5838,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u126 Z2816 126),Z7274,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3915⟩,⟨⟨(R u80 Z808 80),Z5275,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u116 Z1860 116),Z6278,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z3105 116),(R Z7648 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R (R Z4310 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4715 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1116,(R (R Z5457 u38 38) u102 102),Z1116,Z1116⟩,⟨Z2242,(R Z6754 u28 28),Z2242,Z2242⟩,Z3534⟩,⟨⟨(R u7 Z337 7),(R (R Z5053 u117 117) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1388,(R Z5652 u127 127),Z1388,Z1388⟩,⟨Z2560,Z7002,Z2560,Z2560⟩,Z3762⟩,⟨⟨(R u76 Z592 76),(R (R Z5188 u84 84) u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1734 u38 38),Z5962,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2938 57),Z7497,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4119 u127 127)⟩,⟨⟨Z866,(R Z5322 u90 90),Z866,Z866⟩,⟨(R u7 Z1992 7),(R Z6410 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7714,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4931,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5511 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2286 76),Z6832,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3591⟩,⟨⟨(R u1 Z392 1),(R (R Z5076 u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1541 126),(R Z5701 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2632,Z7100,Z2632,Z2632⟩,Z3818⟩,⟨⟨Z686,Z5216,Z686,Z686⟩,⟨Z1814,Z6054,Z1814,Z1814⟩,⟨(R u121 Z2956 121),Z7539,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4166 u84 84)⟩,⟨⟨Z935,(R Z5350 u90 90),Z935,Z935⟩,⟨Z2048,(R Z6494 u28 28),Z2048,Z2048⟩,⟨Z3351,(R Z7751 u28 28),Z3351,Z3351⟩,(R (R Z4427 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4967 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1207 u56 56),(R Z5546 u93 93),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6858,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3635⟩,⟨⟨(R Z464 u12 12),(R (R Z5109 u84 84) u93 93),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5742 u38 38) u102 102) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7202,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3868⟩,⟨⟨(R u71 Z742 71),Z5245,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1842 u52 52),Z6138,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7594 u28 28),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩,Z4246⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5376 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u121 Z2117 121),(R Z6558 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3413,Z7798,Z3413,Z3413⟩,(R Z4511 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4539 u38 38) u102 102) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1044,(R (R Z5399 u90 90) u117 117),Z1044,Z1044⟩,⟨Z2141,Z6598,Z2141,Z2141⟩,⟨Z3424,Z7814,Z3424,Z3424⟩⟩,⟨⟨Z268,Z4979,Z268,Z268⟩,⟨(R u120 Z1228 120),(R (R Z5576 u93 93) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2401,Z6874,Z2401,Z2401⟩,Z3644⟩,⟨⟨(R Z491 u90 90),(R Z5121 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1606,(R (R (R Z5752 u38 38) u102 102) u127 127),Z1606,Z1606⟩,⟨Z2723,(R Z7217 u28 28),Z2723,Z2723⟩,Z3877⟩,⟨⟨(R u71 Z751 71),(R Z5254 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 Z1847 116),Z6190,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7613,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩,(R (R Z4259 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4666,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1098 u30 30),(R (R Z5432 u38 38) u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2188,Z6698,Z2188,Z2188⟩,Z3512⟩,⟨⟨(R u71 Z322 71),Z5016,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1355,(R (R (R Z5607 u38 38) u102 102) u127 127),Z1355,Z1355⟩,⟨(R u80 Z2493 80),Z6978,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3712⟩,⟨⟨(R u76 Z581 76),(R Z5152 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u1 Z1672 1),(R Z5846 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2848 u56 56),(R Z7333 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4050 u84 84)⟩,⟨⟨(R u1 Z827 1),(R Z5297 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1871,(R Z6363 u28 28),Z1871,Z1871⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7682,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4906 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1127,Z5466,Z1127,Z1127⟩,⟨(R u43 Z2248 43),(R Z6769 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3551⟩,⟨⟨(R u71 Z361 71),(R Z5061 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1393,(R (R (R Z5659 u38 38) u102 102) u117 117),Z1393,Z1393⟩,⟨(R Z2584 u52 52),Z7019,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3778⟩,⟨⟨(R u109 Z632 109),(R Z5195 u90 90),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1760 u102 102),(R Z5990 u28 28),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2943 57),Z7515,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4130 u84 84)⟩,⟨⟨Z879,(R (R (R (R Z5329 u38 38) u90 90) u93 93) u102 102),Z879,Z879⟩,⟨(R u71 Z2007 71),Z6426,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3235 u64 64),(R Z7736 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R Z4394 u93 93)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4941 u38 38) u90 90) u102 102),Z141,Z141⟩,⟨(R u71 Z1165 71),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u109 Z2339 109),(R Z6841 u28 28),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3609⟩,⟨⟨(R u65 Z424 65),(R (R Z5086 u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1554,(R (R (R Z5713 u38 38) u102 102) u117 117),Z1554,Z1554⟩,⟨(R u116 Z2643 116),(R Z7130 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3835⟩,⟨⟨Z705,(R Z5223 u93 93),Z705,Z705⟩,⟨Z1819,Z6082,Z1819,Z1819⟩,⟨(R (R u121 Z2964 121) u125 125),Z7561,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4184 u84 84)⟩,⟨⟨Z958,(R Z5358 u90 90),Z958,Z958⟩,⟨(R u120 Z2062 120),Z6518,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3359,(R Z7760 u28 28),Z3359,Z3359⟩,(R Z4466 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4551 u38 38) u102 102) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5406 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2157,Z6614,Z2157,Z2157⟩,⟨Z3446,Z7845,Z3446,Z3446⟩⟩,⟨⟨Z294,Z4986,Z294,Z294⟩,⟨(R u57 Z1242 57),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6916,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3658⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5127 u38 38) u84 84) u102 102),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5775 u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2745,Z7244,Z2745,Z2745⟩,Z3881⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z5263 u38 38) u102 102),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1851,Z6210,Z1851,Z1851⟩,⟨(R u121 Z3048 121),Z7629,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4271 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4678 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1103,(R Z5442 u127 127),Z1103,Z1103⟩,⟨(R u43 Z2202 43),Z6740,(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3521⟩,⟨⟨(R u71 Z329 71),Z5037,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1365 u28 28),Z5615,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2507,(R Z6992 u28 28),Z2507,Z2507⟩,Z3718⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5172 u84 84),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u65 Z1695 65),(R Z5856 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7357 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u65 Z847 65),Z5305,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1920 u102 102) u117 117),Z6378,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7690 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4915 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),Z5489,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2256,Z6803,Z2256,Z2256⟩,Z3568⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5067 u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u76 Z1439 76),Z5670,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u116 Z2598 116),Z7046,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3784⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z5201 u90 90),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R Z1764 u102 102),Z6014,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2947 57),(R Z7523 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4139 u84 84)⟩,⟨⟨Z897,(R (R (R Z5339 u90 90) u93 93) u127 127),Z897,Z897⟩,⟨(R u71 Z2018 71),Z6446,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3321,(R Z7743 u28 28),Z3321,Z3321⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4950 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1172 71),(R (R (R Z5532 u38 38) u93 93) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6845 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3616⟩,⟨⟨Z436,(R (R (R Z5091 u38 38) u84 84) u102 102),Z436,Z436⟩,⟨Z1559,(R (R Z5733 u38 38) u102 102),Z1559,Z1559⟩,⟨Z2658,Z7149,Z2658,Z2658⟩,Z3859⟩,⟨⟨(R u7 Z722 7),(R (R Z5231 u93 93) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1825,Z6102,Z1825,Z1825⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7584,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4195⟩,⟨⟨(R Z968 u84 84),(R (R (R Z5366 u38 38) u90 90) u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u120 Z2076 120),(R Z6542 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3380,(R Z7767 u28 28),Z3380,Z3380⟩,Z4475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4567,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1077,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1077,Z1077⟩,⟨Z2164,Z6642,Z2164,Z2164⟩,Z3456⟩,⟨⟨(R Z298 u102 102),(R (R Z5005 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u121 Z1276 121),Z5591,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2475 u64 64),Z6955,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3668⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5141 u38 38) u84 84) u102 102),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u80 Z1644 80),(R Z5784 u117 117),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u62 Z2790 62),(R Z7254 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3885⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z5271,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u116 Z1856 116),Z6230,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7645 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4691 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1112,(R Z5450 u117 117),Z1112,Z1112⟩,⟨(R u43 Z2210 43),Z6750,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3528⟩,⟨⟨(R u71 Z333 71),(R Z5043 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1379,Z5645,Z1379,Z1379⟩,⟨(R u121 Z2541 121),(R Z6997 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3758⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z5181 u84 84),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u65 Z1704 65),(R Z5868 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7388,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u65 Z854 65),(R Z5312 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1986 7),Z6398,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3207 126),Z7697,(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4362⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4921 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5502 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2281 76),Z6815,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3574⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5072 u84 84) u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1470 u30 30),(R Z5692 u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2613,Z7088,Z2613,Z2613⟩,Z3803⟩,⟨⟨(R u80 Z680 80),Z5210,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u43 Z1782 43),Z6038,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u121 Z2952 121),(R Z7527 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4151 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5346 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),Z6474,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3326,(R Z7748 u28 28),Z3326,Z3326⟩,(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4960,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1193,(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),Z1193,Z1193⟩,⟨(R u62 Z2364 62),Z6851,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3620⟩,⟨⟨Z459,(R (R Z5102 u84 84) u93 93),Z459,Z459⟩,⟨Z1574,(R (R Z5738 u38 38) u102 102),Z1574,Z1574⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7163,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3863⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5241,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1833,Z6122,Z1833,Z1833⟩,⟨Z3018,(R Z7591 u28 28),Z3018,Z3018⟩,Z4215⟩,⟨⟨Z976,(R (R (R Z5371 u38 38) u90 90) u102 102),Z976,Z976⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z6551 u28 28),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3386,Z7777,Z3386,Z3386⟩,(R Z4498 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4587 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1089,(R Z5421 u93 93),Z1089,Z1089⟩,⟨Z2183,Z6674,Z2183,Z2183⟩,Z3501⟩,⟨⟨(R u71 Z318 71),(R (R Z5010 u38 38) u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5602 u38 38) u102 102),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u80 Z2484 80),Z6968,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3696⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R (R Z5146 u38 38) u84 84) u102 102),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1659,(R Z5839 u117 117),Z1659,Z1659⟩,⟨Z2825,Z7283,Z2825,Z2825⟩,(R Z3919 u93 93)⟩,⟨⟨(R u1 Z814 1),(R Z5276 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1861 116),Z6350,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 Z3106 116),(R Z7649 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4719 u117 117) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1123,(R (R Z5458 u38 38) u102 102),Z1123,Z1123⟩,⟨(R u43 Z2243 43),Z6757,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3545⟩,⟨⟨(R u7 Z338 7),(R Z5056 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1389,(R (R Z5653 u38 38) u102 102),Z1389,Z1389⟩,⟨Z2570,Z7003,Z2570,Z2570⟩,Z3763⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1737 u38 38),Z5966,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2939 57),(R Z7502 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4123 u84 84)⟩,⟨⟨Z868,(R Z5325 u90 90),Z868,Z868⟩,⟨(R u7 Z1993 7),(R Z6411 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3231,Z7723,Z3231,Z3231⟩,(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4933 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5515 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2287 76),Z6835,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3593⟩,⟨⟨(R u1 Z396 1),(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 Z1542 126),(R (R Z5704 u117 117) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2634 u52 52),Z7102,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3823⟩,⟨⟨Z687,Z5217,Z687,Z687⟩,⟨(R Z1815 u107 107),Z6058,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2957 121),Z7542,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4167 u84 84)⟩,⟨⟨Z938,(R (R Z5351 u90 90) u127 127),Z938,Z938⟩,⟨(R Z2052 u38 38),Z6498,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3352,(R Z7753 u28 28),Z3352,Z3352⟩,Z4431⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4968 u38 38) u93 93) u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1212 120),(R (R Z5547 u93 93) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6859,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3637⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5745 u38 38) u102 102),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7204,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3873⟩,⟨⟨(R u71 Z745 71),(R Z5246 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1843 u52 52),Z6150,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u57 Z3022 57),(R Z7596 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4250 u127 127)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5380 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2119 121),(R Z6559 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3415,Z7799,Z3415,Z3415⟩,(R (R Z4526 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4546 u38 38) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1046,(R Z5401 u90 90),Z1046,Z1046⟩,⟨Z2145,Z6602,Z2145,Z2145⟩,⟨Z3427,Z7823,Z3427,Z3427⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4980 u38 38) u102 102),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1229 u84 84),(R Z5579 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u43 Z2406 43),Z6878,(R u43 Z2406 43),(R u43 Z2406 43)⟩,Z3647⟩,⟨⟨Z493,(R Z5122 u84 84),Z493,Z493⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5768,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2735,Z7222,Z2735,Z2735⟩,Z3878⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z5258 u38 38) u102 102),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1848,(R Z6194 u28 28),Z1848,Z1848⟩,⟨(R u57 Z3033 57),Z7614,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4670 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1100 u30 30),Z5433,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u43 Z2194 43),(R Z6721 u28 28),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3515⟩,⟨⟨(R u71 Z325 71),(R Z5017 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,Z5610,Z1358,Z1358⟩,⟨(R u80 Z2495 80),Z6979,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3713⟩,⟨⟨(R u76 Z582 76),(R (R Z5153 u84 84) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u65 Z1689 65),(R Z5848 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2850 u56 56),Z7334,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4051 u84 84)⟩,⟨⟨(R u65 Z840 65),Z5298,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1893 u38 38) u45 45),Z6366,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7684,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4325 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,Z5467,Z1128,Z1128⟩,⟨(R u43 Z2250 43),(R Z6796 u28 28),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3563⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u76 Z1426 76),(R (R Z5661 u38 38) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2585,Z7021,Z2585,Z2585⟩,Z3780⟩,⟨⟨(R Z646 u93 93),(R Z5196 u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1761 u102 102),Z5998,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2944 57),Z7517,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4131 u84 84)⟩,⟨⟨Z882,(R (R Z5330 u90 90) u93 93),Z882,Z882⟩,⟨(R u71 Z2010 71),Z6430,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3317,(R Z7737 u28 28),Z3317,Z3317⟩,(R Z4398 u93 93)⟩⟩,⟨⟨⟨Z157,(R Z4942 u90 90),Z157,Z157⟩,⟨(R u71 Z1167 71),(R Z5522 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6842 u28 28),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3613⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1555,(R (R Z5715 u38 38) u102 102),Z1555,Z1555⟩,⟨(R u116 Z2645 116),(R Z7132 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3840⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1820,Z6086,Z1820,Z1820⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7568 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4186 u84 84) u127 127)⟩,⟨⟨(R Z964 u84 84),(R Z5361 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u120 Z2064 120),Z6522,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3372,(R Z7762 u28 28),Z3372,Z3372⟩,(R Z4467 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4552 u38 38) u102 102) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5407 u90 90) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2159,Z6626,Z2159,Z2159⟩,Z3451⟩,⟨⟨(R Z295 u102 102),(R (R Z4991 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u57 Z1245 57),(R (R Z5586 u93 93) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2454,Z6920,Z2454,Z2454⟩,Z3661⟩,⟨⟨(R u76 Z520 76),(R Z5133 u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u80 Z1635 80),Z5777,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2772,(R Z7250 u28 28),Z2772,Z2772⟩,Z3882⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R (R Z5264 u38 38) u102 102) u117 117),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u116 Z1852 116),Z6214,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 Z3059 121),(R Z7633 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4686,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1104,(R (R Z5443 u38 38) u102 102),Z1104,Z1104⟩,⟨(R u43 Z2204 43),Z6741,(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3522⟩,⟨⟨(R u71 Z330 71),Z5040,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1372,(R Z5616 u127 127),Z1372,Z1372⟩,⟨(R u57 Z2509 57),(R Z6994 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3719⟩,⟨⟨(R u76 Z586 76),(R Z5173 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1698 65),(R Z5858 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7358 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z4074⟩,⟨⟨(R u65 Z849 65),(R Z5306 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,Z6382,Z1977,Z1977⟩,⟨(R u126 Z3204 126),(R Z7692 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4916 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),Z5492,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2259,(R Z6808 u28 28),Z2259,Z2259⟩,Z3569⟩,⟨⟨(R u71 Z366 71),(R Z5068 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5671 u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u116 Z2599 116),Z7049,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3787⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z5202 u90 90),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1765,Z6018,Z1765,Z1765⟩,⟨(R u57 Z2948 57),(R Z7524 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4142 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5340 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),Z6450,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3323,(R Z7744 u28 28),Z3323,Z3323⟩,(R Z4414 u93 93)⟩⟩,⟨⟨⟨Z164,(R (R Z4955 u38 38) u102 102),Z164,Z164⟩,⟨(R u71 Z1174 71),(R (R (R Z5535 u38 38) u93 93) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6847 u28 28),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3617⟩,⟨⟨Z440,(R Z5096 u84 84),Z440,Z440⟩,⟨Z1560,(R (R (R Z5734 u38 38) u102 102) u117 117),Z1560,Z1560⟩,⟨Z2665,Z7153,Z2665,Z2665⟩,Z3860⟩,⟨⟨(R u7 Z723 7),(R Z5233 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1827,Z6106,Z1827,Z1827⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7588 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4199 u93 93)⟩,⟨⟨Z969,(R (R (R Z5367 u38 38) u90 90) u102 102),Z969,Z969⟩,⟨(R Z2078 u102 102),(R Z6546 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3382,Z7769,Z3382,Z3382⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1079,(R (R Z5417 u90 90) u127 127),Z1079,Z1079⟩,⟨Z2173,Z6650,Z2173,Z2173⟩,Z3458⟩,⟨⟨(R u7 Z304 7),(R (R Z5006 u38 38) u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1277 121),(R Z5597 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6959,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3689⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R (R Z5142 u38 38) u84 84) u102 102),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u80 Z1646 80),(R (R Z5785 u117 117) u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7265,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3886⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z5272,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1857,Z6238,Z1857,Z1857⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7646 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4702,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1113,(R Z5453 u127 127),Z1113,Z1113⟩,⟨(R u43 Z2212 43),Z6751,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3531⟩,⟨⟨Z334,(R Z5046 u127 127),Z334,Z334⟩,⟨Z1384,(R Z5646 u127 127),Z1384,Z1384⟩,⟨(R u121 Z2542 121),(R Z7000 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3759⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z5182 u84 84) u127 127),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1712,(R (R Z5871 u117 117) u127 127),Z1712,Z1712⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7491 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,Z4114⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5316 u38 38) u90 90) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1987 7),Z6402,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3208 126),Z7705,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4926 u38 38) u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5509 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2283 76),(R Z6819 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3575⟩,⟨⟨Z387,(R (R Z5073 u84 84) u90 90),Z387,Z387⟩,⟨(R Z1471 u30 30),Z5696,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2625,Z7090,Z2625,Z2625⟩,Z3806⟩,⟨⟨(R u80 Z681 80),(R (R Z5211 u38 38) u102 102),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1788,Z6046,Z1788,Z1788⟩,⟨(R u121 Z2953 121),(R Z7530 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4162 u84 84)⟩,⟨⟨Z917,(R Z5347 u90 90),Z917,Z917⟩,⟨Z2030,Z6478,Z2030,Z2030⟩,⟨Z3327,(R Z7749 u28 28),Z3327,Z3327⟩,Z4422⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4961,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1199,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1199,Z1199⟩,⟨(R u62 Z2367 62),Z6852,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3632⟩,⟨⟨(R Z461 u12 12),(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1585,(R (R (R Z5739 u38 38) u102 102) u117 117),Z1585,Z1585⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7167,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3864⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5242,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1836,(R Z6130 u28 28),Z1836,Z1836⟩,⟨(R u57 Z3019 57),(R Z7592 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4227⟩,⟨⟨Z982,(R (R (R (R Z5372 u38 38) u90 90) u102 102) u127 127),Z982,Z982⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z6554 u28 28),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3388,Z7778,Z3388,Z3388⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4651,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1092,(R Z5425 u93 93),Z1092,Z1092⟩,⟨Z2185,Z6678,Z2185,Z2185⟩,Z3503⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5011 u38 38) u102 102) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1312 u28 28),(R (R Z5603 u38 38) u102 102),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2485,(R Z6972 u28 28),Z2485,Z2485⟩,Z3707⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R (R (R Z5147 u38 38) u84 84) u102 102) u127 127),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u1 Z1663 1),Z5841,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2836,Z7287,Z2836,Z2836⟩,Z3927⟩,⟨⟨(R u1 Z817 1),Z5292,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1863 116),Z6354,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z3117 116),(R Z7651 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4730 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1124,(R (R Z5459 u38 38) u102 102),Z1124,Z1124⟩,⟨(R u43 Z2244 43),Z6759,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3546⟩,⟨⟨(R u7 Z340 7),(R Z5058 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1390,(R (R Z5656 u38 38) u102 102),Z1390,Z1390⟩,⟨Z2579,Z7009,Z2579,Z2579⟩,Z3764⟩,⟨⟨Z599,(R (R Z5192 u84 84) u127 127),Z599,Z599⟩,⟨Z1746,Z5974,Z1746,Z1746⟩,⟨(R u57 Z2940 57),Z7508,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4124 u84 84)⟩,⟨⟨Z873,(R (R Z5326 u90 90) u127 127),Z873,Z873⟩,⟨(R u7 Z1995 7),Z6414,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3232 u64 64),(R Z7733 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R (R Z4378 u38 38) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4935,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5516 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2288 76),Z6836,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3594⟩,⟨⟨(R u1 Z398 1),(R (R Z5081 u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1546 126),(R (R Z5710 u38 38) u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2635 u52 52),(R Z7118 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3824⟩,⟨⟨(R u80 Z689 80),Z5220,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1816 u107 107),(R Z6062 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2961 121),Z7547,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4168 u84 84)⟩,⟨⟨Z940,(R (R (R Z5352 u38 38) u90 90) u102 102),Z940,Z940⟩,⟨(R (R Z2053 u38 38) u56 56),Z6506,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z3353,(R Z7754 u28 28),Z3353,Z3353⟩,Z4442⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4975 u93 93) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1217 120),(R Z5549 u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u126 Z2386 126),Z6864,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3639⟩,⟨⟨(R u76 Z470 76),(R (R Z5113 u84 84) u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5746 u38 38) u102 102) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7205 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3874⟩,⟨⟨(R u71 Z746 71),(R (R Z5247 u38 38) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1844 u52 52),Z6154,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z3029 57),Z7597,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4251 u127 127)⟩,⟨⟨Z1023,(R (R Z5381 u90 90) u127 127),Z1023,Z1023⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6566 u28 28),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3417,Z7800,Z3417,Z3417⟩,(R (R Z4529 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23144 ok23144)
