import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s14310 : Store4 := (node (node (node (node (node (lf 1106053) (lf 16711688377) (lf 17249018081) (lf 123152416636980)) (node (lf 139277) (lf 125907840311429) (lf 3187075) (lf 1008916274136924232)) (node (lf 846764701413228692) (lf 1549304248956297288) (lf 1117002668079775816) (lf 999900282413105174)) (node (lf 102816082665643) (lf 6913040457) (lf 109956934729768) (lf 102816082665643))) (node (node (lf 11074084997) (lf 12685107357) (lf 3490077) (lf 8412616117599299239990)) (node (lf 1220629) (lf 5973286921) (lf 85770967089180) (lf 9150621000632472748108)) (node (lf 1318945) (lf 6241755165) (lf 1008892084880736284) (lf 855785095410728998)) (node (lf 8707655931444491223180) (lf 1630361895557480490) (lf 136347495776296) (lf 8707655931444491223180))) (node (node (lf 900799099506311300) (lf 864796144299262110) (lf 3440955) (lf 8265042167208377647162)) (node (lf 14563942551) (lf 129756131049668) (lf 105562176487476) (lf 828743704423596040)) (node (lf 12013838499) (lf 140752589668568) (lf 8412616103305648078876) (lf 130855172767814)) (node (lf 106114751766673) (lf 958565) (lf 9150503889449974857772) (lf 106114751766673))) (node (node (lf 81605370723245044590002182) (lf 13624729795) (lf 3514795) (lf 8486403099391829803072)) (node (lf 102815008792731) (lf 14564237461) (lf 1116994971498381370) (lf 972878683709308936)) (node (lf 125355399856260) (lf 129757741858980) (lf 105557411659816) (lf 125355399856260)) (node (lf 1387172460461703188) (lf 1693419988264583256) (lf 1026926274868150324) (lf 1387172460461703188)))) (node (node (node (lf 1597573) (lf 1414164371814629418) (lf 3449251) (lf 1117019159478976564)) (node (lf 10805715085) (lf 927851487757353094) (lf 3416479) (lf 1117002666804428872)) (node (lf 2214846491) (lf 16711885001) (lf 125353386082390) (lf 792723705108398112)) (node (lf 164929764409380) (lf 8121016361) (lf 109958276907048) (lf 164929764409380))) (node (node (lf 11074183301) (lf 1564735) (lf 3457325) (lf 9150503894947532996662)) (node (lf 10537312403) (lf 972888033719779464) (lf 85770967367708) (lf 1117019159478976598)) (node (lf 123705863954589) (lf 15101321375) (lf 9150359765465805717532) (lf 130854233096230)) (node (lf 3154468903) (lf 16040902862) (lf 1008900880973856812) (lf 3154468903))) (node (node (lf 1269899) (lf 175926223028256) (lf 3375425) (lf 9150503897146556252218)) (node (lf 12416360585) (lf 778319) (lf 126452897726516) (lf 8191020976244990836744)) (node (lf 15235080355) (lf 140752589619360) (lf 1116978477548617756) (lf 8191327255104513048646)) (node (lf 105564995944592) (lf 8121147479) (lf 9150611975841031946284) (lf 105564995944592))) (node (node (lf 1433745) (lf 13490495683) (lf 3441003) (lf 9150503900445091135552)) (node (lf 12550660251) (lf 1605780) (lf 1035933476472012864) (lf 792723703766220812)) (node (lf 127005875298467) (lf 6912794663) (lf 7113965608) (lf 127005875298467)) (node (lf 11437512784544503578662) (lf 140754200477880) (lf 109956934729780) (lf 11437512784544503578662)))) (node (node (node (lf 1597575) (lf 105015911276699) (lf 3244303) (lf 8486340043499488362550)) (node (lf 1543675923) (lf 4899528773) (lf 3539325) (lf 1026930673317609544)) (node (lf 10805829787) (lf 15101272265) (lf 1117015861950873696) (lf 130854233047072)) (node (lf 97318390292621) (lf 8120999977) (lf 1117004865827602472) (lf 97318390292621))) (node (node (lf 188423) (lf 4228341815) (lf 3424565) (lf 9150620988537844842550)) (node (lf 10537312389) (lf 1663051) (lf 109960223064104) (lf 1117015860944126048)) (node (lf 123705863938193) (lf 53332690051105) (lf 9150404801462079504412) (lf 15973417136)) (node (lf 12819243183) (lf 974947) (lf 7379535393577343860780) (lf 12819243183))) (node (node (lf 42334217805837) (lf 7121298999747529801888) (lf 3522881) (lf 9150593969139103825978)) (node (lf 14564139145) (lf 14966972615) (lf 900819990092513334) (lf 792723703497785352)) (node (lf 29140078370853) (lf 15504023779) (lf 9150620974244193681436) (lf 29140078370853)) (node (lf 3557187603) (lf 974903) (lf 918834384642424884) (lf 3557187603))) (node (node (lf 1695883) (lf 15369543875) (lf 3482023) (lf 9150611986836148224064)) (node (lf 18143888236565) (lf 47834326425623) (lf 109960223178824) (lf 130854232948756)) (node (lf 1035927981531652230) (lf 1108016365720846534) (lf 1116992771199516712) (lf 1035927981531652230)) (node (lf 9076653869361651925158) (lf 25502318684) (lf 109958276907060) (lf 9076653869361651925158)))) (node (node (node (lf 1597603) (lf 855787295844155546) (lf 3244315) (lf 9150449851752004452406)) (node (lf 10403111059) (lf 4899528713) (lf 3441023) (lf 1117004865827684428)) (node (lf 12819095707) (lf 14899822746) (lf 1117019160754192486) (lf 972874287541846052)) (node (lf 130304007577765) (lf 8120770601) (lf 1117015860944044072) (lf 130304007577765))) (node (node (lf 1630343) (lf 106115691405487) (lf 3359031) (lf 8486367067296275890234)) (node (lf 819742003734659206) (lf 927853687049044106) (lf 125353386082344) (lf 101165808132128)) (node (lf 8265006124671624773776) (lf 6510288929) (lf 9150449837458353291292) (lf 130854635896894)) (node (lf 12819226791) (lf 2023603) (lf 7527172396562072010796) (lf 12819226791))) (node (node (lf 112711552966797) (lf 9445602263833815416992) (lf 3227993) (lf 7527172407557188288576)) (node (lf 972878685320429704) (lf 630857) (lf 102263641784378) (lf 7305676339897124077576)) (node (lf 125905692565667) (lf 15504007331) (lf 900814488306286632) (lf 125905692565667)) (node (lf 12282388627) (lf 16712130791) (lf 864793387331960884) (lf 12282388627))) (node (node (lf 1433759) (lf 13490495621) (lf 3424633) (lf 8265060189303468556360)) (node (lf 51129237020685) (lf 53332287348809) (lf 1026930675263766600) (lf 828750302432985110)) (node (lf 2751766537) (lf 1108016365720617126) (lf 900825483422728232) (lf 2751766537)) (node (lf 9076653868811560468630) (lf 17181802684) (lf 1117004865827602484) (lf 9076653868811560468630))))) (node (node (node (node (lf 1138821) (lf 136352328261814) (lf 17249018049) (lf 1117015860944044084)) (node (lf 139273) (lf 15369543813) (lf 3219847) (lf 1026930672914841672)) (node (lf 846764701413228684) (lf 15101272265) (lf 1117004866834595916) (lf 7305766419586253045782)) (node (lf 102815948431523) (lf 991335) (lf 1008916274136809512) (lf 102815948431523))) (node (node (lf 10000375941) (lf 12953559213) (lf 3244321) (lf 8486403093894271664182)) (node (lf 1243008891726479364) (lf 598025) (lf 819740903148535836) (lf 1117004865827848268)) (node (lf 53330676293661) (lf 1826911) (lf 1026906483658653724) (lf 891813892429758502)) (node (lf 8707709976289488486540) (lf 15906676941) (lf 819749693805723692) (lf 8707709976289488486540))) (node (node (lf 221195) (lf 864796144030826654) (lf 3473723) (lf 8412616119798322495546)) (node (lf 12416376969) (lf 129756131049612) (lf 105562444922932) (lf 7231790284410349322248)) (node (lf 15235063971) (lf 123709958062240) (lf 9150485866255372320796) (lf 999917876880851032)) (node (lf 105564995961004) (lf 958517) (lf 1116987273641639980) (lf 105564995961004))) (node (node (lf 1187979) (lf 15235342531) (lf 3424613) (lf 900825485704495168)) (node (lf 102814874558611) (lf 1769668) (lf 900825487650652224) (lf 7969876220142187741192)) (node (lf 125355869642884) (lf 125909249589412) (lf 109955995041832) (lf 125355869642884)) (node (lf 11363716796102272647188) (lf 141303956299961) (lf 1035933474257109044) (lf 11363716796102272647188)))) (node (node (node (lf 1138823) (lf 1414164371814629402) (lf 3383707) (lf 136347495776308)) (node (lf 11879456909) (lf 1035937878814244998) (lf 3441021) (lf 8412724213885960978504)) (node (lf 2214846487) (lf 1777865) (lf 126452897726550) (lf 7305658338692754096160)) (node (lf 164929764409356) (lf 991333) (lf 1117002666804314152) (lf 164929764409356))) (node (node (lf 13221666949) (lf 35738356244535) (lf 3522861) (lf 1116992771199778870)) (node (lf 10537312389) (lf 972888033719779464) (lf 1035913685262712860) (lf 136347495776342)) (node (lf 12953329821) (lf 123160269275294) (lf 918820090991247388) (lf 7969849215037097885734)) (node (lf 4228243495) (lf 16040902830) (lf 1116987273641361452) (lf 4228243495))) (node (node (lf 1400971) (lf 21475368992) (lf 3408193) (lf 1116994970223034426)) (node (lf 14564139157) (lf 13893198023) (lf 136348502523956) (lf 7305586267904576503816)) (node (lf 12013887651) (lf 1859683) (lf 8412724189696705167388) (lf 12013887651)) (node (lf 1466419) (lf 8121147447) (lf 9150620983040286703660) (lf 1466419))) (node (node (lf 1695889) (lf 125907571876035) (lf 3457387) (lf 1026926274868330560)) (node (lf 12550627475) (lf 14497120404) (lf 1116998269764829248) (lf 130854232883212)) (node (lf 819750800901554310) (lf 127008828350631) (lf 136347495333928) (lf 819750800901554310)) (node (lf 105015642841255) (lf 1153058410315055288) (lf 1008916274136809524) (lf 105015642841255)))) (node (node (node (lf 1335435) (lf 102816351084699) (lf 3227925) (lf 9150422830154240180278)) (node (lf 1812111379) (lf 5973286983) (lf 3359103) (lf 9150611991234194735176)) (node (lf 12819112095) (lf 16711950553) (lf 1117015862219309152) (lf 8191327234213792120864)) (node (lf 130304007577771) (lf 991305) (lf 125351037157416) (lf 130304007577771))) (node (node (lf 1122439) (lf 4228309039) (lf 3473717) (lf 1116992771199942710)) (node (lf 10256632915856606773254) (lf 13893214411) (lf 112159246352424) (lf 9150621013826612281444)) (node (lf 123708011454621) (lf 6510338137) (lf 7379535384781250838556) (lf 972886382975057990)) (node (lf 16040468655) (lf 974899) (lf 7379562415175108132908) (lf 16040468655))) (node (node (lf 95118293082253) (lf 9445602264933595545760) (lf 3547567) (lf 9150611983537613340730)) (node (lf 828750302433935496) (lf 16040714439) (lf 900819990360948790) (lf 792724803009429512)) (node (lf 55528357437477) (lf 15369789635) (lf 1116978477548781596) (lf 55528357437477)) (node (lf 3959873587) (lf 7986798679) (lf 1026920777309929524) (lf 3959873587))) (node (node (lf 1302663) (lf 13758963909) (lf 3252619) (lf 9150620994035402981440)) (node (lf 18143888187405) (lf 52232641372183) (lf 109956934729739) (lf 7305793440084505690132)) (node (lf 22542605918217) (lf 1108016365720846502) (lf 900822184887795752) (lf 22542605918217)) (node (lf 9076653869361651925142) (lf 2105581) (lf 1117002666804314164) (lf 9076653869361651925142)))) (node (node (node (lf 7158066364012550996100) (lf 846779546229620890) (lf 3375389) (lf 7527172402059630149686)) (node (lf 12013723795) (lf 598085) (lf 3473791) (lf 8412724216084984234060)) (node (lf 14966579355) (lf 1654938) (lf 136348770959466) (lf 130853696208932)) (node (lf 130304007577741) (lf 199018786078794) (lf 1035953265466703912) (lf 130304007577741))) (node (node (lf 9740205152083120300038) (lf 106115691405471) (lf 3424567) (lf 9150449853951027707962)) (node (lf 10805764245) (lf 1679437) (lf 126452897726504) (lf 7305541231908302716936)) (node (lf 2886000675) (lf 12986944728738600517664) (lf 7527172387765978988572) (lf 891820490707484740)) (node (lf 16040452263) (lf 1859763) (lf 900814489246040108) (lf 16040452263))) (node (node (lf 6346382602072256233604) (lf 13356277955) (lf 3277145) (lf 900825484362317888)) (node (lf 972878685320413320) (lf 794701) (lf 1008908580172857402) (lf 891809492369981448)) (node (lf 125905692565637) (lf 1876069) (lf 1008900880973791272) (lf 125905692565637)) (node (lf 12550824099) (lf 16712130743) (lf 900822184887795764) (lf 12550824099))) (node (node (lf 1695903) (lf 125907571875973) (lf 3449251) (lf 8412634141893413404744)) (node (lf 10478164982626875818004) (lf 66526963769431) (lf 1026930675532202056) (lf 792723704437309462)) (node (lf 1400875) (lf 9076870067985174806694) (lf 105558888153128) (lf 1400875)) (node (lf 12953526455) (lf 25636552798) (lf 136347495612468) (lf 12953526455))))) (node (node (node (node (lf 1204357) (lf 1531963) (lf 17248821441) (lf 1117018059967332404)) (node (lf 270353) (lf 127007083520195) (lf 3375485) (lf 1035937872303800392)) (node (lf 846763051944411276) (lf 16711950553) (lf 1117004867103031372) (lf 8191246163922941165590)) (node (lf 783720904639398026) (lf 843849) (lf 1026930672914726952) (lf 783720904639398026))) (node (node (lf 11074117765) (lf 12953559197) (lf 3195179) (lf 900819988146356278)) (node (lf 10537312403) (lf 119310502125765) (lf 900805696441352220) (lf 1117015860944044118)) (node (lf 10625756950164884652048) (lf 6510338135) (lf 1116978477548240924) (lf 972878685722574886)) (node (lf 8707709974640019669132) (lf 15906676909) (lf 864785690750517292) (lf 8707709974640019669132))) (node (node (lf 352267) (lf 1581121) (lf 3522875) (lf 9150485882748046737466)) (node (lf 12416458901) (lf 1062962225558880396) (lf 109960223064116) (lf 7305577260705321746440)) (node (lf 11476983971) (lf 1153045214564909216) (lf 8412634117704157593628) (lf 130856380727384)) (node (lf 97318457409680) (lf 2023543) (lf 8412724198492798189612) (lf 97318457409680))) (node (node (lf 1187975) (lf 15235375299) (lf 3359083) (lf 9150485886046581620800)) (node (lf 10537361555) (lf 1769620) (lf 105562176667712) (lf 7969885227341442498568)) (node (lf 1368103) (lf 1062975421309026468) (lf 123151745187880) (lf 1368103)) (node (lf 1387172460461588500) (lf 141303956054201) (lf 1116998268757737524) (lf 1387172460461588500)))) (node (node (node (lf 1204359) (lf 1414162721943142426) (lf 3260681) (lf 7379535399074901999670)) (node (lf 11879456905) (lf 1035941177349128326) (lf 3473789) (lf 8486511190180933402696)) (node (lf 4228112407) (lf 2040025) (lf 136348502523990) (lf 882806692772347936)) (node (lf 164929764360204) (lf 827465) (lf 1008918473160097832) (lf 164929764360204))) (node (node (lf 13221798021) (lf 4362592315) (lf 3375413) (lf 9150593966940080570422)) (node (lf 1286293) (lf 118760746303624) (lf 1116978478555529244) (lf 9150612004428334268512)) (node (lf 15100813469) (lf 1843297) (lf 1116978477548339228) (lf 8191246172719034187814)) (node (lf 11879702699) (lf 16040706222) (lf 7379517379178834346028) (lf 11879702699))) (node (node (lf 1663115) (lf 106115691389105) (lf 3440961) (lf 8412724206189379584058)) (node (lf 12416458889) (lf 14966972619) (lf 136348770959412) (lf 7305604282303086018568)) (node (lf 15235113123) (lf 7181475939) (lf 9150593952646429409308) (lf 15235113123)) (node (lf 3691421747) (lf 974951) (lf 1116987273641803820) (lf 3691421747))) (node (node (lf 1302667) (lf 13758931139) (lf 3539307) (lf 1116998268757917760)) (node (lf 6862900449933387776138) (lf 52232775720983) (lf 918844284206678088) (lf 792723704303091732)) (node (lf 1035923583015338118) (lf 131407143297191) (lf 900819985864507432) (lf 1035923583015338118)) (node (lf 105015642841239) (lf 136905708208312) (lf 1026930672914726964) (lf 105015642841239)))) (node (node (node (lf 1597579) (lf 855787295844221098) (lf 3211543) (lf 7379562420672666271798)) (node (lf 10134659219) (lf 598087) (lf 3383707) (lf 9150620998433449492552)) (node (lf 14966595743) (lf 1818826) (lf 1117018060974129252) (lf 792724804888477732)) (node (lf 130303739125901) (lf 991273) (lf 136347495612456) (lf 130303739125901))) (node (node (lf 1237127) (lf 96111964126363120197550110) (lf 3506485) (lf 7379562422871689527354)) (node (lf 10256777031044682629126) (lf 13758980291) (lf 9060401192) (lf 1117018059967381604)) (node (lf 15101075617) (lf 53332690018337) (lf 9150422815860589019164) (lf 891817192172601406)) (node (lf 11745452199) (lf 811059) (lf 8412580083304722071596) (lf 11745452199))) (node (node (lf 112710479126669) (lf 9445602264933595480224) (lf 3178833) (lf 9150620990736868098106)) (node (lf 972865490509791368) (lf 16040845519) (lf 100064618528822) (lf 7305658325498614562824)) (node (lf 55528894308389) (lf 15369789603) (lf 819749693805658152) (lf 55528894308389)) (node (lf 12550856883) (lf 7986798647) (lf 1035927976698888244) (lf 12550856883))) (node (node (lf 1433735) (lf 125907840344261) (lf 3375481) (lf 1116998268758081600)) (node (lf 51129505521685) (lf 103367511432038939215151126) (lf 109960491614280) (lf 7969885233938512265236)) (node (lf 2751782949) (lf 1071983720075411622) (lf 1008908577555300392) (lf 2751782949)) (node (lf 9076626847213796245654) (lf 2105533) (lf 1008918473160097844) (lf 9076626847213796245654)))) (node (node (node (lf 2483200005) (lf 12953559227) (lf 3391773) (lf 900819986804178998)) (node (lf 12013756563) (lf 4899512329) (lf 3506559) (lf 9150593979034708475980)) (node (lf 12819095703) (lf 6510321741) (lf 900805692213231644) (lf 972878685588357156)) (node (lf 6936768500368374268044) (lf 199018786078762) (lf 1117018059967332392) (lf 6936768500368374268044))) (node (node (lf 13490004101) (lf 864796144299327662) (lf 3359035) (lf 7527172404258653405242)) (node (lf 10134659209) (lf 6241755149) (lf 136348502523944) (lf 5534689829625983565832)) (node (lf 11208532131) (lf 123710025179297) (lf 900805693153017884) (lf 972886383511928902)) (node (lf 16040583343) (lf 16510632114) (lf 8265042159511796252716) (lf 16040583343))) (node (node (lf 7526974222789667537028) (lf 13624713411) (lf 3440993) (lf 8265042170506912530496)) (node (lf 1269787) (lf 794697) (lf 1008908580441292858) (lf 882806691161735176)) (node (lf 94569074278532) (lf 13134604253569890156580) (lf 1116987273641295912) (lf 94569074278532)) (node (lf 12550824083) (lf 16577781943) (lf 1116994970222805044) (lf 12550824083))) (node (node (lf 1695919) (lf 15369609413) (lf 3506553) (lf 8486421118188385828936)) (node (lf 88521223397525) (lf 66526426882121) (lf 1035937874518523976) (lf 828753600967917590)) (node (lf 58827831877675) (lf 843877) (lf 1026926274868150312) (lf 58827831877675)) (node (lf 136902151184567) (lf 25636552766) (lf 1026943867054456884) (lf 136902151184567))))) (node (node (node (node (lf 1335429) (lf 34638576050203) (lf 141303889002688) (lf 126450951569460)) (node (lf 9731940489) (lf 127007486189767) (lf 3391869) (lf 109958277021768)) (node (lf 846764701413179532) (lf 1843417) (lf 123154362794070) (lf 8191327228716233981974)) (node (lf 1417261) (lf 843817) (lf 1035937872303685672) (lf 1417261))) (node (node (lf 13221601413) (lf 12684992669) (lf 3440941) (lf 9150485880549023481910)) (node (lf 1220755) (lf 110514274869385) (lf 918820094950866972) (lf 1117018059967332438)) (node (lf 106113677910173) (lf 15101321423) (lf 7379472334386467536924) (lf 999900283486847014)) (node (lf 8707709976289488437388) (lf 15906480301) (lf 900814488306352172) (lf 8707709976289488437388))) (node (node (lf 1155211) (lf 21475369022) (lf 3244351) (lf 8265060181606887161914)) (node (lf 14563942549) (lf 129756131000460) (lf 9060401204) (lf 7969660047360073564168)) (node (lf 12013854883) (lf 140752589668512) (lf 9150503880653881835548) (lf 7969885257028256448574)) (node (lf 105564995960976) (lf 991351) (lf 9150593961442522431532) (lf 105564995960976))) (node (node (lf 1302673) (lf 1613893) (lf 3391851) (lf 918839882871832640)) (node (lf 12550643867) (lf 14497120404) (lf 1026926277217255488) (lf 8191327221019652587528)) (node (lf 56628540153895) (lf 129757741613220) (lf 125351036878888) (lf 56628540153895)) (node (lf 34638307581975) (lf 140754200477912) (lf 918844280247222324) (lf 34638307581975)))) (node (node (node (lf 1335431) (lf 105015911276715) (lf 3162383) (lf 8264979114614571089974)) (node (lf 11879587985) (lf 1646665) (lf 3506557) (lf 9150593976835685220424)) (node (lf 6375858207) (lf 136904298930377) (lf 1035951068658057312) (lf 891813892027105312)) (node (lf 97318390292645) (lf 827433) (lf 1026932871938015272) (lf 97318390292645))) (node (node (lf 73735) (lf 4362592311) (lf 3391797) (lf 9150611981338590085174)) (node (lf 1220741) (lf 118760746287240) (lf 105562176487464) (lf 9150621011627589025888)) (node (lf 106113677893777) (lf 6510338141) (lf 7379517370382741323804) (lf 8191327237512327004198)) (node (lf 11879702695) (lf 131407076245678) (lf 8412535047308448284716) (lf 11879702695))) (node (node (lf 1155085) (lf 141300197630113) (lf 3473729) (lf 8486511182484352008250)) (node (lf 14564139169) (lf 16040714443) (lf 864791193073483830) (lf 7305631303900850290696)) (node (lf 1351717) (lf 7181492323) (lf 9150611967044938924060) (lf 1351717)) (node (lf 3959857203) (lf 974935) (lf 900819985864507444) (lf 3959857203))) (node (node (lf 1433739) (lf 125907840311491) (lf 3285391) (lf 9150593972437638709312)) (node (lf 1286173) (lf 48934106488855) (lf 109956934729735) (lf 891813891221798932)) (node (lf 1035927981061849222) (lf 135805189808295) (lf 1026920777309929512) (lf 1035927981061849222)) (node (lf 7010591510958326464662) (lf 140754200232120) (lf 1035937872303685684) (lf 7010591510958326464662)))) (node (node (node (lf 1335443) (lf 855787295844221082) (lf 3227927) (lf 8486367065097252634678)) (node (lf 10403094675) (lf 4899528713) (lf 3408255) (lf 1117002666804592712)) (node (lf 10671579287) (lf 1818778) (lf 1117018061242564708) (lf 101166882258980)) (node (lf 97318390243469) (lf 598057) (lf 1026943867054456872) (lf 97318390243469))) (node (node (lf 1368199) (lf 106115691405495) (lf 3522869) (lf 8265006138411358617658)) (node (lf 12282159251) (lf 13893198019) (lf 123154362794024) (lf 1117019159479009382)) (node (lf 123708011454609) (lf 6510338081) (lf 7379562406379015110684) (lf 972881985465417790)) (node (lf 12819226795) (lf 2023651) (lf 9150449846254446313516) (lf 12819226795))) (node (node (lf 112711552835717) (lf 9445602264933327044768) (lf 3359063) (lf 1116994970223198266)) (node (lf 972878684649324680) (lf 6510207049) (lf 1116992772206690358) (lf 8191102041038283653128)) (node (lf 55528894341157) (lf 15504007363) (lf 864785690750451752) (lf 55528894341157)) (node (lf 12282388643) (lf 7986667575) (lf 1116992771199516724) (lf 12282388643))) (node (node (lf 1695879) (lf 15369576645) (lf 3408249) (lf 918844280918343752)) (node (lf 51129505521677) (lf 1777753) (lf 1008916276754251848) (lf 6125039690877872898070)) (node (lf 2751782921) (lf 1108012517094375590) (lf 1116994970222805032) (lf 2751782921)) (node (lf 9076653869361651826838) (lf 1941693) (lf 112157300195380) (lf 9076653869361651826838)))) (node (node (node (lf 9463472261) (lf 12685107373) (lf 3440925) (lf 8265042165009354391606)) (node (lf 801725406134829203) (lf 729161) (lf 3539327) (lf 9150611993433217990732)) (node (lf 14966841503) (lf 6510321693) (lf 918820090991149084) (lf 130854233079844)) (node (lf 8707709976289488486564) (lf 199018785882154) (lf 1117019159478976552) (lf 8707709976289488486564))) (node (node (lf 13490069641) (lf 864796144299327646) (lf 3391803) (lf 900822185827434554)) (node (lf 14563860629) (lf 130305886871749) (lf 100064618266676) (lf 5903624711100845686792)) (node (lf 11476967587) (lf 141302345490593) (lf 8265042150715703230492) (lf 999907981276201030)) (node (lf 106114751783085) (lf 991349) (lf 9150485875051465343020) (lf 106114751783085))) (node (node (lf 7527046280383705464964) (lf 15235326147) (lf 3490145) (lf 8412616123096857378880)) (node (lf 10404098780955983101962) (lf 12396644405983100600336) (lf 1035930177937129530) (lf 891813890416492552)) (node (lf 125355869642914) (lf 129757741859012) (lf 100059182432296) (lf 125355869642914)) (node (lf 1387172460461703204) (lf 2039929) (lf 900825483422728244) (lf 1387172460461703204))) (node (node (lf 7600842271574581133446) (lf 13758931077) (lf 3539321) (lf 9150503904843137646664)) (node (lf 88521223348365) (lf 66526963769417) (lf 1117002667811340360) (lf 855785094336987158)) (node (lf 90067113590792198824411146) (lf 8121016421) (lf 1116998268757737512) (lf 90067113590792198824411146)) (node (lf 16711622839) (lf 210014640521278) (lf 1035951066443415604) (lf 16711622839))))))
set_option maxRecDepth 524288 in
private def p14310 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xcc156886f007200dc27b83390dee1c8c438870a8def00dc01a84f105de1bf437b8871818a0b92437c039006e00cc14982a10da921b628584d502ce12d2435c07700e60caa434c07700ea00e401b83d9075a0de2433c22f0f0e2196123886388a2127a405c22710152186073810090bf10bc0f0485d80ea01940e3485b843a095242cc3a506cd215e01c803710ab0d441bb485383aa214610f8216909f051c0b5484d84420fe2132c2650779212e043804090931234235839a901b0874406476f880a1dba423c3090f192116089806088cf119c1cd484387ee040c080802300bd21061a8835e907f0d3c1cd426b84d609ec00d483d845e0922418c3c3106120ee1ec8456907302840f1445788060c341f542ab84ee0aaa17ac45705e911fe0f0843708fe0f8241bc3a507f12096023804b034606741d28824906b07340f04833808e012405681049063050c3d0482f80e201b4026804906560c62416c04d00920c6a415c3230f0d110e2358442905311ac1ce4827834601bc03181c6904b000c00981608fb71f6c1ce4823839e1e0a0a6c1b5028a05b20a5c14b029a0ef2410c13d02d9207e011808b0322017a40ec3cd07f9206e08a807e903306b40e24493892611d2030c04b036e01fa018c03100c1205e1ab881587ba0ef208bc117013202e2409c39d102308a40bd82148393090410884948387072403481c2901f04c4226480d846e075410a480b80b2041a2b3c5670ad60e3c3024567872a0e2c2b3480986261dca403c33b08be1272402c40307f1025e04b80ec900709cc1754801836e090a3ffc32705711ff618682e48ff70c1417247f9878612323fbc05901ce04123fac27d05d10e86246846b07411fce22081310f491fc619183168fdf04cc12947ed878e0f823f5c0b105d11fa61aa835300351f9e07383168fcb0f241f087ad8f5a09223f1c2f707c11f8605682e48fbf087c1fc47dd86061e123edc46b09191f6606581008faf12140e7843d04191f560e7820c8f571eac1f0441f883e11e41f047d3800a0572152c25b054a0a223e8c3a705891f3e0358069075902ce08681e70165098e13183bc8ed700d408e807e892b0904121822103aa086a248c1b1038d122611d807e812b025405c448784b60b44144447b839e0822239c1df08e310bc225824688df0ce4092446384b60a221aec25b0519028e07780a2834311441f8419d83420fdc0ce425f8ed6037a0fbc3f108a209220f7c25f077906f60de8242807707bc1dc81f6805f00bc01d40df87820d72021c04301bd02d601880b4816700c405941e38786078a0f0c3c303c107961e181e483bf0f0c0ef443b88f610ea230c47b08c511662448486883b122420e445388e61162209c473082511462298450888b114c222443788a610da215c4530855117e230845e88431184210446b88e211aa232c49508c9116e237845a87e312441f8448f891e0fc2243c48707e1123624683f08917122c1f847a187861e823c9c3d90f251df6025877c80bf011c02f416b806e05aa15cc04d057105be01b816e82db00dc0b64171806e05c20c2c04b030902e601a80b880bb011c02e405b808e016a020c033008103b602480ec8ed309843b447cd87460fe23e5c433085311c421447c9874e067a3e3c40504461d52223c3a705810a3601c828c84af105c223425184ae0fd412847c5834a022c0e347c385a20dea3e0c0c303f11efe18883408823012c0d6807e80c3018420880b48f7b022c01b81af00fd1eee0dd83ac88cf119c24487b9892e0fea22ac06b038d0b3e16783ac881f019c03c81c485bf018416f8455081d1ede3d6824a8f3300dc3cc47b180f21ec20bfc04502fd1ed611682468f67125c21fc489087d1ec603381c6832f022c0cb47af826a0d223d6c4790899065e0cb81c48f570fc423b8489090d1ea613e83648f4f0c1c1724799835e1e6222ec45d067511e623d84788f4b0f0c0e781e08f470f3c19283fe8f43073c0ef478f83a608c41054493892a124c3c7479f837a0eb23cec3c3039e077c0a4820a887b125421e448388160ffa212c483084909660998258882f11cc20b4411882e11cc208479b892e058e244846682bf057c00381628f3304f40b5428b8072096c1454797801200640ae479587fa102e249840b090b12141f8478584ee0b8a11fc1ff07d508f611f8079047905263c2843c828f051c0a483bc8f270c241f34791814203523c7c3c707fd10be244842e8f1b09cc171478b87b6100c0fe83ea8f13050400d478787a20ffa21cc4490863125421c440988620924204844c8f0b1254216478383c2050e1f8814308610f861df83e08f0304cc1a44457892a115a3bfc2170432076c0c2413188f610c202ac0550262040a3bec1b503091dee1d1827d05811de6182840107cd117623c847b08b91dde1e8822f03d11dd614f82950dc91dce20083ee8ee3087c10d476f84460fe2144c03905111db6038807700351dae1f88463028711ec24541418282050c1de476980720b2c144476788060fba3b2c3d907d91d8e03280730271120618783ee88ab120422a43af83660eba3b0c40507f11d7e1f88247090e1224225475d844e0fe23adc22507f11d660c4875787e210a4238848c8eab0e9c1fc475388ea1d4624a84928e9f10040ff831307d51d361df83cb07c11d2e16c82dd0d39) (q (ReplayFast.packedGroup 6 0x179a1a7c34f07392276110889c91530b3419548a787260e542b148a5872617aa451c2170432012c44f48a18092012c10c489f83b6077400d478387861e0a0c2c1ad0309227641687e701ce0c6c166888f0655226e12e82b891330f1c23f4897861a08041f74895864a0f3c1fd4813869e204c40e479388061e4a449c0ad06160baa43ac0ad10e9219643283fc90f708dc43d489182a2077a169c37706e60b4c144488f80f2047c3bf488d814211fa445c15110b920161e588049113006c0ed81ee910f0b6c351469187160e4c348448f891e108419c80fa8a0f0c7c283455b82ae05542ad4885815a0ba2441c3dd06b20ef2440c15702aa15723f1c17f042909fe13f82c68f57086c10b81b703091a761df87aa88f311e43f1469b82a2165a2a6c69b0a8e0c742a6469b86420c7c34e454b86160b922a2c54b063a0c7c2a24521864214822a5c69b0642152a43fc123107900b6016802905d120fe117875e8f3720fc3cd881c90fb07541ed83bc90f707ec17e4473845e11ca43cc83f0f361b5243bc15508e5155e0ab81550aad21d6095810690e70ee40b5837a90e3063407bc0f704951d3643286dc8e031c043a6486d90220ff2430c135068921760e681de8d831b041f8484b81ba0c5a424c21d03aa08dc10b4823804a0172402c3c30f551fde0ea88168fab098416582b88f6f01f4121441d883a112a380c1cd0e011ece1a688488f0f048c389477d80f6090a3bac38b071a1a5a3a9c27f0fd51cf611188048e770c341714733877e0f0430246f5806213fa271c03109c51bce1df83c309951bbe185878c89030f2424046e781ba1f52372c22907fd1b7e3db83e08dbb0f4411783fc88f703840814149829211ea36dc3c31045126e23582290935102620488348db320d431946cf86a21b3a36ac3cd07f51b3e1ec83708d9b04c40f246cb90e220d2364c751082d1b1e00481608223044412a4095812a0362249c49307c11b1611686528d7f0e7c235849b89360ff235ec2810d77056c1b2458783f600ea2c2c22d0f39144601884c4894b00c425243a187820e82283c12301f513de3d983fc87430d341d0448185f61eaa212c2210fed105e1178786837b047c0de4415880212021d6c01f10950eae1d5805f000e00240c2807d05710c660738318875701a4035818500320ae21d4c133068d0cde09e816a85fb07540f8416f835e05c206dc13d02dd025604a80da852b0e3414a42f987ba0d441b842ed87060e542c342d785461dd214bc2950d260e542c24295872e0e4c2ce42938236025a0f7c3bd03de06a61ac801a82ff05143be413b875201f41d5412580ee01d41d640b587f61d4c1f04031852a00c2048c03501ad00c6151803080b70c1c1a44045806a00cc0694031806600e401a86cb05261b7c14b82ed0d9e042c04880b5082e108c04282dd024a03bc07986bb006600e4032800100b6061c01886d903221b6a018c085006600e401a86cb0216024405a84170846105421280370daa01cc0068045035204ec018817f05ae081409280ed01e21b32176c03900660bb406786e485db028417b82e4852f0a4c14b829d81420b9214bc307006600e401a86cb052e1b94186803300721b7c01a86cb052e1b9406786cf05da0cdc14e42ed89660b7414ec3930a210a5e17682f905fa12cc2884293852e141c01c803305260a4436f42938a0e0a4c27b4297853a0a5a149c0cb05250a5e01c8507052e1cec14980cb0de5141e14982e10d8a141c364803500660c1c06782970d7a1b7435f46c58d8a00e401988608d8b0b8414946c1886e0792283c293007200cc17086c1052e1bba150c3c907c10a4e364829305420a8c373803900660c8c01a86e50d960ccc1768507068703141a142a180721b1414b82a10de91b1601c80330d8e1b12149c03905260a5c43b46e7852e21ca36ec33705e6141a364c875052e1b2436e86e710ea1ccc150803910da1cf2399c405052e00e442e82a10e6521de150873c90eb1b9c439c03900661dd2436c0c506910a4e01c80330dbe0a4c37046e7860e1b7637386c905c221b414b803310e60a4614886dc90e71b9c06586c88dcf21b414b807700e600cc439832b0dcd21b643b86c910ea21b401c80cb096921de3648875007200cc06586de90eb0b8c436c2dd0966144443686c890e70b7425988730a2121b6436887385fa141a436c2e1007200cc15186e48d9300e401986c910c30a8c36246c9852e00cc36086c90d7e033c363c2930d8d1b26019803502420354183803310d61b22393c35106c10de6256812309d50dd61bc83b706e91c2e1d38059058d1c0623b842f03bd1bde25a86de8d87088443044b3861a12ca27bc03909ee0a5c14e86f289ef00e401986c505221b0a25ac297053a1cea22bc3db03fa115a259c86b096a00e401b80330dce1cbc3a4829702ee00e401984b3096d12d601c803309ee12dc25a82f9096712c4154827305b612ca27bc039006e00d427b84030f160804435872707d61cfc38083d90ded13de27b83db00ea01cc01b8035006607fc06c803b03ea1d8c120820f039113de01c8033055a13da37bc2ef10d911ce0e6847289ef1bdc03a8065007200cc27b82930542071c36d44f78e16138c26284f709a213e419c81cd02aa077c438c42f10df112c125470b853e13440b384fd0dfb0f6442b46f78072) (ReplayFast.packedGroup 6 0x12cc18b80fb024a003425684b30de6037409280a101de0c7c24784b3024a02843a180c50e260de43c180d3039a135a006c3cf062e03740508073007200dc01a800d05f61d24397870705e20bd40fc80ef083e03b4102847f08c207440d5810d0166095c11a41f9806e0c5c0398035001a1f8407684a303aa143c0fc441b8966049405080fb098e143420d84a9099e1f8c0e7889888370f1c263831701ba028401b8035063e10d427281230a0e1b2c210841b09aa072c3a886e503f110d6069854a85530aa4092441f883e141a210c49503c2133c21a84210a0d03ee09280fb096611d417b82a98062243448740fb88ea03ec092850305f6139407d84ab0ec6049423a850305f60bdc01a8033098e12a406a812305520284365850b07ba1352255c7e308e9129e43188f0819f039c11080ce88eb03ec23a84ab09661bd418584b3024a129c423849d08be0cec256c7e1095912ae07d8475094e049403a8073007200dc264850d07b60f6412184b70a1608bc018890f06121d1c1b4872a894f049427584ab096511d607d84a708ea0494255c32509c9129e0928475094e0c8c18b80dd0956048c0928323078a0f8423b843f064a136419a84ce89b308b4267c4a90fce1362255c3c50dbd129e23a8125064a131a23ec31d08b111d609280fb078a01dc03983e108ea1d4425383dd065611f436a84e888fb0f141f0847d08be0cec1ee84750ea2118411684cf0daa12aa267c7e709bd129e1e283e108ea1d4425384cf082e12fa267c125078a0f8423e845f094e0cec01880fb0a12133c2684509894e0f141f086c908e9133e01a803306161f843b184a301aa073444644a781f60f1401a80330982133c27181cd06161f843b1879108fd0bfe0738221042d0a66185803109e103ee14c81250022142407d82f705f60bfc17182e509e209cc05680d3094e152e24984d481f703ec05a801089bf1b5426f450f8452118226dc43f0669034e0398035006600340fd84db046e03b409580ad01a5142603b807306560c5a26dc037006a161a253c31f063a129a262c0ad0a950aa601884f1007200cc17b82a9006213c413b837f0a110cd60e7820a81f70c8c14c8125002200c448780fb09b6073c1e28335098a11fa19ac073001a0bdc172850f062d03ee0928031121e1324191829900220f143f384a9063e1b5c25b81cd098a20d423f8435066a108442580fa8daf00dc01a82370b0d13261928124898b02842a542998022049426382fb00ee01cc1958325053200dc01c872d006a1c14230873f03ce07ec25f4299824a131c192807700e60cac00882fb006e00cc264872f0dae0a6418584c489930f141b484c907ba12fc17a82f1006a1c1c185851085eb11840f382f50541211e1e283fa802304940188503096621ac487884700ee004415c8314921f0c94278490d807200cc1564503806213fc092830b0f1a0b6c281450f815a03b225bc32509a90dd6185878483eb00dc01a83bb076e07d2092c4b7024a143c01b803906e9143e1c3850e908309dc42048978806225a1d4c40507511af61d386bc8f530e8c3d44903874a240a399c3c30e651d3e1ed874e8f5f10143d741c1838206fc03f48c3860e0d12430c30710c1125646188f08677048c18f833a80170884024804b00da01bc24a800a9217021c02f490986a609c41af45db845a176a483c3bb076e07ca46fc3c711bd24161128133020d027e44f809f0035240e1aa815906c11f6608987d88faf05f43eb490182fa062247bc1cf11ed23fe05687a6901f054440748fd84e20ba247dc0490096086a47cc11f042d23de116820a91eb039418b47d3802e1f4a392c7250b55237e1e788de91e706e40b648f1845a0922407c247101e1e82477c2b50581038e07280e311db22dc18d40e3862a0c5c15c80e50ed9027e47480a90442038c04f80c1020123461ee81d907791866468861891d705443d047258bba05f430541d983ae0762120c03700ea09020ecc1d900351c7601884b0816b0f1c05a46198c7608c430c46e186460c520b9c7250e3a05cc37048e9803602a417242c380b20b0a468c22f045a184a21dc43b09311dde1e388d082931e84116814889b7136c19284d882cf059c3bb48e7845a2072120c03500e6090401d405380a6040a472c30705c5122611c848891c7089c02981c10345238616882ac8fff10143c047ab913a088407387ab00321ffa46fc3cd0d511ffe3f387ff0635237603480670485236e2e581570c112366096834891af0d341cd41b18362090a46ac22f048d234e1918340911f0884070888e91a30f3c1e8862a919f218c1fe48cd87b2232e200830f07cd2016200830f0691124e0e68493100912061df84808fc70bdc3f0449385ee0b94050878283530d5c0d44461878e124a17ac2f508e9037e230813103ca077c05083b501be0ba23a6c22f0e990bf60ea87e305f9232606e8100900f201c1ff48c788b221ba06fc26701bd231605687fc905312341a688289187203c0f0489384e6224a460c0e7063522fe0dd884e917b0e542b64027804e0412400c8a906351f6610d8801042d033e06787d891770f441fd48b988b21ee245bc2cd057122d60dd816a916707343c14185827e0612458c35106c520561a88814911f01b444748af808e0134161400b8092002c45148ad913e0852455c2db05ba))) (q (ReplayFast.packedGroup 6 0xd40d5803b0452077c090824109f213c411f81250f5a185a11fc1210f4e02842888249089610bc11f81e48483014c09781ab03be048401a8037007608a437a83bf006213c4120809105ee1f92120c1210062014c06380ad083e1294276824909aa112a0efc0350066011406c830705c202b4092870d024612920d5c035006606ac06c803109a2048401a803301ae028402986cb0a2106ae01881ab09f2077c0638307024a0ba413e82db09d9077e09786f5006213441e582f707c211dc2178045014220d428841ab8062134409786f503560bdc28883cb07c211dc21781cd03be08fe0aa871c835700c42688053006a00cc0d5822901ae036428880a1024210220d5c03109e2014c117803503561bfc177873683eb221409c412f825e07d443e8240835700e401b8035035504be097807500e6090c0298031047d06ae0d58702847f08fc01c803709a213e411786fd059613f211fc86900620df427e412f882a0032029c00d09c60c44271805309d60b8c13b838b09cd014e27188cd09d20e1c257402b825e014a013c02b004d05c61dd83b906ee22fc1b84091806602420b6c3db047d05ae18487848217125425040b78d221dd435a404180820e2c14b4041852a0a5c1c7858a8043008409e80b7008201a403588210216118c389410b804202dc020810b00d61eea085c13d004202dc0b5804100d2042c41040d1843e085205bc521027a0344389813d004200cc06d816d016e058403787e902e10346290813d0e2a036c47980d101921c82068c71501b604f447985210e4203441734721920e05c238ac521027a1c4e010816106a205c217cc1130271042e09e82f902c1021608580848a43008409e827702c10096012816084230c74290411982320844076470b843a08520b5c16b00811c1e1dc83bb06e51c16183841e8de702843fa401181ba0042372c30b100510e621c82488dc3096c171401180220922364c3df040512a609184a8817303c4478409b813602e235dc2dd0c030b6c33f4017814e02bc00d4005802e00122fbc3030f19038e20288608087011c3de401581e2010a001c0150005002e18387ae800b001407140038006002a014c0290f110d061828401068117c62f8889c847f0c3411f45f1874e2132241c2b10dc111761928482854311741504569855e0d741564397872e17c418585690c020b6c3c685f68c17048c14c45698d76182c2b486bb0c16232c36446df825a0c140a246d7879e08b43da886307fd1b5613482e285ff075417f46d381422322303c3510f5115a61ec8569070e181a364c3970be11b161d387de872f0e5c2b446bb872a15a2162c3a3056a09bc162469b80a20c843ab818c8c8f0c342d1c1ff0b4510e621c81e88c730c8c36a461785f60a82308c22d0f4509d613a82f084c7098c14440238206008c08045c582fa0d3a221c39d088608222d7c7e906c516a61e1875e8b470f6c1f6459b86420fc22c3c2270201161602682cd103515f610e82528ac30f0c3eb455d880a08943f7436f83aa0dba2adc3a506c9152e16c864688c31fb423b843f08c1050e0a1888a86df08841b742f582fa0bd2230c78f046203743f8846086df1f9c460841b11510b0e1d382c286d7089412a41918116064440c416b80d205aa04ec09d06d60dbc1de41d783ae220a05cc11d0171143e3f9833486db1b1433842a9855208bc116861081a70db40694179905e01fa076c09d01d905de0bc81770da114362b085570af905e60bc81750da5142e116875e882f0c0c17242998532105a284c3c10f65137e1d3875c86e30ee41dd837082ef05dc0bc87148027011c001804b0026067426f8160840f0e943b741498f4210bc22581490b0a081c1234503874622ba272c1d511f50126025804903aa1dc226fc04700960e9410f81a2890708c424144db8096012410f821889b3087410c44d787460d7a26ac32108b106ce18d81b30629133e203832b07b61eda265c12b015a202a263c21f098e060c45644c984da23ba263c01b01d6228a260c26d056a1f4225fc3a505061aea25bc1a501160172259c35502b21ea2256c27d0e1512ae10983bc895308b446788f089470c7c22c41f3818207ca250c5650bfa054c2d444958ab61a6c2e2448f81ce2122149c1b9109d07ae18d82930629051e1de837b028e07aa23fc1830ee107ae0dc81eb02d511d61a8846f874609f41af4435874a0d82210c14f0f51107e13e82e28837046c47c43c987ee040a1d7c01f12150de601582e285eb08c40e9820885e30e8c1b342cb8e6a0da439042a98c7208c430b429990c620f20fcc25703f216741be859e851b16742b581570ab909860a881530c09095e1ca838b0706166a11ac2350ba605442d7423582aa054c2d141f9871e0e1c35941e7844a040a0e8c76b01b106d61e583c90c3906ce08d80ec83571c8c0f3873482e300840b0815d074a0d7a0a2c40106910216042846e821b05140da816a82130b2c130828c81f706cc22a83ae81a706ec0b840b583f604ac12840b3878220a204cc0351146026400d407784420864025884d074e1dfa021c0930212010a008c4db08950036006801100ee0bdc0928325016901de14c800d85ca049403b8073065600e401b8035062e0aa4259841b079e003426582fb0e921cbc38382f105ea12fc3f084a101a61d8c3c384c0801b) (q (ReplayFast.packedGroup 6 0xa7c0c7429b864a160a0c7c29b031d0efe33f82db0d1d0da616d861e85471ca41b48740831f0a8c3714185831e0612148c6f7096a0a421cfc2830fd50bee17d825d063507be40b81a903dd02e647b80b90f490bde17b841e83bf140c3fa87a9014e02bc0ef43718096011c413436b80e6156a17dc8ed062d0b0613788ee855f055442e41538aae14340a985a485570f0c26a402b844600aa143c82d06fd07b61a98286813707b404d42a1823e133a04cc8a1013107d626d81f484b31da4160409783d60ae403d80970861094e0568586836b10ec1fe403d807a13140da420d87e60fd40cf41b5836a083401e83df0fba159a0dac253041a00f42fb839507161f740da4253841a0e5401e838b00421f74249856e841b08341ba803c841b00f41c5820d072a0f842cb421187461202106c6ef0a890766158839e836b148c190858e83170ee4427870681ab08442c6831f0a3d00f606a803c800309f400041698912067a06ac82d0726035417883a512060d4421a8909076e053c45384090e020e5417d40d582d223fc06a416987260f7c01080d5008211d444e84b105420aac3f1846081ab03541c9802107be010423a81b502d2062c2508370831705a406a83bf092620fc15741698726008441683df008211d406a81b5077e18942d6852f06d6186c0b4869d00a21234114869b05ee10a40a782e303161c9c141827102f605f41fb81d90c1905a63af861481ab035447f825881ab0e4c1ef804108ea12e412c889d054212bc12981cd0796089401080ad02560404083816901ba045c1d6820d01aa11e422044b98962101425783cb04b21a7417b8780896312bc1e58393072a0bec34e425980160e4c1ef804108ea12bc12c85b905b616f212cc3cb07260f7c020847504b21a741ef804108ea096425888ab114912c61df83f1086e222c17d44af87261022252c1eb05c9128611788cf11a9125606589048817037402781e68813008445e42f187be0102176c13311390abe1c985de850f09bc26b4137838204dc111825484b70d4442a825b05a50a16138849481530c7c204400187461fd417880a90001095e18e840b112907c6202875a82d30e4c1ca85590b1205f42b9402184ae00841ba803d87260bb2010c25702d209dc010830b055d00861a8836307ba20b401e802110aa0dcc14382850f3e04bc0f8416984ae0d444168169074a0d7c484849482d3128412b835107ba1e5c1698169005a0572250c257116209c412b88b1105a12561a8828303dd0ede00b87a686cf0d9c000c909105a0d7c1db800085f7160417d85828913208c0d14367905a0d9c1b0828303bd1206416890904fa1fd41af8355002d0dfe18582e506fe0b8a23bc25d002d059e134816688c7089443a4431862e0b340f54389817600ea0bfc17f10f507c63e081f086f3015c163426d85ca0b8c136801686b30d641bc411b8656046c18d437986ae005c1724025833e00940d1427986f20b92000c00105d1095e1c5825684e709e43f5425784e6095a188c2370af909ce1ef804104e620b418887a705c6075c1bfc269002d001618186d5060600140eb80b102cd09ce1bf8388800b075c174827904e609a4002801a882b08a417f44118ea602a400d437f86fe0e541ef804107c20c74449858e88130c941df88b886ff0e241bf831f072a0f86240859287130e542cb437f872a148a1b8c537064219621b5c52f0642186a179c835072d003600687e685df089c173c05902050b86202802880b704d402d42cb81421e9a155c61b063a187a150c641063a18f2135c40502660daa12cc25906420c7c33c42598a7e0c7429d42538bd60c742f34031844e00c2121c7c5033d00a618388d88003000401440178002005a120c0010b5d08fe0008584835300040d441f58002131a0f7c00111a1077e00087e882f300040bc41d9800222b20e0c0010381027e000809e838f00042444167800223a2097c00103b10496000889e81230004451407f8002222203ac00103dd01ce000826a80cb0004422406180021042029c00100c10116000807e8037000400d40378246092a019c3a70e7900c61d380590349003609282e4800300cc0008201006600c40064033806600da01cc405026a094a01bc4bd0e3a00e41c584b8806b10141128258806700cc1ca86f4806704bc00640318626000401a8033026a0362007c3a50eb90006022805303fe01cc0188001097a12e41bf84ba8003003c000803102c201d403280370066059a018c039006101ce02983dd10ae011402981ff00e614541ca84b880e70e3c022805303fe0e2c25e4031808a014c0ff86f5006212c4039838909f901ce01883dd10ae0e4427c405380e600c404884ff096201d403280370066014c0b3c1c702ed014e01884d10a22073425880530002003c0a7816110ba1bf421684fd0862059a01cc03900660c2c155407380e601141018805001901ce0ef8045018a01cc03287a70271077e01a8033061602b406a812d001906ae1138059074e069a048c6c9008b06ac022807300ca00d4019830b01220364056813883570114097c3111219049619e86c2808b014c0d5812f0dea077c0928045006200e401a803301b202b417b84a509e20c7c09182a10df20bcc38741df806a00cc18380d8835706ac13388e500e601940fa41ab80a604bc37a8031006e) (ReplayFast.packedGroup 6 0x2c6006855100a20c7c357870508c101462cf80290ce600342a885cb00a2092c09186af060e18240a883c30a321a6c350826d08de0592028c60907860682006c08b0caa003444e8029001a014420384de80a30144006c609001a08a40458655005219cc17f822f0c6100360458655001a1f9c46086a901420c8c15883cf0d6e02c42338497076a217a008c011014211c43d2401180b2089c4058105024200420c4c6f30f49022e30480290ce608b41238451011502f609084ba8117127c0148673045a091c225843f066a03740148673045a1fc405840298c1200a405e40518d420b6c35740298052022c32a8051044606240708127035a1abc1738260831323fc04586550183039c1f040b585622302014c08b0caa01440148631045208e411d83d103121acc1d286b7016a15440f886af018205ec35f82b105860982060c08b0caa01441d2851911c6011406082cd0fcd030604588c10ca902d6014863107a218241e18051044603043ca408b80a2022c0cb83a5044606ac2a880c1005202d431841ab8c1200a431883c300a2022c1d28519016a07c416283d281171acc35b80290c620f4411883fd092e10fc0b188d705620c6c06e83350c11014604585510b9600a431881ab0d42014430480bf0b3d06ae005808b0aa21abc014863103221acc30481cd11b60f0418f848b0262078c05086e50481065e1e18608832309f41d183670fa6077a0b2c59f071e1aca05fc88b02a210cc214818c816b0f44118879481170b842e580290c621adc44e865500730f440b240298052101401c8655017e18240e783c30256167c04580b5045206442e5825301ba1e74105814f088a06ac1e983f08323073c0a8840b1121022e2cf86090072195404581bf0b9613b435b408b8052101405f8463011606440cb81c5098a00c41df4029817e00a435782511126098616d86a084a31abc120c2dd0d2900a601480be83130e3c2cf417382a20622060c31f0ec21aba05fc609017b15441e188df00161abc21880bb863e22e201cc1fb101a08dc10e859f029a00ec01c86af0482061406080bd017602fc0b9813b06721c42060c80d029a090442480c10276064437586f10e22039c0798550818320340a68237018200ea120c237007609441c480c181820b920d6c26b0266101411280230206022c120865504c2086402f81ad00ed09861358133044a040c0cd81f0848318240998225020202843d28433085209ac081808b00461014120819b0eb5090602785cb00be06343e688db0d6508ce117856c83fb0b541a341f3851a07cc13088810b550446207811083e7167413085c883d30f6c20181fd03e61e2a0ddc3250101062e1ec83e8821f0d441ec82d3066e01f40dd82890d9d027625386108103020434283870b0102062c08081071e1a0a040c351013a16ec1d2835f010213d4142409d8b0202042f483c307ba05441ca868908ae196c0a4863f03aa11d433b869b0a7a088404e875f10221d6204ec31d0ef21a02040c4f309de187404e85bb0b0217a41e18151111610cc216843708521d440c683d107fa0fec1f88233021e0b2415e832f01020b7a04ec581074a0d4404e835f12060e5434483d9116a096a0b2c2f5046213da04ec58104c6196c2f484f5007a0e3c3448683080620ec0fe83d906a21b3c1f3861d06e607340b2810d036a08a4118863f043a1364385809d031601f414482a5106e00243cb8240836b0f440da81e884c71a1c2f4803d0d120f641c7868306a20dcc0b2833104c618fc0a484ed029e10d42dd43318bd20f0c30e8779039a0f4411788670d021d7c198843884c700f4344838f0d061b3c1ec824503aa098c22a81ff0e6113b60a889010f9623aa248c8dd092113ae1e083c30bd902e62288437088a02e2274c665045a1912273c5db0bbd056e0ad81590035104619286d682a7054c28685e102a216d2162c059058a1fd4259841089c710143e644d7829e20c226ac3c30d81115603e845482df04340b7819c89a31f6442844cf85aa1f0a1d6c2e304e2005a1aac3a506aa05641b2414182820eb21dbc307076e09c4171447d864217dc34f41ed83da11be1aa846e83db07b400b87f488ef0e3c292443d878211f20f5c30d06b20b8c17287e103ae21f423b81ea881710cc2168429087a063420583348163237c1ff40278162009c17443d38d5e0c74350431187820f4a0f9c1d5046e07cc18843d387a6131e19288b8875b052c21d415386b6054a023c04b008e068a163c3ad058d059e0b382e2897f125c217843f097512f600c86c689771e9436983348973060402244b78fee0eda143c1d7050d12d6183809681530f3c054445d879e117209bc063026d064e202884d046e064c40644a588360caa0bfc17f10190bae06482ea877b20b414282e284bb075440a4097894a0b94171825d012d03b607683bc89630d442ad83dd097e09c409783bc895f09dc45844a18bea0b6445585ea81db03b41f0412d87f2041c09684068327064c1354493871e16821eac3d50c560f4c31843d587aa0f5c35444898aa60c7c35844818a9e0c7c356447991c215a2230c55106421a8212fc3c104bd110603e877c887712dc0cf43bf8e960efa218c6af064a1aa2204c6b1064a1aaa1c4c38904a10f864008316849f093c0f3436986d2186a1efc1af109d0f2e028818c831f)))) (q (q (ReplayFast.packedGroup 6 0x16fa024c0bb0cca0f0c02480b90b3619fc0718065060e107c02040e3809202ec33280b9093e239c006818900420d44210814880cb0c7c34740498c8a038c1e180bb0cca01240c780650d1d01260f381870b7e05643138387009200320c7c1870b7e14040db4187878602ec332818701ea00840c7869b032219fa0acc0bb078619940ac85bf00ca1a3c18380f50042107c33f8321107d056605d866502b2008411788770375056610f80ef0a020e940e3868f02030c1c20f8101000e060c0ac843a838f02ec33281578786019205dc0bb0c8a081c2df85f304a21a5a05dc2070b7e17cc05d8543043a08fc18f83210d1e19fc27180210d2e02040ab834d079e037c2348499038e0e6a11fc2070b7e17cc3fc842904a608fc3134253840e16fc2f9880d02f605cc0f342078082094c103868e84a702ec2a1831f0be60f0c22c8497112a020205dc2e104a6191444e80bb0fcd094e170868f0be6079c1298041095a1802129c5bf09da1a5a128c4ed037508fe0a181ba826f203c0dd40c185f6221205dc0810182075431383d7064604dc05d80e7118206b4015823f05de0efa09bc2230be6101441b86c500421a5c33f88bb069a119c24b82b1055623042a140c18be6020411185010646106c0608405064e20dc09b8021079e08a411b83ff0c4e125c21782af03cd0306111841b01020c8c06080bb8be6150c1e180bb0d1d04de10f8215026e12e201bc0370b9d090601e800c840b0f643bc420182a220c20fac84d03cb23fc20341d1839620e417441b782b20eda0c7c1e702a217ca080c3ad05c901e60a883ca80cb048c0c7404b836e012c03281d080ef089403c823b01c207d4080810300ee207c26c4031814200c20e3c48307f506a620a8864831f128c437418987820fc20bec057074e09fa0b3c30302cd04560818317022a0f8200dc01b024a11fa0b0c02d02c1058e0e3821682230b5c145818e81e30b6c07c40ed87160032054c0710352133a04ec2db00670c7c19283cf015200cc04e82dd0dde0082054c3c11171027e1c781e680670dd416e8325079e1ee404e842f0312058c04e809f0152081401984e6813f02a418f8325079e1e8c24b849d085e10fc0b1845f05ee0cec40382dd013e177c019c5f308060804019818b0b4e0e5c2e285ee813f0cd407887a4813b03b404e809e81db0944088809d01d9044616e81e5071e008204fc25301de096c04f80ed85ba196204fc24106a20f64102832d0806115c04f836106c610d40be83f705f60a4c08880ec84b705ac129c25306ea02a435d425381520c7c196869f07820c4422e800d0c520a1c1df425181de081404bc30b012d09061e7824105ba19f41c184a90cfe225c32c424185ba14ea04bc78d012d08d604f87268457039c11542338ff60c1417182fb01fa0512115c22b05c505be06d816e826f101409b41ed878e0f52024c049096104de033813683cf079c46281ba83cf079c1e1856283cf079c2c1851d01020a6c05dc3cf0175079e2b181e50af206ec3a782330ada0c4c20081e70d9620d4090842d068a1d4441541e783760c4c14e41e583ca094c0dd405b8806016a0f2c30d037700f42c540e380420d6c020409f821e1e5c1d28908813b048c04e40378042134c0f6856d006e14bc1ca86270dbe0da201bc61b07860c8422c844b013e028401b83950c4d00de44b87fb0c2a00dc30f409f8c360f0c190848d08d6122c0988459092e1e940f2878301c618340a781cb0b5a0e9410f809f0c49038e1e1848b02a21b3204fc8130e4e188a010c0e30c4200840718621013e115c32f40e383ce0c8c04f865f01c606ec34541e783ce10b43a888ba83cf17b41788693106a02843fe414b81ce079a04fc09f0e9a188204fc0210e9e027a010c0210d25027e34582450482027c11a814b02460bfc2a0414b89d6231a04fc1d50d1613ec18f831d0a8219ec17f80e70fce230411085f105421d4c15a821b0296027a120c68b0c8610440404235845216a42f6417d87b2096c1b140f98aca03e41c385fe81f315941c785fd01f2180c23a816b094103e61ca856481ef08c40be40f581ea055c0c683c301ee079407980f9118d03de21b842f07e2112c07b40f582ae0f0c213842b085204c422781e5049603d41f841eb8aea07ac11a864c83d707ac12f816b0ca108d612881eb0722194411a879304810946010865103d605ac326838f0ae907ae0f586510c820e642ba41eb83d60944130c27d0e7507ae0f5865104bf0e542ba41eb912e07aa129c2010ecd07ae120825309ba07aa129c6410c9a0e0432742518a961902120c60f0e9a18da11ac37d0c9d08ae18d82bf05f508261a6825e84070d4c1b241f58476216a0ecc2350abe15540ab856e838b087c0d3820d00ae060c00d40b5816a235a0bec17d016106b610e818104720862028c23700a20b040fa405187460a041bc4031844e0164028803082870f0c0a141ab807a065e0e1815f03e61c5c0208203050e07e20b2c769062902c61048443088a0ec424f83fc811708fc1614051820a05ec373402984560042006c1f901161954028821f001a1d5401484070e0a00360cb86b7001a118424284650ea2022c32a80290ce61b7431881d500a2237c1fe83fb04520c8c068831502f60762028c00d0aa201442e580290ce6182405886b311b6037c213844d10e1) (q (ReplayFast.packedGroup 6 0x2074120844b085e000413b84af072e053c0a481d10f56062a060c0b7001a06dc12384490ea22074120844b085e0004102819b087a06a416c80210182105c0eb80a105e606d205bc00d036e08bc0da822d082a062a000c0cf03ea1bbc00080b6819f033c0d48307031e00340db839701ea107c00a40cf801a033c0db403d82a2048200ac03d002907ce01e81f284db00f4392426b807a11da131c03d0811098601e83be84bf00f430c425b807a1532129c03d0a09094601e84cc849b00f42894249807a0c02122c03d0c5508fe01e864a846b00f43524233807a17ea115c03d0c75089601e866e844700f43144215807a1702105c03d0bf1081e01e8698840b00f43514203807a19a2100c03d0a4907f601e854683ef00f429441f5807a154a0f3c03d0bc9071e01e85dc837700f42eb41b7807a19d20dac03d0c6506a601e86b0833700f428d4199807a1aaa0cbc03d0b31064e01e85c6832300f42db418f807a17320c6c03d0c59062e01e8656831300f43244187807a184a0bac03d09c105ce01e853882db00f429a4167807a15da0acc03d0b21055e01e85c2829700f42ca4133807a16aa098c03d0a5904ae01e856a817f00f42bf40a3807a15c2028c03d0a9100ce01e8530801b00f4095803d001a088c1d287610d62221c01e800d072e1bcc2568223074a1d8424483c3091604c436c800d00a200f401982e10d62221c265800c806700f432b855300661ac404e86aa806700343e384b4801b00f4095803d001a00cc20282250f9a1a8c027c2d90fba0082006c033001a00f4358831d00021a8a006c03d072e173400680a30cad00ce01e804f0aa60e5c00686570b9a1fe421480330d4601e42d04033807a154c15d841f060e00ca027c03d0aa60c8424487050d45003601e800d0d6208742e68397078604840a8812d09c61a8c34d855305da123c31980bf009e052a096c03d0257124c00a4121807a1682006c03d043a048411b81fb05fa0f7400683870b4104861cb803d0c66168401e832d113a12240a185cc819f055c1cb40a384021682019c03d0d6200cc3554093874609bc10140778dde02d200ec80b0256089c02c83a70259005635383cf0e66005400e8481098e1ab201ac0dd0ac1007600e800b0ce1007600e80150d5a12043538605064a0f3c1e188b8802b005401a801d0ce1005635380350ce21814356809301461e8c192862f092e073414c842f087e048441a80a10d86194c00a820a806b0b8403b84cb0d3e00d416d86ac80ef01dc44e865280ef1724302816d0d6900d6099840502b21f7c03b824502ce05cc3178605039a08a40da8175006a033c3ff4175880a145c0e0824d033207f42ce81750e3d05ce202813304d615740cd84950691059e33881670ce2172430286b5091e194c0b6c4ed0b39059e0c981598ca6089409986050a2e0ea4191832706521a9c0e083cf04d60fec11484be81471ab404986a70f46127c2288497087e1814124836f0ca6005447b4093848a08a41b6822f05fe18ba00ec0930e6609140d5801d045208bc051862e803b007412340a383aa1674051854f043e0854429817b0d6a0e1c00683dd052e11f43ed834b0955028e35383cf0e9a06a43174093848a0db400e824506da091a00ec4490ea20ff41e786a6802b194c21787a5002a106404987a1003a104c0514137871a0082093c127026e19aa093c1590cce049c0b5809e82b309840934137871e15ea018c7a10f4a053c0184127807a19b2083c4d51166076207bc291004103b61388283025d038e1c28020818309cc0b340bb8442049c23d40b585ba008204fc2d9004102061c283930019016e1be80ec809308b40fb403790fe107428340218092008402d80370042081402440378176198401b80490042100405d830501020f141ed82e50c4602841178835085a10bc3a8844b07fe09241918121118502060248779004100de02480bb0bde0814010c0210c8e0122010c049112e00dc32e80c1013e008429b831f01020c941e0861507a222e204fc09f009208d405a40c1918a012201bc74d03ce0e3c01b40b58092225c05d80810c461a34330832510cd027e05a809f07e601240f3838702b217ba05ac09f0b9e02d404f874d0bbd027e04f80b5020e0fcc02480c1006e079c1c381590cc103061fb809f004202d4083866307e620dc2d981cd01ee18d4071809f00420e8c05a81070cb2012418e83210cba030429b410787ee012404f802107460fcc41b8107026e0c74190816d0b7a08cc293416d83ce012404f83f302a211cc0b68036826f0fcc04f802100920e8c3a6803703ce0e1c0b941078092027c01083f307460f0c1f8806508a200dc0f3850b0496091c0908229026e0e1c08381738cfa05660ff818a826f01241ed83f707e620dc2d881ff05f9041e1e183f7091604c4246842902a222440b98079031a13540e5817b009e028410a81070a65038e0a181e681830c1411540bb870e079a05ac897009300f402485f280cb0f0c41f40498176199405a804909d216a2024c0490a86019407380c0816b019433f831d0d1e012447f854280cb01242a180650c8a02ec33280e3004204dc073842505de1a5c0508121016a11a4236813108a220d412484150c4d04de07180bb032d038e05d80490a86019432283a303e901960248543017619941168011026e) (ReplayFast.packedGroup 6 0x19c02680330466095c07c4033809e116424b83f10856017c0198079112a052a026c15704ae064a016c07307ba0134016817e809b013403683a3074a000403e80390786116424b8063029622540cb4063809a01b41d283a30002018c16d806e80fb018c044831d00df03e40f584ed032501b600a807d00e2022c0368093025620c4037408b871e02260a48158809b01cc0eb808904c2022c026837e811701cc0eb808903f6022c18a811b05aa058438f812b02b2024e16d819681170224039884104c10226377807d04fa096416381fb01ed01f63778040807b00f40cb406780ce082a039c07306ea07e2039c1f90422002c130403383ee00cc100406f83d60b6c0c44067842a04441114057903a0902024c22d07e2012421b8445017901160aa81668053049c122802900a100ce0278143006500ee1c78166804b009409e820c805b07a410f84e5001200b412e880d03060582016c1e9101a060c11b821f09ca07ec0a6803b001206140168161071223f404c401980de094a004c0b7001208ec10f80e90432000403d817b00ce03b41dd8019009e0c6c158843507420052004c0b70032087c022806900fa06fc11c81810f92067402e800905720c5402b832a808b011400580b680af101409a885a808b006405b801700e60ee41dd808b00ae0754051884f012602ec04480b3008902ee1dd83b903820f7c04980b38786013c18a8323099e0302049c0150002013c15885088117022c00480730032024c044804500ba0adc059819c8127024c05d4089816e1f3c00083bb0772006410f80a3002a0384106819d0112095408c831b062e0ac43ea832310f2051c12040e18032013c0bd821302b9022e00480b700e6005c0ea81dd077200640e082b70786013c18a8323011603060f688b8817701cc0ee81d5077202dc10f83a700ae002415a831b062a084c0cf81c1011607e202bc6c5074e077410f8125038a015c0e081a5056602ce109831a81470eec05180930d7a0492051c3bb03b607741b5826080e7005c0008073017600541a680b707860064027821f0ff20e3c22c80b308d6125c0bd8121101a0f4405140bb874a1c9a039c0010032090402d8015074a0f3410f80e3120609d442c827b00e610ec075817b042e126c1a740b7816e005400080bb03aa0d341e08019009e087c00b848d090a02cc235875102f6048406883cf045216a409340bb816e005400c804f002e0e3c06040b7802e00641e1804f043e000405b8459090a075412e849708ca204c12040b7802e006402783c308b2125c10f8777106e101c1fe822909b602da058c3b503960ecc09040a984120002048c0b501f1022e03e884f015101c609780f880df0b6c126406d82b2082c0c4812b1061018e10a8159041613b40c4405f831a050c0cb405991fe00aa023c067025203844214023862e0c6c17183271135000e073802300c601b40378071000607c40bc4023863600ac02381f104420fe400c8317111e0cfc081802300aa086c08f812500d20ad402f405584420eac02a82b500a60242023c3270fcd00ae44e801991fe08840738019074e01642f88407049e011c015401981160004073831b062e0064158832302a1022e0738221080e1f7c0458219032a0452045c0e7044208a40458183032a083c081810501620c6c00082b10f3609041ee8265116e0ae447a80ab0ed9022e114800101ce088410d83b90776075418d831705621f5408f81bd0f3606e41bd8240803306b4110884906360c5c3ea82cf116e0b3400c835710e61292015c0590176039c17781ad0056022c02282b30631057618d82b10741047e110821b0432047c0e4415190f20902099c0cf03c100e601c8132826f027c105412b802a055400b81f2805f0a3c01740f5851e0922010c29f004103b610e81628163087c26840178ace005c05880ed01ea09740dd40f5843e082c1d280f10ec21d340f340b1802e082c07888ff096a005e12884b30fea03d400b40398002071c01c81bb016203b60768240816304ac1c7801501620c1c1de40b181620002097c2db041503b61c3812a816303e40e380b1026e04c2058c26d01f2071c05881bb025e04ac0768387048103b60598015073e20b440a81d701da0574458412f863a04ba058c1d3046202c20a4c31d032d04de04e8232825f01dc105412d84961ae40d0412190da0e7205fc079017d04460a18158809f0444416812d009e075c25b8121096a0442027c121009e0c841058223039a04443d380a103c210bc225800b11aa080a027c12103fa0444027826b00290406080870500290486377802102420a52096c111025a0902040c081004104b61be80150fba038a090c27d11ca0446088821104b5044600a825b02031bbc09b40f5874e1322072c1110041033e0e781cd030d03060518065017d00f6051816708ba052a018c6ef0042016411384c1022a1d4c09780e503de0e04120400f885e10fc018400d8406095c1124001833200340db803d00021b5c0c54001801e000409683a5001a066c3ef8407016f087c1d28100807b003c000812d074a066c131803d043e040201ec323062e03741318397001a06dc0c5822d001e04b428786f30969003e000812d001a07940074001816e07d40008205031e0e5c1e1803d0d3502de0008205013e030400a80b7001a06dc12384490ea2))) (q (ReplayFast.packedGroup 6 0xdfc00380010dde0fd400983f3098a0502000c00b07ea004c1f9800f0006015c002800106b2002400686e105a50016007800505c900261f983f50016000c02b8013001e00041ac800d06ed00061f983750e4e24240004005800a002200ac0c90011004e01b8008801f0074004400b802e0022001c0090006002c3d380c90079002e004800306ea057c005810b0052003c00986d100221c6407a845b081a005c38d80d302ee020c01740138012004415382ea801f0024001801100160dd4085802902be1c6407a845308461bbc15683af019a032406186e90e121bb437d80f30109000e00882e505c620b400a800900220b8c05780a70192005c0018005006e05c403a400b801e01dc05a83750026028400c82db00150066004832d002e041c2a2838f01a9002e005852a80270044172400980220022006c3f507e6043401281af0f32018a004c021008a01b41ba800d0012057c014871703b2219c027400d8012057c02380290666042c38b4009801200d4010802307e60fd402b800d06fe003c0038140801b1bbc0104009801a002408b801f00aa012404d802d00961dc2004c01f001a0154024802d043e0064009806701b2014c06b8045001203f407f80a50156068c0ce801b074a12f2006c00d008204ea006c041004e0194013801f00d601ec006800f00550036168800c805700ac04a40278e62010c020803b003e016402d803f00c2009a01fc059011e025200fc0410086007c02c805b009a023402f8061007e00ec013c0d10772009a01fc01f00b60104032403b8e720a8c028401f807e008401d83f307ea069c043801f0dde003c02e403f80421bbc01d83f5104a008401f8069027e0dfa034c03b07ea0fcc007816880870104034806d0086043406d820d0075010e02c805b008501a6034806d806a009a034c04102dd019e089811d01b100860108047808204ec3a2403d808e00f423c834280cb0d74171400980120be2031c0090485017e00481b08003043c000405b8012115202cc0090f61015e004837080ab0024220405180120aa2027c00902a5013600480fa8093002446e4047919a0002022c773000101063b28000807b0c3c000403b87de000201cc3e7000100de1f18000806b0f6c000403387b20002018c309000100b6004823c8057002409c40298012070a013c3ed0001008e1f58000803b0f9400040198012124200bc1ff00010056243816480230c34000400f918a0002005c00100160c141728809018a0512005c00b012100361a080008017000418485a3000200240058127098600342f188cd01f202742ec800107b20c2417282e304f209a4053807e801b0004004816b06fa1782005c00b0dde174419080f1000205ac2e983c108b2125c20088cd0baa18e43df400b80020c2400580f90802234c433400b80020c243058323062e0b9406e80a1006d002644b8000800b0324072400380020f9c1ec80e48003003400080170006002405b80050456002c0278018800b0014027800b91fe000a002c003000a00043ee8009016e002c00080170786116424b8005074a08b426b872700ad000e41780050002000c13b835506fd000e0068260800300240078001001a080a000c00f0012000418e82250322004447f8172800300040078009032200440b9812705760f3c0f383c311720c8c0018317006a08aa008c00903ce0c843fc8429017d003e00280150fba027c008804f001e001400a87dd026e00640328189044609740404015801e00141ba826080070024001822100561f9c0738047004e008c193833d0636210c1e4805500d2047a008c005015a0ba413b800f11fe0982007c00504fa221402780050fea028420f810103be032c063814f09aa03e4098812302590036377800501c611d4120400b813e0622002c02d00b2159c0058005006600340078227106600c400a400f801e125c00480ef04be00a400887a30449003600a838f006600542b3802d07820074004800b044e00340028089009100760048033000a00b400582270ace00541e08127040e08d418e8048800b005400e800500b500760168059001208fc005801504be02b401981eb0f46125c21e801d031100ce47f802c800b00b402c8567002a0114016805902ea002c00a8005031223fc0184005805a01642b38015013e037c15d81750782122c0028040805b002400580b7009e00541e084850ea200b400b8033007600541e080b907e100ce00480b700a205b41e7822d07f900b600480b7009e049c0b9822b013a089400b801985961b6a005c1ab0013002c00c84c50032002404b4019801200b40398019007a098401c80cf0066013c1e183f1086e000417480a103c6029c0a781b30c0e0ac42848014808307ac18e8188807b2214130803384fa010200cc019009e132c1304019801200b400b83c307e210dc00c8015026602843fa82608033005c1e18009005a0e3c01e40098056013c0198019074e22bc0268009029e1dec223801504ce02a2026c019056a00cc00c821d05661bbc1d388af02fa04942528009062e03ac0ad8040803300040198017043a00b41e1802b009e12142328459092e0fc421b87770162006445c8323062a0c5c07580090562053c46b81e3002a028447e815a806700cc015804f005a01dc07c805f032500ce015802d00660f0c0384033809e) (q (ReplayFast.packedGroup 1 0x12001c00300120c54084800700620ab2004c007006211e2003c01101c9001600880388007004400a82e480030fd41f9800100ae000a000c0030002) (ReplayFast.packedGroup 0 0x80030066)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14310 : (runProg 6 (evenMask 217) (s14310,get4 s14310 0) p14310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h40 h52 h56 h63 h64 h76 h84 h90 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u116 := (R u52 Z2666 52)
  have u55 := (R u56 (R u52 (R u40 Z2884 40) 52) 56)
  have u54 := (R u56 (R u52 (R u40 Z2890 40) 52) 56)
  have u24 := (R u56 (R u52 (R u40 Z2897 40) 52) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s14310 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u76 Z1439 76),(R u126 Z3302 126),(R (R Z5399 u90 90) u117 117)⟩,⟨(R u40 (R u7 Z338 7) 40),Z1757,Z3866,(R Z5673 u107 107)⟩,⟨(R Z701 u110 110),(R (R Z2268 u12 12) u42 42),Z4508,(R Z7254 u28 28)⟩,⟨Z1051,(R u52 Z2669 52),(R (R Z5129 u84 84) u107 107),Z1051⟩⟩,⟨⟨(R u65 Z64 65),(R u126 Z1536 126),Z3456,Z5448⟩,⟨Z440,(R u40 Z1836 40),(R Z4058 u90 90),Z5745⟩,⟨Z758,(R u62 Z2368 62),(R Z4914 u84 84),(R Z7588 u28 28)⟩,⟨Z1125,(R (R Z2744 u54 54) u61 61),(R (R Z5188 u84 84) u117 117),Z1125⟩⟩,⟨⟨(R Z190 u84 84),(R Z1603 u127 127),Z3593,Z5525⟩,⟨(R u76 Z579 76),(R (R Z1971 u104 104) u110 110),(R Z4262 u90 90),(R Z6738 u28 28)⟩,⟨(R u65 Z845 65),(R (R Z2501 u104 104) u110 110),Z4996,(R (R Z7753 u28 28) u55 55)⟩,⟨Z1222,(R u62 (R u57 Z2970 57) 62),Z5266,Z1222⟩⟩,⟨⟨(R u7 Z317 7),(R u65 Z1698 65),Z3763,Z5593⟩,⟨Z628,(R u106 Z2177 106),Z4416,(R Z6844 u28 28)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z2608 u116 116) u122 122),(R (R Z5075 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z3094 u28 28) u64 64),(R Z5346 u90 90),(R (R Z1311 u28 28) u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1469 u30 30) u61 61),Z3333,(R Z5410 u90 90)⟩,⟨(R u71 Z362 71),(R Z1813 u107 107),Z3875,(R Z5678 u107 107)⟩,⟨(R u7 Z707 7),(R u106 Z2282 106),(R Z4598 u107 107),(R Z7400 u24 24)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R u52 Z2675 52),(R (R Z5134 u84 84) u117 117),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩⟩,⟨⟨(R u65 Z69 65),Z1553,Z3531,Z5462⟩,⟨(R u106 Z473 106),(R Z1866 u104 104),(R Z4086 u107 107),(R Z5809 u107 107)⟩,⟨Z788,(R u109 Z2431 109),Z4935,(R (R Z7596 u28 28) u55 55)⟩,⟨(R u7 Z1141 7),(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z5201 u90 90),(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3614,Z5540⟩,⟨(R u76 Z586 76),(R u40 (R u7 Z1986 7) 40),(R Z4294 u90 90),Z6745⟩,⟨(R u65 Z853 65),(R (R Z2506 u104 104) u110 110),(R Z5027 u107 107),Z7827⟩,⟨(R (R Z1234 u84 84) u120 120),(R u57 Z3021 57),Z5301,(R (R Z1234 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R u106 Z1740 106),Z3805,Z5606⟩,⟨(R u109 Z641 109),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z4450,(R Z6948 u24 24)⟩,⟨Z958,(R u52 Z2623 52),(R (R (R Z5084 u84 84) u90 90) u117 117),Z958⟩,⟨(R Z1363 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z5354 u90 90) u107 107),(R Z1363 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1485,Z3385,Z5426⟩,⟨(R u1 Z389 1),(R u40 Z1819 40),Z3879,(R Z5694 u117 117)⟩,⟨(R u71 Z733 71),(R u76 Z2286 76),Z4666,(R (R Z7452 u28 28) u55 55)⟩,⟨Z1105,(R u52 Z2681 52),(R Z5146 u84 84),Z1105⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u63 Z1566 63),Z3566,Z5501⟩,⟨(R u106 Z484 106),Z1871,(R Z4142 u84 84),(R Z5848 u117 117)⟩,⟨Z799,Z2458,Z4964,(R (R (R Z7696 u24 24) u28 28) u55 55)⟩,⟨(R u71 Z1163 71),(R u57 Z2939 57),Z5223,(R u71 Z1163 71)⟩⟩,⟨⟨Z267,Z1653,Z3619,Z5570⟩,⟨(R u76 Z592 76),(R u71 Z2021 71),Z4322,(R Z6795 u24 24)⟩,⟨Z875,(R u121 Z2535 121),Z5049,Z875⟩,⟨(R u57 Z1245 57),(R u63 (R u57 Z3031 57) 63),(R Z5316 u90 90),(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 Z326 71),(R u106 Z1746 106),Z3830,Z5641⟩,⟨Z653,Z2204,(R Z4478 u107 107),(R (R Z7136 u28 28) u55 55)⟩,⟨(R Z968 u84 84),(R Z2660 u116 116),(R Z5100 u84 84),(R Z968 u84 84)⟩,⟨Z1389,(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R (R Z5359 u90 90) u117 117),Z1389⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1497 u125 125),Z3445,Z5441⟩,⟨(R u65 Z424 65),(R u52 Z1828 52),Z3883,(R Z5723 u107 107)⟩,⟨(R u71 Z745 71),(R (R (R u109 Z2345 109) u110 110) u125 125),Z4704,(R Z7518 u24 24)⟩,⟨Z1115,(R u52 Z2686 52),(R Z5176 u84 84),Z1115⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1581,Z3572,Z5516⟩,⟨(R Z545 u107 107),(R Z1920 u117 117),(R Z4166 u84 84),(R Z6309 u28 28)⟩,⟨Z808,(R u40 Z2472 40),Z4989,(R (R Z7740 u28 28) u55 55)⟩,⟨(R u71 Z1172 71),(R u121 Z2957 121),Z5247,(R u71 Z1172 71)⟩⟩,⟨⟨Z293,Z1658,Z3727,Z5587⟩,⟨(R u76 Z597 76),(R u56 (R u40 Z2042 40) 56),(R Z4386 u107 107),Z6822⟩,⟨Z897,(R u121 Z2548 121),(R Z5061 u84 84),Z897⟩,⟨(R u121 Z1277 121),(R u121 Z3046 121),(R Z5327 u90 90),(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 Z330 71),(R u106 Z1753 106),Z3860,Z5656⟩,⟨Z670,Z2247,Z4490,(R Z7192 u28 28)⟩,⟨(R u52 Z986 52),(R Z2664 u116 116),(R Z5115 u84 84),(R u52 Z986 52)⟩,⟨Z1393,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z5371 u90 90),Z1393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z1442 u84 84) u90 90),(R u126 Z3303 126),(R Z5401 u90 90)⟩,⟨(R u40 (R u7 Z341 7) 40),(R u106 Z1758 106),Z3868,(R Z5674 u107 107)⟩,⟨(R Z702 u110 110),(R u106 Z2279 106),Z4546,Z7258⟩,⟨Z1054,(R u56 (R u52 Z2671 52) 56),(R Z5131 u84 84),Z1054⟩⟩,⟨⟨(R u65 Z66 65),(R u126 Z1541 126),Z3471,Z5449⟩,⟨(R (R Z462 u12 12) u42 42),(R u52 (R u40 Z1837 40) 52),Z4062,(R Z5748 u117 117)⟩,⟨Z774,Z2401,(R Z4915 u84 84),(R Z7590 u28 28)⟩,⟨Z1126,(R u126 Z2815 126),(R Z5193 u90 90),Z1126⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z1604 u127 127),Z3594,Z5526⟩,⟨(R u76 Z580 76),(R (R Z1974 u104 104) u110 110),(R Z4264 u90 90),Z6740⟩,⟨(R u65 Z847 65),(R (R Z2502 u104 104) u110 110),Z5000,(R Z7763 u28 28)⟩,⟨(R (R Z1230 u84 84) u120 120),(R u62 (R u57 Z2972 57) 62),(R Z5283 u107 107),(R (R Z1230 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R u65 Z1701 65),Z3778,(R Z5594 u117 117)⟩,⟨Z631,(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),Z4422,Z6859⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z2610 u116 116) u122 122),(R (R Z5076 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1312 u28 28),Z3104,(R Z5347 u90 90),(R Z1312 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z1470 u30 30) u61 61),Z3341,(R (R Z5413 u90 90) u117 117)⟩,⟨(R u71 Z363 71),(R Z1815 u107 107),Z3876,Z5687⟩,⟨(R u7 Z710 7),(R u106 (R u76 Z2283 76) 106),(R Z4602 u107 107),Z7416⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R u56 (R u52 Z2677 52) 56),(R Z5136 u84 84),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩⟩,⟨⟨(R u65 Z70 65),Z1554,Z3534,(R Z5479 u107 107)⟩,⟨(R u76 Z477 76),(R Z1868 u116 116),Z4102,(R (R Z5812 u107 107) u117 117)⟩,⟨(R u76 Z796 76),(R (R Z2452 u107 107) u127 127),(R Z4941 u90 90),Z7601⟩,⟨(R u7 Z1146 7),(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z5206 u90 90),(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z3615,(R Z5557 u107 107)⟩,⟨(R u76 Z588 76),(R u71 Z2016 71),(R Z4306 u90 90),Z6757⟩,⟨(R u65 Z854 65),Z2507,Z5036,(R u65 Z854 65)⟩,⟨Z1235,(R u57 Z3022 57),Z5305,Z1235⟩⟩,⟨⟨(R u71 Z322 71),Z1741,Z3806,(R Z5619 u107 107)⟩,⟨(R u109 Z644 109),(R (R (R u106 Z2188 106) u110 110) u122 122),Z4462,(R (R Z7000 u28 28) u55 55)⟩,⟨(R Z964 u84 84),Z2655,(R (R Z5086 u84 84) u90 90),(R Z964 u84 84)⟩,⟨Z1378,(R Z3120 u122 122),(R Z5356 u90 90),Z1378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1490,Z3415,Z5429⟩,⟨(R u1 Z392 1),(R u40 Z1823 40),Z3880,Z5696⟩,⟨(R u71 Z739 71),(R u76 Z2287 76),Z4668,Z7483⟩,⟨Z1106,(R u56 (R u52 Z2683 52) 56),(R (R Z5159 u84 84) u107 107),Z1106⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u63 Z1571 63),Z3568,(R Z5504 u117 117)⟩,⟨(R Z514 u12 12),(R u109 Z1899 109),(R Z4146 u84 84),Z5855⟩,⟨Z800,(R u40 Z2459 40),Z4967,(R Z7714 u24 24)⟩,⟨(R u71 Z1165 71),(R u57 Z2941 57),Z5235,(R u71 Z1165 71)⟩⟩,⟨⟨Z287,Z1655,Z3620,Z5575⟩,⟨(R u76 Z593 76),(R u71 Z2022 71),Z4324,(R Z6807 u24 24)⟩,⟨Z877,(R u121 Z2541 121),(R Z5052 u117 117),Z877⟩,⟨(R u57 Z1248 57),(R u57 Z3032 57),(R Z5321 u90 90),(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z327 71),(R u106 Z1749 106),Z3854,Z5645⟩,⟨Z663,Z2207,(R Z4479 u107 107),Z7145⟩,⟨Z973,(R Z2661 u116 116),(R Z5103 u84 84),Z973⟩,⟨Z1390,(R u126 Z3201 126),(R Z5361 u90 90),Z1390⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z1498 u125 125),Z3451,Z5443⟩,⟨(R u65 Z427 65),(R u52 (R u40 Z1830 40) 52),Z3884,Z5732⟩,⟨(R u71 Z746 71),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z4716 u117 117),(R (R Z7521 u24 24) u55 55)⟩,⟨Z1118,(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z5178 u84 84),Z1118⟩⟩,⟨⟨(R Z166 u12 12),Z1582,Z3575,Z5519⟩,⟨(R u76 Z573 76),Z1924,(R Z4170 u84 84),Z6724⟩,⟨(R u1 Z823 1),(R Z2477 u64 64),Z4991,(R Z7741 u28 28)⟩,⟨(R u71 Z1174 71),(R u121 Z2962 121),(R Z5249 u107 107),(R u71 Z1174 71)⟩⟩,⟨⟨Z294,(R u65 Z1689 65),Z3729,(R Z5589 u107 107)⟩,⟨(R u76 Z598 76),(R u56 (R u40 Z2044 40) 56),Z4394,(R Z6832 u24 24)⟩,⟨Z909,Z2560,(R Z5066 u84 84),Z909⟩,⟨(R u121 Z1279 121),(R u121 Z3048 121),(R Z5328 u90 90),(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z331 71),Z1754,Z3861,Z5657⟩,⟨(R Z675 u30 30),Z2248,Z4492,(R Z7204 u24 24)⟩,⟨Z1023,Z2665,(R (R Z5118 u84 84) u107 107),Z1023⟩,⟨(R u76 Z1426 76),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R Z5388 u90 90) u107 107),(R u76 Z1426 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1447,(R u126 Z3306 126),(R Z5406 u90 90)⟩,⟨(R u40 (R u7 Z343 7) 40),Z1794,Z3873,(R Z5675 u107 107)⟩,⟨(R Z703 u110 110),(R u106 Z2280 106),Z4548,Z7275⟩,⟨(R Z1072 u117 117),(R u56 (R u52 Z2672 52) 56),(R Z5132 u84 84),(R Z1072 u117 117)⟩⟩,⟨⟨(R u65 Z67 65),(R u126 Z1542 126),Z3519,(R Z5450 u117 117)⟩,⟨(R u76 Z467 76),Z1846,Z4074,(R Z5800 u107 107)⟩,⟨(R Z780 u12 12),(R u63 Z2407 63),(R Z4919 u84 84),(R Z7593 u28 28)⟩,⟨Z1127,(R u126 Z2816 126),(R Z5195 u90 90),Z1127⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1606,Z3596,Z5530⟩,⟨(R u76 Z584 76),(R Z1975 u110 110),(R Z4266 u90 90),Z6741⟩,⟨(R u65 Z849 65),(R Z2503 u110 110),Z5006,(R (R Z7765 u28 28) u55 55)⟩,⟨(R (R Z1231 u84 84) u120 120),Z3018,Z5292,(R (R Z1231 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R u65 Z1704 65),Z3801,Z5596⟩,⟨(R u109 Z632 109),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),(R Z4434 u107 107),Z6865⟩,⟨Z917,(R Z2611 u122 122),(R (R Z5081 u84 84) u90 90),Z917⟩,⟨(R (R Z1314 u28 28) u30 30),Z3116,(R Z5350 u90 90),(R (R Z1314 u28 28) u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1472 u30 30) u61 61),Z3355,Z5419⟩,⟨(R u71 Z366 71),(R Z1817 u107 107),Z3877,Z5688⟩,⟨(R u7 Z722 7),(R u106 (R u76 Z2284 76) 106),(R Z4614 u107 107),(R Z7445 u28 28)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R u56 (R u52 Z2678 52) 56),(R Z5141 u84 84),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩⟩,⟨⟨(R u65 Z71 65),(R u63 Z1557 63),Z3563,Z5492⟩,⟨(R u106 (R u76 Z479 76) 106),(R (R Z1869 u104 104) u116 116),Z4114,Z5841⟩,⟨(R u76 Z797 76),Z2454,(R Z4950 u90 90),Z7615⟩,⟨(R u71 Z1158 71),(R (R (R Z2875 u117 117) u120 120) u127 127),Z5210,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1637,Z3616,Z5566⟩,⟨(R u76 Z589 76),(R u71 Z2018 71),(R Z4308 u90 90),Z6772⟩,⟨(R u65 Z856 65),(R u57 Z2512 57),Z5040,(R u65 Z856 65)⟩,⟨(R u57 Z1239 57),(R u63 (R u57 Z3029 57) 63),(R Z5308 u117 117),(R u57 Z1239 57)⟩⟩,⟨⟨(R u71 Z324 71),(R u106 Z1743 106),Z3809,(R Z5623 u107 107)⟩,⟨Z646,Z2196,Z4470,(R Z7084 u24 24)⟩,⟨(R Z966 u84 84),Z2658,(R Z5090 u84 84),(R Z966 u84 84)⟩,⟨Z1379,(R (R Z3121 u116 116) u122 122),(R Z5357 u90 90),Z1379⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1495 u125 125),Z3424,Z5431⟩,⟨(R u65 Z415 65),(R u52 (R u40 Z1824 40) 52),Z3881,Z5700⟩,⟨(R u71 Z740 71),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z4686,(R Z7490 u24 24)⟩,⟨Z1112,(R u56 (R u52 Z2684 52) 56),(R (R Z5163 u84 84) u107 107),Z1112⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1574,Z3569,Z5509⟩,⟨(R Z515 u12 12),(R u109 Z1902 109),(R (R Z4154 u84 84) u107 107),(R Z5858 u117 117)⟩,⟨(R u76 Z803 76),Z2461,Z4977,(R Z7734 u28 28)⟩,⟨(R u71 Z1167 71),(R u57 Z2946 57),Z5241,(R u71 Z1167 71)⟩⟩,⟨⟨Z288,Z1656,Z3689,Z5579⟩,⟨(R u76 Z594 76),(R u71 Z2023 71),(R Z4334 u107 107),Z6811⟩,⟨Z879,(R u121 Z2542 121),(R Z5058 u84 84),Z879⟩,⟨(R u121 Z1274 121),(R u57 Z3033 57),(R Z5322 u90 90),(R u121 Z1274 121)⟩⟩,⟨⟨(R u71 Z328 71),Z1750,Z3858,(R Z5648 u117 117)⟩,⟨Z665,Z2212,(R Z4480 u107 107),Z7154⟩,⟨(R u52 Z974 52),(R Z2662 u116 116),(R Z5108 u84 84),(R u52 Z974 52)⟩,⟨Z1391,(R u126 Z3203 126),(R Z5366 u90 90),Z1391⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 Z1530 126),Z3452,(R Z5445 u107 107)⟩,⟨(R u65 Z430 65),(R u40 Z1831 40),Z3885,Z5736⟩,⟨(R u71 Z748 71),(R u62 Z2362 62),(R Z4909 u84 84),(R Z7527 u28 28)⟩,⟨Z1123,(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z5181 u84 84),Z1123⟩⟩,⟨⟨(R u76 Z182 76),(R Z1601 u127 127),Z3589,Z5521⟩,⟨(R u76 Z574 76),(R u40 Z1939 40),(R Z4182 u84 84),Z6731⟩,⟨(R u65 Z840 65),Z2487,(R Z4993 u107 107),(R Z7750 u28 28)⟩,⟨(R u71 Z1175 71),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z5251,(R u71 Z1175 71)⟩⟩,⟨⟨Z295,(R u65 Z1692 65),Z3760,Z5591⟩,⟨Z599,(R u56 (R u40 Z2047 40) 56),Z4396,(R Z6840 u28 28)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z2585 u54 54),(R Z5071 u84 84),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z1280 121),(R u121 Z3059 121),(R Z5338 u90 90),(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 Z332 71),(R u106 Z1755 106),Z3863,Z5658⟩,⟨Z679,Z2250,Z4494,(R Z7217 u28 28)⟩,⟨Z1032,(R u56 (R u52 Z2667 52) 56),(R Z5121 u84 84),Z1032⟩,⟨Z1427,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z5397 u90 90),Z1427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1461,(R (R Z3315 u120 120) u127 127),(R (R Z5408 u90 90) u117 117)⟩,⟨(R u71 Z361 71),Z1797,Z3874,(R (R Z5676 u107 107) u117 117)⟩,⟨(R Z704 u110 110),(R u106 (R u76 Z2281 76) 106),(R Z4594 u107 107),Z7287⟩,⟨Z1076,(R u56 (R u52 Z2673 52) 56),(R Z5133 u84 84),Z1076⟩⟩,⟨⟨(R u65 Z68 65),(R u126 Z1546 126),Z3530,Z5452⟩,⟨(R u106 (R u76 Z470 76) 106),Z1848,Z4078,(R Z5805 u107 107)⟩,⟨Z787,(R u109 Z2429 109),Z4925,(R Z7594 u28 28)⟩,⟨Z1128,(R u126 Z2818 126),(R Z5196 u90 90),Z1128⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z3609,Z5535⟩,⟨(R u76 Z585 76),(R (R Z1976 u104 104) u110 110),(R (R Z4278 u90 90) u107 107),Z6744⟩,⟨(R u65 Z851 65),(R (R Z2504 u104 104) u110 110),Z5010,Z7778⟩,⟨(R (R Z1233 u84 84) u120 120),(R u63 (R u57 Z3019 57) 63),Z5296,(R (R Z1233 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),Z1712,Z3803,(R Z5599 u107 107)⟩,⟨(R u109 Z635 109),(R (R u106 (R Z2186 u105 105) 106) u122 122),Z4446,Z6878⟩,⟨Z926,(R (R Z2612 u116 116) u122 122),(R (R Z5082 u84 84) u90 90),Z926⟩,⟨Z1358,(R (R Z3118 u116 116) u122 122),(R Z5352 u90 90),Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1484,Z3382,Z5424⟩,⟨(R u71 Z368 71),Z1818,Z3878,Z5691⟩,⟨(R u7 Z725 7),Z2285,Z4654,(R Z7446 u28 28)⟩,⟨Z1103,(R u56 (R u52 Z2679 52) 56),(R Z5142 u84 84),Z1103⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u63 Z1560 63),Z3564,Z5497⟩,⟨(R u106 (R u76 Z481 76) 106),(R (R Z1870 u104 104) u116 116),(R Z4138 u84 84),Z5845⟩,⟨Z798,(R u40 Z2456 40),Z4954,Z7627⟩,⟨(R u71 Z1161 71),(R (R Z2876 u120 120) u127 127),Z5216,(R u71 Z1161 71)⟩⟩,⟨⟨Z247,Z1652,Z3617,Z5567⟩,⟨(R u76 Z591 76),(R u71 Z2019 71),Z4318,Z6786⟩,⟨Z864,(R u57 Z2518 57),Z5045,Z864⟩,⟨(R u57 Z1242 57),(R u63 (R u57 Z3030 57) 63),(R Z5315 u90 90),(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z325 71),Z1744,Z3823,Z5636⟩,⟨Z652,Z2198,(R Z4477 u107 107),(R Z7130 u28 28)⟩,⟨(R Z967 u84 84),Z2659,(R Z5096 u84 84),(R Z967 u84 84)⟩,⟨Z1388,(R (R Z3123 u116 116) u122 122),(R Z5358 u90 90),Z1388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1496 u125 125),Z3425,Z5438⟩,⟨(R u65 Z418 65),(R u40 Z1825 40),Z3882,(R Z5703 u117 117)⟩,⟨(R u71 Z742 71),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z4688,(R (R Z7512 u24 24) u28 28)⟩,⟨Z1114,(R u56 (R u52 Z2685 52) 56),(R Z5172 u84 84),Z1114⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1580,Z3570,Z5514⟩,⟨(R u76 Z522 76),(R u109 Z1908 109),(R Z4162 u84 84),(R Z5864 u117 117)⟩,⟨Z804,(R u40 Z2463 40),Z4979,(R Z7737 u28 28)⟩,⟨(R u71 Z1169 71),(R u121 Z2955 121),Z5245,(R u71 Z1169 71)⟩⟩,⟨⟨Z292,Z1657,Z3716,(R Z5582 u117 117)⟩,⟨(R u76 Z596 76),(R u40 Z2035 40),Z4362,Z6815⟩,⟨Z882,(R u121 Z2547 121),(R Z5060 u84 84),Z882⟩,⟨(R u121 Z1276 121),(R u57 Z3034 57),(R Z5325 u90 90),(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 Z329 71),(R u106 Z1752 106),Z3859,(R Z5654 u107 107)⟩,⟨Z667,Z2242,Z4486,Z7189⟩,⟨(R u52 Z980 52),(R Z2663 u116 116),(R Z5113 u84 84),(R u52 Z980 52)⟩,⟨Z1392,(R u126 Z3208 126),(R (R Z5369 u90 90) u117 117),Z1392⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u126 Z1535 126),Z3454,Z5447⟩,⟨(R Z436 u105 105),(R u52 (R u40 Z1835 40) 52),Z3886,Z5741⟩,⟨(R u71 Z751 71),(R u62 Z2364 62),(R Z4910 u84 84),(R (R Z7530 u28 28) u55 55)⟩,⟨Z1124,(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z5185 u84 84),Z1124⟩⟩,⟨⟨(R u76 Z185 76),(R Z1602 u127 127),Z3591,(R Z5523 u107 107)⟩,⟨(R u76 Z576 76),Z1956,(R Z4254 u90 90),Z6733⟩,⟨(R u65 Z843 65),Z2490,Z4995,(R Z7751 u28 28)⟩,⟨Z1210,(R u62 (R u57 Z2966 57) 62),Z5256,Z1210⟩⟩,⟨⟨Z296,(R u65 Z1695 65),Z3762,Z5592⟩,⟨(R Z621 u45 45),(R u40 Z2052 40),Z4402,(R Z6841 u28 28)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z2607 u116 116) u122 122),(R (R Z5073 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1310 u28 28) u30 30),Z3071,(R Z5340 u90 90),(R (R Z1310 u28 28) u30 30)⟩⟩,⟨⟨(R u71 Z333 71),(R u106 Z1756 106),Z3864,Z5661⟩,⟨Z689,Z2259,Z4506,(R Z7248 u28 28)⟩,⟨Z1044,(R u52 Z2668 52),(R Z5125 u84 84),Z1044⟩,⟨(R u76 Z1430 76),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5398 u90 90),(R u76 Z1430 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14310 ok14310)
