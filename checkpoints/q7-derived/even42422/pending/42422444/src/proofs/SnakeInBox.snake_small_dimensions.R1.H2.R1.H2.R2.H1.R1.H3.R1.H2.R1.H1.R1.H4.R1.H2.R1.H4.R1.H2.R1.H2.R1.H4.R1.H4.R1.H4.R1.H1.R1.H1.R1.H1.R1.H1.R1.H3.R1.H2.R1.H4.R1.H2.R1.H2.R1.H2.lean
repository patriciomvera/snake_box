import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s40154 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522871) (lf 7305703376888051138596) (lf 90117)) (node (lf 10805829789) (lf 1035933476472012864) (lf 10805829789) (lf 10805829789)) (node (lf 175926223028256) (lf 9372062984415078187066) (lf 175926223028256) (lf 175926223028256)) (node (lf 1013431976714764496) (lf 6272613637970259607564) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3020005381) (lf 3539297) (lf 7969885243834116915238) (lf 3020005381)) (node (lf 7046832137) (lf 9150359765465805717532) (lf 7046832137) (lf 7046832137)) (node (lf 48933166964745) (lf 891800695404544032) (lf 48933166964745) (lf 48933166964745)) (node (lf 15235375275) (lf 7674566191972782178324) (lf 15235375275) (lf 15235375275))) (node (node (lf 12013707411) (lf 85771235524636) (lf 936859785516154954) (lf 12013707411)) (node (lf 3288719405) (lf 8486322023603420708908) (lf 3288719405) (lf 3288719405)) (node (lf 5839151171) (lf 765699900402040840) (lf 5839151171) (lf 5839151171)) (node (lf 16712130743) (lf 7305703369191469744150) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236565) (lf 5771788299) (lf 18143888236565) (lf 18143888236565)) (node (lf 136352328261814) (lf 1008926169741606964) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253867162) (lf 1044939574134423560) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260687) (lf 7674737332057157451802) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204359) (lf 3440961) (lf 7305793448880598712356) (lf 1204359)) (node (lf 1335331) (lf 136348502523976) (lf 1335331) (lf 1335331)) (node (lf 869299194036617376) (lf 9150593972437638709312) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 195720049868836) (lf 7453232280287582666764) (lf 195720049868836) (lf 195720049868836))) (node (node (lf 253963) (lf 3342703) (lf 7453277332776530870314) (lf 253963)) (node (lf 12550758563) (lf 8264961085922410414108) (lf 12550758563) (lf 12550758563)) (node (lf 6107521091) (lf 855760899175186440) (lf 6107521091) (lf 6107521091)) (node (lf 1958063) (lf 7969786154746709934100) (lf 1958063) (lf 1958063))) (node (node (lf 1220741) (lf 1008892084880637963) (lf 8560199081786545356862) (lf 1220741)) (node (lf 3557187603) (lf 1144008871808401452) (lf 3557187603) (lf 3557187603)) (node (lf 120960776290452) (lf 891802890870751240) (lf 120960776290452) (lf 120960776290452)) (node (lf 136905708208312) (lf 8191246163922941165590) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 86322065875085) (lf 837769595577647158) (lf 86322065875085) (lf 86322065875085)) (node (lf 855787295844221098) (lf 9371783759039157452854) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1810589) (lf 1044946171204288520) (lf 1810589) (lf 1810589)) (node (lf 3277083) (lf 7674584212968361459744) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483134469) (lf 3260747) (lf 828755801064947750) (lf 2483134469)) (node (lf 15235113123) (lf 139646433148939) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 1144037459110920264) (lf 15235375299) (lf 15235375299)) (node (lf 135805726957799) (lf 8560145011103226118156) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695879) (lf 3187075) (lf 7453340386469849055280) (lf 1695879)) (node (lf 103915460059277) (lf 1035913683047874588) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465223) (lf 909808493555515400) (lf 5436465223) (lf 5436465223)) (node (lf 130857454665904) (lf 8191327227616722354196) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 14564139159) (lf 864785690750451723) (lf 8560262135479863541828) (lf 14564139159)) (node (lf 30239992635415) (lf 100060390408244) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 999890383049900040) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310388927) (lf 7969714100451206758426) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1302559) (lf 1116992772475125814) (lf 1302559) (lf 1302559)) (node (lf 35738356211759) (lf 1144014369366655030) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025195679) (lf 6272559594774731063308) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162407) (lf 7305766425083811184672) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1368199) (lf 3277145) (lf 936849888703545382) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 1117015860944044043) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 9150621008329054142554) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 6051225691885624573972) (lf 1908841) (lf 1908841))) (node (node (lf 10805715085) (lf 85770966892555) (lf 8191327243009885143088) (lf 10805715085)) (node (lf 4228243499) (lf 9372062967922403770396) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 972859988789870600) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 6272631657866327261206) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 1116987274916986924) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802102669463) (lf 981890277923356724) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909905947) (lf 999895880608120840) (lf 52232909905947) (lf 52232909905947)) (node (lf 3449251) (lf 7010528444612839030810) (lf 3449251) (lf 3449251))) (node (node (lf 10671579287) (lf 1035930177937129530) (lf 10671579287) (lf 10671579287)) (node (lf 105015911309487) (lf 102260353335354) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332689952801) (lf 5903651734897633214476) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391789) (lf 6272640672762163413028) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 155659) (lf 3473723) (lf 8191147092427720228900) (lf 155659)) (node (lf 123708011454623) (lf 1116998268757737483) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421873) (lf 1035933474257174592) (lf 106115691421873) (lf 106115691421873)) (node (lf 1013430876934635680) (lf 7453205258689818394636) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 95118293082253) (lf 3457381) (lf 7969903258232626429990) (lf 95118293082253)) (node (lf 1400875) (lf 85766739230748) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 909818392448942118) (lf 44535120437257) (lf 44535120437257)) (node (lf 15168258218) (lf 7674584206371291693076) (lf 15168258218) (lf 15168258218))) (node (node (lf 14161207443) (lf 837755301658050588) (lf 972891881070067792) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 8264979109117012951084) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728659) (lf 891800691847462920) (lf 1728659) (lf 1728659)) (node (lf 1144050661371723958) (lf 855785094336987158) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 18143888187405) (lf 119856096297012) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751532957909034) (lf 1035951066443415604) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810525) (lf 999906875724562440) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 7674755346455666966554) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3162439) (lf 8560181053094384680996) (lf 1335435)) (node (lf 3422871587) (lf 139647305891912) (lf 3422871587) (lf 3422871587)) (node (lf 5033730115) (lf 9372062987713613070400) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 7010528436916257636364) (lf 1892455) (lf 1892455))) (node (node (lf 647215) (lf 3424627) (lf 7453367404769078444074) (lf 647215)) (node (lf 26941055131661) (lf 7084387479601361141788) (lf 26941055131661) (lf 26941055131661)) (node (lf 981897982089117834) (lf 936825693675814920) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114718439) (lf 7453340371076686266388) (lf 17114718439) (lf 17114718439))) (node (node (lf 47832447049751) (lf 1116978477548142603) (lf 8191327250706466537534) (lf 47832447049751)) (node (lf 12282388643) (lf 1144008871808516140) (lf 12282388643) (lf 12282388643)) (node (lf 48934106587207) (lf 999889283538255880) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007675) (lf 8781559988681230073878) (lf 1007675) (lf 1007675))) (node (node (lf 88521223348365) (lf 100064886964278) (lf 88521223348365) (lf 88521223348365)) (node (lf 855786745484361882) (lf 8265006136212335362102) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701915) (lf 1044949469739221000) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391773) (lf 828753601639006240) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3440973) (lf 8191120071929467584550) (lf 10000375941)) (node (lf 368677) (lf 1035947770123173978) (lf 368677) (lf 368677)) (node (lf 598085) (lf 1035947767908483158) (lf 598085) (lf 598085)) (node (lf 135805324288167) (lf 7969885229540465754124) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7600842271574581133446) (lf 3416479) (lf 7969876242132420296752) (lf 7600842271574581133446)) (node (lf 103915460010125) (lf 1008892084881113116) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 1044916484389896200) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 6125012669280108625942) (lf 974931) (lf 974931))) (node (node (lf 14564139169) (lf 94563771711499) (lf 8191327255104513048646) (lf 14564139169)) (node (lf 11437260579116744491030) (lf 1035927976698888244) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426882121) (lf 882798990016725000) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204243271870) (lf 828752501724708890) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6375612447) (lf 102259413696519) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956063) (lf 9371927874227233570870) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202699612319) (lf 7231790286609372577804) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309863) (lf 8191210140623480274976) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1138699) (lf 3473755) (lf 1071957877524906022) (lf 1138699)) (node (lf 1035927981061849222) (lf 1117019160485757030) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035941177349128326) (lf 9371981940512506298464) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500755017) (lf 7231817312605183361044) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14027071633) (lf 105562176487435) (lf 972881985465417790) (lf 14027071633)) (node (lf 7449600047) (lf 94562832252972) (lf 7449600047) (lf 7449600047)) (node (lf 5436465225) (lf 738675003700232200) (lf 5436465225) (lf 5436465225)) (node (lf 8523817079) (lf 7674584207470803320854) (lf 8523817079) (lf 8523817079))) (node (node (lf 120407194837147) (lf 100064618266676) (lf 120407194837147) (lf 120407194837147)) (node (lf 135802505322663) (lf 1144019866924613684) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608357357895706) (lf 108863999754248) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211529) (lf 8191120065332397817882) (lf 3211529) (lf 3211529))) (node (node (lf 14966579351) (lf 1116994970222805003) (lf 14966579351) (lf 14966579351)) (node (lf 140200551866527) (lf 1116994970222919738) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944728738600517664) (lf 6493947545257412608012) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211569) (lf 7305658340891777351716) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548883) (lf 3211583) (lf 909828290805055524) (lf 548883)) (node (lf 106113677893777) (lf 9060401224) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691323553) (lf 1008911876090413120) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913024035) (lf 6272631652368769122316) (lf 6913024035) (lf 6913024035))) (node (node (lf 774698310208405636) (lf 3408231) (lf 7969930279830390702118) (lf 774698310208405636)) (node (lf 10994466657705893576714) (lf 1035913683047710748) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57730333810761) (lf 666609712007053320) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826438291503) (lf 7453232284685629177876) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 85770967253020) (lf 7969876249829001691198) (lf 1220629)) (node (lf 12953460909) (lf 8265006130714777223212) (lf 12953460909) (lf 12953460909)) (node (lf 14832787653) (lf 999887084514967560) (lf 14832787653) (lf 14832787653)) (node (lf 206716307161176) (lf 1044936278686892054) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10478164982626875818004) (lf 136348502523956) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 105016045559979) (lf 1144040757645852724) (lf 105016045559979) (lf 105016045559979)) (node (lf 794717) (lf 936857579513495560) (lf 794717) (lf 794717)) (node (lf 3211543) (lf 8191327230915257237530) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3293511) (lf 8781559996377811468324) (lf 1597603)) (node (lf 11208532131) (lf 123151745466379) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 136347495612488) (lf 13356277955) (lf 13356277955)) (node (lf 61029808365639) (lf 828759097855049740) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1302673) (lf 3252619) (lf 8560199070791429079082) (lf 1302673)) (node (lf 1351106279510458404) (lf 864776895194464284) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436383245) (lf 675621309442588680) (lf 5436383245) (lf 5436383245)) (node (lf 140203773452495) (lf 7674737328758622568468) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 84023517546408279781031942) (lf 1144000076588236828) (lf 7674737355146901635140) (lf 84023517546408279781031942)) (node (lf 837769598262853778) (lf 9371927868729675431980) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232775720983) (lf 792724797103849480) (lf 52232775720983) (lf 52232775720983)) (node (lf 1802428) (lf 6051252716781923729434) (lf 1802428) (lf 1802428))) (node (node (lf 103914386137229) (lf 1008906381149601846) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559213) (lf 981884780365283382) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451415) (lf 1071975465952673800) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522845) (lf 8191102054232423186464) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3244369) (lf 7453277330577507614758) (lf 13221666949)) (node (lf 11544076450) (lf 1117012563684425818) (lf 11544076450) (lf 11544076450)) (node (lf 56629748359235) (lf 1117015860944044118) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805726941351) (lf 8560199054298754662412) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288473613) (lf 3539325) (lf 8191246178216592326704) (lf 3288473613)) (node (lf 846771849111306380) (lf 8265123215508996046876) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449862223) (lf 747680004065902600) (lf 7449862223) (lf 7449862223)) (node (lf 1007667) (lf 7453178242589612261398) (lf 1007667) (lf 1007667))) (node (node (lf 118759605059732) (lf 1008900883591462956) (lf 8781695123058330501190) (lf 118759605059732)) (node (lf 11437512784544503480342) (lf 102259413696564) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1549304248486510664) (lf 972870983906312200) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3187075) (lf 6494001596149522546714) (lf 3187075) (lf 3187075))) (node (node (lf 4228112407) (lf 102263641784378) (lf 4228112407) (lf 4228112407)) (node (lf 96114251527134608856825886) (lf 9150620988537844842550) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9371954918371161129118) (lf 7969660049559096819724) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522857) (lf 7969885240535582031904) (lf 3522857) (lf 3522857)))) (node (node (node (lf 614411) (lf 3277151) (lf 8191210143922015158310) (lf 614411)) (node (lf 2617548809) (lf 1144040758518464614) (lf 2617548809) (lf 2617548809)) (node (lf 44535120453701) (lf 87969184874504) (lf 44535120453701) (lf 44535120453701)) (node (lf 991337) (lf 7969687075554907602964) (lf 991337) (lf 991337))) (node (node (lf 1543675923) (lf 126452897726475) (lf 936856486981271620) (lf 1543675923)) (node (lf 16040468655) (lf 1035922479140732972) (lf 16040468655) (lf 16040468655)) (node (lf 5436416017) (lf 882790193923571720) (lf 5436416017) (lf 5436416017)) (node (lf 8523800679) (lf 7010510428015306260502) (lf 8523800679) (lf 8523800679))) (node (node (lf 120409073901723) (lf 102263909990452) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361651925142) (lf 126450682888244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350171) (lf 122058139484168) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178765) (lf 909828290133966874) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293663) (lf 1144016569262653498) (lf 53330676293663) (lf 53330676293663)) (node (lf 9371810785588751548590) (lf 1116994970223034426) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 123710025212113) (lf 7305604284502109274124) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424565) (lf 8560036937906308562980) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3326271) (lf 1044936279626416164) (lf 1204357)) (node (lf 15100813457) (lf 123154362794056) (lf 15100813457) (lf 15100813457)) (node (lf 106115288670369) (lf 8265123235300205346880) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859779) (lf 7674584201973245181964) (lf 1859779) (lf 1859779))) (node (node (lf 253969) (lf 3244399) (lf 8560262118987189125158) (lf 253969)) (node (lf 11745468587) (lf 7084369465202851627036) (lf 11745468587) (lf 11745468587)) (node (lf 99135754527527676485877828) (lf 738667307118723080) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13503584176538181550126) (lf 7453250299084138692628) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1220755) (lf 85771235803164) (lf 8191246185913173721150) (lf 1220755)) (node (lf 1466419) (lf 981879282807144492) (lf 1466419) (lf 1466419)) (node (lf 14832836757) (lf 792723697592205320) (lf 14832836757) (lf 14832836757)) (node (lf 136905775325369) (lf 8191210135125922136086) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88521223397525) (lf 139646432870411) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276715) (lf 837769592020877366) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810651) (lf 1071965570347876360) (lf 1810651) (lf 1810651)) (node (lf 3326231) (lf 6493992592248802672672) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409359877) (lf 3457353) (lf 8191327236412815376420) (lf 1409359877)) (node (lf 11476983971) (lf 126453166162006) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 1117012562409111624) (lf 13624729795) (lf 13624729795)) (node (lf 108203214755541699262988326) (lf 909828289194442764) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1433739) (lf 3449251) (lf 909828291610361904) (lf 1433739)) (node (lf 103915728511147) (lf 9371810766343270563868) (lf 103915728511147) (lf 103915728511147)) (node (lf 1495245658788495372) (lf 101165002031112) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 15638077617) (lf 7674755343157132083220) (lf 15638077617) (lf 15638077617))) (node (node (lf 12416376981) (lf 819749693805658123) (lf 7969930296323065118788) (lf 12416376981)) (node (lf 1387137825643986964) (lf 9371981911925203976236) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 891803990382395400) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902529086) (lf 7231844337501482516506) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8117414157133615939732) (lf 1035927976698888203) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564735) (lf 1144014369366540342) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424395685918) (lf 5682263784414951669772) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244321) (lf 7453277327278972731424) (lf 3244321) (lf 3244321)))) (node (node (node (lf 188423) (lf 3359063) (lf 855785095410728998) (lf 188423)) (node (lf 11544076420) (lf 1035951068658057312) (lf 11544076420) (lf 11544076420)) (node (lf 56630151012419) (lf 1144050653250650198) (lf 56630151012419) (lf 56630151012419)) (node (lf 8781695141208057757862) (lf 8781650055176219508748) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5435957257) (lf 3441023) (lf 8560199074089963962416) (lf 5435957257)) (node (lf 3288719399) (lf 9150593952646429409308) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 882787994900283400) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 7305631311597431685142) (lf 2023651) (lf 2023651))) (node (node (lf 50031738724379) (lf 1035922479140667403) (lf 8781695132953935151192) (lf 50031738724379)) (node (lf 105015777091735) (lf 1116994970222805044) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950553) (lf 891809487940616200) (lf 16711950553) (lf 16711950553)) (node (lf 3252619) (lf 7453232287984164061210) (lf 3252619) (lf 3252619))) (node (node (lf 10805829787) (lf 981886979388424203) (lf 10805829787) (lf 10805829787)) (node (lf 106115691372703) (lf 864793388808405050) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690051161) (lf 5682272791614206427148) (lf 53332690051161) (lf 53332690051161)) (node (lf 3260715) (lf 8191264183819008819232) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1663115) (lf 3440993) (lf 7674728331454972461094) (lf 1663115)) (node (lf 7046750217) (lf 774704901304713244) (lf 7046750217) (lf 7046750217)) (node (lf 48933703852103) (lf 891789700288266252) (lf 48933703852103) (lf 48933703852103)) (node (lf 16644907238) (lf 7010483405318030360596) (lf 16644907238) (lf 16644907238))) (node (node (lf 1812127763) (lf 774704907143184412) (lf 972886383511928902) (lf 1812127763)) (node (lf 12819226791) (lf 819749695013699628) (lf 12819226791) (lf 12819226791)) (node (lf 15101206673) (lf 972862187813158920) (lf 15101206673) (lf 15101206673)) (node (lf 7986798647) (lf 7969741119849947774998) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618172539944263818) (lf 9060286516) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526455) (lf 123151745466420) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066907) (lf 909831583300042760) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293453) (lf 7969849208440028119066) (lf 3293453) (lf 3293453))) (node (node (lf 10625612834976808796176) (lf 105558888153099) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9371806279240076607646) (lf 9150593969139103825978) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123710025113761) (lf 8191048000041778364428) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359031) (lf 7453250307880231714852) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 7453277329477995986980) (lf 155653)) (node (lf 123705863954589) (lf 1035933474257109003) (lf 123705863954589) (lf 123705863954589)) (node (lf 1441187619047604256) (lf 105558888218688) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1013431976714764448) (lf 7010483400919983849484) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 3020136461) (lf 3375461) (lf 8191246172719034187814) (lf 3020136461)) (node (lf 1333122667527847972) (lf 819740897712701468) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 57729259986953) (lf 1071944680499691552) (lf 57729259986953) (lf 57729259986953)) (node (lf 15973761226) (lf 7969714097152671875092) (lf 15973761226) (lf 15973761226))) (node (node (lf 14161191059) (lf 819740903148535836) (lf 999910180299456586) (lf 14161191059)) (node (lf 4362477615) (lf 9371765739143089799212) (lf 4362477615) (lf 4362477615)) (node (lf 5839151123) (lf 792721498568917000) (lf 5839151123) (lf 5839151123)) (node (lf 17114783975) (lf 7453277321781414592534) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143888236557) (lf 9328836660) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 1035947767908483124) (lf 1531963) (lf 1531963)) (node (lf 999920078253801626) (lf 891820483057057800) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293455) (lf 7969885237237047148570) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335431) (lf 3506497) (lf 7674737337554715590692) (lf 1335431)) (node (lf 2617548835) (lf 136348770959432) (lf 2617548835) (lf 2617548835)) (node (lf 869298094524989600) (lf 9371954901322555981888) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1603338648525766692) (lf 7674593209172499939340) (lf 1603338648525766692) (lf 1603338648525766692))) (node (node (lf 385035) (lf 3482023) (lf 909828291207708714) (lf 385035)) (node (lf 6862972516324592599178) (lf 8486322014807327686684) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12175256455500754599946) (lf 882782497342062600) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114718439) (lf 909828289731313684) (lf 17114718439) (lf 17114718439))) (node (node (lf 10537312389) (lf 1035913685262712860) (lf 8781560010671462629438) (lf 10537312389)) (node (lf 3959873587) (lf 1008900880974135340) (lf 3959873587) (lf 3959873587)) (node (lf 118761350267028) (lf 909817289648668680) (lf 118761350267028) (lf 118761350267028)) (node (lf 136904768684216) (lf 8560181045397803286550) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 103914386186389) (lf 864791188308672523) (lf 103914386186389) (lf 103914386186389)) (node (lf 855787295844221082) (lf 864791188845625398) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1826911) (lf 1071967769371164680) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 8191093047033168429088) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630618117) (lf 3293515) (lf 7010528451209908797478) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 139647305891926) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 1117019159478976584) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 7305793435686459179020) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1433759) (lf 3219847) (lf 7305793455477668479024) (lf 1433759)) (node (lf 103915728511141) (lf 1116978477548503068) (lf 103915728511141) (lf 103915728511141)) (node (lf 6376005711) (lf 936830091722391560) (lf 6376005711) (lf 6376005711)) (node (lf 15570960560) (lf 8560262109091584475156) (lf 15570960560) (lf 15570960560))) (node (node (lf 12416458901) (lf 94562832187399) (lf 7969930297422576746566) (lf 12416458901)) (node (lf 34638307581975) (lf 100061329932340) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 1044926379994693640) (lf 1777753) (lf 1777753)) (node (lf 140204310257855) (lf 6125057707475405668378) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214846491) (lf 1144014369366392843) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211743) (lf 8265123229802647207990) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202833862863) (lf 6493920523659648335884) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211559) (lf 7453340377673756033056) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1630343) (lf 3359067) (lf 972878685722574886) (lf 1630343)) (node (lf 127005875298467) (lf 1144037459715145824) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768226848774) (lf 9371981937213971415130) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121032807) (lf 6125012668180596998164) (lf 8121032807) (lf 8121032807))) (node (node (lf 11879456909) (lf 100064618266635) (lf 882809992917844030) (lf 11879456909)) (node (lf 7449468971) (lf 819749693805723692) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 999881586956746760) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 6493992586751244533782) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897477251082) (lf 1144008872412823596) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015642841255) (lf 1008911876090232884) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 1044931877552914440) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 7305676349792728727578) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 1035930175722176523) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309471) (lf 981886979388538938) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332555735073) (lf 6051225687487578062860) (lf 53332555735073) (lf 53332555735073)) (node (lf 3440941) (lf 6494001601647080685604) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 286731) (lf 3506491) (lf 8560081973902582349860) (lf 286731)) (node (lf 10805813393) (lf 1116998270033264704) (lf 10805813393) (lf 10805813393)) (node (lf 106115691421857) (lf 1116998268757803072) (lf 106115691421857) (lf 106115691421857)) (node (lf 1859683) (lf 7674566187574735667212) (lf 1859683) (lf 1859683))) (node (node (lf 95118293049477) (lf 3506533) (lf 8191264187117543702566) (lf 95118293049477)) (node (lf 32438747504683) (lf 85767678754844) (lf 32438747504683) (lf 32438747504683)) (node (lf 57730333745221) (lf 972868787232243750) (lf 57730333745221) (lf 57730333745221)) (node (lf 130857051963562) (lf 828753600833699860) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 12013756563) (lf 837755296490422283) (lf 999917876880851032) (lf 12013756563)) (node (lf 11879702701) (lf 9371783753541599313964) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 909815090625380360) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 891813891356016662) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521685) (lf 126452897726516) (lf 51129505521685) (lf 51129505521685)) (node (lf 11585104751532957909018) (lf 1117015860944044084) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321755) (lf 1044942872669356040) (lf 6510321755) (lf 6510321755)) (node (lf 3227925) (lf 7969903251635556663322) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3211591) (lf 8781541981979301953572) (lf 1597579)) (node (lf 6644097059) (lf 119855827861590) (lf 6644097059) (lf 6644097059)) (node (lf 5033746499) (lf 119852807929928) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 7305676342096147333132) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 81605370723245044590002182) (lf 3473779) (lf 7674737340853250474026) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 837755297430192156) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436432453) (lf 972854491231649800) (lf 5436432453) (lf 5436432453)) (node (lf 16040911055) (lf 7305793440084505690132) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256632915856606773254) (lf 1116978478823964700) (lf 8560262132181328658494) (lf 10256632915856606773254)) (node (lf 12282388627) (lf 8265123224305089069100) (lf 12282388627) (lf 12282388627)) (node (lf 48934106587159) (lf 1044925280483049480) (lf 48934106587159) (lf 48934106587159)) (node (lf 1007709) (lf 7969930271034297679894) (lf 1007709) (lf 1007709))) (node (node (lf 103914654638229) (lf 981884783385329718) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559227) (lf 8486367065097252634678) (lf 12953559227) (lf 12953559227)) (node (lf 69825498701911) (lf 1071971067906097160) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440925) (lf 7305658338692754096160) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3457357) (lf 8560054953404329705510) (lf 11074117765)) (node (lf 434213) (lf 1035947767908483083) (lf 434213) (lf 434213)) (node (lf 13222035588) (lf 1117012562409111638) (lf 13222035588) (lf 13222035588)) (node (lf 128108608413863) (lf 8191246158425383026700) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187857) (lf 3441021) (lf 7453376415266868084784) (lf 1187857)) (node (lf 846773498580123812) (lf 1035913683047989276) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449731147) (lf 693636807732150280) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 6272586621870053474326) (lf 974899) (lf 974899))) (node (node (lf 101165808402580) (lf 94567328825388) (lf 8560262136579375169606) (lf 101165808402580)) (node (lf 11437512784544503578662) (lf 1116992771199516724) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 891806189405683720) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204243140798) (lf 7453223280784909303834) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2080595991) (lf 102263641669690) (lf 2080595991) (lf 2080595991)) (node (lf 34638576148527) (lf 8486511180285328752694) (lf 34638576148527) (lf 34638576148527)) (node (lf 1144037465621479630) (lf 7305577262904345001996) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3408169) (lf 8560145022098342395936) (lf 3408169) (lf 3408169)))) (node (node (node (lf 106507) (lf 3490139) (lf 7305766428382346068006) (lf 106507)) (node (lf 1035927981531652230) (lf 1117019159478976523) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 126457193447558) (lf 9372063005305799114848) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121032807) (lf 7305604288900155785236) (lf 8121032807) (lf 8121032807))) (node (node (lf 14027202705) (lf 9060286475) (lf 999903583229689918) (lf 14027202705)) (node (lf 11879702699) (lf 94563771777068) (lf 11879702699) (lf 11879702699)) (node (lf 6510223439) (lf 747682203089190920) (lf 6510223439) (lf 6510223439)) (node (lf 8121147495) (lf 8560027923010472411158) (lf 8121147495) (lf 8121147495))) (node (node (lf 102814874558611) (lf 100059182432267) (lf 102814874558611) (lf 102814874558611)) (node (lf 135802505322647) (lf 5771952180) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584816600607743361050) (lf 111063023042568) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227913) (lf 8781415875692177211418) (lf 3227913) (lf 3227913))) (node (node (lf 14966841503) (lf 1116994971498381370) (lf 14966841503) (lf 14966841503)) (node (lf 140200551833775) (lf 1144016568389795898) (lf 140200551833775) (lf 140200551833775)) (node (lf 12986944728738600452128) (lf 828747003226963980) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309873) (lf 7453232293481722200100) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244351) (lf 936849888569327652) (lf 77978150488493595035746308)) (node (lf 123705863938193) (lf 9328836680) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557171377) (lf 1035933474257289280) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892579) (lf 828752500785184780) (lf 1892579) (lf 1892579))) (node (node (lf 774704907479523466) (lf 3457383) (lf 8191291208715307974694) (lf 774704907479523466)) (node (lf 10994520702001000833034) (lf 1116978477548339228) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 48933703852041) (lf 675616911396012040) (lf 48933703852041) (lf 48933703852041)) (node (lf 1648378493358686254) (lf 7674593213570546450452) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10182836931262867980292) (lf 85766739034123) (lf 7453376422963449479230) (lf 10182836931262867980292)) (node (lf 11879686289) (lf 8486367059599694495788) (lf 11879686289) (lf 11879686289)) (node (lf 14832787605) (lf 1044923081459761160) (lf 14832787605) (lf 14832787605)) (node (lf 206716307046488) (lf 7305766419586253045782) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10478164982626875817996) (lf 136347495333899) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 105016045559963) (lf 1144050653250650164) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321693) (lf 972886377069330440) (lf 6510321693) (lf 6510321693)) (node (lf 3227927) (lf 8781650062872800903194) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7969930278730879074340) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 123154631229526) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 139646433149000) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 7010555458514021908492) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 3375481) (lf 8560289142783976652842) (lf 1433745)) (node (lf 1351104630041640972) (lf 864776896133988380) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6241787917) (lf 693635708220506120) (lf 6241787917) (lf 6241787917)) (node (lf 16040927441) (lf 7969885233938512265236) (lf 16040927441) (lf 16040927441))) (node (node (lf 12282224791) (lf 94561490010123) (lf 7969885260326791331908) (lf 12282224791)) (node (lf 29140480991253) (lf 8486511174787770613804) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 101166210138120) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 6125039693076896153626) (lf 2089087) (lf 2089087))) (node (node (lf 121506572181645) (lf 1008906378532012043) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559197) (lf 1008906378532159542) (lf 12953559197) (lf 12953559197)) (node (lf 69825364451407) (lf 1071978764487606280) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490079) (lf 7305676353091263610912) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221798021) (lf 3260753) (lf 7674638259462424887334) (lf 13221798021)) (node (lf 94569074278532) (lf 1144034161180262490) (lf 94569074278532) (lf 94569074278532)) (node (lf 47834058006599) (lf 1144037459110920278) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143297191) (lf 8781559983183671934988) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957261) (lf 3359103) (lf 8560181059691454447664) (lf 5435957261)) (node (lf 846773498580074636) (lf 8486484144393913319452) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448523) (lf 765694402843820040) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 8191048005539336503318) (lf 811059) (lf 811059))) (node (node (lf 118759605141654) (lf 1008900880973791243) (lf 8191327260602071187536) (lf 118759605141654)) (node (lf 101717107957927) (lf 102260353220660) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 999892582073188360) (lf 16711950553) (lf 16711950553)) (node (lf 3195139) (lf 828753601236353050) (lf 3195139) (lf 3195139))) (node (node (lf 6375596055) (lf 102260353220619) (lf 6375596055) (lf 6375596055)) (node (lf 96114251522628260181950494) (lf 9371981917422762115126) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1144037465621381278) (lf 8191020978444014092300) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162411) (lf 8191246169420499304480) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1155211) (lf 3318163) (lf 8560145025396877279270) (lf 1155211)) (node (lf 7046750245) (lf 1144050653854679160) (lf 7046750245) (lf 7046750245)) (node (lf 48933166964805) (lf 111058929401864) (lf 48933166964805) (lf 48933166964805)) (node (lf 860233) (lf 6051252713483388846100) (lf 860233) (lf 860233))) (node (node (lf 1812111379) (lf 136348770959367) (lf 972885284000301124) (lf 1812111379)) (node (lf 11745452199) (lf 1116987273641361452) (lf 11745452199) (lf 11745452199)) (node (lf 6510223377) (lf 891797393312530440) (lf 6510223377) (lf 6510223377)) (node (lf 8523800663) (lf 7305658333195195957270) (lf 8523800663) (lf 8523800663))) (node (node (lf 120409073868947) (lf 105562176487476) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076626847213796245654) (lf 136347495497780) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510733439179) (lf 127555697704968) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195149) (lf 999900282681540634) (lf 3195149) (lf 3195149))) (node (node (lf 53328528777233) (lf 105562176553024) (lf 53328528777233) (lf 53328528777233)) (node (lf 9371810785588751548574) (lf 1144016568389910586) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 123710025212065) (lf 7453178237092054122508) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473717) (lf 6494019616045590200356) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1071957877390688292) (lf 1335429)) (node (lf 15101075617) (lf 123154631229512) (lf 15101075617) (lf 15101075617)) (node (lf 869299194305118384) (lf 8486484164185122619456) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1859747) (lf 6272640659568023879692) (lf 1859747) (lf 1859747))) (node (node (lf 385041) (lf 3260783) (lf 8560289140584953397286) (lf 385041)) (node (lf 11611234467) (lf 819740898920677404) (lf 11611234467) (lf 11611234467)) (node (lf 99135754527523827993837576) (lf 747674506507681800) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1958119) (lf 7231916391796985692180) (lf 1958119) (lf 1958119))) (node (node (lf 10537312403) (lf 981870486713761803) (lf 8560181067388035842110) (lf 10537312403)) (node (lf 3691421747) (lf 1008900880974020652) (lf 3691421747) (lf 3691421747)) (node (lf 14564237461) (lf 101166075904008) (lf 14564237461) (lf 14564237461)) (node (lf 136904835801273) (lf 8560145016600784257046) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88521223397517) (lf 139647305891892) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276699) (lf 8264979114614571089974) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853149) (lf 936859778536783880) (lf 14832853149) (lf 14832853149)) (node (lf 3162395) (lf 828752502127362080) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483101701) (lf 3490121) (lf 8560262117887677497380) (lf 2483101701)) (node (lf 12013854883) (lf 136348502523990) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 1144034160575987784) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777123) (lf 999900281742016524) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695883) (lf 3473785) (lf 972878686393663536) (lf 1695883)) (node (lf 97318390292621) (lf 85767678918684) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495245659191148556) (lf 855765297221763080) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 15973810384) (lf 8560199058696801173524) (lf 15973810384) (lf 15973810384))) (node (node (lf 14563860629) (lf 819749699509993516) (lf 8560226106682844512324) (lf 14563860629)) (node (lf 169328347742228) (lf 9372062976718496792620) (lf 169328347742228) (lf 169328347742228)) (node (lf 65427317907479) (lf 909818389160312840) (lf 65427317907479) (lf 65427317907479)) (node (lf 14093884496544902398014) (lf 7305631313796454940698) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8117414157133615939724) (lf 1035927979182309430) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738356244535) (lf 981884780365398070) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658223678075989245982) (lf 5903624713299868942348) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277089) (lf 882806692772347936) (lf 3277089) (lf 3277089)))) (node (node (node (lf 319495) (lf 3424599) (lf 882806693175001126) (lf 319495)) (node (lf 1368103) (lf 1035951066443415563) (lf 1368103) (lf 1368103)) (node (lf 56630687883331) (lf 8486511200076538052698) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076843046387410583718) (lf 5682272796012252938260) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288604689) (lf 3473791) (lf 8781560002974881234992) (lf 3288604689)) (node (lf 4228259887) (lf 9371954881531346681884) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 891795194289242120) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 7453205264187376533526) (lf 2023635) (lf 2023635))) (node (node (lf 50031738740763) (lf 1035922481624170540) (lf 8781695136252470034526) (lf 50031738740763)) (node (lf 135802505339063) (lf 1144016568389681204) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 909823886718533640) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 8191102050933888303130) (lf 3285391) (lf 3285391))) (node (node (lf 10805829783) (lf 981886982677020730) (lf 10805829783) (lf 10805829783)) (node (lf 140200686117047) (lf 8265006138411358617658) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690051105) (lf 6051207673089068548108) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309867) (lf 8560199065293870940192) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1155085) (lf 3473761) (lf 7969876236634862157862) (lf 1155085)) (node (lf 3288637449) (lf 774704902646890524) (lf 3288637449) (lf 3288637449)) (node (lf 57729796874311) (lf 765696607303057434) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040878283) (lf 7231844334202947633172) (lf 16040878283) (lf 16040878283))) (node (node (lf 5570256915) (lf 85765396856839) (lf 999907981276201030) (lf 5570256915)) (node (lf 16040452263) (lf 819749695953223724) (lf 16040452263) (lf 16040452263)) (node (lf 123159329751184) (lf 999883785980035080) (lf 123159329751184) (lf 123159329751184)) (node (lf 7986667575) (lf 8191102048734865047574) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618171440365453450) (lf 4832264203) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136902151184567) (lf 126450683002932) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 936853181466918920) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 8191210137324945391642) (lf 3162383) (lf 3162383))) (node (node (lf 10625756950164884652048) (lf 981890277923356683) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1581121) (lf 9371954898024021098554) (lf 1581121) (lf 1581121)) (node (lf 123709890961617) (lf 8781343810401557757964) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408183) (lf 828759099465662500) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 7674638258362913259556) (lf 286725)) (node (lf 12953329823) (lf 1035933476740448320) (lf 12953329823) (lf 12953329823)) (node (lf 175926222913568) (lf 981890277923422272) (lf 175926222913568) (lf 175926222913568)) (node (lf 1013431976714698912) (lf 7231844329804901122060) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 80999653353768227677749252) (lf 3391845) (lf 8560181054193896308774) (lf 80999653353768227677749252)) (node (lf 1333122666856742920) (lf 837755296490618908) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 48933703852101) (lf 101166076616740) (lf 48933703852101) (lf 48933703852101)) (node (lf 15973761194) (lf 828752501322055700) (lf 15973761194) (lf 15973761194))) (node (node (lf 10403111059) (lf 819740897712504843) (lf 1044946176573243466) (lf 10403111059)) (node (lf 4362477613) (lf 837764093523214380) (lf 4362477613) (lf 4362477613)) (node (lf 1794259) (lf 101165807435784) (lf 1794259) (lf 1794259)) (node (lf 17114783927) (lf 7969786155846221561878) (lf 17114783927) (lf 17114783927))) (node (node (lf 51129505521691) (lf 119855827861556) (lf 51129505521691) (lf 51129505521691)) (node (lf 34638576050203) (lf 1117012562409111604) (lf 34638576050203) (lf 34638576050203)) (node (lf 990912328639266970) (lf 936856480001851400) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326223) (lf 8191246166121964421146) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597575) (lf 3522881) (lf 7969885242734605287460) (lf 1597575)) (node (lf 2885984291) (lf 139647037456456) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 9150620994035402981440) (lf 1597507) (lf 1597507)) (node (lf 195719646969892) (lf 8191102043237306908684) (lf 195719646969892) (lf 195719646969892))) (node (node (lf 385055) (lf 3359091) (lf 999900283755282474) (lf 385055)) (node (lf 1417261) (lf 9150404801462079504412) (lf 1417261) (lf 1417261)) (node (lf 14698537163) (lf 891789696731021320) (lf 14698537163) (lf 14698537163)) (node (lf 17114718415) (lf 936849887495585812) (lf 17114718415) (lf 17114718415))) (node (node (lf 47830836371475) (lf 1035913683047514123) (lf 7969930293024530235454) (lf 47830836371475)) (node (lf 3959840803) (lf 1035922479141011500) (lf 3959840803) (lf 3959840803)) (node (lf 120960373522580) (lf 936838887815544840) (lf 120960373522580) (lf 120960373522580)) (node (lf 1040507) (lf 7674755344256643710998) (lf 1040507) (lf 1040507))) (node (node (lf 103914386186381) (lf 100064618414134) (lf 103914386186381) (lf 103914386186381)) (node (lf 855787295844155546) (lf 864791189785149494) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690034775) (lf 972891874627551240) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326235) (lf 8560027928508030550048) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483200005) (lf 3342667) (lf 7453250308979743342630) (lf 2483200005)) (node (lf 1351717) (lf 1008926169741606923) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1144040757645852744) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 7674728317161321299980) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695903) (lf 3375485) (lf 7453367408067613327408) (lf 1695903)) (node (lf 97318390243469) (lf 1144000075715379228) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 972858889278226440) (lf 7449747535) (lf 7449747535)) (node (lf 1007735) (lf 5903651740395191353366) (lf 1007735) (lf 1007735))) (node (node (lf 14563942549) (lf 94567060275244) (lf 8191291226307494019142) (lf 14563942549)) (node (lf 65425170161687) (lf 981884780365135924) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332287348809) (lf 792726996127137800) (lf 53332287348809) (lf 53332287348809)) (node (lf 140203773386943) (lf 6272631660065350516762) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214846487) (lf 864793387331960843) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956087) (lf 8486484158687564480566) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862815) (lf 828743704692031500) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227943) (lf 7674701306558673305632) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4899086345) (lf 3391835) (lf 999900283486847014) (lf 4899086345)) (node (lf 819750800901554310) (lf 1144037459110920203) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821735768159698950) (lf 9372063002007264231514) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274569) (lf 6272586620770541846548) (lf 7047274569) (lf 7047274569))) (node (node (lf 14026940557) (lf 102263909990407) (lf 891817192172601406) (lf 14026940557)) (node (lf 4228243495) (lf 837764092583641132) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 1044917583901540360) (lf 16040845519) (lf 16040845519)) (node (lf 135255098540210) (lf 828752501456273430) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 85232590957989897410068490) (lf 1144008871808172043) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642841239) (lf 1035933474257109044) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608357357961290) (lf 104465953177608) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3383707) (lf 7453250302382673575962) (lf 3383707) (lf 3383707))) (node (node (lf 14966579355) (lf 1035930178205564986) (lf 14966579355) (lf 14966579355)) (node (lf 140200551866551) (lf 1008908577555415098) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332287299617) (lf 6125012663782550487052) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457325) (lf 828753601907441700) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548875) (lf 3522875) (lf 855785095276511268) (lf 548875)) (node (lf 12953329821) (lf 1144019867529101376) (lf 12953329821) (lf 12953329821)) (node (lf 106115691389105) (lf 1144019866924679232) (lf 106115691389105) (lf 106115691389105)) (node (lf 843875) (lf 7969714092754625363980) (lf 843875) (lf 843875))) (node (node (lf 6346382602072256233604) (lf 3539301) (lf 8560199068592405823526) (lf 6346382602072256233604)) (node (lf 32438613270563) (lf 981870486713958428) (lf 32438613270563) (lf 32438613270563)) (node (lf 48933166948361) (lf 909823890007081008) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 7231871355800711905300) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 837755301926486044) (lf 1044953873154637912) (lf 14161240211)) (node (lf 12953460911) (lf 864785691287486508) (lf 12953460911) (lf 12953460911)) (node (lf 14698569875) (lf 936836688792256520) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264484952) (lf 909828289865531414) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 51129505521677) (lf 126450682724363) (lf 51129505521677) (lf 51129505521677)) (node (lf 11585104751532957843482) (lf 1144037459110920244) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 761947) (lf 1071964470836232200) (lf 761947) (lf 761947)) (node (lf 3277077) (lf 8560199061995336056858) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3227975) (lf 7674755351953225105444) (lf 1335443)) (node (lf 3422904355) (lf 119856096297046) (lf 3422904355) (lf 3422904355)) (node (lf 5570617411) (lf 123151745466440) (lf 5570617411) (lf 5570617411)) (node (lf 61029942616103) (lf 7453250294686092181516) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187979) (lf 3506547) (lf 7674755355251759988778) (lf 1187979)) (node (lf 26941055082509) (lf 9150422815860589019164) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436432397) (lf 999876089398525960) (lf 5436432397) (lf 5436432397)) (node (lf 16040911023) (lf 7674728321559367811092) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777031044682629126) (lf 1144000076319801372) (lf 8560289153779092930622) (lf 10256777031044682629126)) (node (lf 12550824099) (lf 8486484153190006341676) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 1071946878649925640) (lf 52232775721031) (lf 52232775721031)) (node (lf 25502367836) (lf 8191327228716233981974) (lf 25502367836) (lf 25502367836))) (node (node (lf 103914654638221) (lf 981884780365135883) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107373) (lf 9150449851752004452406) (lf 12685107373) (lf 12685107373)) (node (lf 53332690001951) (lf 999917870841004040) (lf 53332690001951) (lf 53332690001951)) (node (lf 3473693) (lf 7453232291282698944544) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221601413) (lf 3490125) (lf 828759099599880230) (lf 13221601413)) (node (lf 3557138469) (lf 1117012563415990362) (lf 3557138469) (lf 3557138469)) (node (lf 1630279) (lf 1144034160575987798) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 8560181039900245147660) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1140957193) (lf 3473789) (lf 7674737344151785357360) (lf 1140957193)) (node (lf 792728653582860428) (lf 1116978477548617756) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 720658405899026440) (lf 6375989319) (lf 6375989319)) (node (lf 1007715) (lf 828747003898052630) (lf 1007715) (lf 1007715))) (node (node (lf 118757994446996) (lf 981879285827190828) (lf 8560289158177139441734) (lf 118757994446996)) (node (lf 11437512784544503578646) (lf 1144014369366392884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1549291054346977352) (lf 909820588183601160) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 140203706269886) (lf 8560027925209495666714) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 4228112411) (lf 102259413696523) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705591) (lf 9150593966940080570422) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926708908190) (lf 7453151215494289850380) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424553) (lf 7305793446681575456800) (lf 3424553) (lf 3424553)))) (node (node (node (lf 221195) (lf 3539291) (lf 7453340380972290916390) (lf 221195)) (node (lf 8486322024707295297670) (lf 1117019160754192486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 126457663250566) (lf 9372063008604333998182) (lf 126457663250566) (lf 126457663250566)) (node (lf 7047274569) (lf 7453178241490100633620) (lf 7047274569) (lf 7047274569))) (node (node (lf 936845490254913676) (lf 9060401163) (lf 1044939579503476798) (lf 936845490254913676)) (node (lf 11879702695) (lf 981879282806980652) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412361) (lf 765696601867108360) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147479) (lf 6494001593950499291158) (lf 8121147479) (lf 8121147479))) (node (node (lf 120407060603027) (lf 102263641554996) (lf 120407060603027) (lf 120407060603027)) (node (lf 7010591510958326464662) (lf 119852807815220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825607806998102042) (lf 114361557975048) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260681) (lf 7453277323980437848090) (lf 3260681) (lf 3260681))) (node (node (lf 8191210140627843104918) (lf 1144016568994218042) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551833759) (lf 1008908577555529786) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738332016672) (lf 7010456379322219577356) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375413) (lf 7674593222366639472676) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3277119) (lf 972878685588357156) (lf 1106053)) (node (lf 123708011454621) (lf 119855827861576) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557171361) (lf 1116998268757917760) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504007363) (lf 7010501415318493364236) (lf 15504007363) (lf 15504007363))) (node (node (lf 774704907278172292) (lf 3539303) (lf 8560226090190170095654) (lf 774704907278172292)) (node (lf 10994520702000933650442) (lf 1144000075715215388) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57729796874249) (lf 693631310173929480) (lf 57729796874249) (lf 57729796874249)) (node (lf 1648386740299874350) (lf 7969741118750436147220) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1243008891726479364) (lf 85770967367708) (lf 7674737351848366751806) (lf 1243008891726479364)) (node (lf 12953460881) (lf 9150449846254446313516) (lf 12953460881) (lf 12953460881)) (node (lf 14161584277) (lf 747687700647411720) (lf 14161584277) (lf 14161584277)) (node (lf 136905775456473) (lf 7453340372176197894166) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10478164980977407000588) (lf 136348770959412) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 103916399648923) (lf 7084387493895012302902) (lf 103916399648923) (lf 103916399648923)) (node (lf 761885) (lf 999907975236206600) (lf 761885) (lf 761885)) (node (lf 3277079) (lf 6125057710773940551712) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3375433) (lf 8191291207615796346916) (lf 1089541)) (node (lf 12013838499) (lf 126452897726550) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 1008926169741606984) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 7305703363693911605260) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695889) (lf 3408249) (lf 882806693846089776) (lf 1695889)) (node (lf 1351106279510409228) (lf 8486367050803601473564) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1495245659191197764) (lf 720657306387382280) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 16040927409) (lf 8191246162823429537812) (lf 16040927409) (lf 16040927409))) (node (node (lf 819742003734659206) (lf 94567328546860) (lf 8191246189211708604484) (lf 819742003734659206)) (node (lf 169328347856932) (lf 9150593961442522431532) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232641470535) (lf 855775192826560520) (lf 52232641470535) (lf 52232641470535)) (node (lf 69826438225983) (lf 6272613645666841002010) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6936696433977169445004) (lf 1008906381418037302) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12684992669) (lf 1035927976699035702) (lf 12684992669) (lf 12684992669)) (node (lf 105784551419033653416149022) (lf 1071984262045827080) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178785) (lf 7453250305681208459296) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1105927) (lf 3293521) (lf 7969786164642314584102) (lf 1105927)) (node (lf 11074289796) (lf 1144034160575987723) (lf 11074289796) (lf 11074289796)) (node (lf 56630687899719) (lf 1117019159478976598) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394310) (lf 8191327223218675843084) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731785) (lf 3383707) (lf 7674755358550294872112) (lf 2214731785)) (node (lf 1433647) (lf 9150566931048665137180) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 792716001010696200) (lf 14027448519) (lf 14027448519)) (node (lf 679987) (lf 6125039690877872898070) (lf 679987) (lf 679987))) (node (node (lf 118759605141652) (lf 1008900883859898412) (lf 8560262142076933308496) (lf 118759605141652)) (node (lf 101717107957911) (lf 1008908577555300404) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843417) (lf 101166881308680) (lf 1843417) (lf 1843417)) (node (lf 3219847) (lf 7010510430214329516058) (lf 3219847) (lf 3219847))) (node (node (lf 6375858207) (lf 102263910219834) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405495) (lf 9372062982216054931510) (lf 106115691405495) (lf 106115691405495)) (node (lf 1144036915530023070) (lf 8559955859918876213260) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195179) (lf 8560181050895361425440) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1269899) (lf 3342687) (lf 7305793449980110340134) (lf 1269899)) (node (lf 3288653833) (lf 1144050653250650123) (lf 3288653833) (lf 3288653833)) (node (lf 57729259987013) (lf 738667312957390860) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032777) (lf 6125039689778361270292) (lf 8121032777) (lf 8121032777))) (node (node (lf 3422724115) (lf 774704906874748956) (lf 1044942878038360132) (lf 3422724115)) (node (lf 12819226795) (lf 1144008871808237612) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502259728) (lf 909811792090447880) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800631) (lf 7453232285785140805654) (lf 8523800631) (lf 8523800631))) (node (node (lf 6862900449933387776138) (lf 105557411659787) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653869361651826838) (lf 139646433034292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 882809985133166600) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244301) (lf 7305766421785276301338) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293661) (lf 105557948629003) (lf 53330676293661) (lf 53330676293661)) (node (lf 9371810785588751483038) (lf 8265123232001670463546) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123710025179345) (lf 7674539165976971395084) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506485) (lf 828755800930730020) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 7453340379872779288612) (lf 1597573)) (node (lf 123708011454609) (lf 126452897726536) (lf 123708011454609) (lf 123708011454609)) (node (lf 869299194305118368) (lf 9150566950839874437184) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047241765) (lf 828753600296828940) (lf 7047241765) (lf 7047241765))) (node (node (lf 647185) (lf 3285391) (lf 8781650069469870669862) (lf 647185)) (node (lf 12550774955) (lf 819740899860201500) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 765688905285599240) (lf 1663051) (lf 1663051)) (node (lf 2089199) (lf 7305703368091958116372) (lf 2089199) (lf 2089199))) (node (node (lf 10537312389) (lf 981870490002604060) (lf 7674755366246876266558) (lf 10537312389)) (node (lf 3959857203) (lf 1035922479140896812) (lf 3959857203) (lf 3959857203)) (node (lf 14832672917) (lf 855774093314916360) (lf 14832672917) (lf 14832672917)) (node (lf 136905708339416) (lf 7674728322658879438870) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 103914654638235) (lf 837769595309211702) (lf 103914654638235) (lf 103914654638235)) (node (lf 105015911211163) (lf 8486340043499488362550) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843421) (lf 972888576092618760) (lf 1843421) (lf 1843421)) (node (lf 3195163) (lf 7305649331493499338784) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 8781623046772594769956) (lf 4630585349)) (node (lf 15235080355) (lf 136347495612427) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 1035951066443415624) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643271) (lf 7453340366678639755276) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1302663) (lf 3506553) (lf 999900284157935664) (lf 1302663)) (node (lf 103915460059301) (lf 981870486714122268) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 882786895388639240) (lf 1695823) (lf 1695823)) (node (lf 15973810352) (lf 7969930269934786052116) (lf 15973810352) (lf 15973810352))) (node (node (lf 12416458903) (lf 837764092583575563) (lf 8781587035567761784900) (lf 12416458903)) (node (lf 1499191) (lf 837769590141796404) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 936839987327189000) (lf 65426780905495) (lf 65426780905495)) (node (lf 14093884496544365527102) (lf 7453205266386399789082) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8117414155484147122316) (lf 1116992772206690358) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738356244527) (lf 1008906378532274230) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025195727) (lf 6051198665889813790732) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293473) (lf 891813892027105312) (lf 3293473) (lf 3293473)))) (node (node (node (lf 581639) (lf 3490135) (lf 891813892429758502) (lf 581639)) (node (lf 3691372583) (lf 1035951068926492768) (lf 3691372583) (lf 3691372583)) (node (lf 56630687948871) (lf 9150593986731289870426) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266164902) (lf 7453160227091591118868) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5436088337) (lf 3506559) (lf 7969930285327948841008) (lf 5436088337)) (node (lf 7449485359) (lf 9150620974244193681436) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 909809593067159560) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 8191075027137100775446) (lf 2023603) (lf 2023603))) (node (node (lf 50031738707987) (lf 1116987274648551468) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107859607) (lf 105557948629044) (lf 101717107859607) (lf 101717107859607)) (node (lf 52233044189259) (lf 936845484885409800) (lf 52233044189259) (lf 52233044189259)) (node (lf 3318163) (lf 6494019610548032061466) (lf 3318163) (lf 3318163))) (node (node (lf 12819112095) (lf 1008908580172857402) (lf 12819112095) (lf 12819112095)) (node (lf 140200686117039) (lf 8486367067296275890234) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690018385) (lf 7305586270103599759372) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326251) (lf 8781559994178788212768) (lf 3326251) (lf 3326251)))) (node (node (node (lf 24740957921293) (lf 3490145) (lf 7453376409769309945894) (lf 24740957921293)) (node (lf 7046832165) (lf 8043555121041219354652) (lf 7046832165) (lf 7046832165)) (node (lf 44535120453641) (lf 909811795379175450) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040878251) (lf 7305631310497920057364) (lf 16040878251) (lf 16040878251))) (node (node (lf 10134659219) (lf 85770967089180) (lf 1044943977549987910) (lf 10134659219)) (node (lf 16040583343) (lf 8043600165833586163756) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 738678302235164680) (lf 1728595) (lf 1728595)) (node (lf 17114800375) (lf 7305676347593705472022) (lf 17114800375) (lf 17114800375))) (node (node (lf 8043618172539877081226) (lf 9328721972) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622839) (lf 136347495612468) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 972881979022753800) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 7453367395972985421850) (lf 3211535) (lf 3211535))) (node (node (lf 87046201075363972919820304) (lf 981890281211904064) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356162593) (lf 9150620990736868098106) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709890896033) (lf 6051252709085342334988) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424567) (lf 7010555471708161441828) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548869) (lf 3440955) (lf 7969786163542802956324) (lf 548869)) (node (lf 15100813471) (lf 1116998269764829248) (lf 15100813471) (lf 15100813471)) (node (lf 106115691421881) (lf 1008911876090298432) (lf 106115691421881) (lf 106115691421881)) (node (lf 1013431976446263456) (lf 7305631306099873546252) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 95117487743109) (lf 3424613) (lf 7674755353052736733222) (lf 95117487743109)) (node (lf 1333122667527831560) (lf 864776894657495068) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 57729796874309) (lf 101166210834470) (lf 57729796874309) (lf 57729796874309)) (node (lf 15973564586) (lf 7453223277486374420500) (lf 15973564586) (lf 15973564586))) (node (node (lf 12013723795) (lf 819740903416971292) (lf 1071967774337515594) (lf 12013723795)) (node (lf 4362477585) (lf 8043618180232095678508) (lf 4362477585) (lf 4362477585)) (node (lf 1728707) (lf 882793492458504200) (lf 1728707) (lf 1728707)) (node (lf 16577781943) (lf 8191147084731138834454) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 119852807651339) (lf 15944730714125) (lf 15944730714125)) (node (lf 32439015923739) (lf 1144034160575987764) (lf 32439015923739) (lf 32439015923739)) (node (lf 999919527894007962) (lf 972885277557686280) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178773) (lf 8560181047596826542106) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204363) (lf 3547567) (lf 8191246171619522560036) (lf 1204363)) (node (lf 2886000675) (lf 139646433034251) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 9371981922920320254016) (lf 4765294659) (lf 4765294659)) (node (lf 195720049623076) (lf 828755799320117260) (lf 195720049623076) (lf 195720049623076))) (node (node (lf 647199) (lf 3391859) (lf 7453340383171314171946) (lf 647199)) (node (lf 26941055131685) (lf 9371765730346996776988) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698504387) (lf 909804095508938760) (lf 14698504387) (lf 14698504387)) (node (lf 17114718383) (lf 7305766418486741418004) (lf 17114718383) (lf 17114718383))) (node (node (lf 47832446984211) (lf 1116978478555529244) (lf 8191291221909447508030) (lf 47832446984211)) (node (lf 12550856883) (lf 1116987273641639980) (lf 12550856883) (lf 12550856883)) (node (lf 120960776175764) (lf 972867685371379720) (lf 120960776175764) (lf 120960776175764)) (node (lf 1007707) (lf 8560199059796312801302) (lf 1007707) (lf 1007707))) (node (node (lf 121506572230797) (lf 100064618528822) (lf 121506572230797) (lf 121506572230797)) (node (lf 846779546229620890) (lf 8043645207327418089526) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690034767) (lf 999913472794427400) (lf 53332690034767) (lf 53332690034767)) (node (lf 3375389) (lf 6494001599448057430048) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 7674611237864660615206) (lf 4630683653)) (node (lf 3557138469) (lf 1008926172627337306) (lf 3557138469) (lf 3557138469)) (node (lf 4899512387) (lf 1144050653250650184) (lf 4899512387) (lf 4899512387)) (node (lf 135805324288199) (lf 7674737324360576057356) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695919) (lf 3391869) (lf 7674728336952530599984) (lf 1695919)) (node (lf 103915728511117) (lf 981870486714236956) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302214727) (lf 999880487445102600) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 6051225692985136201750) (lf 974947) (lf 974947))) (node (node (lf 14564139157) (lf 94562832187403) (lf 8560226107782356140102) (lf 14564139157)) (node (lf 65424633159703) (lf 1008906378532012084) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769431) (lf 855777391849848840) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204243271902) (lf 6493992588950267789338) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 4228128799) (lf 864793392365174842) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956079) (lf 9150566945342316298294) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202699612367) (lf 7010429357724455305228) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260711) (lf 7969849211738563002400) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205138888510980100) (lf 3440987) (lf 1044936279760633894) (lf 9740205138888510980100)) (node (lf 1035923583015338118) (lf 1144037459983581280) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113263053914246) (lf 9150621011627589025888) (lf 113263053914246) (lf 113263053914246)) (node (lf 860263) (lf 7010456383720266088468) (lf 860263) (lf 860263))) (node (node (lf 11879587985) (lf 102263641554955) (lf 909831590682116158) (lf 11879587985)) (node (lf 7449468967) (lf 864785690750517292) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 720660604922314760) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 7453223278585886048278) (lf 2023543) (lf 2023543))) (node (node (lf 102815008792731) (lf 1144008872681259052) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015642742935) (lf 1116998268757737524) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961242) (lf 107764488110088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178761) (lf 7674611231267590848538) (lf 3178761) (lf 3178761))) (node (node (lf 12819095703) (lf 1116994971229945914) (lf 12819095703) (lf 12819095703)) (node (lf 140200551866543) (lf 1035930175722291258) (lf 140200551866543) (lf 140200551866543)) (node (lf 12986944728738600517712) (lf 6272586616372495335436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522861) (lf 7010510435711887654948) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286739) (lf 3162431) (lf 891813892295540772) (lf 286739)) (node (lf 15100813469) (lf 1144019866924613643) (lf 15100813469) (lf 15100813469)) (node (lf 106115691389089) (lf 981890277923536960) (lf 106115691389089) (lf 106115691389089)) (node (lf 811043) (lf 6125057699778824273932) (lf 811043) (lf 811043))) (node (node (lf 702640716170477700) (lf 3359079) (lf 8781559997477323096102) (lf 702640716170477700)) (node (lf 90067113590792198824411146) (lf 1008892084880834588) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259970569) (lf 936856482887630916) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438291535) (lf 7305658332095684329492) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7748434236364146507923) (lf 864776894657298443) (lf 7305793463174249873470) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 864785692227010604) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564352197) (lf 972865486348091400) (lf 14564352197) (lf 14564352197)) (node (lf 206716307161192) (lf 999900282413105174) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10477894764999764770828) (lf 126453166161972) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11585104749883086422042) (lf 1117019159478976564) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869853) (lf 909835981346619400) (lf 6241869853) (lf 6241869853)) (node (lf 3162391) (lf 8781559990880253329434) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3260743) (lf 8560199067492894195748) (lf 1597587)) (node (lf 6644129827) (lf 123154362794070) (lf 6644129827) (lf 6644129827)) (node (lf 6644359235) (lf 126450683002952) (lf 6644359235) (lf 6644359235)) (node (lf 57731273252903) (lf 8191120057635816423436) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187975) (lf 3539315) (lf 7969903260431649685546) (lf 1187975)) (node (lf 11068262641749675245580) (lf 9371783744745506291740) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5033730061) (lf 1044912086343319560) (lf 5033730061) (lf 5033730061)) (node (lf 17114718415) (lf 8560172037099036901396) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256777044239291965446) (lf 1144000075715018763) (lf 8781650082664010203198) (lf 10256777044239291965446)) (node (lf 12550824083) (lf 9150566939844758159404) (lf 12550824083) (lf 12550824083)) (node (lf 65427317923927) (lf 765703198936973320) (lf 65427317923927) (lf 65427317923927)) (node (lf 1810621) (lf 8560262110191096102934) (lf 1810621) (lf 1810621))) (node (node (lf 121506840682637) (lf 981884783653765174) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685107357) (lf 100061330079798) (lf 12685107357) (lf 12685107357)) (node (lf 52232909938767) (lf 1044953867785797640) (lf 52232909938767) (lf 52232909938767)) (node (lf 3490077) (lf 7674593220167616217120) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074183301) (lf 3178833) (lf 7305703377987562766374) (lf 11074183301)) (node (lf 94569074278532) (lf 1117012562409111563) (lf 94569074278532) (lf 94569074278532)) (node (lf 43435608825923) (lf 1035951066443415638) (lf 43435608825923) (lf 43435608825923)) (node (lf 127008828350631) (lf 7674755338759085572108) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731789) (lf 3506557) (lf 7969885249331675054128) (lf 2214731789)) (node (lf 846773498580123788) (lf 1144000075715493916) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449731143) (lf 738672804676943880) (lf 7449731143) (lf 7449731143)) (node (lf 1007699) (lf 7010456384819777716246) (lf 1007699) (lf 1007699))) (node (node (lf 972878685320429716) (lf 981879286095626284) (lf 8781650087062056714310) (lf 972878685320429716)) (node (lf 11437512780695877238806) (lf 864793387331960884) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1549304248956297302) (lf 936842186350477320) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3162371) (lf 6272640667264605274138) (lf 3162371) (lf 3162371))) (node (node (lf 6375596059) (lf 102263910105146) (lf 6375596059) (lf 6375596059)) (node (lf 96111964126363120197550110) (lf 9371954895824997842998) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1144037465621479582) (lf 7674512144379207122956) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3457321) (lf 7674728328156437577760) (lf 3457321) (lf 3457321)))) (node (node (node (lf 352267) (lf 3244383) (lf 7969849215037097885734) (lf 352267)) (node (lf 3288653861) (lf 1144040757645852683) (lf 3288653861) (lf 3288653861)) (node (lf 1035941177349128326) (lf 81372115009544) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032777) (lf 7674539170375017906196) (lf 8121032777) (lf 8121032777))) (node (node (lf 1204243) (lf 123154362793995) (lf 891820490707484740) (lf 1204243)) (node (lf 12819243183) (lf 1008900880973856812) (lf 12819243183) (lf 12819243183)) (node (lf 6510223433) (lf 855768595756695560) (lf 6510223433) (lf 6510223433)) (node (lf 8121147447) (lf 828753600967917590) (lf 8121147447) (lf 8121147447))) (node (node (lf 120409073885339) (lf 102258474123275) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651925158) (lf 123151745351732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350219) (lf 118759604551688) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326217) (lf 855785094605422618) (lf 3326217) (lf 3326217))) (node (node (lf 1318945) (lf 1144016568389681163) (lf 1318945) (lf 1318945)) (node (lf 7084410014100092207262) (lf 1035930175722405946) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12986944727638820388896) (lf 7231817308207136849932) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3391797) (lf 7969741127546529169444) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3309887) (lf 999900283352629284) (lf 1138821)) (node (lf 12953329809) (lf 119856096297032) (lf 12953329809) (lf 12953329809)) (node (lf 106115557105825) (lf 1144019866924793920) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007331) (lf 7305649320498383061004) (lf 15504007331) (lf 15504007331))) (node (node (lf 139275) (lf 3162479) (lf 8191327237512327004198) (lf 139275)) (node (lf 102816082665643) (lf 6863008536317934354460) (lf 102816082665643) (lf 102816082665643)) (node (lf 57730333745161) (lf 720652908340805640) (lf 57730333745161) (lf 57730333745161)) (node (lf 13503584176538181550126) (lf 8191102047635353419796) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10537312403) (lf 85767678558219) (lf 7969885257028256448574) (lf 10537312403)) (node (lf 864788446912544912) (lf 94563771940908) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832836805) (lf 765702099425329160) (lf 14832836805) (lf 14832836805)) (node (lf 136905775456441) (lf 7969849206241004863510) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10478164982626875768844) (lf 139647037456436) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 103916399583387) (lf 837769591081353270) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305051) (lf 1044943972181000200) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 6272631663363885400096) (lf 3293463) (lf 3293463)))) (node (node (node (lf 872488965) (lf 3408201) (lf 8560226089090658467876) (lf 872488965)) (node (lf 15235063971) (lf 126450683002891) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 1035947767908483144) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798886) (lf 7453277316283856453644) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1302667) (lf 3424633) (lf 891813893100847152) (lf 1302667)) (node (lf 97318390292645) (lf 9150449837458353291292) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495245659191197708) (lf 747678904554258440) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 16040730801) (lf 8560181044298291658772) (lf 16040730801) (lf 16040730801))) (node (node (lf 10805764245) (lf 819749699241558060) (lf 8560181070686570725444) (lf 10805764245)) (node (lf 169328347856916) (lf 9150620983040286703660) (lf 169328347856916) (lf 169328347856916)) (node (lf 47834326425623) (lf 882796790993436680) (lf 47834326425623) (lf 47834326425623)) (node (lf 14093884496544902529118) (lf 7010483408616565243930) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8117288054694580748428) (lf 1035927978913873974) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 864795044787617948) (lf 1116992771199664182) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 105785658228184424664121374) (lf 5534689831825006821388) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211553) (lf 7305703374689027883040) (lf 3211553) (lf 3211553)))) (node (node (node (lf 73735) (lf 3342673) (lf 8560081975002093977638) (lf 73735)) (node (lf 94569074278532) (lf 1144034161448697946) (lf 94569074278532) (lf 94569074278532)) (node (lf 47834057990211) (lf 1144040757645852758) (lf 47834057990211) (lf 47834057990211)) (node (lf 9076870068535266394278) (lf 8560289126291302236172) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473609) (lf 3408255) (lf 7969903263730184568880) (lf 3288473609)) (node (lf 3288719403) (lf 9371927859933582409756) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 855766396733407240) (lf 14966989007) (lf 14966989007)) (node (lf 13651140118577370775602) (lf 828750302432985110) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1269787) (lf 1035922481355735084) (lf 8560289168072744091736) (lf 1269787)) (node (lf 105015777091751) (lf 1035930175722176564) (lf 105015777091751) (lf 105015777091751)) (node (lf 2040025) (lf 882802288551657480) (lf 2040025) (lf 2040025)) (node (lf 3227907) (lf 7305658335394219212826) (lf 3227907) (lf 3227907))) (node (node (lf 86441664369572614550798358) (lf 981886982408585274) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 140200686117051) (lf 864793387868880954) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843297) (lf 8781316788803793485836) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 7674755349754201849888) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1400971) (lf 3408225) (lf 7453367402570055188518) (lf 1400971)) (node (lf 7046832167) (lf 1144050654123114616) (lf 7046832167) (lf 7046832167)) (node (lf 40136939708425) (lf 747674512212148236) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016103) (lf 6272613642368306118676) (lf 16712016103) (lf 16712016103))) (node (node (lf 5570207763) (lf 774704900767711243) (lf 936857586492899398) (lf 5570207763)) (node (lf 16040452267) (lf 7084369473998944649260) (lf 16040452267) (lf 16040452267)) (node (lf 15101206735) (lf 936833390257324040) (lf 15101206735) (lf 15101206735)) (node (lf 7986798679) (lf 7674593214670058078230) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043492070650799079562) (lf 105562444922932) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653868811560468630) (lf 119852807929908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066955) (lf 891817184522125320) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260685) (lf 7453340374375221149722) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293649) (lf 105562176667712) (lf 53330676293649) (lf 53330676293649)) (node (lf 9371810785588483047582) (lf 9150566947541339553850) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123710025179297) (lf 7969687071156861091852) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522869) (lf 7010528450110397169700) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 8560145024297365651492) (lf 1138823)) (node (lf 8265006124671624773776) (lf 126450682888203) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 869299194305052832) (lf 8486511185782886891584) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 195720049868868) (lf 7305658327697637818380) (lf 195720049868868) (lf 195720049868868))) (node (node (lf 90119) (lf 3309935) (lf 828759099868315690) (lf 90119)) (node (lf 12550791339) (lf 8043600157037493141532) (lf 12550791339) (lf 12550791339)) (node (lf 6107553867) (lf 792710503452475400) (lf 6107553867) (lf 6107553867)) (node (lf 1958095) (lf 7453277320681902964756) (lf 1958095) (lf 1958095))) (node (node (lf 1286293) (lf 1008892087498440732) (lf 7969903271426765963326) (lf 1286293)) (node (lf 3557187619) (lf 1116987273641525292) (lf 3557187619) (lf 3557187619)) (node (lf 120960776290500) (lf 882795691481792520) (lf 120960776290500) (lf 120960776290500)) (node (lf 136905708339384) (lf 7674737329858134196246) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 121506840682651) (lf 837769590141796363) (lf 121506840682651) (lf 121506840682651)) (node (lf 102816351084699) (lf 9150422830154240180278) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101304989) (lf 999910174259494920) (lf 15101304989) (lf 15101304989)) (node (lf 3244315) (lf 7453223284083444187168) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 6494019617145101828134) (lf 1409392645)) (node (lf 12013887651) (lf 139647037456470) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 1117015860944044104) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643239) (lf 8191210129628363997196) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1433735) (lf 3539321) (lf 1044936280431722544) (lf 1433735)) (node (lf 95119232770189) (lf 1008892084880998428) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 891794094777597960) (lf 5436465227) (lf 5436465227)) (node (lf 15973613744) (lf 8560226080294565445652) (lf 15973613744) (lf 15973613744))) (node (node (lf 14563942551) (lf 837764098019508268) (lf 8191327254005001420868) (lf 14563942551)) (node (lf 34638307680279) (lf 864791188308672564) (lf 34638307680279) (lf 34638307680279)) (node (lf 103367511432038939215151174) (lf 972868784883023880) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310388959) (lf 7674566195271317061658) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8117414157133615890572) (lf 1116992771199516683) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 69823350956091) (lf 1035927976699150390) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202833862875) (lf 6124985642184786214924) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326241) (lf 909828290536620064) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1237127) (lf 3178841) (lf 909828290939273254) (lf 1237127)) (node (lf 6912663591) (lf 1117015861950873696) (lf 6912663591) (lf 6912663591)) (node (lf 98530627489893313900199942) (lf 9371954915616207143002) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 8191029990041315360788) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436219409) (lf 3539327) (lf 8191291214212866113584) (lf 5436219409)) (node (lf 3154468903) (lf 9371981903129110954012) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 936831191234035720) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 6125057705276382412822) (lf 1859795) (lf 1859795))) (node (node (lf 85231410240267290920763402) (lf 1116987273641295883) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802102669479) (lf 105558888153140) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909905995) (lf 972874282441244680) (lf 52232909905995) (lf 52232909905995)) (node (lf 3350935) (lf 828755800259641370) (lf 3350935) (lf 3350935))) (node (node (lf 14966595743) (lf 1008908580441292858) (lf 14966595743) (lf 14966595743)) (node (lf 140200686117023) (lf 9150449853951027707962) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690018337) (lf 7453160222693544607756) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375405) (lf 8191327234213792120864) (lf 3375405) (lf 3375405)))) (node (node (node (lf 3020038157) (lf 3514795) (lf 7674737338654227218470) (lf 3020038157)) (node (lf 7046733833) (lf 8486276978811053899804) (lf 7046733833) (lf 7046733833)) (node (lf 57730333745223) (lf 747685507328426016) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040681643) (lf 7453205263087864905748) (lf 16040681643) (lf 16040681643))) (node (node (lf 10403094675) (lf 85765396856843) (lf 1071965575314260038) (lf 10403094675)) (node (lf 1450033) (lf 8264961094718503436332) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 747685501624123400) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 7453250300183650320406) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 9060401204) (lf 1286173) (lf 1286173)) (node (lf 16711688377) (lf 139646433148980) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253867210) (lf 999903577189629960) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244303) (lf 7453376403172240179226) (lf 3244303) (lf 3244303))) (node (node (lf 10625756967207516225552) (lf 1008911876090232843) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 175926223028272) (lf 9371981919621785370682) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709622460577) (lf 6125039685380314759180) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473719) (lf 7231916400593078714404) (lf 3473719) (lf 3473719)))))))
set_option maxRecDepth 524288 in
private def p40154 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12fc02b842b261d4c4602b930f88fa1182986c5ff09f54c2e1629218a613001c03347858f0a02aa983c05702594c1619e8264a33717848cd53038ef602aa979d2f30155229e46488a70dad4c062eb84f4a5ff22c43c992d2a5fb0c4420f52fb870a0f3a97cc5d709f54bde02b803d091e019a97ac5e109e94bce3c08815913a20523acc0ab0eb207fa978c2a5062d4bbe07c81cb00de0e141a1815f25a64bb6934879ea4b3004c05592590ea54bae43987daa5d3073403692e89067206c41952e9879e057c973c81710e61e8a93cd27901554b9602592e3857e4b86119824ea5bf1df4055525b870a02ac92d815ea33702ac27a919b0ef54b7617886baa5b700e402b80d50302019c3c48112a5b3038c18b52d78462499296ac057019a0214033928f0ee94b4e07c812a851f0e1414752d18b1613fc2d28566a48b018492252cf85de0fd2966c06f051d481e18284048f9b481c3e652cb877e0ffa964c8d7100b232440252c7a4d21ee2962c89d0fb14b0e0f182f907e9119e03184d50862119a960c7db10e61de295fc0e3058a0c5a95ec07301c60b1493e52bb916e208295cc2ed04c94ade38792b58e5a22d446488c68f9f228c3e7524585da4912959d1d70bd14ac6374870ea55f235c432c8c910c94ab6377870f069609dc1ff5215a4d21f5a401d215100522de45c88b6a5571e0c05552a9863a0cda953c3ff2437486c401473b8de616ac39d52a5863a0cd2951c1e307f14a863319182a53f0c8c1e6838aa493038492448d391aa234c91647898f12230c3b4529d89b2032294dc4e50ba14a2618e9288a5330a4494bc0ab24b21f523e9c8c10fa54a56113863304c14a4e45887c4a5231ee4947c8b10ed54a360c081f8a5170164055926702614a2619a920307154a1e46a8802a50b03141fc5283866a48ac387528180e602423b9c8c30ee5461e36b872d230e229293fc7650e75493636b924d110549f6025808ca4f7230c3ea52798ef623043b8475f906602ac3af8784a4ef1dfc0555275916220b2939c42b0a721192938c0f90eb549be03c926d89a60322935d26701551d6e3ad80aaa4d322c43c952678f2622c43bf475b8eb61e023f5c0ab0f060c243aec75d0fd5492603981a924911e3e460878e8ea301643a8524b8156492c3b3526585f201841ab8264a4c722743d0475b8eb61e54095526180e6023a92fc1cb02551f0646087c0a4bb230c3ce4829918220a292dc79d24b3230c3be525788220fd292ac7b503f51d6692587b482f301d40bc475581620c5a3a8c0f901561dec3be877f0ea21d543ac87b50f3a1e4c0fd81610b4a04b23e3c795113a1f1a929c78f11821d9a928c7b7249f230c3c4524d91aa22923e4c75d0f9109663e480ab0eba1e0a128c251003609620bec075020a05f2925c8c10ef54926024808ca48f018417c924584620992921c6ed165149068bd870ca47f018c218846aa47b0074018824ea4771ce43b2c8d30eca2316462872ca47301d40be517d89c217521f9c6e922f90fc61f980c307e1200635187488ec71d8c4005203a406200a91bc23b047a1b9291ac6fd2467155c918c37f0e4148be2c891fea45b1ba4904522b916a1fbe46487ee8ec322dc3b0882107fd48a617f83fea44f03a410f52258dee115429f52238e020df43905221818e174a907c72d0bd6483c463521f8e020dec390521da36200ca90dc765103948660258252a42f1bd439d52158eca2074200521388020d34908c81d0ff323543fc520f919221da906c1f50801482e105811f03714826392873a8fe31fc420092078ec22082902c8d3240723543f65201866e46ce39691b30fe147fe27785e6a3fb0c6c8fdc25f069522a645486d6a3f3218c46a87a6a3ef1bf43a451f590d621fc40551f391aa218a8f8c6770e3947be0738316a3db1d843fe834ca3d7159c8f4c6d710ce22e4454485991aa21628f3c7ab23cb22e43f851e3883e478618a830d0191477e1d98730a3bb0bd415151db8e1a47662f391d7916e22e443c51d58dea0f141a551d3846a08cc1d351d184660af415151cf87ae0e8a8ccc439233147368e68da508f6364a8e6d1c31b5211fc6c851cb875a0e9a8e4c0b1016a17328e3c4e103d21732407c8c1101d47161d88730a387124423c8d96a383018c23351bf905e46f644e879488d311a48ddc63d0c8e1b928dcc0bb018200ca8dbc627236b1cb444391b39172232a8d8c235046e1b928d7c06309b6119a8d6c6fd0b9546ae27280c8a353135c8d34e5f9d82397c2998eb4a34f077c2e651a58b5217aa8d1c0af017a087a8d0c6fd0e41467e061821ea33b20a48cdc8c1109d466603c84db0951465e2fe8730a32b17c4398519180f210cc8c8519389aa173e031843108d1172e2e780c50b95464626984a8a31f1354233518d8e5a0ffc46388c9103d462e1da8730a3131cb4431918791aa23128c2c2390545460e3878621116a22164648884a3031cb43f288a3119945fe2c58566a2fb1c3c39c917b916645e646a88d2a2ef1b6c8bac37d22e715643905171821a05da8b7c6ef0e2145b62838509006545ae394832307760e22897d12f223218cc838516984720bcc13651678b161c9c2d284ff0ac945962a284ef22b9458e8b185470a92301a8b1cc030a9630428b0d161175e152c5de51618a8e15245d9515f84be0a0a8aec4550931) (ReplayFast.packedGroup 6 0x21fc0eb487d90fe21f2435c87f10d5217643f885c909b21fc426483b90fe20ea3d7c87f0f5d224e45188929097228c4254839914620e2444c8a311111d5e46a8756911f2354447481b9036228243ac81b10e9215e40d885690e721cc44f4871913a21c2430c89d10c11eee44e87ba8ea7230c3a9472d91a21cb2463c8cf0e5922be463872c915b233439648ab91961cb236bc8af0dad229645686d68f6722ac36b4757914a1b5a0ebc7b303ad004e3ab80128ea71d4c009474f8e9e004a97dc385039a0b841e7525f81f2016492f520b8b42482a963c1c3258d4bce26a932aa573018495c52d18e4e4b4239dc7250e75477603b91dca3a301dc8e8518f80c6463a254c07909510256039809484cb0184132426d80c209b2134c06104d1099e030826684d7018413542a380ee0a8a8c2c077230904d602f8134811b01cc046409380e6024a8b8c07522e105de03a817682eb01d40ba417b80ea05ea235c06308d511b6031846ca3e31bfc8f851af887246ba8b4c06122d14b4e17e929c815702ac9ac4813827a439a3eac2db1a161f5465347db9982061c65347a380de388474882a901e6061c14992c502bd02ae05588131eda4144850806d039a0e141728227052a1f6c43987a3217204f47dc92c702723a7a963c06d01e606040af4813902649f69b09044a353186401947e591461f92409c0ab102649f48d4921984ea33d28d4d219235204e49a4527d85b634ec7ac8fad01ae07341c283fd1d523a4409c905ea4330b6c11380f30f3a060413a8d0aa35309d46604ea9830238263c981f8902702ac409813d268d2e561d882ca90c7038403993290f39204e05581b7827a417a0dac1b70e5e06d23eac0d10552060c3d047c58f8a060c0c08dcc8f8b38240c38e7e8f4301bc1c282950fb621cc3bc879d000602123cec06f039a0e145ca815e8f2701bc3dd87b7113a230c3ec879d262d1df60e6876b258e07e23b5c1cd00b60d0c96944598bf246a2055c0ab26b1023e03980e1011d0d16218844a812301cc1528090867f050c75440ab88b21f1482890451a763d6477a82db00de0e1402b80d7039a03e43ca8345067e1e840b2815f0ab6163c0558fad07fa0604748876b21161df43ea88c30f6e20440ff83d10bae1ccc2e5477d809201bc16d82950526088411282a5049e3faa3b5c0f900de32242b08813052a08bc8c340ab8b1e05fc2ad80d700ae01bc16d8c8900f607bc07092190fae1f5445888c30ed61e4c3be927d0156422c25e812d09fe469c2b285f70bf2218c844908711aa124c3d380670072065a93ec0d700ae0b6c409521980de01cc14a8293044a0a9493e8fea90271f5c3ea88b111861e4c3be935d02591e861c2806f05b61e8444e87d9052a0a4c1108225054a48647f54795839a015c1c2806f05b64b4c3ca8793113a22c43ec881305260c1497d45af8b5e4a2c09885b30f2e205c1e945af8b6216bc97983d28f8b4d2c3e24af780da05fc0d4815f01e639723e2d34f05ca016c03681cd0f8a0e1411382950fae1f543ed88b1118621cc3c9877d10221e8c97d83d315ee4bfc9698f02a5ff156c39981cd00da0b9402d8275060e0ff49ad4af7839a01b40b2934d01f23c0a3e2d361214111669ac8459268a4d2c82890451a763d6471082db00de0e1406b803705520a4c3ed88730ef202140c181871f5a050c7484459a6a24d6457b806d039a116482890451a763bd471082db070a015c154829325fe1f5a22cc1cd00da016c17293631ab642847818e37070a089c07c80cd006e0a543eb87d51162230c3ab87c50efa004c13080ab084a116431484bd219611be031846ea6c70b9402d81cd00da156c9b08385044e0a543ea88c30efa204497d83d304ea0c1c1fe873326b733740558d0b26b612f46cf81df0ba94d8613a8d4ca6bf49a4409535d8b5e02aa9adc2e50b6616c498c5359a0da43049abc2751af12bde57b93519eb24d3e67a82751ed92bde9a8806d039a4d3c0e6806d05ca2bdc8508f03070a089c07c8165172b4b1414a4af785ca2bdc1fd827517294b9e2fb81df0ba52e560e6806d1a9a33741c292fb01f24b9c0b24af7a69a09d46a68ca7070a0aa45ca8af726ab0eb41d2534d85ca07340368275060a353466e838501f24d329a9c69d0e994d469a88f5906863b429a8c06d039a4d2c9a7d051208a3bd471082db070a03e4154934d82ca0a4c962d2c50f414d2e1a18f0304ea337240bc873102d4d2685c934784ea35aa9a2d05f06863c32422c81b10891e6e460879a84b30964130534381e204aa9a0c07503ca4c1299fc0ff00654cf60ed80c8a67702c405a85d4a52f4a5c14a533989ae1afa3c0c78101554bbe02d92eea66f03ac26a80c8a60b03ac554c4d701912a5e54b83c515511e3644e878c8eff015c05580570efe22c43c9930502554cd61fe81f8a66701bc945533190521d9a997c05700e21d7c987532da4ba20aa995c0610c9611b2994c17f011d4c9e96381fea64b10ac251532381d64c7a990c84f09e920fe461883ea63f01dc17580c8a63b0c4c064526780a6112a2ddc7350b7520b6055926702591dee055877b0efe23044588767105a019c003845ea33b467427a531b80c20bb40645319839a01b498c530980ae4c2298cc0f906864a2a98bc295001e057a3c1c0ab0f064c56439889f0d2d4c4e94787d6a61f)) (q (ReplayFast.packedGroup 6 0x1a229a4c1c305ae0604079936307061de616b806f0ef20a4415293488ef31f5c3bc9269067a0d640958cdca6ef10c48e05375867a0e029b9c81b0d294a36018844aa4ff4db4113805b05ae01bc03980ab04de09d46918cf51b36012c04781c301be08bc93f887f255636743da92eb028e0a44660830525194dc608a936f825a1e3c3c3536d83623d629b5c5390261495643f9254a4ff01cc037822f0bca4aac43f92eb0f6a0a440fd82a524fd08be25e84c3098213146cf8d8f1b4607ac031822ea6b7169c9ad5357825a4bb40b045a783861f6493d92630f764b7c0b081fb097a156c2d385d71b3e07ac2e647798fb249ec3dd92df03f2130c2628778a697130c6d187451b3d1fa69ab83ee8ef3367c6d183fb0e8a0fc2047c1b104ea023c6858275044e1fa416b936b05224bac3bc934b01a2329a9b5c2a9194d023e13a8d0b04ea09bc0478d22a6d3008c127536787060fba9b2c62908dd4d8e0af92c505294d760259260a6b7024414853598eae1fb29abc2fd0e8d4d462138460a69f1a546d1534d89aa11ba9a5cca70fb6330401f8084a693093c11b8688a687012c07082c9035a023297ac74505fa0fda646d1b50c4922960709280845f0bf406441b1815632347d68d3b20be036c64482d7077206c471092f50552060c01b8139010a3bd43b8822f269106c669d8281211a09ec7f580db05ae012c45282a5060a4d0c7488095036206cc398534383860604079803903f24ca697487b8914b417c7f583b92652229474881391dea4d0c9a4c14721114d0e0e18c89045e1ed40fd85d70bca177c843908b01ca4cde26b84faa65f039427d48a59fd64ca4997485d90ba2292995c0f326554cbe079804b265e1f4c148822104a94cbe01c932b8f0e0452994c04b20be015c0e18c8900de0ee40bf81811d2204e477a80f9028e422411787672652001401e829120ee1f5c93d926925be095446084bd006208d4299907d0a2a11a2994d32900ce124c843422f8f1e08bc92f532980964c960729260a63302140028290a62f03e40e187750ee21ddc934879b0f7604ac0af81f9067a0e0c1fd83eea5eb036c71082a903063a44079803f25e914ae8f985a70ac908be07c878f0fa6230414982910df614ac1c3822f06961d8c36b531181ca4a02983c4930a364222981c4ed03f50106020822525ff02149608290991b323471082a901a234ec01b905f027a050c77a8e9101f2061c97ac0850eea4ba63c58114a5b70cf41ac925f1de94b5605c83eea53f1cb44128400a18310dc21a86e4991b34ec13d8feb011f023c3d0c1ad036f06bc398408f8096023a0d4c7f90fd902ae055833d036e016c0d487a121823db48508c8d1c6e0b841c281cd00da089c14a87d70fb249ec9499263102a09841e986f1253e3ee40c180cf02c64b7c2d9868f0e6e235c2c68896a53f430411387d51d3e1fa60a193488fab061c1ba47a1836e1e849b047a3918e21f42f347a18f4206dc16c81a9044e1e8c93d87e90faa3ddc79e8df307fa033c15483088fab06dc11381a904ea1e843ea93588f470a443d182a91be51e860db87a126c14a5607484faa513213446347a1836e06a4055833d2432089c16c87a30fb2205413a8d7904ea089c97d8305060e329c9a487a110c7050c3ed47a3852a0a441c282a91c7906a60db80ab067a1e8c8608f6d21420b841c28227052a1f5c3ec926924c642e40d48fb9258e3a7c92f81391e0506a66ad90a1044e43041708f6d04e2400c02581a91d3e03cc43147a3836e1e8c9b0527f82fe02320d4c0490352023a3d1c1b701561e8c9ab822705b20cf413a8d0b19ea0ff41c292fb052a49ec40847a3a6ae089c16c826f04ea348c67a804b011e06a443180f319810dd6079879c86db0db436e8374836f02ac19e8f5920da4114828838505c207340db8e210f460aa414987d9102a4bec1fe8fad1d53050c82f41b79eb241b40e6904505c20e1482880ab067a34ec06b81b71f5a0ff41e78ea910223a4493d8049052a0a4c00782a525d21e560bf8094836f3d643ca81b71de91dfe030877e8b5f07542d74ea983863aa23a8c1cf0ea11e8617087a0a4e71c9493f446980c611a290bc4c7265d1e76170879c851f01bc14751cd89864bd28e1c071264916ee26885baa2ff0b9498c48d580ba4a52468c4c924e5233e07992da919b01ac96a43f38e4a0fca465c661239923260e293429187018c99b48c1838a4c1a45cc4c1262122c63949288915f1ca494f48a9809e093a451c725242d228624991c280cf015c033456d8e4e15b22b4c7270ad11596393856482bf01b40af429180de0a420b0c06d02c10596036816488c30174230408580d6021222fc05d08bd119602e846488c70174231416380da058a130c05b04c104c602c8130825b0164096412f80b204ba095c05902550a560378294894701c425147378e4a1cda1c4c729071115ae393856a8acf1c9c2b3489f8e4e45fa1c7c729071d0e36394838c87171ca41c547398e4a1ce239ec7250e790a4e0378292913b22e4454485b9172216a3fec8b90ff9221e45c8886912f232445748479192211a3f0c8c90fc11ea646487a8802722c4009478b91621e2a43fc8c126051d3e460874e907b230444b4827918220f2412c82710492036413880c8fef209c3fb47e7904e1f9a3e8c8270fa11ec641387b083af) (q (ReplayFast.packedGroup 6 0x214145815f01f204dc77a5197811e41140028e21243206aa748cf591a76382406680371d2203cc90c80a505c6423c8cb908d80ce1ad435b908d092a421a90ccf59243234ea96dc60d0c49486670480cd03ba104407382ef006e0c5c15280850eea1dc493487d305260e0c1f792db20bd465e3b387690f361dcc0af828b01093aa63b4877325e20212704c183030e3eb47548e9090230b8c93b41ab9a76001471080cd006e41147ac808f20da0b841c281cd10224e143c987710ece021403382a5232e3a4490c9087035603ac7d68e0903f60fec2eb83170363031c27d41ab9a76411483682e1000a38840668811006e3d649c2876700ce1dc404282a5232e3a4490c9087039a015c036808f01ce06c40d59089018e12f418b8781102a4c2a844c0e721114866244930720ed06c604780e71eb241140028e211a7600dc836881105c203349c287710ece019c04282a5232e3a440e6838500ae01b40d88317082e4c2c1d28815121224343c08205097a03228cbd385265520467ac906d039a41141c282e11a76001471080cd006e015c036808f02fe060c0c38fad1d22039c9a3806724323fac0d88811062e0a94161829324f64b7c25e84e9210e42268cb84fa90233d64710808f03063eb420c905e8363039c83681cd070a0b8402b80c305e2423c0d8930b043e050c0a2813721124d1424983d3210e1cd42fc908a836341b40e6838505c201b4408881524ba49ec3c082950362003c2ad8164a433033402b822504fe0a54846927b25be13a490c534783063eb407381871d2241b40e6838505c2033402b806d0ece1e6c3e9880f10fe0a54149800f054a05942ad81b1062e4c2e1fd841925f604dc9a241b1897a0bc484784c509a2421c84585f9234d001669d8f5900da411404780e303623eb40e180d5000a4c2c9b08feaa6170bbc02b822504fe417c846840d268e0c5a002d38b208a3d6483680051eb241140d88fad20da0b849c58d3b01aa0e140e1879303f64e143b3808f01c601b498580671d2201249c690d91fd54e3602b822504fe0a54846927b25be13b490c41b18f4206c2985c0f326161e729c5c08f01c634ec02b8f5900da41140bf92bd1fd6089413f908d03623eb40e180d503023a44024808d268f0a9435a86b9211e421c17184c5253106c669d808f257a3fac13f908d20be411411280e300e63d6403684190d72421c06c934720da0bbc09e83171dea1ad41528149039603e4847908905c606c49a4c01524c14d1e95e8feb044a0b841c282950fae4a3c95e8feb0076019c9a4908709264d1a9c4c4c510fd4e1e0f583ee800b000c002879ca70b0e14170879b0fa64d6c0078294a6f70124930536d81c64d8602590d8a6170884112930b1fd54d6e1c281cd02bd4d269a486b921194d2624b93478292422297fc3f725a70c9c1d352198d72421a8d5c3b505a1436e17781eb2609436616292809d3f07ac74f41b180b20a443eb927b24d24b7c09684bd0a6206c406450d78c261a22704c1c31c1142e6213845ea1431a7c06441b183d6422a047c08f036242e2828c0fd0269400e0f3805f25a53ee63b987b69edb13842374e9f85fa46aa71bc4e108d9356e9278114836306c40479346815710c4048c4e12381023e0558091011e41447b690a11c6e0b7c1138e9f1f72060c06780412006356c86ac1b721970a941284f038f360582020c2ab00813a7e8508f6d1c6e356c78181431d3d3c0e16f8227030e06dc15280f3006e0334207806d00b609e486c813d02923c0c86b81cb25d2432c9b1927721aa0e0c25e80e909f6083c1db9196a197124c9a441b7806e033497f408f812202ac0d8808f243209d40db50c5863a0e2222bc8ad109612e20dbc1b71a990e1e19e83ee836f089c16c81b708ae016c16c8227070d06de0db8ca688af329c66e803f027233021c3c0f900da036c65382a90306169c14841b781b6060c15492fe811f06c490c81b1011e4d820d8cf5903624112048c0ab077201cc04890511eda42846ad805b044e0b7c03681b71f72070c06a936d21aa03941389003218a115c781805f03ce04e474f80f303024d8c1c3938310fe1d3c25e842501920bf486d84cf26b54316025803d218a112c018825488af03e406a81c300da432c03387670f1e21fc3a7812d097a109422b935aa19701b40e180f9200603541dc937b21ae051c74f818126c60e1c9c1887f0e9e10948c7844f21954e0e3c387b5022607e49c0c33526ff1fbc9bec81f07fd4dee2468481218a432c0258344a6db03540e1936ca6f317940fd536d80da0b7c113805b04e2400c025825104aa0a94018829124f64b7c25e84c126b74704865534980ce1d9c43f874f097a130426284252196436c93fc64308dd06de07082712006012c9a181b724c149f63e382608ef3135427d4091a4fa02ac03782d726da016c113877901ca09bc13a8d2319ea012c04780db24fe06cc04893490521024602580e501214d2667a813919ba03e402582c9011a05fc2d342c985921cc20d9c0e50366498293fc2d719ea33040c080f301b6348c02580e500de4d6a3cad28711891de69b6822700b602ac93f80b501960384137827504ee348c67a8d9b1a16368402581c32692330409c8cdd01f2012c16b806f26f20a4414a82a507061e543bc5379a4f64b7c26084c51b1e368c321846f087a) (ReplayFast.packedGroup 6 0x4a3c96f84bd102600dc0db806709d2061c43181831fae1ae47ed486382863a1c75c82c32111204e72886b90d6a393c2628e528a57130c43f41ab81c60bbc13881ab081a4d84808444fa6da40420d5c0e305be089c037805b04f24afc18b902f054a1ae435a8291205a14ac818404180823ddc0d581c703a23cf4768813d1ee106ae0528041011e00143e28f770356113a275cf8908fa12247bf8e911ef9113e79e82791f1a37cc01b82df044e01bc02d844f00ce1d9c3b687d310fe1eec148808303f613ac409444f9ee209c47a5844f05be089c09c8ed10686218c865829090c70b7c113806f00b61f5c93d926925264b7c0978261097a114c314846d1efd113e79e8f7104f23e346f9803705be01bc02d8e6d0312113c768886303f61ae47c485e502823e2a431c7b510fe13a440941ab9eee3dc413c8f8d1be600dc16f806f00b6050c0d580670ece21fc35c86b51f1213147c741ab9ee237cc01b8e6d0356113e16f822700de016c1a180f102561e443cb91bd0ea61f243c08425089e098425e93651efd204e35c8f888fb3104c39847c581c609c49b08f4a835704f47684041814a001404781ab01c6039c07587c51c7a3f0c0c1822705be06dc152804104a240723e2cc8905be089c037805b070a0a543eb87d924f64a3c93492630f764b7c3b587c526b6000c07980671026218c09c8fbf26064402431cedb26063c92409ce7f26063ae23e2c7c51e2a377c0c18eda835706ac0e68c89102634ea3eac49300ce11463b7885709e906ae052800504f209c416f822700b6023c43187d5203a44848738e3d03563f0c19fc18321a906ae20c833f006e01bc0798187036e0a9418b86b50d72031c891911d098a4aac93b8873251e004c3498067084a11440d547d5811e0014052827104f2218c16f822700de016c1c282950fae1f6493d928f24d2498c3dd92df0ed612f43ea8ebb1e1a3c549ad800300ce04e47df81fb09de175c27d91009e2b04e478a8e389e1b12f46ef8edb006e060c0fd80670bae13b427d8f249d771f149ad800301e6019c73f81fb09de175c27d8eb88fab001416f8227070a0a543eb92690ed6023c052827104f2218c3ea813715ef050c78647d58faa04f47d68e388fab377c3ea8e5c90c7218c16f822700de016c1c282950fae1f6493d928f24d2498c3dd92df0ed62bdc83b907d26b6000c07980671d76012486c8f9f205e07ec27686b920593aee73f8ebb03f613b435c8eb8a0fb05fc95e8f9f03024dec74350778f424af409e901095ef0e147738f27257a05fc57b935b1db6000c0fd806709da1ae47924feba4220ffa7d6c7d51d45218e9b0901c835718a42379112814b001404780a5035633d23c9c6af0e8d06ae16f8227035602c407180e701d6329c6858d9b0306070c3c98cdd1ad604e477a8cc1070603cc9b1479383860bbc16f822700de016c07c936307061e4c1f783f5067a497c8de8781098a4d2a3c9c40d1ad506ae16f82270356169e66e81b31ad514ae93d84c525bd06ce09c8ef519820e0c14a87d924c64b1c09e8d0a835735ac07c82ef05be089c037805b081a06ac653822f1a16060c0d9422f90c631ca0d5c40d01f20bbc16f822700de016c3c98d0b035606ce2d3852a835710343c98d0b00e6072c16f822700de016c0d58181054a0b1c6608291009249ec96f822f1b3606cc398479383960bbc16f822700de016c639817f1f5a1e4c96f452b8a560c5a7d6c1dd00e60bbc25e934901913c560c18fbe9deb079c177840d06b20fba754c69d0d0d38260e181cb1db5368e1fa83f7075e4b4a639c1dd08220bbc16f8227039603e49b1838307de0cf492f87910f270c5c93d852b854a0a42052c00505be089c037805b011e029407180e701d633d46bc8d0b194e32246cd838503061e4c14a81fb24f613ac96f40a5814a33d207dc2df044e016c464804501e21e44927927b0226091c14840a5800a0b7c113806f00b602946d18c891c1231cc6bc8d0b070a1e743c9829501f607ec3ec927b0b22498c96f88c50a56058a710c58b115538260c18d0a9b47089c7048d790faa4bbc6d14e0980f60b7c1138d790fb60e1414a87d724d21dac09b8cdc9b47337409b8cc0814b023c00282df044e01bc02d80a51c1232246bc8ca7070a01cc14a87d724f649a496f876b097a337402f80c903d2367c26184d11b361adc6d14e09814a001416f822700de016c6bc8ca7070a073403982950fae49ec93492df0ed612f466e805f267934ee0e681cb1e2932260e681c31f8506ae0bf808d1a1601240c08cc0814b023c1788686800b023c7ac90451a7600147108e09014a3eb40d582e3211e070c0668037191242343b387690eda1e6c3b987bb010a07ec145859102be058c46286b701f647cc84385e10ac906ae0478f59208a34ec0028e21014a3eb40e18e09019a00dc02b806d00823fac0d580eb210e3aa403387670eda21fc3dd84eb03f53aa6244847d20ee41f4748c053068906ae822808f1eb234ec0028e210356382406680a51f5a3a4417780371d523a440e18e0905de033401b805700da42348478317054a06dc042800f0ee21ddc3cd887f0f76058426884cf03f6156c845907d0bae07ac8e393171de93a46206905e814b023c7ac90451a76001471081ab1c12033401b8e91232e0294171908f211a1d9c3b4879b0ee6)))) (q (q (ReplayFast.packedGroup 6 0x278a727ce4f0b422492727c79514063a1c3d6884b00e201ac25b84ef143d1e56727879513c63b9e1eb8ed29db70c4435f47958e52393c036806f0f2a0e341dc8ed38d3a1d22768c9e31d9f263475dc31d071d3a8e95a87109d3338243d54e8780da01ac73f4e4f946e1bf453585470e0a26e4036807100d601bc7278a0322de22d43d4880510ca45ac8b389e314963a4439885890b363a1a748c3af1d22164c4924e9180da01ac1d78e87924a39fe0fa81929c9f28dc37e8a6b0a8e1c14373806d1c9e292c736d2d11c12219a727c9b91c9e278c72ec3ab1ca716643984e4f80da01bc1918e4f071d39460f7841c9c9f201c704c8b70e21377e26b84f90191368617a839d2545367603980e101911ece31b88930f65363e026926087a70e141e94d6b809e09526a6cd4d1a77072c69d4d4d9a9a3b3c0e98f7a9a9b07440e681d51da534ee0e781cd1e312aa60ef80e91551348e02c853911a246fc0984771807e01640678d0b11921e3c3b84d0b8312021267ac2db07fa0f3a660c6130d05329e16d83fd2556205c1e74c898b3e06fa639c03d08ee118457bd33100cd218e43190cf091a430a431c47709024322409c59702ee1f6e00c92608f8b01d42e185bf019200840bb479d83c204140ba476b8af245c22f9c0851f7207ea2d3c1d1068604aa274c0ff03b206640ba444f8ee649ec98c443d809a4a0220bc61b23510dd62ad85cc845f135c2e941b7858e1cc20d9c5a10e6103ee3828746814b10f421d86e4811f01bc170925a808301bc1708385252d00160478005008202946a680d5019a3ed4716827101f63fe2052c041000a023c05280cd03661f146f941b38082029406680d9000a023c0d98e4f04f21ae472841b38082029406c80d5000a023c0d9827104f20dd492482c5036e40b20d9c041014a036406a8005011e06cc1388279045e0dd69b68f9e845f0bbc2088813257e06de35c902e8367010405280d5000a089c04c809b011e06cc7e18e7f070a03cc9b1817f257a09c47cf41b3814a001411380410132026c04782710366439c7519011070a03cc95e817f26c506ce0d980f3036e4db480e41b7844e0e1414a87d724d21dac3ce817f257a04f477341b3a6da3a1a0d5c4170e6103ee3d092bc814b33d402080cb000a023c0d580a501f6329c0678d0b1ad604e41178cdc81f702946b582ef081a4afc69181431a1603746cd827306e90296113809b019602943ed8ca7019e342c63985a6814b026404d80cb198206dc0528d6b0196026c04c8097036e342c06e8d9b01e6089c9b1838305de016c20681b3257e337469180fb008a0cf41f783f1018a07ac3998d9f089e49a4009812d084a14e48e08d8e889f027404d88990d6e4d3a0dbcd6b03ba104407982ef044e04f466e8c7302fe087c0a48d9d062e0a9416382910e621f5c2f992691b3e14c409641ab836e0014020809b1ad604e40d543758d7236820dbc005044e010404d81b71af20dd466041b7814a35ac09e81ab844e35e466e83850ed6485414a40a5998206046854041800a023c02081ab014a06dc851433f85de039c2088316836f0bbc7b2840d04e209e47fc90b1257e1ae471690ad006e06dc74c84e9096242a412882a5119a124c28d90ae836f103417782711ff24afc716803704f242c435c90ad1eca061c25890a900a606dc77f8359067e218c3cf925d1f6a4a3c3db81c300ce13bc0fd41b784e23fe413c90b1081a0bbc95f8e2d0d7242b47b28187036e01b402d81cb24be0974865844e90c70bbc07381dd062e0fbc16184eba3a6095219fc13d1dea3ed41c192c6814b010485180411eca429c0e6800505ca06ac036805b011e09c413c8ff921624db4716833f014a1dac09c8efe814b00dc8de876d0f02029403344e98306050c7da433f9ff24db47168f65039a3a640c381b70ed60cfc77f444f806e233404284e924f10cfe7b28ff926da38b474c8187027a3ed419f81fb0d7242b42f28141215d0cfe0c380f3006e4ca2052c4e9014906de01b87910ee6432c04241ab80823532052c6b921590106002805b011e01bc11382df014a010417781ab036e37cc01b827104f23d2c7c68f71081a0cfc79e86b91f1213ac03387670fa60a541c18ef50d6a3b447c781c527110cfe6f9803701ce0c5c35c82a509d60a449898066836f06ac17782711e963dc420692be83570bbc16f8227035607040e181cf039609c419f844f20223efc8818e3901ce104418b82a5058606dc398817f0be6087a227c1ab0386073c05381c105de0b7c113840d089e38247ec83591dea0fdc1c187330e8a0a547ee93730fb9113e20681ab0386072c138833f05de039c18b82a5027a089c16f8ddf15ee06dc0c38e5c867f0cfc2274813a6da40b219fc40d05de4afc773813d1f3d06ae16f822700b606ac1388279102638e4808910510c6039c19f8fbe90c70bbc037886325561e0497587bb05220a9418b83fb08223efc0c181f890c71ae435a9101098a441a409c3b905fe218c0588e531026322401b81831a76019c3b3876d0fa61eec14a81f903f61ca42c8918c9ca71034177806f255649dc975887324d20a541c18ef507de0fd419e873324be1a5479386b51e5134ee43180eb102632240c181b7054a13a4128902c991303ac0738fdb1fae131435a8fdc90c71034177806f062e0a9414887d724f6) (q (ReplayFast.packedGroup 6 0x380603b8e651c02060c0c38e769c03399403980771b8206047004e1180e601dc70881831f2d4e462cf821503753fde106811f03693f9e03b82471e8e3b841c28fe71a3a09d47fe4ee19fee3b841a18fe0a71b01e403a859927193d0e9c489eb1e864e2c495815914a216644f593891e864e2c495815914a201e403a938ca71f1644455538b8b424e2a7aecde7055a3d727a3c07300ee01d46f18f4505523d1a9c6c5050b094e2e1d9807300ea4dce10681ba9e874dcc7a18995048e22c29b9cf43138202e4014807526e60994763824713294dce15280170052093a7a1d36512c13b1e7a183431d8d3b161a18ccb04e23b1a72dd3730686396c76281891bb14e2605b802702694e1631d86e4a6e701cc03a8f331cc606246f2536587624d8e039801700ee00a412a82d0a6c322b4444861e9ccb01cc03b80751bce3cd40c48e64a6b7295c1e689aea63b1ca444b4e6780f201dc7544e0380e601d47018e669cf31bbc9ad4e03a63a39e40c38e029e6f20143fd4e679cce3cda9adc34d0e221d8c45f534f901a0e2a9a5c20d08394d1e37783230776484a9a2c189030237d244ec89d11b14cf63978422a6571a7435f4e679cce06246f6531d8302060c6e34e0d830e383298cc2f30472099a989d2f72617494c095530785da4b4a981c23f04821b92976c06f05ae4aaa969c23104cd4b0698883b524c14afe02d82230e9d4a8e0738419062d4a5e265842b0c66119293cc63308c549ae07c882ca4b701c4264887ea4930a04833521981a2036c64b52158bbe17946d351bf81c60aec94051a983c60e740ba519781ce45de0ee80c8a247039c890c1df01914476271846ca2270bac15b910784660a8a882c0f90396016496f927725161d4c949845b04c1234e46988b2a20712b42558dc895ef2bdc22f5101a55e159a873c4a90d150d4607480e11b9d0d261a486cb06a14366113808525824b320afc1cb01f2057a86ac2ef07dd432e1778316a19321f446350c3808e0452858c07705ea0322857d1911b991e26246878900cd42b607880f91b711e263c48114905b016441650a981e2061c0e5815f25da04b2853c05304a9428e02980328c2b185438386e4a11f0b5c11282a705214236267862b08c1422e0f081050269249626d8924a1130714935812ea10f078c1ce82f507dd41f61ce91dca0ef47944104fd987aa0c9c1d04fd7879a45bc8bd92089f6b15643914e5187723942768c25f20b13b3e306862094df223c4414a6b90fa237252dc5590b3e180a525c59d0a3d26e607f817484273f64535855704252636282851e92b3154c7ed4925887211ba109c9b90222084c537806d00e201ac4c68a5b12b216242d08599124a292c7c5886d0f6206524c6c59d12b31cc43978ecf1372044428f8fd710ce21b48f2880d131a0cec768824d12b13b3e4dc806b00de14747da8595124a26348c589591d9e1f7c7944ecfa50e3b3a7dac44500d601c425c884b042629bc51bc7251159287e18d87f7066926e64dc8a1e940707bc30149b9842629bc036807100d63f6c52589b90b12167452d84ef1f1621a442584b693733f6c525821314de14847eb8a3710d6219437985b111ba21dc50192091372296c2c591fe93731b6c7ec8a6b0e423f64535821314de45dc1bf8fb51371280e1098a6f0de61b6c7ec8a6b0a8a296c8bb872113720dfc50183c5241140c62c585e89fb7166428285209fb33f6445a8fda9fb3084c5378725112e40c452d8fd90b3a201476750318b22084c5378725112d3f5e1098a6f00da01c427e85051fae292a817c5b10ad940b62828524a03b0efc1c64ff982de06f27eec31b078a0d327edc21314de1ba450f87110a9228da7ecc59512493f5e2b685b1146d3f0e40391e525513efe14e91ca9e1b168c2c04ecf9d9e3c327dcc3af0e613ed61e28a029d9f01b40378ece9f5b0ee41d14f9f8b3605bc2c04f8b8b5215a27c4c6e90e213a1e17a83f493c7164c743438f8a0a15fa109c38f14b63e2c52585970b7e084c436880d00da01bc7c493530d3a16041dc8747071a1b644f1839d0d093b46036806f075a3b427c7c30b26393e2e10987270b1a462279ec3ad0e61084e1c78a5b1e7a084c7c4c6db1e4d3dfe35380c89e4f1a743a34213871e296c79e859d1f121d2c1dc87310426181430081ef0816150c2a98a03146e29ac77ac6ed0e2223c695d84008427084c492838f14b63cf47c487470d4a1a9c3a5859d11e201a427c80c903c616542c08f271495084e1c78a5b1e7a3e243a386a50d4e1d2c1dc859d11e201a410986030c0a154c27c8a6b0e62032477a83ed1efe26e2109c213040603227c4c6fd14d61c144dc8a37071e296c79e859d1f1224947c68f8b143e21242a488b722dd3e362aa86009f1701c403584e70b2a12da7c4cf7f0e620ecc1d78ef514060eec4f14f7f900e22dc8b785431efb047c2904f3d80da01c42d185bf149628dc27f856c9e4f01b4038856b09fe28da748c3b908011e5614e8684871f01b4035806f0f2a16242c989250e620ed41d7898d12b2278c18e838f1c9f3cf440447959c9e1e545018f2713c63a443984f4b8e5a1b143884e9180d601bc74883ad0f5a25644c68f3d8fca3ca612382b29e4f1ca4036806f131a3c96462831d250e0e3a78ad2b50e193c3639883af13c53bfe14e83a09deb01b403783af071a) (ReplayFast.packedGroup 6 0xeac3984a438d461c0c3a34a398dd61c324dac6d3067125c62cf860492c31c141ed874a92971124337861e89d314142fc85ff0b0213a47ed493f83ba42c2498c6650c1a187c25a892b909a222a48ec083123322b442584ba921b092418282b491f30f1420048f38aaa3f6a472c04d012917ae03c807721ad1576699905b08ee417224fc88d0fa20a0a146d36500fd097645591e50669094e2d185ea80ff243403f893f13424e2405c8073002e00a4132828d04ba097c12982491a36384c0668ee500ea3d2403c901113ca23944d080b9016e01a41a1900d07f2072c39986a31a02406a146c93f00e6005c03b80292082387415582531fc90a2e255905a810321642a0407f921a01fc040893b22e5020603f897111f224344b0892b00e601d4041938d1232294203fc8f90aba24349c68a5112c223cc03c807300d2005c03b802900ea265412b824d1e92384c8088ff502b60574040807f05160a3424f491982b237aa480c3b910031c0c400463b855a389a2afc2490c4d157648689310aba157c1d980bb016e01cc03b8075271a16840dd894b0b9a38ec7b990a5070a0aa487584112179157e2ae8931121a4e3448c80bb016e01d451685cd136915769c6890d12622474480807900ee01d43438689000a290c38f863b06461ca45168a390abe157437c860d230d290e37e8a33945a28cc2d48a42926324c41d9890d017602dc52386fd0e3e295c2e68747041a1ad42114a57876601cc03a859b26e5291e1d9890d017202dc1fc934a9263240448680bb017202dc03a938d0b9a380437e83f9148e3dcc87583cd26b605644984a4794ce291c2d58a5694cf16942d88a669c0324346f4c5570e4126d60ac8f72923b02e4483c02904c924064808907271a26ba483c07300ea24747fb8906935343242f4493b80f201dc36c8688923b05644da858b0e5226a48c492d0920323e44e0890d120225c44838159123a24ea480c90d00f201d44d785970b0a1b6c8b948f9921a23e44aa8901120e4e344d78159123b01cc03a80831bd524069c4890d12022554377938d123a37a4523938d13121654394872d112e1fdc45a92a90e2204442a1821b029d37a605c802900ea163c0ac83230e523b34396880d07160d0c1328f52923b4e3448e86ef0e5216346edc897116a3766338870e93ab086c2114955876606ca480c07300ea3fdc47c8955271a1ca448e858b0e5a1fdc4808967849a4a924aac7290b262554462938d23e626bc0ac92d1135125562c98729112e22d4396880d06464e344aa838b02b245bc2a38a2c92ab4e341dc895502b2259a4aac3b9271a25544b3d35b0bae02ec05b85cd26a525561e683b9271a4e2447c85930e5223148f985d7017602e405b8073005201d49688a430b9a1d2c381826d010637624a7c6ef1d4524d634687388b07165c2c148f9927624349c480b900e600a403a938d129e255413288f9126a24ec9c480b9016e01e403b807502b23b347a9825f0686256c7b783f90d461a1a47cd38d129e0c8c39480750b4223e40ac8ecd1ea61cb41a1934e92ab163c2c588f912e2255249ac8f907662752486d38906fe3d0c4868de926ca24ec19180b9002e00a403a82651bb64e2c47c89670e62101c20a824f126a38040888337271a1fb44a7928702b20e2c7638ec51ea209ec675496791f21bbc3948589271a253c0ac88970e5a22d4406870f115e198433589670d7a1a8c4ad4e15866e380e3fb88bf0e21376e9b280b92546104c206802904ca24ec19187291bb623e47008111271a253c2c788ab23ca0cdc49a4e019c02380c1c28e329c231884707c8890fe537a64869365127d327618d8336921b0dfc7a19389017200a464e89a104ca4e2c4864ddb80e601d42d089d5823e06f24b8c3b300e601d49c8490d921a25c44ef859313aa22d444b8727271a276a4ead16f0a8e27524b8c971121935162cb873092e30a9403980170052167439884070826093c4b882471c2238540418ddb0686383a680c4cb0f0533b643992aa894339cc0c18dbc893f127c2509258993b4e249c58de900520a9400b824f193a02e40148265054a01dc7f08ced1fe609d468b4ced80ea01dc7a280b90052099420692a31e8d327605c802904ca0a9403c807300ee33b464e8d2f208a386c13f827b209640fc35c84ad208d327605c807300ee09c46a28cd3193a10349518d471a020d0c0c1890699db01dc03a8f4f04e233b2708c07700ea3d14708840f1dc137b603b80790d0d37a61bf8f4300520a9403c8073002e01dc6f4840d0d0e094c35a8ded070a19c472082ab203d37b61528029002e094c03a867104923d326eccdd91bca0d0c6f64e3380e601d472d8e029bd3399439780b9016e37a420f8e6707f137a61528073002e00a42078de9070a38cc1278e149bd30a9400b80291bd13516138826f1a8938ce15582a71c653e5e1238f5da3664a92732d389271639927a3cee11c22241a73bc8b50fde4a92732ce650e6137a66f4824f1e8d3996039807700ea104c7cb8e651eba37a6039807505560a9c6f44e65880e104c7328e769f2f101c2098e77054a005c014824f1e8e39960ac8e649cef0a9400b8029049e02e4132807300ee241c48082471e8e3b841c28e159c2a0aa47fe4e65854a005c014824f0826101c05c8265271a26bc7f389888b0701e403a85bf0b05))) (q (ReplayFast.packedGroup 6 0x7146378061196e331c74980c1017a018c02a898b11de28bc2e985cd14be115429b853d08a6141452c870322e6330c23d80dd0e1a22d430986e50cbe0c643a288a7197608ac172834304b13a4e06080af0bae13bc749910d09f6330a9eec82f24ea46f493b8009025944362eb910ca7ab1fcc3e78284a73b11d46c24d43a73a350a886c0c1015e3a4c27d910ca7a720ec45e53c7924e07d4503510d89de262c88693c71b49443627781471ad93a4e74993d3028e443241fc83f0f854f4e9ea848127a63a4c27793db80c2008c6b593d9a7b209c413d90910d7241529eccfef206609d435c9006a7ab262c9e393d309de018c030914321021ae49e7c275219d455e24093cf22ad4f4e749910d09de0304057806327a64f5424b814727af13ec8a153d593164f1c031814722954f4e24084831d26443427780c1015e051c27d9154a7a31fbc19d53cf818202f432ed2130ba5196632e86d90cb13a4e27791731d133a4c8dc8e889d2701841388e92a21b13bc06080af221a13ec752510da79e051427780c1015e4f444c593c6a1fb443424b848121f9443687c848322194f3e02f93cf02a54f4627d9108a79f146c9e750f5a1ea123c23b90fca1eb43bc24190f4a79f018c2779173279b43dc23b90f0a16b09d485a51eba72247aa9a4c0af26913cee9e68f3b030e381a9e6c189030237c29e5c6e90e6d4f261638316a78f152c2a28a3aa78b01840318d3905ce0b946cc87451aed484e3819212a7870efc916526b839649aa9e0c0bf017a4f024dbc0611a7e01546d893b705ce1e0a3a1c0611a7e017c67087050e7e1c0c3a193b7136e35f29e0c40707ed4efe45a8d618fde0cd2673c0611a8234a41378d609967092c9524c97992a32d464881831965325664a8c97030e339a64ac189030232529dec24d0c4d4eee37e871ea77307bc0a5498b8aae262a211c3b10622108a9d3c063274e11f42448eaaa74f018c65f847119794e2e2c59272a44711f424490ee936f0d0c4db50538e020dec38f4ed580c636b423e914893173b548299223274e0df40318061002a008c9c5898b08fa420413882552049262e0308015004634fc12a8d2723e2262a9c5c061002a008c12a938b1fde092c4bc52239daa018400a80231b5a425c138825520713b569118ed4a7030c6c9c04ed59daa414c0318025002a4e2c23c8493090a112c6c153ad8a663b7a639c42718e54eae03180611a724ea67f4827b209d3b5682990df018202f403180611432179476a905d21064ea47d54ed5818202f4030805f142214cc7778efb1daa4ea62e681431fb5437e031806108f2124c69c50538aae4eb41be90df1362030405784fb00c6018402f8d3d1dee4eac83f4fed80c234f47f6827b20a54e969ac833493634e2c8f889b10a8a4ea24c5c24b12d2097c4c550dfa1be155c9d253b584de09c46af53af9c1e0cd29d2d3a50e3a018400a802304aa4ebc69f90911fde1ae413d9054a75f005401193a50e3a09549da8271275e36929dacd27206609d49da53b780c636c43198d92a75f018469f801500461ae49d753b5802a008c35c8255200d4e9606080bd27494ebe6af826f04aa349a86fc557275e018484b915321be453c13c82752767455c35c90e0a75f155c86f914f275a018c030805f275e3bec790848106fa4e2e4d291f1271526c64d8825f14b14ebe03190df0a6645142ab914f00c2018c841827904ea453435c90d0a29f018c02f8dad19c614cc6ca50dfa75a02fc05e90df275e4ecc1bf837d07ee453c4d353b38aae4eb486f93af27660dec4d3825f23e228d29d9c05f21be28fc9d680bf017a27dc9d9837d07ee269c1e28f18a76727dc9d690df275e4ec61be89a712fe09d4138834306824e029d7ca3f017e02f4030837f06fa27dc1fb89a7078a41c286fc55700c21bf43a3871d21be1acc84950df8aae1bf49d7871d0e8e09d435a86fd0aae1c743a386b321bd4ebe37e85570e3a1d1c3598da6a75b155c9d38d710aae4e9c02f8063221643ec78793ab890214cc50853a9946a097c4d353a7818202f439093a58dfa174a9d1c2610f8e04c28a7c05f19c60d0c6bf509da29e426c841862b2139453e9d1914d0c5a453a9d1c62f0c66456a9d0c3c511460ffc9cfc82511bd4e761378d62a6e74afc9b9887ea73709dc68c5399856e0c5a9cbc3d70756107a9cac59b0e614e4e030805f07ca0c9c1bb51eb80c234cc8f5904ca72309d41388ffaa717097c50e537387820d2a9adc31b269f092c19a521380c60184351865ca3f3018c6b490b784ea42da8f5c27b1fc946e600a802304a9461e030805f07b60db28b9c0c121d702bc27d50d78aea12a2864c76d105e11f4984845ea09719fc340865499eb071c67a504783960734909503fa4221002808c42708e6117a7fec5a10a3d3fde8dc846e9fe7138c2374fe78c964b4a7f0c6130ca93f6621984a89ee71c143a440d185ba034493b4f6f8af248e27a8d23704c93d362b181649e9301bc0368d4f073a33da7a3c1cb01f204c27a2c05903a64aaa7a1c57b23313b8616f82609d9b042409a4ec78ab605fc1c1815902f233da3eec2910fba206c3494ced99da1a4a762c1a3137139960ab838a9cb70eac7ec4e4180be086c0a64e3b80c2099c01480c89c6722d4442861e9c03163c393832302b247aa533c86b0acd295e8fc8192948f) (q (ReplayFast.packedGroup 6 0x4372454c2591d1e19744548cc922e6120474a8cbd04ea3a8274ac5a300c242d474a4e8f84b233248b985a300c6018474e90b51d1d3a7612c865d199245cc2d180631d8642d474e4ec384ea22a275bc70f24560cda664c8a90cba018466490631d6709d485d4cc980c6018424091f920b922a603188a91ad235bc2398cc5a2ae359a454d17304b232f44544cbf88fe122c6c14cbd8b4642d2454c063197e3314239915719791976031865d0a7a22a465f8cc508fe1ae466448a98cba14f4454848309021ae476148a98a7a018c75984970d723ada29ec0630a7a22a475984931d6122a6240847d1d7914f6031853d197d197612c85a300461cc484289570c0222a40a1865d1246380c2968479145e42662ef8d0c8cbb018432e8407090211f49ec465d80c61974477508580c6421484c85a3018202bc0a1860309f542162d1806300be42140a186030d721adc85b8d9319b6342429885df145d42de03080630cb2017c85b8ce11a7e4edc29c8a34a16f14b423f8a2f0bbe344a842c0631ad235bc23f86b91ae5255e0318957210a120423e9108a10b43e424990f68e87018c20388cb0e8611e46d4504fa09e44cc24b9136a09f1234247914a9e4711dc24184812281101e24084069c07017c6878da519c2178464cc539145d248e2d1806300be34246c9921519b614c4517474380c6232c6d7440788fa120c8aa425984b21d0c7018923080e11f423b8481209e3c8c64c847d08ee12048278483210a1cc284cc6b921f94216030802311521ae481d82712131413e28e913f0be244e264ccc9922113c8e12c8e031246101c240806100463c8c82a8d6b04e2401a791c2591c06248c203848100c2008c7918d6b04f63fba791c2751245326e126833b126f383c313440784b21d0c701892300c6101c49b848d092644c464d90f6926f018c87c91430912326c89948a9858622a2203ce0300c6101c12c892300c242040118d6b04e24092203c74304b2380c49190b70bf2017c0a98923092e1d0c12c8e03216e17c40578063002a413c91187312582047c7268937080e446a49bc05f00c63c8c0309085068609d4481827121a6020c81482c3126d101e20393c1221a0e02911c06300c2421413a90d300c6018484280bf015e0de418b8731058609c4814504f92460964011904f1ad6437a90cc27520e9413e35c806300c2008c8278d6b226b09c480050df85fe09d49d550b780c6452487d848d216e44d2749d3b322a5248e701874304b2018c49189571d26364c6c884851936360a749c9571d2636942388c9b1b0d3a4e4ab847908e6326c6c24d6391a64ac264dc51d1933050c304495780c635a46b784791ad9248e3a182591c06437c2fc85f11d2602f403180610042488c64c866108fe34e4684842f194a465464d86b70cb23664316811f1246020c0c1895719e6327e1d681749937018c0308d390cc209dc6b14c998be248640308023085e326c65786b91ad6327c1378c98a433488c0318061004a005490c8d3908e6112c69b5219a446455c90c53db9a424f361378d58a43317e403193db0d721acc90c93cd1b0618cc6c653cd80c611cc9e68d58a7b7018c9ebcd9708e6362a90cc5f900c61ae435992191aae11cc6ac521980f601ac031805f00aa0b6490c93cd1b0633646838d8d0a660714267882d27ba004423253cd80f64864031805f004611cc0218cdb1a1207149e685f3054a0ab44548d20a79b02f4031817f030633cc3b58a4aa44717e42f8806300c2017c02a8d9319c234fc68781c5085e32ac03580cf22ae361c23a8daf0d721acc6af93b71b620b642678ceca2af009400a844a885f02bc00a842e9ac7018c6b1510d8dfa1c726b1cd631ab211fc6af50df80c636b46b88d9508e6362485bc51d216b050c3014fcf82de0c9c1d14e898e0a4e4a701c5550e8532e670192a899633f3423e8fce8e871d0c12c851b04b232c43a18e891972018485a8d331ace11c46b686b91aaa09bc8dc8d1aa16b1d0c0a382589d1332e428d81471ae611d46b34cb980c632e40a3851b21e932e628d847708fa018c0308147196b4f3482d86b921691d0e6588e9304b21d0c23e8483090232e452c93db22ad1d0e6588e93018202f465a8dad197229642e9874300c6018430986a30cbd32e622a8a2e99633a2412c8cb91962018c030814724464f3487a905d0d7242da760c3b512a13a2612c8cb900c6051c6b44cb980c632e465a8d92997332c406080af00c632d4899848927ad32c6749898b14be32c412c4cb78d960cda65ace93131632d452f4cb1996232d62a48a2e9963030405784fb0a3623bc03180231b2631be6b5865d84e21972477c06300c2420486f907e8cbb40942499022885b10b42498495229510b68a18497228d09660318025002a09642168eb108964e9a217d2c10e6110b67498259085a018c65f80611d1e1ae413a8e9c885b018c65f8eb5018202f475b84971d6617d44c58a5f0cd2197452c43478bea13ea12cc259068e45cc23e8e88868f0964240847d068e10b42aa8ebc885b017c2fa85f902990d1e2aa8ec0845715ec7ec4229845608a43ab43418c660b9c93b927508ca0044217842d25160d1c1a0870d0eae22ca29eccc508f2330a12cccc700be32c465c8e9304b232d40a48cc508f214cc66185f9145d096602f81ef029a15542a1805f1962) (ReplayFast.packedGroup 6 0x96406a803900c6018402f84ef03f61ee43c58e1704ea1df47794e1780c6017c780877d81e20452164d32903f5044e16481b305fe336c33482c104b20354088806300c2017c02a814b029a385c70f907f1e3e3e04089815f070638d41fd840d0efa445271ac03900be018c78f806120fe035405f80bd015e09c48118317058a444c1528e472156021497793172229044e0e280f101aa00e43cf879b0f1649a413881130b4e232418d93829c2f0b0412c8e171c3f155429d4e17804202f40ba838300c6018483f8e1705ca0b7c88a91a92155385e031806120fe035401c8015004609c4811824f054a0b1415b8e4721b242aa66dc66905820964031806102fe062466d907f1c8e387c95e8e169c3f018c0308d999d2a41fa66dc25902fe0b04244849303120b2403193491c8639244a8c5170e610b26334872f0592248e2aa8608859319a4160825900720b2403d818912a23664277806100c641fc70f827509da0b0c86642c98cd23a8466d82590222018c16481b51e76391c29dc4ef123d0b2639782c1059214ec3ec89229c3f018c030907f1c2f09c48114cdb8582018c0308c9f19b6387c70b82751c69385e03080631c3e1cbc05f80af0fb20c5c13882c31c2d3a8612c81111bbb017c0a54cdb84b2062464f8951058200e405e8063004236642778ddd02ea0eb41cb88f519b642aa6eec06100c641fc05f80af076a0ecc13a8317219936660e280d5017e02bc2f9891f054a0ecc18b84ed0a75254612c806300be3c2c78f8ddd09de254264fc0bd015e008400a81a5193e02324a8c0bf00c6017c0118189123e0ebc1da82a312a23bf466dc2a90556336a334c0c1015e19a427d4d4ba6ea1dc266dc72f00c613b42179000924702fc05793c88a77437c031853a8cd30964088805f0aaa053229dd135275513b600a9368885f02fc05787d9062d0b06031825900be35a466d80f1058219a46c989231a12071409692690f7213b429d8d910bf6352c067842e9a9717ec2eb806300be336c0e281fb031210be2178ca48a77175c031805f19b60714078812d24d21ee4057801501ba14ea276c06300be336c12c8d690582248c68481c501e204b493487b922e6364406e84ef03f605fc0c48ca500c602bc00a808d054a13b46cc8d4a89db0374031805f19b60714078812d24d21ee43c8927b00c234e405e802100de0b7c113882d259a13b41c181fb02ea06046794d99815e0054046806100c634e46ac82bb27b535660578015057e0232637c06f044e1d4a4f3c73307ed248e03186690292364a334c0630222126c3348ca5015e0054930806300be19a4652854302221e840a6466980c6017c66d80f10cd233cc0e5936f1d4119a601f806300be336c07880611a7202fc05e802102ee48e40bf81150f0e1e2c3c787750b4e04b46bb8099038a0e740428d091a960a9415492a31ab1126e2a18fda85830964031805f19b635a4088849b0cd236446378d930a6215246ca859d0c1232d44f38d77058233cc7ed89228583018c02f8cdb01e2018469c85a70f22493c6cc927b05ca02bc00a8ea1194a4d0c04682c11a420a946a58223051d3a8601f818702293666031805f19b603c40bf81ad022a00fc65249e79d561054031805f19b603c405f80bd00aa3a84679806d210a0fbc1fa833d0b7e4f143a28d9913ce13140d6875b01a632924f3c37d149a249c0ac89e6a10b018c02f8cdb01e202bc00a8383075a4a04652803f030e057c761c1151d5f1e2c3cf4ea1817a00847504eab80c6017c66d80bd004207440e58d7719e63a860ce839302e932d62ce873098df155424d42c9802a008c164824e8cd3126c12c81110aaa19a452cc05f029919a6031805f19b617e42ff8d950a62364a29dc1fb02fe06249308ca48937030405784fb00c6017c66d8c6f1b26155c0318d911ad2017c66d8c6f1b26052468486690bc214ec52f84490cea126a334c06300be336c63782590222030405e8d95131613bc2e985cd14be14142cc86ed0a4a111424d86610cd2484c52c449b8e1a4f4c24d4c6f8a6215142a4898b14bd096606080af04b213ec65a915700c631bc6b48d6708e235b2637d157196a31ba746c0631a0e34342388d089c07018c7018d831b22121c6cb4e039d1a362c2388da898df31bc7014e9d88e234f274dcca908e2328a747cd5708e2357266cc05f19b211c466f4e8d88f64e7212cc55504b1380e9d38cc2996b09642aa80c121d6380c2448cb504b2018c87b81471d61380e65a915704b2018c87781471d5532d612c915708ee11f47018e8d028e380c23e847722ae018c0308cb49d1b01847568e8d0d7209d474d4e03890611dc8ab825900c643d40a38eae836f02fc05787d9036e0c5a664c19b24c131be0a3825892af15548b94923817a008491c88ef875e05da32ec7f70675096632e859d04b122a622a90808a7b1bb43884259a2e6197412c85a300c6008c4ab853d1152050c664892318de23ba664c5a31152050c664848108f211cc28e8d84999301840118e0308fa42446b58271206522a60a186068cbb09642d1865d1152255c29e8cc91d1e3a7430081431c053a7674785a308f214b43008a2f02864262747c0630b46017c6c88d9319b617742988601145d33260318cc911de3a3c2498e9584ea4332747c063279e23ba664c061090211f48488cbd84ea))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c40d8d75081f1a5c20689e6868336ac2388d8c858f018474e8d36835b030405781ad0d7205241a080c1015e1cc4163855909f50b1e3ec842f017a008415283b5058e0eb41c08175067a32543b889270cea32ba1a0cd0708ea1ae468941ad8bf613ea0cfc19f12ae06720cfc11308fa09640ce8cc50292067c0d68341081e06dc8dc8fec881f11f413a91b904e206dc8024341a372120c23e8061081e0d0484a8271206d103e23e80611c4609c470c43418e3611f420783411fd9103e38d847d04e209d480283418e62104c21782a51a9506b623e80611f5e46e41388fa0833f044c662819d0aaa11dc0a48063033e145c658419f833a145c2c485a1033a3314089847708fa120c89d871b191e018483c81c501aa150c12c80af00aa00549308e4500d6062448f89270e2622f443e85e7099a14e413a8341218e1ad489e419d84b23314089811100c2017c0ce848108fa067c0d68743212216740a68cbd017e018439892a305864f620d6c2590222017c0d6814c870f06240c08df6835b0964088819f1c8217e40f785d702260674240848301e2331402a838703a6133429c82c1035a23b44fb879910ea1c4c2da85b9117e20942008405078a0f1c1df80d70b5d0e1e089848308fa1204030909704ea3a4a0d6c0bf017a01840e984cd0a720b0451d89f70f320df443a89a70b721ccc1e283f7276241ba0cfc259033a044c01c80f1198a044405e80af00be067c0d6853905821e4451d814d249e0dfc223821e835b044c0cf81ad033a120412c847d198a044402f898b029a07bc2f68881104a0e1c8b98415081e1cc220ac0612122106465e440f817a02bc2d0821e870f07bc05e80af082a281c10f83b5240e25720d6ca5f1932262a0cfc0c1015e13ec089819d08fa120412c8111018202f40cf853922a63f6c2e6419f84b20674089848308fa00e424080f10222017c5178713029a22f40f7887d0bda17bc16085931ab61e420cec11300c2067423c8533033e34f40d68a2f0a96331451d837d136106b6089819d08f2067c12c85330222126c08880bd015e017c010801514560534107891502ee3b1c67b90a924c232a20cfc259033a044c23f85330222018402f819f03de45cc2eb85fd0bf239044fb81ad1476148436d86e3070e10041dc83770e96269c1e28a3e870f208445b870f25621bac51f8a43146906b629980f102221c2c2a7852110be1b6c3c7871d05821ae48dc8ce6833f044452c419d84b2044402f814d198a044c12c81ad0e8636942608d51033a16740cf840f09e207441c38d7c89e303c402a812b0eb61e440358001249e19a4655440f81a6037c65581b71abd0e1e662838706b606740d68da5017a00840e981cb081e3b5467c93930b7e48e2207c1ad1b4a096408880c1017a074c76a8fdb0ba90e1e0cf8113035a36940ce859d198a096407884c1070e02fc05e80af11c60fbc1fb820f09e21ccc30087c51abe4bd467c81cb081d067e08981ad1b4a06742ce8cc504b203c4260838700c234fc05f80bd015e0cf41a18d7d07de0fdc399860125ea067c3e28cf900da13c40e5840f1abd13c608981ad1b4a06742ce8cc504b203c42608387017e02bc79e8316881f037c4db419f841e06766628113035a1d0c6a8825901e236942608387018202fc05e80af00aa087c0bf840f19b635f4278819d067a0fbc1c1819f0f0220b49318539229e057c8d3816f19f1067e0d68da5033a04a42778a2e833b331408981ad0e86369412c80f109820e1c27880bd015e087c207819d1aa201543ad81cb19f2067c3984d5180c234fc16c82e71abe1ad46d84cdb817a02bc1c3821f081e018469f805505ca0d0c0e884f10eb5103e035806d1956066c67c438780c234fc02a8419081e357c6be82d901be0d0c0e8875b06f2238a0d6c11304b2030405784fb01e202f40578021002a175c2fc8dad03a6133429c82c10f32083c43a89150b6a156c0bb8cf9030e4984655419d82fe13040308d3f01e202fc05e8055004606b40ce83b5075e32ac67c82a300d600fc06981cb1aa20b7c113808f220a0e1c6be4cc59b32336c6b6811308e23312703c6130cbd3666089847d00c2366483082712372404a6cccd990d7246e48f54d99818202bc03190fd0aaa13ea66dcea1018202bc986825902221df602f81508583074c29c812c8227018c08982c100c2417400a802304e209548074113a2ae044a334c0af002a4984223c17f0229044e08982c1088e018c030814910c619a413a90808cd3018c030848d2431111e0318025002a111c0a4844b209d111e35c814900c6009400a844b088e124c2469130888f44cc2449142858b1b7c342411385820964031806102263ef47d586691f6e111c3ba82c519b51dd605780152501111e03180611f5600e470380cd088e1df43ba8085054a13b466dc2711f391df6223806300be3b64078803925d1111e0318e0700be3b6407880611f5600e405f80bd015e00840bf8f3b02ea0e0c3be8fc103a20b941a185a70f2e09c440b8f9d079e0fec18b82a5056e111c7d9477d804202f40ba8383017e02bc031840d23523ecc978844780c2018c7d5822705be01ac02a8025002a4b343eb8013088e112c7e646698582044c031806104ea3eaa089c2c100c6018402f866919b6044c3be81c51de609d4780477d8582018c0308d990582) (q (ReplayFast.packedGroup 6 0x1afa89ec24d226b0c6c19a465d8cba1cb2897c083097144160758316943f287c39650fd87560c9c1ea83a2a1eb086c30150eba3020aca22bc08308ad437e08989a4a1b307d494f50d389ce12da864c3c5253d431e70783389473198c51c50b7803a498276cc3c51db1100e3d8882503ea0eb48e583a102ae0ee473f840300f60bfc16750b587721d32749c4d31d2542ae1258ecea15313bc49850998dba327a84ac6630e1d42261f287050e953b5633b8ed48c2b0c9c30a49a98b5626a2842c17725fd41f61c0814aa0f346d4310504f86364efa817c1f51fbd3fb615c86be9d833b043884fd780f245b428f85210866046c0194fcd8de616c49394fc1818a0fda7dbc5e923ae1c327d9c0790a3e1484219933e9c131ba47044fab877623c27cec11314493e2e0898a209edf044c4f94f4d83ea3d261e288f09ab31bb46ac4f4183c60fd2797c02d24713cae08883369e4b0c6c19c4f238772482278fc6f5078a1ce278ec20101913bf6363870c9df33e3c35f4ef78e06197a71ace3511b13bce18d935919393ba61b88ee183c204140bb4ed98fe2327270cc7251c3132de44b88ab116a479465b870e9a0b1c6c6824ed58dfe1952763c7ed06693b069e888b4885b1bf43c94407880e10b2755c5b1189d3a8664e907708093a761e2912e9d37007412a4e9389be1afa747c88102a53a3675d92032549234e46987109c8b115431a4e438dda2dfa720c6e90de62df2478c8f122dd38d645b92b09c47479419b4e1f83b2032270cc897116a4ac270bc059211114ee317853a9c1b0de41b64979822625e2701d1e7067536c608989109b5707d40c84d9b8dfa1d2a6ccc1d9043d363696487389abf1ca47924d5b8e4a1ba47514d598a8e3a8a48ec5951239354637a8fd68be7033c2f9408f839a023a020c1cd008119a606c8668833b198c0ce4d4f81b24322068c06b01a124c622489309a9703540fd4d2383a6348a1e9c2e107a5352606c92169a173c8c8274d07839e3d32274c59d09d1296e1078a5a99e3133c93c4ce785de465a409c59f1025339601f8d0a99c313fc8174cdb8b163e2a147c2e1051d336606e91cc999b131c8e145bb83aa16ea46ac2e311a9234602e88d0919b00dc4664cc58b164692503c599140d23b611d88ec8bfb014c2fe442f83ca10ba65ec1e5033d32c61e288a2995f07ac97a4ca381ca4b02464c0591191327e1d591ce8e8707943a143098c7e0c220d6c2f503591dae0f2876a99330bcc8c24c9580da01bc75d4c8f89ca31be17b80c894bf047c2924a598e4a1c9c52a4a2f82220cea503c16f0b71279e1188264936f0c9c1b749b1910e18824aec6db0e39255e1ed8f7292a3199c1248ece924f0bb4135491f805a006412a477b8ef600040068af691db0d4c13448e3846209a2465c6e306e522869298066910341440aa47c581ca024a3dec4e503d61d142e84775844e3b821c3c3871c1a3d023b8c59d0a411d7637b86ed0de631b2203c407119510b62038da9114236ba203c40708591d0e0868f6e8cd3124c2f284f48bfb0adc97045b98a0a16022d7c1e5137114ee37492410e6d13c61fc83f707560e9a23fc6431fe5114e086857d2471111e9d48275226903ee1fa80fb07dd10be26e857b0ba11056124824b14f1104e2cf918a86eb079c1fb4341853a0b2a184c6d90dbe48dc12cc2ed04cd0236026808c836f01b407c81cb24b10676375860d1c661c3a089c1b7033a044c02f806104b2120477c84831e5e11f479586b904ea3c1212cc05f00c23384668847908fe337c67286b919aa46e41378cce836f06740db8555022645cc4a88308836f33142aa814900be067408980c1015e0d0466681b709f6337a0dbc19d00be331412c84ef2372333c0db8cd506ea324c64f877519960ed40c0891e86eb13bc12c8189055a3b0429d41b78e5e017c0db842f19260ed40c4891e8683017c030847d22e63bdc8dc82711dd10c2602f8cd908ee11f478e42c78e6e45ec38842238bea0dd20ced1570339067e2bd8176833b06744ab819e835b0e448e8419f833e044c20981ad00d601b474d8c9f19ee11c467841ad8826044c0cf82c7035a3a3c16c819d198a052474680db038a0964078805506820c246c28223084e011c637422380aa36146a78427008e1d4c1118d25057a13b2209c113033e0b1c0d68e8f05b2067466281491d1a036c0e2825901e201541848d85084e011c20a844708260d040fc8c6f0ea605fc0c48d4f04463a6c6ac8d24888f01bc03688e91a9e33dc1bc86bf083e1a746d04415858e0b6406d80bf017a00841fd83fd1af61054038806d1e92366c67b923907de0fd42bd869d06b61d1a20acd85008e109c0e282c701e201541a0924f18de353c20a811486831e441a092de8613044c0cf82c7035a3a3c16c819d198a052474680db038a096407880af002a11c4277830907f60ff46ba844703f605fc0c492611d350c2616c80db038a015401181ff0f721ef420992690eba01bc03685a7061235246788d75054a41f2223c1c501e201543dc841324d201bc03688c91a9233c419e9086882b00840bf8181235233da209c7b90f6a49a443f834188a604b20d6c113033e0964662819d035a380c35a8341099e0b1c31981491d1a071407880150892361406e841300de01ac6a491bf1945104e17380bf017a01543ad8785067a) (ReplayFast.packedGroup 6 0x3cbc15154bb80f252ea2e8c5d1085e532e0f583a2a9930efc1c554c7815a02e418b54c587762d32a5fc0c7297d530e17582f10d09530617582a2a85702c4a15475581861d52a5fc0b5062d527e05980c7293d52f60f19238a97710cc01948199d2612a21e8c3d10d2a206c40c54b9801221faa5bc0f1025952d618882d2a8f710fc2544c5198a2312c2d58c5c8fe31fc419a41a7834e1cc22b0c805114e15841c5475d8eba51eaa59c2f904cd49ae0cd81a102a941de29c926a97ab30041dd8bd490d30efc20042af90d21f941574fdda82a41dc952420188ea364a0d4d13503523f720f6c16707c6080409981eca92f1c1ca5386e4975b525c5d654b1877e2e5aa57c03900cd4e461238e8ca437505490d838ca17742ec80a827b1add298e5318d1b27223f92a56c37302121b92a55c591112d52a634486a10545529e19494a6a90f018405f9486a62301349884d5583d2054a531ca631aa9529e1958032a947528c36154a585f6099aa51c4fb09b21af2a16c6e928590b1e37482c6a17b1644a514d71a0ca35c413a90bc975b2f7c1e68baca94713bc2f754a1877e4824964838ca93f13ec35f4a6384f609bc6994a3f94c6294c2d28a3ea17f35cc85f827520cd06f60df81bd040248e2a4ec6e306dd36361df8d8d07192e661df83c51731526e1df83889aab41349c88d54a9330cc4860477b80ba1deaa4bc3c5077e2e7a46cc7fd11b1525608081030dc93c761058f1ca927521482682791aa950863809420a9230df41b7548f863a0c6c5cd49dd877e27742d589d0a91b39dc9585205a40a3c7aa45c7310b3612a2a44c25f23a901061138040a90f017c05e83f506d9521613b82811a65520e59f83cd169d4f2e2cf87309c6b38d49e55481876a022418782cea6d309349b4547f926e0cd29f2c24d27c951f60b78584a8f71bc462a5479816602c41fb5477966e09345c7547585de0fdaa39c3e5100151c62ac871ca8df13dc3045425a84a2312a1dd43b05691ce69cf8738a8db1564918546b8de648eaa34c95128762432a33c4490ce6157aa32c3e70d4e1d22a08c3af02de50424a7c31b129e150c290811124014f869f08620a5eb16c497a54638daa159aa30c8570f7d4bd645a88b310ca45e497a856691a71ba4469545f82ae39b2704c73b1c122362040c0811165189612688ab110e479419d833502221b4c31285249cdb151c736545d8fc2207aa2dc663249a3b3aa2cc24d2831515e3518a430d7a436c35d53f9a7f244d2a2ac6ff0cee1c7aa29c6f50df6314aa28d4250fd94e9618d93a4a2031bcc27f85b122024822a27cd9b286e1732a25c5a128954b3612692cca89b20ec445544ba4661b6ca1f544984962bd2a23c24d060a0ac2a22c6612841510e37f867728411b26364889e8c4b11143125441996248169029134a87f047c2ab8520a87b1bc4939543b8fce2232a1cd077066d18de12f8636a86f47dc2728d9aa86b13742e654338cca3b3a748c5a31d22366aa18c557221950be052846ea85b1c448bd87389cdb1bb4736542b818a13eaa14c68d0b464692a13c7030e9150968f98566a4331b7490c5423809a06f2a10c37d0e3d507e18293a0a83b02d42e9541b8b46290a8ecd1d90e2122960dc88a5037950667a587f7066a1b443658ea2a82f0c6c377834aa82b0c141ff54138e0a0e02a03c075003e501a759d0631d6635baa08c5a1023e482e905843d0379503e2a38b6aa81b137426f91a4a81713742e95409a8122e1c2d28b7ea81316ac2d48b76a80f0e8c1d280772805501603a807707493f167e291270bca3f227e2c5df0bba3f127e3cfc7224a17848945403865a0cbc0195099a1324fea7a5c8bf1e95500606385cca7ff0e849fec67d0dc94fee1eb874aa7f31fdc2c8872ca7ef1ba470a53df8b424f7a9fac5470a9630ca938c05924e13cae27e86d51e554fce1238334a7e3138c8e04f2b9e5614929f7c58d17854f7e2ab93dea7db0c9c1f283a2a7d70c9c1f283a0a7d3225c40f8404a7cf14fc42d88669c47388c36286d11c294f9695893e3a30622d43698d60a7c31b2c9d753df823e149a9edc11127b3155c7ed4a2f945e3f6a9e9ce0f1d9d36ae2c98daaa79f19e4361456589fe15929e4c55727394f161e2873aa78316342c88c5c936b47944da53bf849a287a9dbc7072767185c3724c518b6216a462853b1a76231742c78ad8a763162c2c98ad4a75716345c04a5f8b42297a842c91f21094ea637083a0a74f4794443833926de18929cec5990a0a147c7ed939388664e0e028844aa703044464e4e239d4622ac3658e22a6eb46bc32c536f888a044429253699c220cea9acc32707c20e829a4c5950b222b629a1c5910b2a2b6a99fc1f511f14c5e2c88595151d4c362cc850525ff014c0278524a5eb48b47d6c1571f594bbe1e2918ca5d30c148c652dd864e1c0437252cda3ca44d2960c6bb25430bfc33087618ec21c3a93cc2ff0d7d496619383a8a4a70f149c0524f90e620c2920c887104148ae1078970a10b05dc84283a4a453372c29c8dd2a44719dc37f921986fe1c7a90bc5ab0e6d3bce30686f91de5485612691f98c1a1bac95051eb86361be43ab51e7877248a28ebce0f0675474696e86c2a39f0c9c3838372a39b0934827d04f22dd46a6392872ca34b1bf43a351978df2198c95b50958dd642528c2c4e70d1a))) (q (ReplayFast.packedGroup 6 0x6dc4d5831b226a385412281110702018402f814b03de101422dc2ff14c50f263828a2a86b7166401281d70dce06dc1ad83c906363854088833d03de1c2c02f907c8793286408983c886b7009450c81d7036e16441ad43c9aa361c144d243c7922a3e7c4e8435b8dce286438888bf104a101445e887d0bde037c02a840105b6075426186db0b4622d43d4880506b621fc3b3858102ae044c1e391a3079239fc6d5803f00ce31c475143c78dce1c4445f882508020ee42d193530dce1c4445f8825080222d43f786db0b463e7c4ee83c687930ee42d19353125a16ac48a435b93c623820ebc0250b46286436d81d712d245bc45a88bf100a20941ad899712fe16944c283c907724d4a1e4c3c91f3e166c4b68581064639921e4d20d11f90f0e031805f1e1214e4872435b943216ac4bf41d78e0a54a44bf4025943206dc37386d9018202f402a8711116a22f43f7880510fa54d40eb833d0e0e1c142e9802512e623a45008a0d11a60b1c34682e90d1e1a1414485910bce17a427981c70f021eec40a81f9079e4aa40c08eba804b1c143738711117e209403083c3004a0f241ff82ff1ae20d6c83882751afd0f2638286e70e2222f443e94fb125a07dc19e88b310b222d43f783c714a613fc73685410396497c22d8791077a54121e3c6db1f3e166c4f689672316258a012c6e70e221c141e181f7117a21f4a7d833d02261b6405f80af002a008c46982c707920efc1e3868d08b6009428189090f2a140447a45038db63e7c4e54025817e02bc00a802313ae00943ca8501860a091c18b824f2011116e38888bd10fa22cc42c88b510ca162c27f8e6d22ce179c2a0806d097e49c21e1c6e70e2222f443e94fb0dba1b6c4cb88fd11a60efc1dc896d075e3e7c1d1945f1309075e08989a5129a075c38186e70e2222cc8bc8113196228920ebca190dce1c4445e887d129a53eca9a88b310b21fe445a87ef022625e44d28a1d11d60c6c89a8e1508ba075c22d81f7917e209445e887d03ee17b406f840483af07c409483c3208e075a22ec0f10a06150222dc0450226018c0308055022a1e1c3c6876d00ce116c29f8d390a024afa22dc45d08b64dca4a6c1b71edd239e1d783a28e13127434141b7a3fa25340db88e72a3e54d406080bd0ba6286438586e700c2017c7ce81130e220b1c4698a15116a22cc45e82e90772162c27f8e6d10ca216443e89e11a76459c2a0853f0bce1c244d28629068635246a051fdaa76547a7bec5a11ef92676030805f212e0d0c796494d8b32291c05e8599133a00844a64e0d8772234a524c8052a6528d605e805f00420de44f083d502ea083408f814a933b030405e81b70ba61b6c4ce49e180c2017c70641b791ce25e4a8f8a192a7606dc39f86e70e0a1c4445e887d0b22179c27389e1209e3b6c08982471289278627789a4836f547c50c89792a76239c36d9537036e27842cd951693c306dc36d80bd004205d44cec5990b0106de37387030e0a1c4445e887d11661fe445a935307721d042c885e70bd2037452481b710ca201436c89a7133a459c862849d05121a2a0dbc72710b21fe443288050fde015418d834b069a097c51a89e109fe459c96892a9254a431429f82290856131c02282df036d36ce0318d950c6636ca524c9ab23fa2922a9dca192a73151ca9a5537817a008484c8e5d02ee54762d08a4691cf2864a9a85a50b4654740898a1491c3238464a8f9f11cd54d60898a10aa670c741c55531aa422862a8ec6db2a3954be191834aaa5b1a34163453b8c6614ea040c8d30686020429e552b80be0d0c78755298b56265aa93c3b32729549606a81f92522019a51fd523131528ae50c8a3f0b5616a451555238dfa5486089951aaa3f28640898f8b13161bf4a8d551d8b32545ea8b8580aa3728442d58a24aa3314cc7f74a7394e616ac51d5517817a0084523894d8e620ecc0ba4025818200944eb894d053a439aa8ad05d0a7241921b9c06100be1b8436c83729e571fbc394831d0eae225c2c48f2a94df29bc31c55138a722302a88c32307760d2aa87c3110d7928660898a189dff0eb477f518786f2461aa52c795053a4ea2a3ec65329490f4e0e683d2a87f166ca3e53dd8b4250fa1a0c3ad068133960678ce4931b16644c651758e0245d2680c0711a011d6e02c875aa08f070c8234ca7838e329a3a8c06d0ea1353e02c93dc95ef122401e80669183353c23e91bd118200440018af6aa1b163445546058b2e1812a85c6fd0e8e0bf46cd550989f253f2a83d4571001541692e815eaa0715543b84f7f8d4a3dfaa80c5c30f2553fe1789122a9fb0f7c1ee80c8a1eb155487a46058b7e1812a1cd43910d153ee0fa85930bd153e62d488a2a9ef1a1464c865e8403342c6c382011b5d501e36d86dd021d368e1d7807500ee02dc05c8da3280d53d62c893aaa9e70efc5a854f1a4ba1da2a77c1b52116052a3aec6e90eb9194632886e4a9db168c30154eb83d60fd2a74c4d309f5539e383865aa9cb14142849238a9c7076491c4bd597aa30a23d1c5ab0f45538608f820f0aaa180c0da87430a41537e35094c30d7d5376952858d2365536e18e94c8a9b30ebc9e554d7823e23caa6ac11111e53f761238fdca9a716442c68bf4a9a31a6c34254cf8e6a4032a66c2892189427e03a8077074d3fd61df94148c77427c31d8ff49e5f) (q (ReplayFast.packedGroup 6 0xed40d9508385f23d4283ec24d130940c6372865f246e40c282bcd250902408a823c01b251940c617c902f86c60992808c24b1309402627294fe9fa7139426e8cc09f8f0794a654fc584be54ba6a1cfc51a8634aa7e2cfc504ea09c48054fc59fe209ec82b41fd8bc207f27d8c05701ae0b5c3c04f399fe209d46954f2d8dd24f92102c20507b63dcc21082171efd3c8e8d290db23ed3c862aa8526859303c40e282c89e1f1cbc1674ae584962b92785c0510a3d3c261e6832307113bee14e83a507421b840858cbd0d113b7630994d09db316842924ec18d36330275dc1890302379275ad0e50c5e4162613c6db29392eae6138bdd079a2eaa741c6f904be544273ec4d508d939ee8b583bb254d1b262d4917923e61b2439b4e75a9fa1d2a702c4490c3d23e69cf88f89bdf37bc0c381811c0937be6f781891e7139ae7358dca9cc7398c6df4e719ba239c40c18e829cd339a40c18e7a9cd739f40c18e6a9cc7398c0c18e749d47092c1248ae2920f241c0644e998076019a74bc26b04ce0d7c91b4e7f806e0212096c0f9025939968d88d6a9c1b10cc2254e0981f205826f3d303054508ae26e822a9b6713747ec4dab8ab605da6b8c4370895352e98191dc88131024398475985b61d626a0c63f0dc934ee9ce858498e314cc2a64a73806e019a534c6ef0dda2eba529c59d0aaa0554301814d0a420de4526c1e91d99248e2ce89229493150c7514a3f82ea28ae00c8a2a94770c8c1c54a3580de01b46f34a2b805e112a506c031005e5262500c1c5264e04aa4fbd0c7277927b65628abf0b522af24eec0dd26f1275e7e28fc693a308e41798264937b12cc15a49aba49e1a4a4d3c4d1098a179a4cec4d10d31265e2cb85bf0b01264617d826a930b261436393e0930b4f8c387497f8b4a40c24b9c5471c11227644e920892db137425446578c26195a1ecce930d3e1a0a102c20507b210824b4c5951c31258e1d892fc929b0c8c2c98e7f07761e9c943838a925b014ca5d4915a3ea159a0d4c6f5035124262b18f529207076403a80e924d923f60ee9256834306840bb48f5a46e09a2476c64b0b9d23a601c80f3030203540b094f100cd2386476846f285e00c41af82689193074c29894b6902b1334808478d898214cc8084789898e10ac22f475781e6070c0b042418546090434147098bbe07246a545ed820a32f22dcc0390f11102e20587308a77074c9b545378bea4cda281c0e509a6498400e84a88a03479c35f44f38d3a1af21e7ca49103d0f2634e8684878716642dc43778aae46821adc6ed197102064bc802501020d6ca9a8a1902260ddc5128543022616ac163868d07850dde1e4808106b654d41bb8543018202f42e98a19028e05247ce85ab2a5a044c030805f0b560b1c2798efb1f6235041e78e9689e7018c02f86331b663f4c7908eb5079f0354464803911410f26012808106b654d42a18a190a7a22cc8bc81130dda030405e85d300c6017c18d8f9d0e4a16ac39d82c70d1a0f0c1e483430c663c821e4c06300c2017c8418efb0c6214dc3ab43c380c601847038a1c86ef150c50c853d116645e408980c1017a174c1e1837714490f0e2a18a190226289429e88b322f2044c030805f0e760ee41b689a486ef01842d583770e7508a63098794836f06dc50c40818102030405e85d31432018c030805f1f3a1c941ad86e907863e2445991792a6a16ac39d9149212e3cb472f899d05ca14dc29d80f103a204ac114927c878f20bc8de812c878754ec1adca191f3a54d42d5835a81033e74040953486ef54ac832408186ee28ac4c580c1017a174c04083c3149a030405e85d3078e13fc50c86f313161c94088811f079226f418d8c9d0fda45e48f987570e6e459c305868d0e110f1e031805f078e3c3a1e4c98b018202f42e98a1902860de49e383c91fbd0f1e885853321f50f0e040914f0de6286408880610a8e425c1388ec081031bcc4c58a1900c226444c2854709fe425c04089690786047c47e43c3930a286405e802102fe05dc7c8815912da43f41e343779432030405e85d300c6018402f85050b321604a98898b07861bcc1bb89910a8e452484b8f2d0a6e02044b48f7d11fa28d41e3d1a3205e25ca1bbc02514320d6c37985050b3216040ab8111017a018c030805f0042151c8a490971e5a14dc040837702fe13cc0ba83831c2a234c19082e503a2169c9af83ce86ef018428285990b0202f402f80211efa05d448183271c1a0dda1e1c98b0a0a2864088802512fe28ec1e18915078e075c18e93f687871ba4282897f0b3216040ab8111017a018402f802102fe05d452389f703ea36ac76c83c30f4e269c18c91791e460dda279ce991b550f0ea1c8337078e1fd43d78daa804b286451f8024836f54844c5402594320094a9c8025036e1b6c50c83c303ae4f1a1e1c1b7004a150c02f83c32346054ca0983c99476286406080bd00c6017c53985d31dba14cc7e943c3804a1b6c0ebc5431ef9009601281d706b7262c7c541d7804a28640eb95231475075e0eb8025143229cc38281b70e0629a436d8381137a28642d28a4d0b4602fc05e806300c2017c1ad8f0b20ba0d0c1e183ef1f3e4f1c8d18fbc86b7018402f853904be3bba0ebd523143100960db8f6f004a28640eb85a52a69075e1ad802503ae0f243738711117e209445a87ef0e16) (ReplayFast.packedGroup 6 0x34ca538d1cb03c60e82535c2070c0528cea4990be940b07942b8817893fb0efc1e28b9a938f042c0ba4911878a52c22f5cbf317820eec60b40c1940a50c42f580c113f917ae26b871d28e250ac48840c1940a50c4505855328622814505893b01821b645168ddf0b821bfc38086db0e5e147c8c886830d121a3435b85eb148e471482394a88bd745a451982bd04fb17ac6a1827d04fe09cc69845eb9a86271c2f54a338e5e147c2908051022245a49708a330ce6350a519ca71192628cc5358c44992729ac5da4a71981229ae3338d4294673c7c46b88850fde32745b8895115d128b6a6186a10d79282e26b942b0ba5281606094310d861aec8e8869f0aae1c7436d893b224627f43978609235a174c0f28d3a93fb1cc4729859d235927ce392872917d527c65b792a917c927ae2ca862493cb0df41b649118aa6174a0dbc56f1b65030608981b7196a50c451280c10d8627940db85590e5e0bfc38e87230e021f644d293a113e503060db80c1017a50c448885d50bea455c4c64911822624442ce81b6922306dca1889e5002a1cc4651891113d6296c6d849eb80c227ac79e89450106395c65682791c4927ae51289f3017e02f403083f513960efc6bf907104f244b2488ca25017e02f482983ab238a0ecc4d289cb07f2251448883cd010638fa4f2c5a3286227940898a25142216c450a49e5836e15642cb87230c06050c4ac41b7a86206da4edca6b198926be37793a4870f0e1c738490780e601dc8d540058ce2001247cc8f919612346170875a90870eac84f400580ee3b74002475fa3ea15aa002c005017600ac23745878dba1b8432a44a18b26436200fc31d28710016002801f1085093e2508e60817337f479881871ce5007e00f87012889007e3309431003e02dc05d80ad0172241c4f2801700520fdc2c39355062e093c4e3458793d601e403a875f0b0e1b7c32d475f93ca007c05b80bb015a02e4483827913e20fdc03c807700ea1d7c7a790452086158c4ed89fd077626ba3afc9e5003e02dc05d80ad0172241c13c89f1271201d41fb8d4d00ae01e4039806911a23d647ab8de51d923d542648483019a14e4170875f0f1123469c489e5017202dc1fb8279003e02ec056890700f223448368ef120d6158c29c8a2c93e302e405b83f700ee01d4824907111a23d6a4f2c66120a60a3405b80b90cc2414c03b807528be0f5c90c84f0938f09e4140827f1fc527060fa93e8934301dc03a8327239526562569060931f061c6ff495b9e7639aa39cc0b9016e01fc1f7407d8ba6165c2c2400580ee01d4002873900fa0f9492c407d800a01f433380b9002e01dc01480750cc229b44f29053140a099c12a898f04964a946748d171a2a1fbc1c2827726f91ce6002807d017202dc33087390cce29b453889e520a60fd450283bf0172005c014826704aa34d41398d1c8e73001403e8667002e00a403b8075064e472c12b8e5b017202b44c7895b049a099c18b85eba7363452002c07d0bd6399c4ca862f000a37b2227c3cd24e5001653889bb0dea02e4014826d00ba02dc03c807300d201dc03a868d0cb6001437084c709e229dc1d48a0513ca0f1478f8739194233bc6a388df0306070c06782df104a4b7ca0a844e932b02e4014826d016e01dc03a8d2f19d6196c37084f11a6a29dc1d488d1870a271c4d083c513e1196e03c80770d1101f605c80b700ee01d49fb807d0cb61b7438384f08cb7184c03e80b90052198432d902f0cc2196c03e93f727fe1c7c421c673144521060c181fa878f184ca73428f8056005c225407da7ee17ac02e807900e601a403b8075132a27049c483c713d635344688ccb1926334c6718cdd0ac6133421584a305c2158c1c288431082211497592630f0a341c0b1807d001e0a3a4f5d38d2825234633089c113d64e241e381d10c52017403c807300d201dc03a88d11b3e32b467d8d53098e0e141708a0b105649d492e927702be033c0c38d110286331a505c0791b3e10ac263802b002e118423a844b1b11234637f8539271a51c451943c78c5201e403a8d7919de234466b83c71afd234637f866128e202ec05b85d2878f072c07c8539078e23424f5c6ff0cc21c7a4e0c6ff288926564e0807500ee49644f580170052282c4ca49c193820e0453bd45f051927069fb8a77132a005c03b802900ea270492c89eb141709541258d1d19d20e1468b49c1802e00a44e094991416517c4f58255079a092c68e5499878a3592a2fc07700ea517a9aac07700ea4d52a2fc3ab07494fde3308fe0a65b23449968d068bd717ac9fb4fe18e061a8c7f05413817602dc2ea53ff817202dc03b807506ae13c29fbc0b9002e00a41338d3904e6095469053d5a7aa0ce27f6c69d1fda0f229f2c031005e0cc29d9c70327654f8e3389010a7c30a741d68341278f0b449cfc0e324c11ce61df873910d14de62c988969ac335843698622a6e715ec8d3536b84aa0a6c167535f84922bca998c24915dd4c9e3698334a5fb1d8c44a52bf8d3a3dca95ac82910bd4a9e9988788a51b4ad484a527d853a396a938d24d0c3d49b63069360a4af036457b51fd89f247f2927d0090d7547f610c8608a3cf184c34251a38496523231bc6f90c6d43b64c889270d793c468338f11068643b284cc1df03b242628b5c39f0ed64ffa8a7c08905a5442e394918ca18f)))) (q (q (ReplayFast.packedGroup 6 0x36f46e0864b0c8a09ec6e58dd71b86133c821928f1d3211f4470c6b91b9d1dee2788dd5192203546e380c50ef636f413d8dc31b8a1ad46eb93131b96192c470531383820ba426793130a72374c0f28db9215a4e96036875aa627353c70b806f215f00346e084650c524c623bdc4f11baa324406a80c304623f9c9698dcb0c5219146eb84cf18e6429c6e444f1992203546e381c1018602f405b84f11bae4ecc13f8dbd1b8a08c44f39307274a0d7c1a9833d0c5219346e586e509061dec6e981e51b7242b492f93130f3246f46e488330eda3b24033850d000e22e42308dcf098e42ba9d9d113192113c664884f122270a046e1464f84f636f2278cc9101aa444c6dc81e51ba613442788dc70382030c05e80b700ae09fc6de8dc50462279c3bd9307067a0d7c1a98dcb0c9e1b940868ec91b924bdc98994b90ecd4e96061865325a51dee06a81c1090614e4266877b11820ba416d8dcf1bae4e6e35b8dc2a22713c464893a51b96133c9cd9112a74b32449d2939b84624e6a9d2c4f11922444c2658dcd0872466e06291c0a22703e403681c101861dfa278cc9105c60ba416e8dc11b8e370c278939a9fc70cf413244f1a48a0f8c88941258472370403782311b7a36dc9d282f90a72374c0f582210c523f8c8cd84f11b9a04948e8cdcf01d6185e13d8dc289e302d4131823904760be40f58617006247449d9933b0af613c28e8c57721cd466e6de8db70a72374c11080290046032426b84dd1b9e373464881258856017401d930f1a9220ac09287529fc708c46de91d1047237041188dbd006200a40118ff31b9614e42998dd31ba2139474f874503d6466c9738fe301d94e9611c8dc1046236f4018802900460b8c6eb93a51d3e374c29c8dcb27ef194c7f953a585c6375c16b8dc323a2466a9d1c1e702694e6e13f8dbc9ce339c46e0538585b60ba49c2538985ae0b8c9c2cdc31bae03ac26c931aa6fb338c6dd53398a6604ac6e881c5029236ea991c2ed260e09ac7988dbca6031ad46e15071a0e2370a976c6292602373c1798dc100de0bb46e182fb1bae016416a92ed10fe21cc3da8697018e030c39987351ba6174c2eb85f91b760ff40ff530185e6370403782ed1b860bec6eb805905aa037c2628ceca5d7074402c8343001649dc9459293001e0982005c00900164e8a970c2d505da0bbc6df8dc7044e0d0c7a3c2610f8e3d1a90cc3fd10fe1ed49558817067a0d7467a92fb1b6e0e0c6dc875b1a2e03bc82451f5838a071c6db83671b8d4746648864504fe37528d5c5d703fd466e0758dcf22ae32441388dbf016646ac6e5919b04cd46ae0738dbb19220714037805701d6373c06580b5016211f446085391d32374c3b3876f251e21fc42b904305c6371c6eb87452602174a8cdc031016a11ba8abc4bf098243666e689251b9542fe2068caea147130c8cd407d83d61d1433f807d0ba9427e35c8dd4a0e31ad46ea506d9b7604cc02b80cb1ba205541ae83591b7e371c17281c710fe00043ea5053870641260bf8174a08b071c16d887ea08701bc170927682670504099902f827a37120a0c1411b89406616c82df1b864c8c6e04fe389b21d142fa85d29f4712fc71fce3f1b9504ce25e8c9102aa0d741b083551b7e04cc13c8dcf1baa13042628dcb1bae190ca174133826603ac6e18c9102aa3d661ae8f5584ea36fa099c13300be32440aa835d06c20d546df8f551b963d5e052918e9eab12f426384cf1b9a375c03c80c905e23cee13a8dc29e6309c4778cdc506ba36fa764d0c1214539ce35a8dd69bff037c27a489988fa32422d6ce611b7e08c406f883d109e226493a8873099e017423e84f50b5a18a498c92d31b820be49768dc703a236dc1348ded86ba37122d6c47d099e22e498784631bda37342d68dff1ba5331613c827f1b7e279c6de47dd85c61f7221fc2eb062e0adc14e843f1b7a36fc1388c90887f4c6411c82eb062e0ae436f86db0d3639cc6e78cc5087d39c64e8857386ae371221fc2eb062e0ae421f87310ae639c406284a89ce34c6436d8dcb00ba1a6c6eb84c50c52018473884531b8e36e4174806d039a1a4c40d87851d7303646484e738d721cc432a8573233139c698f8e871fa61e4a735c33d1b82421c6dc4e6184ea324272bc6b31ba938fe8d78dcc9bff130471f889924ea118421284271bfe372271fc2dd09821a4a6ffcdb30af636e493381cd039636f46e38db71bfe09bc6df4dff86ce37f66b98dc49bdb109c6e4800d084a0b7406f84c100ba1e14955881b25d61a4c31486331b7e499c6de908f1b3f4c646e04d8990e61a4a6bcc141192212046e84d73827a36ec0e1908b1b71354e7e195328c8319049c24d4d876a02240df4d478a423df44dc4d4381923dfc99c87929a6334c46c3847d227134c623884771b4934be2f285dd1f452eae5d58bff07762f4a5eacbab078a0efc5ce4bad975a2f5268ecba9079a2f6a68bc0d503f129c61d68a709a23344475c84af1b9d344625884ab1b9933ee1fe8ffa99df19e435d4ceb8d361aea674c4e328fa194c018846e99c713042f2847909e9234603788d099bb3b7433c4cd38986332e2ee87d4998f0adc76e4cc5a8fa192c35d47d581b21f52656d319260e0b4232bc69b0cad32864168d4f1927004422f427384e6406483382711ae509ce649827904e6346a649cfe504fe) (q (ReplayFast.packedGroup 6 0x19406486510f0a21146e9877b1b9a158c251842b0d5d1dee6dc874180b619fc020c0411b8119463288dd3099a1abe7f98dca8ca301947f98dcb0982373c27c869d0ba516ee010802700ca032c75c80c909b2373a0f9c1051b7207341878dbf00fa03bc010802700ca375c32880cb1d7203246e784d509ae134c6e58dd31b9a18cc39a85630b7614b46e881f3113626720f9ceb91b9e135c6e984d31b9a158c04e926310e205842db81f3027e36ea2ddd297282616ea328cdd70ca204146dc806d00fa07341878dbf00b61a649558873005e1abc6e987410c6611ac6e547418e6a01f44ce46af8d3200bc7b68dcb1b8a0c3c6df863300b604146dc806d00fa073493b928f24ea35e49d28c908d33133c26590d88ca3375c1878dbf00b6041401786510e061a6426284cf2546373a34cc6291bae36e40e6806d00fa4aac3c0887324c61eec34c87351ba63f4c0e680ef0042009c03280c90baa174c2ad85d7043205946dd83bf03fd194608481070c261b92187cded0ca101f616a802d00fa0c3c132432b9b9e03ac9d9430f8e82375c3578dcb00fa02a4077802700ca0cf4195877b0c52191435486ab061e3754084850d1b6e17546e9853b1a461e646e688330cfe4c4c6e0847b2712373a3bdc07d05aa00b4133474180fa0b54016826505d21d046e346af80fa1abc3bd807d005e0ba49fb8dd68e8315cc03e46af80fa0b54328c02d04c90c3e326865080fb36fc16f8dc105ca371c187839d0d5e0b9c6eb80650e82374c3a2807d0a1a17523a0cdbf05be37041738dd70cfe37341728dc7061e0e746dc8383015203bc01785631a0e1e9442284a308564fc46e5430f9b7e0b646e18065004e0b543578c9105ca371c0108ce71b76032480c8dcf05be37041738dd70152026c017802d23ba0c3c1f78e8706561d143a086a91ba604247f98db72a26372a357c0211b7e40646e782df1b820b646e182e51b8e0b9c6eb809b05aa03bc03284e51ba61abca4983f911fa0fd419e832b1b760fec206867d0bc252b41b58a011b6d524e1738dd709be37342718dcb085613946e982df1b820b946e380a901de0e0c1ce8db90ac6341c3d293fd908a128a357c2e70d5e375a80cc2e71bae019426c9018a7134e2416f8dbe8e831d049fe547d8e8e1b64341532383aa35cc1ac8dc6a61300c423547c18392428a131c221006218a4984833d04c636fc173826119221f043b3918f1b9e3ae457b90471b914c26016806502693e8e1fb86978e661a5a7a3c2e70a7218cc7a34f31898a133c2658dcf1b96373403c88c29b3f370c17d82811baa1914674d2d30c9d00460e880591d723e8c94e8767251e20a43c7812b001200447988dd719d2372c26088b9208618a46cf529d9d722bdc6e490c100ce11f424a8dcb1baa192c2354fa383a2016475c8001000e000c01d812b1b7a1e649349307106618a445c8dcb0ca6375c798c4c505d249da6a7cdc703a236dc0e388a1827a36ea32cc2f12539169e06a806688c7113434686b90cb10d9e23e84cf0b4e07540e981c91b8e36dc6dd83670c52118a1b3c47d099e0d9c231ceb9027e374429685dd08c50d9e3198dbf06ce249a2d3c47d1d72133c02e82e300de1e043c291bd106622842d386331b7e249c19e93231b6e14e4649853a8b4f01bc17184cf00ba3ae43c2883310fe1d9c23e85a69143017475c8785106621fc3b3847d0c52169e98488b889e30b8c14841e79a9e117a0e0c7c90ee90196648806509e2373c0f38dcb018a1224798406589e2373c03281e71f45019664884f11b9e3ae40328dbf038201b400080091b7207840f18db71b8e22842d341c180ca36fc0e0930184f237520e0c1c11bae01946df8275260107062788dcf1d72079c6e580651b7e016c0e080c505ce49dc9478af71e6151166e194399ce637528bfc46f124a10c48818dcc83cf13c46e780651b7e016c0e0917f1b6e079c0f081e903b6371c6dc8dd31b760b9403680dd192211f485153a580ce001c230519d88e242e28bfc4f11b9e13040328dbf038245fc6dd80dd287214e46e981eb03ca371c6dc90ad05ca0d0c9d24463a33a118aa1cc4f11b9e45fc6dd84c101ba2304648517f89e2373c26080651b7e07640ef81dd192236e46e98dc701b214e48bf44f189e23242951d18f1b95455e2668dcb09a213246eb8dcd087211fa278c0651b7e455c6ea827509e1455e032907184f236fa798d3771b9139c633f8dcc998f035c648477b8ae6371a278c6b91b8501960e080c3192213c46ea806525a64c641358dbd20e2370419e827b1e62375c03782e31b8636dc6e283570d721dec6e78dbb22ae03640ec90ad0eb501962788dd51922015c0e086290c8a192c6eb8dcb099e01946db81e703c207a40ed8dc71b72374c6dd82e90e6a01b406a878280cb13c46ea86451bae192c6e584cf192239c40328dd303d6077c6634e7189e237540618265046236f46e28e710cee0e02738cc911b8a09ec6e18419081a331e3bd8dba80cb372c29c8dd70c52070419e812f0f3220cc989846500ca0034008875b05d20b8c7388dc689e33244061827f050236f46e28dc313ce4b4c1ae83571b6e13c46dd8cc7254541c66de827f04f641c2a09c871105d4ffe4708dc29c7f133c2658e3ea62714e4231477b89e2375464880d51b8e070406180570ef60cf44f389d104d6) (ReplayFast.packedGroup 6 0x1b9212cc02d04b1103e0b28dbf005a371c2078429198e370c176825984b218a413344299b8e10a40f98dcb01de01046db840f0a761e64419926902ca36fc0e98539021e36e4085805900fa00b49459043001a370423282f30c52088c1368dd706e21c1439a8a40885307cc6e580ef008236dc207853b0f3220cc93481651b7e074c29c805900fa10a49459043215d10a60878db9021a331c6e182ed1d2e18a412c440f82ca36fc34c8dc3198e0cf40208db703a600b413492ed04c905967308dc303e6372c2078dd70c6610a40208db703a614e40878db900fa01940b2806f012e002c6e092eb067a371c6e2840d073a0fba214c1f31b9601046db80ef05d60bbc6e08dc706861e9429d4165992239846e181651d7210a46e7440f9cc2370c0208db703a607cc6e5853900fa03bc17885bb105a088e03780711ce237020b2c0411b6e01f40e981f31b9614e4077882c821f088c0b28dd7021e36fc0208db7039601b40f98dcb00fa03bc010802700ca0bc42dd840f019203ac6e784c11b8a41dc3ad8dd3067a0d0c85f8dc6881f05946eb80411b6e072c03681f31b96016403e84bd09be139426c87851b9a374c6e78833085614e444c845e8447370c087829482cb043c6df80411b6e103c0b28dc3198e161c648834311fa371a0b2c40f018e07cc6e5810f1b7e18cc0208db7039603bc03282eb05de37046e3822725c20e141a18f470a6623542c38dd31ba21f0c75c925d1b9e088c0b2440f83e6372c0878dbf0c6601046db80ef0042009c0328463081e032c75c8cc704b203246e78dc30686135c2698dc71b8a374c6e6840d26ce4cb2207c10f1b7e1dec0208db7021e36fc2c38dc50686371c0f98dcb099e072c03e806d00b24aac43984630c660194207458783e618f46e5446383e6372c267810f1b7e18cc0208db7039601b403e80ef067a1d6c12cc1f31b9601046db80ef0042009c03280cb1d7203246e784d709a6374c6918dcc821f00b40878463198e09646e14463821e195401684630b0d1a5e26b85f50b9919560f98dcb0042009c03284cf099a13046eb8dd31b9e0bec9828d9f1921043e016810f05f219362b9826486571d1499d410f821e37541958eb9198e4ffa195cdc7021e375431f8645065607cc6e58dd70c7b133c2c3c0411b6e01b40e583d381de01f43ad432b83e6372c6eb84cf008236dc0e5806d00b201f4077802f005a0cf434c8dc3198e09944e892df018e370492e838502ca156c873410f9b8e055c0f98dcb0082008401380650cc2043c17d83d3097a130419580c887a701040f981570cc2043c17d85bb0c9a18a46db81cb00da372c02c807d01de00bc00c8021004e00b403292ab0f0a1e0440b8833237a1a5c29d8dd309ca0324195847b08c210ac6e683d30e661754286949704c90f4e1e9867f1b81043ea0385870caa1b7c087430f89aa373a0f9c0411b6e00bc0f981d30122374a0f9c0411b6e07cc4508dbf1b8a0d0c6e38c91061e1f1c314833d00b201f401780190042009c03288fd1cc2370c461840d1b9e0fdc1f78eb90e661c0ca0182791baa18f432186e51bae04346dc806d0f0523f61778f3a914332443e381f3067a00b432592b92226375244dc0b5238121c60208db70042009c03290db01d6371c98d83431b7d1f1e017846a83e707cc2708dd3008236dc25e81d309aa373c75c80ef00fa136c6e680710eb51e963e387748d330bb434bc02d1fc511a69458463867a09a2187c4bd03e700bc8e04041808207cc6eb82f11b860bec14ace611b7d07ce0f98041020a36e40368109020e01f41878dc305da36fc14a8469192209e46ea84632376372a231cdbf00b6133c96f8eb908c6373a234c29500820c3c6e182ed1b7e016c0828db903e601b403e869925be371464880d511410a560828db900820c3c6e182ef1b8e0bac6e0838505da36fc113807d05290c3e7308dbf192200b40838109050237546e2835d04d219246a041f38082031c0828db90042009c0e181cd1b76371c67382f919223d546e1404183e60c3c6df8109020e00bc3288dd5008211a46e54041804e008403281f30192032c0208dc7061e36fc02d81051b7201b403e87a51bae18cc73084cf1b86339c6dd81c31b8a4aac1ac840d10e61a5ca3c47a5861e36fc3288dd50d6a1dee7308dc28e830d646e246afa7fa1e120f9c1f3061e36fc75c86419b9e39846e18c91085309e484f41f38082371c0f98dc506b235ca0f9c4bd061e36fc02d81051b7201b403e92ab0f0a21cc42281f31bae10a426d8640885304146dc806d00fa12f41878dbf00b61e1442281f31b9a375c25e806d00fa016c3c28845255621cc21485631ba61384320cdcb0c661a4a214c4bd005e00642518429089637220f9c4bd09c6139426f8dcb1ba619046e64041861e36fc02d81051b7201b403e81cd03e616ec02084bd09c6139426f87851b96374c6e688450c83158c8e1404183e60c3c6df8109020e010432086511ba90a5693d82948ca309e46484041804e008403280c903e616ec0828db9061e36fc017865100821d046e64041805e07cc3578ff31b9616ec0828db900da01f40e6830f1b7e016c0838109004e008403280c90ca21e14422842b00b60194251855b0ef61b9433e80408ef71cfc2ea46af83e616ec0828db900da01f40e6830f1b7e016c01780270042))) (q (ReplayFast.packedGroup 6 0x12f4187872f07a611a435a86b91bae373c2c38dbf061232b423286490a2e373426e8dd306ce370421f80270dc9145e648847d1d720194987927510a213d425585d71b92145c2d08dd1043e4df22c3c2a5097a32441388dbd056e370423fc2270fb911a618883d288cb274492282d087a7027412c8dd50d6a375c64886b91b9e11f475c94bf097a015c1e98dbf04a236f46e28419081a36ec6e38011038e27446e08e99251e410a1e9cc9108fa12f41738dc5083210346dd8dc7038e35246e684dd1ba6336439a931510a90c3e1e9830f297d0f4e152809d04b212f46ea86b51bae1cc415c82c31b8236f411287dc861f1f646e24279813a427a12cc09d1baa238404e8dd50d6a375c13c8dbf0c66372c314892504b109e604e8dd511c218a404e8dd52632370403286b51bae0bb471d82791b96324418483671ba61374344409d813a18a41e9427985da3244111830e813b324404e806120e102760028c910042019413c827f1b7e36f46e2931b248a08c41af835d097a0d4c04e8ec91b9211946398dca88cb372426d84d51a2110a691b826687a7324413c827f1b7e4c1c6de41e785ba49da006c4c1038a11e429981e7001a32820f3c479038a14cc0f34357898211c49a842238446136c12ccdcd095648fc6e442238382019471d41f389c245fa077cdc503e6370c17682e100de47d406a833d00c201941ae80111b6e373c0778e1711a242b403a9341118648a2077c0eb05da019425e8f31263603bc6eb41f385c201bc8fa80d5067a018402b802100ca0a0413d8dc51baa36f490c8231097a07cc1ab806704463724029825886af12f40308021006a00f46e48259a97623b46e684c71b9507ce1fe876703e6203c1c18cf4844711dc8ab8dcb1ba6192c71b41f3804201943b3876d101e1eec97d8d17209236e20e0c92701d6373c0b2cdc500230cf41ae835706be0d4c6db80111b8d04c626782dd198e04c46e0806f052a374424092d711c6371c1ae8db70a6607446504131a6320a52097c2fb0c8a38ea086c43108fd02760028cc71b863ae46e780650262230c6e580d51b7636dc04e85331ba205246e2409d800a331c6e18eb91b9e0194098809d1ba64c1403086511b7d02766db8005198e370c75c8dcf00ca04c44618dcb0906027404c812f021a4c4c030862f1b7d04be41791bd025e0cf466241319922331c6e182ed20e1043603280cb1d72373c0028cc71b8619646eb88c30192372c269810d08563732087c64b2612099a086c483211901f60e4925a80833244020807d27350106077806500820bc498240ef804200a400b802b00f200146e68dd5098e372c3218ff680fb01847aa40419922370c13a8d9f1b7d009e1a98dc4804300bc0f98dcb021e36e401084bd099a131c6e982591b9900860e08dd7085236fc0868dd30042009c0208dbb20121dea020c1310382375c111810d1ba605941e980411b6e01f407781c510590706098810d1ba600840878db90382370c9a08dcf07a610a46df807d03e6372c3198899135633c20e0c429052904c61e984291b7e07cc6e580411b6e01f409884651bae18cc97584691b8d04c606383d3085236fc0868dd303e6372c0208db701de026475c8cc71b9e370c43882f105d604c46eb8dc10f2e18cc0e0446587a610a46df80411b6e01f407782fd05ee371c6e081d106864cca1e9c4291b7e04346e981f31b9601046db80650a6637441e98eb9198e05946e78dc3018e17d443882f105d617346eb8dc10c661dd441f858687a707cc6e580411b6e14cc6e884291b7e04346e9810f1b7203bc010802707a607140e881291b76371c2fb84651922118c6eb8dcd0c6610ac2dd8aa91b9e22e441791bd267237122ddc5f70166031c97391a707ba05b46cc43d3885236fc2dd8dc707a611a6177877a87a70f4c11184691bad0f4e0208db7085236fc1e98dc5067a16ec6e3810d1ba6016403e80650f0a206c12f8e611b8642fc2068fa31bad0f4e0208db700fa03bc1e945bb808236dc2148dbf00fa03bc1a183d387a6375c111875a87a70f4c0208db700fa03bc3ad846983e6372c2148dbf0c661a340868dd3021e36e4010802700ca01bc03882131b82373426e857b01924cec3408ef687a710a46df810d1ba6043c6dc81f31b96019406383d300de01c46e08dcd05ee15ec6eb85d50d0218cc77b821287a701041e98db6885310a423482ed1b86331c0208db705f2371c0e892ec88d304346e9842905e63704037807d05da370c66380411b6e016417c8dc703a21e14422858710fe1ed4063806508d236ec1fe81d1235617322c3c10f1b7207cc6e5855b0af633346e6446988520bcc6e0806f00fa0bb46e18cc7008236dc02c82f91b8e07443c28845018e04346e9810f1b7207cc6e584690a6637442fb8463234e37342ad8ccc88d310a41768dc3198e01046db82f91b8e07441798dc100de01f4077802d08d110a664880411b6e04346e9816500fa03bc01684290efe07446e3802d0c991196272874525cd118e26e9372885304346e9810f1b7200bc0388dcd081f137412cc57b09510596010802700ca032c75c80c909ae373a086c02d02ca36fc20782f91fc605946df840f05f201046db81d303e6372c29c810f1b720434085807d01de00b429d879910660964945806f00e200346e08dcd08ca18a4136868106d2) (q (ReplayFast.packedGroup 6 0x3e2445a8805026503be1d780ee83670d3429888a283434b140b0416581f24d5a0a0c6711ac504ce45783cd02ae3c344694131878a5052092c7070ce2431c57f907d168d043e114829d0d1a0e841dc942c81df3e7ca1f8fc7281502a638180a9171a22d43f787030e0e4d6c5e740a98e061c1c5e786db03ae45ba04ec1eb0ba5019614e868880830ebc0d940358dc21b641b7402785fa45da010c0ff0341004606d81e6801f0ecc20f400981ba14aa003c3810e360532001c003000e36fc16c82e70ca25112003c0030152009c0568c9100ca001c6e382db270a370c6e781650139001e00180a9000d000e00180091b96009c05a800f1b7e190426284bf1bae373421c865124fe3752007c0271922003c6de91d10012372c26184c51ba6375c32981f2801f009c05980091b9608c413386531c7e375a004c4c1099e13346e78dd70082374a001c009000636fc003c573002236dc01380cb01663244132826b248e36f413d827f1b86375407580e70c96373c6dd8dcb024a2302001c009002236dc01380cb016a324402b827504e2370c6de8dc501d6039c2068dcf1b76071401a887f24ee1d9c93a8af70042372400380030eb6097c45c800e806b00446db802701ce36ec0e2806f00da39ac01a4021804e032c05a8c9115ee019c6e4847d001f4ddc6e54009802236dc01380cb016a324402b8dc703a200846e180eb1b9e00246df834304e2003c6de40098042370c0048dc7013b32449228dbd0076009c0e080111b6e03ac6e781d10196015c13f92b913a2375411d8dc10c92410c947929c80430024648827b04ea00846de82311b7d008601380b3192209d41328dbe8013371c01380af1922008404e8dbf021e01bc0388dc11b9a08e40048dc9125a36f48e8802100de370411c80711b9a009c057892d1b7a32440778616825f17dc2314009821e0024000833d002236dc0e88027019632440978dc301d6373c244930b00cd04be087806d1b7201c46e6806f1b82324401380b50502375498c8dc50c7e1c1c1a986e50afa51ea087c33d002236dc0e88027019602cc648805710fe49dc3da927524d204bc077810f1b863724140827b1baa36f47f392d31b9618a41ab412f802236dc0e880270196324402b802100ca373c1a880eb1b76370c92f83fd194e36e48298d16821f324401380af015a00840778dc31b8a0d4c1af864f04623b22077c1651921027619e80111b6e371c0e88027019602d4648805704e209d46de8dc301d6373c007c03510fe49dc3ad87672526000c0078af700ce09846e4847d0c52173c6e54035804e03ac6e780111b6e032c648806f0012370409585fd237a37243b68af68023008403281351de21dec0108065026a00443a08dc6802300446e5802100ca04d4099833d006a36fc04e86330c5e50e204ec027019632441388dbd01ce36ec0e3805718e637242fe83d31b8100d601080651bda04d2008c1410042019409a8027192200446e7835101d605547ac8dc2802300840328135004e02d464880351bae02746e180e702aa00441b083551b7e50bc3219300806b00d404e8dc2806b32446e884930042019409a8027019602d405780ad01ce36ec0aa85e506c20d54836942f014a1d9c1318033006a019a04ec4e7004e0bfc81780ec804f009c14a8027013a0bec93c8027192203bc1408dd481df03bc9798dca81df3244087802701de238c32740ef9922043c04e82fb1bae0bcc6e082f91b8e009c0778dbb04f636f46e281490261043e04e82f31db902760308027198e324402b8065013a373c9378dcd00e2043c6e584c708560a0413d8dd51cae36f46e28dd725a64b5c4f3835d06a60d7c16e86290c7e371c6db86e503a249dc93a8461090211dc6e8850f1b91043e04e8dcf00c2019426a80c9005600146ea864b2699027604e8dd519220a04013409d804e32440878dcb0982027431486451bae0b7413d8dbd0b5a1a4a04ec02719d23242013cc911b8602746ea8027025e373c1138dbf05da192c1114227825e373c6e1802700c601941878227098a12fc6eb8dcd05e201e406442279b8602746ea8e731b86096413c8dc105be04bc6e78eb91922015c18482791b82089c6e28dc304b202746ea80a71a9e0bbc20686b5062e375c15287dc861f09e46e082df192237140978dcf1d72370c013825900ae12f427084e31ba6375c184932303a636da184c06f19d909e66488dc504e236f40978dcf1d72370c013806300ae019498f830f0bfa138426d84e3083210346e48dd31b9a375c6dd8dc7091201c417381c7214504be13c8dc2804f02746ea86b9004e32440328dcf06ce37340978dc100ee4c6c6df91030bfa09c46de412f9b9609646488dcf06ce373498788310f920c240978dbf05be1dd421f8d49067a37f46db412f85120d9c013809d1baa0194097430985120d9c6e68dcb1b9e009c04e8dd500ca11946df812f861204bc345446584b23244987882b24f602746ea822705be352435a8dc51bae353c27882ef25e110fe2608c911d72015c6e2840d1b8e353c1a183d3a0864a4c3ba4367804e019403c931b1b7e372c64882711b7a0d9c18884ed23c10d9e648809d1baa1ad46eb8dcf04e236f41b38731058609421b3cc9104e236f41878dc106ce374c2608eb904b206dc6398dc8861f0bac9cc40279b96096404e8dd51922) (ReplayFast.packedGroup 6 0x13443ee41a1a9b64b2c43481c3034134c60c08868820f041c9d14d2389e2161268bc6e11a2346bc9f886829a0f0f3439d4d03879a228a24cd44d093133f66288c6499eb046409080329083070c420402781d2009a474c1c311d10f4e01e83d2801b03740064ce381ba338a678c6f3242d33b61d68efa99d319c48d14ccd80de3ec2529c21b14a5329e6538800999309d492448558b3a2152663c4c1233929ce0668a72972b0c445ca48158a5a20523abc1810ead1d76399875c992300ac648438f8b320e3a51ac06b146905f60f0817c998b03946c745618e52158265cc7252191174626e85d0995b167ca704ca7a426515a650c5a11fad324600b8da298df0ec4a5a432986524eda5fac59121512fb6218843b0a492f6e6158c3b0b5630d2271c6830d12138c637423384a209541198f0e965703846c74b0981c233220f9c57b03e52bde027921c9083033c420412d839604b2500c2a91cfd279e0268e0c93bf078c85848cb8db6232a3c1c1d50e6a1e0a094c1291a62120423c84731b0904a609489df091a12146c849dfa262124c6c14129825244ca4d5c59d0aa618024cec6d90dc20d5a4aec2f904d5252e38988b5110a22dc711936f06cd250e4558f15110e1b1c4a549358a9648bc43b8879110a22dc77e894a91fb1b541c545fd8bfa0b4a477c8850b22252c366889691db51348b248e18aae25749ee48998b56226237dc6730df61154306825f0c71235637c8fc4889f16ac22748d18cc63c52461c6731c0914f6959853c91830dfc21148b99e2a1c343668e32914318347024469876611a244cc1f511f121c64a89241240d21562a98520908b16742a99175107f3b348288520906315547be482b8b1e0564a12402789b2009a40bc6650c1a46d4702480f8b3a43d23f5d2bb10d11fa630686650c6904a609491428f9f16fc8d241c1876207023e4c19d088a425445a8f2b1165171e2e387928f8f020c2ca918105691f0e3548cc08f4b0ebc9ca4797a49e1b0a3bfc06f25310d3e2ff929483a32ba43bf8af9063604444a189470f2e1fcc3f687cf11261fe43d286610cee2c74125860d04be1be49ea82830c6e18e41a7834b05b6035c34684cf03a20ee43f591f729122c823d2c7970fda1fe43d2837f0aae1c8a3d2cae90efe2be418d8b0d0aae44348f88b2129122c72121c2a104851e5e574877f27022be219cc31d06711dfe57494210cc2044433b8b1d0ef7092c8eb8ece8eeb097c33390728e8341041c290588daf168c1e146b1a4220d2a34cc6ef256d145e1eb851727f50a163e582848cb3092c32943338e520c8c45341a18666532407990c5299206848474653915a1cb444487f70ca5195612688850fde194e99386208ca3182c363864f926a1a12326c3bf1ab63e2446988bf0bb6209443446499cee3e22322c8df241119062a3853c8c7f07a42e9463d877e1cea30bcc471882151c619400fa3c2003a2fed36b04a116ee20b86888b733f9480683431dc916b60e281fa8b0f183437b86d68afb0c74a3f45738c8a26422b3c7030b861ac43a3452b8cc61bac9414517883a106c80487488a1f48b446b880510ca518c1c544f182ea05ec0f2857e89db01ec154863a814b02948e0446986f24d2a232c69d12ad118e26685df0a5a117c95a854c887f1fa43a5443987760f34606441989a612a2206c5df0b690f4e24687092522169a1b8c9dd24a2430a1b7c0f30b7106ee0dd804903710d9e45586cd0c3d0d867e292fd0c6d0d7e1d88e5286bb03fc0bb435b80924c921abc0a508d50d565cc8ba48677314463542618496098419d43538e061bf433c43518cee541a1a6c34d06a2340c1388fa686a309ec1378cfe869b3e6467e82751f290c3e1ce8742861350ec31042fb8b960bce0f5880085cf0a741d682d085bf092c18e9282858f2bb44a88b82852b0f5ca1b42819d823b748cc904a84ff1a6c114427986221b0a133c6a121410996366918284c70ed40dc42619c1e188a12cc59d0c1108ee47783a0847301e426e9120844f31242d58c5a84470eac20e41f383ca50d20f3c6db0dc60dc20e0c311083504a669884891b25049e6b88682824b54048fe80c8821f020c2ca90ea81531b6c0eb80a91ab61b6c36e8125024e043c38180ef239a4eaa087c1290db61b74381812701de02a40878b2b03ae0ebc36e8f890b1a0702087c0a90db61b7409381d7075e043a0e0c4ff25e904a65bc86db024e049405486e7038222cc09483c52a3a30420e0c1d70e2104a6092831b0db602a437381d7038204a482741c18636075c70a41298dce1fe41a69179245a074c0bf8128824f049405486e70db6049c5f681c103ae3e2445a87ef254a2de20e0c17f16f23df41e683230a86234c73c8cb903a604a602280f126e1049e09385a1024a02a436d8f7d023e150c09481c10b4615fc36d8a5f08662f9408f89df0b422864252844b0cde01349868b5520fa2c241da81bf05a60b441758f1c838302a409285a1024e047c36d8f7d0a8604a47c488b322f2297c36c82c719621a345ed83b3041a06fc026844b0267129c34141299f1222cc8bc88b510ca2fd427f85b119622f6c1d9820d0372055ca698566824f0494054817f0db60c8c1e681331efa150c7c48e7911a622d409481270b621fbc4028b8106b654cc9528161008a3b0a099c6db03ae1b6c2d080a9024a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5434e8eda86431664816431f84e23bb20dcd4710aa61b6c3b84145875e3f3a05ec55b095102be2ad816080c706e465181b480ab111430f4023876a0b2a00ac979049602bc0a2897906fa3e2c089833d0a7a0f1c50e9095116a22143f78335254a0c7c19089cb1d122894089866b12f223ac031806100be015400a802304aa188c8148d2b1fe23bac01e8427017a1d4c3c8853a878f018c03083c68a7b02bc0a2837d00c6018433c87070d36381a0a2c9790496044c4d28145144214f403091b904fa0bfc4bc8f6f24a650c4512453d92f2044c00a802314220954057871b0226018c030805f0cee2874125825f1fd2546476f43738e4e54320cbceb91e31064629c8f04828b2ae405740bf839207ea05ec6330c5e38d2057cf6f015e02fc7c580bd14323774089806300be054c08f85431b6228442c981f50a7a3b5c29c8fbc817b017c2aa8152815f07bc0a28445017e3e2c08980bd134a1c443be85430aaa45bc50c8a11015e22f4282887d12fe285205ec145088a018402f88cb015e155452540af817a02bc1b941459ede02fc0a288f103de017c030836d07723e2c0898a1103221df42a18ef4832307bc0898f6f0222047c4bc8db10802165440f87a90fde065c0c892a9066e020c0ab89cb06323efc4a248f180be37740a985550a36047c50c8fbb03ea36c20a2c05f028a054c08989a503de017c0a88711822202fc7c586ef1ede01844bc831b1d6e52147504145822602fc7c589a50dde3dbc2a18711116645e44c581ef028a155450c8a11278a23c451285910a7a168c9a9498b817e3e2c08989a50dde150c38888b50fde37740888c9d12f123c605f8f8b022626947b7805f07724ee4478437394be087a05fc0bf00be0184465837325ba0ddca43471f9f2a403a05fcf6f017e02f438f898b07ee437c33b8ed1078a3e72768c11300c23b4450e4eb58dfe1c824c5d1a10ab2262c2d18dc08e3f02fc05e93bb07ee3dbc9dd806300c2044c4d28a25078a3c4438f86ff1d6a28727cac63320353db62ce86009e23018402f8f109eb304442934f5584f634fa78bceb91e2d3d1e02894229e771b941cf8de68a2f0eac1eb94050a2d3cde333867318850bde341868905ee379a798c323063a2d1a795cffb0e36401a787c66722bd3c362d085269d031c1470f4e2ba92a145457b4e1f87ca3b4a127c24b266102e605c824e9c17382c0c381831d01382e00181811c152b6e5688ac90b622b6a6f1c0751c3d02e605c81890302378a5c0d4091c562e02709c2a71c25226e218889a9dfb2ac40ac8c049be701ac0388df29df71b94778c57709ba51ea772c3ad07413b0e299853121a13ae675c85390a62445a75cd1190a6644a2286c50d0a1600ca73fc4c509e939de30481df0c0139ce3a58603004e18026f4c37d0e0237a2738c06509be1e52735c04b04a9398627c86be9caf03ec3a64e3f8e4a1ca46004e3b8c360a6c3424c8f875a0a74167423b84760ea2557c077191d2a9e298812c938f078c1cd89c6952f2a5c5538aae8c47183412586229c572e342d88b789c2f16a42d28c329c2b186430d8cf49c1b39dc3864dfd87ae0eac1d04deda2de45ec78f4a1f8e4a287a6ebce191715375612494489ba7045c0da4dd1a66e1afa6e7c74920121d2a6e6c06f05ae49da6e5c24d0a552816037806b1c550c261828249061116be3a185af140a14826e4c52d0a623c4a6c9cb7317d2310c56cc24b114332cc42dc66727a520e67e985cc906f1fdc65941a1876a2a4c1d68aad063a1ca4566872f106e2b0c0d0852509fa1414283881915ba1bdc42d41a1834220dc39788390aaa147a42dc83b0c1a493241cc3b50a0a141c0888a93075a2ab4954883910333b7476082b9103120e61da87f311122b0c41d8adc906f0ed41d881a1075a2ab4394872f158620dc56a885b0b1a3b0440b8adc906f2adc5498acd11421fb441c883691432a4c43dd4d52551216e6d991911f1920e61dd8839154920ee33288a090730ee41df8ae10e0a16fc3a54837a50e45e4282953302ae265c1e18ae10b461bcc9044835814a197a311c6670c451fa633284550dee220c445888f10761fa48c2915c83430ed41d68aad0e52068441293490e5906860d083b515b22a4c1d68aad063a0ec455b8acd04960cd43f69179250e18f457088010772364c86241a1876a2b740d083b515260eb4556831d0e524d2490041a1876a2b64566885b26920ed40888fdb15861cbc2828525088a150c2ad84ef07620ed455b83ad155a2a4c566866d22ca20dc41a88390fde20143fc887b254a3a0c2f381a1154a168c57087051e4d216e56c8ad5276213fc2d28ac30a8a489442d887923fd371e37885a924111ac635884009b8b07d40ac88029b8740fc7414dc18d3a46926dfcd411e6e3a0a1c5c80510ca0e2c36a889e9b7b32749018d4090070eec4018d409b7724445f54db98b4653ea4a1c66f128536de1df8d98879f0f3c2004da389be12a26cfcc9d16a1366620092bb2561364e1448edc9af30564a2892a8922b245451d4ab98e160e02287c1590b1e143a54bca97154f2a9c55c83cd153135ce0f794ec967b0f141df8b3c9ae353145ad4d5b8e520eec94f4d4f877e1c9446292731a934a1c36594c89a830eec51d4aa7877e0eec55341a1877e06823f5c1f510d10b963f58f8885c30b9417090408fbb) (q (ReplayFast.packedGroup 6 0x2043938c3b0b320e4c39845c7802a1c940fb80810e4e30ec2cc850514520f0c2c284a7273a150c2e38b750d9e0e941d49259075a500c5dc8b21261a47341268c85188e1c6c06046cf8e4a07dc0408727187616645238c0d0a0a1b443668289053a2c8412693a70fc6511a2e3c5430e4a1c9c0fb8c3b0b3214142c284a507860204523872b0b8e19ac7df8b2116ea51646238553013919ae3708327195e1a122e3c5990b8d17a614e93a900c9171e1c88730812b02542c1c8e5009214922a0c1f504961fc229fc5970b7e1b7c36c857f0cf6094a29ec3af1ff10f9e1268a8883ef07dc282859907ce149429e844b03ee14142cc83e70a4a14f4219869d024d14f60fb83e71fb6155c28285990a4a0204986804d05ce14f45b98b1f049a31d40419411158514f60fb85050b320f9c29284451fb6150c29e854116e2184c29f45418d9a28e43318e328a7f14f404081f7003a0f9c28285990a4a11147ed85430d9a1c0c37283271a2e2d047f0916f0cc238ca29ec1f70a0a16641f38525009a020498682e7003a11147ed85430e5651644a5819d0cc22c747f086131a21140600a86fd0aae1664282938d1c2a4e74372853d0b090f1e37e85990aa60f1a20bc015082d0f4600a85990a0a16fc2aa8997078e0e3c7d986d907a10f9e280801503ee4e3470a85990a0a02041f38585072e1a221f3c015010207dc9c68e1507cd14f61cd8ed28a03394c0fb43e7894e33d41e8c2a107910f1e00a85bf0b0639cc12942298d5208a2129c5bf0e8d08ee10f8e8e83ef1c9c34e823b186a07dc602872b078e208443c83d105fe1afc27383e707720ff4129935287cf0f1c4108727047630d40fb8c05010210040fa804115790f1e00a83c70cc21c9c34e8a1701021b4436288b70ffa1c3c61c91f706a20ee41f28c3723f62ec21e8c7270d3a08ec61a81f7180a02041ff8405077207d47699353157a1b7436c83c111cd0f1e393869d047630d40fb8c050e561b1427986bb28620bfc2738c391856151c7a591d9104a168c85a83fe84771a741e386d90dba02041e880c3018e0f9c14f90e7005e08ea1e8c01507a21c9c50b85010e9a171406483c70e06020436c8795163230dc3828bb129b20f247308abd22d2038c12f808318ed140600a83d10e4e02041e381f7180a1bf461c8a170d8a0ee41f480c909f21aec95086be87a302041e386d90f2a07dc05a831707b10f1e04094652a02005439383c7187207dc6028a1701021b44362869d1da60d441dc83e507d230dc5d880c904be39841a582ff1fd50f1e00a872703ee301450b80810d8a1a74769874707720fa40648ddf2582398216cc61912d907de04083d71da600540fb82d90b86171404083d728be0eac36e8dfd053e032410e91e285b307dc04082d90dba1b6439f8c9f078307cc34142d99dce02020fbc08107ae4d4a040c01513e61ca40408bd70e4e2f8c16c8be50b7e07dc0f7860507821d341ef83dd0b2e1d1c36d857f09f249ba1e0c69d13e50b664f9872901022f5c3938be3139e2f8416c8be90a8e0f043818be70cd61ca44f989cf0e4e2f8c0408bd705b22fa45f0854707821c0c5f38465172e07dc39586d10d8a1b34392870d117622cc45e88930ff221f412f863706960ba44d381c707a10f0600a869d0e561b142e38ed30e8e0f7c2d191e10d7e13cc273866123b50b6600a872901022f5c4f98465172e1a744e786fd28620d448fb82d917ce0f7412f826b19161c6c643434d8a8e2f8216cc543246107de00a87270e522f8c4f9808117ae07dc5f486fd0b8e273c232869d06a23b4c5cb91a517ce0f74a7e825f04d60c5463f8aa90d7d07de00a89f30e5202045eb872717c6273c232869d05b21b6438183c90d062f9c8b484a5235e07dc9a994fd062a1afc73092951902320c3198c7e83ef0054393872917c627cc34e82d90db21a0c252808117ae2f844e785c903ed0b6600a872913e602045eb872717c62f8434e89cf1da6171c3a383df03ef47840fb866109e507de393872917c627cc39586c50b4616fc5f285471f6d0206394808116a1044e2df8602810307dc394811301022fa20fbc0150e4e1ca45f1850513e6044c5f486fd139e2f940fb881f27ba37a42ab8aab0e4226347ed81f50286283408c8cf5080a2bdc91b82ff069907de393872917c6044c5f487ef1bd2155c5cb8fdb0222367a089c7270e522f8c4f9872b0b3214140898e230a862f842a38be503e316fc4cb8a6b1a8d044e393872917c614142cc89c9139a1cac36786c5022223cc7ed852517c22f942a184450c823d2ca0c88b5116622f44128763008a211c42c887d0226168c2f394fb0bd214fc2a0845d03ee07c426081150f0e1e3c43f812b07820ffc16c941682271c9c3948be313e61cac1c7849d096a139c34e850126a5020600a87270e522f8c2cb89f30b7e273c37e87cf0ab239ca030c16b1ba5017ea7181be804b163ca124015802a01841bf801500c2017c012923280c33e2ca9a86ed0102167400a80610a7a294c1bc8111022625e48dc89a506363adc33087108103005450c8547022602044d289e1230e0ee4512951b11a5020650c8641116a1fbc0898979010244f44a29173078d1d4e81c8dad04e2425a388c7d904f9188e69e8d2504de357202fc55900bd14f62aa805e8a77104c940405f802a017c10d8152878f) (ReplayFast.packedGroup 6 0x56445d84ff16d609342958ed1116122ee2ce8025010222ec407855512f2170c4d7c679142213ca1f3c69d01022a2455d83e709fe26bc295860b1d8e2b024e4ca6901022d0454d8baf063a093427f88bb176a1834a2d458794d202045748a7b162e2be427f88bb163a1834331858723d6150c459870c906f00942ce91c5160a2d44126883717c616fc521896117ce2e5c18d852a906f2d445f080250b3a471427f8b05049a020434e8465172e0c6c4d7852b0c163b1c5f34583804a0d7c18883d18b8e160a012c837004a02045b983d1008230fc56185930e5a1fdc4e58b1f227a27224e5cb73139e0f4651180810b3a0f442aa89e1186230e44bf811109fe1c1438189ca93c316742aa95030db625fa41bc02513c230fc41b883116e62fa404085911eb920de5b990c717d2020461f8ac30b2620dc39649e1804a1e4e2aa8063186207c45618c3917d213fc04088bb1b250096012879292ff25e44bf41f7900219e2012c025155207dc4f08a1b27c6377a50dc0810cc61bac7038593256d27860208ed683ef02048638f3d0b121cb444b8825116a425476b81f71ab23b4490641f7943607dc4f04ddf81022dbc76f8b70955300942ce8f3d10720f449f1808116d62db454486ed0b1e376a4bfd465024925e62e28a6a90730ebc71a4025804a1e4e9f18b5c8b0f1bb418e860d0cc6161a17dca4305f620e2012c793004a23944bc93e31bbd1f2630686eb0f9125e60408ee71eba09344bf40258f260204031855503e225e42ca8897116a42544728aa91eba093458c8025163925e60408a8914f62aac1f394dd15791e4e3c98e8912f24f8c773c08116de35645b54aa981022aa276fc90109413a268638ed68f27431c3c985951dad1e4e0408897116a1cb43fb855503e2431c84a8ed711ca1e4c08892a915532db40128b708f2715540f8859d218e0204a81852709fa1b6c37185092a021e4c1dc929f231a07bc17f86030c12171427c8cc5208e0a3c5548e889daf4f8c5444ed1920230ba3c9c08110021d2c5f38793186d3b2634e86ba94af295c2b5472b8e560b6250bc5bf142d3b1e3e187030f9d0f46479812107a1350e6a1874683e3167428281f092f3164c4bc4eb99556164c5f24ea19556163c5f14e758b2a39d274fc1eb28020fba744cced059939d62c88abe9ce702cc8cf4d178822345a39cc3db0e723282711c5c50e95017e2d08fdb0a42149c28485070896388c026805e9c6b047c2d0820f0aaa06fc30493111e1938ce506844a8b0f161c93887f7088a3d649544e2b81022ed42c38bae9c473d1c2254e15972e2c148e68b509c0f2dbc83e8b1a9bfb503c5b74de3a73a0e3a6efc59116dd20c64188b729bbb30f42a38c2e995b4f9405248358dbe1b8c41a4831849a2c7a031c5a1195a20c408f8555041e3c343048603009a1d0c0314dd387560f5ca2f8dd3062a284464587490e9a1b6426e86829ba7107c10b8c8b0e9a4cdc3604dcf81c6024a6e2c24912a20c146d8c88d0fa23c3a6cfc6fd28ca1a7473389cf1da646941f48d9e87230e4416c4d9f8b9a02d4a5f8ce6802b00547154aaf802a2aba6cec0151bc5143600a850c8a2f005428b4d43802a39ca57bc01515ed345e00a8dce99eb005467a44e3802a138a013c015004d277e00a89de8f2f00543cb45bb802a16ea11cc01504710d4600a8350801f00540074125802a0492133c01504cd344600a926e99db0054764492d802a24b2673c0151a85081600a8204995f005473a4ca7802a3c8a650c01529f9240e00a8902991700547bf4c83802a3c72640c015297531fe00a94a698ef0054a014c75802a328249fc015127d30ae00a931e957300548914aa9802a42c2529c01519cd28e600a8f8e945300546ce4a25802a377a510c0151551287600a8e9e9433005486d4a15802a4d02508c01523c1032600a80c88067005401949f3802a45b24d2c69d053a26920fbc0810d32465c0fb49e1976651cc61e49cf8d3a1e5414e86e10db23aa48e581f30e8d272e6218ef3176d27267408bb6934b0b643a346058c0a13dc4d249a7a35e197a4d2c0151cce16fc9a995090c09262e34e93530e8e1b6c36c87050b02421c1e4497f9636356458b42538d3a16fc129853f26a61b6c38283c9210e265a4bcd3e316dd181610d86049297092c306831b23d63b1a3d9c60d06461be412f86671c0250a43d94945802a0d4440080b725a923f661e8bb51b8a2b02478ccb30fee161a475ccb311cf383c4a841f783ee30f2472d3e316a100962c788c5250e056452188010b460ee447e80249197127476048bba83620aa42cc661194e30da423c61329ed1f661dd8fdc8f9f46bca7b47938b4620aa3bec0152a02377c77c472b85ea09040b98d4a8e23150c367c37d23410b6675482d90791171e40086a30e06184c760919902e640c21c9c4f307261aea2c1c67909e50e5e00a869d0d7613cc733947d0d06436c36c8ed2872700543828f7321b61d1a0fbc661194d05ce36d947b1de21e4a040c72503ee1c9c61d85990a0a05cc9ce854301023b746228b750726155c62343938e56198c4a540818e4a1c9c0fb8c3b0102171c2cc83970e6105ce00a85c7072607dc39280810e4e30ec0b78ac502e616642828a29071e33b459080830d9e0e5c5ba85bb049a4c342c18c748d9f1c940fb87271ca630ea1c9c1f70e4a))) (q (ReplayFast.packedGroup 6 0xf3451d883702b219223a8c75106be38523a8cf89116a020475088968c2f3e244598aab1aa2168c407883713d9143e45a84e98ce24ac2172c61d0dde06cc131805f01022b141728c410b26376a172c05f18660b941dc805f158a2fac407821b0f2e168c4b18b7518761654590815909fe514489e42e580be30cc02f8ac517d6203c3cb85a3187616540ac84ff122906ce131805f08720b9443484e90ea2185c8b185430dde1d9447e81f50366168c2879209186a235c7ed87ef022227c20d9c8fd03ea0c8c37788bb115e201c40687fd11be06cc61648bb82ae05641e18c348ecb2afc47285df02811d467c488d30ea222d445988bf100a20dc4128a3b13da056460287eb186913a617286ef00be10e44a285430eca22ec55884e90b46143c9048c0511ae126c3f78111193a2d72274c59d0102180c30084e90d32301245dc5430b3a23f40f788ba91cb23e49a3853115751d962ce808117ae2aac47281ef0c06168c90485950ec9239647c88e50b46378c75049459f12234c45a88b30b4620144a5883714763bf446985a30b3a25124a5c59d17ae25167a48555140521a602f8ac50dde02042ca8dda85cb017c21c8bb9172e2a6c5d182e522c20b942a186e90b3a251443481ef0c06168c2ca9272928b207c2ca931c85cb234c17285a303de07d45d989118aaa167430148fd8ce23662472c081253d1d465eb8aab1e9a2f92131c95504c519261e68f89116a20145b68649239a43141228751163123466748b6c909333a45b5475185122e52355c6711e5a2d4230ec05f17721aac5cb426380be10e4424826311ca018c46883230dde017c04087510a86047c7be8fdb09fa37f4478861d1ac523c65ed85a90b6230b23a8c17f0ea1239602f84391092098c031861797ca25cc5f0426380be2fac60680630c2e16848b78fab116a07bc4028a3b023e055c1318b21239a2dd2468cc0712e6300a45dc603113b168c0a04751864645bc6a88ded05ca39e445a88bf09a220144128f0929924b2c16b87509093017c21c8bb900c62ecc4b98bae866f2edc60588370fda0c8c424818b066e2dca41bc3cd22f24a1c45185a3106e28ea42cc5a92715212647c88030b4620de0ab83c2906316a447c47978b32141440785550b5e34ea30ec89d0c3a51023a8c0db0ea11a660ac858f0d311ab64e893748d5733a45a04699918a4a1c45745018d561ab406444398a022e8c280843917ad14066dd83bb12222ee21e3c9a71981017e02f9235078d10fe16791b11cd50f1e02f843f078e155c2808fda887f017c1e38d9f00be155c1e386fd0b3a399c4bf43c780be37a41e3805f0dfa1e5c34c843e8f2f017c1e38796887f10fc34e8ed307de02cc1778dd08f2f1bf434e8ed31d3e4692395c69d0e563b4a1e3c59d078e1e4e03183b70e610f1e02f8de9078d1a662e48d9b03c60f0a1e3c05f078e160e37e8557131a3f6c2a0ca0d27050f1e6f483c7218e25142c1879310620c8c34c8c05186a2db41dd85408d331a643cb483196822ec45d7831d196613fc3fb8e2a8b07160c5cb47b38b9a10fa3cbc8fd18111a660ac80811b7e1ecc27f8c02878f16742a983c71bd21a622c3c6fd0d3a3b4c8d281eb0b0d1e4e0408aab15822a2455d8abd063a13fc47846998dfa25e421f85878d3a399c76982d905ea1df22c1c08117c22f8c5a88be707cf13fc4a5405f804a017c1e0c3ab07ae14ac1d1c69d1da64d4c36e86d907820e8a02fc05f004a0f9c61f85830b0e1e4c3978b7310622fa418e8ac30b262c7c041869d0d3230e428287cf188618349d387e310923ca415a828905fe3aa435f849d21a51a662328bb717d2156c34c479380be161c56183e7187e00942328bb717d2394c61c86998b8e310c618860d0df2169427f8e008b0f255401243e780be1e4a0f8c59d23bd017e012805f07560f5c02081f10e0a25844ab90fd22d6396a0f8c02500be0f5c40083e70a56010473a8081115622dc84a883703e114ae1d58cb487cf009402f83d712c642645238589075632d41f38801010207c437792b70cc2374a0f8c081251a2ed202fc02508ca017c0f880250a5605fc34c87970b0e164c42c88bb01024efc37787cf1bfa234441b48bb9632166445d485981022ec45a08af90a0a166431245879e621f3c2c3479781022f8c5cb8b511d7214142cc894e8d330a34040835f238a2f8c5d8858916da1a643e488588a57009402f81f1010214ac3cb8955151229ec73a93be917702045748b190a0a253a3cbcbb12a4e2a6a295c35f218e2af202fc02508ca017a1f3c9570d4e0f6c400896126ca258c33c8a210f2d017e472808107ce017c0ac858f0a5623149438a3b077220048cb883781022dc49df8b1c8a5702045a08f9715f1017e1f381f1004a0204295805f14f62afc544858b277d017e2c68025076614ac3778081023e292402f4587963630f46e58b6e8a57255454d43e7804a0c442ad83d083e3009441b83e703e2258450b858683e322ec0f8859d238a1f3c4e48323049a14ac4e58c368f9f1a7438186130f9e3b024e5c5050b7e265c9a98157077222c24e4c60516d907c65348b41176209342df81f11486150c5da86631c1922ee2ce91c50c0a2c621f3c02508ca0f9a2c3c9570d4e25842e283db10021c14a808a11144a4f3a1f3c83700c6167401291c50b0e2724191828d07ce) (q (ReplayFast.packedGroup 6 0x269273fca7102ed39e67f986869ceb225c3fd8e8294df1be412f866714de2542524c0b306160bd4555453f8a0a14fc5244e698b2a163456a4e63849241e271ac1f5100538ae0418b269c4703ac27d4db99fb60f0c2a18db89c2b04d40a649f393e6540a354c6a923ce290ca1382991c291f0e381861314863bec3e1435d853a0d726ddc2fd1b7538062ca8adc9bdf1a747008ed28a1b143401940039bde39a400149fd872e1cac4fe8e178db20f2270ac5c507dd3836a5e923903ca1d323a5c6850d0e1864254417982f2078c0f2874a9c0f4f8402482e69c034e1c3a348178b2a205a6c3c2670d0914362868d869b773d04a7585808267377c03b8417026600ca6aad38d1aa93476363907893fb1a7427986bb298200c420c472b8d3a1cac3a34491892227f468e4915a73a24526d7c7250e4e31926aac41711f10d761d38d5506b90fde1d083f71aab0e840f183a68d172674345426d818e09b265fd11d1cfa1aea611c1db107d2e666118b99197d308e8878d75090244425fdcd551d1d2e6624684731aed22e636288b88c5b05bc2cd850b094e1612315c0c71f8117ae316862b20d5110e36d86d9088512465fd8c2307762f3a1aac5eb06aa0f345cc8bd884230844248423b816a031411d4d87894e110a691d3c70595342e6368c670b56315267ec02f0b32129c6914cbf9afa11dc88b4c5189ba1a1a108c21118c6169462b4491842231a219dcc51067633f42d28c5885db0bb47a842b581060ad2113c227192d122e6d78d87092e122c2488d84840308046858cbf1b7536be6c38daf091a12146d44daf9b16124c89d4d879b0e380424384891b5d38066d2848f22a91ab634d8ec10d5a3b72423c69b108d089e05c8271044d37f624e89309be7165444b468ba35e1a2a013c0270845378e6f18d329bdb16748e24d379a7211cc69b462f9bda18b431790fe9bdb417431590688d1744743454de3a0ba11f48304ddf8d0a1a1c03c84169b0f450489c84951b0d349e6ef93b51a4e09d48034ddfa0aa3d547f74ddb9a4e40cc23e90249ba708746454027a6ca009a6e8d00f08fa404a6e5c3dd19cd34fe246848121dd2f6e5ed8d3d08f234e25edc481092641fa5d8cbdb1a7d191e69f908108fa424220ecbb10839029632380a497b741ec23b908091e323c45ed8e17188136fe01c8037000507fe06a81fe9b77342c9eb48638a861234240886304f64082689ce37223a4692687c0c725091f2e3e582869a0b344c6828d0e9ab316546ac438ba40e0c14123838a9b3f017c5ba45478dda151c78a4d31a9b634c49544d998b2a163454f4aa19542163c5e14d938b224fba1b3c70f116a22dc44283668227165c089420b841635326bcc591256d241e4838a39229e03226b9c54b0a92313a6acc58d1519185e30b8a8894931c0c52486e49aa3166479e4d47875e018a69dc92713221afa660c92704d62644a4f4c3d84be2d9261bc24b04922b9a616c46b0876147a102c379040906ce38581b28e730f5c39c4c0d8ce23cda06fc0df1cfd24d633789349403033450042658d8a0992005c0a3001507f606e81fc94931b74524453d8b3614f22f4c3ad0bd1301e0368df2820f0d94083482b8e5220aa1b0c6f906c1100e2c9840285bf19c416f44578b2a115a276c2ff09d9002e050800a980b036c8224009839200225f1d4e51a8d07f60e481fc97af1ca47ae48358db620d2524c6e31492265a5d8c15317624e8a5eac11106412ec60aa80fd02a52ebe50c874693930ec44e48b94975728e415b8a70931f2f545d542279cc63aec4c78f328423089c2d48eaa801f02cc05880b504220fe40074ac58b2a2b123c1c4d10f052b162c88aa0957b164461e4aab93920b2a554c0e1059d29ee2ca8a88922b24547ed4a698b2a2b12524c5bf138e1d2a51fc1892401286e0619400942f281c382859d129e15540924a0787d61a9c7b94a038e4a1f1a4f8ccf52a0527b62ce84e51f19278672a8f9103063f7a4e5d42b244d27269ae82ce934f16946344027aa1e09e401381c092e70bb474b4957816a031410f494f8e0a0fb471141bf8b3a047c107855500c63c3430483af1e7a4c440df4005800a19841c9c69d0725079e0f3842884830904343494b8aaa086c12c4945864228fc1e149158a0a166469180ff0b0923f6058941c91f3141437248e58b222e32469c3eb019123461f083e3019122ee50c86ba913b0b2c73582ce90d33c2c290479792c213944ab4765864e0f5477490fc8ea3163c6bc422387aa088a34cc3e502891926392923a8c3b0eb4a5246178b262dba287c5a9140e2c621c5c18d05690d362ca8a7a866f16542c68abc85cb017c04081b3188e2edc5f482e5066e2b0c1a68c3f0b260e2c61c883711890e2e1e694f90b5205641c588d6869b2b0c5f4805f188e0d343cb8c38869b0f342c78159220230c219bc95505cb06cc1728c3f00be311c5f48bb70b221bd42278c3085cb06cc02f8c4700c62b0c5f485550b3a302c5db83cd0dea020434c8263066e30e2131d29f1ae649ca0d9c263010206cc30e82e50c2e150c324850f069a1d4441b8fdb0fda0444462859313e11d463a888d0869b0d345f2450f84c606cc30e82e50a1e0f3444e880e8ea3020434c450f8a1e1e5c750450f8a1e020444b464984c60b945558ce91511185e02f8f89116a22cc40286170ea2) (ReplayFast.packedGroup 6 0x15de2bb85cc94d7151427787a289c7136c2714a57888a32324dbc661181a1c1c76e89b71d81289614e8eff08060ee450ac8df0e751d9676b87070ec9195e3838edd1932195a4fec7250e522c2a4f6c24b04922ba24e4c3b5272926de8d7904a935316ac37987251352394493949b584960924576436d8a8a2baa0f3c70103ce0db24c2c159170925863ae92088f2f1e5c2e68960824716840918f471db123ee2a9921e8a1b1644633411b8642048c08d84170a1923b622488ed10751e8e39287a291a70c9c77f416d8e0a05b245fc4f713da1afa452c32707ca3bfa41bc7051c3e1caa3e0cd2f20690cb6392824d06591e0e77c8ec08efb35cc6ee430d8846085c186420b8b42047c10543d187ea53ac535416d87ca26da08bc01902da045c452411d823a00ca196c8ab136a41e203fc0311d35003e132870b001e1d84188952707a1003e13283b30ec24d8c188870b00fe104c196800f0cf2528a007c00f053a52023b0c25100fd1b1688d863320e51aa614e83f68b7f2a842c9858b153d14fe2d58ac6865b3b74760869b04a20a7414c82b71d263b6c94a942b12c628441fc4265a7c619c4012824504ca165498b832d152a009412291f904ca2a4429f8d58865b009412292b1116a22143138449130a2a22121c32d048505ce36f81728b03155448a43f3929e1c1464587471ee6170c46943678e0a253c34e8e670ef90c9617f87608413020c4864025804a1aa474086a9004a0c9c33882090b2a1634192907d06ce0674193854714fa29fc3838efa86cf19c483e8449069a162479e43258b2a19c454a8d59256222d44428325033a187c3e0860b0e0e23e2192c4491511082601286710d8a19c42a38367088a1e0c088832120fa38645988a24804b4f8c41b82a513921aa43388325041219c44e48837054a0c9403f870b06ce1124012432593fa16fc2c485951ab223fc47d8a950a0a4ac41df8db7116a22fc6b183f3100a20942d184d103924b2c2c083070606055c96f94c9203a49ec19282908b7f1ca470c8e4284134c5c6ac894f196a16fc10448378d5219c403f83b7142a1c1441b4a15a7c628547764a25a0fa386492192b6942b38642c4873093fb2a144b48b5a939301fc33893e3150e2d3c2ca8729256e1bb45af477d940e1df43a348379ca61caa354c07f27c61aa441b931704a6356241bc6a90b2a27249f186711ab22a0c54a92b1078a22cc45f8837104a2a14a0a854714f11aa63388367089238649f18d9e845308a435449c980fe27249f18595150d27269f189c90dde27f2508cedd13a23a0a4fec67100fe099495b82490e522b9c2a38b4e939301fc9f18b3e935f0a24a4d46c586ce112470c8d9e86cf0d9c36386c526c125e636f85809173152c45c494b911228da4a2caeb12a22dea4a1c72920f122e64a1844911711f062ca8a908f0732dc36286d11d6d1a9e3068a6e8487186c121466b8a0a33f2131c72504c5113e379844e824b25e409245678b1e295a1eec5970c110ba6174878287b703743e0430d8622272213cc3990cd508261e18ec5128907c6224819c80ff07c4104807f0e1607dca9385c70cf1082633081f7872e13cc34e8311061a0c5435d8d1107be1d249a986dd142a172464f89fc80ff01fc0f88c6f03ee0f6c4b08797140e3b444b141f783e201fc5ca8c6f0d3a1c2c0fb89d11db6543c07287790cf2184c77b41f7a6ca07dc35286a30412258c65084f90cf209e20fbd36506223b6ca878e6109ee32840fb407f83e211949f1807f03e24c5c6e983dd049209921eecae30dde2b9203fc1f100fe159c40086a30e720c54730407f935e01fc35381f107ba26bc03f894a8d4f1c2c0f88a110d4e252e407894b0b8a2892508c74d0b8617145088e8895cb4adc132872904922b924d7c70b135e07c2415c4ff105526be34e8e6707ae4d4ca1385c30b8a26ba0f8d3e303e1151e14e93e11d76381c00c801d0642151c3708e7f1f7d151e0328e71095107c64aa8df303e22a547798b8d0ce216542a38eeb16b5151e394854716fd3bce6f681f084470de41114eeb86220d02721ce43256d37ce33881f1218e37b47754d1d87620c444ea41f1a7c637cc3388dd503e22e342c8826584ca347495b41f183e237cc3388eed9baa099457a8a950b2a46d4a338b749be737cc4aa8ef30ce23bb2779c67103e23bf26f9cdf312aa19c4775d2b1116a1c947794df383e23bac33892b1116a22143928df328ce2a22775c671256222dc3928eeb271e2bba775c59d23be19c47754efd9e5a3baa77dc61311f13be68d788469deb0f542344d798dd24ac445a88851e5a1c94a338d7916dd3bce98b88969c1f383c9de4eed9c324f8c98b4eeba7c638642ca8a789dd3518466c4aafa3922aba41cc83900c52cc63938b309dcf3bc4341417382e61a0a76fc4471a72348276bce5b21fa4c6476b4c4186f207022a4d3f50a9231020dec5a10032048c0de4ed79dc20db2768c1df145127561bc89d48a9315246294dd387ae0eac1d142098412374a21cc355087211544c74ec78e5e0b4a75dd3e1009a0b9a755c59509713aa60f280c882a305540a881db02693a862ca912e9d3f165c2c04ceb8d7a28b48828cea9d2f081c5358e8f83d20532744c6790d7934e622393cd1a713a0e34e8703078f184c1e34e7985625174a0a4e17924a39e24d2c29d1c2e)))) (q (q (ReplayFast.packedGroup 6 0x7e00f8c6d0e0a00145c78729040a309453682a707720fac1f683cf076a05ec2868bd7231a091417f8907016a339a1e7c2a70772007c6368705000a2e3c1028c2515ba05ec34e8c670e8e07d42d18401079e207c41181590fde21f463092a929f6044424d42a7803e4afc6364005803e31b45c79477254a1fcc3f28889166e0e0c1028c25288e0a2434e83c90c161b643108ed30e8e198400281eb21aa13ca00fcb8f040a30941df801f254a22c43f691e502ae45e41e8401fa8ee081461283bf003e4314406852b030b05ec633401f848a061417f8289054e2cdc011801e830b081461283bf07fe209446f8205184a0efc39483ff103e2014a9981570e5a081461283bf0b1a0612295c205184a237c31e8c5487a30dcc0c2cc610dae258200fc205184a0efc3948b8f15ba22f446f83d12552007c3f692872a66061439643d18e66044462a89611a1616c44798c6082f70814612817b077214ac1e88c6d078a21ea1e8c69d07a114ae1e8817b040a30945fe83bf0d3a31b21e8c52b1d1105ee0bd820514da167479e8bfd171e20ac34682fd08262b7439e87ed255204442aa950307a21b6c092417b9056104c2ce8f3d171e2ff456e868d0e7a1fb4954811118aa44742aa88f32a06318427e85090b1e05640bd95331eea3de4405852d14cd1cf68bc92872a66055c0ac8c61078614144cb85a30e7a31b243dc8d317a120ae167852b17fa1af435f87290cc2139c6218b8f089215f44158245076a0b4c03d89190b1a394c630482b863a0814612872915ba380494f8a3f123114ae1678bfd040a309417f852b18da4b2c40f87ef100a20ac630841315ba0564a6d8b8e905721ec5c7452b86160b3c5fe8205184a29b42098b8f15ba14ac51c894f0b8a2f443a6874703c61b6c74f8c6102b236f408895028a5703142e18e56859f0eb465a4297852e0b3a102c52b040a31820fbc67903ed08161028b8e8a570d7c2954205840a2f44407c3730b0347949ad452b971e160429587250e5231b46e98bfc8b03255456e852b18ce164c8d98b37040a44f45e8452b92aa14ac407858118c1203e4aa8add0a562ff44078c550b4620aa1c4c2d707b508164aa803517fa380439491b3040a2cdc01a8bfd12ce2e3a102c03517fa2e3c18e8a6d07620c441bc820513aa0c340e08c6d18ce0a241dc8389101a237c39d8c549087092c5eb48118e4a4bba3b2c0d524a909d684890dd04ea369218fc31f1a4d065e0cb8f168c8f01bc408441f97b6191a1d0c55b0b9500d61d08e5b053e43f41d583d5006a19fc20f83151b3a088a20fc6bf1206107a1d0cef5006a0f542528764806b0f5423483ab1cb60a841938ec107420f5442183790069210e72d8327053e210c87e86830d3e2c5c0b88abb01912c5e1ea876586f21d9255dc2170445284e132894b84964d7a46cc07f09510d2e37a834b11b2228a192c32516d5228634e91f6913b0f3446a4325849622745f08325114230ba48fc7f31112199c310489d864a30bc333889d1806020448f8b171e7a162432c491f864a30bc333860d010221c41848659031a16247dc8aba913b0eac02f8c33064a30bc50987310b1216ec58b894b12a116ee1d5829d06222e54647889d123e01fc025823723a616ec73890d6909319c479643258d360c943098ec1235e3b52192cc3100be30cc3388c81162e1ba471d88490cf2543c6018b6b19d22f8430e829d075a0ee4192889c9093320458b827f10922f82640c67120fa2daa63ac47d0a792ebe6ed9057092611e4690498b9a3240042409006925b155c8f846019b66464430048bd904a1fdc4068d309033311c60583bf17d11c362aa8f6c8d5b53cc5ae453d9b7e019a292cccf219d0f1e4b183b114f10e0602e8071098e49da198c6770d5906f633880a9808202a486387070f0502a608f869b1dba27441e3800f0e160e04760898b0b421494515904713ce10cc4968c8101523f6406381bd053a52fc53141bd9dba06f440c82a281533b0434d86131dba27441e385a10a4a28ac82389e706621b9c38688bd10fa1c2c1c0853d05ca06fca7780a903de42f2198c65f0dca466429e8330878f1b6c1e3498b8c261a6c7608edd0a8627442d0939d2332197c36d88690a3e411c63a45c98d3619e2100c48b269a080212bc69d1cce0e5c2798ec901d6134c12b85c907921b645d78ed28b930bac61585c913164d4c2cd83e9220e009212bc3971d92134c27980eb0d3a10643a58031003a0bac61582a304ae0fa401283af074535ce7e385d480cb3efc3708064935f1b4c4d786509aaf237c31e4d39849a4b6a656ccad238134be333860d0c7133f682390a69927190c88e44cd8f1e20a429c84cd19260b0266ac03d00ce495c06a8fae99a34384667cec31e0e14b4780431f863e3354667826f1a7214cc6684ccf9a4214cc6674cd5888e09ec13a93ac95c707740ef8d9a863f2b8c2998ee3063e33520cbcdc9032d32de24984811d29329e1828e789943218c57184731aad2cc635b8ca69617472499b42cd93a2249c16641b1816606c2572c4791ab92b8e69c9000955725744c891f6955338dc88e874695433a1c96782ce950b0ee40e0495b95862c7c18287c68007000c4ad847114ff382c79f8e0b268a39ba53eca2905a50e8698c94b3074114fe2d4853e94f32aa45554a6f9c6e2494235843b0afd) (q (ReplayFast.packedGroup 6 0x37c00687d5109e3bbc00080390076301443f88811d163f9482c81c301fa0dac7a990c115ee15e4010432b802a4184052905d098208ac70e857120c634cc0708fa901c64134170819f016a12cc2d38001093e41643a2832b07ba027224fc057180a127a259c01520c2029482e84c1045638742b890631a6603847d4876f10ae19a21c2c22b1c3a005483082e10f8e0a4e255873c845702b405a82e1016608ac7d48ab9209a34cc03580570b46067c00a9061019612b425984b120be416c219840f1ea60a4c83484c505ba29cc3b3883d10fe1a5434981cd28790a4e170801520c212b482f84b120b610cc2078f531b663bc40db80ad016a02cc1158fa915724134699819f0cfe19ec82086e505ae0aa439f83850b6e0a4a1c2c383070a41642058dba845734cc01b857120c60b840cf801520c217942d3876d0f7621047a985b520b612b411540ff81fe3a2a479c5b51c3922c6258905a8ae30b842b88015015a02d405980a520ba058c7d48ab926564b9a0b1ce1d1a660054830819f03de240c076879f0f720bfc53987670962416c0b183bd908212b47a9822b8456417a0b1c06b002a4184260805d0196175c2f191c90ab612b482f857b1ea6060c0e181f902c621fc1de910a8ae30294170819f019634cc3e3905b1162019c01c85709163005483082e1014a41743e3905b0982067c06587670ede215c27a85d7009a03847d480e3209a005483084c100ba067c44d9059116223cc4f3905e91e7127409348b18e8a23f244dc3b907fa301421089f48f8f34cc82e819f019600f4033876f251e215c00a906101c23ea4071904d098201740cf80cb095613d482f85d703e63d4c03681c30022373447940a585c202d405287c710df38740718a328b6b00542589060814b029471b42e185c202c405980b5002a418483285e11f5228a470e80e70b6a417c258905b0866499c53145b5802a41842f08fa9016202cc05a8a2908a312b470e42e1802a4184832845120ba226c70e82e11f5220ac1cec39d01ce4134699801520c2067c258867f20b641042da85b791621f5a2dac433211e499c7f243db826e3bba170c06b00ba0054830819f07b634cc0e4839d0d1a005483084c3016a321c481886f095a12cc258905f20b63f6433f855b05c216dca3585b49207067c458439da0d20e748268d3301ce3ea40cf801520c2336442888b1a51e29ca1cec01520c2067c06f8851251e0e7244dc45120ba419444d905f002a418483284ab20b6417c03880e11f52038c826805d002a41840cf88b107124102458c04d01c64b8c531489b802a4184261819f019613d40708fa91a660054830819f0196240c00444519162226c82f84511c3a240e071890288a341942288d329207413416e82d711e708dc8344451802a4184261819f019611440cf8a729137005483084ab1136416a458c01520c2419426187c71c3a038c070904d116234cc7d4801520c2067c065800980ae2144427928f0012000403348b1833e00546ff906090f700544ca482b895a417a3e3c01520c21ef6256873da35e417a0cfc19f016a1cf49bb905a8e7b005483084891a651b5e2588e1c8c7b12ac82f419f802a378a07fc17f03063d4c07f819e8ba332f47a942378cfe410200ac01520d234cc075904d0d663322068c4cd02763bba00acd3301ca387401b80cb002a17442ae80670ba2417426780d120ca03ac82682dd1a66015c0728e1d00d603a47d480cb0ece08dc43f81c31ea5174600a905b01ca14ac70e40d181d23ea40e480e51c3a34cc26880eb209a005482d805701a24a3c1ce855d0a5746bc265c4af20bd0e765398d32846f1da43b98767002a416c075904d05ba34cc02b80e51c3a01ac0748fa9019608dc602887f20b2071477784af20be15ec2f6817d02fe28041ce9040846f133c265905d1e86417a00ac0eb209a0b74699805701ca387401b806b01d23ea4065846720ba133c29590630902169c3b38c0510fe41640e181c51ea63bbc53180e902aa041407480b1015a2204083836b19da430411b80148a57119c82e84cf01d6413416e868d1a66015c0728e1d00d603a47d480cb0a564b7c3b98a6300a6112c91e82a519ca15c628d8e8a8a5703a47d480b1016607240e381c3038a419482c8f531dde17d434b81f3211623f42b8813b07ca1e746a682408a1b1bf48d293870e91127e4278668893749044a843d1893e2542102c67120f905ee3809490822716248c5401f838e21fa002c3d118da1c941028113184a007c56e800517fa38040bd8c6703ea128465c83b910f505ee0bd811287a30f440898005134a2ff21e8c113000a35445fe42b58b3a3c82089cb8f166e007c56e8205184a0c1412382b5240e07bc0fa8c670aaa0f44636811318c21c9c3e343d1840a309400f8add166e0c145c7824714050ad659b8b8f048e08146128305003e2b7440f87e105690f3e3de85d10d0d007e1e78c6d0e4a007c5c78c0d0a1a19621e7cb8f003e00145fe83af07460f945e887a518c226941b992cd166d061637083a307320f2200fc00529b22ff2002c005030a175c1028c25171e00141e7801f17a20eec28682a6879f0814612801f17a20eec5c78add079e319c0fa8e350802055c0ac881f104631843f7887d255204446dc43cf82f60012153c7290e5a20345eb8245231a431417f82890045) (ReplayFast.packedGroup 6 0x1d4066817f0bae0004233905d090229cc3b4876d0ee61eec0fd8709038e419482c84d713be28640ccd041140241320b2c13b1f5234cc01d905b00a203842eb88410f724a3c539851b20c612041a2905c82bf25c40558de2827700ec82d817f01c2066410182151ea60f6c0e5813b0bf217fc8329063154e1e4492e8e090ab6158c8c8905e827734cc066805700d6418409d80a7098212fc39e905c827741846998767095a29cc82f91af1bc5029e0e5878f0f3621fc92f815f05aa0f2c19e838307de4162021d06905ba413201dc03b019a34ca01dc0e1014e418c09d8eef008605fc2eb8d33096241842ff8fa9038a16b42f987b9251e4bdc83386b90076413209dc13b014f029c77781651a663d4c07085d7091a29cc3b687bb108204dc7d44165814e3bbc07e817f000207840cc81a31f5212c4257906120be344469983d320ca15ec91c829f26b24142053c0a70a6614ac82e40a781c205fc0ff882f014e4174257905f2332156c1158f5303960592115d19901c2068c6a241ff82fe03842eb91bd0f7604b42d68f5303323ea2053c42708e6010c2eb878d102a117c3c4906120ca029c267905f0bf241a47d485f30d6e4134154823683fb199c60941d58d72298a09dc13b20c506ae539876d0f760ef20cfcd33001333640e480dd10a2214c004928f0f7629cc74c81ff1c3a0c0c7f292bd2099063e000801105b641a450e905881f3000407c416da6f63872085d36d04e5041e3bc855c81c3044407090610216418c0b6905d033e3bbc0d58d3301b2041c21881fd023e054c5b78abf03de07542a6885f10c21e3c3b6812d14e63a64701818e83ab14c40ea41fd82da4174083843101c2418408590630bba07560489064833f042c83180e120c2067c0d5c4931a65067e085906301c241840b6905d035641942ee811f235e067a0d5c0ab131a471a0cfd05f20ca0e3c61a8ee1121105b6085906301c2418423c8111064a14b4299852920ca3bbc090811f026e07a48288fa90bca2dbc55f816d131a017c2e984dd09ca049a0b6c5cb186a05b43a88be4819729cc3b687bb019614b429990651dde04dc7d485e510823d4c256840f20bd032e539876d10c21d9c3c780df0a9a417c2f285dd1f52419409b840f01963bba085c51b020f416c07090610203000408f80f9a6f61b5a070c0e120b603e482f8001023e4dec07fc4af1c3903e600094e881cf4ad42a840e180020144a1581b109f6344426c812681bf120404740cb825a3d4a052c4810a66023e9538a7280770a9415682511fc90086233905c802b34cc06c840b03564164047904125ca298a006c13f1ddd00060068e1d1a66038c826803b20ca02947d4801520c2067c010904100020afc531402180ae01bc1c44001801a3874699805701c6413401d9065014a3ea40e4801520c2178426180010dc21b7437180cb016608fc1518f3b07323d4c82c806d07fa1d62006c01520c212c482d800d002a418405a84ad0041029605880b3016a28a470e800d002a418425884ad20b600867ec905e801b00ec2ad83c3001a05fc00a90610076419426180010162042c4e3817520b20e7c0ea90410042387407180e11a6641347d48ccd0bc20ff43dd81fe80430004006817f138e416408580b102ea0e7c820803b20ca075400a90610986032c69980571206410a006c01520c200ec83284c30196003470e80a51f52039c699904d01be177483180f9027e3bbc07f8e0900423d4a07fc03700ae01ac93187770f020c04042402181ce4134699819f0042233207cc03b20ca00040e781d303aa3d4c777905906ca422a06fc0a51f52003470e803b20ca21ec1ce905e814b00ec83281c9002a41842f080cb03f600ec832801520c2067c774400d802a418401d9065098600040cf80e301c234cc8268fa900ae0034083905907fa07f444d87b4801b0054830803b20ca03847d485e101c64134699819f019602d477785ad0f721ed43df928f099a215c66a800d20ba037c82d85cf0c8641a201dc001033e005483080cb00763ea40b180a520b634cc66a803d0ece1db43cd87bb04563d4c07f84b12a4a07ec70e85d701c64724826855b07fa058482c80f9020103fe07f8e1d014a416c3e3801505264182115c0a520b60054115800120c2042c65e863c81ff029482d801500763ea483080b101fe18f2115c22b1ea605fc052905b000200ec7d48163033e005483080cb1a66335401e84b10ece1db4a928e1d0f361eec07181fb209a175c1fe91c920b2156c083816101f23bba115c0a520b6000401d8fa902c61b8436e86e3033e005483080cb016634cc02b8cd509624a3c70e80e30f8e02248268f3b1e86410482f84bf1b99058e0e381c520b204060838eee81ff062407f40ad91d23d4a052c03b1f5202ac82e816301c601340008a63046a095201dc03b20b602b405a80b3157241340588a291c3a34cc00086dd0dc6067c00a906114e61d9c3e984ad20be10cc2078f53014a23340c38e8b020201440198af7047e3f948479040814b000405980ad054a0ab41548fe5208208d40298c77054500ee05a80b3016228a4479402180021b8436e86e301660a941548f3b20810036699819f14e621ba000c38520b615c48318d33045638740708fa9002a41842f280e3209a015c170819f019602c405680a520ba1304195906905ba))) (q (ReplayFast.packedGroup 6 0x1304008807b0026416c69992570ece1e3c94780d900ae000416090650bee07cc11c8f5305aa01b40e5927680f7007c74580f10019012e16085390f3220cc85c40138022007c74580131c3a46bc82e803f20c2057c0698189030e3ea47a98d331bc614f43b3813f1dde13340979064807f00448d784d3026d004e026800124c2431c21e40118022419401f8e1d20c612746998199015e035c06a9061209a3ea48d7936d20ba12043d0852d198a009482d80e71029004626e801f1d1601ec7a980f3007e38748318001017e416c0088093250205fc00e8d3321860dbc25487870132156c7814011803e3a2c05f905b008e137403d8f5301e601b401f8e1d20c600041528011003a012c2548d331fca156c02b848d11d23ea411c82d50532410411282910fae004c2138164802302fc82d803f1c3a0004930817f00223ea40d7918a8023007c745906300f63d4c07990c30f16070c1b89061002207a406840bf807e3874000843d036e462c6c7407b807e387400080bf20ca01ec0bf87db197901ee03d906120c602fc83284dd0af63f6482d801f1d16033c77780f121861e1c414878d01f9033e05f9065007e387493585ec817f127403d9061015f34cc06c819880f701ec00f8fda80f7000401f8e1d00f6419426990630a063f648cc84a90336416c82e84251f5211cc231407b80f215ec0f2840f0a0600bc00e8619034a48e49408795232a322c94d403f803e3a2c000807b007e040c7d480cf031207340af9065015e3d4c0f28d11017e3bbc16485d703e502fe2bd85ed02fa0ebc14f8c8905b210ba057c1031f520734832801f1d1606240af906301e6070c06881e900221e2c86180bf20b61edc8c8925d015d00463dc80108207418c03c801f1d1634cc06691af20ba120453981ab1ea6061c1b7810302be038482d41ab893a06ac832857b08b212740d590650af634cc83191af20ba120426e80cd20c2057c0bf85ed234e3bbc2eb81cf20ca15ec65e802f12d9073e26084cd2641073624e81ab9a6603340ccd06320be007c7458d33007206646699060815b007c74581db03c202b47d441999a66007c0cc8fdb23210666831801f1d1600e482d848d00ce1d9c414881502c905b62ce84fa82cb46bc82e415fa0c222c4830882b235e057c831906101a6007c745803f00f64174256905f00f210cc0b28fa902da103c6d98f530ab634cc0818c7482db418482e84c120c641942ee87d51a650596256905f01a6179467188530f7607ec42081c91ea6103c832415fa0c2034c00f8e8b1a6612c482d815f14e61d9c3b784ad0f36215c82f8079235e417426084f50bae059483281f31b663d4c2ad875702063ea20b2ccd9099a00347d4415fa0c21ef46f1413781f20d3c7d44103803e3a2c0c380f30ece1da43cd877302060582096c4d3069d040e00f8e8b030e00040e781cd20ca416426e893f14a60662080c0010ef24cdca8a40f99a6603e482e801f1d16000406a81010ece1db43dd810302fe062470e8503198a1f142bd855d20ca133477781e10f3a422c688829d075a4d62081c4d3000213ec2eb85f503f60724832410181aa007c745803920ba019c2ae84830866419c93381d481f3007c7458f5301e606040e18d330072035407c87b90f6e4a3c92e806702c203842ae40f99a66035400f8e8b1ea6070c0c084d300024be40fd40bf803e3a2c0c0906301f234ca008c0011a22134c00f8e8b0f3e4b1c008904d18560bbc3a04011803e3a2c07981c30f3e05842ad80011a2202fc834801101fb466482e4011838601b402e84cf002102fe17882fd209a02fc82c40f9803e3a2c0e189dd20c20354384836f20ca416c055919120ba156c24088e881c3156c8c840d183de007c2a1814e817f036c99a403b803e3a2c0f481df03ca3bbc7d48f53030216b201bc63d20c1007e01d801f20b6034401b905d09aa470401b905d003e02fc070843b1495034607c9060819712ac830403d807a169a01bc01f20b602fc831803b01c2175c239859d0a3e040c01b8eef0a6631c442f88290f1e13343c4812d20ca174482f403781c2007c05f898d20b6418c239803b0bae000409b8ee11f523d4c699803d01aa019c3b687bb108205b200fc0bf20c600ec07085d7000200dc82e805d019641846628e1d00d6034482f84c701fa34cc53980cd01be1d9c3b6852d0a661eec8328eef09ae17e40f48fa917f621047a980751372032446882d5003e416207ec03720ba02fc83184811a65034601b905d017e418c699848101964184699803b198a387401b905d14e61db43dd8861017e418c01d80e10bae31c42a68eef0a5a03f409b9065197a0342065c037019503467a988411f51032e01d8001019610cc82f8d8f08a1032e82e8d33017e418c23c81010196387201bcd33006e119c83040378202387401b8431017e418c07085d7095a417c03c84db23321f5400084c3098a419483485c10a0211ba05fc0d10202387405f84ca82771ae482640bfa35e02fa080c00100764dea05fc0bf20c2040406840bf817e034628d905a817f03842ff8fa90bea419469980d520ba11dc01e806701a21d9a01dc0e10076387400080490a7500ee070817f0bae00ec82d8d3302763ea40b2906102be033453981ab0eda41943dd80be82cb05947a9813b1f5234cc01d905b01c207fc28d906283ff) (q (ReplayFast.packedGroup 6 0x1c482082e31b123d1200ad069002213848328d3301b218a402b800d1f52002482f8071002a0ba482c4015818a104419f82b90576290c55091cf0c5500460068fa91a66004482e84810042418a008c011002a002482f905d001a3ea404787a11c39004600a800d1f520044004905f20ba0004699813f20c6037c2408e1d0f1220bc430855126ba009200ac00d1f52417400f803320c614b4832801520c23f6c22c4015801a3ea400a800920be12ac82d84ad16563872019c00d1f52008609f8010802b00347d48011027e34cc0bf800d1f52417400f9063090214b48328033003205441078015184e00da00ac017001a3ea400881db002a008470e9061009a00ec82d4033a0ba418c29690651a6600347d4820f20ba418c240800d1f5200440ed80371d9a0044084801f1d1600e40bf800d1f52076c004905f20ba10ac02e8071184e005470e8073033600847a9906101e6036401d806720b61d9c21a874f044200ca01bc1d720c5008611783eb144100560068fa90012417c82e842b098e057c53984590ece156c41384a28023007c7458eef01e2002482f905d098e00347d480010022418400a905b0aba012c0179064802b3bbc008906120ba005470e80211a6500be2fc93368043002482f8021014a418a010c0cd003e3a2c078800920be131c0068fa900e200042ff93370202419404781d3090600dc41640159dde0044830800d1f521e8466240118012417c0068fa9000212b42558e1d20b60134595843d161205fc0d78f530022036469940118396007c74580f120ba00347d4800920be00443c8926924ba0e040b082d50ac641940ef8a2909ca41a416e82e3209a0aec820401189ce007c74580f10012417c82e84c700ba00347d48071058241940ef8d331bc600e40338015014e1d9a006c001001a07240089061005e03742f08e1d0042416c6c7817f03f61ee401e8011005e3874010905b009a0d1201ec0111bc64a3c008906101ba007c74594af1a6500ee004863c8043002482f80110195004e3bc926119464f2a008c01f1d16008482d8047001a002482f80111ea603cc0c08563007a0452008c013007e010c77780110bf6175c01d801f1d16008482d80470012417c00684c90392168c0388d3300ae1d9493b817f251e3b84033857f0aba142c8c74043807e175c01d801f1d16008482d80470012417c00684c9039201c400080f1059212bc416817f1c3a14e482e90b7231d00fea158021007e416c004905f003e000419081770032498407f403f80ea05fc01080011a66041c01f4011a0c6002482f80710042416c00684c9039200ec008403d9d5e1d5a01dcd330042416c01d848f006d00ee01082d5003e416c00681ef000200ec82e84d5231e00ac064803d029500ee00f8e8b008e026c03387670012417c264844d18e61334777803b209a1adc3178036807b002482f81e1121202b201dc00105b60b5c16e9059208241a403b9002806f419c35c86b3008500860f7801f029600dc7a980210ab63b84020817c8043119c82e803b1a66008483380371ea600f4004905f085634cc06a8057001a13240e480710d5d00f60f0807500020b5406484d920d20b7409d40218906008201bcd3301aa007c745803900ae00dc004905f001a13240e480710ac61d5c931879b0eee1e043da82d503f20fec181904d0d72441408582a5010a387201dc03700763d4c03a803d03c234cc01fc00920be003426481c9003e3a2c00080570072035403387670eda20a4413807d0f760b540fd80c909aa417421587890b4a128a01ec00d003e3a2c7778d33007203540338767099a008201dc00d0012417c00f8e8b0ac623a46994037803e3a2c0bf8189198a3872008cd3300ae123406a924b0079003600681ef003e0552006d065001a00446f19065000214da008d065000214dc00f8e8b20ca34cc01c80d500ce1d9c3cd878f251e0044004905f001a4174263805d00e200bc70e804d00763bbc07881c5025621fc01b81e503d63d4c82c83cb258d00ee8328011005e38740268073064a003482e800920be131c215801f1d1634cc01c80d500ce1d9c41484610dee4a3c02e854300e2000464381e9006e070c0b181c71ea64164082908b143a0dac83490c10c6200cc110874f01ea03dc42e845c806f01cc004905f098e0174038800110fe0b540c780c9209a13948348647237e4102017c01f1d1606240af401381aa34ca008c0010022135c27d905b0012417c2fa80ca8023416c0048036801b002482f80010156416c06584e1068d00268d780091c3a00347d4801f1d1606240af80f9002100260068fa90026416c01f906101ba002426d84dd20ba419404c8471039217840fd817f033d00260b28d33007e4184260801320b6109c02e80930012168c0068fa901ba007c7458047093a321c92b8c730ece20a43cd8cc70dee00bc2eb85e303e63d4c03680f3038606044678161258e1d3c2b284ff063a18448f4402f807e4184009905b24ae1db43dd84c100ba00240068fa901ba01e400f8e8b000200ec06482d5015e3d4c2bd840f0baa00bc00e8441191638343ca9280815f01b40e181810ec900260068fa9007e418406e801320b641940e485e1013207ec0bf8d330912002204cc01320b61ee494792571a65024e009905b08e20592006c011025a41840b28011001a) (ReplayFast.packedGroup 6 0x22343fb8f2503962ee2000c24b2342000457c8afb160611542d58545204a38dc81c4001849600040e88e8482ef05dc4a88aff00022c6a0bbc24b111a1fdc792817683c30ec40e0842301e6077452483f88397040c5e0400184960c6c12f81cb00024f540ea8d3e83bf011c3068445038a1c8c330826083b72ec469b848d090241d20eac46b08da00c413640478e421b6c0ed816103aa071475a87232342487c02382a504a2077c5e98dd50636321490041df8cc20cb20b0c5890a3d011e0e981d5038a3ad48d0921f008e26ec5df8bd317962c04125816101e62e720b0c3390fda45e4542873a808f074c0ea81c50e421b9c36c8eb52342092c9e88f2511ae1fb4943804714ba31a459991c50b76024c1e690c50512193a023c1d5038a076c0e987210dba1b6c75a91a1008e2ce41d893dd0a46263456f821102c2318c1ae875117fd011e0ea824b038a4f4446b81e103b6074c390873b19e20ee40e0825103be011a0f0c1db03a61c8436e8eb52342315c59281e11146263410841e187720f3477f8bee83bf26348d641db83a607540e287230cc23ad490f844503b6077c12881e1164a2c741258545202907860ea87230cc207142228c9a83bf2f2c599831b049a27da0edc3b1243e1cc40ebca2b0a3a05420eac1d31d6a03440ea81d70a8a2dc20ebceb503aa487c5a491a11722512c0688a910b2626a422783ab16ad075675a8b7a83a7487c10d8bfb04361c8c30186070d724cf20e7d16904d2006c0168dde839b2574493841a8397097c125800111c640520e3d21f0766083420e41c582221c8436d85231456487c0a841c38e0a0eb49f683e527d642240f28aaf0e9106de9548092835f169456b41ad812246920d5c7cd22bd067e1378d1e83371bf43d94199863651041e293a104de0d2a0c7ca630e3609f20bbcbb3089205dc5d98665125a2f2a0c4c7f7264d05de0bb8181958a189c44687f7066a1b4c3688c8c82ef05dc2be8449176505f6952809282ef01040494165aa66060495441638a8a1e8a0b0cc6309fe315a0afc60d26b6092c48f414b8cce0c1412483d0827f126ca0a413b84960944814413780fe11aa097d18d17ae1cb417f8245101a5334165412d8b221962095c88504963582090c35517320c9207ec24501f904568eb8d388217048408c866b18fe3552084c3af0b4205bc79e920a820f2b8c10f410591c60b32081c66511d9040632d8d8681ff01f42c3402f81d200ba07ec3b5120d03e62ac917517f6180a07bc6b316161d1a07ac3bf135d03ce2dd8a4681e30c6c50f80e784de475206ecbcb18d20f1460f40cd81a22e2c066800f019d033606880cd019d03465b780dd171219b406840df8382257400040dda446033a06cc1590ebe407206bc8d111a5033e05f80cf1712035c5c6827f01261ca476e828901b22d1c784880d0e5a4c5c4e494f481b302fc0678b8901ae2e3438380d9050253d433086771bad03660678b890e0e02fc06b8b8d04fe024c3948edd0512184c5b188f90632526c406872d13924c5a06bcedd053209fc38188011bde1f0c1b18e82819f033c3368b6e81a70eb435440cf819e2dbc068cb790c1a3814441888f0df637a45a340cf97161bac05f90c70c1a009412291828197374468d40bf81a62e245778b6f0c1a2544441888f017e032c341868d01a22de2065c0cb17161b6430c9233017e032c5c580d701a62e245778951111a1f9c3e88251049e2dbc3308b63060a0ac414182870512385c06c8686817f032c5c580d701a62e245778951111a1f44128824f0cc2249405f8b6301ba033c182867b168e0a0c1be871e817f034c0658b8b124a09441278b6f17120dfc05f900e81bb032c5c580d701a62e245778951111a1f9c3e88251049e2dbc3308b63060a0ac4141828705121a1406cc6b30d6a32dc79540d781a62e245b7866501962e2c060943116f232fc22a914d17024f241c740d381962e2c06980d58d36184c33b8cea81a7032c5c580d506f6034a06ac0cb28aa2e2a069c0cb06622e2a068c6f70cda3912067caef060a2bbc1278db112a1032e06780cb1711033e0de8264819b2e2c3388465171a25a44aa8a8e8197093c8fc40bf88aa2de2057c7270e5a20346a794c9203a16cc116877e815b0eb41858296814f091401240a59d4a1c6c75e409b84960c1432a87ca8127024c5fc8de917ca2d545cd8099889219cc125893726b5024e9f18b54811f1fbc9ad40859c562b3203ec60504a501eea5588b480ef04a44c6917c80e700d4007406789de12ec495883a80af22f4396404b8b1a2f5a023d4cf202d010e2ca88aa807f52fc1ec403d872a1cc201dc415049e07d461b403986d210a201bcc2918d607d457040338e9618ac30e402184be000200fcacd08aa2b0a00ad4bf0eaa30aa009c289061900462cd8f3c801b12342498fff23264012004c24915d5000600f9061002200548e0801d001a416c004905f000212bc0098e1c803f002482f800d05150056006905b0022002482f84d50195003600f8e8b1a6600e4008843108ce470483084bd09c241940068ccb20c50036008843123824fc491f800d1f5201ec09f801109c24194699846720c2036483484bd0c52015c004905f00e23bbc0e98021002a413416e82e91a021d6c82c873314c60cf46878da100a606b427540219a660364834800920be))))) (q (q (q (ReplayFast.packedGroup 6 0xfc26e8a0f12ca27bc0a78169034f0ee431f89e482d301b4037921a829f27bc4b28a0f00da270c1dd8a3b100a207ca0a400b81f6431c0b490c700da01bc005894104e62712005c0fb007e10bc036806f0016053c1f8899f078a3d820a7c06d00de069a005c5a300da01bca5083bf0de21bd43798f6107e207ac1fa82f91ebe3d3c1ac800b1d9500fe037803f029e07cc03581a51c5d0a061be90a484e74e444ba41e380da01bc4a0893d12ca52843798948829f00fc0a78edd0425068e4d183bf133d05a64b289ef00da01bc9c88998829f18a401f81f301f6431c492814f03c605a452081a5140a1154513416980da01bc2d586f113a636344fc414f807e07cc07d8629124a0694035806f140a18cc70d814f258638a20a7c2730e6a283c4f783bb138500fe0f9803f09a61a04863867f029e1af4a15845303624a541518f2f1e7600b49ca87010e2a068c70a414f89a653040758031185605a420c403f8d0207cc863867f29be1aec35f82a3005a00c401f875523de522c22981a326061c0438a8717026a053a0f9c1f30cfe0a02141cf931eb618cc7c2428183e6431c036806b0d020a046fc829305150a060f990c719320a0414182eb22090a0e35e806d00d60a441498de1052e37dc2ef8282852f01b4035871b1bd50a4e269932e8523431c036806b01aa1e8410989251bca37ec3198df0850307cc34090c700da01ac1408df505171afca6f92d8850703ec8638282850307cc34090c701f60a0c036806b0bc21afca6f92d923de37820f9c06d00de3da40f9828b1ece03ec863828105050a2e269874b0d0a166c4bc4281946a01b40378280850701b4035806f13fe29940498953203a20243f28f29017d0a062f087a11e6907ce036806f1ed2137c3468a3501f6431c036806f0f423cd40f185e1265e3d9a0f1c06d00de27fc53280931b1a1bc406a821281f7370437e80fb1da5069e1be8f5e81f703ec86381a703c61d14037806d1ed61a14036806f0c26186c10989251ec618cca598f4e83c7503437e867f23ee07ac2bb8d4a834f03ec37e90c7034e19fc8d291f7061e352a0d3c0fb034a07cc6cd950b03c609cc1f740fba18e03ec0d288a1218e01b4038806f1eca0bd434e8240834b06940d340fb8dfa01c4035806f1c5a301c07d8d9b23ee1d0c33e82f681f71bf4035807100de38b46038d4b05ea078c187869d01f509ce035806f06fa389a136c22d1331095e4e28c9512e9094e4068a14847f389472c86331c9508e641d8212846f24e411ac6f5294108be4e2899f283e27ba10fc21f045e08c62ac8000845f264c117895f00d601bc11883ab13d2393c64a4231996a087a117cded043d08ae79492cd0fc5088e64a8992843f087c1128a4f00da01c403589551252088c2b384ff1479088e115821f044a293c03881ef0446459c51e4223844a08bc53a899310ce21b48f2880d192a27a41eb8223137e44f44b1895e845f087c11582251326293c036807119b616a4433886d10d6479440688dd192a27a401a89bf0dea53e439b83b90d1a187489e895e845b3f0c64a422b844a298210fc21f044b155c000421f843e24a4112859b148d08964c9806b00de27a464a88090fca3ca4115421f94c2164c10f8a750e4a01b4035835f12be1cb446387b1109a06541128bd4843f01b4035821f246a264c72e89e9192a2024405884b0f5e549c4948593032a04441908225045716648e2895e844b11140388ea08443325418e880723ca4fca10fd23514c108164fd8a0f00fa27fa0cec2650b42462c0918265040a2c6c224819d037a2cca102c1230b22087c1028af8843f0994007821f126a017c5868b21037a0f1458e86631ac5087e2d18265043e08840d9850f164108862c88204843f164402f82058cde22e2032ce6d22ce055c24e8064824709940918205043e08840de8591044a22d498e804117fd08963208c568443087c0918205037a31a210fd2150246081410f899b212a22d445b931d16b603bc1b98b86843f048c102921511c9086e2c88092842b19342ec93c2824719c46bc40ef875e1414316816f01de048c63b410982120c82102c211054a08143308256840b081410a8713116a23bc02f4215840a152c02f421188ca003a102c205019908361ef83111b95080e4f188fe836f06dc06641ff88624e0a0fdc43f059507e65d7841f04de09c46938ae51dbd07961888a79084507864c28b5883bf0f144eb41cd8062186c14d81cc83a70c441e341d1a5fe09520e6c6851b461a220e5cd3d0bca33fa0e3c60d0cce398a0e2c2311cd506be39383e682ef2b6c2d581ae82c3177c3e040df991647da068ce0f2279011e309864323321a0a004c407247e122a000c37f243e3ad4023800101a22d0c00483b3039a0082004c0470e460004068860d243e2d0c4c191a10cc21c8436c8eb503c209445758009128a220c446888f0fce18dc3468685051245a422d82b081a3037c39287230002011c33087210db23ad48d0921f03a6071c06885ab02ee09440b0860d039615140e2825f15063a8c2c990788397185c7318ae8838b425c7f78e37115227b20bbc3b126c6078206fc001008e3ad48d0921f16ea2d3422a825f0d4e037c57a41618ae645a434240018e421b6c0ef81d302c21c8c0e38047038a198475a91a1243e24ec0f08251049605dc000832d12a2) (q (ReplayFast.packedGroup 6 0x24bc49085910016248448b8a6b122500fe10f800b121e24840878097125e00fc6f48904812f043c005806900e20d441098913122e16948b384ff0dee11542a293e68067002c03881330066025c04f891b124223fc48b916710ce21b48f2880d192a242c0e18905226a09142a3409f8066043c04b8133043e027c0518a4513f6278c0fa87ab0f4e1ebc8f29287104632544ec81c3135a327420081110772155c6cd9437289e469c74740a3843e04cc04b810f013e01c405189ff13f2459c43391e51bd24d6c4d140a38066163c10f8133012e043c04f806d00e2028c51884ff0ad6219c8f28de926b626ca051c58f00da01c44f181f50f4e1ebc8f988231d2215a204fc06d00e201ac4c38975019a26040fa84ff0acd025e099800b013e025c050c9870b1e23fa04bc069021e00cc37e809f0b12154c6a185a30266002c04b8f3d1216163c4ec4097821e002c10f806d00e23254116880b022221ac42a84fd0ada246c4fd818b1006025a04fc10f00661bf4099800b00d201b4038806b0b3a154c79e8d430b46027c43685691236261c4ec8c95045a202c08887af028a064a04fc10f0b3a3cf4099800b043e01b43d8880d04ae027c64a8d4122ea25aa04fc06d00d6053c4854097a2ea26b2019c16900662994005892f026629542c7806d00e201ac52084ff0ad6159c43681ef0f62065408880fa806705a404b813300da2914038803319c228c2019c169012e00cc0998a450b1e29648c440978266087c036806f012e27ec65a83ad130e276480e880723ca32ca04bc03301b2045c2c782a5012e027c05080a300da02bc0d18cb481b332d4036807119c221ac46e886d101a16c427f858f021e087c03783ad04ae03646589175133d068e1d689d2822f087c4fc4033801605a4490811710d6068c01941178266002c0d2891a8067002c482821f121e04cc40588dd022e3c7c14e868d00650696036807119c2245a0d1d175021d05a6099810f0016087c036807100de175c0b4890f125e246c0d18cdb0b5200fc4368905101a045c193829d1dfe0f3c1404169843e04cc036807100d605a452a8a0f03ea159c27f8a4082d304cc52c816913c6164c3d8813314b21cb20b4c5930266087c036807113f6462466d413382d204cc6a8896e82d3043c0d381a500da01ac0dd87f50f5e4f6c0b441bba7b632720d3c10f0266166479e8de9133d0696099800b1aa2242a099c00b026623fc116811127b2043a099c133021e06940d38a6512b2044413641a780fa03349ed822c834b04cc0d2806d00d6278c4a687a7250e32540878de912d506962ad810f0016087c036806b040a243c2c98975192a202c3d793db032904ce0998e530347002c1d681a50346242c08b8917101a355a0d1c10f043e01b403789e30f4e45e4943901d13a61cec9e281a2834b043c10f8975138a27e464a880d11be1cec68381a39bd2068a099c10f0016087c036806b0266243c4ff85971e7a27144ba8c9510161ebc4ac811102d316540ca41338e4a002c09983ad1a8a24842ca806d00e201ac456872d10961ec425c8195088a2f52099c725021e002c099890b139a24b440b8212826701b4037901d100e47946598807110e043c496823912f5045e005821f00da01bc485901d121d043e10f8a09001624a4036810f14c2278c3d391f30266045c5274133801624a410f8a09021e29844f187a7250e088c4f487af0f56164c46387250d9a1b4453a85050b32264c4e78a13274d043e0998a4f00fa29d4392800b125201bc4c9816912be09340874169932604cc5278597001624a4036806f1e7a27a42ca8d5e8267002c494806d00d6156c2c7813310da1ec40a7c195032604440a2c1ef01f716744918555056a540c66291910c061dac603400b801603ec2cf81450fbe4a1c1118fb913d10516005814512be087c504806b1219051600580fb02fe068465a413380da01c451e84ff0b1a15aa07dc00b14c203ec527858b0e4e46240368117a5a228f207dc00b01f6257c08b801113d1045e0058993022e298207dc00b1326002c5308133149e087c50480fb137e01b4038806b00de08844f48e8114ea336c1828247055d04ce005806d00de264c099939113d104ce005821f141203ec4df8a610d32051453a83b90b221c9497440fb8016264c0058a6101f6257c005811713d2087c5048011149e00fc4d28a74822f01b403785911abd03ee10f800b141203ec3ec89e881f7002c5308591001603ec52792cd06e503ee15283af00d201b4038806f0b3605bc9df8c7d18f6129433f829f0542320c08b81bb0265002e10f81bf001500fe1e2806d00e2336c95794f88017010401f800b06fa01b4038806b1c7206947b8403f801603ec036807100d60fc401f816913de267c1e2814e82d303ec005803f07e201b4038806b02d2270c1dd814e82d303ec005803f07e201b4038806b077e053e7bb81a51c7900fe03689c5141e27fc4d188af101a237c68389f8801701b401f85a3029e002c0b489c5134622bc9648d0282d3002c0a7803f0b4601b4037816912de08d44b54169a18e00fc2d1814f001605a407d8221045d05a6036806f046e24f2005c0fb007e168c86381690016078a0b4d0c712822714036806f04e5002e863800b193203ec01f84dd02d2207c0d3941482d301ac3f0890c829f431c0058c9901f6) (ReplayFast.packedGroup 6 0x2e00592548137002c7a2408f80161e12038c62b0139008612990c4801b16a42d88bbc8007000c1288021136a0032010c677286100360068733013e000ca638b31014219cc0108d1301962cc4038871b175d01c6051813a8043003417f8733014226245c18b310cca3b3c44687d122be2d141be8d130195003604f80030e660284057809b0cca00845b08aed04a226d4163888d060a1f44805800d050d008603880030e6626d404d80a10cca0084767888d0fee0944057809f1a2644f45d3808f177501c63888070811f0c1422a900080e31ccc05080af000650c44da809b0042344c128809f1e56023c0389024811f000c399943104a226d479580a1015e026c0108d13013e1c6c807807188aa0c146074021a862008408786ce80431ccca188003136a094404d860d014219940578aab15fa023c01086f900e2097c448871b0c7212047f7409b815e026c5c140af8cee02ba04dc0b9013e000c39980a118362cb4126825101360c14805800d9ff61c6c795800d131502e63998673014102be37e871d015e290c35186970d8102be05c80ae81ab0934708913481730bcc52140af800626d41288ae30186027c05780b91b3607a48068f9b03ce33ec55585b9174d02e606186fd017102be061809f0dfa02bc05cc3ed07d237ba057c733014219cc00189b504a22b8c04f91f71a2602bc38d86b3175d02be7d2900b2052407c1fe8c1b08aa303a04fc0030e66028437e800104a226d49118673013e02dc05880c515c60f7c65791f71c6e02bc210871b06f643b479c900a815f1ad45989029014740dc23e8d2a813f000c06a879701be02bca1b809f0812488c37e89b5052a028c128800112aa1ccc05081791b9e040c28c80b8813f000c06a879701be02bc04f84d72655037e0518315272e1bf4001872a81ab1bf4a3640af8e7229dc06f40a38002000c051821d0bee027a051c6fd2446000c128879715560dfc28b828d1a2e298a001c0ff00062b8c46080030dfa028a001c0af1cce000a057c37d06ed000e39980a106a2344ca2780af0dfa03ec06380b50d4a083435d850d06ee3cf438d90c7020e040c06a80031b1e04a206ac51d0251000e0018a2b01a9000e00191710a45040e5638ad302062b4207dc73301420d4468980af14721b0c07d810f8e360dda07dc6c30b9a542ca2780012342066c79e83ad025228ac67e851d27460b4c514800681b3443435991a481ab4e8c0a640afa8621acc8d280ff1615028e0618ed3134a0fb46f740a180be01ba04fc42d0e72366a04bcc5d1382307204ac88900c901be61d806f18ca19d48088b8680df155c8f88c6300de2f248ba8c5f02063132037cc63170e023c448806e80e3097c336808f04960a12037c6fb189901b631d84ed05563fea035c4d71d5101a6273893080cf164403340658cce42aa01fceff053a0ee4201864480672fa47fa8c0a801700cc0058065116a3764376867120fa2602019c00b00ca22d46ec86ed1292002c03288b500663764376806d00de00fc45289d3012a260201fc00b00ca22d4034403380ca22d40058071007e1bbc3878675144e002c0198065116a00fc377870f0cea4254109861300d6235c40f8f1f02621a343ca8946807f01c403288b5007e270a038c00b00ca22d484a8a11042501ae03288b5103e1fec005803300e201ac4f7899f12de0c6c84a92ad1202084a035c065116a1fec005803300de01ac37795111cf609dc387406b92d6325440487e500de01b47468245001601ac0128f29218e24e2038c065116a00fa034c4e91bb21bb4520406580ca01a403887e1001601ac0378933012e536405382b2812f24cc091800a80cb01a403888650f5200cc1fd800b059e033c1018011130201944c3406980d201c69f1800a80d32014019806d00de25bc80e8d41071a26644b583b9257d00fe274800a806700fc019800b00da01bc03484e900e226641258e8d00e627ba04ac24b1d1901c6232803280d3025c019403f806622d4034835f100a1f84035806f007e09241594069916a2194036807112aa025c01a8465012a32d403489d913de336c0494097801e002a04ac00b0ce220143f0806b00de0ec401f8f291332028470c4069916a201464a80cd0e52219445b806d00e2266466d89872a4e010c47f403f801601cc49e8c95126500ce019890f12ea00fc4d18069218e250201fc975007e00cc487859f001619c404a8a0f1e5a462c4a0409592ea00fc036806f1d020d9c4e29391128100fe01f824b12e900fe4ff8033121e002c036806f033a048c4a089751d1a27141938e8100223bfc50789fb077216a40a04033801605fc132400b807e087c4ba800b134600cc4a0806980d601bc115400b821e002c10f803f00da01ac8ba89ff0b2601a40ca8111032607bc1be855702a901a610f803f12ea1eb43f2821f006600fc4a0806b00de3ca201fc033007e24cc019803f021e01a46f4893880d300cc01f800b00d2254c4f185810f5501a601f8033021e45d42ac893923e2057c109403f80d600fca348212807f00cc087821f01a9002e00588ff021e00fc2a98033001623dc087806b00de47c448982131e520934332860d13621f8a01fc00b0066043c034807100d6248401f891b0a0a166404b809f122e0d4404a821314de244c2778455096e31e4944409f8016164449040978016))) (q (ReplayFast.packedGroup 6 0x33404d822500260844037867118820f5404980a72919011e04d82250026028c45a821100de1c94a55402199d22c1a009c0470136347404d8465008e026c5c280a917ee3174037837903820ee46258013004102a6023927d0135011e04d8b1717ee011c0028b2f11d62e12023c09b006a1c1c32b8047108d02768d480a0813709940458225178e025604c801081170894044c2651709016e06d8693103621cc047809b00b60d22040c485002101ce23c801080bf1124008404388fa004201fc49300230044021823100e600fc604805f01120044021803f0aa6020436d86e70e021dc45da8111078a32743f687ef22f2207c90484010b4607bc48840818086167401f80811f722f9c04584131639022e02f83bf1fba0222040c03f15821654008804328e219842ce805f011200fc04080fb163a3cf402b8be680bf00fc039805f1889022601f807316e1010e0218de90021010e0218073925a0042021c05f007e31145da804318122dc401f8081157a012e073872c80870894008403f807e017c0258b74807f022c01f80730c52012c5ae801100020c445ca9319031d00fe1fd86f100e6010c1928089009600fc2d58095019e1cbc1d686ad04c5022619286670086020432c801107f600fc2d58559019d00fe1fd86f100e6010c0448b41007e1ab4939403f92fa3cf4469832705ce0d041f18fbf0066038c4098a89007e0332044c3fb00e6017c19e825f078a02241a58b5106320d0418580d2812b16ac2d880cf1a8a2db2045c2450cce1834021808120f101ce0218081038e2ba4025c04301020252021c0430096017c2c48731076a29a2025c05f00e6010c5908b75067a012a039c04300e6017c5dc40738086017c0af8b74808701cc0218ae90b12462c53d40898c1a0f3419186f104be199c44e834b0ff61ffc19988930a6a18e2039c15f00860044039808915b22e5c08991751d710226582831d13da4ebc03240738086162479e8731075e0d32021c0430b121834333804b00e6291c3988b5d075e21c4184818d151101ce021804b00e60fec356813e80e72d04008858916ba1cc41d988fb0c2d012e0088951111a1fdc4b3804b1bd22e5a025c01112a222343fb93f306321f9c4128589148e1cc41d7804b0b2a2ac409f814b0772096c0bd404b97460e2c54d40438b1225440af8dc511061fe444e8b5d148e2d42019c0890116234c19388d11f7e39c40b58416802300440a780110102028c45b8033008622ac008804b27c6185a025c34d0b12155419b8f3d1229010e0088671015200cc02190c715d22c743e4809c8087004433880a9037e00cc05188b700be01cc64880ef0b9623c40f6804304160a7446981cd04ce234466e868b216652cc8ad84bd2136427423f40439636041c58c4033814622dc45a8671024619540df808100862a22008c033009605541ea84690066012c0aa8011162d05565b98011187202040aa8169163e09340bb8ac30b1e1cb432e87f702220cd43698a57056905de0aa859f1f7200ca0b4c155059e00ca0aac04b181600cc1938011187230fc0aa8ac302d2017c13f8c470eba16a401f4169963e302c0aa8b730102091c4ad4155802230e461f858b00962dcc019832701020ebc0aa8b1f1d02311c2d4824d118e097443586d50d96227c7d6885882ab30fc5b98033010209fc606812c80972dcc0aa80330096288c0794155976e00cc02583ad00be311c0088c39181606642d4815480972c7c5db8011187202045b9858d277d00ce1728b73002230e40198c3f0b1605da019c04b00be20646058c4717d22dcc0198b1f002230e4040858d0e5a0a9c45e8ac2809700cc68e8b1e80672fa45b9801118720934025401196e605a40208011163e09345f492a50fde207c02f8c4702d2549c01941699586004458f80810a0a16644f5401196e600440bc83b502d205da0bcc011158616545f4808100be311c39688bd06be302a0bbc84317d105a62c88155996a30fa008c27f000a02040088ac30b2a025604a88ac829f06cc0ce94d904c905162248499107501b631d806d1c2638c20a0c59d0aaa1804525413b849e03c2099c9db1b8d045e18281ab0261043e0bb8adb0a7e2b3a085c6bd0e9222ec3a340f182fa0332007c13b1bd2042c00790c71595003e08b8c4f0b2203c462b800f18262efc08581f51ab62fbc0878f3c822f03c462b807d18922dec4078bbe81e32efc0788c4f001e304c3928b7b0216039c396859508262b2a073c3c5063620943fb876307fe039c89a40f1801e304c5df83c50e4a2dec2c8872d231a1d8c078410b96f604ec192810b22ea045a085cb7b001e304c59281330276093432a881f060a313c20281f5159637a40858bbe82772dec9f18004826719cc192400f844a2dec1258005001e028c45a87ef254a00d45f7411781322efa087c1f5021e1c9c2cc8c48821f4de443b8589064a175c27790bd241e1df42d18dc10009042e627804117de1ca49fc41078e4e3882081c5eb0d8903ee126865281bf44b42ef8fca81971fbc65940b9987a2cfa057cb0f114a2f62051c0a30ce2376437692b127c62dfa051c0af1d02028a057c6710e2602bc7338e810a86376437586e70efa1e0c17d90c702163f6a057c6710e264ac42a440a38e160d9c73383f30f9e13e433c8ec8813f0944012409d960a2fa402f86ab17d5) (q (ReplayFast.packedGroup 6 0x50c10b90c706be0c440e994a313a219e40128c6f1b1e148c36d86df0d36197c3bc8eda804b1a6c0128ec082c7058c008401380260782042c0130109007e009801e806f004c01b4005802600120bfc013129505f6009833a82f7004c71f4179802606820bbc013175905ae00993c082d3004c9a441558026153a0a7c01317e1052e0098b7c827f004c5ef413780263082096c013150104a60098b66824b004c5ac412380262d2a08dc013166904560098b148227004c59d410f80262f32086c013185104260098c00820f004c62c40ff802631aa077c013173d039e0098b9281c7004c55b40db80262ab206cc01315c1035e0098b2681ab004c57940cb80262a4a05fc0131599028e0098aa4813f1994008409d8a0a000a03dc2990d421d2a012c07f056e106435f402184020042009c0210026027403d8024813b028c45a88850ce2027a03dd0c700431d8401040558afe000a01ac3c30005008613280211cce0152010c8390246027401a89fd004252ac04940219072048c01a89fd00f6008405188b322f20274065812315ea02fc10a889680ab0084338809d110a00d434e8705140e20dc0de85050482379c49283c90c16186c02a811a813b22d404e407b806a06740918b11014627f403d409f848a017c3134035813e20e40ce80a3116e047c0848034819f07745298a7c815f092c54a40a989de0042050c3af29b20e8a03bc01100de15642ce89ab1cee01da037c5590b3a01bc36780a100561bf44bf8a0c8143033c05486cf002244342b986b5014202bc0fc40a98152033e03786cf23e22aac008938301fe46942e2884523ee0284057814d0bf20cfc0fc40a180de44340868431035901be886806f01421acc8fb40a181421bf48f88aa88143028406c806e81430044037910d23421ae405780cf0dfa17c4092801100de443435c80af05f20282067c02924ca0282037d10d014e324c03740af81fe0942054c6b32219029e09480108143076c6938edf1942218c239819e80df46942e18d130c964ddc41a8a4a80cb01bc496800f16be029c050824b02be01945d2888d11121fdc51b92a5015e305a053c06f125a0a94050800f014e2e945af8c3712a2223444487f7146e4a9460b8e8117b1029e007860d03fa03545af40a180de16242ca858d0b222acc0018c110a0a25642a9851f0222104c8f8844516be2c3c007824d022901be05088b500de2d7a050cc15013b028c010406f910a01bc032800e80df01bc04bc673002101be3f7824b254a2f6432a827f161d016603e8002808f2684469829d01ae2874628403586e6000a010c09d04c9004e13284130339002e0ac8d528007000c0058013174e00842ab803516c1004e11280208007004c4aa800b008e306c5b08011004245d41be8c190006092c607806f0b9616ac22a90fb026e405a023d4430041002e023802100162d148ba800b0042004c4968b8300b2431c57640598042002c001806f0e4a53d40e34047812e002c5768021000601bc0058013283e168c52d8b8080170084001806f008e012c05080470042000c037801302fe26d404d920524a651040d480db0bb6072426882dd00b2002a050c0a70b120282053c021000601bc023804b8e4a012a050d18b0025011e0108de90026008400180630042000c037824b0026364c023844527bd018e9ee86e30aae16846a3820f00c6296ca378d7281370c6c1e287f08043026c050802103e2004c04d8021218e028433781bd165a41f45c1409da18e20e40ce409b8136008404b86e9013a2c1c16f8aec813b008400981bf0245026e02080128043008404bd0c70025011e3928c8d03121cb2010c021170a2cbc1268047178e2f5c5fb8e811b5e022e12e86d300be3232023cb85165e093401091350fee02745c28b2f049a44d43f9884b1112011c62e8021089213bc41d84b511960012023cb2f008e2fdc5c2824d00422f5a023d4d90025008600981bf2781004e010801304ca011c5c291750ab2000c5a2806f078a1bd46ac859d04c5011e132824b008e022c002815f0c1a199c5e3809701421c9473490788117022c0088097808e099452880210ce6285c6d78e690cb1022e023824b04ca2f1c0448a1f142201ba044c2651cd1011e009802122ea156400191f100de1c940238bc515a616540254047800601bc392802122ea057c3338d990cb1004e132802100262d8460e91750ab22e9c01ad1f102be306a010c021008e000c0448b4500de00d40668a8d11322dda044cde90041011e0108de90042000c0378725006a02243f987ed0fee1fbc44491790ff2207c39685bf063632c48ea8557021e097c02391f118b50226044935b153d0226010803501124d6c2df4089800601bc392872d11562094443804700962f0a023c00300de4cfc2ab91f100ca2f1201ac013004224b460d800300de1c9460c8b610cce04b2010c0130042099460e40218042099462e402184ca00845fb8035165e011c4e7806e808f2b540238bc71132312a023c327144a312a01ac26527622b540098035060a025a01acb85049a1c943688daf01420cd417d87f3000a2224a19402181120c7401a8245254a1fbc40f8265004100d6012824b254a1fbc40f831d00432b540fa87eb0fe201bc1dc83bb1da61c145e340138116011c112801301360844037803510920082023cded008e) (ReplayFast.packedGroup 6 0x21a02ac09d00a904be0619220800b00540738125077e004c02c80050b4648ac0b941078e4a041a051c179025d02860e3818108ad021e278800280ff341468680731a1100ce00785b1134d009e0198027075a0a742f4861d074a1a7c050808700fe02b2043c61d0d3e4d541338a39010e323a050c69f053a0eb416582e706261cc40509261003a02f2043c29d1dca0cbc1d683a50bd202c40438dab014631da0cfc24d0ca61b349b4419da02a00fc68d419b803e00540b3872702f601f452340d1819a034408d4195a706147a0bfc1d91b5503de6618ebd01ee3afa0b3c17f236d02be00a80af0496033454381df150500ee61b824f1baa3a8c01d8830826f00fc6b441239c92010c655410f821e329401f8e46821f01cc0b58ca880f301e47c0803f19e501e6039807881fb0e1c64b803f14fd025608d80cd012609342be86610cae3032002c8ad111223148bc88a324e6048c36386f10c3e0014330865680f305ac67b404b80f2000a023c60328de03ca013c015082602541d780fd02ae16340128033004e1c9430e88d3008e1a3402586c91189009e0138095812a0ebc07ec033053a0e92013c0ff075e1c9c2c5829d00663bfc30e83a506321a7c350816701fa009a025c0ff026e012c08740bb818a02d405d84e280ff01fc05e4193844a272a01ec07d007a000a02ac07d00a9063e125801302fd0636088818b813a01f4290418989a602f20c2c44702d6349a0c0c49d1d8200120bec05909ce017c48e40598e4a1c9c02c80e682e7011c06a801f0196005407387250e5a1f9c104401188e200420b8c47b002105be23b801082d712040084169891200420b0c4950021052e2418010828b12340084141890e004209dc475002104762478010821711cc00840f7892e004207ac545002103ce2ad85d481b7156c91c40038b0a000a05fc4a5000502b60b880028147129c00140a18aea000a04cc5bd000502560b780028113166c001407d8b32000a03dc597000501c60f7816080c7535c031403992ba0be401c4047802a004e009868d008e00cc30e4047808e03342c880e7004a04a40928047019a01ec1df807124e5011e09280e70e4a0094209801f118a4a1c094889711ae03d407387250826007c456888911860042009c0250252039c03e8047019a0b3c2098125077e1c9400f80cb118a19240098d4880fb01f402380cc80fb01ec012812901ce351420983ad003e04941df8648808f164403d80250252039c39294ab008d01ee72080e6808f011c32440718b56052a023c8d707720efc78f812511a6048a00fc595011205a4282938d003e011c0658095014601c419489f0808f05a4023812d049201f400884490ce615f4065401f800a022403d80110cca1654224883b025a02fc00f80cb111a09343f387f7145e150c0a287e905fe26f203ec59501b501ee0b48595008d01c6285861480cf11540084061a25614cc78d401580fa00546f48098802b026437e807128ca019c1d7807b155602b41fd806904a21a7473380a11e4e061412187a502e61b9416c8619210e005499592d923de018408e81b4802b026437e801500d203da056c067218e02b4740846501e601a4085813b11ce2c42085c0ad140e3a0423280f30d3a090424e8bf5002103ce0568e81002a198403d8c3716ca2f7402f857c815b019c02080708133005403d867880cf0044079807d02160054330807b00d2026406680ad150e2b9c0338b64815b004403480150cc201f4079810b00e2026406684ef262e0d4c34e8ed31e4e0ee42d18279015a1b943058e051116223443e88250bce50541b640998892092c04c818081a30344087410b81e60f0403840678892020c03340f380fa281c382869d1d0211947938241076e1cc42b7872a815b1b7c773407d802a01ec33c8de900d2273c038406b9f7a1c6c7e84015802a01c473383928013002400840159d9201a44e7807d07d202c406180b709e61adc085874d0dba01ac1d48c9f002901f603e94650db228b203ec4f3072e03ac688407181e602b403886fd00d201f2079c22500e103be8d881d0815b160c038407d9bde286c793407180f6001403e817f004a01c41258123024a04a43948e7480fb01ec002885b00f60014306806900fa033409285910cce250a03ed35b254a03ba03dc6a30e0620045218ec10c263bc48d7903080e301a4863816880df03346a9809280d31a7403e80030b1a01bc65a806907620eac39585c700221b640028cef0d06139c6fe406980fa000c2c6869d00f60d9c1148071000a1b643418cb5002212740348fec80f71a7403e8cb500f63c9c3a483910e5501ee03e869d02e61b640a0868280e301f44d283671bde540403d404782f232d2019c2cf053a273c76e8005075a01c44d083e3064e0e9c0ab860d0066323c173831314724c1c12280470202099c30c86871c2e1274252800302d605f42b4909d10ce19844d84033875a394c16789cf053a01c44d080330a8e0eb41f083e3004a4212038c2cf139e0094a3c8071015a01049ae8546815b0b3c4e780250c560a741d680ad05ce0fdc370839b0d120f0c46c402784ba039a012d0c7004a0ec418883790382108c01381e5042e19e449f861307b100961d88cb50622009435f85c90d85009601290c706be0ec49b280f3149250ac1fc85c703ed00960e089630292)))) (q (q (ReplayFast.packedGroup 6 0x324065807d013a147c515818b2706411c0ff9393086e0154043800325ba02b441f91f1012e09a4067802f011618240a1819d2025022e027812f11fa4d0c18b831f011500be002807d013a000c05692dd107e015401780af02a5033e81d8d2b02d640a2065c55700090326002809d27b9031e2ac80048153025c02f800518a603342ab8de923e22f3c634812b28a6019c12f88911a5d028e000923f185901de392809500ee4c5c051800f0cce05ca051c0cd0152033498b8162813345448ac816b1b6901de00280a30aa6026403b8a4b0db61b7c77880a10e39026600280a30b3a154c14780cb0c1239dc10c80c7031602649c180c9086e537a063c0050b3a154c06586091cee1ccc05180f3018e139426e80cf0e621a1c12082b9117d033e0278f3d23de1afa065c0050e66028c2ce85530bf2032c07080471d2e4e0c21b80a10183030400240cb800a167405185f901f228ac2a9818b013a4e0c9c98437010e0304057c005013a1c5c01e86e4814700142ce85530146062c04e80552726147a051c0050b3a154c3018f6d0146147c434950301c2050c7da86b3024d028e00286db0dbe141c38e818901431acc3414095925a0012042c0731dbd020e18e831b1741016604b855e80a716c42d48ac8809f08940024027823a04ec6c84011802205840a081711b0500460138d8b0022365a026d14702de36a2013c169008644da00fc26b04d2030c01681348033006400f8d77028a445a00fc10b02de35f200cd1111aea05ac88740179aca43a40b5814521ca48fc8714001800a007c38e86db004e001c00b87230b421674000904704aa00dc4e58018804f001400f871d0e020004128859d0dfe43b401b81b1220a09f200fc0051bd2009c00f87210db6075c00b401f800a37a401385a10e2e007c00380171c6633f42a3401f800a47c46f485a10b3a000437185110a260d5c053801f13963b340a6404b800a000400a91f1009601343938172809b00cc63481991795012e393806517520f9c60f4049a04e40e40b58d28804f005400285a1000237a4330807d0e4e16742c4803b00be46da012d1f1000900660028017000e37a400c8cc5273e1b0c75d87171c6500660028de9000e005c8f8872f1a464c6403e859d002a0e84393851d0b12111400082d30032198438b86b9089638cc8608399073e089c0254019800a37a400b851d0b3a28ac0a68037285604d200bc51f1496148c7fe8007002e00141ad872f23e217f407586b90e3a008473e94e90885005e0028027000a3ff452580170dfe1c0438b80050002029c11d846c802f029c00b91bb06ad005e0538c93235e1b843414007800a21a400e80070a4600948f8846a800f001443485a10b3a006428e804d00a63b1c003819328561ae438e87011c29001e00291f1000a014c434804d1d8e00dc00b80190b1216742d0807d0a3a0bfc02487210cc21cbc16882eb088a1c9c000923f12e6005435a83a11bd2013c00381ef12ae033c0bf80590106021405085a9012a019420294ab103d028600283a1000202840328bbd0496494a050c0050002065c2d880dd050608fc0c38e5e810b02146348bcf035e314a042c3a10e4e0214045809581ea397c7c881871ca9022e0b9800e810b1c9c0b9803281070e8406680830b4a16a45bf4083815201d68a2915302d6369a02cc0050742000402c80cd15062a445438a95151616ac74e4059800a000439393e900ca2a640d78ab4809f001400a83a10e4e000409e8375211603f4025c0af236d012600287010e2e054201bc005004f1c7437f8008804b001400e8051009e01240538ec70d7247c4010401f8a2250ac053401380ea012a002c097002a007c002858d00261c9c32c401f800a16343938082800b001403e809d00b2009c020801f00be00948db80d7006e046c066403780be02a40424025804a007c00280150e4a1b34368810701ce03fc01b80d7274e03d405488790bdd016602c801502f602740458a5f088a059c04e800500b2022c52f84450b220254068408b802a05ec00f808380be059a02cc01500b2007c045801280b302740028a5f088a0054009808b002a086c0c7857c800b020c02c8025002a00140bb81250b3a462c00f89b70115020e01280590b3a1e4a02bd1af00a900160df8059002a1674071801f000a015c084814f0de615541314005803e038c00a80cb0026017c06a817d0009015e02c801f002a05ec0718057025a036202bc01f002a05ec07180570146020a045c01502f6196202cc0270082007c04580590196017c05080d48117022c04b8041003e155407d408b802a009c02081130496022a071c0250252017c00a80e3004e066c09f40e381c60104012812900be0602071c025022a00540868725003e038c02f80a08237189408d40fb81f6067c393818c8303009409f8115049a06020cdc18f0303025c2be41658de648242d185b1006904b6396880d115647940b2929e81171c9400f808a81af00540c081128107035c3928025003e22b4425812d00ca038c3798fcd010649cc2d1805f00aa1274755412d8e4a007c97440d78e4a009400f811501ae04b494f86f3094207bc939811b0b4624420c0c24d01cd049601280e702520efc0924085803e1c940b18085123105e66b790f302de43e2012c02512aa025c02f819a82e7017c936408780fa) (q (ReplayFast.packedGroup 6 0x9a4135823d0016030c080408f88da267405d40899aee18cc69a40719a2a18cc6904067805a025c399807101fa1a343148cbf00ba032c0b9800102261b6c28f8009198a019c39881050d7a0b0c08180cf04960082038c629197e017406580011e7a019e1288ea3019d017602e815f0d1a027c08c833d0de218a439980b900ce035c71d808904d203f405780d120e6235403987ff20de224c697816b1a69019e353806700c901766e283c50d1a017435e86bb05fe03ac1ff88210ffa01c419e862921da05443ba40718d7a0cf43148e3b061609a41e2833d0e66097c333948920e60c6406980fc80bb183402e808f0646097c0398661078a057c19e86f10e661a3405280670c722254449882511b6100465893c503de01c406640a593062bac0448b52811f1bc439288a70ff6522202ec60d00ea01cc1e2815f067a1a3c34886f10c521ccc34684fd0daa097ca44834b0d621fec3ff87fd0392224c4108d2f07fe017429a8307011e21d44c18aeb011203f45a988f520de1584206408b8196062a044c61d0f2a0eb414e808502c61b7c37086d9175607ea042c3410c3a1e5414e81670dc229c200bc149002d020609c801680f7043400b40758212005a039c0dd002d01b60a1801680a714946688ccf0321013e00b81490049010e656802880730004293402d822a005a013c01701960004290850903160454845817f0299004600b80a701ba004401340178196005a011c053159d005e01180170071008e02186b90235005e02780230086046c35c80251cfa01b400b84f709f20944016816d208e180c0288269063d005e011804302361ae406c86db004a39f40368251005a4c4400b404f808617e42f880f88087009403a4023804a008c021808b1cfa00b408d86b90d66036401c8e610db613dc0b6904703a2298a011c07300da013c4e88025038a075469d8023198a00b2039c06d00e60412016c02d02f101ce07f80d880db041c06c403980e6009406c80430db6041c0458e7d005a3304823800110d20954531401780ca04b4531931900720414036801715f60f145944073804a01cc08d86b900eb010c045407381b2041c75988e3217501c62d185b100f6180a021c071008648fc09b90f880e301c4040803f1acd01c687981691add010e03980431add01460008c22805b00b46b4814521dd00b6085816b1acd00a600d8075009a054a00dc029003600fc0398d76805335ec88a816b224900860578d7101cd006e6be8043222d002e00582a1003600a4016841700a2008405a8031004a11bc038868900fe1acc05389e701d901fe01680290036105c150868480a302d4018802508de03ac0284021804a00c4010400b804a00c40058021a08e0082005c00b020e045406c400b816200b4005817501b602245f1400b80e2002c27c8258801702c401280b5002a174c0168135006211bc038814d022201fc01b8075000a178408f80350152024c0b080cd0016014a03fc02d016204d400a8025016609ac07d80b5006211bc038801b01d603948238019010a08cc056811d02a604fc02380f3009a278407a8160800b198403f803f0086001203cc0790246060c7c1804319f101e6087818300f1021618f812080e300c405a91c100e101d603a80851b2a01cc6d64085807e010c8a4407181d2014682380a6809b16942d880a8807b00f40428d26809740cc0b59022807b09d476f816b0c45009e01e8027009900f66c2913b029644c201bc08b014a050c49180a501560144038808b028e00dc0848661022a145422580cd141a10cc860803d0b1a012a055c08b014a051c0bd407182fa022c0528147006e05ec0458109014a050c28a8e65030234947d0807102d602ac8114181814a145407a8065011604240a18115030e06240b5827b0302433432581d4831334346ae826f07fa34f48418d7a830f029428a80f500ca047c0458109028604e408a82ff05da060466f8d0d039607d454e8a8b193a0d0c9bf418182d609c47d7907f0bbe02ac849417d811602940a38037021204546d2817d22721454732903304f609c486e82ed212105f6052808b028e11140bdc0a7004a028a035c00108de173c283851e809f0094493403b809e00ea002c06b000901fe03f800480c7018c0024177809e10e20b9c8e1000902e602780b881f303e4002417186620012090c04f0241059e027947481a7013c0694163809e18aa0b0c04f0921054e027835482a3013c865414f809e39ca0a0c1b9000904fe0278a96827b013c4c7413ba8e20012096d1a1000904ae02791ee8253013ca5f4125a7ba001208ed3df0009046e39180048233013c4bb411586fa0012089c71d0009043638c800482131c5c00241078e02001207fc6ff000903f602783f081f7013c1f740f7809e2d92073c04f16d1038e027831681bb1c6c00240d98e42001206bc04f15cd03560278b1281a3013c5a740c9809e2f72052c00501923afc05280d11d6205ac66140d181a248fc00280c90cee3afa068c0051d5a032475f80a5028a330a064c661019603da032c04f00c902be0278b3d290502b6000809d032a062a045c0050aae00148f89109015a022c6b640ada21243dc0b58d6c8117051491f90f0810f0e84001c07d00063cf403e809d0192032c0c5851f02324e4c043405780864092017c0ab00ad000e00282511baa) (ReplayFast.packedGroup 5 0x2741d0803902a603d42d28dad227e05a40b791531eae452201cc05b13ad006600c8161018e009400c8161007200fc02e8661022200843bd813c807f00640b080391246031c2ce86030096044c36d80ff10d205dc04b8fd500c64c9409f85af1c9a060c7c340398032001e027813d013e1834010817702a61bdc02f861f1106223444787f70c6a001c041934e803303f401c8019009e003c022804f0b3a031c02880a3007e17e402c403f809e031c01f405980da062c293877101c2019c02c911f2252158c7bc406783b2539202cc15510be1e3c02c816b22323c4c4648ea680b335fc66b88c91975006604a8059007203f40078e7d008a031c02e8019012e01846c0912b02d6446a02ec0c70b3a019c301404581262ef40228c5280b300e44918093177a314c04a800f008b183404f805d06c100e601c80fd008a032c00081130db603fc29080a3012e0162022c0fd00e601d400080450a3e1b8c02dcf5700310116022846700e6000403a80fd141a015c04e80130316411c67a4057874201346bf912902d64462022c0fd0b3a031c02286030096015c04b805b00c2019e3b88a4d0299018603a854080b7031c0a08059a23602040304057818e167407e80450c060064025c0c708ce02442838a4a808b031c02785f900a2065c26a806a807300e407e80cb009e00fe051801a8073248c0668923012603f4a47803f0196012c01c805702b2056c0ae80a90b6205948948fc9224e235c3f780f1036e011499489dc80af3de47bd95330b6214bc298880723da2f3a01cc0011246055c8458039032e04445f6852123365392025c923006a062c0ab8111007100fe1d080930b4600fc379920911ae1fbc0db8111011500fe39480868073275c037401182e2012c00886f5000e1c9402b83c5007e0164462881124e600e494f40598b12462c03b4057854a001c399872501ee4d6c12587f30fda1fdc4449179250e1cb42c480971e7a188409e80c90c1e228c3ee8f088097001c008804b01ee03549ad87f31112017c02c404b800e0f1401f8af102620924653881f103a0a2444291790ca2025c310403f878a001c9ad824b03321fb404d9253007313443fc81c905ba016a008c00702e21c945a480970cb216342ca809d024a2a8a003c0670c5201740168039010a01d4039868d039e0004398800704a203bc15e82c4800f01cc0008731030a1ae4008803f14563a8c15c86851bbe1b7c003403f809600fc02b40858c52023a01cc629011e00e4122802d00ba1ccc1258ea30c521a3471d808504d203f4010808880730294033825100e61a3471d8d6b214e00e2052c02d00ce01cc314807122d2))) (q (ReplayFast.packedGroup 4 0x94401280a3002a00b40c58527004e0e8401d8049009a00cc002814d107e007c058808d044e008a002c073004a00b40a7826b025600f43598005030a01c2003c01500c601cc00180011e7a001c0368219040e062ca8180270dbe1b8c283800b117e03cc05e80a10e19002e0168167025230ac1d44007800601cc0008015124624443598007015a011c05b8e8f00fe33d2003c9230d6601cc018802b003a141c4f98a4b2726049a001c015005a000a002cd2d205605ac81e4003800a000c02781ef0032175c07e80cb00da062c1d080a30052015c2738065001e04cc5e08dc317e5001600380038196000c08980ff0012000c08980ff014600642eb80fd1416025c002815302ee03d48a5400581be44aa001c0010032175c07e8039000600141d089d700160534a15883e8017018401c4005800200642eb80fd031600bc00d8a0b0e6200d4a158ec4800700e422280750cc2000400c85d702a6008407a803f013a004c0c5802f141a0444732811f19ea04fc005923726f6000c50585af006e01e400240038316044400c87530b56000c3668260807f00640a985a50bae0e8401c803f00ea000407e814d107e02c406284fb008500fe00c815301ea01d404085151b5a39943a9903911ea0bb413d864b00a500e603a80010032175c07e851f0dc6) (q (ReplayFast.packedGroup 3 0x6004800500060054020808f00023cf401680cb012e00ec12880ce8003032c0004009801e015401a807d0026002400b800b2726032c28f401780160014001852100f6388c39886bd072a19ec3724009800a0022009c00f017e0152004c0cb0011003e00280c0801b002c006801700da1482006c0170001002e00286db000f032c089400580e600040168075000600540128f3d014609440038041000a002c04e851f001a282c47e812f01c623d401e400da7260152005c25100e6009400a802d0cc20e8401d8049009a00cc032800b0b52003408b8b22801701940168bc11b8a2ca2002c003000e010403980011e7a) (ReplayFast.packedGroup 2 0x1400080ff000d000600080050282031c0058a4b0006411c6b540038002003c002813b020e003449180c70016292c04b8467019e000c04c899104f9000e000859d000a04ec083800300d23cf4004400f8b3a00140068923018e002c525809708ce04ec083806900063cf412886b7019e0264004c0111ba9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40154 : (runProg 6 (evenMask 217) (s40154,get4 s40154 0) p40154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h50 h64 h68 h76 h84 h90 h100 h102 h106 h107 h114 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u54 := (R u62 (R u50 (R u38 Z2789 38) 50) 62)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40154 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,Z7515,(R u1 Z4 1)⟩,⟨(R u76 Z785 76),Z4450,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5586,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u128 128),Z6934,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u38 Z266 38),Z3764,Z7614,(R u38 Z266 38)⟩,⟨(R u20 Z989 20),Z4935,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1827,Z6323,Z1827,Z1827⟩,⟨(R u117 Z2764 117),Z7077,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4060 u90 90),(R Z7754 u28 28),(R u65 Z421 65)⟩,⟨(R u20 Z1183 20),Z5217,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u57 Z2097 57),(R Z6781 u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3048 121),Z7241,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z653,(R (R Z4279 u90 90) u107 107),Z653,Z653⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5390 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2344 u125 125),(R Z6854 u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3386,Z7378,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3616,Z7539,(R u65 Z25 65)⟩,⟨Z811,(R Z4506 u100 100),Z811,Z811⟩,⟨(R Z1657 u128 128),Z5636,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R (R u50 Z2582 50) u54 54) u58 58),Z6965,(R (R (R u50 Z2582 50) u54 54) u58 58),(R (R (R u50 Z2582 50) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z308 7),Z3825,Z7637,(R u7 Z308 7)⟩,⟨(R u117 Z1067 117),Z4959,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u38 Z1876 38),(R Z6722 u68 68),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7124,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z4095,Z7785,(R u106 (R u76 Z481 76) 106)⟩,⟨(R u57 Z1245 57),(R Z5257 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6799 u68 68),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7275,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z683,Z4316,Z683,Z683⟩,⟨(R Z1495 u125 125),Z5430,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 (R u106 Z2393 106) 126),(R Z6872 u68 68),(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3446,Z7406,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3666,(R Z7568 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),(R Z4619 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),(R Z5692 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2644,Z7007,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z329 71),Z3866,Z7699,(R u71 Z329 71)⟩,⟨Z1110,(R Z4997 u100 100),Z1110,Z1110⟩,⟨(R u7 Z1984 7),(R Z6742 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u120 Z2929 120) u128 128),Z7167,(R (R u120 Z2929 120) u128 128),(R (R u120 Z2929 120) u128 128)⟩⟩,⟨⟨(R u76 Z582 76),Z4203,Z7813,(R u76 Z582 76)⟩,⟨Z1355,(R (R Z5315 u90 90) u100 100),Z1355,Z1355⟩,⟨Z2212,(R Z6815 u68 68),Z2212,Z2212⟩,⟨Z3255,Z7303,Z3255,Z3255⟩⟩,⟨⟨Z705,Z4364,Z705,Z705⟩,⟨Z1558,(R Z5480 u107 107),Z1558,Z1558⟩,⟨Z2431,Z6889,Z2431,Z2431⟩,⟨Z3498,Z7454,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3729,(R Z7592 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,Z4667,Z943,Z943⟩,⟨Z1788,Z5830,Z1788,Z1788⟩,⟨Z2666,Z7054,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z362 71),Z3899,Z7727,(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),Z5056,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R Z6760 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),Z7203,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z621,Z4248,Z621,Z621⟩,⟨Z1377,(R Z5344 u90 90),Z1377,Z1377⟩,⟨Z2308,(R Z6836 u68 68),Z2308,Z2308⟩,⟨Z3333,Z7334,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z742 71),Z4402,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1590,(R (R Z5523 u100 100) u107 107),Z1590,Z1590⟩,⟨Z2463,Z6917,Z2463,Z2463⟩,⟨Z3528,Z7489,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3594,Z7519,(R u1 Z12 1)⟩,⟨Z794,Z4463,Z794,Z794⟩,⟨Z1634,(R Z5593 u100 100),Z1634,Z1634⟩,⟨(R Z2506 u128 128),Z6940,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z287,Z3780,Z7619,Z287⟩,⟨Z1023,(R (R Z4940 u90 90) u100 100),Z1023,Z1023⟩,⟨Z1831,Z6427,Z1831,Z1831⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7090,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4066,(R Z7759 u28 28),(R u65 Z428 65)⟩,⟨(R Z1206 u56 56),Z5228,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6786 u68 68),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3069 u107 107),(R Z7248 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z663,(R Z4284 u90 90),Z663,Z663⟩,⟨(R Z1469 u30 30),(R Z5398 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2348,(R Z6860 u68 68),Z2348,Z2348⟩,⟨Z3413,Z7383,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,Z7550,(R u65 Z29 65)⟩,⟨(R u1 Z825 1),(R Z4512 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1666 1),Z5652,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z6973,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z316 7),Z3837,Z7661,(R u7 Z316 7)⟩,⟨Z1079,Z4966,Z1079,Z1079⟩,⟨(R Z1919 u102 102),(R Z6726 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2862 117),Z7139,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z512,Z4115,Z7791,Z512⟩,⟨(R u121 Z1276 121),(R Z5284 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2191,(R Z6803 u68 68),Z2191,Z2191⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7282,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z689,(R Z4336 u107 107),Z689,Z689⟩,⟨(R Z1499 u125 125),Z5436,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2404,(R Z6876 u68 68),Z2404,Z2404⟩,⟨Z3452,(R Z7413 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3674,Z7575,(R u65 Z66 65)⟩,⟨(R u50 (R u20 Z877 20) 50),Z4630,(R u50 (R u20 Z877 20) 50),(R u50 (R u20 Z877 20) 50)⟩,⟨(R u50 (R u38 Z1724 38) 50),(R Z5791 u107 107),(R u50 (R u38 Z1724 38) 50),(R u50 (R u38 Z1724 38) 50)⟩,⟨Z2648,Z7018,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z333 71),Z3875,Z7708,(R u71 Z333 71)⟩,⟨Z1119,(R Z5022 u107 107),Z1119,Z1119⟩,⟨(R u7 Z1992 7),(R Z6746 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),Z7175,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4219 u107 107),Z7827,(R u76 Z591 76)⟩,⟨(R Z1362 u28 28),(R Z5322 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2250,(R Z6821 u68 68),Z2250,Z2250⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7310 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4373 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1563,Z5487,Z1563,Z1563⟩,⟨Z2443,Z6893,Z2443,Z2443⟩,⟨Z3505,Z7458,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z194,Z3738,(R Z7596 u28 28),Z194⟩,⟨(R Z967 u84 84),Z4702,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1814 u100 100),Z5846,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2674,Z7060,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z369 71),Z3923,(R Z7737 u28 28),(R u71 Z369 71)⟩,⟨(R u7 Z1149 7),(R (R Z5196 u90 90) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u38 Z2031 38),(R Z6765 u68 68),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u57 Z3019 57),Z7210,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z629,(R Z4254 u90 90),Z629,Z629⟩,⟨Z1385,(R Z5351 u90 90),Z1385,Z1385⟩,⟨Z2319,(R (R Z6841 u28 28) u68 68),Z2319,Z2319⟩,⟨Z3352,Z7340,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z749 71),Z4415,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1595,(R Z5530 u100 100),Z1595,Z1595⟩,⟨(R Z2477 u64 64),Z6921,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3546,Z7494,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3608,(R Z7525 u28 28),(R u1 Z16 1)⟩,⟨Z798,(R (R Z4478 u100 100) u107 107),Z798,Z798⟩,⟨Z1640,(R Z5618 u107 107),Z1640,Z1640⟩,⟨(R u57 Z2522 57),Z6947,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R Z296 u102 102),Z3786,Z7623,(R Z296 u102 102)⟩,⟨(R Z1046 u53 53),(R Z4947 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1835,(R Z6713 u68 68),Z1835,Z1835⟩,⟨Z2843,Z7101,Z2843,Z2843⟩⟩,⟨⟨Z440,(R Z4074 u100 100),Z7772,Z440⟩,⟨(R u120 Z1223 120),Z5240,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u106 Z2167 106),(R Z6790 u68 68),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7255 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4306 u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1475,(R Z5411 u90 90),Z1475,Z1475⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6864 u68 68),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3424,Z7392,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3649,Z7556,(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R Z4595 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R (R Z5678 u100 100) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2625,(R Z6982 u28 28),Z2625,Z2625⟩⟩,⟨⟨(R u71 Z320 71),Z3854,Z7676,(R u71 Z320 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4979 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u38 Z1937 38),(R Z6731 u68 68),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2868,Z7153,Z2868,Z2868⟩⟩,⟨⟨Z519,Z4120,Z7798,Z519⟩,⟨(R Z1282 u90 90),Z5291,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2196,(R Z6807 u68 68),Z2196,Z2196⟩,⟨(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),Z7293,(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z695,Z4342,Z695,Z695⟩,⟨(R u126 Z1541 126),(R Z5446 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2413,(R Z6880 u68 68),Z2413,Z2413⟩,⟨Z3458,Z7420,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,Z7582,(R u65 Z70 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4644,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1768,(R Z5800 u107 107),Z1768,Z1768⟩,⟨Z2657,Z7025,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z337 7),Z3879,Z7715,(R u7 Z337 7)⟩,⟨(R Z1127 u118 118),Z5029,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1997 7),(R Z6751 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2944 57),Z7182,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4226,Z7832,(R u76 (R Z596 u68 68) 76)⟩,⟨(R Z1366 u28 28),(R (R Z5328 u90 90) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6825 u68 68),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3318,Z7321,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z722 7),(R Z4386 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1577,Z5501,Z1577,Z1577⟩,⟨Z2451,Z6897,Z2451,Z2451⟩,⟨Z3515,Z7470,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3754,Z7602,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z973 20),Z4708,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1819,(R Z5971 u68 68),Z1819,Z1819⟩,⟨(R u50 (R u20 Z2681 20) 50),Z7064,(R u50 (R u20 Z2681 20) 50),(R u50 (R u20 Z2681 20) 50)⟩⟩,⟨⟨(R u1 Z389 1),Z3955,(R Z7743 u28 28),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),(R Z5203 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u38 Z2043 38),(R Z6771 u68 68),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u57 Z3029 57),Z7218,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z641,(R Z4260 u90 90),Z641,Z641⟩,⟨Z1390,(R (R Z5358 u90 90) u100 100),Z1390,Z1390⟩,⟨Z2325,(R (R Z6845 u28 28) u68 68),Z2325,Z2325⟩,⟨Z3372,(R Z7356 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z768,Z4420,Z768,Z768⟩,⟨Z1601,(R Z5557 u107 107),Z1601,Z1601⟩,⟨Z2482,Z6925,Z2482,Z2482⟩,⟨Z3566,Z7499,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3612,(R Z7529 u28 28),(R u65 Z21 65)⟩,⟨(R u76 Z802 76),(R Z4486 u100 100),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1649,Z5625,Z1649,Z1649⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6954,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3821,Z7628,(R u7 Z304 7)⟩,⟨(R u117 Z1053 117),Z4953,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1839,(R Z6717 u68 68),Z1839,Z1839⟩,⟨(R Z2851 u53 53),Z7112,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z4088 u107 107),Z7779,(R u106 (R u76 Z470 76) 106)⟩,⟨Z1235,(R Z5250 u100 100),Z1235,Z1235⟩,⟨(R u106 Z2175 106),(R Z6795 u68 68),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3107,Z7262,Z3107,Z3107⟩⟩,⟨⟨Z679,(R Z4311 u90 90),Z679,Z679⟩,⟨Z1484,(R Z5422 u107 107),Z1484,Z1484⟩,⟨(R u126 (R u106 Z2380 106) 126),(R Z6868 u68 68),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3430,Z7400,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,Z7561,(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R Z4604 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R Z5685 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2637,(R Z6995 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z325 71),Z3861,(R Z7691 u28 28),(R u71 Z325 71)⟩,⟨Z1104,Z4990,Z1104,Z1104⟩,⟨(R (R u38 Z1949 38) u54 54),(R (R Z6738 u28 28) u68 68),(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,⟨(R u120 Z2923 120),Z7158,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u76 Z575 76),Z4195,Z7808,(R u76 Z575 76)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5306,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2207,(R Z6811 u68 68),Z2207,Z2207⟩,⟨(R Z3233 u64 64),Z7299,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z701,Z4351,Z701,Z701⟩,⟨Z1553,(R Z5453 u100 100),Z1553,Z1553⟩,⟨Z2426,Z6885,Z2426,Z2426⟩,⟨Z3471,Z7438,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3716,(R Z7588 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4654,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1777,(R Z5816 u107 107),Z1777,Z1777⟩,⟨Z2662,Z7035,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z341 7),Z3883,Z7721,(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),Z5040,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),(R Z6756 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2955 121),Z7195,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z609,Z4235,Z7851,Z609⟩,⟨Z1373,(R Z5338 u90 90),Z1373,Z1373⟩,⟨(R u76 Z2287 76),(R Z6832 u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3322,Z7326,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z733 71),Z4391,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1585,(R Z5512 u107 107),Z1585,Z1585⟩,⟨Z2455,Z6901,Z2455,Z2455⟩,⟨Z3522,Z7476,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3760,Z7607,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z980 20),(R Z4921 u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1823,Z6075,Z1823,Z1823⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),Z7073,(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u1 Z398 1),Z4056,(R Z7750 u28 28),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),(R Z5210 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2076 120),(R Z6775 u68 68),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3033 57),Z7223,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z649,(R (R Z4266 u90 90) u100 100),Z649,Z649⟩,⟨(R u76 Z1426 76),(R (R Z5383 u90 90) u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2334,(R Z6850 u68 68),Z2334,Z2334⟩,⟨Z3378,Z7366,Z3378,Z3378⟩⟩,⟨⟨(R Z779 u12 12),(R Z4435 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1605,Z5570,Z1605,Z1605⟩,⟨Z2489,Z6929,Z2489,Z2489⟩,⟨Z3572,Z7506,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,Z7516,(R u1 Z5 1)⟩,⟨Z788,Z4451,Z788,Z788⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5589 u100 100) u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2503 u128 128),Z6937,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u38 Z267 38),Z3775,Z7615,(R u38 Z267 38)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4937 u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1828,Z6347,Z1828,Z1828⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7078,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4062,(R Z7756 u28 28),(R u65 Z422 65)⟩,⟨(R u20 Z1187 20),Z5221,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u57 Z2099 57),(R Z6782 u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3055 121),Z7242,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z654,(R (R Z4280 u90 90) u107 107),Z654,Z654⟩,⟨Z1447,(R Z5392 u90 90),Z1447,Z1447⟩,⟨(R Z2345 u125 125),(R Z6856 u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3388,Z7379,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3618,Z7547,(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R Z4508 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1658 u128 128),Z5637,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R u50 Z2584 50) u58 58),Z6966,(R (R u50 Z2584 50) u58 58),(R (R u50 Z2584 50) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),Z3830,(R Z7646 u28 28),(R u7 Z309 7)⟩,⟨Z1070,Z4961,Z1070,Z1070⟩,⟨(R Z1897 u53 53),(R Z6723 u68 68),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 Z2856 120),(R Z7131 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u106 Z484 106),Z4102,Z7786,(R u106 Z484 106)⟩,⟨(R u57 Z1248 57),(R Z5278 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6800 u68 68),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R (R Z3123 u122 122) u128 128),Z7276,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨Z684,Z4319,Z684,Z684⟩,⟨(R Z1496 u125 125),(R Z5431 u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2401,(R Z6873 u68 68),Z2401,Z2401⟩,⟨Z3447,Z7408,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,Z7569,(R u1 Z42 1)⟩,⟨Z859,(R Z4620 u107 107),Z859,Z859⟩,⟨Z1706,(R Z5700 u100 100),Z1706,Z1706⟩,⟨Z2645,Z7009,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z330 71),Z3868,Z7705,(R u71 Z330 71)⟩,⟨Z1113,(R Z5000 u100 100),Z1113,Z1113⟩,⟨(R u7 Z1986 7),(R Z6743 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),Z7168,(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4205 u100 100),Z7823,(R u76 Z584 76)⟩,⟨Z1358,(R (R Z5318 u90 90) u107 107),Z1358,Z1358⟩,⟨Z2242,(R Z6816 u68 68),Z2242,Z2242⟩,⟨Z3256,Z7307,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z707 7),Z4367,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1559,Z5481,Z1559,Z1559⟩,⟨Z2435,Z6890,Z2435,Z2435⟩,⟨Z3500,Z7455,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3733,(R Z7593 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,Z4670,Z958,Z958⟩,⟨Z1790,Z5831,Z1790,Z1790⟩,⟨(R u50 Z2668 50),Z7055,(R u50 Z2668 50),(R u50 Z2668 50)⟩⟩,⟨⟨(R u71 Z363 71),Z3915,(R Z7733 u28 28),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),(R Z5193 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R Z6761 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),Z7204,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z623,Z4250,Z623,Z623⟩,⟨Z1378,(R Z5345 u90 90),Z1378,Z1378⟩,⟨Z2310,(R Z6837 u68 68),Z2310,Z2310⟩,⟨Z3339,Z7336,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z745 71),Z4403,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1591,(R Z5524 u100 100),Z1591,Z1591⟩,⟨Z2469,Z6918,Z2469,Z2469⟩,⟨Z3530,Z7490,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3595,Z7520,(R u1 Z13 1)⟩,⟨(R u76 Z795 76),Z4464,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1635,(R Z5596 u100 100),Z1635,Z1635⟩,⟨Z2507,Z6941,Z2507,Z2507⟩⟩,⟨⟨Z290,Z3782,Z7620,Z290⟩,⟨Z1025,(R (R Z4943 u90 90) u107 107),Z1025,Z1025⟩,⟨Z1832,Z6435,Z1832,Z1832⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7097 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4067,(R Z7763 u28 28),(R u65 Z430 65)⟩,⟨(R u120 Z1212 120),Z5234,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2126 121),(R Z6787 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,(R Z7250 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z665,(R Z4294 u90 90),Z665,Z665⟩,⟨(R Z1470 u30 30),(R Z5401 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2351 62),(R Z6861 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3415,Z7384,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,Z7551,(R u65 Z30 65)⟩,⟨(R u1 Z827 1),(R Z4590 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1672 1),(R (R Z5672 u100 100) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,Z6975,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z317 7),Z3839,Z7668,(R u7 Z317 7)⟩,⟨Z1082,(R Z4967 u100 100),Z1082,Z1082⟩,⟨(R u38 Z1925 38),(R Z6727 u68 68),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u117 Z2863 117),Z7145,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z514 u12 12),Z4116,Z7792,(R Z514 u12 12)⟩,⟨(R u121 Z1277 121),Z5285,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2193,(R Z6804 u68 68),Z2193,Z2193⟩,⟨(R u62 Z3182 62),Z7283,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z690,Z4338,Z690,Z690⟩,⟨(R u126 Z1530 126),Z5438,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2407,(R Z6877 u68 68),Z2407,Z2407⟩,⟨Z3454,Z7416,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,Z7576,(R u65 Z67 65)⟩,⟨(R u50 (R u20 Z879 20) 50),Z4631,(R u50 (R u20 Z879 20) 50),(R u50 (R u20 Z879 20) 50)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5794 u107 107),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2649,Z7019,Z2649,Z2649⟩⟩,⟨⟨Z334,Z3876,Z7712,Z334⟩,⟨(R Z1124 u118 118),(R Z5024 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1993 7),(R Z6748 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),Z7176,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4220 u107 107),Z7828,(R u76 (R Z593 u68 68) 76)⟩,⟨(R Z1363 u28 28),(R Z5325 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,(R Z6822 u68 68),Z2259,Z2259⟩,⟨(R (R Z3260 u125 125) u128 128),Z7314,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4374 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1564,Z5489,Z1564,Z1564⟩,⟨(R Z2448 u107 107),Z6894,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3509,Z7459,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3739,Z7598,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z968 u84 84),Z4703,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5852,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u20 Z2675 20),Z7061,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z370 71),(R Z3927 u100 100),(R Z7738 u28 28),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),(R (R Z5199 u90 90) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u38 Z2032 38),(R Z6766 u68 68),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u57 Z3020 57),Z7213,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z631,(R Z4255 u90 90),Z631,Z631⟩,⟨Z1386,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1386,Z1386⟩,⟨Z2320,(R (R Z6842 u28 28) u68 68),Z2320,Z2320⟩,⟨Z3353,Z7342,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z751 71),Z4416,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1597,(R Z5531 u100 100),Z1597,Z1597⟩,⟨(R Z2478 u64 64),(R Z6922 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3550,Z7495,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3609,(R Z7526 u28 28),(R u1 Z18 1)⟩,⟨Z799,(R (R Z4480 u100 100) u107 107),Z799,Z799⟩,⟨Z1643,(R Z5620 u107 107),Z1643,Z1643⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6949 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z297 u102 102),Z3789,Z7624,(R Z297 u102 102)⟩,⟨(R Z1047 u53 53),(R Z4950 u90 90),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1836,(R Z6714 u68 68),Z1836,Z1836⟩,⟨(R (R Z2848 u53 53) u56 56),Z7102,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4075 u100 100),Z7776,(R Z461 u12 12)⟩,⟨(R u120 Z1224 120),Z5242,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u106 Z2169 106),(R Z6791 u68 68),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7258,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4307 u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1476,(R Z5417 u90 90),Z1476,Z1476⟩,⟨(R u62 Z2364 62),(R Z6865 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3425,Z7396,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,Z7557,(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R Z4596 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R (R Z5679 u100 100) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z6983,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),Z3858,Z7685,(R u71 Z321 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4982 u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u38 Z1939 38),(R Z6732 u68 68),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u120 Z2910 120),Z7154,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4191 u90 90),Z7799,(R u76 Z525 76)⟩,⟨Z1296,Z5293,Z1296,Z1296⟩,⟨Z2198,(R (R Z6808 u28 28) u68 68),Z2198,Z2198⟩,⟨Z3211,Z7294,Z3211,Z3211⟩⟩,⟨⟨Z696,Z4343,Z696,Z696⟩,⟨(R u126 Z1542 126),(R Z5447 u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2415,(R Z6882 u68 68),Z2415,Z2415⟩,⟨Z3465,Z7427,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3692,Z7583,(R u65 Z71 65)⟩,⟨(R (R Z913 u84 84) u114 114),Z4646,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1770,(R Z5801 u107 107),Z1770,Z1770⟩,⟨Z2658,Z7026,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z338 7),Z3880,Z7716,(R u7 Z338 7)⟩,⟨(R Z1128 u118 118),Z5031,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2007 71),(R Z6752 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),Z7185,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4227,Z7843,(R u76 (R Z597 u68 68) 76)⟩,⟨Z1369,(R (R Z5331 u90 90) u107 107),Z1369,Z1369⟩,⟨(R u106 Z2280 106),(R Z6826 u68 68),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3319,(R Z7322 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z723 7),(R Z4387 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1579,Z5502,Z1579,Z1579⟩,⟨(R Z2452 u107 107),Z6898,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3517,Z7471,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3756,Z7603,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z974 20),Z4730,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1820,(R Z6007 u68 68),Z1820,Z1820⟩,⟨(R u50 (R u20 Z2682 20) 50),Z7068,(R u50 (R u20 Z2682 20) 50),(R u50 (R u20 Z2682 20) 50)⟩⟩,⟨⟨(R u1 Z392 1),Z3966,(R Z7744 u28 28),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R Z5206 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u38 Z2045 38),(R Z6772 u68 68),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u57 Z3030 57),Z7220,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z644,(R Z4262 u90 90),Z644,Z644⟩,⟨Z1391,(R (R Z5361 u90 90) u100 100),Z1391,Z1391⟩,⟨Z2326,(R (R Z6846 u28 28) u68 68),Z2326,Z2326⟩,⟨Z3373,(R Z7359 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z773,(R Z4422 u100 100),Z773,Z773⟩,⟨Z1602,(R Z5558 u107 107),Z1602,Z1602⟩,⟨Z2484,Z6926,Z2484,Z2484⟩,⟨Z3568,Z7501,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R Z7530 u28 28),(R u65 Z22 65)⟩,⟨(R u76 Z803 76),(R Z4488 u100 100),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1654 u128 128),Z5627,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6959,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3822,Z7630,(R u7 Z305 7)⟩,⟨(R u117 Z1056 117),(R Z4954 u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1842,(R Z6718 u68 68),Z1842,Z1842⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7120,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u106 Z473 106),Z4091,Z7780,(R u106 Z473 106)⟩,⟨(R u57 Z1239 57),(R Z5251 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2177 106),(R (R Z6796 u28 28) u68 68),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3117,Z7263,Z3117,Z3117⟩⟩,⟨⟨Z680,(R Z4312 u90 90),Z680,Z680⟩,⟨Z1485,Z5424,Z1485,Z1485⟩,⟨(R u126 Z2384 126),(R Z6869 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3441,(R Z7401 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3658,Z7562,(R u1 Z38 1)⟩,⟨(R u65 Z851 65),(R Z4614 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R Z5686 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2640,(R Z6998 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z326 71),Z3862,(R Z7693 u28 28),(R u71 Z326 71)⟩,⟨Z1105,(R (R Z4993 u100 100) u107 107),Z1105,Z1105⟩,⟨(R (R u38 Z1950 38) u54 54),(R Z6739 u68 68),(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R (R u120 (R Z2925 u118 118) 120) u128 128),Z7161,(R (R u120 (R Z2925 u118 118) 120) u128 128),(R (R u120 (R Z2925 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u76 Z576 76),Z4196,Z7810,(R u76 Z576 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5312,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2208,(R Z6812 u68 68),Z2208,Z2208⟩,⟨(R Z3234 u64 64),Z7300,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z702,Z4352,Z702,Z702⟩,⟨Z1554,(R Z5473 u107 107),Z1554,Z1554⟩,⟨Z2427,Z6886,Z2427,Z2427⟩,⟨Z3472,(R Z7445 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3719,(R Z7589 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,Z4655,Z917,Z917⟩,⟨Z1779,Z5818,Z1779,Z1779⟩,⟨Z2663,Z7037,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z342 7),Z3884,Z7722,(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),Z5041,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R Z6757 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),Z7196,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z615,Z4236,Z7852,Z615⟩,⟨Z1374,(R Z5339 u90 90),Z1374,Z1374⟩,⟨Z2295,(R Z6833 u68 68),Z2295,Z2295⟩,⟨Z3324,Z7329,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z736 71),Z4392,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1586,Z5514,Z1586,Z1586⟩,⟨Z2458,Z6903,Z2458,Z2458⟩,⟨Z3524,Z7477,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z247,Z3761,Z7608,Z247⟩,⟨(R u20 Z982 20),(R Z4925 u100 100),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1824,Z6247,Z1824,Z1824⟩,⟨(R u117 Z2757 117),Z7074,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4057 u90 90),(R Z7751 u28 28),(R u1 Z405 1)⟩,⟨(R u71 Z1174 71),(R Z5213 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6776 u68 68),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u57 Z3034 57),Z7224,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z650,(R (R Z4267 u90 90) u100 100),Z650,Z650⟩,⟨Z1427,(R (R Z5385 u90 90) u107 107),Z1427,Z1427⟩,⟨Z2336,(R Z6851 u68 68),Z2336,Z2336⟩,⟨Z3382,Z7367,Z3382,Z3382⟩⟩,⟨⟨(R Z780 u12 12),Z4439,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1606,Z5571,Z1606,Z1606⟩,⟨Z2491,Z6931,Z2491,Z2491⟩,⟨Z3574,(R Z7512 u28 28),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,Z7517,(R u1 Z6 1)⟩,⟨(R u76 Z790 76),Z4452,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5590 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u128 128),Z6938,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z268,Z3776,Z7616,Z268⟩,⟨(R (R u20 Z994 20) u28 28),(R Z4938 u90 90),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1829,(R Z6363 u28 28),Z1829,Z1829⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7085 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4063,(R Z7757 u28 28),(R u65 Z424 65)⟩,⟨(R u20 Z1193 20),(R Z5223 u100 100),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z6783 u28 28) u68 68),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z3057 121),Z7244,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z656,(R Z4282 u90 90),Z656,Z656⟩,⟨Z1461,(R Z5395 u90 90),Z1461,Z1461⟩,⟨(R Z2346 u125 125),(R Z6858 u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3390,Z7380,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3619,Z7548,(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R Z4510 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,Z5645,Z1659,Z1659⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),Z6968,(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z3833,(R Z7649 u28 28),(R u7 Z314 7)⟩,⟨Z1076,Z4964,Z1076,Z1076⟩,⟨(R u117 Z1911 117),(R Z6724 u68 68),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2859 120),(R Z7132 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z506,Z4103,Z7787,Z506⟩,⟨(R u57 Z1253 57),(R Z5280 u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6801 u68 68),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7278,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z686,(R Z4322 u100 100),Z686,Z686⟩,⟨(R Z1497 u125 125),(R Z5434 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2402,(R Z6874 u68 68),Z2402,Z2402⟩,⟨Z3449,Z7409,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,Z7572,(R u1 Z43 1)⟩,⟨Z864,Z4623,Z864,Z864⟩,⟨Z1712,(R Z5701 u100 100),Z1712,Z1712⟩,⟨Z2646,Z7011,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z331 71),Z3873,Z7706,(R u71 Z331 71)⟩,⟨Z1114,(R Z5001 u100 100),Z1114,Z1114⟩,⟨(R u7 Z1987 7),(R Z6744 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2938 57),Z7173,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4206 u100 100),Z7824,(R u76 Z585 76)⟩,⟨Z1360,(R Z5319 u90 90),Z1360,Z1360⟩,⟨Z2247,(R Z6818 u68 68),Z2247,Z2247⟩,⟨Z3257,Z7308,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z710 7),Z4371,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1560,Z5483,Z1560,Z1560⟩,⟨Z2437,(R Z6891 u28 28),Z2437,Z2437⟩,⟨Z3501,Z7456,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3735,(R Z7594 u28 28),(R u20 Z160 20)⟩,⟨(R Z964 u84 84),Z4671,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1791,Z5837,Z1791,Z1791⟩,⟨(R u50 Z2669 50),Z7056,(R u50 Z2669 50),(R u50 Z2669 50)⟩⟩,⟨⟨(R u71 Z364 71),Z3918,(R Z7734 u28 28),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),(R Z5194 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z6762 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7205 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z625,Z4251,Z625,Z625⟩,⟨Z1379,(R Z5347 u90 90),Z1379,Z1379⟩,⟨Z2316,(R (R Z6839 u28 28) u68 68),Z2316,Z2316⟩,⟨Z3341,Z7337,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z746 71),Z4404,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1592,(R Z5525 u100 100),Z1592,Z1592⟩,⟨Z2472,Z6919,Z2472,Z2472⟩,⟨Z3531,(R Z7491 u28 28),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3596,(R Z7522 u28 28),(R u1 Z14 1)⟩,⟨(R u76 Z796 76),Z4466,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1637,(R Z5597 u100 100),Z1637,Z1637⟩,⟨(R u57 (R u50 Z2509 50) 57),Z6942,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩⟩,⟨⟨Z294,Z3783,Z7621,Z294⟩,⟨Z1028,(R Z4944 u90 90),Z1028,Z1028⟩,⟨Z1833,Z6511,Z1833,Z1833⟩,⟨Z2825,Z7099,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z431 65),Z4068,(R Z7764 u28 28),(R u65 Z431 65)⟩,⟨(R u120 Z1217 120),(R Z5235 u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2128 121),(R Z6788 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7251 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z667,(R Z4295 u90 90),Z667,Z667⟩,⟨(R Z1471 u30 30),(R Z5402 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6862 u68 68),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3417,Z7386,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,Z7552,(R u65 Z31 65)⟩,⟨(R u1 Z828 1),(R Z4592 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1674 1),(R (R Z5673 u100 100) u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2620,Z6976,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z318 71),Z3840,Z7673,(R u71 Z318 71)⟩,⟨Z1088,Z4977,Z1088,Z1088⟩,⟨(R u38 Z1928 38),(R Z6728 u68 68),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u117 Z2864 117),Z7147,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z515 u12 12),Z4118,Z7794,(R Z515 u12 12)⟩,⟨(R u121 Z1279 121),Z5287,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,(R Z6805 u68 68),Z2194,Z2194⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),Z7287,(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨Z692,Z4339,Z692,Z692⟩,⟨(R u126 Z1535 126),Z5441,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2408,(R Z6878 u68 68),Z2408,Z2408⟩,⟨Z3455,Z7417,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R Z7578 u28 28),(R u65 Z68 65)⟩,⟨(R u50 Z882 50),Z4642,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨Z1765,(R Z5795 u107 107),Z1765,Z1765⟩,⟨Z2652,Z7020,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z335 7),Z3877,Z7713,(R u7 Z335 7)⟩,⟨(R Z1125 u118 118),(R Z5027 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1995 7),(R Z6749 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2942 57),(R Z7178 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4222,Z7830,(R u76 (R Z594 u68 68) 76)⟩,⟨(R Z1364 u28 28),(R Z5326 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6823 u68 68),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7318,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4375 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1566,Z5492,Z1566,Z1566⟩,⟨(R Z2449 u107 107),Z6895,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3510,Z7461,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3741,Z7599,(R u7 (R u1 Z205 1) 7)⟩,⟨Z969,Z4704,Z969,Z969⟩,⟨(R (R Z1816 u100 100) u107 107),Z5868,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u20 Z2676 20),Z7062,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R Z386 u68 68),(R Z3939 u107 107),(R Z7739 u28 28),(R Z386 u68 68)⟩,⟨(R u71 Z1161 71),(R Z5200 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2035,(R Z6767 u68 68),Z2035,Z2035⟩,⟨(R u57 Z3021 57),Z7216,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z632,(R Z4258 u90 90),Z632,Z632⟩,⟨Z1388,(R (R Z5355 u90 90) u100 100),Z1388,Z1388⟩,⟨Z2321,(R (R Z6843 u28 28) u68 68),Z2321,Z2321⟩,⟨Z3355,Z7347,Z3355,Z3355⟩⟩,⟨⟨Z754,Z4418,Z754,Z754⟩,⟨Z1598,(R Z5552 u107 107),Z1598,Z1598⟩,⟨(R Z2479 u64 64),Z6923,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3563,Z7496,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3610,(R Z7527 u28 28),(R u65 Z19 65)⟩,⟨Z800,(R Z4482 u100 100),Z800,Z800⟩,⟨Z1644,(R Z5623 u107 107),Z1644,Z1644⟩,⟨(R u121 Z2547 121),Z6950,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z298 u102 102),Z3792,Z7625,(R Z298 u102 102)⟩,⟨(R Z1049 u53 53),(R Z4951 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1837,(R Z6715 u68 68),Z1837,Z1837⟩,⟨(R (R Z2849 u53 53) u56 56),Z7103,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4086 u107 107),Z7777,(R (R Z462 u12 12) u42 42)⟩,⟨(R u120 Z1228 120),Z5245,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u106 Z2171 106),(R Z6793 u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3105,Z7259,Z3105,Z3105⟩⟩,⟨⟨(R Z677 u30 30),(R Z4308 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1479,Z5418,Z1479,Z1479⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z6866 u68 68),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3427,Z7398,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3652,Z7558,Z35⟩,⟨(R u65 Z845 65),(R Z4602 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z5680 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,Z6985,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z322 71),Z3859,(R Z7689 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4986,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R u38 Z1945 38) u54 54),(R Z6733 u68 68),(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u120 Z2911 120),Z7155,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4192 u90 90),Z7800,(R Z545 u107 107)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5296,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2200,(R Z6809 u68 68),Z2200,Z2200⟩,⟨Z3231,Z7295,Z3231,Z3231⟩⟩,⟨⟨Z699,Z4344,Z699,Z699⟩,⟨(R u126 Z1546 126),(R Z5449 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2423,(R Z6883 u68 68),Z2423,Z2423⟩,⟨Z3469,Z7428,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z88,Z3694,Z7584,Z88⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4647,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1773,(R Z5809 u107 107),Z1773,Z1773⟩,⟨Z2660,Z7031,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z339 7),Z3881,Z7718,(R u7 Z339 7)⟩,⟨Z1129,Z5034,Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R Z6753 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2947 57),Z7189,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4228,Z7844,(R u76 (R Z598 u68 68) 76)⟩,⟨Z1370,(R Z5333 u90 90),Z1370,Z1370⟩,⟨(R u106 (R u76 Z2281 76) 106),(R (R Z6829 u28 28) u68 68),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3320,Z7323,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z725 7),(R Z4388 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1580,Z5508,Z1580,Z1580⟩,⟨(R Z2453 u107 107),Z6899,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3519,Z7472,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3757,Z7605,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z976 20),Z4731,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1821,Z6047,Z1821,Z1821⟩,⟨(R u20 Z2686 20),Z7069,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u1 Z395 1),Z4054,(R Z7746 u28 28),(R u1 Z395 1)⟩,⟨(R u71 Z1169 71),(R Z5207 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2055 u56 56),(R Z6773 u68 68),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3031 57),Z7221,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z646,(R Z4263 u90 90),Z646,Z646⟩,⟨Z1392,(R (R Z5362 u90 90) u100 100),Z1392,Z1392⟩,⟨Z2330,(R Z6848 u68 68),Z2330,Z2330⟩,⟨Z3375,Z7363,Z3375,Z3375⟩⟩,⟨⟨Z774,(R Z4423 u100 100),Z774,Z774⟩,⟨Z1603,Z5559,Z1603,Z1603⟩,⟨Z2485,Z6927,Z2485,Z2485⟩,⟨Z3569,(R Z7502 u28 28),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,Z7533,(R u65 Z23 65)⟩,⟨Z804,(R Z4494 u100 100),Z804,Z804⟩,⟨(R Z1655 u128 128),Z5630,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u50 Z2564 50),(R Z6961 u28 28),(R u50 Z2564 50),(R u50 Z2564 50)⟩⟩,⟨⟨(R u7 Z306 7),Z3823,Z7631,(R u7 Z306 7)⟩,⟨(R u117 Z1058 117),(R Z4957 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1871,(R Z6719 u68 68),Z1871,Z1871⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7121,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u76 Z477 76),Z4092,Z7782,(R u76 Z477 76)⟩,⟨(R u57 Z1242 57),(R Z5253 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2180 106),(R Z6797 u68 68),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7267,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z681,Z4314,Z681,Z681⟩,⟨Z1487,Z5426,Z1487,Z1487⟩,⟨(R u126 (R u106 Z2386 106) 126),(R Z6870 u68 68),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3443,Z7404,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,Z7563,(R u1 Z39 1)⟩,⟨(R u65 Z853 65),(R Z4615 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),(R Z5688 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2642,Z7003,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z327 71),Z3863,(R Z7694 u28 28),(R u71 Z327 71)⟩,⟨Z1107,(R Z4994 u100 100),Z1107,Z1107⟩,⟨Z1977,(R Z6740 u68 68),Z1977,Z1977⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7163,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u76 Z578 76),Z4199,Z7811,(R u76 Z578 76)⟩,⟨Z1341,(R Z5313 u90 90),Z1341,Z1341⟩,⟨Z2209,(R Z6813 u68 68),Z2209,Z2209⟩,⟨(R Z3235 u64 64),Z7301,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z703,Z4362,Z703,Z703⟩,⟨Z1555,(R Z5474 u107 107),Z1555,Z1555⟩,⟨Z2429,Z6887,Z2429,Z2429⟩,⟨Z3473,(R Z7446 u28 28),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3722,(R Z7590 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z922 20),Z4656,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1782,Z5821,Z1782,Z1782⟩,⟨Z2664,Z7047,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z343 7),Z3885,Z7723,(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),Z5049,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R Z6758 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),Z7199,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z618,Z4246,Z618,Z618⟩,⟨Z1375,(R (R Z5340 u90 90) u100 100),Z1375,Z1375⟩,⟨Z2297,(R Z6834 u68 68),Z2297,Z2297⟩,⟨Z3326,Z7332,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z739 71),Z4394,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1588,Z5516,Z1588,Z1588⟩,⟨Z2459,Z6910,Z2459,Z2459⟩,⟨Z3525,Z7478,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z261,Z3762,Z7612,Z261⟩,⟨(R u20 Z983 20),Z4929,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1825,Z6271,Z1825,Z1825⟩,⟨(R u117 Z2758 117),Z7075,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4058 u90 90),(R Z7752 u28 28),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),Z5214,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R Z6779 u68 68),Z2083,Z2083⟩,⟨(R u121 Z3045 121),Z7231,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z651,(R (R Z4268 u90 90) u100 100),Z651,Z651⟩,⟨(R u76 Z1430 76),(R (R Z5388 u90 90) u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2339,(R Z6852 u68 68),Z2339,Z2339⟩,⟨Z3384,Z7371,Z3384,Z3384⟩⟩,⟨⟨Z782,Z4440,Z782,Z782⟩,⟨Z1614,Z5579,Z1614,Z1614⟩,⟨Z2495,Z6932,Z2495,Z2495⟩,⟨Z3575,Z7513,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3593,Z7518,(R u1 Z7 1)⟩,⟨(R u76 Z791 76),Z4462,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1633,(R Z5591 u100 100),Z1633,Z1633⟩,⟨(R Z2505 u128 128),Z6939,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z285,Z3778,Z7618,Z285⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4939 u90 90),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1830,(R Z6411 u28 28),Z1830,Z1830⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7089,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4064,(R Z7758 u28 28),(R u65 Z427 65)⟩,⟨(R u20 Z1199 20),Z5227,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6785 u68 68),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z3059 121),Z7245,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z657,(R Z4283 u90 90),Z657,Z657⟩,⟨Z1464,(R Z5396 u90 90),Z1464,Z1464⟩,⟨(R Z2347 u125 125),(R Z6859 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3412,Z7381,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,Z7549,(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R Z4511 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),Z5646,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R u50 Z2586 50) u54 54) u58 58),(R Z6972 u28 28),(R (R (R u50 Z2586 50) u54 54) u58 58),(R (R (R u50 Z2586 50) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z3835,Z7654,(R u7 Z315 7)⟩,⟨Z1077,Z4965,Z1077,Z1077⟩,⟨(R u117 Z1914 117),(R Z6725 u68 68),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2860 120),Z7138,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z509,Z4114,Z7788,Z509⟩,⟨(R u121 Z1274 121),(R Z5283 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6802 u68 68),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7281,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z687,(R Z4334 u107 107),Z687,Z687⟩,⟨(R Z1498 u125 125),Z5435,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2403,(R Z6875 u68 68),Z2403,Z2403⟩,⟨Z3451,Z7412,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,Z7573,(R u1 Z44 1)⟩,⟨(R u20 Z875 20),Z4624,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u38 Z1713 38),(R Z5707 u100 100),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2647,Z7017,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z332 71),Z3874,Z7707,(R u71 Z332 71)⟩,⟨Z1116,(R Z5021 u107 107),Z1116,Z1116⟩,⟨(R u7 Z1990 7),(R Z6745 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z7174,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4207 u100 100),Z7825,(R u76 Z588 76)⟩,⟨Z1361,(R Z5320 u90 90),Z1361,Z1361⟩,⟨Z2248,(R Z6820 u68 68),Z2248,Z2248⟩,⟨(R (R Z3258 u125 125) u128 128),Z7309,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4372,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1562,Z5486,Z1562,Z1562⟩,⟨Z2441,Z6892,Z2441,Z2441⟩,⟨Z3503,Z7457,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3737,(R Z7595 u28 28),(R Z163 u12 12)⟩,⟨(R Z966 u84 84),Z4672,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5845,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u50 (R u20 Z2670 20) 50),Z7059,(R u50 (R u20 Z2670 20) 50),(R u50 (R u20 Z2670 20) 50)⟩⟩,⟨⟨(R u71 Z368 71),Z3919,(R Z7735 u28 28),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),(R Z5195 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,(R Z6764 u68 68),Z2030,Z2030⟩,⟨Z3018,Z7209,Z3018,Z3018⟩⟩,⟨⟨Z628,Z4252,Z628,Z628⟩,⟨Z1384,(R Z5350 u90 90),Z1384,Z1384⟩,⟨Z2318,(R (R Z6840 u28 28) u68 68),Z2318,Z2318⟩,⟨Z3351,Z7338,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z748 71),Z4414,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1594,(R Z5527 u100 100),Z1594,Z1594⟩,⟨(R Z2475 u64 64),Z6920,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3534,Z7492,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3606,(R Z7524 u28 28),(R u1 Z15 1)⟩,⟨(R u76 Z797 76),Z4467,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1638,(R Z5617 u107 107),Z1638,Z1638⟩,⟨(R u57 (R u50 Z2516 50) 57),Z6946,(R u57 (R u50 Z2516 50) 57),(R u57 (R u50 Z2516 50) 57)⟩⟩,⟨⟨(R Z295 u102 102),Z3784,Z7622,(R Z295 u102 102)⟩,⟨Z1044,(R Z4945 u90 90),Z1044,Z1044⟩,⟨Z1834,Z6611,Z1834,Z1834⟩,⟨Z2842,Z7100,Z2842,Z2842⟩⟩,⟨⟨Z436,Z4071,Z7769,Z436⟩,⟨Z1222,(R Z5238 u107 107),Z1222,Z1222⟩,⟨(R u106 Z2164 106),(R Z6789 u68 68),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7254 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4296 u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1472 u30 30),(R Z5410 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2358 62),(R Z6863 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3422,Z7387,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,Z7555,(R u65 Z32 65)⟩,⟨(R u1 Z830 1),(R Z4594 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u1 Z1675 1),(R (R Z5675 u100 100) u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2623,Z6979,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z319 71),Z3841,Z7674,(R u71 Z319 71)⟩,⟨(R Z1097 u30 30),Z4978,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u38 Z1931 38),(R Z6729 u68 68),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u117 Z2865 117),Z7150,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R Z518 u12 12),Z4119,Z7795,(R Z518 u12 12)⟩,⟨(R u121 Z1280 121),Z5290,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2195,(R Z6806 u68 68),Z2195,Z2195⟩,⟨(R u126 Z3209 126),Z7288,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z693,Z4340,Z693,Z693⟩,⟨(R u126 Z1536 126),(R (R Z5445 u100 100) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2412,(R Z6879 u68 68),Z2412,Z2412⟩,⟨Z3456,Z7418,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,Z7581,(R u65 Z69 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4643,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1766,(R Z5797 u107 107),Z1766,Z1766⟩,⟨Z2655,Z7022,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z336 7),Z3878,Z7714,(R u7 Z336 7)⟩,⟨(R Z1126 u118 118),(R Z5028 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1996 7),(R Z6750 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2943 57),Z7179,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z595 76),Z4224,Z7831,(R u76 Z595 76)⟩,⟨(R Z1365 u28 28),(R Z5327 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z6824 u68 68),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3317,Z7320,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z720 7),(R Z4376 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1574,Z5493,Z1574,Z1574⟩,⟨(R Z2450 u107 107),Z6896,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3512,Z7463,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3753,Z7601,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z971 20),Z4707,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1817 u107 107),(R Z5959 u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u50 Z2680 50),Z7063,(R u50 Z2680 50),(R u50 Z2680 50)⟩⟩,⟨⟨Z387,Z3947,(R Z7741 u28 28),Z387⟩,⟨(R u71 Z1163 71),(R Z5201 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u38 Z2041 38),(R Z6770 u68 68),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u57 Z3022 57),(R Z7217 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z635,(R Z4259 u90 90),Z635,Z635⟩,⟨Z1389,(R (R Z5356 u90 90) u100 100),Z1389,Z1389⟩,⟨Z2323,(R (R Z6844 u28 28) u68 68),Z2323,Z2323⟩,⟨Z3359,(R Z7353 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z758,Z4419,Z758,Z758⟩,⟨Z1600,(R Z5554 u107 107),Z1600,Z1600⟩,⟨(R Z2480 u64 64),Z6924,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3564,Z7497,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3611,(R Z7528 u28 28),(R u65 Z20 65)⟩,⟨(R u76 Z801 76),(R Z4484 u100 100),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1646,(R Z5624 u107 107),Z1646,Z1646⟩,⟨(R u121 Z2548 121),Z6952,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3818,Z7627,(R u7 Z302 7)⟩,⟨Z1051,Z4952,Z1051,Z1051⟩,⟨Z1838,(R Z6716 u68 68),Z1838,Z1838⟩,⟨(R Z2850 u56 56),Z7104,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4087 u107 107),Z7778,(R u76 Z467 76)⟩,⟨(R Z1229 u84 84),(R (R Z5249 u100 100) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u106 Z2173 106),(R Z6794 u68 68),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3106,Z7261,Z3106,Z3106⟩⟩,⟨⟨(R Z678 u30 30),(R Z4310 u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1481,(R Z5419 u100 100),Z1481,Z1481⟩,⟨(R u126 Z2377 126),(R Z6867 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,Z7399,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3653,Z7559,(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R Z4603 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),(R Z5682 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2635,Z6986,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z324 71),Z3860,(R Z7690 u28 28),(R u71 Z324 71)⟩,⟨Z1103,Z4989,Z1103,Z1103⟩,⟨(R (R u38 Z1948 38) u54 54),(R Z6735 u68 68),(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u120 Z2914 120),Z7156,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u76 Z573 76),Z4194,Z7801,(R u76 Z573 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5305,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2204,(R Z6810 u68 68),Z2204,Z2204⟩,⟨(R Z3232 u64 64),Z7298,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z700,Z4350,Z700,Z700⟩,⟨(R Z1547 u90 90),(R Z5452 u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2425,Z6884,Z2425,Z2425⟩,⟨Z3470,Z7437,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3696,Z7586,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z915 u90 90) u114 114),Z4648,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1776,(R Z5810 u107 107),Z1776,Z1776⟩,⟨Z2661,Z7034,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z340 7),Z3882,Z7719,(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),Z5035,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),(R Z6755 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7192 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z599,Z4234,Z7849,Z599⟩,⟨Z1372,(R Z5335 u90 90),Z1372,Z1372⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z6831 u68 68),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3321,Z7325,Z3321,Z3321⟩⟩,⟨⟨Z728,Z4390,Z728,Z728⟩,⟨Z1583,(R Z5509 u100 100),Z1583,Z1583⟩,⟨Z2454,Z6900,Z2454,Z2454⟩,⟨Z3521,Z7474,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3759,Z7606,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z977 20),Z4732,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1822,Z6051,Z1822,Z1822⟩,⟨(R u120 Z2697 120),Z7070,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u1 Z396 1),Z4055,(R Z7749 u28 28),(R u1 Z396 1)⟩,⟨(R u71 Z1171 71),Z5209,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2064 120),(R Z6774 u68 68),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3032 57),Z7222,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z647,(R Z4264 u90 90),Z647,Z647⟩,⟨Z1393,(R (R Z5382 u90 90) u107 107),Z1393,Z1393⟩,⟨Z2332,(R Z6849 u68 68),Z2332,Z2332⟩,⟨Z3376,Z7364,Z3376,Z3376⟩⟩,⟨⟨Z778,(R Z4434 u107 107),Z778,Z778⟩,⟨Z1604,Z5564,Z1604,Z1604⟩,⟨Z2487,Z6928,Z2487,Z2487⟩,⟨Z3570,Z7503,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,Z7537,(R u65 Z24 65)⟩,⟨Z808,(R Z4495 u100 100),Z808,Z808⟩,⟨(R Z1656 u128 128),Z5633,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R (R u50 Z2581 50) u54 54) u58 58),Z6964,(R (R (R u50 Z2581 50) u54 54) u58 58),(R (R (R u50 Z2581 50) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z307 7),Z3824,(R Z7633 u28 28),(R u7 Z307 7)⟩,⟨(R u117 Z1064 117),Z4958,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u38 Z1873 38),(R Z6720 u68 68),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7122,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z4094,Z7783,(R u106 (R u76 Z479 76) 106)⟩,⟨(R u57 Z1244 57),(R Z5256 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6798 u68 68),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7273,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z682,Z4315,Z682,Z682⟩,⟨Z1490,Z5429,Z1490,Z1490⟩,⟨(R u126 Z2390 126),(R Z6871 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3445,Z7405,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,Z7567,(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R Z4618 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R Z5691 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2643,Z7006,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z328 71),Z3864,(R Z7695 u28 28),(R u71 Z328 71)⟩,⟨Z1108,(R Z4995 u100 100),Z1108,Z1108⟩,⟨(R u7 Z1981 7),(R Z6741 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7165,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u76 Z579 76),Z4200,Z7812,(R u76 Z579 76)⟩,⟨Z1353,(R Z5314 u90 90),Z1353,Z1353⟩,⟨Z2210,(R Z6814 u68 68),Z2210,Z2210⟩,⟨Z3254,Z7302,Z3254,Z3254⟩⟩,⟨⟨Z704,Z4363,Z704,Z704⟩,⟨Z1557,(R Z5476 u107 107),Z1557,Z1557⟩,⟨Z2430,Z6888,Z2430,Z2430⟩,⟨Z3475,(R Z7447 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3725,(R Z7591 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z926 20),Z4666,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1787,Z5822,Z1787,Z1787⟩,⟨Z2665,Z7050,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z344 7),Z3886,Z7724,(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),Z5050,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R Z6759 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z7202,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z620,Z4247,Z620,Z620⟩,⟨Z1376,(R (R Z5343 u90 90) u107 107),Z1376,Z1376⟩,⟨Z2306,(R Z6835 u68 68),Z2306,Z2306⟩,⟨Z3328,(R Z7333 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z740 71),Z4396,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1589,Z5519,Z1589,Z1589⟩,⟨Z2461,Z6911,Z2461,Z2461⟩,⟨Z3527,Z7483,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u38 Z263 38),Z3763,Z7613,(R u38 Z263 38)⟩,⟨(R u20 Z986 20),Z4932,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1826,Z6299,Z1826,Z1826⟩,⟨(R u117 Z2761 117),Z7076,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4059 u90 90),(R Z7753 u28 28),(R u65 Z418 65)⟩,⟨Z1182,Z5215,Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R Z6780 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),Z7232,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z652,(R (R Z4278 u90 90) u107 107),Z652,Z652⟩,⟨(R u76 Z1439 76),(R (R Z5389 u90 90) u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2342 u125 125),(R Z6853 u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3385,Z7377,Z3385,Z3385⟩⟩,⟨⟨(R Z783 u12 12),Z4443,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5580,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2498,Z6933,Z2498,Z2498⟩,⟨Z3577,Z7514,Z3577,Z3577⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40154 ok40154)
