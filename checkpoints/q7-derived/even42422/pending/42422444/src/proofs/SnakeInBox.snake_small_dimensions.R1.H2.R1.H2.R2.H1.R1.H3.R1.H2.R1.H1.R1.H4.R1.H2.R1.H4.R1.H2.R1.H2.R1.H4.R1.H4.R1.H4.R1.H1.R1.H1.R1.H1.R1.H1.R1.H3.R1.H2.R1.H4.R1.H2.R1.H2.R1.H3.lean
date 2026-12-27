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
private def s39560 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 3557138469) (lf 819749695013699628) (lf 3557138469) (lf 3557138469)) (node (lf 48933703852103) (lf 9372063002007264231514) (lf 48933703852103) (lf 48933703852103)) (node (lf 15235375275) (lf 8560145015501272629268) (lf 15235375275) (lf 15235375275))) (node (node (lf 253963) (lf 981870486713761803) (lf 253963) (lf 253963)) (node (lf 12819243183) (lf 1035930175722176564) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 1103489671583268896) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 909828290133966874) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546408279781031942) (lf 1008911876090232843) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 8486457137089800208438) (lf 12953526455) (lf 12953526455)) (node (lf 990912328639266970) (lf 6272559594774731063308) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195149) (lf 7674737337554715590692) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 1008892084880834588) (lf 2214846487) (lf 2214846487)) (node (lf 9371806279240076607646) (lf 1008911876090413120) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123709622460577) (lf 7305703363693911605260) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424567) (lf 909834889216999492) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (node (lf 7046750245) (lf 864785692227010604) (lf 7046750245) (lf 7046750245)) (node (lf 981897982089117834) (lf 134702523580428) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114718439) (lf 7674566193072293806102) (lf 17114718439) (lf 17114718439))) (node (node (lf 927837191354318986) (lf 1116987273641295883) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12953460911) (lf 136347495497780) (lf 12953460911) (lf 12953460911)) (node (lf 9003002018649834291348) (lf 1103509463061299236) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 206716307046488) (lf 7010510433512864399392) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14564139169) (lf 139646433034247) (lf 14564139169) (lf 14564139169)) (node (lf 105015911276699) (lf 9371981917422762115126) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305045) (lf 7969669056758351577100) (lf 15101305045) (lf 15101305045)) (node (lf 3227927) (lf 882806693175001126) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 7822257242551085383708) (lf 14966579351) (lf 14966579351)) (node (lf 869299194305052832) (lf 1035944469373550664) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7047241765) (lf 8191246158425383026700) (lf 7047241765) (lf 7047241765)) (node (lf 3522881) (lf 1071971072872398928) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 3375481) (lf 11074183301) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 9150539918246993887276) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 1103489670777962516) (lf 5302214727) (lf 5302214727)) (node (lf 15973613744) (lf 1044936278686892054) (lf 15973613744) (lf 15973613744))) (node (node (lf 14027071633) (lf 126450682724363) (lf 14027071633) (lf 14027071633)) (node (lf 12282388627) (lf 1144034160575987764) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882121) (lf 134704671424600) (lf 66526426882121) (lf 66526426882121)) (node (lf 1810621) (lf 7674737335355692335136) (lf 1810621) (lf 1810621))) (node (node (lf 6862900449933387776138) (lf 139646433148939) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356244535) (lf 8043735281518988918842) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195727) (lf 6051252709085342334988) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178785) (lf 7969885243834116915238) (lf 3178785) (lf 3178785))) (node (node (lf 10805813393) (lf 1144000075715379228) (lf 10805813393) (lf 10805813393)) (node (lf 15235375299) (lf 1144040757645852744) (lf 15235375299) (lf 15235375299)) (node (lf 108203214755541699262988326) (lf 828747003763834900) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391821) (lf 8781695118660283990078) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1663115) (lf 3359103) (lf 1663115) (lf 1663115)) (node (lf 846773498580123788) (lf 837769590141796404) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1712209) (lf 1103496267982045206) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 7674566195271317061658) (lf 2007251) (lf 2007251))) (node (node (lf 10182836931262867980292) (lf 1144014369366392843) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107957927) (lf 864791189785149494) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 1103500669249847366) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203706269886) (lf 8560081973902582349860) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10478164982626875768844) (lf 1144050653250650123) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115691372703) (lf 9371981919621785370682) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690018385) (lf 828753600296828940) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326251) (lf 936849889374634032) (lf 3326251) (lf 3326251))) (node (node (lf 3422904355) (lf 9150593952646429409308) (lf 3422904355) (lf 3422904355)) (node (lf 47833655337027) (lf 9372062998708729348180) (lf 47833655337027) (lf 47833655337027)) (node (lf 1908841) (lf 7231862348601457147924) (lf 1908841) (lf 1908841)) (node (lf 3359063) (lf 8560262142076933308496) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286731) (lf 3440993) (lf 286731) (lf 286731)) (node (lf 94569074278532) (lf 8264961094718503436332) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874309) (lf 9372063008604333998182) (lf 57729796874309) (lf 57729796874309)) (node (lf 15168258218) (lf 7969876226739257507860) (lf 15168258218) (lf 15168258218))) (node (node (lf 647215) (lf 1144000075715018763) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 954868679756480564) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 1103503965234642976) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 7969849208440028119066) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237141) (lf 116553870278667) (lf 1237141) (lf 1237141)) (node (lf 136352328261814) (lf 1008906378532274230) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869909) (lf 7231790286609372577804) (lf 6241869909) (lf 6241869909)) (node (lf 3326221) (lf 8560199067492894195748) (lf 3326221) (lf 3326221))) (node (node (lf 4228112411) (lf 6863008536317934354460) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028256) (lf 8265123235300205346880) (lf 175926223028256) (lf 175926223028256)) (node (lf 1013431976446263456) (lf 882806691430170636) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391803) (lf 1044942878038360132) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3211631) (lf 1089541) (lf 1089541)) (node (lf 162734700544036) (lf 9150449846254446313516) (lf 162734700544036) (lf 162734700544036)) (node (lf 5436383245) (lf 891789700288266252) (lf 5436383245) (lf 5436383245)) (node (lf 17114718439) (lf 7231862349700968775702) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 105557411659787) (lf 5435957261) (lf 5435957261)) (node (lf 12953460881) (lf 1008922871206674484) (lf 12953460881) (lf 12953460881)) (node (lf 48934106488855) (lf 1103490771497566246) (lf 48934106488855) (lf 48934106488855)) (node (lf 136904835801273) (lf 828755800662294560) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 50031738724379) (lf 981901273039798283) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844221082) (lf 864793388808405050) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1826911) (lf 6051225687487578062860) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 972878685722574886) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293663) (lf 864776895194464284) (lf 53330676293663) (lf 53330676293663)) (node (lf 4765294659) (lf 123151745466440) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648525766692) (lf 8560199054298754662412) (lf 1603338648525766692) (lf 1603338648525766692)) (node (lf 3227975) (lf 7305793463174249873470) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 3473785) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 1035922479141011500) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 1103500665894404116) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 7305793441184017317910) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 139646432870411) (lf 1812111379) (lf 1812111379)) (node (lf 29140480991253) (lf 1117019159478976564) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769417) (lf 1103500668712976446) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902529118) (lf 8560262115688654241824) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8043618172539877081226) (lf 1117012562409111563) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823350956087) (lf 9371900854828492554298) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862815) (lf 7305631306099873546252) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326241) (lf 8560262118987189125158) (lf 3326241) (lf 3326241))) (node (node (lf 123705863938193) (lf 8486457122796149047324) (lf 123705863938193) (lf 123705863938193)) (node (lf 565315) (lf 1035944469373567060) (lf 565315) (lf 565315)) (node (lf 131407277777063) (lf 7674539170375017906196) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539277) (lf 7969930296323065118788) (lf 3539277) (lf 3539277)))) (node (node (node (lf 95117487743109) (lf 3473791) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719403) (lf 100061329932340) (lf 3288719403) (lf 3288719403)) (node (lf 15101206735) (lf 1103472078994309146) (lf 15101206735) (lf 15101206735)) (node (lf 2023603) (lf 7969732114849716273178) (lf 2023603) (lf 2023603))) (node (node (lf 14295408787) (lf 102263910105146) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669479) (lf 9150449851752004452406) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584816600607743361050) (lf 1103512763877933126) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3219847) (lf 936849888569327652) (lf 3219847) (lf 3219847))) (node (node (lf 103914386186381) (lf 774704903586414620) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015911309487) (lf 981890277923422272) (lf 105015911309487) (lf 105015911309487)) (node (lf 12986944728738600517712) (lf 7674593209172499939340) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457325) (lf 7674728336952530599984) (lf 3457325) (lf 3457325))) (node (node (lf 15235063971) (lf 9372062967922403770396) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 1144034160575987798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 7010510426915794632724) (lf 66527500755017) (lf 66527500755017)) (lf 3178841)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912663591) (lf 7822257251347178405932) (lf 6912663591) (lf 6912663591)) (node (lf 12101532530700077023300) (lf 1103463281961631756) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 69826438291503) (lf 7969930269934786052116) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433745) (lf 864785690750451723) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 1035933474257109044) (lf 1450033) (lf 1450033)) (node (lf 12544200349672429617172) (lf 1103478676735262756) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16712130743) (lf 7010501426313609642016) (lf 16712130743) (lf 16712130743))) (node (node (lf 1777815) (lf 119856096297032) (lf 1777815) (lf 1777815)) (node (lf 11585104751532957909018) (lf 8265123229802647207990) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 794717) (lf 7969660049559096819724) (lf 794717) (lf 794717)) (node (lf 3260687) (lf 8560262117887677497380) (lf 3260687) (lf 3260687))) (node (node (lf 10805829787) (lf 819740899860201500) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421873) (lf 9150593972437638709312) (lf 106115691421873) (lf 106115691421873)) (node (lf 811075) (lf 7305766414088694906892) (lf 811075) (lf 811075)) (node (lf 3522875) (lf 999907981276201030) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 1008900880974020652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495245659191197708) (lf 1103464382010146836) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 140203773452495) (lf 828753600967917590) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187981) (lf 116553870114823) (lf 1187981) (lf 1187981)) (node (lf 3959857203) (lf 119852807929908) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 882798993707925546) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1121530463204868280) (lf 891813892027105312) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 85232590957989897410068490) (lf 1117009263874179083) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559227) (lf 9150449853951027707962) (lf 12953559227) (lf 12953559227)) (node (lf 53332690001951) (lf 7010456379322219577356) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293467) (lf 7231979452087373643814) (lf 3293467) (lf 3293467))) (node (node (lf 10625756950164884652048) (lf 9150449837458353291292) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13356277955) (lf 1008926169741606984) (lf 13356277955) (lf 13356277955)) (node (lf 57731273482279) (lf 8781650055176219508748) (lf 57731273482279) (lf 57731273482279)) (node (lf 3375433) (lf 7674737351848366751806) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 1351104630041640972) (lf 9150566939844758159404) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966989007) (lf 1103512760522489876) (lf 14966989007) (lf 14966989007)) (node (lf 1007699) (lf 7969930271034297679894) (lf 1007699) (lf 1007699))) (node (node (lf 10403111059) (lf 954863182198259723) (lf 10403111059) (lf 10403111059)) (node (lf 169328347742228) (lf 7822257256844736544822) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101272277) (lf 909834885123358788) (lf 15101272277) (lf 15101272277)) (node (lf 115457101795695841518534718) (lf 7969741127546529169444) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 51129505521691) (lf 1035951068926492768) (lf 51129505521691) (lf 51129505521691)) (node (lf 96111964126363120197550110) (lf 1116994970223034426) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926708908190) (lf 6493992581253686394892) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309863) (lf 909828291207708714) (lf 3309863) (lf 3309863))) (node (node (lf 15101075617) (lf 1035913683047989276) (lf 15101075617) (lf 15101075617)) (node (lf 696389) (lf 8486484175180238897236) (lf 696389) (lf 696389)) (node (lf 135805726941351) (lf 828750302298767380) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293521) (lf 8560262135479863541828) (lf 3293521) (lf 3293521)))) (node (node (node (lf 702640716170477700) (lf 85765396856839) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3154468903) (lf 1116992771199516724) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 1103489671180615706) (lf 5839167571) (lf 5839167571)) (node (lf 1108019663920054450) (lf 828755800259641370) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14295408773) (lf 981886982677020730) (lf 14295408773) (lf 14295408773)) (node (lf 135802505322647) (lf 981884780365283382) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510733373595) (lf 999917872787210328) (lf 121510733373595) (lf 121510733373595)) (node (lf 3318163) (lf 1071957877390688292) (lf 3318163) (lf 3318163))) (node (node (lf 6936696433977169445004) (lf 9371720694350722990108) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 140200551866527) (lf 1144019866924679232) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944727638820388896) (lf 828755799320117260) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3375413) (lf 7969930285327948841008) (lf 3375413) (lf 3375413))) (node (node (lf 12013887651) (lf 94562832252972) (lf 12013887651) (lf 12013887651)) (node (lf 13826056386) (lf 1117019159478976598) (lf 13826056386) (lf 13826056386)) (node (lf 991337) (lf 7305703368091958116372) (lf 991337) (lf 991337)) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 1597573) (lf 1597573)) (node (lf 126456052375714) (lf 9150422824656682041388) (lf 126456052375714) (lf 126456052375714)) (node (lf 1663051) (lf 738667312957390860) (lf 1663051) (lf 1663051)) (node (lf 1958119) (lf 5903651740395191353366) (lf 1958119) (lf 1958119))) (node (node (lf 1695883) (lf 981879282806915079) (lf 1695883) (lf 1695883)) (node (lf 35737416605713) (lf 5771952180) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002018649834406084) (lf 882795695173042212) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2039929) (lf 7969732118148251156512) (lf 2039929) (lf 2039929))) (node (node (lf 1777813) (lf 126450682888203) (lf 1777813) (lf 1777813)) (node (lf 105016045559963) (lf 8486511180285328752694) (lf 105016045559963) (lf 105016045559963)) (node (lf 761885) (lf 6272568601973985820684) (lf 761885) (lf 761885)) (node (lf 3195157) (lf 7231916401692590342182) (lf 3195157) (lf 3195157))) (node (node (lf 10671579287) (lf 9150404801462079504412) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171377) (lf 9372062987713613070400) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007331) (lf 8191237151226128269324) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 1044946176573243466) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1613957) (lf 3473779) (lf 1613957) (lf 1613957)) (node (lf 11611234467) (lf 954857684774584364) (lf 11611234467) (lf 11611234467)) (node (lf 5436465227) (lf 1103473178103300116) (lf 5436465227) (lf 5436465227)) (node (lf 16040730801) (lf 855785094336987158) (lf 16040730801) (lf 16040730801))) (node (node (lf 1319057) (lf 119852807651339) (lf 1319057) (lf 1319057)) (node (lf 3959840803) (lf 139646433148980) (lf 3959840803) (lf 3959840803)) (node (lf 48934106603593) (lf 134703329247300) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007709) (lf 7305793446681575456800) (lf 1007709) (lf 1007709))) (node (node (lf 120407060603027) (lf 123151745466379) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559197) (lf 1008908577555415098) (lf 12953559197) (lf 12953559197)) (node (lf 69825364418639) (lf 7674539165976971395084) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440925) (lf 8560145025396877279270) (lf 3440925) (lf 3440925))) (node (node (lf 123705863954589) (lf 981870486714122268) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624729795) (lf 1035951066443415624) (lf 13624729795) (lf 13624729795)) (node (lf 61029808365639) (lf 7674521155976508391444) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490121) (lf 8781541996272953114686) (lf 3490121) (lf 3490121)))) (node (node (node (lf 614411) (lf 3441021) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 9371954890327439704108) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 134702523662358) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 7010483408616565243930) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 1008906378532012043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 8486340043499488362550) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 999906877670932548) (lf 1794139) (lf 1794139)) (node (lf 140203773386943) (lf 7305703376888051138596) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 51129505521677) (lf 1117019159478976519) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115691405487) (lf 9371927876426256826426) (lf 106115691405487) (lf 106115691405487)) (node (lf 1144036915530023070) (lf 7305649320498383061004) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3162411) (lf 8560289142783976652842) (lf 3162411) (lf 3162411))) (node (node (lf 2617548835) (lf 8486484144393913319452) (lf 2617548835) (lf 2617548835)) (node (lf 116561454579844) (lf 9150593983432754987092) (lf 116561454579844) (lf 116561454579844)) (node (lf 8781695141208057757862) (lf 7674566191972782178324) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424597) (lf 8560262136579375169606) (lf 3424597) (lf 3424597)))) (node (node (node (lf 253969) (lf 864776894657298443) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 954865381221548084) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 972862190162477082) (lf 14698586323) (lf 14698586323)) (node (lf 8523817079) (lf 7674611231267590848538) (lf 8523817079) (lf 8523817079))) (node (node (lf 47832447049751) (lf 954868679756480523) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 1144014369366540342) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 5682263784414951669772) (lf 120410684874907) (lf 120410684874907)) (node (lf 3514795) (lf 7305793448880598712356) (lf 3514795) (lf 3514795))) (node (node (lf 8117414155484147122316) (lf 85766739230748) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9371810785588751548590) (lf 8486457142587358347328) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 123710025179345) (lf 8191120057635816423436) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506485) (lf 972881985465417790) (lf 3506485) (lf 3506485))) (node (node (lf 3557072931) (lf 1008900880973856812) (lf 3557072931) (lf 3557072931)) (node (lf 126457663250626) (lf 9150593986731289870426) (lf 126457663250626) (lf 126457663250626)) (node (lf 16644907238) (lf 936849887495585812) (lf 16644907238) (lf 16644907238)) (lf 3490139))))) (node (node (node (node (node (lf 155653) (lf 3342687) (lf 155653) (lf 155653)) (node (lf 94569074278532) (lf 7822239236948668891180) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874311) (lf 9150621011627589025888) (lf 57729796874311) (lf 57729796874311)) (node (lf 15973761226) (lf 7305793440084505690132) (lf 15973761226) (lf 15973761226))) (node (node (lf 385035) (lf 1008892084880637963) (lf 385035) (lf 385035)) (node (lf 16040468655) (lf 1116994970222805044) (lf 16040468655) (lf 16040468655)) (node (lf 981901281160872082) (lf 1103490771094913056) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8523800663) (lf 1044936278955327514) (lf 8523800663) (lf 8523800663))) (node (node (lf 12282159251) (lf 1035933474257109003) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184567) (lf 9150539923744552026166) (lf 136902151184567) (lf 136902151184567)) (node (lf 999919527894007962) (lf 6493920523659648335884) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244301) (lf 7969885242734605287460) (lf 3244301) (lf 3244301))) (node (node (lf 4228128799) (lf 1035913683047710748) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 1035933474257289280) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764496) (lf 7674638245168773726220) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473719) (lf 936856486981271620) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (node (lf 7046832167) (lf 8043645201829859950636) (lf 7046832167) (lf 7046832167)) (node (lf 5436432453) (lf 1103489670241091596) (lf 5436432453) (lf 5436432453)) (node (lf 16040911055) (lf 7969714098252183502870) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 1144008871808172043) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 139646433034292) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106587159) (lf 134702523793446) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775456473) (lf 7231871362397781671968) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1777849) (lf 139646433034251) (lf 1777849) (lf 1777849)) (node (lf 105015911211163) (lf 9372062982216054931510) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101304989) (lf 8191029985643268849676) (lf 15101304989) (lf 15101304989)) (node (lf 3277079) (lf 891813892429758502) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 8043618171436002656284) (lf 14966841503) (lf 14966841503)) (node (lf 869299194036617376) (lf 1117009263874179144) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7046996005) (lf 8560181039900245147660) (lf 7046996005) (lf 7046996005)) (node (lf 3547567) (lf 1044953873154637912) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 9371900847131911159852) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 882786899080019988) (lf 6375989323) (lf 6375989323)) (node (lf 130857454665904) (lf 7305766419586253045782) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 14027202705) (lf 126453166161972) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 1035951066443415604) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332425) (lf 134705074077790) (lf 53332287332425) (lf 53332287332425)) (node (lf 16376365244) (lf 7969885240535582031904) (lf 16376365244) (lf 16376365244))) (node (node (lf 8043492070650799079562) (lf 1008926169741606923) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823350956091) (lf 8265096210403906191418) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202833862875) (lf 828750301761896460) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211553) (lf 8191246172719034187814) (lf 3211553) (lf 3211553))) (node (node (lf 12953329821) (lf 954848888681562140) (lf 12953329821) (lf 12953329821)) (node (lf 8338874188302428700867) (lf 1144050653250650184) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608643271) (lf 7010456383720266088468) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440973) (lf 7674737355146901635140) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 846771849111306380) (lf 864791188308672564) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465225) (lf 1103500666028621846) (lf 5436465225) (lf 5436465225)) (node (lf 2007219) (lf 7969714100451206758426) (lf 2007219) (lf 2007219))) (node (node (lf 10182981046450943836164) (lf 864793387331960843) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015777091751) (lf 8043645207327418089526) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961290) (lf 972886379418288198) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162371) (lf 855785095276511268) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397525) (lf 774704901304713244) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200686117047) (lf 9372062984415078187066) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690018337) (lf 7010510422517748121612) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375405) (lf 972878686393663536) (lf 3375405) (lf 3375405))) (node (node (lf 11208532131) (lf 9371954881531346681884) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 1008926169741606998) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121032807) (lf 7305649324896429572116) (lf 8121032807) (lf 8121032807)) (node (lf 3408215) (lf 8781695136252470034526) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548875) (lf 3473761) (lf 548875) (lf 548875)) (node (lf 11544076420) (lf 8486322023603420708908) (lf 11544076420) (lf 11544076420)) (node (lf 57730333745221) (lf 134701181263908) (lf 57730333745221) (lf 57730333745221)) (node (lf 130857051963562) (lf 7674737328758622568468) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 81605370723245044590002182) (lf 94561490010123) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 105558888153140) (lf 12819226791) (lf 12819226791)) (node (lf 12544200349672429731908) (lf 1103509462792863776) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 7986667575) (lf 8560145018799807512602) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319063) (lf 116557561364552) (lf 1319063) (lf 1319063)) (node (lf 1531963) (lf 1035927976699150390) (lf 1531963) (lf 1531963)) (node (lf 761947) (lf 7305577262904345001996) (lf 761947) (lf 761947)) (node (lf 3162383) (lf 7969930278730879074340) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 7084369465202851627036) (lf 6375596059) (lf 6375596059)) (node (lf 1441187619047604256) (lf 8486484164185122619456) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1013430876934635680) (lf 909828289194442764) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3440955) (lf 1071964475802632260) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 162734700625956) (lf 954857684640268332) (lf 162734700625956) (lf 162734700625956)) (node (lf 6241787917) (lf 1103496267310956556) (lf 6241787917) (lf 6241787917)) (node (lf 16040911055) (lf 7305649325995941199894) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288604689) (lf 105562444922932) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 1035944469373550644) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641470535) (lf 972868787232243750) (lf 52232641470535) (lf 52232641470535)) (node (lf 1121531563521933528) (lf 7969786161343779700768) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 85231410240267290920763402) (lf 981901276328181844) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844155546) (lf 8043645209526441345082) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690034775) (lf 6125012663782550487052) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 999900283486847014) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293661) (lf 7822284264148849655836) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033730115) (lf 126450683002952) (lf 5033730115) (lf 5033730115)) (node (lf 195719646969892) (lf 8781559983183671934988) (lf 195719646969892) (lf 195719646969892)) (node (lf 3260743) (lf 7674728344649111994430) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 3506553) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 1116987273641639980) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 972858891627593748) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 7674728322658879438870) (lf 974931) (lf 974931))) (node (node (lf 3422724115) (lf 139647305891892) (lf 3422724115) (lf 3422724115)) (node (lf 169328347856932) (lf 1144040757645852724) (lf 169328347856932) (lf 169328347856932)) (node (lf 12691792317210438565960) (lf 972881981371777086) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 14093884496544902529086) (lf 828753601907441700) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1286173) (lf 1117012563684425818) (lf 1286173) (lf 1286173)) (node (lf 69823350956079) (lf 981886979388653626) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202699612367) (lf 7674566187574735667212) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211559) (lf 8560289140584953397286) (lf 3211559) (lf 3211559))) (node (node (lf 123708011454621) (lf 9150539909450900865052) (lf 123708011454621) (lf 123708011454621)) (node (lf 5704851525) (lf 1117009263874195540) (lf 5704851525) (lf 5704851525)) (node (lf 135805324288199) (lf 7969687075554907602964) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178833) (lf 8191291225207982391364) (lf 3178833) (lf 3178833)))) (node (node (node (lf 95118293082253) (lf 3506559) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 981884780365135924) (lf 3288719399) (lf 3288719399)) (node (lf 15101206673) (lf 1103475377529241626) (lf 15101206673) (lf 15101206673)) (node (lf 1859795) (lf 6272640667264605274138) (lf 1859795) (lf 1859795))) (node (node (lf 117108525670547) (lf 954865381221548043) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642841255) (lf 9371810780636921724982) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825607806998102042) (lf 972888578441543754) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3252619) (lf 972878685588357156) (lf 3252619) (lf 3252619))) (node (node (lf 121506572230797) (lf 8043555121041219354652) (lf 121506572230797) (lf 121506572230797)) (node (lf 105015911309471) (lf 1008911876090298432) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600517664) (lf 7969741114352389636108) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3506477) (lf 7969876242132420296752) (lf 3506477) (lf 3506477))) (node (node (lf 11476983971) (lf 819749693805723692) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 1035951066443415638) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121032807) (lf 7231871355800711905300) (lf 8121032807) (lf 8121032807)) (lf 3227993)))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 837764094462738476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101532535098123534404) (lf 1103464381473275916) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1648378493358686254) (lf 8191291198819703324692) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1695889) (lf 94562832187403) (lf 1695889) (lf 1695889)) (node (lf 35737416622125) (lf 1116998268757737524) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330785989) (lf 134702523777060) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114783975) (lf 7231862355198526914592) (lf 17114783975) (lf 17114783975))) (node (node (lf 1319061) (lf 123151745351691) (lf 1319061) (lf 1319061)) (node (lf 11585104751532957843482) (lf 8486484158687564480566) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321693) (lf 8191020978444014092300) (lf 6510321693) (lf 6510321693)) (node (lf 3293455) (lf 8781623046772594769956) (lf 3293455) (lf 3293455))) (node (node (lf 10805829783) (lf 8043600157037493141532) (lf 10805829783) (lf 10805829783)) (node (lf 106115691421857) (lf 9371954901322555981888) (lf 106115691421857) (lf 106115691421857)) (node (lf 811043) (lf 7453340366678639755276) (lf 811043) (lf 811043)) (node (lf 3309887) (lf 1044943977549987910) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1155205) (lf 3359091) (lf 1155205) (lf 1155205)) (node (lf 10994466657705893576714) (lf 1035922479140896812) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1495245658788495372) (lf 1103466581033435156) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 140203773452463) (lf 7231871356900223533078) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10805715085) (lf 116553870114827) (lf 10805715085) (lf 10805715085)) (node (lf 3557187619) (lf 123151745466420) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151126) (lf 1103500667370799146) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1040507) (lf 936849888300892192) (lf 1040507) (lf 1040507))) (node (node (lf 102815008792731) (lf 1144030862041055243) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107373) (lf 954865381221662778) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451415) (lf 7231817308207136849932) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326235) (lf 7305766428382346068006) (lf 3326235) (lf 3326235))) (node (node (lf 10625756967207516225552) (lf 9371810766343270563868) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13624713411) (lf 1035947767908483144) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616135) (lf 8781695091172493295628) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408201) (lf 7969885257028256448574) (lf 3408201) (lf 3408201)))) (node (node (node (lf 106507) (lf 3375485) (lf 106507) (lf 106507)) (node (lf 1351106279510409228) (lf 9371927868729675431980) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040730831) (lf 1103469879702585366) (lf 16040730831) (lf 16040730831)) (node (lf 1007667) (lf 6051252716781923729434) (lf 1007667) (lf 1007667))) (node (node (lf 14161207443) (lf 954863185889493046) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 837769592020877366) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 1103496271069052996) (lf 16711885013) (lf 16711885013)) (node (lf 140204310388959) (lf 828755800930730020) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15944730714125) (lf 1117015860944044039) (lf 15944730714125) (lf 15944730714125)) (node (lf 96114251527134608856825886) (lf 1144016568389910586) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1144037465621479582) (lf 828752500785184780) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3408169) (lf 936849888971980842) (lf 3408169) (lf 3408169))) (node (node (lf 123708011454609) (lf 1116978477548617756) (lf 123708011454609) (lf 123708011454609)) (node (lf 14228693186) (lf 9150566961834990714964) (lf 14228693186) (lf 14228693186)) (node (lf 131407143297191) (lf 7010483405318030360596) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342673) (lf 7969930297422576746566) (lf 3342673) (lf 3342673)))) (node (node (node (lf 774698310208405636) (lf 85765396856843) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228243499) (lf 1144014369366392884) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 1103492969715548186) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 7010528444612839030810) (lf 2040053) (lf 2040053))) (node (node (lf 117108525670533) (lf 1035930175722176523) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968320663) (lf 1008906378532159542) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066955) (lf 1103509466550960216) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326211) (lf 7231979450987862016036) (lf 3326211) (lf 3326211))) (node (node (lf 8117288054694580748428) (lf 819740897712701468) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 140200551833775) (lf 954868679890862144) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025212121) (lf 7010528436916257636364) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391797) (lf 882809992917844030) (lf 3391797) (lf 3391797))) (node (node (lf 15235113123) (lf 954857684640104492) (lf 15235113123) (lf 15235113123)) (node (lf 126457663250626) (lf 1144040757645852758) (lf 126457663250626) (lf 126457663250626)) (node (lf 860233) (lf 7674638249566820237332) (lf 860233) (lf 860233)) (lf 3391835)))) (node (node (node (node (lf 1204363) (lf 3506533) (lf 1204363) (lf 1204363)) (node (lf 126456052433063) (lf 9371783753541599313964) (lf 126456052433063) (lf 126456052433063)) (node (lf 12175256455500754599946) (lf 1103473177566429196) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2089199) (lf 6272586621870053474326) (lf 2089199) (lf 2089199))) (node (node (lf 1433759) (lf 981879282806915083) (lf 1433759) (lf 1433759)) (node (lf 4362477585) (lf 119852807815220) (lf 4362477585) (lf 4362477585)) (node (lf 9003002018649834406036) (lf 1103496268921569316) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693419988264484952) (lf 8191093047033168429088) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14564139157) (lf 136347495497735) (lf 14564139157) (lf 14564139157)) (node (lf 103916399648923) (lf 9150593966940080570422) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305051) (lf 7010438364923710062604) (lf 15101305051) (lf 15101305051)) (node (lf 3227925) (lf 7305703377987562766374) (lf 3227925) (lf 3227925))) (node (node (lf 12819095707) (lf 9371765730346996776988) (lf 12819095707) (lf 12819095707)) (node (lf 106115557171361) (lf 116554004594760) (lf 106115557171361) (lf 106115557171361)) (node (lf 1859779) (lf 8560172032700990390284) (lf 1859779) (lf 1859779)) (node (lf 3408193) (lf 972891881070067792) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3506547) (lf 10000375941) (lf 10000375941)) (node (lf 12550774955) (lf 8043735273822407524396) (lf 12550774955) (lf 12550774955)) (node (lf 5436465223) (lf 1103475377126588436) (lf 5436465223) (lf 5436465223)) (node (lf 15638077617) (lf 882806692101259286) (lf 15638077617) (lf 15638077617))) (node (node (lf 1450129) (lf 123151745187847) (lf 1450129) (lf 1450129)) (node (lf 3959840787) (lf 1008926169741606964) (lf 3959840787) (lf 3959840787)) (node (lf 66526426882133) (lf 107764488560708) (lf 66526426882133) (lf 66526426882133)) (node (lf 25502367836) (lf 7969876233336327274528) (lf 25502367836) (lf 25502367836))) (node (node (lf 120409073885339) (lf 126450683002891) (lf 120409073885339) (lf 120409073885339)) (node (lf 12684992669) (lf 1035930175722291258) (lf 12684992669) (lf 12684992669)) (node (lf 105784551419033653416149022) (lf 7969687071156861091852) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473693) (lf 8781505954281794551846) (lf 3473693) (lf 3473693))) (node (node (lf 12953329823) (lf 1008892084880998428) (lf 12953329823) (lf 12953329823)) (node (lf 14161600707) (lf 1117015860944044104) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 7969669061156398088212) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 7969930293024530235454) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1155211) (lf 3473789) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 9150620983040286703660) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 1103489670912180246) (lf 14966972615) (lf 14966972615)) (node (lf 13651140118577370775602) (lf 7231844337501482516506) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1220629) (lf 1035927976698888203) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 9150422830154240180278) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52233044189211) (lf 1103509465208782916) (lf 52233044189211) (lf 52233044189211)) (node (lf 140204243271902) (lf 7453277329477995986980) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10478164982626875818004) (lf 1117019159478976523) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691405471) (lf 9150593969139103825978) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 7969732107153134878732) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 855785096081817648) (lf 3195179) (lf 3195179))) (node (node (lf 2885984291) (lf 9150566931048665137180) (lf 2885984291) (lf 2885984291)) (node (lf 116561454579844) (lf 9371954912317672259668) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076843046387410583718) (lf 7969714097152671875092) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473749) (lf 8560289158177139441734) (lf 3473749) (lf 3473749)))) (node (node (node (lf 385041) (lf 85766739034123) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 102260353220660) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 1103472079396962336) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 8191120065332397817882) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632915856606773254) (lf 954868683447631936) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 954863182332723254) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253867210) (lf 5903624713299868942348) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3547567) (lf 7674728330355460833316) (lf 3547567) (lf 3547567))) (node (node (lf 8117414157133615890572) (lf 954848888547082268) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9371810785588751548574) (lf 9150539929242110165056) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 123710025179297) (lf 8560054939110678544396) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522869) (lf 999903583229689918) (lf 3522869) (lf 3522869))) (node (node (lf 3557138469) (lf 1035922479140732972) (lf 3557138469) (lf 3557138469)) (node (lf 44535120453701) (lf 9371954915616207143002) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040878283) (lf 999900282278887444) (lf 16040878283) (lf 16040878283)) (lf 3539291))))) (node (node (node (node (node (lf 548869) (lf 3375457) (lf 548869) (lf 548869)) (node (lf 11544076450) (lf 819749695953223724) (lf 11544076450) (lf 11544076450)) (node (lf 57730333745223) (lf 9371981940512506298464) (lf 57730333745223) (lf 57730333745223)) (node (lf 15973761194) (lf 7453367392674450538516) (lf 15973761194) (lf 15973761194))) (node (node (lf 647179) (lf 1035913683047514123) (lf 647179) (lf 647179)) (node (lf 11745452199) (lf 1144016568389681204) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 891800695404544032) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 7305766421785276301338) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282224791) (lf 1116998268757737483) (lf 12282224791) (lf 12282224791)) (node (lf 16711622839) (lf 9371900852629469298742) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 828743704692031500) (lf 1810525) (lf 1810525)) (node (lf 3260685) (lf 8191246171619522560036) (lf 3260685) (lf 3260685))) (node (node (lf 6375612447) (lf 1116978477548339228) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 1116998268757917760) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976714764448) (lf 7969786150348663422988) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522871) (lf 972885284000301124) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (node (lf 7046832165) (lf 8265006130714777223212) (lf 7046832165) (lf 7046832165)) (node (lf 5436432397) (lf 882782501033508876) (lf 5436432397) (lf 5436432397)) (node (lf 17114718415) (lf 8560009908611962896406) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731789) (lf 100059182432267) (lf 2214731789) (lf 2214731789)) (node (lf 12953460909) (lf 116554004594740) (lf 12953460909) (lf 12953460909)) (node (lf 52232775721031) (lf 101166210834470) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905775456441) (lf 7674593220167616217120) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 972878685320429716) (lf 139647305891912) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 102816351084699) (lf 864793387868880954) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832803997) (lf 8781325796003048243212) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 909828290939273254) (lf 3293463) (lf 3293463))) (node (node (lf 8191210140627843104918) (lf 9150422815860589019164) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 869298094524989600) (lf 1144030862041055304) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 195720049868868) (lf 8781541968785162420236) (lf 195720049868868) (lf 195720049868868)) (node (lf 3162439) (lf 1044957171689521246) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 981879282807259180) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 1103490770289606676) (lf 7449731147) (lf 7449731147)) (node (lf 15570960560) (lf 7969849206241004863510) (lf 15570960560) (lf 15570960560))) (node (node (lf 1204243) (lf 136347495333899) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 1117015860944044084) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 134705745166440) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089087) (lf 8560181050895361425440) (lf 2089087) (lf 2089087))) (node (node (lf 8043618172539944263818) (lf 1008926172627337306) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356211759) (lf 8486457139288823463994) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025195679) (lf 7010483400919983849484) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244321) (lf 8560181054193896308774) (lf 3244321) (lf 3244321))) (node (node (lf 15100813469) (lf 8043735265026314502172) (lf 15100813469) (lf 15100813469)) (node (lf 1613893) (lf 981901273039814740) (lf 1613893) (lf 1613893)) (node (lf 128108608643239) (lf 7231817312605183361044) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457357) (lf 7969885260326791331908) (lf 3457357) (lf 3457357)))) (node (node (node (lf 3020136461) (lf 3408255) (lf 3020136461) (lf 3020136461)) (node (lf 846773498580074636) (lf 100060390408244) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6510223433) (lf 1103503964563554326) (lf 6510223433) (lf 6510223433)) (node (lf 2023651) (lf 7010501423015074758682) (lf 2023651) (lf 2023651))) (node (node (lf 10182981059645083369476) (lf 102259413696519) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015777091735) (lf 8265006136212335362102) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357961242) (lf 1103503967784779846) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3187075) (lf 882806693040783396) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397517) (lf 774704902646890524) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200686117039) (lf 954868679756546112) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332689952801) (lf 7231871351402665394188) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391789) (lf 1044936280431722544) (lf 3391789) (lf 3391789))) (node (node (lf 11476967587) (lf 9150620974244193681436) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 1035947767908483158) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274569) (lf 8560027921910960783380) (lf 7047274569) (lf 7047274569)) (lf 3424599)))) (node (node (node (node (lf 286739) (lf 3490145) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 9371765739143089799212) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 134703328747588) (lf 57730333810761) (lf 57730333810761)) (node (lf 1957999) (lf 7969885233938512265236) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 819749693805658123) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 981890277923356724) (lf 16040452263) (lf 16040452263)) (node (lf 12544200349672429731860) (lf 1071944680499691552) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 17114800375) (lf 7969885237237047148570) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563942551) (lf 9328836680) (lf 14563942551) (lf 14563942551)) (node (lf 34638576050203) (lf 1116992771199778870) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869853) (lf 7453151215494289850380) (lf 6241869853) (lf 6241869853)) (node (lf 3211535) (lf 8191291207615796346916) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 819740898920677404) (lf 4228112407) (lf 4228112407)) (node (lf 175926222913568) (lf 9150566950839874437184) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 936849886958714892) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 936857586492899398) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483134469) (lf 3309935) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 94563771940908) (lf 1400875) (lf 1400875)) (node (lf 1495245659191197764) (lf 1103500665357533196) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 17114718415) (lf 7674584207470803320854) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436088337) (lf 4832264203) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 1117009263874179124) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 1103512761730449446) (lf 47834326425623) (lf 47834326425623)) (node (lf 1121531563521933496) (lf 855785095008075808) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85232590831888008332066826) (lf 1008922874092453972) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 846779546229620890) (lf 8265006138411358617658) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825498701915) (lf 6272586616372495335436) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 1044936279760633894) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293649) (lf 864776896133988380) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033746499) (lf 136347495612488) (lf 5033746499) (lf 5033746499)) (node (lf 195720049623076) (lf 7969930265536739541004) (lf 195720049623076) (lf 195720049623076)) (node (lf 3293511) (lf 7969876249829001691198) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1187973) (lf 3539321) (lf 1187973) (lf 1187973)) (node (lf 11068262641749675245580) (lf 1144008871808516140) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448523) (lf 1103503964429336596) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 7674737329858134196246) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 837769590141796363) (lf 1812127763) (lf 1812127763)) (node (lf 169328347856916) (lf 1144050653250650164) (lf 169328347856916) (lf 169328347856916)) (node (lf 12691900403601495457864) (lf 1103490773510832196) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 14093884496544902398014) (lf 7231871364596804927524) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 18143888236565) (lf 1144034160575987723) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956063) (lf 1008908577555529786) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202699612319) (lf 7969714092754625363980) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227943) (lf 8781650069469870669862) (lf 3227943) (lf 3227943))) (node (node (lf 12953329809) (lf 981870486714236956) (lf 12953329809) (lf 12953329809)) (node (lf 598085) (lf 1144030862041071700) (lf 598085) (lf 598085)) (node (lf 128108608413863) (lf 6051252713483388846100) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211601) (lf 8560226106682844512324) (lf 3211601) (lf 3211601)))) (node (node (node (lf 95118293049477) (lf 3539327) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 1008906378532012084) (lf 4228259887) (lf 4228259887)) (node (lf 123159329751184) (lf 765696607303057434) (lf 123159329751184) (lf 123159329751184)) (node (lf 1859763) (lf 828753601236353050) (lf 1859763) (lf 1859763))) (node (node (lf 10537312389) (lf 102260353220619) (lf 10537312389) (lf 10537312389)) (node (lf 105015642742935) (lf 954863182198407222) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610379350219) (lf 1103500669920936016) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260675) (lf 999900283352629284) (lf 3260675) (lf 3260675))) (node (node (lf 103914654638221) (lf 8486276978811053899804) (lf 103914654638221) (lf 103914654638221)) (node (lf 140200551866551) (lf 1035933474257174592) (lf 140200551866551) (lf 140200551866551)) (node (lf 12986944728738600452128) (lf 8191102043237306908684) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522861) (lf 7969885249331675054128) (lf 3522861) (lf 3522861))) (node (node (lf 12013854883) (lf 837764092583641132) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 1117015860944044118) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7047274569) (lf 7305658332095684329492) (lf 7047274569) (lf 7047274569)) (lf 3277145)))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (node (lf 100067236438178) (lf 8043618180232095678508) (lf 100067236438178) (lf 100067236438178)) (node (lf 12101532535098593321030) (lf 1103466580496564236) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1648386740299874350) (lf 8560226080294565445652) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1302667) (lf 954857684640038923) (lf 1302667) (lf 1302667)) (node (lf 4362477615) (lf 1144019866924613684) (lf 4362477615) (lf 4362477615)) (node (lf 121510599237781) (lf 101166076616740) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114783927) (lf 7305649331493499338784) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416458901) (lf 123154631229512) (lf 12416458901) (lf 12416458901)) (node (lf 11585104749883086422042) (lf 9150566945342316298294) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 761941) (lf 8559955859918876213260) (lf 761941) (lf 761941)) (node (lf 3326223) (lf 828755801064947750) (lf 3326223) (lf 3326223))) (node (node (lf 12819112095) (lf 8264961085922410414108) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389105) (lf 9150620994035402981440) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892579) (lf 8191210129628363997196) (lf 1892579) (lf 1892579)) (node (lf 3326271) (lf 1071965575314260038) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1220741) (lf 3391859) (lf 1220741) (lf 1220741)) (node (lf 102816082665643) (lf 1116987273641525292) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495245659191148556) (lf 1103469879568367636) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 16040927441) (lf 7305703369191469744150) (lf 16040927441) (lf 16040927441))) (node (node (lf 11879456909) (lf 5771788299) (lf 11879456909) (lf 11879456909)) (node (lf 3557187603) (lf 126450683002932) (lf 3557187603) (lf 3557187603)) (node (lf 1777753) (lf 972870986255499306) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 1044936279357980704) (lf 1007707) (lf 1007707))) (node (node (lf 120407194837147) (lf 119852807929867) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107357) (lf 102260353335354) (lf 12685107357) (lf 12685107357)) (node (lf 69825364451407) (lf 7305604284502109274124) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375389) (lf 7674701309857208188966) (lf 3375389) (lf 3375389))) (node (node (lf 10805829789) (lf 954848888547246108) (lf 10805829789) (lf 10805829789)) (node (lf 14161584323) (lf 1117012562409111624) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 5682272796012252938260) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424585) (lf 8191246185913173721150) (lf 3424585) (lf 3424585)))) (node (node (node (lf 221195) (lf 3391869) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 8486511174787770613804) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1103472078725873686) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 6272613645666841002010) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 100061329932299) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 8043618185729653817398) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950553) (lf 1103500669115629636) (lf 16711950553) (lf 16711950553)) (node (lf 140204310388927) (lf 828759099465662500) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143888187405) (lf 1117015860944044043) (lf 18143888187405) (lf 18143888187405)) (node (lf 96114251522628260181950494) (lf 8486484160886587736122) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9371954918371161129118) (lf 7010501415318493364236) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3457321) (lf 999900283755282474) (lf 3457321) (lf 3457321))) (node (node (lf 8265006124671624773776) (lf 1144000075715493916) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 116561454579844) (lf 9371927890719907987540) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076870068535266394310) (lf 7231844334202947633172) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375445) (lf 8560226107782356140102) (lf 3375445) (lf 3375445)))) (node (node (node (lf 774704907278172292) (lf 819740897712504843) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449468971) (lf 864793387331960884) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 909811795379175450) (lf 6107619411) (lf 6107619411)) (node (lf 2007253) (lf 7305676349792728727578) (lf 2007253) (lf 2007253))) (node (node (lf 954848892909928580) (lf 1116994970222805003) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 1035927976699035702) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 1071975466825269336) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 7969849213937586257956) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939732) (lf 837755296490618908) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 140200551833759) (lf 8043735284817523802176) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025212113) (lf 7305676342096147333132) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424565) (lf 891817192172601406) (lf 3424565) (lf 3424565))) (node (node (lf 8338730055520019054755) (lf 94563771777068) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15436669122) (lf 1144050653250650198) (lf 15436669122) (lf 15436669122)) (node (lf 8121032777) (lf 855785094202769428) (lf 8121032777) (lf 8121032777)) (lf 3440987)))) (node (node (node (node (lf 1335435) (lf 3539301) (lf 1335435) (lf 1335435)) (node (lf 1035927981531652258) (lf 864785691287486508) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14698537163) (lf 747674512212148236) (lf 14698537163) (lf 14698537163)) (node (lf 1958095) (lf 7010456384819777716246) (lf 1958095) (lf 1958095))) (node (node (lf 1695903) (lf 1008900880973791243) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681342992) (lf 123151745351732) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9002984002601856041108) (lf 1103500666968145956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 206716307161192) (lf 8560027928508030550048) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1515681) (lf 136347495497739) (lf 1515681) (lf 1515681)) (node (lf 103916399583387) (lf 9371954895824997842998) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853205) (lf 7453160222693544607756) (lf 14832853205) (lf 14832853205)) (node (lf 3162391) (lf 7969786164642314584102) (lf 3162391) (lf 3162391))) (node (node (lf 14966579355) (lf 7084387479601361141788) (lf 14966579355) (lf 14966579355)) (node (lf 869299194305118384) (lf 981901273039798344) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1859747) (lf 7453376395475658784780) (lf 1859747) (lf 1859747)) (node (lf 3440961) (lf 999913478834339920) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 3539315) (lf 11074117765) (lf 11074117765)) (node (lf 12550791339) (lf 8265096202707324796972) (lf 12550791339) (lf 12550791339)) (node (lf 6376005711) (lf 134702523645972) (lf 6376005711) (lf 6376005711)) (node (lf 15973810384) (lf 936849887629803542) (lf 15973810384) (lf 15973810384))) (node (node (lf 1712273) (lf 123151745187851) (lf 1712273) (lf 1712273)) (node (lf 12550856883) (lf 1035947767908483124) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348809) (lf 134703463465030) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007261) (lf 8191237162221244547104) (lf 2007261) (lf 2007261))) (node (node (lf 120409073901723) (lf 126453166162006) (lf 120409073901723) (lf 120409073901723)) (node (lf 864795044787617948) (lf 1116994970222919738) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 105785658228184424395685918) (lf 8191048000041778364428) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3490077) (lf 7305793449980110340134) (lf 3490077) (lf 3490077))) (node (node (lf 15100813471) (lf 1035913683047874588) (lf 15100813471) (lf 15100813471)) (node (lf 15235342531) (lf 1144037459110920264) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798918) (lf 6051225691885624573972) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244363) (lf 8191327250706466537534) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1269899) (lf 3506557) (lf 1269899) (lf 1269899)) (node (lf 846773498580123812) (lf 9371981911925203976236) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040714439) (lf 882787998591647766) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 7305631313796454940698) (lf 2023669) (lf 2023669))) (node (node (lf 46732801187861) (lf 1035927979182309430) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503480342) (lf 864791188845625398) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 51133398278171) (lf 1103512763743715396) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204243271870) (lf 7674638258362913259556) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10478164982626875817996) (lf 1117019160754192486) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 140200686117051) (lf 9371954898024021098554) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690051161) (lf 8560027917512914272268) (lf 53332690051161) (lf 53332690051161)) (node (lf 3260715) (lf 882806693846089776) (lf 3260715) (lf 3260715))) (node (node (lf 6644080675) (lf 9371927859933582409756) (lf 6644080675) (lf 6644080675)) (node (lf 14228693124) (lf 9150621005030519259220) (lf 14228693124) (lf 14228693124)) (node (lf 9076870068535266164902) (lf 828752501322055700) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490133) (lf 8781650087062056714310) (lf 3490133) (lf 3490133)))) (node (node (node (lf 647185) (lf 954848888546885643) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 981886979388424244) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 747685507328426016) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 8781415875692177211418) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777031044682629126) (lf 105558888153099) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651826838) (lf 8043735279319965663286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999920078253867162) (lf 6051198665889813790732) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3383707) (lf 7969876235535350530084) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 85767678754844) (lf 1302559) (lf 1302559)) (node (lf 9371810785588751483038) (lf 9371900858127027437632) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123710025113761) (lf 8781415867995595816972) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359031) (lf 1044939579503476798) (lf 3359031) (lf 3359031))) (node (node (lf 368677) (lf 1116987273641361452) (lf 368677) (lf 368677)) (node (lf 48933166964805) (lf 9150621008329054142554) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040878251) (lf 1044936278552674324) (lf 16040878251) (lf 16040878251)) (lf 3211615))))) (node (node (node (node (node (lf 155659) (lf 3408225) (lf 155659) (lf 155659)) (node (lf 11074289796) (lf 8043600165833586163756) (lf 11074289796) (lf 11074289796)) (node (lf 48933703852101) (lf 9372063005305799114848) (lf 48933703852101) (lf 48933703852101)) (node (lf 15973564586) (lf 7674728321559367811092) (lf 15973564586) (lf 15973564586))) (node (node (lf 647199) (lf 1116978477548142603) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 105557948629044) (lf 12819226795) (lf 12819226795)) (node (lf 46734814781461) (lf 1103500666699710496) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798679) (lf 7453340374375221149722) (lf 7986798679) (lf 7986798679))) (node (node (lf 100066162565266) (lf 1144019866924613643) (lf 100066162565266) (lf 100066162565266)) (node (lf 16711688377) (lf 981884780365398070) (lf 16711688377) (lf 16711688377)) (node (lf 6510321755) (lf 7010429357724455305228) (lf 6510321755) (lf 6510321755)) (node (lf 3293453) (lf 8560181053094384680996) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 1144000075715215388) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 1144019866924793920) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976714698912) (lf 855785093665898508) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359035) (lf 999906881764573252) (lf 3359035) (lf 3359035)))) (node (node (node (lf 873787397950750852) (lf 3539303) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1333122667527847972) (lf 8486367059599694495788) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 5033730061) (lf 1103490769752735756) (lf 5033730061) (lf 5033730061)) (node (lf 17114718383) (lf 828752501456273430) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473613) (lf 102258474123275) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 981901273039798324) (lf 11879686289) (lf 11879686289)) (node (lf 52232775720983) (lf 882796794684669990) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905775325369) (lf 7969741125347505913888) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1269787) (lf 116554004594699) (lf 1269787) (lf 1269787)) (node (lf 855787295844221098) (lf 7822284280641524072506) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1008927827197329564) (lf 5903651734897633214476) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326231) (lf 936849888703545382) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 9371783744745506291740) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 119852807929928) (lf 1597507) (lf 1597507)) (node (lf 195720049868836) (lf 8191264172823892541452) (lf 195720049868836) (lf 195720049868836)) (node (lf 3211591) (lf 1071984267011932264) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 1008900880974135340) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 1103496267847827476) (lf 6375989319) (lf 6375989319)) (node (lf 1007735) (lf 8191210135125922136086) (lf 1007735) (lf 1007735))) (node (node (lf 1543675923) (lf 136348770959412) (lf 1543675923) (lf 1543675923)) (node (lf 837769598262853778) (lf 1144037459110920244) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426865737) (lf 1103489673596534846) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826438225983) (lf 7969930276531855818784) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 8043618171440365453450) (lf 1035947767908483083) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356211743) (lf 9150539925943575281722) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202833862863) (lf 7231844329804901122060) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277089) (lf 8191327237512327004198) (lf 3277089) (lf 3277089))) (node (node (lf 106113677893777) (lf 8265096193911231774748) (lf 106113677893777) (lf 106113677893777)) (node (lf 4899512387) (lf 1008922871206690900) (lf 4899512387) (lf 4899512387)) (node (lf 131407277777095) (lf 7305604288900155785236) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490125) (lf 8560181070686570725444) (lf 3490125) (lf 3490125)))) (node (node (node (lf 80999653353768227677749252) (lf 3441023) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 954863182198259764) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502259728) (lf 1103509462121775126) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023635) (lf 7231862351899992031258) (lf 2023635) (lf 2023635))) (node (node (lf 10537312403) (lf 102259413696523) (lf 10537312403) (lf 10537312403)) (node (lf 101717107859607) (lf 8486367065097252634678) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 1103509465343000646) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195139) (lf 891813892295540772) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186389) (lf 7822194192156302082076) (lf 103914386186389) (lf 103914386186389)) (node (lf 140200686117023) (lf 105558888218688) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332287299617) (lf 7453232280287582666764) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440941) (lf 7231979457584931782704) (lf 3440941) (lf 3440941))) (node (node (lf 12013838499) (lf 9371981903129110954012) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 1117012562409111638) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 860263) (lf 828753600833699860) (lf 860263) (lf 860263)) (lf 3490135)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 3691372583) (lf 837764093523214380) (lf 3691372583) (lf 3691372583)) (node (lf 99135754527527676485877828) (lf 134704670924888) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 69826438291535) (lf 7674755343157132083220) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302673) (lf 837764092583575563) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 1008911876090232884) (lf 16040583343) (lf 16040583343)) (node (lf 12544200348022960848916) (lf 1103475378200330276) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712130791) (lf 828752502127362080) (lf 16712130791) (lf 16712130791))) (node (node (lf 1515671) (lf 119852807815179) (lf 1515671) (lf 1515671)) (node (lf 11585104751532957909034) (lf 1144014369366655030) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321749) (lf 7674512144379207122956) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 8191327236412815376420) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 7822239228152575868956) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421881) (lf 8486511185782886891584) (lf 106115691421881) (lf 106115691421881)) (node (lf 843875) (lf 1044936278015803404) (lf 843875) (lf 843875)) (node (lf 3506491) (lf 972886383511928902) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (node (lf 32438747504683) (lf 981879282807144492) (lf 32438747504683) (lf 32438747504683)) (node (lf 12249052440094292082700) (lf 1103509461450686476) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 17114718383) (lf 7969732112650693017622) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436219409) (lf 9328721972) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 1144030862041055284) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 134702523826218) (lf 52232641372183) (lf 52232641372183)) (node (lf 1121531563521802424) (lf 882806692772347936) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 85232590957988797898440714) (lf 1035944469373550603) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 855786745484361882) (lf 8486367067296275890234) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701911) (lf 828747003226963980) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277083) (lf 1071957877524906022) (lf 3277083) (lf 3277083))) (node (node (lf 10625612834976808796176) (lf 8486367050803601473564) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6644392003) (lf 139646433149000) (lf 6644392003) (lf 6644392003)) (node (lf 1892455) (lf 8560262104693537964044) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 8560172060188781084734) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1179780) (lf 3187075) (lf 1179780) (lf 1179780)) (node (lf 1351106279510458404) (lf 8486484153190006341676) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448519) (lf 1103509461987557396) (lf 14027448519) (lf 14027448519)) (node (lf 1007715) (lf 7969885235038023893014) (lf 1007715) (lf 1007715))) (node (node (lf 10403094675) (lf 864791188308672523) (lf 10403094675) (lf 10403094675)) (node (lf 1387137825643986964) (lf 837769591081353270) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136904298930389) (lf 891820486613844036) (lf 136904298930389) (lf 136904298930389)) (node (lf 14093884496544365527102) (lf 7674593222366639472676) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 18143888236557) (lf 1035951066443415563) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705591) (lf 1035930175722405946) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144037465621479630) (lf 8191075021639542636556) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3260711) (lf 828759099868315690) (lf 3260711) (lf 3260711))) (node (node (lf 15100813457) (lf 1008892084881113116) (lf 15100813457) (lf 15100813457)) (node (lf 5704851525) (lf 8265123246295321624660) (lf 5704851525) (lf 5704851525)) (node (lf 131407143526567) (lf 6125039689778361270292) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244369) (lf 8191327254005001420868) (lf 3244369) (lf 3244369)))) (node (node (node (lf 6346382602072256233604) (lf 774704900767711243) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 1035927976698888244) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 134702523695130) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 7010510430214329516058) (lf 1728691) (lf 1728691))) (node (node (lf 14295474325) (lf 981886979388424203) (lf 14295474325) (lf 14295474325)) (node (lf 135802505322663) (lf 100061330079798) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610379350171) (lf 1103509466014089296) (lf 122610379350171) (lf 122610379350171)) (node (lf 3285391) (lf 1044936279626416164) (lf 3285391) (lf 3285391))) (node (node (lf 121506840682637) (lf 9150359765465805717532) (lf 121506840682637) (lf 121506840682637)) (node (lf 140200551866543) (lf 1116998268757803072) (lf 140200551866543) (lf 140200551866543)) (node (lf 12986944728738332016672) (lf 8560036924712169029644) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3309873) (lf 8560181059691454447664) (lf 3309873) (lf 3309873))) (node (node (lf 15235080355) (lf 864785690750517292) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 1144037459110920278) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032777) (lf 7969741118750436147220) (lf 8121032777) (lf 8121032777)) (lf 3342681)))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 1335429) (lf 1335429)) (node (lf 126455515504802) (lf 8486340038001930223660) (lf 126455515504802) (lf 126455515504802)) (node (lf 12101532535098593321028) (lf 1103472078054785036) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 13503584176538181550126) (lf 8560262109091584475156) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433739) (lf 94563771711499) (lf 1433739) (lf 1433739)) (node (lf 4362477613) (lf 116553870278708) (lf 4362477613) (lf 4362477613)) (node (lf 121510330671253) (lf 1103489671851704356) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 7674584212968361459744) (lf 16577781943) (lf 16577781943))) (node (node (lf 1515669) (lf 126450682888199) (lf 1515669) (lf 1515669)) (node (lf 105016045559979) (lf 9371927874227233570870) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241820701) (lf 8781316788803793485836) (lf 6241820701) (lf 6241820701)) (node (lf 3178773) (lf 828759099599880230) (lf 3178773) (lf 3178773))) (node (node (lf 14966595743) (lf 8486322014807327686684) (lf 14966595743) (lf 14966595743)) (node (lf 106115691323553) (lf 9371981922920320254016) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007363) (lf 7969876222341210996748) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 936859785516154954) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1351813) (lf 3424627) (lf 1351813) (lf 1351813)) (node (lf 11745468587) (lf 1144008871808401452) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 1103472078591655956) (lf 1695823) (lf 1695823)) (node (lf 16040927409) (lf 7969786155846221561878) (lf 16040927409) (lf 16040927409))) (node (node (lf 14026940557) (lf 9328836660) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 136347495612468) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 134702926594110) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007675) (lf 7674701306558673305632) (lf 1007675) (lf 1007675))) (node (node (lf 102814874558611) (lf 119856096297046) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559213) (lf 981886979388538938) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451359) (lf 7453178237092054122508) (lf 69825364451359) (lf 69825364451359)) (node (lf 3391773) (lf 7969849215037097885734) (lf 3391773) (lf 3391773))) (node (node (lf 106113677910173) (lf 85767678918684) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235326147) (lf 1144034160575987784) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 5903633724897170210836) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457353) (lf 8560181067388035842110) (lf 3457353) (lf 3457353)))) (node (node (node (lf 352267) (lf 3416479) (lf 352267) (lf 352267)) (node (lf 103915728511147) (lf 9150593961442522431532) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966972619) (lf 1103473178237517846) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 828750302701420570) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 981884780365135883) (lf 14161240211) (lf 14161240211)) (node (lf 11437260579116744491030) (lf 8264979114614571089974) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136354476007636) (lf 972885279906660420) (lf 136354476007636) (lf 136354476007636)) (node (lf 140204310257855) (lf 7231916400593078714404) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 51129505521685) (lf 1144037459110920203) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691405495) (lf 9150566947541339553850) (lf 106115691405495) (lf 106115691405495)) (node (lf 1144037465621381278) (lf 7231862344203410636812) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3522857) (lf 1044936280029069354) (lf 3522857) (lf 3522857))) (node (node (lf 1335331) (lf 8265123215508996046876) (lf 1335331) (lf 1335331)) (node (lf 13222035588) (lf 8486511196778003169364) (lf 13222035588) (lf 13222035588)) (node (lf 9076870068535266394278) (lf 7305631310497920057364) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391829) (lf 8191327255104513048646) (lf 3391829) (lf 3391829)))) (node (node (node (lf 139275) (lf 837755296490422283) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 102259413696564) (lf 4228243495) (lf 4228243495)) (node (lf 5839151123) (lf 1103500666297057306) (lf 5839151123) (lf 5839151123)) (node (lf 2023543) (lf 7453250302382673575962) (lf 2023543) (lf 2023543))) (node (node (lf 47832446984211) (lf 1144016568389681163) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651925158) (lf 1116992771199664182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 5534689831825006821388) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 8560145024297365651492) (lf 3449251) (lf 3449251))) (node (node (lf 8117414157133615939724) (lf 864776894657495068) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7084410014100092207262) (lf 8265096213702441074752) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025212065) (lf 7453250294686092181516) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473717) (lf 936853188446388286) (lf 3473717) (lf 3473717))) (node (node (lf 1351717) (lf 981879282806980652) (lf 1351717) (lf 1351717)) (node (lf 15436726471) (lf 8486511200076538052698) (lf 15436726471) (lf 15436726471)) (node (lf 16712016103) (lf 882806691967041556) (lf 16712016103) (lf 16712016103)) (lf 3473755)))) (node (node (node (node (lf 1597579) (lf 3359079) (lf 1597579) (lf 1597579)) (node (lf 3288653861) (lf 7822284272944942678060) (lf 3288653861) (lf 3288653861)) (node (lf 14698504387) (lf 1103475376589717516) (lf 14698504387) (lf 14698504387)) (node (lf 1958063) (lf 7010483406417541988374) (lf 1958063) (lf 1958063))) (node (node (lf 1695919) (lf 1035922479140667403) (lf 1695919) (lf 1695919)) (node (lf 11879702701) (lf 126450682888244) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 972867687720615972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716307161176) (lf 828753601639006240) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1777825) (lf 136348770959432) (lf 1777825) (lf 1777825)) (node (lf 105015911276715) (lf 9150620988537844842550) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853149) (lf 7674521151578461880332) (lf 14832853149) (lf 14832853149)) (node (lf 3211543) (lf 855785095410728998) (lf 3211543) (lf 3211543))) (node (node (lf 12819095703) (lf 837755297430192156) (lf 12819095703) (lf 12819095703)) (node (lf 869299194305118368) (lf 1008922871206674504) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047241797) (lf 7969885229540465754124) (lf 7047241797) (lf 7047241797)) (node (lf 3506497) (lf 1044949475108126800) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 12550758563) (lf 8486457131592242069548) (lf 12550758563) (lf 12550758563)) (node (lf 7449747535) (lf 1103486372243030036) (lf 7449747535) (lf 7449747535)) (node (lf 15973810352) (lf 999900282413105174) (lf 15973810352) (lf 15973810352))) (node (node (lf 11879587985) (lf 123154631229492) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 1117012562409111604) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 134704134553680) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007229) (lf 8560172043696106668064) (lf 2007229) (lf 2007229))) (node (node (lf 120409073868947) (lf 136347495612427) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 1144016568389795898) (lf 1564735) (lf 1564735)) (node (lf 105785658223678075989245982) (lf 8781343810401557757964) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522845) (lf 8560172046994641551398) (lf 3522845) (lf 3522845))) (node (node (lf 123708011454623) (lf 1116978477548503068) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161633475) (lf 1117019159478976584) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 6125012668180596998164) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342667) (lf 8560262132181328658494) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1400971) (lf 3539325) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 9372062976718496792620) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 1103490770423824406) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 7453205266386399789082) (lf 2007267) (lf 2007267))) (node (node (lf 46732801122309) (lf 1116992771199516683) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015777091763) (lf 7822284278442500816950) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909905947) (lf 1103496271203270726) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204243140798) (lf 7969786163542802956324) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10478164980977407000588) (lf 1144040757645852683) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691372719) (lf 9150620990736868098106) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690051105) (lf 6272640659568023879692) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309867) (lf 891813893100847152) (lf 3309867) (lf 3309867))) (node (node (lf 2886000675) (lf 8486511165991677591580) (lf 2886000675) (lf 2886000675)) (node (lf 43435608825923) (lf 9371981933915436531796) (lf 43435608825923) (lf 43435608825923)) (node (lf 9076870067985174806694) (lf 7010501419716539875348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539285) (lf 8191327260602071187536) (lf 3539285) (lf 3539285)))) (node (node (node (lf 90119) (lf 85767678558219) (lf 90119) (lf 90119)) (node (lf 11879702695) (lf 1008908577555300404) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 134702523744288) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 882806692369694746) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777044239291965446) (lf 981890277923356683) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653868811560468630) (lf 8265096208204882935862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999920078253801626) (lf 6124985642184786214924) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178765) (lf 8560172045895129923620) (lf 3178765) (lf 3178765))) (node (node (lf 2214846491) (lf 981870486713958428) (lf 2214846491) (lf 2214846491)) (node (lf 9371810785588483047582) (lf 981890277923536960) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123709890961617) (lf 828759097855049740) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408183) (lf 891820490707484740) (lf 3408183) (lf 3408183))) (node (node (lf 434213) (lf 1144008871808237612) (lf 434213) (lf 434213)) (node (lf 57729259987013) (lf 9371981937213971415130) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040681643) (lf 1071957876316946452) (lf 16040681643) (lf 16040681643)) (lf 3277151))))))
set_option maxRecDepth 524288 in
private def p39560 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c43b44173866e09720b8c1730d8205c288ec0330162013a86cc18921b2442c0d750d98312012416a911c8f7f0ccc195475d8c361b82397c75d0e5d1e4e40087928e531e5c3df470b909e1ca2372c0ab00b243642b386e50e15456606380faa2af01740ce9148a2ab033c013515383fe402a8a8c02507b5453e0f182068207040c06c514d811e024c2ac471188a21902045c7110115436621c90d8a297030c22780a0a293030c4cec451014126264c483491339451e0e183a4a28b0e140d7514380ae436a8a0c72b0f4d44fe88581b2a27b0eb420d513b818644e23ddc7a710a21eea89cc05f04fa028289bc2a701411bc604586f101f944d613f80a0a26711442ac513188be1562897c0b704c91c5638a808aa25b0d040d750218aca4082895c70b011520d642b88350cb544a615283a0a24f159423351258e421cb285dc011011642ec373475f90021d7a3d7c7970f5d448e0f282028e1b1c3404550bd861a022c85e812aa043022c23390210e154486141863ca23f02d415550c183c6430288ec0cd01f508c61868230a237141c23a852b09c944660cd911785020df288ad0f7044e1d544245113852e0e32888c343070d443e0c7818d21320c44886c8650f13215c3c4510b8e421d123aec82b0eb944260cd828b06f9441e25a85848e0f1d7c4008706a20b02d412d82aaa20721143ce510184fe085287fc69d21fb1aec421885710a943ee3bb875590621d5237cc6f90fb943e6822856aa1ef19e434e50f590ca1fce42b87f2a1e718342eb50f18cfe1a7416c8223070d4216306863e8f0f42143c34845908e2112389c71301151f5e42b87d6a1df0ac416650ed870e422e84587868d9b1a0c29786cca1d70ac416550e983360e02873c5e32015439615b834f0621218643188612131438e22980a0a1c3117c2aa50df816201ba86bc2b121ad1d3e02487110e9e022c30782128eb708cc04590bb0eb51d664278758a1bb077c2dd82128e9b20fc3a650db808e022c3788100a1b302bc04550d7859607bc18850d590c61e1a869c2cb21a3425c34e407380b601ca380c8510e01403e32d86bb201e20ca867c6fd0d991d4632d875110254336428875aa197072c1d2406f80b600cc03746f58f5e022c37a87148e1f1c3c04547a9907e1ea2864c3ad095e0fba863c037009d431603090c3889a02823b7c6f101151bbe377808a8e4320fc39046f18e4220fc38746ef8dde1c4214ec08b0e260a74378876e8e3b213c38e46e9808e1ba2860c28b05c60852391c82b0e5d1bbe377872301f501c602d8070a17f061c07d472b90a21caa3d2c84f0f4942f639590bb90a21c3285cc39706f91b9637290b78e8206c20a2c05d02891bae04782aa8dd30334045870b0e1a1c3c37286e90dd61d043958721036204b429580fca16b1c8c415874ea1671d0c38cc8510e311d46431883284171bc43a84205840a005c105414980ba03440a450b1811e02441c050af8cfa2932856c3b107e942ae00c8025040542a601c901ca14f1b2c37ec8610dfa214e42986baa14b01740a450018cf240021bdc45b0b050de61bd809b06f141c604e837c8f0b188436e46fb8df61e120f7d0710f0d07b60f681ef0ce1428e34690a189a6427e33983070d5d1be637c884aa13b1444836509b8cea1b0a84cc67920e9425e421877390ae1dca37bc8450dee1e741c3509585220e1a849c0c103a9424634383e50961423e0d1837d013e155a83dc6bb0ada41ec42a508d8d2219cc18186aea0bb19cc82e508b8dfa1e62844c7d90919421e34286cca10b1bf43cc8388a1070e2416d90818f321df6431877ca0ff15a483ec7d720f7215c403507983560e2283bc1c101de05d283ac6b30d991dd63ba83890dee1e72839c86120e3218c3b8506f859a40c635d90310ee941b62328568a0d70abc834c21105b120de41b865aa0cf1ce43ecc8470fb11fc63f888630e69419634686dca0c71fe4407878ea0c31f5482fc8630fe141762fb86aaa0b702fc15550598396162a82bc4e50cb61fd44238836a0ab12c43ea87e190c61f82829c8470ee941461d0904f85520a84050504d86721b0a825c2870481412634d90478ad2411642288471011410e342834905b1410625c903f88e2122a81ecd9704963daa0f3c1e703ca0cb281dc35d0651407e1dc901ea0730ccc1964005811e024c2a84003866e1b0a000c0050006000421d840109520f9c07e90378f56172e41587228b87170c2e58670a06b16b4819c6bb102e40c64238858a05f079c0f48670a05b11541f8502b8d1a153a814c45f0141409e0cb85508d6319cc35850258ce61a3435750238176013a810c84f0f95407e03084550841406e2ba86c28aa701841d9901a8a9f154c04e854ea03b02f402743f3889e0fca80dc44d0841406622783f0a02f1aec1c3885510ae1e6a80ac33b0d85404e27190118d761fc4807c86310a540360f58240a0171a742d390099086205642b8814a00f093c802c6bb0ed220c442d50038a0e1392800c69d0d963ffe4208ffd90c621827fdc6670cc20c1426a86ae9ff3035c0a14ff78cfe1a7a7fac47b08fa009a7f9c6b7056e0d041874ff183d60a1410e4fef8a0e1ad4295847509c53fb625e84651fc93fae7f584bf09822daa7f5cb6709922e027f4cfe915de13245844fe9897e13045794fe78422089a7f2c3e5081d) (q (ReplayFast.packedGroup 6 0x46c0ba522f8e721cfc422922d8d76191c34f520580a6015c90283330e76227c460922b8ed248a60fd8250a44f1adc02a80571182489642982b121aa0c528fbd0fd0d3545f690d917d110a1ad402a805923ee1b0c33a8853125e417c8f851f78d6a015402c91f7202213a28fbc05500ae196442986bb21aa1cfc18a920311e60cc4481517d8d6a486c8fb805500b240448f884e7125e14a433a86df0d860cfc8be921ca4471b0c910c33511e5487e11d8326a43b015402b8335062623ca90dc05500b2014c90e88850a4a147c497894723e21fdc3e2921aa43b485448192030e761f1402c8053243710c42328918a42b47dc90a88f324330d749085217854a190290ac6b723ee015402b917d0626484e19f92118c361b72907c8f3241b2304905c2b10629482687e869ea40f1b5c194520380aa014c90051f792761a344ad84bf0d2a236c32e805500b2014c02b91f712063fdc42187370f121fcc7f98fef11e6251c90286c30a0a147c9015205866a48142898884a40b0154029833524072214900c1ab02b947de49d868d12b612fc34a86770cba19a402a91f7128e47fe88d91f50fe947de46d893b23ee23cc198903b0d8604ec282851d110a24bc238869f10861f5c24691fd81ba23028fdc3d1091547de02a8057056e47dc18a51f9834e0e7a8fbc78b23eb211434f51f388a211ac05051f188e613a2874c287064643a28f7c05b016602828f6c015040547ae2df88251065465e0d7919700cd47a601f807086ab0c341aa51e78082081a8f2c197018226728f1c047095e213c81b8100a3c300ac02380a523be20fc38e86fea3bf055403351dd8b2a180a8edc52302f547666d585bb1b39475e28d814323ab005403851d389ea3fe28e8c5b30c25473e03391970361473605d91cb8072013a0b1c0cf0322058c0a0470784e2077c38351c98282051406b84faa38f00fc039515d8b3a45728e2c4d90aa1470e2288556a383149436151bf8d2a1b6a1dec3bd077619c285ec05704e642f28ded0b501f546ee051804ea37311cc27151b7a0620b3a8dac3990d8546ce8408386a36300ec03951af8c5a1b6a85bc71d216d46b630d8606a3430df41bf8335234146ae283883aa353163c2d551a7813e11b28d2c1a306ed468e1bf91a1857a0cb28cfc33b04c50d6e1ad80a0a33b0a040d19148a053068c814519b87520f9a8ccc61d0141465e380874287b30ed41ec51958a2a1aea8c9c45b07f140a61479028a323116c1fb40e180ce038438d8702a31f02f4236518d88b60fc28c5c2b1061d462641e91878f8a10ca6d4cd9d0b6e36a28c2c2cb0ee61e6c1c351838ace06c28c0c0fd0b961bb28bfc44f08d945f686a8852a2f708248bcc02507ad45de33986c2a2eb12bc08051738f4642da8b8c48901c5449607e91250259459e8b38376a2df0c2c1bb516d807a01c28b5d02f041145a63798770a2cf0a3c36d5165806601c28acc6d9051e0dfa89ed0330b5544ae0598072a24f0a3c050510f816e4396228846ca1bb02dc23650d9816e01ca86bc3b107b11c1e03387070465433e04b8376a1931aec3d08388876b0edc1da867082db05b40b786c2a10f1df43b8500390b220342b45001870a4362431c0c108d9217e21682fd8f8e216217ac2f50cd20bf2374c18b0dd1217635990ce8e9f09e43a7485b830e443a118c0570461215e21e912690ab016489e485180964372427c4432191211e3599000907f06048ac48378d6e435a418c6b721c920be359908689d71ad427544e78d6a139a271c6b509c504ae02a812a8467015c119412d80aa04b2098c05502610fae02583ea87d3012c1f4406780a6019a1f3c04b07cd0fbe02583ee87db012c1f642138092084a080c047020103f602380fc81ff011c07f40fb808e03ea20dc05908351b2635986c8861f1adc18744e98d6a13a2272c6b509c920b635a9002862b1adc18a43138d6e0c4a188c6b706211b2e35986ca8da31acc36846cf8d661b3a097c055025d20ae42388369047211c41147e5908e1f923dac8470f691e064238780902f211c40b480f90ae21523e0c8570f811d9642b87648e6f215c39b47eb907e1faa38dc83f0e351e8e427912a8dc7213c37147a18f461e823c8c7a30f211dee3d1877a8edb1e8c3b647578f461d5a39fc7a30e7d2036407880c8ff3203c3fc47e7901e1f9a3eec80f0fb91f1e40787c68f73203c3dc473d901e1cf2412c83110491f1641887c48f6f20c43db481990622062379c8630de5207e431881e8f2f1e5c41748038f2e200a3f7c7970fdd1f4e3cb87d29003200441647ff90561ffa3f6c82b0fd91d1e41587468dcf214437346bb90be1aea42cc85d0d75215642a86ba907b216c35d483b90b21aea32dc83d0cb520e641d865a906720e432d46f39066196a008c6f300211bb637680108dcf1b9c00846e38dc600421a8c30d031209cc1a850bf819a011c85f50778a4a41da8afc17f22bd446e35a911a8d9b1acc366504b80be412a210c061084101d602d80748483017c120500d80be4032355c6730d55126e33a849a894319d4250449d8cea127224cc6750931127e33a849e8d5b19cc35646af8ce61aba7fcc05d1ff1050e02e8142828301740a0414780ba051a82ec68f20b940b61dc902ca2c700dc8115161817a431a8afc05501920534095515d8b36009a8adc7770ed3) (ReplayFast.packedGroup 6 0x1dbe0c0876f01fd49be0cd8323050e0dda936d0530f3949ae1ab82bd064d499e1a78ff71ffe41d2921c281070145f68be83a4a4471354358520f867e47e28bed19d0b1531be2c785a692bf11c425b848c92b7207c409493b88e224ea4a7c52f0d9a15ac4a3c80d10d524ee25b86cd091a24be3ec8866923313542918584913f148424c4885819e05021eed17d125e0f74937895b129e251c44f888500aa014c93a84b5128e31bc4af87390e7e1f643f28811123224ec29784712082483c2b4517da4de256c26983dc928f49b444fc3dd113e45f44a3520f896a31bc4af868309620fec48c517da4de256c8be894f89aa253a8becc6f12be12d4937895b00aa0164283852d249a1fd43f987d90fca201c2b484d3125e246449d847320821a0c1fd84b092070a1c1bf48f388f2126244fc8f30a3e227a479c05500a6015c8be48db899e49c224bc3b907f10f7646d80db123231bc4af805500b2014c24b894f07ba1414481892f0a4a14744428947249a1fec460c73f02bd125e48c849707bb0f7444fd26f22ee256a24bc521120624ba1eec6c107ba236c06d8919092e0f3c497849924d61fd43fd90530f222304168920f0402227a24bc8db01b6230424b889f241e0ccc3c5926711e5125e0298057040209443b39053102e0b3c32b85aa87bb236c029805707ba125c9218519110a2304943889f24461d8c9145223a4de256c33990d524454a1e937895b24bb19cc80a5243878a014c02c84330f8a31bc4af922b8d6620f21eec3c512320164029892f0a2a490c21943d387a600641ee520d808a0f728fec2af0ef60b2a46dd26f12b6246446d892f120619cc3618515127611c425c922b091a31bc4af86b30d761e4490691fd110948ae637895f0d66489e3ee88589ff7069c2c249038a0a240c4a792270a36148c3fa8947110a1f641e5847323fa123a481c50500b2014c26189032456221423283cb085e1f0c3ec91fd0921240e282805900a61fdc3e28465079610ba46dcc6f12be015402c805324e2251c46d85050a42253c232924d0fee1f1421848dba4e2251c637895f093649ac49d87f90fe61a0c299886b100e240c83a88db129e141c83648db8cce49bc4ad86af24de256c637895f1ff60c1c92e88da920731bc4af86830cce49bc4ad84bd129e3fec35788db060e240c1a49074a50b14b4941c5070ad549c628e8479093549be937884324e149be637895f0d66203c941894f24da1fcc9138789241a1b0c33a926ea5071444637895f25031acc407527f8fae20542d28655091549f628a927b87a210ca935cc6f12be015402c846f08f249ac4a352798a6613aa910c479093d48369069220a4ef0d0c1895275a3fa057a939c2af06920b6a938cc6f12be19e448c869f098224ea937c515125d49b628c8884a4d713ac299893aa4d31e2c933d05321dd499611d9038a4c712ec925848ca44748349115261866a1b0a92fc6630d8549761a48902a41b015402b920ca4b7072c1cf5259867e0ca2928c51f24a1495e39e8858a4ab1f5c29788070ad1494e1e28498a4a304ec27e524f8c1a18f2926c52d09cd492e3ee884b0d3d492632c8314a48f19e434f521d850e0df2901c5132405441e23c84fa98df31bc4a79247128e146c2a191070ff61e4402a8057243a1d7430d84fd067e1b6c189866511e60c8c302520f80aa015c199920ea26f0a7c89b5247a20e1ad42859010a46f47cc320522f86661b0a883cc6f129e48dc883921d8cce48f2883c05500b2487449791f1220e251a8f8c50923e1441e917888518de253c91b922700a213f409a92450db6197488352458c4e189405081b908d6161a917d21d125e01640298517245e118448c83cb085e490e3e187d9208224ea91fc627014148be637894f244e48dc90e892f0a2e015402985870b06069c25a923f02ba48bc39c86df108a1a5434688db1fee256a91fcc6f129e48dc32e923d8c361b6a917c33f18de253c9139237243a24bc28b922f128e13f402a805300ae1b0c0ae83190e6a23cc86a8312a43b31bc4a79237244e19d491e86df067e1b0c90e85870b06069c1c984b5099e240c49d895b0cfa1a7c91dd1030711487690e888518de253c91b923d0db6189431386df244e014423580a10336146427e922f128d4876637894f246e19d491e86db0c4a189c36f833f244e01440dc85850b0e133c235895b0d86028490e83752476236a0dcc1c90372028291ec68d12b61a5446d893b18de253c91b9227247a2214920923f12321f0c26088451fed49062688582a47f016402984610a3210c291ec67524761b0c19c8335243a240c1a088f2a4771e2c4228ff7096a48e6077849aa20f1a344ad86950cee1994637894f246e489c30d875d0d86181419f8339066a0a1c90e83770f1606e442291070d3d48de02a80590a52150c4a3893b08ea13aa91ac0dd02bd48ce25d9208a45f015402c84e908ea24ea913c05500b2141428d8521244d48ae02a80590a4a147c913c94723e224ba90dc33f0711485686a8734a40b08ec3024c6f80aa014c02b8c6f0a0a144c2878885125e19d4361917d86760cd4460889f11e60ac418a8c77a4561e32637c05500a6015c90d917d128e4854481922711e6481436186610cea19cc331892f12b613149179203110a04ec60a84fd18d60ca46378c770a9a152c14391ef2463))) (q (ReplayFast.packedGroup 6 0x205c2d3542f8cce1aaaa16c363271150ae2f381fd18dd50a613f821aa84f179c0fe822918de20543a9542580420054103542383c60862a10c66f05f50fae1d483eaa7e302dc037537f88be068c36c85549cc7077c9bf4d4da7e23534731541f8a42126aa0ec6870cfa1a0c60440bf818602fc2c4541b81ba24eaa0cc3d117b94e1e06b9386a2cb02c48b2496787a2259aa0bc47909f950560ce8884a8270e041bf8331065950462e39390a81f035c27c90a4a37f0df48df8376a81b115c27b8554a81707f40ff8962a813148c80a42f38bb217541798106a80f08ec12e540583860ce41cf540384fe085a37ac055009612940c586f52725500633d858f26de1a72217c511085d4ffe157900e80cf055403353fd8a1211cc24553fb8af247129fcc25705554fde27b8142a7eb060405586f0a32f05540529196a7cf185c1ca93e6a7e740dc1f753f182aa053469d53ef831e4fb625780fc80cf092c03353eb879e12e47e253e98cd61812373c05703be1b9a9f3c6c506fd4f9693883d4a7c70cd40a153e18ef60b429efc3e51e814f7633e869ea12f1a7484b82cca7b708049ecc2d127af4c3c2d653d590c243da9e9c68d0d554f463db8416a79f04ec15e8328a79b193416653cb8f561ea42e5870f000e03f29e4c7770eaa08a272ec58f0b4917763b982d08bb3177433285d89a934f2472e81531a914f260aa814d1a694f1e32c864d09614f161a19098a57b061c95e53c390864f063b982caa77f07fc87553bd840216b29ddc7d7100e143c2b5507da0fa12429dcc68d0d594e9e19a93a6a76f0cdc15283a4a76b141c42e53b38d220c0c3565185855e46129d8d16905953f7698782ca9e9b084c85a81009e873f747a58f430b663d327eed3b11fb616d47ee53b18b6e16ec7f153af8d221ab29d6c349105e4eae1c393a98f4221b29d3c51f027605d29d2c33f20c94e8e1ae833107414e8628f86c2a73f4bbc877539d855e07fc165539b89e210829ccc5ff0c0217529cbc33306514e5628f817aa7270ea41fe83e6a72311741fc538f8b2a182a9c6c5950ba94e2e1d98420a7131a5436e538789ea42929c2c4e102614e0e0c380cd02014e06023818f0e250f061e08670a6ff09c4109537d81a6041a3b0c2330ec21e5c3095309a612184a9bdd23b0d414de60b38884a6ef0cec0bb91db26eb033c852537383724d7a935c33124d54dc610b801d01414dbe42188150b49415e28686b5056e04a482b536d8ff213929b5c7f102b94da619886c2a6cf188434986daa6cb19ec34d536388f60f5a9b0c657059d4bce325864d25e54d7e2918586a6bb1a541b186dea6b70f342f785a482c711e42be858109fa058c9385359832a4a629abc6790d35121e32a84870b5524ee287893aa6ab46c40ba53538bca163c2d2842d26a31f1c40d534f80ca4d3641e87c508694d2e283852d09c54d260fe829704a54d1e1a48388a68b13449385343807e01d29a0c81d0eae089a99fc83b20a60b2a99ec4d30d5d15b6294856c9eaf3d5c6c782471ec94cee19f87858d261e1299cc24b1ae14cde0fe85aca66b163c807529ba53615aa999c06100be1994304533189aa1aba997c201059d4cb60e88124a657203c42193298be21a72993c1d107494c961e8883990724c8e3ee848aa6431454904531f86724c7633a91c0a637080487553198aa21b8298bc67f2411374630686ca9b8337446e0814f1a094bee28d92faa62b18843035313859a1dec426869ea623169c987c8190eed4c3615782cca5f30ce402d805d25f14c2e28d86c2a613200438953079b9a053c67e5305811a004c0275303869e211a460c8c10d754c060fd92ffa06243aa97ec8430ee643aa97dc06100ba150c27f52f98a46072c0bb52eda1de1dec35b86ba9b6f018402e851d25d936d66da8cf7029e36da97bc51110754bd61e8848ea5e71234978c2cd25df1dec3ef52ed88f21402101c013003a080a975c05b00be098a974c33725cf016c009805f003a081c13152e5907a20642d252e384c64b7e009801d040d4b3e35b880e9b87018402f91ac9a8b35146e14dd38cfe4b7a6a2d2cf1ba6054c6a252e18f121dfa6e1cdc31cb14b7e16d869f0df6213296ec1c3073d4b6e02d805d0a4607140bb50838cfe0adc1a090828df31be424652d982aa053469c52d79056219a844d08910754b56913848aa5a71b041d252d18c3619026e1cdc302aa34c2967c14d029e341a6a6c1531a994b3614281eb042d4b2e13f92c4a593214c86a830e83e307c40f98670a58f015c1348712a58b078c10b52c3a1b20cec03852c18092076437152bf8b760fb295ec0cd0de13f3e7e785610ace3af27e7cfcf0aca3aea95dc0b504b201ca95cc6810d954ade05f92b5832a0282959c0bf032e0282958c45d07ed4abe0f28240a55b0654140839706ed4aae6c7802b1bf921864308840a013402434e52a9a532028402e832ca54f19fc34d52a5884a108c68452a3a1ea139216ec4210c150b5e16b864d05b94a860c380cd02554a7e1408376a53b0a04155529b901a21628b8c03122e14a6602f828701414a5e06380cd19f115de2bb816f03a94a5606a90a48de3011c3785293808a081a948c045004d165e2cb86970ce14a3e13481db048a08ca946c4490b660fa2945c09f01264a2610b9287802e013a93ac19901a2041a24bc455092d) (q (ReplayFast.packedGroup 6 0x14cc2968becab6356c45fc850d13c156c6283851313b556be2858abaa88b1494a2255adab5a26042868abaab5b141c289897eab5719e433e8be89f87103420584051f8556a6a1291a2ab4f19b419350f9a1f21a7aad2d053102e0b3cacc85aaab47147423c849924e256861d9959f80860f5aacec065240151d6904883b0c9a51d2acdd02d0bb156661e280db093d565e98882d0ab2b0af41b48326ab27146428889e0ab2306ac9a3558f8a2214644c0558d8a3a11e40228041093d49660939258ab170d2480b5589852e405aac3d42b147956162858bd4ab0719cc15e86910ce156068299524aaff18f4abec2910bc21bde37b869caaf70af4197557986924612abbc475179555be284956ea6474c8c40d55758d82148c0a1832caae711ccab8c47117cd55be1e89490aadb20043d6556b838605ea927c2150bbd403e364924f0ad1167e2cf900eaad31decaad556787a24b52ab2c4c3079e122aab1c8170f3955860e2935eaabf11cc96a555d87a249faaadc64d0595556632e865f0ba9468e0a191a306554bc69788490a9f353e440d5101802e4402aabc5f70d1e0c1c35655558a5e1b22aa9c5151079554609e837109fa199c36f54a5897211c4a52554f834e486aaa6c4b527a545a62c7868922d1552e10090e78b1e19ec8735549855e1a243794f1b84220f9478d5547898a2b0a84ac33f2129551698782d0aa8712fc5525121a2421912aa0d4a5261954fe25d84c7175154f619a9176aa7708049e1d3c31fed54e635986baa94f414c3ec94a7059d54de16882cd0cb2193424785a30d3954d61489016aa671a3436d55318d12178c87f552f88664d442d5524f88c2493aa77c67b29dd54b6230860d0c8154ae2f082910c8554a605d82aaaa4f0804a92c2af0595548e238848c87830efc1e053e1a7c21aeaa90c33122ed547e10082d0aa3b0194219551b81860aaaa8cc335027613f433086c2a3fb47f435d551786620af41ab8328aa2b07442c25513a00a09428c4c0652311544626280dd25e5543e28a85190a22271aa86c5191395542e28c89aaaa1312fc4e1550783564322a82c4610861540e1a490c8aa034c3c16754ff903620743bd87dd29f753ec167545b852209729b2c5e326c94bce979945a87171cfc3d081ab066640e41938127067e48041c5806305220982a7ec3d101ba2164a7682cd0fba53ee32c848ea9f31f74248546ba4fe51aaa7bc33f0dc152062269480a9eb07fc63754f388ca4d4aa78c669207553be2f1869ca9db1de43bd87dd0d76194424754eb86da53a634a86dea93b17dca4e53bb8a5e4eec4af5227a44e1242a73c2bd0b2d539618f8670a53714bc94d51a38286468aa71cafd06922f52a70c4bb139d537e15e836b064d537681985a6a7870abc9e154db851e1902a6cd06712bd535e12b8640a9ab01847fa849909360ecca69c0eb004d5346341853310b9533e04e837ea08b15ac822869aa2ab018424c849b076645528fac67923e9533619b91769bf70d046fd54cb835653261a48dfaa89f19f4a2754c7850e53160cd837ca987036c16654c1855e0b3aa5fc659059552f634283490d9552ee0da80a0a973192434d54b7818205daa5ad1370c8152ce83191f0a9631f7440d54afa02247c2a56c6930bbd45a61579169261952ae17c94a9833203440a1545b8d3e210c3b987d728b5529e32c848ca94b4bbc24650619fde41844af546f8d6651ba9e6c80f1076210c82993cd0d39528e0d58160a943489c247549f86d60be2a4ec68f0ba9526e82982d0a9331dc416554978a5a14bc5e25495897e13245cd534b88e64d2aa45c0dd2915524e34691aea92311cc8f890610915523e2998beaa91b49fc421548b83564c34936838ca91317bc9ea51538be2454aa43d05f1009521600c8206a9071974361548188b2190291dc471247551fe1518264a417482c0f790ea90c3218434f547d87ca16f2a3dc67d157151e606e895ea8ef0f3c8205263896a1aba91dc67d24c537fe33c8683156d37ee91d8ff69beb37d46ff86c71bf551d682982cca8e706440505471a0a64c32a37c80f108643da3b7c0470edd51b6359880f28d7210c9ab5469898613144df546790861a6aa32c0dd09224bbc168415b8356056aa31c68d0dbd518626184c5096e2eb2a2fc34f1062517688686caa8b7123432c82cca44b1adc91248c181ba2302a2cc6b30cf24822a2bd0fd0d41515633c867f14e5514e1848cc0a8a3130c2628aa0a89f12fc90453778a464dda9a7c519269d499e3429266a39f02948e7544d8342041a85ec18921791bd622386f4a803178ca0040678156019a9a9c3cd26a5478e0c791e286ab09cc1aa51d18892474242dc6b310b51b9e02486e6a70b062c9c241638a42058a48cc1c512314afe22492be8aef065c2bb52b785024ada8ebc52323ad477e01591dea4f311d493c524d8a0e4932118c2730461215e056885690ab110442a485184ea2142427c04b109d50ee28e943aa81b0674a0653f7833a4fdaa25c349105d45660d1915892bf143c4af52c3816e4b0a41fc047107d40ee198903aa70f06749c351d3833a474a806c2852019512602a80572415511e22f828901415116077849ea8871acc35a894ca8830a441d0543f81b60b42a1ec1cb26bd50ee09d9416a873078c10a5437857a0bdaa1ac64f0d7550ce33386aea863) (ReplayFast.packedGroup 6 0x5cc2b9ac03f21b15cce51a8a5709862902b89c2b12e255cc61608026ae5b5cb4322572f851a085ab96c46d08a618fab94c5112e515cae598834f15d15ca62328570ae3b525cb8e5723868641d48868312ae435c8cb12d7212c495c9e08c8170ae4b19bc17b545d868651741894ad386860d245695623ac462c0ab0fd61f16de2dec2618b90ac3f587c26384c516d55c8e5e18be10986301ab90c4c7098a2ef2b8fc343061d5c765e38533179d5c6e16383b4ae332c9c1a78adeae2f0d241a18adaae2b4dfc0d082f4ae270d0c187910d0d9d5c463c08866ae1f148c8bb56cb8cf25b2ab86c2c105ed52ee0e094baae17145491257099f32363c2128f9eac871a44b215707860a0bdab82d2fd21ed41ce83994bcae0745dc28f8420ae03084482156ff8d523e0ab79c4652de55bf60358176a6ef06e4050806b26ed5bee24084fcadf30d048c256f789764c82b7aca63069e29d2b79c3cb09863f223acc5230d850d6e3ac874086b30d641ad56f18a46000a151c33b00d60a8c13055858a2a5612acbc2012b2d5bbeb7784c7097628b2b77ca39098228aa5b9cb6509822dcab76c4730a125b32b75d3d70595576610095d8add304ec28056e78d022fc2b72c091011e0dfab71ca5b04022b22b70c1c50b154d7e294935eadbf0a041bf56dd86da1e12b6dc349070d5af606d96bcadb3135435556d789aa4172b6ac54324a140f681e8efcada7046c2c556d188d2162ab67c3cd152d52fe3bd94bead9b5934429566bacd6094ab65c6830d0a2c32b64d3a90d954a8e341853308ea4a8c36456c789aa427ab62c50b0a2a2f4ab61d42b2cd64d22b60c33506e204cc19456bf879a17cc99b56b986de189c36e52458a46491436d557788e655da83bc335027641da98bc2af2d724c5ab5ec06302f55aee82783a4ad7312d424d95d581b641ba8bdd5d50b4d0116022917aad6f196427256b58fae403a430c67910c147d636691f510cd5ace25f84c514715ac6100883b2d5f205c82982d10596036c32b9673093d47fe25f91fead5b0abc342882aad570a4412756a98eca1e6ab53c5e30ea231bab52c2012c515a8e31093670c7e5a868ce863cabf357e4a92569f845a093ab4ec68f0bee1ab2b4dc6850d162fbab4cd2ef091d5a5eb268770abb711d4aed84e4acb7596c9e95695867e5a3ab49c12708ea14cc272569181161ffc29d53b1855e4ec2b47c68308ea14cc9519074ad1b518cb318550aa9b1784aa6568b84025a02b0cc3d1096e5862b41c5252d0556061009580ad130cfcb3f5687824e05d2b42c7b910355a0e85086672cdd5a060ff89feacff0c1c96e567d840259ee14b824eacf31784b2156778d1e17dcb2156758c9620b2b39c3c50b5559c6a259073a0e65492b37c0ef09a6126aaf9c52d2be5526e100949b04a159b610093bd04a259ae3b6881cacd30a248325667a4da0b32b32c2110b7d598e832845f28c5576eaed84b2acc3115c2a8565f896a15aab2ec5e518dd596e16585e126215966294921b28c5595e1e893fd2cab52c42d65187a30e1fda8ffc67d23fd594e04e846caca318342949532ac9f1a4c36e53a58c1a4e92807c80710ca403a3d3c7190f4d593682f84e4ac97130c92a9040a0ff0f2c23284c320fe4ff2807c6830a5e403ab24c3e51dcd591e8959645807e05e2b21c3050d59240e1968903065159060108025090548c60909230ac7f0a5c9d6563d8126155ab1dc2af20dd48ce33e9232ac630324b18562d8a2a58b2b1cd635091558de26183cb08ca122c21696358f8a1f6ab19c52926cd58c609587230dd9411e823869ea25705d48958178a2a3005c8a8562f8c4a1542b16c5110a162f3ab15c511173d58a6916877b0596194c3269208ac4f19fc33d8b00ac4b2f6c2648ba4ac472c6c2618af6ac430abc33f82d8ac3f587c5bb5543852e0e1aa28d45115422b142618aaca8a35884a289542ac432a742638aa8ac3f13245b2561d95fe131c579561988e24b52a9fc05d2c155256a9f9461292a5862a48c5092921586eb038326aa7f5874a9f961aac3b2f1c5ec84c1173d586e5dd84b917d958665e584bd1745585e33c867f0cf62c8283bc52501de41dc8e38178ac2b12fc54c561388ae1164a9954878a0e15a4a4384e6ac23115c2ab560fac1e2b042958ab8ac1f14bc2968ab0ac1b06540ba560b86520cac02f9606ac13017402f832aac0f0b0c1628026a9e353c4afd560586ba0e7a916c84d2459580e04f8550ac030c9caffc5fd0ce157f607190b3036157ee1ae86deabf31dec28886baaba71494ae955f7897e13245d755f5838e0e82ab5c0ef2ad5530e2378659298557ce2978b7ea7574eac36555f183f60b2aaf7c5db0bae57b622e83f0a987530c24f55eb8a162c42af4c2af0d964f04432549ba9361d9aae9c4d32ba5579e15e836d0651579615e836d064d557e35a955eabc7203c3cd838ca77712dc9dd55e1867e405aaefc24b05a1577625895db8fca1fd2a3ad4750c8e194c98955d9a1ee575e80588430cae4f02aeac64d1fb9574e07784a0aba312d493855cf81b657362699270ab9750fc93855c98e721cfc82986bb0ca60b32ae3d30f18dd056e289815aab8b17e432255c388ea138aae0c4d32b4556fe1a486ccab7b142c2888bf8ab77414c9b055b9840247f22ccc6970b3219c2adbc0b50c8156d623a8bf0ab67)))) (q (q (ReplayFast.packedGroup 6 0x3cb2c33d867044a088478b58679daa088c76556758a5a3ff482f96750d914ea61e685a49cb74ea49a34dd78a2e203a6a3c4cf0d5534ce6998153029a351a699cd3302aa396a6e3cdc71a1536fe6df8cfe9bab40646e7c019009d372e6888dcb029e376a6e2cdc5029e37526e3cdd7029e371a6dfcdbf029e373ac32cd43029a34ba8b5c3fd091226d272bc1531cad3c260ff81fd13d535767848d5c9d8b00dc8b54ebf9d7e3b241fe8ec49e133bfc2138f0885d3086c10b82e903d9618e06680fcb0c30ecc1eb585f867205dac2ec1f10481616e22b938a83d707ac2e48216b0b314ec062985789b2050ac2ac3b707ad614e0f8904ab0a3148484d584f87221b0a70ec1831c396136ad18500b09719fc33e8aeeae6f1484b9b5849896a4822c23c141307f0054c1f5845856e0c42c21c19d0281610602b80551a5960fe01183d6ae370094011971aa27f060489f80faaa0342a42c54de9aa024ef26efcde91bbe0884700583d806e081a748c33b2e1d39964e089bb0a5a26e26aace911dea39940bf80c922e21c6c3a281b1014a44746aa5183815a460ac1dd425020d60e64ca821113bd60de0f58285042960d6061804e885710ac129556daada184ac19c44b087e15a2c18c51b0a8613f2aebc28d0435449e30e9126a2f7575c324917aabaf575c34e52838a564a0a8fac4bf23e94b5e96b9074b05f115c21047fd8a7604b439587fcb05b16542eb582ba9021874301582983760d841d158278ef643aac12c51928dd44a619b9128a4030adc289920106821cd486a8310b047418c27250878d0a421ac10c5bb0b6a3e4a861c19100ba0304861581f8322050285cc195217160760f68218b037063c253975eb033111c9c94719887612a49c940e58e3e1c640725817817a26760d1899cb02b11041d683e683e709040f98602b02703449fb5175831e45d2c08c0bd0af24392c07c0b7089a01c400c8420b01b4254320580b8c3618fabfdd7fb0f35602630d8604a82f1474a0b580789a64092c02c51f22ed600e2ca9204affb1834bfe5207a7525d422b7c6690cce04ec9288335240d06b642687a1109620340d6856f015e0e3223bc0c708ee12cac00c13b2fff0cd419457fd8832180a91cc52524715fee3c497f6aff3037498657f785620c42bfac2b705b15fce23884b0afe30ce49d057ef8a4a4132bf6c1a721f3143c26290f8a987145c24846f38ee61adc15886f3101e1414a6157eb92b6170237cc6f90d355fa615b834105b15f9e152863ea43f0ccc90f57e5a40a08ecad357e3834645649b48380afc3174cb9740678056019a1aac18906a95ba628f96e8acdf1494b3754078666501a2bbc0b30aed477e05291deadf7147cb7d4b598d662d62479c51d11e55f7e348830526611bbe02386ee8dd3015437453cb808e4f2abeec1812ebd577e407883b0f36414caef838c928f15a44a39074afb7142c41d57c38a365f0abecc68d0db60a3ca3146338d2618cc36e57d788d65f12b51d6a30f095f5606e90eeafa71454a3b57d180860f52be7c0c121c55f36268941ea47f189491f54db8502536abe5c547235d5f261ce97c785064acabe2c36706ca0282a8ac4d12a295f0e2a18586ac0b0cc4b025667acce5d42be0c1ab0a2615aabdfc52d105d5ef6935835704aa0e82a3fc06b28fd5eee302900d0bbd5ee602e80610a01592e287964aaf6f0d041c3553f8cce19a406c51a1866a017402f8095012e4684a9f57b5816201caad7c5112b5d5ece285851516e9557e284955eaf630d0c53b541d8cf25072bd7c5d10ce15eb619c81cb23b55eae2948584ac57068c1be56238a2a58aab0ed61d2c455ea623c847d21495e9e0c890a4aea75d4c5cc57a5832a05c2b05c027026e582a081c0e702055e8e2979002af4303bc0e284d10b0a05c49c3849aaf3f187cbb88640af3b187c302579b8a523fec1c44b7396e612ec2638b66af3314542858aa6af2f43ac2859030af2b0ac4bbc5793866a1d62bc8c0ef26895e3e06d9344ae9b07ecba64b598d6a1adc5ac578d8c321812bc5c6c71dc55e26116918aaf0f017402f832caf0b0d0caa156378a2a14445ec533988ca143cb1b842d0ca20bf27a7cf4f26723b4abc1cf731f0e1b1c7c557818a2214545ed576580c25d92bbfc555281a5df60d18328aef7069c0b8577986860c42bbbc08d012e0aaabbac34114e55bee09c96faaee7155c27f5769813e5da2bb8c27d05061812bb7c27d04815db61088b8aaca7023cb29576b852e08aa375c09b0dd55da604982aaaecf066c85251ed804247b2bb2c3b3004d5d8ea408420ae875d0c59c84c716855d0e26297428f2b08445eb435386a618543cb8794aec303f400387a2aebf031c07e575d854a0992badc3bf08415d66ad98be70a5e2fe2b0ed61d099206d23bac77505955b9e0b586c289bf1e2441a84df06215076a0e96e6aeaf0a2c10b52738d0a49cabaac4af25795d4e5b1834116455d461a18388ae9f1fdc3b4824cae9b550c93690eaaae355dcab88bd2a10f54948439272ae9704d427e41b595da2bcc2628af6834b04cc1b581b5020a0692b95c6972e6219c2b8bd7172e555d261a18aceae8f07ec905508baa86422c189574583f6089aba1c4c916655d065bd8343168d5cfe17d80d30ce15cf6048808f06f95cee288880eae73182430f8240ae6f13442c55731857e) (q (ReplayFast.packedGroup 6 0x1aac3339333256639bc74586c10b1640ac2ab819d30993a2e33986c3310a14848154e6fad6a1ac418386732fc61b0c2828645224218f430c96b50d621aac33382e90d2219dc33490bf2322187430682910a52627c8ac97b70a365c3c2ac819d2efa6424c7a8bc115f22cfc4e08bb7068204a47378e8ab2132dc45b38b2513522da409492a2af6f5f8cb5a86ab0d2219dc33490bf0c7a18743068645052214a4c4f85572efa5edabf1c63d0c3a448432296b50d564ccc95986b10d2219dc3348667217e18341488529313e19cc36083990b165f8c8158557033a14042ff832f2f6f641cc82879b10ca1b2457c8b712f6e2cfac83c6b30d6e2cfac82d623101d63d6364990531ea21b2c82cacf275a2c92b5ac4d5217e18f430c860d0a52134cb5a5903953a43bc59c56b5896a627cb1199032d6a1a04940c6c925022192b5acba107a25ad2c81d623174a2f045d7847107a2163c24587db1032179c2d2492f925e4ff2c80c5192d615ad65dc8bab17822e8428784712d6a122ac7dc30505e944b68e68644a17f19148e698fa8257033438186ff0e0a1c843858747217e44b409558fb8c8a18f430c919131f6640409199031f3e0fec7c4590387fe100c7c159018176013c01c9901080a0ffc2018fc8b20364047e683fd1fc164061fd84011fa163fe2678556b1f763ec7ea8645017663fc8e58fc6b1ff101c7ec81231f2563ee32291cd31fe048cc7d58ff9f863f14c7ec4091fa563ee7bf84091f1963e6276985ab1ef1454ab3589f9b86627a9d8c67f276154d619f9534b1eb1e84888553781ba54dab7bc67d2ded63ce29784b0b137019406e81609b970374c4d4d4d9a9a372a478c6b50d6e23c2c78d8ef0cda638a4a2c50b0a2225128cfc05b00be467a495c5150a1624aa72dce5b28955dce04c809500c20174bb958ef86625e1a831d06309d14e3e030805f271d599e334866d0ba9541e0328434a60f144ca834e6f9d0a16dc7374e538562599a6ded3071b7935066a08e5302a63732b3cc6912cf1578e0d595e29b8f017c02e82bd207135266a48dc6b1db1c8c09858eb9c4e0b5476545a399fa168c68458e98aae146c28058e780be01741b6957ab1cb0d3c42e58e380c2017c30458e1829e06c2c6fc01f00260f5ac6ec7a907d1636e02f805d31b51efe02f805d0f7d636e198832a909f213c8a09384a71b1a4c310938ca7934f2416754d78c36535cc0442c7804a008c163567388de1954b399874b1b30ccc12c8281065a066c05058d78be2623ac6ac23b0666501c13180b500e15b261a196c92ea1634e289880eb1a30a3c30258cb87a22ab2c55c10d05f14f069e086570b51629e27b9026a8d3081c633c23904c12f1ec618c67178e0714c559469098e03744db546998ce2f1c0e298ab314e632c8bd4c678ce651a463358c983fa27f2b67c1fd13f151a655b84c71531320632b82ca98cf19d45524c238c364e225e3d8a7096a1af4b6784891902308c6628cdb021e42a4633858b19de5f740c085670e421d148c1814b178d308eb6784891902122425a80db0d7a1afc88e98c702f651a42c590a90c76325cc648c22b19f0554a0554698ce619d4a2880dd28d2278426398b4990312d435e86730cea320485498cd8b165252c65c67503fe2a92c64c15504ca502ab67d6cf3185631e01b820703ca081435f911d22c60982c62c7a50fd1630e339867529295b3e25a86bd0ab6162cb6798c322c231eac61c0bd218e44740278c93182e00a408780a502aa57f462a56cf896a1af42c590a90ab6629c01798c3223a5b3c31d8cc5185e043c05281552bfa319ab67c1f701b61af435f911d02f60994a0581552d9e308ac61d0a919025b3e0ff96ceb18307f44f958bf8cea07fc55458bda1fa53bac5dc1cb0b0962e611d926ab16f1d442d258b5973e03744dd58b3831a5d7ac58c58f25c962ae33998aaaf3b197cbce58af8ce619d45d18aa1315b03744df56cf8cea5b3ac55cab70ce619d45e580dd13a5629623598a4a1af00e486b58a9af8e18f2c53c6730be217cc5d658a5839e162a5e3c675139e2acc06e8bc699cb12a42538ce4b147165430258a183fe5c12b32c6892cc9627e30d863d310618fabe4d5d7285218faba2cf2d1c820b547be50fba1f65d12a78c197032253c2b02c35d2cc6518c83283312c090c9619291d32c015816be49604a8b70d047f98387045a516ac4ec06b04c9626e28b906eb13310648ee58978cea625619d91c0b12708048bd56ffadfe3f2293fd27f28cd624633885df03da62428bcc01722f1624614582eb0429623e0ff917ab11b18a4a1657c788be5f1ac45c6292a6551ae1e585150bde51aac44c45f08ae4772bbec19d2ef95fd610897f4b10f009400e8017066a586aaecc6792bb160a6c14836327120e8c0e6923eb10b19d428e86c2b10754cc8ce9064b103134425055fd818e0604afe587f86920d0c1c197412fbe2b42c3ec51b0a46050ac3dc6c104c15ed601997b493db07fc4f658798086126282ad03f08e24152c37c34f056e0c3ac32c23b06560c9c33680d527ee1822bc6c5952f19395ec378e5730c961de01d90d8b0eb149424f58738c324772be7c05f05125f3ac38c6bf0d7a05d2c37c15530c95c963339724b0db2e5c597834f15cd61ae34482112fd161a622783f6a1db3fcc1a090ecb0cf619c7778f65043e) (ReplayFast.packedGroup 6 0x9660008117022631fa000c2a720020a9400082d30ce60c240d386bd0d7e30f488e817b04b218ec2048ebf19d90bce1d4928c84b30a94339800105a60c2461e8243223a30848ef87050e8e05540d386bd197e096462c811119c2162c66a918302fa60ea12cd1df0e0a1d1c0aa802b0ce619d40c091cf2306156c26b8ce0800300042ed86bf04b260dc88e826284b3000412c81230bae0bcc0d3865d0cc60a9c14f82f9009e005c10b86f5034662246e646f58d7a19cc67245db806e453a2ebc11104b10bce37a863b0c72000432f865d054e0a7c2ea928884b300040d382590bb60bcc092803530690bce2eb98c30c7218ec669865f053e0a946708105260a37348a582f32515176e0d386bd0b160964c618cc085cf186431e425ba05a180a12cc0010cbe197435f8701022e096462481a70bb5096608b8673054a000418482e305ce069c121870718c6311c664883f04b2096c38f8cb3193a43340ed827304651c1e32f865d0d7e176c380c63b0c721bd42ea911d1d151bd680c80193069176e35e86730cea6332206c45d2fc2174c01283f88003090c0008ca3022e043c61c8c5723c2447460d4001800204240878c3d034e000415281110bae043c14f840d1981175e35e858b0b0a11a40d08dcc881b090c2068c93220a09546108caf014a055401587068003090c88e80010bae048c62c91e10232048c61e45d782463082000c5d7223a334c15282430dea176c0008c2b0e02309c62f91e118891c060568c130f9e1f3439087011cde30c60c084a901fd000633a8117006a03d40a58c2118b232f465f81810ace00048e746f58cba198c6708c47022e0bea2edc63b081242a431c865d0bae447433182a7053e0a9466f8dcd012a40042ed82ff302e066c6568c650dea2f1c0528c108deb31945e38c511882313461982790de9176e32e865f0bb632a46764c138876159c20084668baf197488e916b0cbe0a9c08b8123182618ec31c844f0bae013c00c83f89827090c62381a70d7a1afc0bd86730cea162c615856718c2304c6188155178e271c25d89e098c3069c35e858b18c230448e68429188131861538243081a47848638c16988f30b463191e1189130ae6158c4723c231828b5c2a70486308462c91e1187a400601a804e9e7b031c3774ef5af1a17e276dc03b01e93afe2f898ae9cdf30c48ef8c12995319cc65485f1177d373635f8ce9854e44dc89c805b25c5339633a858709ad3386339945299bf19cc33a8469292933566498c3d081b10345e34cd3802a0a9c027440d8ce619d40ff840d096e12fc556440d83fe19cc20698be98cb12a42528c64995b317c6708c4519ca2f1a654cca90b6a16dc6744ca9995a16cc654440d89762b12204c2a70812337c20691cb19a51036152840919be1034737865f0cba198c35f86390baa373466d8ccd080a3354091911d02220bec745d2cd2596098a737c673061232e48548cbe9cd30f4c66d4cdf8812197c32e86630d7e0a9466f8cef19da18e4c63911d081a17541318ce7259a0ff4679812302220bea66fc673054a0ffc66f8309081a32f266fc40b07fe102432f865d0cc61afc2068cdf19c218e409198c7223a04442ea82fb259a098a676c67306123312206c409054e013c00c8039081a4064669440d88120a9c0278019081a102c6ea8ced024632fa206d01919dd10262068409080e377e67981231989103633a83d319b6103466a81231971373633a83d29b6b1864c164d9b8de24f2c00783e69abb40e40cd83269aab06f42c44d51837a1612095d89f0ce639bc095901b217d26ae0ce84ef028926861a1834915ad15562aa9773014104ae737812b0d56627c2bc90be873303540a0412b9cde1144c4f8665266642fc890846b23e6151409586091b9e1082095ce6f313e42fc2bc86b10cca4484235812b07324fe2095d6b50c7e17fc348868f1fe24ccc737989f217e199489091f3033a068c0d085790d6215f4235855b23223a2c183911d2152431c09589a1135635246a28d411aa2357420285e716d926ae0b889ab1aaa35447498e9522d637326a8c3851aa135566ef8d551de5354676d8ed7084e35424d5cd5d135217b44d749a19c5e353476f8e991dea3b4473480ab200104ae737989f217e11ac2bc86b12666199489091f303425ad42be804f005242a40ce911d02e2431c183863f0c1a1a443478ff1045a15140d1817d0ab646443608e8b0a5219cc6da89a11a9a502c121922f2e2604ac4d591cf1d920ffc75d49ab9b2e0ffc6d7412b9eda3ecc7278e8d1d86367c055812b00cd26860b886c12f66502c121922f2e26366c75f84890816263c4d089ab06823eda75fcfc704423cf26cdd16b080a3afc8e78d9aae2727044cf89792e2626a2bd9cd491a660ff42448dbf83fe2a5a6dac1710d8219cc34c8ddf2f6648bca058db51b7e0b5478457b382e2156c19e82432fc663d4bd998ff30fe12e456958ff82e25c64c3684b9135a2b841088dbeaf675d24bd99908ae930d24ba458f596a65edc25c81ff15455f8e6888d4d239e376abdbcb0516920d045be4b5396a62c3c1a08b86ad6b39bcc4f90bf0af2045c3584e8b9cde627cbdb96b51d155ede22886ab1a8e594cc7f56b59cde627c85f84cf1cde199c36092b3a1521262890d7710c3e18fa85fc4512ca6155a737d89f0c8a18f4890861d2d6a))) (q (ReplayFast.packedGroup 6 0x341a3ffc07b21721ffc03d802304f63a2c68b513f85c601ea85cc07b04ce008410a4cc3a70a3432654c5cf2f5d0bc636c8cc30902156203dccff04d6340c07f801b04ce32b467f8ca91a1e09c4680826b1a0609dc68382791a2e01ec13380c501fe304422f8d1322d6466c1c090b906fa0b4c1608cfb07060e542fe85652e7e0bc489f8cf6a33709e468b84591a1a117468583ad08be344c1388d0104ee341c04480c506160c8c67c84e1270a1cce3998729083545ae13c862d1a2d32a613c8d1701fe114c6544e579cae09c467f50e38daa57fa75fc6db0cca180a670c279095e16ec6704cc98b760fa2657c3e90f521f3c42b46e588ba03fc1418cad0026408a21ec4a7009201640c2843d0ace4a3407f826b0dca1c5495e86f10296200cc2c8cf8992f0a0c8714c4d98be313464b8d031a2a02f48b54c9788a202f407f8d15260a082e89a820b19fd313605e845101fe31346819305226a32bc67f4c4da152458405e84511862342c07f8d0907520ff464b8d0d00c2028468281eb188e33ec0558cfd021e33dc0c084a91966112468b828d189932ce9e583e6992f30c46858d0907fa07ac6238cfb015601642208d05021e33dc0c084a91b3531161dc83b11d7d30c68c683b9076234242048c4523191d3607f826704de10e66568d02841708841118cfd22c6340a0c9c20b1cc503fe07f8c971a1e023c68281231a22472c2038d0881ff325c68780ff186210e207fcc971a1e05f40c98cfb01fe341c0cf819b034633dc94b8d1318b2344425380fd19661c9a07fcc971a1e4a348cd92a5032633ec07f8cff009205f413b874d19ee06846648d128e9b03fc67f8049192e343c94692a502fa09dc387874d05aa084c00686eea54b30c4685809d00b234341dc83f099671f4c42b4193992e343c94680ff19fe05f40c98191032a32cc67b528d815a37028cdc5af1862342c64b8d0f013a0fe424b83b11b9b4a946864c31986233dc0888dcca2030fec8cd4dcd992e343c6188cf7032633ec0d08d130aca34442c48401094a2ea2659cd0719f24a5c13b82d5220130c662f8dc1192e343c0568dcd1861325e07f8cff011e4b1c68a8221196530c607f8cff1862325c94652c781fe33fc8b08cfd043e4a22948c1231a214a3616a8d06a3a317fc6865105815637066238cfa992f05f40cf819b034633dc94b93ed1a251ffe1718d0681ff325c07f87fe87db1c9c3d783ec8fff026c10a8017011e013a07fc7ff0b5e023c6e085c90b9a345c6858449011e472c68482d3188e33ec8e88d0f01fe341c88280ab251318ec68151d188920ea405683fb220a0fa468387ab0336068c2e5929722ea344a8b5c22519651ffe047809b251114f625298190a7a1ffc3d5513ba276340a8a5c4af07d944ee31d8d0ea20b05f413d8449204212bc689819d19f24a5c880c0550ddd40869e5876f00ae3d360058d0107de16bc9664ebf9a1234342118d0e9d530b4c10a4e8b8ba64e42737c19f020d395e13482751a06345c06184532269383e05d8dc19b82013a6e6cc130fa61c9a6e0cd15006e00e42d140ff851602f46238cfb03024c14854804f302e342400b8d130752085c25785af27e603fa30bc5af1b82343c1428d0100ae09fc681828d1a2e011c13392c70f4620043a08617013e026c36286c71a26155c2ad857d19f60e140d94dc1850a340402b827f1a060a3468b804704ce02bc21f93089abb063402382d519da1c3c86d874d001a084a676c00700123d32672c26704fe0a0467f8d0703be0b54670c213216a4e0a66fc2251a0533562ad81b299a70e548ac4cc9887a4082661c1a30db217fcc7485589967431c67e4caf817a431c67e821f0442340c31d8d148f971f3c3e587212ec132b605d80a084e7015c139870e995309ac1388d032276340221cc43918a2342a64dc3b920310ed61da92909913326c6448d02993747349524c899912060464bcc4119ed32260f5804b00b210e405687a30f9631640568c131a2107ae133826904d609bc6808cff03d6345a641c40118bd31961f88093009d119e057846698c7100408f8d1098c34404027476184ea1d82171c2e31a09311e08e8d048fa3087c67e87d122c2343a3e8c2790b7611240578d05024604746888cfb1826311c3e84c5f9a2231660918d0498af18d468a4c5384463452628d02d1a19313610f8cfe8f5b09bc057843b0096100c11182251a0a33fc67e811d218233ec68381830f5a4a3400587150f2e47423d6c26f0f5a20048e84c479002184a622c019203931060878d04987316ec1d4844907dd30d693497f698670cec035817a9857550c93695f0910b126c91c88848e23028491f8711235d309e2b28ea89837395c6e04b2db0da2d841a08b208f9b61b41a4834315b11c7eb8b97528e0f2b941a78b2c8e0b326c64b8429182d1c061998d5c8deb147cba545d7a54a381a204c4091c1e109c68744098852108c68642ff870a3b5212cc5f90c7900060008673054a0bfc1848c7f04b2047c6704259854a19cc17f8309000231fc0858c5904b230f45e384a9094e32f4661819708110bfe12c80010cba198c2eb811d0246043c61a8c8718a61c1c5e384a9094e0bfc6418c89034610222ebc00118fe175c08f8cc08baf096461e800118fe2f1c085800118fe19743318c5905f212a42538195197a330c204c45b1b99) (q (ReplayFast.packedGroup 6 0x9cc67d8385031a33542a842ef81a633e46328d0b09b213dc42a8d0c84e703541428d0100ae01ec13f8d03220a310467b80470516341c0c687150e52027c0448d1301a633e46328d0b04e612a4688857b05de409c68684d910a909ce06a827f1a0644146208cf70516341c0c682851a02015c03d80c5004218aa06ac2730112344c11880d319f2035c06a8c4119ee01ec06280211822311c67d818106aa345c65480d9043a0b4c377435581a633e406b8c651a16008c00a801b0042304410a82172e561714178cd151c1e1eb468142ef88ae629a174c45705c713dc21042738112344c00d80ff1a1e11441714231803603fc051928d0142114468740898042022467f823105163aa40448cff04620a2c6208cf7031e319468584af01a633e406b80d500f603140108c1122ea1c9c3d7827321b6015c02c800b1a0234341f785af043a1804177867084e700841744231811233fc0108d07046209cc8828d0304fe0ba61aa85af042d09ce68382e918ca342c0628c4119ee08c48ba87270f5e1c840448cff031e12bc0698cf901aa011c03d802121b609cc0058d0107de0a142d780d9043a345c17c86950d8e2502174cc651a1603146208cf7046245d439387af0e42022467f818f095e011c03d82e921b609cc7a642e981a633e406b8c11220a340c13f82e90b5e0d52118c08919fe1ffc681910505a6310467b818f0042086430b82148113310467b808905aa14fc68340898462340c6328d0b0112345c2dd82f1188233dc0c784af00f603141aa8ced21b514fe1188d0318ca342c0698cf9188233dc03d80c5002a0b4c682839524de340402b91bb031e12bc37842f198ca342c6208cf7018a09f41408d011a0e0b5472b9174811308c46818c4119ee063c6328d0b095e01ec062828301120bc2118cc4119ee063c6328d0b095e01ec06291050462345c178c0d90de108c663287d11a15036602b805923a23402069c0d30b9e345c06c8cff188233dc0c3805518ca342c03d80c5003603fc1418089046202840618d0f08763414baa86ef1a260b4c16a8cd31a0d08c62e78d17188233dc0c3805518ca342c023807b086e116422f84530e2a34346898d0f0f5e08c2069c5cf1a2e310467b818700aa3194685804700f6340c882862f0e2a1ebc069845908be114c6868d131a1e08c61d684af19060f9a069cd03220a310467b818700f60154023862f0e2a200c06c8cff01a6341416a8d0705a608c42e78d17024e008c00a801b01fe0bc4689874b0b9631946858c4119ee12bc0c380230d8a14fc26c84e1084234323a5cc651a16310467b80ff024e173c68b8d030462034c16980d919fe0b546838d0505e2344c2579105030e01ec02a80470c5e1c54401870d0e5603143a586c50a7e13848e8474b81fe0e042ff830b19850bc600d8023002a1b648ac8381071e581c178832c8c5f310467b80d919fe034c16a8d0705a6340c11885cf1a2e049c6328d0b0046005400d80ff088e11046898d0d0db217fc2e5c3812c0e504a069cd03046244142e58c651a16006c07f80d2846344142e78d1701b233fc6208cf7030e319468580c501fe027c14782891a0e340416a830d0462172c098844709b2344c31785588b9f036467f8c651a163a2c3af809f18ca342c06c8cff0b76310467b8187018a03fc13e82811a02341c0ef8ce5061a0b5467084a910a2173c6898d110e964a343958d0f27f604c23afcc651a16036467f85bb188233dc062801b01fe1d7c3c980a3251a44141aa80a11a1e340c16a8451089a341c6828d131a1a0e548b7884e8f27319468580d919fe1e4c745c7d11a051e4e6208cf701b233fc2e78d0505aa341c6328d0b0892061c03d8055008e1c4c400875f0b7603fc9f345cf98ca173c685475f98ca342c22480d919fe16ec6208cf7030e015403d80c505a61bbc1aacc651a16310467b80c5003603fc051928d0142343c228844d1a26478c68640d9804203641aa91052806340a1aac0d906aa00841a885ca8bab11442bc855086ab3194685801b01fe10dc224843b1a2e343c14682e3817a028206cc02101b20a2c171821481b3036468a8355251a441489d43559a0e036468a85c50b920d546328d0b1a2e173e22485cb988233dc02a8187018a01ec377435598ca342c68b8449188233dc0c38055008e01ec062802300420b4c3ff8d03220a0854c1b870d013e3404395830d0262136416e40d99a0e049c6328d0b1882006c07f85e101b20a341aa80d3886e10ec06980a086ab310463281270bc2036414680890b9e16bc67b818700aa342c023807b018a008c00a801b004203fc60887130e2a022c3c987af0b961d7c8ba8d1308be0284069840307d20eb468683550d8a1564240972b04290d561aa85ff1a010366a9f96670baa19ac06c4c65804600546324e63988233dc00d80ff233a030c683913505aa33fa72bd0b51cc51ffe13f875f80423aa2315d0db06a30b4c10c42318e621e4c3af81df05aa08c414b8350887303fc11184388113006c07f80a3251a02842298d0e80f7099c010807b01120852069c0bd1a1d02267458d170ffe342c03d8089018a006c07f8c1105a60b0485c85af0b9218a43158ca91a2a034c2408cf70ab2344c8ba91e30e4e34343d785ff229634042018e571a1d42e603d82670042085a745c07b04ce008410a827b227e) (ReplayFast.packedGroup 6 0x41d2685c4792d5d342625f93dc9a0f06842ab4d05896e09ca681c3430d9934065e18bbd097e2eba67fc52502f605c419a97a899fb413c0804cfba8d2081267cd15d0c1133de7658ee305aa389a672c3d119c1196e2c786870cb5338615896ea8b931724aeb46318d26151c31886da99bf178c33d90d299ab0e7c1ce97c70db9334e84c88650f121fccb5b8310998705040a3819d09f5091e03182471e9d32ce1de83f0995f0f4454b4cad816601ba654c51728c91fae18092dc8fd3186ca16407d89961fa43f587a50e8a0f9c043807d0361325e2238563094a0f9cc6284ca9913459c36f419f833e0a2c1bb4c8386820d3c5b84c65889a108229dc5630a75318e211900298bf460c859917098b305dc01d817482f3010401e817898af20ec32785a498a70cdcc424c51819e050a626c3bd07e9311e5698ae0988b5d646034c418a8a1bd261cc1ff0c560b42618c6930d1a17e2608c5f72d4524de191938690ab59ac2d348518d6e4822427c54f0fff068c3c247d184760ccc13147cf902a1dcc9b085a68f9707fc15890d28f5b27dca158abc8f270d74b31475fb0e65e3480f9398820b041415e949e8e9b1864c01474b854a1912397c61f23311c961e885a48dcb193c80545d18cfa2f8c37285210cea56ac2e8867d0cfe2c1c33b86dd06c62dfc1b9833f0db6152449b867b17ca19345588c2b148a1b0c2ca91f329ad1b9633e8bc5156256ac2e8867d0cfe2c1c33b86dd06c62dfc1b68373067e1b6c2a48547126e19346158725148a03743724725ab56174433e867f160e19dc36e836316fe0dcc19f86db0a9224dc32682cd0ee61e6c1c38291246d1b969bb89cc8c5f0cec0ba462ba61e16a22e8c5d12b55188e290858a8c2f4f8c19345d18cfa19ec3108be48b9f145c4dc45cd97ca14bc5fb45cb86620e7a2e2c6c1073d168e0ce96608af7199c33782f88a7f0ce492d4467854a0e72220d8550c0510f6be598a5014110e628b80dd273e12421f7c0650a32544a1dfc24d22b60b2a1aac41f0c0508c619a823086a30b6c253882e85ef1cbc09642f1819a4492177c7d705090b8e0e1912885c317c49ea428d8692550a142c4bb04e711c41e88515091508c692896e92efa5842112c1a30aad085611d860884170cd498e41ed8d6a5bb20f5c66d0cca0bda0efc28f2569064e055819282030ce41d040ff83365e9206ac0910429034e0ef8760811307b410b407981fe4c140808d1701a601e40448d030506188c050408980f2040468b80d51a2a4c1407f80891a1e114c105408980f2034c2d781eb1a16040468b80d51a2a4c1407f843b080609cc14680a108b2022468687cf075a637203cc0d30202345c06a8d15260a01e46088091017602f46818d0f046233fc2e8822519fa341401b943903c60b840138ca9076a0efc6e6423181aa34540498091260a10e2069c0d51a2a4c141188cff01a60244049843881a707ac68580d51a2a08c467f85b70202345c9828c4719f603fc1398d0300f60a0c0698d0f0142343421d840308be0eb46578d1284e733fc06a8c528463040468b828d2e5e4b1400b8cfd009e035468a80bb19bd07ae0f581012562345a0f5c0d51a2a040468b86e51a06174c0f5420b81420a340f5c22319fd064e137870e8203040468780d51a2a42a405e90c70b4504060808d0b01aa0bc2080c60d0202113c06a863c8203035468a81011a06088c1128cff0bb633f2080c0d51a2a4c1407f80bb0415035606a81931a2e04046858c45282104060808d0303d6310467b80d51a1e311c67d928d18be031621d8181080212a4062800b1b35064e0808d0303d60354687928d188e33ec6208cf70302011c21f81931a1631646888c1309521f2a062c4010189064e0c98d05046233fc62881011a0603546878c4119ee311c67d843d252108c62e6928b07ed040698282311a2e0404682423181aa343c6238cfb01fe1b940698d0b19123432080d305239a34246208cf70246344408084a9094e342c0c9cc311a25040606a8d0f1a22101c6238cfb0ace10fc9468c4119ee06045d485891862342c64483a91966343422b874c81ab4a2406a80d9817a375206ac1eb220a178462b8d17188233dc6238cfb189a344c22581811a164074257801700724f2c6848c39075233fc1f785af06a24082069c459050632b2062c181095232ca044cc4719f610ec22f8d1319061594233407b8186325a03cc02318ca342c0698cf900f210dc22384411a260b8c68640799b8201e406a8d1701b20224689823104e6310467b807b018a060437840d58112344c03c823104e6310467b807b018a006c07f81011a06035467d8181195a115c68680590de1035603c80891a26034c67c81011a06455c687827301aa33fc03d8c651a1616ec631956d257d04066328d0b01aa1f4467f407984e6035467f8c651a16310467b807b00f20a1468b85bb1aba341c1408e8a80f3027c13980d519fe02246898c651a16310467b80c500f24a348828d0f1a06398c141827d0202345c68087250b76064a142c27301aa33fc6208cf700f6031414782891a0e34040c682d5228509ce6208cf71a0a319468584a92521035606a827304fe340c8828c4119ee0a2c683818d0c2d09ce0448d1301aa0a14680805700f609fc6819105188233dc023828b1a0e063438a872905de1e8c3a0809f01fe))))) (q (q (q (ReplayFast.packedGroup 6 0x56c289925690ab0a5c0fe8854a82b14541e894f90e4926ae9c394151356126a721c4a5094e390a944caa1167a2efc836c1ff1fdb4efc405c5e72b8d1ecec44855085930cec16489cb066626944c289d3137e5f4c3ef87518ef64efa164c33b130a0ccc4d282b10d6e274c36087b3137e0b2424f846f08f211ec7f689e50d0e1d42164c2c90f661b0440584d109311d467f2858f0ea1202e19d847908f6036c4c28333134a43bc4058fedaf1a61cc12b976290170cec3bb8819137e3f944f247b386760cdc1648333134a1adc36089bf0f66276c7f6850b30e645ac4f247b3936226144e9906d0ee2202c3d9506d930a5e3c8774fedb0b6154c920480b8682202c4cc4fe58bca4a22405c33f068627a434a85430dbd1ece86a8ffd08f25fdc0939831282e27a4294868320e916a62f385a88f6317941f286871026206c40f87b90b7a54b47f242c986760ccc4d286b705921e84ac986ba85930b2419d89e1130a0ccc4d282b1066e26c44e981ff05961dc47fe90d51a0627a43c2833f2d5a462a164c33b13ca0b2419d89850666269415886b72b2641ba164c33b13c2274c83695930676036c93889bf0d8211e424f83c5096a13642328337067626c419989a5130a274c2f68fed0f661ec43db87730f121df440590eb30d615a416489990a5227a434a923ca0db27844ed95b108ea14ac4df84bd21221f94404906ca0ff14b483f57a18d0214b483a4e639cc60e22bbfc77d30d5596e0ff965aaeeb06ac0948786aec31ad435b8a7caebb186ca9952e1abfe4b84c3543118f121fcc188865910595d560ce814483df4c340f795fe8f0f0d043c395fe9ee3013c05d80bd1ee15d4e33f9096ae975d2459f573f8a525f02b8bc0b9218d4d6e2f7935aae270d0c8814f639dd63d8c10f8f28addb5fec1c456eb88b21082b5bc05b04bd536ea6d837c889f0a3c1be437b8d82113c1bd51038712440c87b521d842e4b3413f825ea22f0ccc19b911724395ad611698a2ad5f008c00c80f4ad5b08b4bc6568782525a5c87749b393661d12afad8233089334e094850d19a54f2e2bd828b273d26264c5898893671c849e5498babea26cc1a7898aad0b069cbd54a6186920d0c530566baeea2a12b33c6b706824322b08c3430d66214c42e960ba1aa1934bbc521da43a097aaffc341308957d61a18341133556ae6eb88070796119426192270ae205549a642c986860b22accc1ab2ea155d67fe92b8a04319b4810556d879e10e28a5d14b248d51c6a38873885bf0b7c1bc476188961d82164d79522225d440bf82c8aacb0534ba852efa5de0b3aaaeccc30a0155563369551a05a57b4301553f88ea14cc2585519869e1b32a8ac34f105d544eb65868b1645103eb42840eaa235d6460053dd81d203c401341df82fe4f72060c0c103bd031605680c4982702b460955038a1e5592a79c6832aa953561999864a9870ce4afa54b98be26282a3fc33928fd527e35996aca46b145c91a51e38a42478a9c2c65f2709440621d9100833f0bb40cf4c6181763182887c575221d05ce1528172a83b1294c0c51a18d8a507200fc01f2341441e28e9106a91b014cc20414983320522a35c0b723d1137e35b84dea8d31acca81546588ae5dfaa29c3352c15230628b88c0a873148cbd05433866e5ef283fc50f20fd508628d9574a8271494a6a51a1802646829fdc3372eb94fe62a695508b330afc2cc53f38a2e54429f6c51129e54f9e28f9518a7c72e9c5db852f17610796102820703ca61ea2d1c4f70b454f7605298e0a797061cc3153c983364a62179c3ff05e54e7e3339420a70b19943368c4ca7070a2c10d51678b1e178c25d9166a6ef1a844218815108a51d4acc8c56a4ff14441e884c524fd4d6e41d91f7102e19249ad509d899242744038809102a2114a5c935a98c72164aaf87f918c6138a9b0c65906214c2640a851126b6193c40752e3a91a1a8296ed6851fd9251e2978946a58f1e0416c52c58a5e496a95fc5f30d160f942c782110b8113d633786672bf613d481d52bd8d125fd295ac52f31c94a962f191f6a52f17cc9d45291860e4eda947c2a519f65d728b3d167207d4a368fb869b0c9e4dba944c58f27511fae19c87eaa4b706ac72d5237a856558c88951e3899e126a8bec523067245f429f51d189a248e28ddc50d02525b3282cc52320b1466e06d9686a3331454aae51838a4662ea8bac58f2cc9077e22981dea2df18ec1d2516b8bca163c81993a8a2cf52c42d2515b8a4254528a5d1032ea116f62c785e50b79450e263946aa27f150ca994467866e119a89dc0dd29851bcea0083c529de210c3798840a26b02842a5862d1d7d44962a591aea00b019428c900504a5441631491dca1b7406c8878264a1730cd4c0250b5b15219123adc0570eb542ce2c08862a10308449e441f5847e07d2813c2b1059d408617c82fb05160222801c2110bce3ce2186cf15061a3c7a7a6c28b04393aa629494169d17163c3924cd599aa1b7a731d08105b1395e33f90fe9c1f0d7466a95fa9bab1a2416c42298ea608a26e6c1ff1a2d370635b82b71069366e411966485ef59bc269943285930b24bbc80c923165de417b928e9a2f20f435d88190ef6345a6aec201102a1dcc68bcc810b4d34562c686491a2737443024d11868651649238861109a157c3d097509a1f4bf49234d0d90da) (q (ReplayFast.packedGroup 6 0x641a177d9070d6e038c59286b5166e23a459a82ef167a12fc23b8693167617ac35b990711d21ad459b80e3164a0bbc59e8b35097e11dc3498b3b0fd22b3c13586b90ca6191c32786b30d362124420884b104a1df440682112cca0b6413d983303060d4a23bc61b0d72191c89292110db60d9c294904f0c82602c23085e120910bbe35b80e3164a641c3f48acf0c3623a4346989f182241941778b3b06ca084410d8cab0d5232921a2c4bf16690bbe25a909e84d71ad435b8b37320e038c592826b167a1a3489288e90fd2186c6089211159e54cc59d83652f8a084410d82a918fa4794320426bb20e1adc0718b250d6a2cdc47487e90c360bbc33286933012180c59d8ff1083a40b4135875d2f8a0aa4320984110c6321464685bb18f909ae35a86b7166e641c30d82ef0cca180c20e80e3164a2cd4474854d04d50bbe35b990701c62c9435a8b37166a186c4749211224a1b6c1b3826ba09e09ac2f0980a84d71ad435b8b37320e1ae432385290a862ce425f904481c71adc0718a76835b150c2c241a9966a12ec59940e38d6e06a459980e3167a194c0d6877305960b3406e899f03f61ad435b8b370a3e19ccc8a86c2835b1adc0d68b39320e038c59e86b90f36201c13584b505de14a42b484610c36603483242ef8d6e641c071975d167909ae41086b7035a06a45998b39320e038c59e868d07061ad459b864f0d5e1aac18285e1159e2cd425b826b05de54ccc45860d2cca2cea177c8070fc61ae432886470d6e1ad4294938709e65f0425884b30ad231e4675843b25420eb4399426b8d6e2cd425b99070d1a1abc18288070ce61ad459b86b904d6312c06e899f0a3e0bbc294856b034e44740bd833b322a3b140fd8c9e85df1a3437a8c8884d71adc32980db059a1de43ee895f166906b635b80e3227e2cf20d4c6b50d6e2cdcc8380e3167a1a3426986af022e49c2071c0e30d6e1ae43288647090a06a4ba1869f10861f5c8fd41a98d6e1ad459b99070c8e150c28d81a901ba267c0e28585096a2cd4177869e83531adc35c923b1669038e35a86b7166e641c35c8b330a3a11e40719475096a2cd425f8b3901f7150cc188d511109038e35a86b7166e2ccc23c851d11ca239c35c86510c8e036c9a29271093e2cd459c84b5078a342491696291086210442587a10df600bc3e087e1101a645c29485692f8215ac25884b308ee06b40d4843b01c61c5c38e87a301f60d141c3826b2c41645e35a86b7166e641c35c9107083210b4230861b301a1d7289fc6b50d6e2cdc28d99070a8623a4346913f09aa1edac8ac3350676283abd9c1372f655dee19f83232ef60e22bd3d7a702f5644e28696cca0271ad480959118b2a1a3c339988b0db24774c54902d31211be632386510df142262389088a1970ce4865590f8a52460a177c2ef10854f3e2f38e5ca44314749104fc1866a4f3a7dcc4d908413cee7e08f3b0b6e3ee2961c175258605c2c86c3c50b495f6e19d825c9f6b1ad4bed4e479f6a391aba9c2af2ea5642e35d864f0b55642623886b325a9639628b98e48b3f167c96a58ff8a521d72778c68f0d5d3b2e7738ecb0b763bc2c7ec5210b0563d628692ceb1d3036c25058e5897640fa722cfb51c895bf60e396fcac8b08fc19640438086591292fd25f24c9638623c8ff89c1f0cc41ae96091c1d6376be28cd4b19b179c2f98bbeb18b180c304828930b962fe15b82b114d950de96694369dbf3b543548edeb17753b416686530cb25282209c5f308253f9e2f38fe6b06b149425056cf8172047c8e584a0ad671a54b07c36d242151ceb598a47097628f2977c4c513e536f60ff96ce9a5334a46de414fa5de054c0a78dd8a5df01e40a68d4a93c7275c4e7853313c5350602e94729a5335040aa814d1a5144eeb079835157502be89d8d8d015e35fa89dc0a701523d827e7cd8f02aa3ad27e5cfcf1f953f861228d529fb30ffcc7e4fd19fa23f641fd8fe09d5b26a40948b689c7344ec06e92ee9b0f3ab471c91e11b0d3ade0c0818d1d6d34de02980591a6d62be33898a989e6115cbad58a786660c9ac52c52109413ef628a83d126993ed67da84af094e3eca7dacfb509523ef2c50d3dd093961ee240987ab0ff0714291862eb0f711fc013586d8dba156214ec38505390fb61f680fa9c6b011c0258e3481c300ac07043ed89520fb2c32c3e509723ecac31c58b032e160a3dbc6df0b0a03042c144138f6e104a99ec3050d224cf2c2cc21508b24812c2ac03d040d610623586409cb346fc3704e1f8d661adc5b14e1d8b3a08e43024e199c32061c0c0818d1cb1386670c817f0312387a70cce1d1c3160ee1999447847609824d3c51701ba4f8230bc617065d262e02f94468733066c1908398931326244c589a68b53163c0ff85a8b06b2b1c2998ab2b05b14b42958baeb047166c2ce93dca5fb4bf434d581986ba5fee19883269fff3fdc7ff94bcafeb179c2f889e4afc73b941108f20afc31acc8fe4e25830a063c71240d581aa013abe3d46f15895a060fe9680af7b190436d80bd21c95ee628c851513695ece073817087b700e41ed550d8a2a5432bd7cab909762ababd5c45f0c815ea633797b8a7d34fa427e57a5a1ca1902bc7c66b0c050386064815301c15d8e36e97c70dbd571e0b8817b0a3e5d9aa96d4ed059953e61008cde9aeb015c0298d7482b7) (ReplayFast.packedGroup 6 0x27045d283d10d6a2edc07186b90c9e0bb41998319146e2a8c280806504021064a9742ed87a604c43598ba507a23034361427183f20f4c09886b3174a0f4460686b5176e038c3dd86c10a362ef4138841f09e20b741768017075a19b4300832c875b30340719583075a5e3434794e4875b1acc0988af917823d3444242ed82621acc4e0892501c6581c9328a3700ea019461242dd82621accb9084d705b909c666c86b302621ad45db8923124a248407198730a06334409f813d0646110c67c86071962006489393910146333c1d6841b0f7a1ca43d49815095e14c462e87151cde0bb41388ca68f771acc09886b5176e41dc07141f987a604c43598ba507a2303435a8bb701c642e4bc9925117865c845de852903f22a8a373c075088b4d0c01d849e87b3037455142dd82621acc5d283d307a2335a135c4bb175d07e635986b502622edc071864703f2036c06e89c12fda4e9a0fcc6b925e504c6098868d191a038c329864f2d7207e425a921120ba0db410d965b07b107e607181310d1a5ae464682dd04d6194c30d8dc3313e42e490886f91822178419f836d07a6086c1ec81f9088a2d944da8615835607fc3ba44458c9e11142a5c0dd282911164de88e5131907e60fc8b9e87b30f4c54f8caf110a299213ac335274107e635c89bb15e60f44c5a94ed2ff104c66469051292a135c09880db07a6335c0c48c8d07a6335c64686530c8e4c4c657418987a22e8a098d051191a0b7407186b503121b041e9813109de13b426b94952bce33ac66b83ab0c3661cc8d68cf523223fc42228ce31956106c3dd8cc88263414464694950312038ca759367191a0b741e990510d6e1ad430d86db1d7e135c332849709e2312c66b8cf119ea60246718c7908963fc41d480c9031632ac6649141026106268288c8d292a414464680e3213e135c6258c0f0d8648bc0c48785062e5e320c4c61b19ea370c16e854d0a96323407186b32322338c22481f9002e00a40c491ad196a602427b82750cda0f4c1978c790c2a335c1b68f4d019220a41d486e719550626224804b0d6e1ad411e831d062e028463c8ccb014601540c480c904f663b404541f9991a303c0fc866d0cca16741ec820919ae327c89ac1ff195d07e630d8cf50892012c64680e31b86602411f823d063a0c5c1e98209014231e46658cd7193e028c02a8189019209ec0188caf075207e485d509f85ba038c30d86e10db6199c32e907789fa0c64361505185ba4144834c51b0a8619ac33284fb0bf61be2828c2dd01c6146c2a1861b0dc2602437c8317290541261008978991b0b7423c851d191a127c82483d705ba11e428e8c8d093e41241d9861b0881412616e8c8d24e2134c23c851d093e038cac6803f0fa241245508a35040230640329077137d412616e84790a3a323424f83c524e212d48249069153e165482850698c9e4d942f1936ea0a3412407182dd0032323423c851d093e0f1493884b50cea193c3498671057a5554532938d1fee17849b7504985ba11e428e8c8d093e00fc071958d0fa200641e29271096a1ae4b52937728021784519938d0b2a5542823c68d09a6147423c8db70cea608cad18671208e1402762c68d0a3a133c63e4c858a3a11e42a184d1306231f488391550cca3212646cec505ba36dcc11851d08f2038c6468501063a1822646c0e305ba36dcc118c8ca08f0c849084ec5b10a0b72646c41f27ba321611f980898fb150c97d87b70df13076c568ba291d312d49388b728e6718a4c0146f98a861b6a30bc725296209ca2f5c3d116c915b620e913485bb1ad430d82dd176209ac5b486b90e661e7440486170522190423085eb067e0e142b6875c8bd71ccc3ce86b50c360b745d8826b16d2038c1c481ab1372082c5ce85eb20ca135ca308cca8bd71ad4071820b173a186c399879d0c2e0a4432084610bd6178416e8bb104d62da435c864706de0dc44748bb5098a1be482380db0a521b6c75f8665218a181405b977a91d31ad4071836d15e20dbc1058b9d1222304410d8bb307a623961e888858422329a399c5eb0bc21ad430d891101c6194c32388450f021a745da906518220cfc1b68bb320d22bc230bc6b50c360b745d8826b16d2038c1c3838d067e06ac908875d137219a433284772ffd17ae35a861b05ba2ec41358b690d72191cc05863d313e0a442308bb5174e12fc91690470f4214a4a7b838685bb186c2f586650cd2038c399809b013e0dbc11e82dd0046185a399c7330d6a244444286e10a9202842f5869301c619949028a2f17661a54578865d2f266024c2089b91fe202d410880651839221639986b501c617ac1358b690d1a2ed44888647067e0dc4050846b0c7a55f4320473381c617ac332920504d6024c155982a8bd7038cb5c97cb0d6a17ac5da826b16d2244407186530c8e186c9088c11067e0db41b88bb315e20284108984105b20a448d945eb8d6a09ac5b4891101c6191c30d92110db60cfc1b880a123e655fcc2043538b3660ba135c0e306ba484413583530a8e1524071835d31b60cc43349819047a02840e9905086a709ac07183530cd21994369903b08ef168c3014353a432038a177d04f0c360e84431864084d7038c1ae875c81c7641c35b80e3164a1ad459b82ef1672150c13581a72f860d4c370836706ca146c36d866709f611ac86243538c36))) (q (ReplayFast.packedGroup 6 0x744be14ccb81c620ec8fb88170c921c92664cbbb1a0a2eb20fcc1f91666038c1e88515199217849e984b525aa11c459a4cc98a2a038c6e68a7683f3033459e8b3319922ccc28a83d1167a150c9b381f899932ce4ba185f1196b14541e8927f0c92192c99185a499634664a334cab81c625e44de8ca783fe163c15795492931327e2c782b70d1208442f390572ca247aa646cc110f0a02548674c7997722bd4bba89bc98e30ac40718bb9175231769df877b0cb5316e9df8c4ba61e50aa621c4d52dc130961ec8bb898330d8c3f54c0fb1ae29da606c50d10a6435409493670f0a14a419f93613225249620c9872924358cc8dd48e58bc25a8c5d948858b2a5eea2e7c5090b9d217e1a0974c907340b4bdd48338a5246ea414c4bb15dd138e2fb83072771033606684e30d1a19cc30d8dc3242254cc1b3836506321eeca668337054a387490b87bd0a4e479486d910f23ce5094ae347bdaf9647cca5a47bb850e07cc18e985289c703342718b9d0a162ccc30d9533063208b43469211067e1eec1588a968f77038c96444e389c60332394c0b502ed14c62c782b70d1220e4aa698b689c70f44346861b05da627c90895330bc20cfc0d18319045a0a1c1bb85310e52204c27190d523162a6a394c3d11cba16b40ff8a9e8a632cdc59d8e5d09c7206c3ee93fd088b12d41a9c30520490c668d6835330110bb69b3878503461884349859530e65e34c44901f063a108494c94ad2f76624400c82a7229e1afc89786408353602c222863c819b06a406682ed0d2618849b38785285a0d940cfc59530e6622480f819f08410bb61768b9d176a0f445d9851522ce2e9a176c2ed063211d45cd43ed8bf2602a18cc7e915da0adc5d18ba10bc6163cb13861b01c620cc40c8c6f0bf25f9c0fe8a2a85db1fa407183d108e60bb45df8af70b1e0adc34498cd316d0bb63f4861b0be211cc1e8850b01c60c6457a82b70cfe62dc93f858d1772180c20c8bab050a12ec3ed87d52ade1f1482f8129085a570c17689bc86330f44071858f0cf6459cc5b82b715dd067e012924e819b038c0668b9d176a145441d87d9050a2e9a066c50b0352038c0668ba30d761e440cf8ba126ce61cc3c2978d0a52106419f822d20261964187419f81c662f2066c61b0a160f4c1e88473063216bc349859526ce61cc3c2978d0a5260bc20c901f063a068c14384e3004652b4c4890a506ee1fd40cf8cdd18b6333463882d30fb21124066818707da4ff218cc3d10c36142c07183190bc218f423085030832217a281c61b0c7a602c6e18ebf0c064674332921086330f4428580e31076557c40b8e5d0631111634a93890887467436d41a9967a2cdc59983d103510f662f096a2835306a4aaf43ad89762cd218ec6672eb662a48d74319977e12ec5d542ed88c214a4a1e4271866e0e920fccb3b22ce2cd2098c33324bd038e35981310d6a2edc0fc851d08f20bb4ad184b501c65e345e08aa304e2134c5e142718d72178c9bb40e383f21acc35a8131176e0bb4ad184b501c609c428e86b904760c7451b917717865a9455142ed84e20bb409886b301c61ad45db813b138204fc0fc851d08f2249488394d5146e019418c831d154633e4100958d088a306218cc6b30262038c35a8bb704e204ec17681f9220e535451b9873178214a44e081270a3a19d49b48b7108f21ae4323864f30a245dc5de8bc3035656742f18739208a205c25a92530b490bb609886b301c61ad45db813b138207e428e867526d22dc419f8319064661448bb978d177a2f0c5e081ab0bc634049bd42718d6604c407186b5176e07e428e8479124a505c280841f2b4612d41388aa305da0cac197957b0666581c57c8a372b1a54ec1008c9517861aa409542ed8d6604c407186b5176e07e428e867526d22dc423c86530c9e08b411d8a37040256943b3967c84e312d435986b502622edc0fc851d08f2140420e941701c619d49b486b904e20b749328a3715465a945e184cf04490b7633682bd22b21812138c51d0cea0b720fcc1310d662e9435a8bb701c61ae41e983d103f20eb4138866b0cde2ebc17684f930e618245e0831d22ce45dc5e142ed8262038c35c86530d665ffc9cb8aa305da27021d6c1310d660f4435a8bb701c61b0428f89c107b213c41d6841b8476569c10a43d982621acc35a8bb70a3e270436080e30d72194c1958aa304760bb606e8a3729da4cba138c1310d662e941e88c0d01c609c417689c129aa0eb651b8065184a01d401d83d918850bb607186b302621ad45db8335027642e4bc98fc124be2f0cb908aa315f254ec51b42718d6604c40718c0d0d6a2edc92884fb13821064359813101c61ae4327922f146e2a8c03282012a5d07e609886b3174a0f4c35a8bb701c607e43378baf05da499451b82710d82146c28f832d177a27041168d0500ca1f6c3b49229154509c607186b30d6a04c45db82ed0cd62e941e88c0d04e213cc30482dd862e1b0a138c66f02621acc5d283d1181a09c416e89c085db19ac27c83230c110b7666c86b302621ad45db8baf0cde038c35c865109fe499420c902d146e333c03284a52c7210ca138c6b30262038c35a8bb70d7204ec85c979324ca2f0cb908aa32d4a28da0fcc1310d662e9435a8bb70c9e09c40fc851b177a0b7409585e10e4a206c3ee8d05175d07e609886b303f2) (q (ReplayFast.packedGroup 6 0x128423786670cde11f4be58833067e432480b81a7052216142c5854908d651ac8bc98df25320ed2929d8d712f1494699d8baa9067038c3c286df167620cc5d9523b8c3618f2919d36b09d11eee3dd83189223150c48851f7824e04a48fb8bb4a45b44143498838a3f71a541808cd4990b4d140788c849feb3fd424d47b78f6e1b6a07dc52108f203ea667c513199d47de23c9830a3d7267c2898b38a3cf267c2868b369f2f14647cb51c98346580c1bb43b5876a097a7cbc51113750e5e1cb976288473e5c8e48425084636228e4cf810852362a7cbcd8d1f2e109c7c151b3a60a5f128d7d767214a46762a486dea25f1494938849b094211f423d83d7225e00fcbd35169967a32cc41b5167a14a617a8aac0ef0a4a0714268817b0b165cd4c1a514f88f25b528a0d71b07ad44fe32d98b70ef60f14c7490eea26b038c57a865b15dd44be02183d6a24f2b3c507953b14ed443e54e98931461436eb9882faa19f585454e50c1ab46441a83bc511153932ce83b8aa0897f2ee425f8baa858f0b1c6595077840228d2828d3730372028405b91da99c7066cb0644d78a4a50e48e880ef09a20714c1a858b0b0a00fc9c392c2819b135c066835d31b6338c81cc3072c093f9e198835d31b63f9c154904f247e1b74370866508ae180a7f3c3a1039a48fc37090e50c8515b61ae98db0202530c2b681b70ade48fc36e456d86ba636c08094c3036e48fc2b693190cca60aa2b6c35d0ada57ea485c9bf097626da271d1d302860b14b0044d789ae138c25a8ce327a617844858a9703fe038cb118d169217242c671c4d71746635c54b44e389ae2a5c7f384e301c6588c41d9053102e07fc6719525174259dc5764fe789c6242e33980cd2f26135c4da890b01992e9e05a806e92172d94485989f0df22e9c60885e114562e842c78e3980ca2152271c4d7019a2e8c71c884309c6038cc8244e3819a135c5d18e39108a210c48580e3101e3ed4bdc84e3173938e67fb936515da5b745d04cf5a61e16a2675c1fd28560a5c40e87571fcd332634696b90c36370c63892112a660dc46644317862e0c625d3c61b04760c64a9944d789ae588c5d380e31076205c3ec8ce319ea17dcc4f4ce38bce4f3c89a8c6e9993154404997690e21152e30d823b0a9530960718e572a623092655caf32dba2ee2638c61b240a08ec3368665235a40e42d186da974f135c664456dac5e1b7226bc4d709aa4f4c2f0905d2fbe15b4066868d2f965ae41e9975d0a52150c2a48c7108e211cc5d34c718a2e0f44638848f0fb61f7c40c877b0e4a397432b82cd153d31c610d851701ba22bc5328a9f153602841088e5d039e3a8c409814d2c9915b606684d70ada26dc23884d52fbe4174655898c8adb19ccbc944d789ae15b44df8aa10a2e30746388bac98fb2efc8b48af698e303340c48471091e1f7c3bd930d134f5acc57b456d89ae038c28a880f1076210c82987d90ada54dc1428a988adb0a144db454b86321b6a26bc0cd066a4b6c0e284e30a2a135cab981890a46038c2a592d501b612d48ed858b00c611847de44d7819a0cd496d84e30a2a148c0e280e30ada5e4c331865d2d825ae4be5843d014212d497980db186648cc26b456d953632bc54c84bb2abd152e07181892941138e29185430ade4fe492242efa2ba48120fcc201134d03360fc82ef0ada033454b84e320da2e821c7c5a7304e2072066c2ef0ada03341c786c10d1a44946e18ce28a630c1c1d2438f98e20334177856d18fa335c346867303f21fa4c4f86c3242264442f0838f204a12d4675858f0a6226dc2a58a9899d72a7c4de82b103fe0f4471c453188e207e4071858f0d0e14c415893248a630bbc0fc80e3195e14c45324ce3860e63740478ccb839a5aea2b6c56d18e20bbc0668b65136a1a3407186f924222e7c19f93068adb07e463880cd05de1a340718dc30df24844608833f0ada332c5b39307136d332e66b84b708e2038cab34c7d8d1a146c26a8c7c98e3033417781f918e2147c485925d1456304454b8c5b174131c617780cd0d1a4494638930506720c1c0e1940506ce5aea638c0cd03f20bbc37c851f18e2143c92e80e31b863044665883b102e1f64a158cf49997143c0719619145931c648a8c110adb2ea454e847118e1135e51696a515310bbe06682ef09ae332cbdc856d199b333423490769997135c6718cca89af135c5d14ccbac4615b65cf8ba301c6513c5cd44d781c61be45cd9623289e2e7a177d0510a2a33ac1e980cd0c36370c2b69077292a135c17790c11996062451a89bf00ca365a860d3f12b6e01ba665c0e3199620ec2f085e30fb25a8c67a42ef9b86186c19b92172fce594c431846d016e0bbcb5d93fb218230c42fc91050b2a427e81685dea0ef370c2a1875d2fae3332828c0cd19d63d3619c851f0c36370c361865d0cbe449490886db0c065f1427b82a9038e61c4b7e985f30ee1902671c3390a3e338c3614ceb99d6332628a949507a2038c41d92d50fb2192c9048cc88adb027c049809d0ad933d65dc8d05175533c630d875d0db6199c332869509fa49bcc044ceb8df20332671d2fb0a86198432e8c41248933761428b6699b328c4a278a2c8df3186c2a186f920d21d743338695301249bcc184cd78a2e143c4dd4cd1a39213fa2cfc67d08e20adc2cf867d23ed333ec6b8a9c999b) (ReplayFast.packedGroup 6 0x476a490c61519062c9230ad74b06825d2457c40fba13e4772066c0cd01f6428c30a484f84c240bcc2a461581f60334427861509a6411c938484f81f6185466480fb019a134c30a868d0a42370c612461581f6033499e8615019a03ec3468921109e269a490c0fb0c2a24824d3cc890c3648441bb809105025e92490c68d0c3648448e495328f77186c3dd92108c2b03342908615122319d426b833d0d85185606680fb267a1852427c54d28c6066ca0b4615819a03ec30a868d0cea134c47992712e3603c41eb4615a67a2444c4b8c8d109e248457882b7134e2da45d88a9b068218524d3c9a7166d2bc65328af115de0ac49df84750ef644d2427c84f159d303e2a88c88966f31e45b649a78252038c9708c9f08ea2d9a488c521099e3b1499e891091cb1a3430d92112a66068c472492181c6267c4de8979136e26e4158847518b924463468ccf1912239630d8dc324220c6414387bc909f038c59a8b3714ee2cec419c475194d03ee06683b501f60cc41ae891108ef186c908875d0cd2199423b832881f703ec1da80cd10662eec655884f12421b045508cb3167a0ac44df8513146a019430d88e5176a11e441c8bbf0b1e56943b387c32452094c1168291235a190420c950491cb1fa457b8b3d09b22392490c0fb109e26fc4198bbb076a03343f48af7167a62145da88e585da2efc5d6858f0d1214ac23a9056909f269c1da483381f62cf448f83b5019a213c5d68af7106626fc8fb88e512422ed42a1875c92431e145df858f0d1611d4c7f905691cb2a8433a852100060cfc8b44833876a0334192c6750a42413207dc3b5019a19d407d833106ba082c419869526ba50b4a8b832524d520ce1da80fb019a0d743c288e51222082c7cb80e310762114a77904910652446198985091cb03341da80fb06ba44a4a78867526d21414198985112221e1407188330cfe43fc2f08fe69067038cc5e8af481f70ed43f4883301f60ed40668c0f0296239466c89210a2642d483c80e32b7219fc41c90cf254a412283cca2f0a3a41e285ac0e315e2299450084790a3a5ac2490d8bf1072248266cc0e3166e2b3c53b91eb08f2147498b48e5a60a033433a80e318a6000c59b8af10a0a2a6c72b86f311c9303e1da883301f603340718c0f19b24c7c4bc89651f2e56e283cc0e313e228bc23c931699b32bc47a6898c981f314cc4b89b890670ed43f48832922350b431383630f0a4d7497491290bf2479485a4833981e038c41989110252143466c885321aa611419f87852a6241260718a9f2b7228ca66cc0e314ca4c045004911906603ec1da80cd01c6244466c8965137625e428395b899b3142c06683b50672244433f80e301de6124897492194622ee4a7c8a9c922319d4bf7898c90670ed415284d9190903ee1da8cd9106603ec9ae8911109d03ee066904901f619d429080031072248415b820119be41e45d948398c361a4c2ca883930e541e623c854330621d74093833f106d24864908a9a81f7612c5328af10402150c07d9367096a2bd42f192fca09319d42908003145e24862a1915a90670ed43f48832909f50b4313935d0a920d8c3c286952f96413c8f995c490673364066884f0a4219d41da8003106641e415b9305209204a449084751532080466f9251106d24860668521076a038c490915b09a2333c2a3910f8bf2413cc0550498c36038c4bc89b7209211d49d88cdf0b1a48b44de5079b096038c532898d15de0ac4100847512422bd42c796a69067612c07189f112ca28b45008475124228cc2c785e31066552425a88410d3533660668675076a14840018a0f14ee080466c8b370a864d9c9ae8b3b159e41de1578cde99b329dc0668b350cea0ed4290800308ea283c10080e30c361fa456782af2762337c2c6922d167532ae06683b518a60a94642c2ed07d931f634a935d060244942a6904f3051269e98f80cc909f135c06643b5909e0ed406680e3154231f41058bbb137e144c35d877b190a28d4a9389a6990b2a846388c7d923e038c2908c8509a232ac5d68bb5184a036c23a86950d2631f2655c52109a25f343338c24909f0ed4066884f177632ac6598aa1167a038c28892fe99572a84c4b8b3d01c62eec4df85130ea31d4435d484f819a0ed426884d7175a03ec4df8bb5167a11d4071892125110ed61da884e984b333c66c49158f0a17e21dac3b520ee033448a8c251956635c8aa4cab81c6178c33d910f0a2643fa612c0cd0416494a48ac67501c6625c91785050d76203c3d0884329de494c48a944f24a241e248ac915184a32aa8aac0e3153a49fc54f513f8a4a498283bc3b5019a19d4290922f181a3214c6b80e315322a6c4bc867d0a1a4caa66cd6b90879333e2a48d50981b0cd48aa43b5876a213ec6b8a86906719f4158858f0bc644fa3d9d367109e1eca1dac3b51066303c60698d720ed1bce2c7867b0de5303607192a125fe080466c4833876a033407184d709a203ec6678519101e210ca778c0f10664bfc1008a2f181a28ca667c0e312f225944cf90492f2e26e21dac0cd076a497c66798d72543038c54e944f153120ce0718832a4ff4cec983525fb12e494a1dac0cd312e0ed428c9252876b038c40788430d761dec06684d101f6625ca779253181e0ed406d90ef10672a6c6068a9e876b033426880fb0a42625c33a80e32f9a)))) (q (q (ReplayFast.packedGroup 6 0x2a840e5852306722bdc1a780db02ea049c8b491292ece43a4a128172868b1424239969921dd09a60b18269177603345e18b3d15ee144434292b5175909a60b18b3d15ee0adc0668bc3154209a44df8345096a10e44df80e31b962e8a1a2c163019a2f0c5508269137e2cf41a284d1087314845b78af7069e1a140718c25036a33245da4345937e2e8c0c4843884d3135c0b18ba316de2cf457b851515420adc071885323fa41bc86a8cb301b657fc093987e836b4324b42885c82c706d407181630b4209a42e786fd096a2184374834510a232ac938877101b6214c289990290a323a47624345868a2ce2374c1b502c6168413485cf10a20d3c374915a91d3038c612485190a226ac8f3485190a2038c4074861836a09a44cf94b912f11bf60669247108621043c486fd10c20d3cc228cab02522bba430c86118a6449a430d2471086038c8f3880e8dfb491c420899f24ce14a48ad8cab1cc9173e13485a1036a173c48586fd2f720adc1a7867f10c24b3c3bf886506a22e6a430c4bb10a21dccbfc8a9890a3210c414c5f121ed1bf659985170be251ba2e7c2690b4206d437e88290b9e214466b8513173d214633f88508b9f491c421878930de08b44188127108219fc1a792670a523ff42e7851b09fa11bc68a8dc08b9f038c2e7880e905306d42d082690dfa491c421877316665fe453b46fda48e210c4da80e30a7f145440742698b4219fc0b181b5019a038c59f89c104d214fc5de8513265514fe0668baf0a7e0cfc06689c1167e456c0e889ab0a5244a45518bb70a3228dc09484752d2e549a29fc0cd175e03344e08b3f22b626ac2948bb70a3204a423a95f484d303345d282b71382038c6e58aa282c706d4066861504d220a464181630a7e34047f584b50cfe1bf466e81ab10c214a4669907517622194938877301b6640a430ccdd03560adc33f886110621e2c3c8878110da0d445d44861824e04a4a0b8bb08dfb26ec578856305c114fe92388610a7e210c420884d0f1232ac3d098451cca04a45b495991761058e414867f019a185468784b50dfa374c4d481630a52334c83a8b6910ca23a43b980db261a2a1a0b1c52101c616142c18163184a2da26e9c4b50a4233740d38dd295e3396c84184a7136d1bf629080e3164a267c57881a70b0a14a483a85190df92bc672d8af10a5243048f34d0fa48e218442188410a521e246fd8cab308a3ab443085290a42343a6fdc521164a343ea6484d11ff5320e06689c10cfe038c28c932a9053033430a8af9159e263456e88291fd220a425a86790a42320cba881a70b0a14a428c885c99071e6c28c92ce905321848a58529034e06ac579859f89a214842c24269836a09a42cf8829019a18545b980e32f72320a66ec5f12205320ea37880f202e17844328291210a52f2578c0e3219120a613480cd04d709ac5d2459f84d220a4576453f964a267ca658b3884d306d429f80cd0c2a038c578924710861e2464188310b3e53241348151101d167e07189a916ca145c2cf8b669907038c5998dd7133d2bc606680e3167e2e944e085170b3e2eba29fc0cd15f22b3c4c68aed0cf2145c42843ad8672148c0e590cb0a7e4edc92181a3033650f4c2f8c5921b106d61d6931f03692bbe1a7924710861e2454d8d0f2a76462c0fb8c83145d06d657781b515e23374ba194b928a1337657781b515e2337492388411ffa37ea762d4b9153537ee7cb951919cb52e454c4cdd875a2bbc0da8af10cfe2ce46728dfb067e33726fdd129224d339659c8b33034e43e42978b3495e30334b908aa303fe4f0a0dacaef019a038c57c8aed036a2bcc923850f21f92bbe26b83ad0b422bbc578834f19ca12d42f8892099cb19fc67294b9152d33962f88cb0990708b40b94af183960334578833f2252283c5b8c5f12bb229da578cb3316e217c45784b718396148c19c924710c2210c29487c10fae50f423083d10a2a10d4b5e849095df033459f8ba50be22a8c0ff8ce48b43033457c8c83159d0eb6066861515de0eb45b88dfb1d8a3ffc15b867f019a038c7f384b501de48e4938846f219e3fdc2d093d49fef4f8c296853317513f9e0a582689d8b135c1d64dfb819a185457783ad16e2135c680cb3919bb47d459a4b71819a2cfc5b884d71a0214947fb8dfb1086069c3c4984501de049c3178a372a762a8a1d6caef019a185476283ad19ba3f9c7ffcb6b23ea2d9a7f3cfe7173e47d45cd4fe7829609a42628f97a9722a7266ec3ad019a18545778ec51f2e2d945b9867f0d3e210c3eb8cdc9f2f148c0a581c504d212d46e9c5850dd314a41704269856e3fdc9338fff2296374c421884d08961e243d0986f2ef2444413486e8875b2bbc59983ad0cfe038c9904ec5819a2e947cb8bae95df033430a8af91d8a135c5768aef1f2f038cb7b4ec595e647d45774cc995ee2dbc6558771056e33240ab82cd154132ae1a78ffd21aa20bc2948cab3089336629693b49993396c3c385291957049ca0b4c9f8a5a396a4d5c51d08f2456c26889ab3099168696b85a12ce11ba605586e8984b04a42868c24991b60dcacd4c8983960402641d4b914c931e60e2817498bb1454a374c2590a643544184b3783964be48be918295e312d4ba18b3f1243643c9ea45cf8b9e24844da490b921626d2490c5170a1a2e7230ac61512422b724d3c1c5223a) (q (ReplayFast.packedGroup 6 0x3f0c7ea8fcd08023f1a201cfd11fb23f242018fc49fab101c1fe8fd48787107c1e1537ba6f62f4c28689caa9435edcb8c834306922b42a4ccc09180614bc5f84cb3ab4632caa47c3f92722125c04f81f2a9075ce430154758046147420f955c8c5b18b4370547388ae181a2e6c5cd17fe14ac5f954678b9a3012622d759188a54442958bf4a8c30f3c7b94e059c7a3ddc16a8f268baf0094bb74227908621243b28755044e175c129c06504a5175e51982111401039606380e52ebd102620485d71c09513e1e7964aa87314941e94c8d8c3261cc646978c910b1864442541b88324d4aa0ac519101d182e816860a818303049db54058a42000a9fcd3f90b6a16dc7ca53f99e4616cc79753e38852363a305d2b10c154f7600c83f4a76b1814303806122b9074e0e9923e81834ba406053b186ca1c427fbcff727c660b45de5395a3224ac4a99538d903e1f529bdc5170a12276a9bbcf951e5e16dc7d35373879e5954a3b47538ea608aa97fc51925fd474607791d0875b444c14b81fb07594dbe0668aa2a6d70f445bb5365af2a559487753638a32142c4c95361960a145c4cd50938a2a424a4cac9950a1a2c429aac5112bd5315e34e8843108a205462b41ad8a3606b299cc655091d4cbe25d8cb0a657131c65841c1838230ca2f5c3cd0bd54c9628890fea33f467c89b989d01414c865218a4d897629324a2cdb712894c6698c84c709822a9298cca9909762a5a98bc4c909822faa989c9c313920f944da5301a23a473413252ff8a1625fa07cc34701f20b6a2d0c5a112f10e6634983990ce1395e28c8e56a5fb147491752fb866a135a8e8c1c50a460cec0bd806d23a213449b19834a5e7084454852e183fe07f44f74fe99fd22b1a96bc3013051058e34c8162996b131465a52c9866e5bf2954c5f131994a9633e9512a5431a0ca9f509d8bde4272372c6470dc933b60418cec873319a41cc4c438a46310a20dc333083534de02a8d3686a31a0c1a851bb8d6e46ea947c6b325ad0e2e289838a8f9717c43e551898a32462202dc05b31b11ff60c587fca5130f2c99c42478522091a676c08119d914f6223853ca4ff048cc3352678a32626a92fc6b725fd494ea399732a4a35824b0d52439f123e4c1fd8f9e9fcf3f9c2629508873319bc1cc983084d709ac26084c7179949061b8836f2551033e0e585232f5a033cc2f5239866a05ea09ac08f026948b628a8aaaa3fb04ec48151fb8ef6549a8fbc0db244147d628c851512f5350e7598d4308523aba8f3c66f2ef93ab619b8ead02e52cb689b82550e011f363e68b2c8b9b1734296948ea3bb2f7c2628c04a393551c55551b78a2229628cec5110a2a2aa28c9c515160933f6288851515fd071e048808f0126071c1c08cfca2ab14648aa517d8a2a542a8b4c6550b5545562888994a29711c4c795135855e0374897c3d12a59449e0d59112a20714445dc50fd854a15b287ccead04b9433e1ac83a0816702cc13050cb8a3225e2860ccb324e1270628c89c08733150c1cc86de89c7067427150b582aa41ba84fc6790d95424e2858afca10b0ccc380825d04c2198ca04916c87b34c141ec50838136580a83cd0490d2a148472d84d10879415e9c891930db5010601e804102f541261b986272711411e291904c9fff1acc8024ffba7ba5f327f5c52108be49027f4ca7f06862a3a7f3d4e1138d3e5e0d59728889f066c2274ec5aca6424a756d16d04c139962958c0481835f9c3a580c108cd396e34a8375233937ee290867501de071426884d7306a162c19a922f2e6a05ea6e9d3050bc206a630d81a89217242c7e0457b867255aa0dbc57b011104d60db83390a3e04d46644d0f804a0902680c1b7073d07ce0f9860699bb049401a901c99af11b443180c30745188e26881d10c45334e9109847282d33269aa985e996711e428e955d019e1402641c66b09f5309619c9394983b023cb1e4bb1866e4a3a5d4c67508f219c25cdc511158d2da61b980a095e30da41b580a087630ec4af64aef84ba615413049bb88d202824dcc0010dd526ae00a806d2b8d267e2bf863c92cb61e424d490baa9e4e9a474d35d08be50b2430c2bd06ae52aca8b48518a1a5a1a2e5c3570b951d46875926d22211bf62a0841d09f51ba61b68fc08da30d8c8fd465b8d66429a2e7c3332fc916862898a9c887314b4a1d8a2e875b056412943458a322592188c5190a1626e2134c0cd01c6058c5e18af7167a09a41a289bf075a2eec289843906222ed4655885286230d3cbdf852d02520c44432443982c62bdc59e8269068a26fc1d68bbb154203345e1834f1746506c5d643ad937e2cf40668bc3075a10e44d58bb488730d3c28681292d1e2eb21d6c9bf056e038c5d18517154230741d68cb3236d0eb61d68bb50a360cdc361865f0cba198455082b7069e1a1407197f90ee21dec7fe877d21aa0b64418820d024e13f45d6852908e2196c3688bbf0c1a03ea1d6c2b70d0a038c094847310621e2c3c7882b0ff2163c1d691f0868b09a40b18b3d06720d145dd931d15422e8c28780e30ea10eb64928bbe868b09a40b180cd075a135c1a243ad97862cf41d68aa10396148c19c8af7069e10e48b4812730be31640ba90d92da510e60e59129281219846208381050e5e721a2c16317462cf45508bb5087206241a2443982c603345e18b3d04d2) (ReplayFast.packedGroup 6 0x4ef2067c11b2d02293426880cf19161b946598d5d282a261a659c843188d322e26880cf2d021b944b88e571419293608d8a4d191632cc99b4a4d941a290c33f8a4d196132ce1e88ca1b1262aba645c8191092311e34e989328a930be40a8d5d185e16b208dc11b188d313e26880ce988f43dc4218815136a576499b8c2fad7e32ba612c3d10b5926d6c6b857ba8de14544f9426bb1ae47d202ec69925520174b4090e71596624c52e405d80ba09ac4cf97b50af5267ea3798d72b1d09ae1358699133e5a044d3c5f91ddd267e02e84d10c4614843e7d0a9022e128234dd8d728de14644b140cf819e2cda135c05d0237148433a84d126d2135ca3798d725fe32cc9a2405d8be20174b0b811b201209ac2d68c6f2392477487b88432bb21f3c2448a3e84d736f40fe81ff25dd04d690792848203070c080411b80ba046c34c869b026a09aa34dd6170d36210c40a854528ae1ad432791530f5909ae19c81c3074a17e40e1812304d515e62a2946e826b147cbb981348a8b635c8ce426b9f46045cbda8c24826b0aa409a97f1209e1cbc32f95a6823717c4a87961702364024a3791dd2d0231ba113c1ff20ed046ea8796170d36210ca36881523325542067d7b5022e5eb202ec11b06724b6c0e8805d044e12d482c918308d611a4664819d1c2e033c8d889a6844f1a6408d85f92552089c19c8523188d089e19c9059230633cc80d411b80ba151408d86992552568a08dc69900ba15140e883d32c2e4aa42fc826b229a1a6c99097c90af20254047809d07ee089c627857f0235089e0b1822706620d64a2042278d324aa44da946f044e5a2c55145798bf25f244cf84690af249fa4cfc1d1133e161c2ac845f0c79267e4cf861d0c8a15e6982904e8a8b635c97f426ba55217e49908dae80bb017434c92a904d61a6428d85f925520ce462383390a3633cc361405d8d320f4c95485f926420174135d6ef04d6576498c405d8d3217e495481d11b5e01748c885410a8a15e46178163189f048c9214c2f8a3630bcbd498ee985f0cc40e881232d7501760e8851b0b0e11a402e809b0436046e93f811b1dde3314784984f02225d1208dc11b236a32846178c8b319e313a02ec05d209e5f2493f405d80ba018427f4e178662413c8674daf9f463b247888daf2816055408b8e16abeb005c10c5321974e4fc4322514dabea453442190f726425ebc99b881b103a1f743bd952713362c14c728b0eabeb585c34d8843229b205472e85ad28de5a2c56540bfa29a02faaf6c515098e0f2c97155eb866a5792ae3c0051315303660684d6837b06f42c54a538d6a294aa1bc69506660db4a1b95e4ab8b62a4301431d863a180a838c09f20e1451e19c8301228d40863359020ab8749aca8b92cd2b8556de1808466977b57dcadb8bbc8af714942bd4cc98396148c19c8cc8ab8752a417a51ef832e47ba8b3c55723865eaa623c119188d033e0e58523019e459a993c301264d56de2608beeab4f10743014cd586c61a5466a55a3a8de09aaacec0dd2d325fe2acdd2cf14f1074e1ae833108ed06fe0df81d2aa3b58d4a8e461595a618541f287ccab1b1b04132557fb1aa00fc3e8557d8a3210caabdc19d01413d6e7718f1f043e3d6a0dec1bd039e1cbaab9d1cb01720492ab5c5192a39559626393fcaabb146c27e55558bc23232aa8d55117bd0b9e31f91212a360b9aaa8d42b148554060de9500aa9f60ac05054b780d652daaa6c37516d152d603a806f002a52d2a33c61b28ce46b2aa4c5f90c7d551e08e9500aa7f05c419186dca993186c34980fb8b2a03ea127c24f2d52550a9c8c49727211b5e36b86d90f79152e11d94c90a9554de3808142a7234e44303553196b62d1c25b8b50aa5f203c3bf986aaa5b1a2410885e72fd650aa319c3650c65544e15b8e62aa23024414f828721f141a610f82d8873311e48348398aa17146428589daaa0b54144e18475138954260fe94dcaa0b11cc23889cca9f30f44c5854f783561e1aa78d4f1161a1a1c58f54f18d121a2c5f84ccb99aa0d9c8928ccb31b953b60328a4aa9cb49c4a0b84b52e7d538635a86b7142953564f089cb096e274aa67c3d117b1530e31498a326ce593c11b94c2a20b1a4c2ca9367315e4412628c23b18a1532e28c89e483130f340c454ab8c3652ac90843c38786009a6e2cd331b8a01e25aec5030f762d74a64c6653011530e2a48376a96b023c0a046df8c0a181c2cd8420828b05140cd819d0dbd00eec6a803b0fa152ae8d286da8da71b4cc178602a91f14648b554838e5e18121e1d87b07850d569da805f22ba0d54013546789da1b6a946cdb72519518632494dc8b7f163c2df4b5d8c36602c31e976f004a31923ddc61b0f761b6a4d0c51516851c1e5ae89a10e0d4306ad190c0a4b714b492d53858d661ad4600528da2ba2ea2628c32d251a3142963cc4101410dfe193837f251b0c9c0cd832c8c174e1430552279f5210147d64fd9a56261a431e4fd587fe3dca5a9c497291e00945a949b587a226d21bdc37b07ed3f467ba946126253f367df83ff1f653f0e323928c9e6704ec28f847f083e14025c9c09f299d16ce2da85b31e65121e41e922725aa20642434b5d96ba2e4c1a08b1c988f5ed408f817a96a7166ca414ad395a62d4a365c6850d964b1c4334ad3988e0d3c5698b288b9b1734a3344038806))) (q (ReplayFast.packedGroup 6 0xc76335831c90e3134486043519ffa1df41a8405ba80e016c000930a80b7016cc6a866d003226d23dece5b0d2a48fc36d93890a8e2da202dc7d131aa499490f940700b600540cd814330fa61642a0841d19051bde34a8e5b0c36370c3de4543a43e4254a03439185221bda192c065269109ae1c889632d66258c1c882bd0be20c9428c850b04d6150cc49887128020af401d896b12da1a5c52c48718be2624c1e683450cea141491745438a3217c44c392ff21ee210c40a854328021694679858d0d2e2ea22a1c3cd12f10c961c885f1064a41dc2f8803b18ae0f1466980db2442624ca378a53215d0c962f898d706490e46c6b8390876b1654b95439192e2090c84b89630be2150c1da839104d50ed62f8909712e2090c2a1805d0d32315c1e683b48a8725d419285430a0a146497f887310e2261c23c90f706865c4c421884d27aa211c3c487a10a52112c0c2911109fa0a6c14a81270e1a5de493b90cd057208ca2a1c6b728de30ba1c8d58f25fe396cc288543072125c64b185f100ba0cf4c6b89710d2a32ac135869b18ae07f41e889f292e3635c1928675219e25c2857d89328de42bc87f50cfa8de14143614325a3ea51bc1928c5692eb25d4c128a84a12f01742f898d712ee29d428c86b721fe19f454547bda0921ef436d4cab8cea62143dd496380ba635c86789632b1e1be497f4963a19e146484b98d70be209ac97f8973130e43dc1a48841109a32ac3d089752a8600ec4b150cf8be2315c1e6946f31ae4dba399c7332985425e02e909731ae14644bb5097b1ae425c33f90cea21f5e34c1b94c8a19f17c402e869b18ae43fc0fe83d10d6e27bc544803b14e9425e02e98d714c54216116971ea0ef315c1e6946f26dd315e62b86490c8e4b92827c5192269413633584fc9caf132472b5033903248aa804c9f528562ad27e1c09b050e520a764c3cd19c13ab635b94dc9caf4d6c1e68fc29c2f0f345d04cf38a32260a669d3cd0c8e194c84b4ccf8b1e54b25aec5e722e907d62ce81f493d711e4a3a41b58d6606d20cfc619033d26ae28a95aa934f1a0c95a443d999e10f24a3c08f2109245628692328da70a9475645d7867626aa16ec31f05b9044e08996ce87db1a0c4a3405b816a016a1c8d41726f2334a080c3cd2801017602e83ed07221a642eb82a525d251fc080836706ca48fc38897e70d2617e22ebc05d0c36245402e83ed07221a641ca8f4d0bae0d7417685f88baf3d3419c81010dba1d7423b86650da6175c18c491580ba0fb41c892f90a460ce434c81bf19e61b0c76488390cba0d9cbe5910e87db17841cac5033016186c15282a1055218f486283670dba1d74334865d22ae153481d8b5c87230e4402e93fb072a0d8c9ae88e9209247bc894439580ba0e440b993fb0c361a640df9837242e5f9c05b917f0bf21654a5641bfa5d20e543128621037e44a4be2846b0bf21d2a1cad2e9054a485cbf3984108d25f1448a439180ba1fa4c6b839100ba563c0e9839503fa1a6a1cac9eb0cfe395a1c8c69900ba385c1c8867f1e120e521c8c05d072218c43c2862123660aa4c204391872207fc98283ed00ba0d949828699134d0fb634c805d07da189c4d3c9a722b6188c2a491f2934f03342fc83d3079a3bfa1f6c6e10a8e15248279548872b3b2441c83ed072a269a1c8c05d1c2e20e41c88e569d9320e4908875d0cba150c2fc8b5c8723186c34c826b25fe61442a1954907221d7272bd0ff0d361adc0fe89ec9c2f1a64679805c9b5f11d48dd4cf38c36370c1ae875d2c9e151c2a4910e99671864954405db1ae017237ed2f90a461bf4963403b84766354abf803b002a006491089b50cda54dc93249b5842a6164210432587a22aba02ec05d064a17c498f8aaf0a2a0f44bd792e280bb26d402e4c8b8602172a617d47b21fd26d68b293fa864b17c402e89b5312e0a94a03832527f6018c8a3919d21ee21047fe88430f82040419f88470c1a1904230843507a22a945338aa92a3229e2192c173054a0cdc1928c89067e0a1c1b093d5233e14a4234943c936b30bc4da8c478cea50124dac2a5066e4c9c8fa82a5280e43dc421959b2286058a4cfc2a5228d248619b82a5264d0c9629181cb066e05cc89493b7067e43a4918892080bb635c19285f12d02017456385110d371b94a3090fe80bb0c9402e869b189e0c942f88971ad021b944ff89870a3240ccb5f8aa28d3725c434d968b0be2624c2f88a4307a233840678a1a92e31a6cb4585f13126290c4b883d101ba4f6234dc5f1155e27fc1e8933710361f741428ab8864b26d434d931f064a17c44cf43258be20c94623469b936a1a6c98f85f1185f43dc42186b319151a6e4da8325136a1a6c2f890f71086205435994152d7e25e234dc5f121ee2114359869b25ee27e234dc6750a4241342f8869a936b30bc2f895d9136930be65985f121ee210c0fe8c2e996717c42bd4c47abb21a6a52cc595175129368168884819f0d5c3f5405d80ba55540678a4d0cea2964b4086e5196633cc62398931086634c2888987259e14949b48a8499e7624c5634cb38dca46dc68b89fe94b3033c52c8ca18cf243dc42188152bb21accb5f93251539322eac7880e94b3033c33c86b3264a36f48bd89f8949b033c5268a5919420f4465a9337158e2c748fd881c94b3296465a8a42949b033c2bc411ba61e) (q (ReplayFast.packedGroup 6 0x1dc4093905f0e5e4c7c95a81f317ba3324b1b8bfd0832300c29691b8861f033c5af94cb0d6e40c41878a5b019e2d7c98d8ac8861f033c5af8ac90562257419b82a506024b5c99386d308ce3024601822d067e0c3c3c8886d0d9a2fc287fc1ff24bd43e6359958a9c8b266406e8b029c87390c7224d558b1202e40278d5500261cba861cfb9025940ce04e940908d9218626c854e8743490c4fe40cf819e49ac11e951706620d5c81985ff07420aa46a08c8a8743190486183a0819f033c8198357083a2182819c3570fd60cc4935823f057a61cc87c835720660c040f55033a4d60af411e98ef2a2e180c30e90fb027a40cc05050fb86ae21861808860a06707346454fed873233e60ff98c899cb485491a4baf83464a625d6c44b04de061414c917297571aecab490fe96cf14cc0f34b358ada10822e5c6910606172c84642d98d0a0b64b88882e95330844a93829721f528b69038d0283cf079c54c49b78c364192486c34f2579079e0ff81e7166a33947f68baa83d31ddc40c85e70b4d079e0f398d71759079e6728bab0bce19cc0f38b6701c607a4516922f0a0a37320f4cce51756179c2c780e3246e21546e681590a0a54f44db41e7819a2ebc6728bab0bce079c5d6805d2bb262e451641e7866203345d78ce5175624348bb850502e628b4819942a82e70cc411d82a502e660ec57794250ada00f40f481e719f261649cd49b58ada26d2a3fc5f12bb1339630c8ce528f71654c39902d293933965d680cd175e17c4a3d8a2d0cf2387467285f92fce2d9c54c94b9166a173c11d833307230cfc1c88aee99cb51ec516874d19ca2cd2a3dc5f131262a62a3ac4d320b951b6c2d85530b05518605c91caa6cb1e843bd879126c9515e5e18b6f06862cf28d1c3330476468aa2ad7b1150d3f9e7f394d4a55f45848b1864099e344a419b80b2893f17dc64640fb841603ecc4b8697149903ee07786192f1a60dc07d98730a4a127cc1f917900725d9207dc66701f51a6e2f8869a8ebb18642fc44438c36370c281980b2476030c22694550eba6024332844324211d7613e91390a9a33c43ae851f06e24abc13554558a0648ec226980b0186186c63286df004a006413e9139048208241b8826b066a11daa20d77d0ab150f6932866d0429421632b90851a2947f64368d0299eb33d49df51a9840246a2163c2c707e1310662091fca85f179c2c785c0a82b45e494954058122023c1bb53d98b8e4ac29e6c321252940beb20902ea0af06540cb94629c8f3d0410f8f02877b0ef482b4e439c86391a127c297049d4ef631c9882a73300148725379878210829b7d42f0939469e04891a6a6b74e0caeb9064a64b112c2248f90a647464495886daa62f0fd47c748478be2211a97cc33f08cd4b664df8a351cc30a5c8024d498a52460a0a7cdc51a920fec0a78e61029e4b646e44d4d9b8a35341fe8d48a1f34b34bab832692e314b44b840b3816643e297bc51517454bbe5df84b917b94b7628b97d30796547296dd191092e0fd41dd84faa5ab2efc5f897d317b913ce2798550a58f12f42329134a1b700dc08890daa56b10740f94089842e59040444cf3878a44f20f1c1e319e547be2f092a90d2e5e348f79872a50b08ec90f838b067e49fe43686cca4a32f7406e89e490c3570c34b8860a487290406e896e9b6b1a5cbc6900d1b69286e35986b7143548ce0ff81fd13e148c60ff98c0a41f0cecc0251efa05a4e622d4c5a9296251da682c7252962341232ad2d50caa4b9266ac33719a9477629786830d664a6c907885ca39307fc4fd51bb83fe07f44fb51b7897a27d28dac3cf090d06de3488673036e0bd28d8c6b32535466e0948abea307468483a48e991d215449ae51758a4a03cc0219874a2af133c8464d0186720d8468045bd8a22300a1e1c3cf0b7903ae91080f301d645741e15153879e42ba8a6c51529f1451e1e692dd1fc9172e15e83573156172a89ac6b32f4516f61f28687207e41543ed8529104a16f436d50cf857a487a866c20129b942be261868107ca14bc82a4487890e193c32893230b55425e232964aa12b130c238852f212141de1e88be0a00f144428a8a3c9c2f0f4470b4feb88d23fac3204da3857a0db490f4d6f8d2a583c3dd49638d6608044b149bb818626ea2dec60d0b7929365269872897f4c5c25f4cf3ae5e4b2c32046d3a76e07343694cd38a2a2a5a0e0c52501de0702655c6630eb132161be962b1aa104e628a8b7680bf017cb5b40e7802a04e4073912a976317bcc49499581da009a4b1c83b2b76537237ec5651b7915b60129484838f43bc8cd97f6837f2654a29405d87321a6402e8c83054a06fc2b68f4d190901761cc833919064b9c152869900ba1bf44b181c70bf25cb20e3c1c7054708ec15146fda84a0ce497382a50a46072ca0480410cc2197c1038bb13056009470e823900d6187c67c86fd08412846c498a109907081402e4c2f9ade16ec6d14b699f6e16ec79c4a598402401a529c23b06fd265611f9250930f0804a704975932a144c283899292e314bc4e6496d879e55924b5cc6f2aea204a4b1d78d30e61864102823b046e0954a40921710c6594c894910f07010e66c6b85f104d607dc34d85192b1e47d44b189870cea09ac0fb90e70d36260c1cc92fe92c709ac0fb90f7108620542d683cd22f625e20fac2c303e9) (ReplayFast.packedGroup 6 0x195c15982b521760eac89e402f861e20dc5fe81ef16be0cd45f88475046a00bcaf394eb024e14a427287f50fb2082c5ee9477177d00be187883717fa08d419f8bf108ea1ad41678b9503de2d7c19a814b12b20f744ae8b1f29e20d1c15781dd064e5b0411e906f005e036c294862d20a107760f78b5f066a32aa017c2af0d6a4ffc35d885320de404c1d7877b20be0b2c27281dd005e58c241bc33f03de2d7c1678b9530023f043378b1f2daa0d24604430f906e2ff418781ef16be0b3c5ca814714b608044d586b30df230224d5d0c90d76069c3bd943f274d20de18786b50d7620ec3bd8817028e5b8c16586570b560f345df430f861e142c5fe430f828e148cb718235181214541878bdd1a16219a187c1ef16be142c28a8bfd17ba3524a1d423583de2d7c285851517fa453c5ee41ef861e08d42ad82cf172a2b24187883703de2c7c1a085bd087920de1678b9503de2c7c1a08ac913ca20dc60181ab29ee0e2409381290f361e7c5fe8773101a43bc06d94e524a120de0a3830e887b1adc35d879124be07dc80b918b052208b4bed41ef83de302434a830f15921adc1678b9512ba10f419f837306ea20dc19d81470b7a497c80b81f70522467c0498710906f10f419f81ef18121a541878ac9059e2e544f281470c36300c36d81ab0a520e24b76879b0f3e04a43b9880d17fa43bcbe080db2ba2494221ec1ef18463022187c1ef18122b24b7190eb0eee1da440c8a5b06160b3c5ca967d045a186cc04858d0cca169c90886db0bc2374c0d1929f301507be56482cf172a0d0c35b81ef21d620dc3b8877b20a6049c7fe830e83df5b8c1678b95068607bc8c58791087a08d60a38c0283df07dc11a8291045a091452d97db03dd08d61678b9506860e1c3d0886d059e2e541a186b7070e1e6c3c497f7024e1aec1678b95068614542858bdd046a2ff221ec2cf172a21b46818bf0861f3ed435d8bfd0a2a2f7411acea9230507be1678b9506861adc56489e526ca21b40f790ef1ca61dc486a97f702a21aea0f7c6c501b649445f89183293214cc9a28bfc828f0b3c5ca8147067e08d40f78c09069233220f7c61b03dd08d60f78147059e2e545af83430c3630220a3c14703df07bcaa441478c3630241878147059e257433a8521245e2d7c56482350c1a0a3ca0489e5196e1dc487780db09a25f346428667087908d633a8521245e2d7c564940913ca532c5f8823517fa11e44ae8e1d13d63fea11ac12908ea5fdc3c787f909ca13a4294853308323afc6044147846a26ac61f8bdd0cea14849178ac916be27943068cb70ee243bc06d8bf1256213449a297cd17fa11bc23e850d0252051cbfb8e851d121e3c252936c996f3ff486a97f7024e04a45fe941708f260c429486cf181130fe5df89ab13ca2b2406e8cc716be340465b8117187d3406199851726162ff423983cb2b3a33268678b1e998f037428b84852faa1de43ee8bf125de548a4d5cbbf281219d41e983cd198d08d611a81ef16be18fc32086b70bc211845df8ac9079a33844d581f7067609940318fbd269a2f74285988517f926ae15882cf172a1adc4f294cb219242d49a641ef846a2d7c1678b95052200040f78c0922221e6c3b9878913562ff4a0489e502525e5456449aba8122b2487780db268a49420f7c001053e08d45af82cf172a2574a048ac913ca26ac89b8e5b0a922c7c37086db0336199caae8bfd025207bc06d97cd24a126ae04e85471cb108d6199823508d2190414880010d864c2c2828bfd0d6a0b3c4d58b94846b0ccc1678b95046a0a4400086c3261614145fe86b5135757842e74235866661445ee895d0c8261042308bbf0a2a0f2c1878c0915924b543ed87df0f8a1dec21a806304c2099411a81f70142549472d8b1e861f1acc5ee851510761f6496a42cf92ba0b3c6648b5f054a34049039217061e300cc20846906b10c3e6648b5f1a020b3c5df91b913ca0c3c58f835d18121a14359833f19b226ac6d78bfca40f0b3c6648b5f1a021834564830f163e0d746048685067e0a9419b823b04ba07dcaf451fb854a0cdc3a597e708a60d6405b9446a37333245af8d01059e25742fc874b2fce114c151c2a306b134061679129054a06ec0e68d010c8225743974d01859e44a40e181bb1a0233245af86350b9d416611a82609a030b3c15283370e965f9cbe780b2999334046648bfca06317e41ca4cc999922b22680c2cf1a0236be6298bdc9a032b2428a90fe99930c3c58f8c4f9f6a21c6829939c8f871a141a78cd8859f2b243e182cf0d661adc60481d316bd1f0e3e189e5059e300c289903114b60c3ca938b1e859f5b8c1878b1f15920abc3e18c4f059e33244388bfc99931f0c4f28ac9061e2c7c15796e3059e313c5af915b17e214a46d74c4f86625b8c1878b1f15920abc3e19851059f279428c8bdd24a2506416794ff0ef216ac497c7dd26711f0e5648a5b061e2c7cac08a5b125e0c3c58f87c317e2313c5ee94190a2a11c4664905908c210d4a9380630ef25eb43ee80db25e933265f88c4f17ba0c3c58f8a5b096a09cc8fd87de989f313c4974c198a5a4d2cbfe9280925f4c7c52d8ac90b7a0c3c58f96e32832549c3bb877b1032642a1afc92f2f7d0c3e0678b5f061e2b241588c191812070c180833912ba1fac68083a5067e0d7c15296bb0552296c0fd95f1106e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc73680c922e21c6c0bf8c5f1e4e03940d0853c81a30cec14a408780c635841a38ca3238e63e480a91e880e7018c6b08347010e3cac039814b23aa4fda039c0731e4e3ca40438f2b08ae13dc9c58f210a8a379c0688e31018e45c438b87a50e321d0a068c0631ac200cc0438f2b09ee0524068819d00c20d1cbda82ef247e44c2043c0731e4e018c6b08f290ac2021c0cb81651d3e061405681b10e921f4c3968856832f018c8b28d60810f018c03e8d6080e7018c6b0807300fb052c8b24073810e13e4651834700c63584039807d0dea459203ec08709e21514938834700c635847948de7218a01f403893f128d645b400a8f2104d6050424489cb066645da03ec08719460d1c0318d6100e63cac794806102ca5bec74f818500fa099c01997b5004e090c11b81d71c3a3c54119835b051d01f62b185451bce0e9c1d983b91e423c8c24483fd094a01f2043cca3068e018c6b080731e56113479485451bce603c9c5901f084205947908f23074e3a7c24483fd192d01ce03084f7033a0ba4c0780230032166c0b490a500e6481480d923f21c1018e79485451bce0d1c031802b010e3a7c0528155045e0eac79581971cda13dc0ce8553218a3c8424481db1c6257f42ad85a283b713dcc098149066a08f48ed83192819065e0438e9f045e3cac2a28de702aa0eac794853d0342039438d871c81cb1d141864087810e0ee480c83aa810f15140438f210e1e0eaa043cf231e52042c71884a90a8a379c0d38ca507fa1ff421484cb0756021c9c98f2d08921092043cf23075215146f384890096069c0158053068e329406384a90ffa3cac0cb84cb27260fac04393f92ebe03948c0898b0e4e0acc78a87ef03b6337c26644cb89121eac3f684cb0a2241ea3fed81b206e5072117c5451bce3ca4052818502aa158c1d581b10e1e1d1479087a9283a08ba3d3c52107a51d061d993e5203d1cb6200857fa05a3c8a1d5cf2705e20eaa0efc18f21663a7a0c7cf23089a0d1c65181df302211b4795818f1ac200cc039940922c9077e79181a71cda11342a28347302211b4795857f03be358401992c300e11c762a28de7029a032479491710e390c361a390c5089a15146f3872d22be1d0478b913905020c323a0c5451bce03240bf872d025a13641a390c5051e3cbc3a08743a03e3c8a3a0c17f00aa012c2248192851f0a0c1478f1703323c7a2c0c4d90aa514f60d38545096a0492117cc9b1e4506660559144831f11342ad834703323a7c2c081911a82099c117818f021638c2117cf2900a611340308545045e029c78b807b256e3cbc78f86c70a7a1c76790870f8766154c93883da845f1294223804b0e1e5a443d484d9283a154c790419980a6111c02585451bce0d1c0c280a502aa45cc0d882670e8a431439081991c6212bcbaf41df8a8a379c0158053088e012c2ad80c90316054c38e8f290b023a7c05281df239e45cc3a1824304ce1cac096915f09b20c2c1178c651a1e3c5238ec5451bce032422384a50ffa13642a98f210c5b50743d391708b7b031c9f7434d894a12bc1a68f2887cf26cc0ef42f1868e472a0c3c18705e10a5665186c28367179c5c140fd8e820a540d9400f8f4a1c741f3800f01f915161a3900089cb109c6b044258c6a3cba1a3c0bd1e4e02c46b0834707550ebe3e98c12875710a4790438f82aa42dcbee4347817a3c9c05883471ac10d360888e30868f00e421298611e490c3e3469533234a1b7211ac201071d07beab1942a82730c3c0f7813903f6467209cd19d03de0d1c09c82972c5a543c1a68cfd0d220eac11a87512e9a484cbc043ab866a0af409d8fc1065a0cfc116824e869b07bc1a38139052e58b4a8795272df246143bb8235067e1da419a813b2d3e0caa1a3c545068d0d2e9a0942a868f1414a87833922ee58da193c5f1312507be0f7830f8a8a58da167c13b02610ad634897068273144409c42358a2226820f7d0072a1e06b6282925c828f4a644c5986c805f06b40a382b5180600bc4f2823517ba145c0d682cf172a07bc5af8ac924a2368c58f97f929161de4148873d3076018ca514235846a0ad660486b3059e06b45ca802f13ca07bc5af94cb056a300c0d5930728d20cfc66442b5828e06b211ac235035a07bc2a58b5e846b19d40d681ef25fa2d7a0d6c02f299600bc4f28a5b046a2f74564925103f20b3c5ca802f13ca1acc35a86510ca630245fe95c9059a1de43ee848d096a0ad40d381ab035a300a15ac02f24ce2792129c521310108d65648a5b005e27941678b95052e07ec11a9113034e06ac60184d104a630240d68bfd0d6a4012129c2cf172a00bc4f28a5b052e2b240fd8ffe846b296c56481fb059e2e5414b802f13ca1e6c3b2825282eb4dfca328606805f05d460486b3005e2b2495485bd1b9905d6564802f03de2d7c19a847706da2c7c0ba827517fa152c7da958114b505d656481ef16be00bc19a847706da2c7c157836f0c36300c1058bdd0a1e257432e865f0d7a1b6cc0492050c06115c10283232dc652ec60595d502e907763368477063e6022017cac9061e20dc5fe850b005e3024187883717fa56d435a82cf172a214c82f81ef16be0cd419f8349163e0af41948127064e0d341a584e509d214d41678b950d761dec3b6822d03de2d7c4ac83dd0476296cb718a5924520b2c16882990056) (q (ReplayFast.packedGroup 6 0x22fc3a080a90cea0384563874d0dea1adcbc6822d30e61654547851d08f22ea420f83b5055a2594b8f84b50f161e4442286bb248e563c9078ac481c35e3411b874d0d261e14a55910505d65322054c743158622fc09c818b07a202a460883d90f2a2b12054c3d10e821d0c561874d0dea1adcc3984192f1a08b45478243158e3fa441e86bb10b21f143c887dd085a10cc189971f01521964070848e8e871d0c2f68a9c8f570ccc52947438e862a743d2cab30b1e4ea4409881f0a8a4afc0c5933d14d91d0e562867b0e86062c34e88430ea720547454743958a19ec3a098970b1e1d0a3a8c375226d1d0e13581f720151d063d28ac313f22a742c7942b1026207c3a087430c0618343a98ab28e871d4456287ab1b7a2a742f086650e861f4a3a0c7d30f4a1d445628497040a36f454e8ac3060e1d0477347d38f561e9456189f9285620743ab8dbd0bc25dac54747ab8f561e945618a9d0bca1d44562812b313e04e45598fd907ca3f6c89d95c1220d1eae3d28ac3153a17942c78751158a627c56386b31b7a53723d2c751158a1e94173c6190b2a17dc173471b8e3618fa3d2c751158a1eac18187a48f571d44b4e8ac48e8742843a147a58ea2127c56247538d0e17b4a3e47518ea21d4c561475193f222ec45e875114da0e6402e867f02962a3c3d28ac70d660d2407d813910ba43e48538bad21911e96887875193f236f43a8988d0f0a2a3c19f96ad049d1d466de85f113f21a6456390f710861d94bc68751045a59ec5474795a8a24b8a3a4cac50be21fa43a88ac7158660943a4898107a24c7c0c547539b7a439a3a8cac50be2623456390f71086320c56284e50dea2a743a88abb18a6062ca2891988ea31f5cc7a896d1302625c0c54749a8022b123a1cab302724dcc0c5474187ca2aca396c6b50d761e44b08977924ee14d40f0875a8e4f0ccc14f90588e3b30cc96480db024e30d238dd7712a351c6606e818a8e2f07dc135470f9bf21aa4708470b83fe0a5c6ae87528deb1bd45ad8b39079a29fc38585f303fe16b440d87dd267a2d340c5813920811c2e59c8a7f15ae1be61e685f303fe4f5c9ce46f5b1ae29fa369c7732739104e1e784128d37428426983072ae6199c24e462f985e36ca316d4ed13a515fe66686f88ae75cec42145458a2a51dc29ed4b11fc914c630c947a89cb033c02e443588ca10d49a88fe4899b2d744ad8e5c89974d9435d44b393fa29041d098ba894b0374c5d4449895e0e3a21fc3cb03cd10965da8b6717850fae88e842287ab152482491f28767391453843ab8a16497a1d3c68127550d6ebc58eec869b146441d4347aed260aa18dccf919250c36331831b0d850bc6a058dbd03564b82177c6bf0cc60cb2174cb99180e06ac4f442cf8276147c91795e70ade198c000912527ce60049209159296e190214ec331216109ee341852f08e212dc359929b211244d442c928110ba060c05687e7087e09ec79e84b2852b1b7c5c985ce851f084401f427593a60f944df4233aed21bac89c422f809e005401a81db9cde04920c5caa902ff05fc0cb9643031505fe5cf81970bee2f5c0ed818b02fe28f46d18b43079a33d20edc197173e17dc5eb813917b61acc8b5418b82fe28f40cb8aff045e0cdc1198795155207fc15281db04ba60dc0c54233845e555c0cb422f832e127c57f822f0efe1dcc9ce8aa8845f2ddc57f8aa902fe28f45eb986b16860ccc157822f2e020cfc5ed81dd243d08be5eb87951ba9076e0cb8531032e05fc51e81db0b960c0c5a1839d067e2aa40e190eb0ee243548c581df845a1b4a0edcaff0f2a508c0c5819683630d0c423417f827207f40bf869b17b105fe0bf8b7704862aa40d88aff2766172c2fb8b4317ae4c6c987958683632e7c2f98aa903fa0b4ca9387771032127c6378bd683170c1c01f417f82fe2bfc0c58b43068204e435b95888317062c0cbcbd931ae2aa20c5c19702fe2bfc09c818a832f19cc35986b50c9e2f6c5e7989f0bc209d471c89c6831756e4554417f831659e40bf8b432d662f6c3598aa9031f07ec09c8d1683172f642f8817f168604e4a3796b317b505fe121892d02fe0a5c55482b12be207ec3bb875110322f6c608958717ad05fe5ec8327155105be28f82ce81cb0d249d5408798de20743bd82cb0ca6345a03ec1fd13e901ce291826a80c700fcc109376807f0bc4790803f1e4a4474272403fa05a00fc6b080871d3e0eac0c78062807f021c74f80731e4e02b403e8457007d01f62bf807d00c6328c8b297b5067603942b986c281cb5ed41219165029600cc0398f270876012c03e80871d3e02b42a28de70b4639b43178055019205fc28f855103463c7c85e8f150bfe4aec7978f1704f60a7203ec0871d3e01cc79380ad007f3cac0c28565007e01f40d8403f8afe00fc79087450f523cac1a6910081a34594a0497b4810f047c031403f807e35841d5807380c640b422681de807f00fc1a38071238e0eccc4b83d480c715140318d610066034403987411e4101ce0cb814b01a20ee422a80731cda021c795818b0a8a379c0648f2922e21c5c38590c281a3018c6b08033068e01c40438f2b1e523c8c25285451bce01cc73680c9029618b4790870f1e4e1cb40f3408780c63584bda80631ac200cc0438f2100c635841a380710296039474f816f01a103962a28de71e52) (ReplayFast.packedGroup 6 0x15ac504471983fe20743bd94c11591065619b8467276e20dc0ca951107011a6e4d58b0e8ad707fc1579080873b06ec2c783c501a21ac42f08c38853b4734a30839d23960a741d1435b8972548a0ddc6af0cce02fc2b585dd0376034477886b1204a42341ad8243040a1a6c5909681055e3254837469b8bc2258a2eec505093204e21adc0bf037603447789025211a0d6c46e8b0b16422c6450581ff0bba20dc56c45dda04e1dc47fe92f90d990d6e05f81bb01a21abc33b86651de240940ff85dd298221943b890d506b625446028a55299a05cc37a834f231608b4689435b837607fc06894c10ef21f742ee88650ad602fc35786690cce3bc4812871912be0d6c52e8bdf066e59bc24e88f313ce17345548bff18a221445b0435b837607fc06885dd10ca53043bc87dd0e32257c2b580bf1de21abc36694f3067e119c1028a3f0d360d6a38cc56b017e06ec35786691de240945f98a49299a1c6441785cd11e6147c5e4904f13a11c6619f834f243e2d3a34dc8f3205515ae05f81bb01a21ac42f08ef1211a0f142b5869b040a1c645248a3303fe12f4775471983761ac42f080d1078a4f6a34dcb1914aa0abc1008de88ad70cdc1ce439f97e62c845ef89e7178211c428b84b92a8106ee778839f03762aac357866711750e7e778848f073e15ac25e8a9e8ad73bc41cf908d14de409456581bb15565a0c24789830a2647744d3833115010e7e7788ab483773bc455a80d11de240948468a6f159606ec4c18517017e123c29784b712be24ec3eb833f069e201c540856b066247e20ddc0d106722cdc24796891275034606886af1de20e7c34d8aab118606ec35885e10cca2a7c1e787191306145c82087db10324cdc4fd8337276e119c1529511032a0734aa747199de21a6c0688a9f073e2aac8128acb03762cdc4d9848e8d370e7c0688ef1204a1a6c1c985c48d370e7c05f869b03161acc35885e114a51a6e05f839f0376034477880dd072626f44d984128b8b279c06e8bde88271c644ef41bb81a2036c778841303762f22209cef101a22ad406e839313a10e7e06d81ba873b4734a3083a481a33bc4358908d01a217247f88219002e00849da40d1851e0342117d38328520e7205fd025211a074445e851b0b8a4b4c05f822e8727423419c81c32cfe0e9405d822e81a3036c778908d01a229a45378a6507ca06ec533839308e212e41e785170916076e20987da81a3036c06881bb8d5e199c24e983f09361b0434d810b03b50346846839f15da3bc45808afb0ce60f4c1e689ab03162cdc4c781bb24ea07440688d32873f1ac484680dd07a60e7c0f3899106722cdc0ff8abb038645bcb79439f81ba1ac41cf85e11de242344698af5132e07fc59b89b31575234e06e88d3131a2cdc2c78d0515e5234e25c83cf1f090e7e35780db0cce3bc4812908d161e2c845398af9073e1514582439f83fe478c4d58ac887273bc48468a6912e629bc59b848f135629920ddc0db1de2409484681bb14ce29a45398a6f024a4cb428b81a7091e14bc25b856b10121f9484a8a648377423435780db0d6217843328ef1204a03745808125265a07340dd8139160a1acc54e8a0311a60e7c1c9917702e626841c0439f8d662a742338a0283b742340ed839e96731a5419995e706da5794a75819d2b8e1b724eec52b13b90a0691f80a10dba0a043204b1f8aca38fa57fc68d181d189e9e887da8aeb0244bec829f0c4e19042ba90e495af0abcb388349275a087c16c4ac995e62aee1e68abb15e617942988b18958f1dec6404abb95762b0e8aa85ad103a1dec16586570ca644f255dcac71576062c56183d10b5a20743bd82cb0ca6453255dcabb19c20f345794ac795e6134c09c818b26e62c22562d0eb0de92b0e82e8b189577082c37a414dafee05348774ab3897a44d2554cbff08ea2fca54ec58f21992a3e326932883d3163c9ce81ff03d10d2e2f3829703fa0d2a0f7c1ef2a8529fe2b683f494db0374497c1ff05a230e4497877894b7405c92f86bb052207dc3c8978904b91d2e9d9874a94a714446e64a3d902a07fc9e043c389720f0a4fcc1f7125927ae26392e281e355148d440e981e203a44f59731251904c619a8525027604c4b2349e5a396128424e86c123cd075682b81d4938f037426185131f2e0f2c83e4199830606624d9c3cb212d26ae2f2914692b3145497a42c18cca2562081c2c10205268604b8fc29317638ca4149818a32541a4aec57f235d23962bf88e492b7066c9e64945928a04e2271c4e32ea91b5e2a486d68f9f048c3e749598cbe4082496c33b233d22fe1a4948881f31a2c07c48bd89aa5f7c2c58585203a337400a944c91771484959862290c70c1c26a8b3690af18d49cc86da908f0d0c842483782e654823f7c2c315dd1fb63f3940906661eaca88921e8fcf08ec331979d0f551f4ea1281428f4b12dc0f34795855e5f843afc21f20851d2ebf3874b08a64ba48d3965310c644a430d91fb07011d262478ac50e9201740544749891e1d24054448f953a123c56185ed0f491d0e2339383007d123eaab80a887b30c0c66a42eb8252418c93b40e195e2433a054c7410e862b0c054867501c22b1c3a686f50d6e5e3411682eb14da61bc3c886bb01f6563a175c7410e862b0c054867501c22b1c34b82eb0ebe56bc2f085f72f8d0bae3a18ac30d2e))) (q (ReplayFast.packedGroup 6 0x7ac444887f136621ea0f5c51f0a3a21f203ac331017e12d4289988500ea07ac499830723ba249a0f5c513017e12d402a805301ba48d439c87d90922257c21f4075919222cc45a89b3115901be33997f10ad601d49d982a12d3a1ab403783dd16a61994890821b03d610741ee805500a6015c24083611a56357c87485ff19ae18f2150d3b30ce65fc405f805500a6015c3538c8d2f920f745a9932103d612041b08d2b1abe13e4150448187ba07ac02980571af617fc317436180a616d42db8da50bfe35d20f5c05900a636a46b340758ad619cc05f86a90d465fc402a805300ea01bc0f582a11a5e120433590e909f2607c301863707450a86c2e82a1234e22ea0f5c05300ae35c2037ccad174e27740374075afe20154029805700ea35c4a5a8e7080eb5fc4806807501360d84b92985c80eb403402a805300ea5c340f597250282617469793f12f3d01d602a805330a6412c2408017028201d4697456b817e1d2c354811f276d02de2b78887140204ec28f833900a2015402c805300ae4da49f3866318d631cc60a84570ad617fc05a80b70c812806462805900a6015c47a94490f1a1da43e292291142314c498813924f515be46289550a260d6c4b086b300aa014c50088a10d762164460873f0f8e24c40af856f23ed28061ad89610d6613d4629893089eb015402988c086b701540298a0d06b6231427a88f528921e343c787c50e7a3d344438513246a057c49880db244215bc33a851d000622822b7c3c500b255aa27ac33106ba13d449f8a01110e04ecb74856f065617fc36e4a01918a0154029988512620374a6c923486b70144339868d06b65fc44398a0111160f644528a1d1552229a50ec51300aa014c02b82b7062a1e3c39e815d034e4a42500c6732fe221cc3468059214222d445992dd11590d6e50e8a011576144c55d8ac915021a34850805500a623ac06e923520ce0d6a564c68d15512aee3468a8110ee2aa61838e0e95035124158878b20a657c250ec68d0ce60144bf88a1d150221ba50ed0a30a2601540298aa902be287439c4aa98d1a014406e889515030c1c19b8cca943b1f6482980bf096a014498682cd0cb2123446883d911290d6e34683071c1e239c475835b11d9283602a805312aa123c5008883141a227419b8519310a062c06e92351272244c39c87d906b528362478a01110602fc25a81fb2146015402981390316037491a94a70e71280633997f093d723fc483857f120110e61cc83270cea149480a827307320c9c21c8a31079a500407d8a54887309cc1938511087227ac50044398732017421c909d019a287451b80fb069228cc2f193d4887314a41cc8a0d1502058c21c8a36950314444f54a0d8a2203344f5c5ef1cad0c9e193818b07a204e4139940113d6283451849eb8bde27aa506cbb90e9a058a193c3270be232d2193c3270bde2a02193ca0d04e603340b18a2b064e1d345d04a818272395a506c13900ba09cc34c961f141a2a0456f8b650bd619fc23294010d3e2de442187c1124a10b2540c05d0bd632d4a0085ef02c628743a68b6c941b017434c961f02724dac0c58b6b0bde4b8a221d1ff08863fba2bcc0fb142d0a1633e82850976492a221c127083250f2193c39904e653bca0090e71086213442283d103ee1e243d0832714862c1419d945b169205bc7da8bd4864f178c2bc42738732110c1398327141a2a0455485111576210c967820b16c12aee6848bf2955303ec1394a81941a09cc221832701f63012506d54b088609cc1938a0d119653bc4218845259e2a141188fb51581283622183272a962e6a504c5110de91576688855d2789110e2f88ca084630cd423c8f33027608c48ba9606826304c49104273864e04e422196252d4a0c9c22196250e922ae45578d0910861f5c139444382721a64a3f945128b10c9e4ef8243064e17842214327864e2824350884326120332504c32713cf132406649df8fd20172193c3270e91277685883a292c70d9c15293b092a3480c439484f909e0972059c2a501664eda49dd19b150523760fb913c847300942ce823911b923ce1528cf091bb1814b75860891a73d7c7ba83851d61230e2c785e72a1122ee144864090a330f43614837894200e47fa4743ad964a945fa47198d6656e234dcd23095236822eec9e30a5e27722e3c479226515ae1ac832887e760dca14825c873b48fc832411b8236549a1c9c181071d0a767818efd07f63c2a147c3cf14d9079628a912e837716542e3901f0c0501f60ff807c817f0c1c05f4195a8220fcc90b40d184ca00dc0f240bfa11a3bc40dd80d1017e29a40ca8339045f08bc147419583761ac406880bf0b1e4234534821103ce22dc81285e10d5e19947788195040a27d403e9009199e204c40f96650c1a18147f88ed107fa0a7476640bf8ad61acc35880d10376178435786651de2409484680bf0726123c29785dd040a0e742c78719097a1a6c10889731e12144ca6e47198b4254244f8469b9e8e3b448c893df2465177619b92e7032915ae06881bb1de240948468aa314e60f941088ccf0e8627fa1cec5c91fe21812068c6af0cce0e7405f85dd0d620e4c0dd80d10bc23bc4812908d2666065410281ff0e3215ac4b1942b103a1deca60869b15f115ae0ff90250ad628045028a0d07ca14bc25e8f0323223c3a38cc7192856) (q (ReplayFast.packedGroup 6 0x52340a48d191af2407c6ba82df895e15aa130c2cf291a15442fd833b2a660b7c88c826085bf014c16780571afa1544a998d790bf6483c2dc8d72804715442fd920f059e014c2ff953300461a44347837907ba125c7f8832905c6052416f43298aa254cc2fd920f059e01540298d3d1a7e16e469840238bfe008a16fc6d10c5d008e2a895330bf6483c167833b0ce6014c80f938b08424de401182df02925d9c317856b0da2348c6d08d990d3612b4194856f12010ca602c8511065220142b483fb07d2404c4a643e9a63a0fa448746d18ad6014c2dc8da5095e3492317c0531b2a364468d84af12722504296893485bf1544a9985fb241e0b3c02a80531a7a34fc2dc8d3105be34ba2dcc6c70ad6255c295894c8aa3483c167805500a6015c2a8819d034634dc69685ff20ca153a2a8d20f0bf60b3cb30902b0ce634dc8529295270e0084338855100a6016404f845f08b616542dc83dc8bf70b3c02980590bf6015c11d8d768bf708ec90782cf291a04cc35385fb12b618bcb098b928d4f014c02b83051ae118be339937930761a4434696de8bf71f442e785fb136916e68ec82171acd16de0bf88c88adf255c1a186f48ad723f44a0834311d90b3e90782cf312e04e402a805705de13e44779225117113e602a805906f71ad4a5742ef80aa015c475922511650b3e177833b059e152a177c2ef0676625cc02837b09f204e402a805900a615ac4a1818b23e20f448c3456b80b2014c2b5892907a210cc3e2922a8ad7015402c8053249a14b43fb87f90f8a21ac21983d111f2512c93282bd11a113e6a21813900aa01644a694af12650dee19d9805312e015402c837b11ee253449991f10ff61e44240d44911910dee19d98052886625c09c837b0652214a1f4c05500b249343fd879107d210be471944911510fa602a8059249a1fec3c8805724ee23ac83f88e686f7015402c80571202250c37a818b296649da1b0c53312710ca602a805721aa0ca447f894d24ee23ba194d0d520be015402c8057249a13a492488f686471e4493f42ef82d64972037ce9100dd0b8e6b68db10b763682037c00b09aa01bc45488ad1116014c82e83dd0b1e179442a406f89aa01bcb8742a39fca0f72037c05300ae0cd4bef84d7123214a41518a8111d6239c47684b900de1a3c35585e1079e59b2151c05500b2015c4488895112e223c44694490d161e3cb9187f9114647c42bf889a85432234126c6852e4504fe47188cd2c7e23da037c33511ce23b402a805307ba0dec1f28d9f02d23a32005c00b00de04d626a80be80df231409f88a100a6015c037833111ea31dca24406f827e228409a806f110e002c02a805900a61b0c9858521129224c40e5d1f10fe248d209ac05300ae19d44628931026a1dac914413f80de221c005805300ae0cdc6238931026a1e3c1ad88f50476072c98582ef183e231409f8edb01ba30ea0e5c88700aa0164029894923e21fec39f8074826b01bc443805500a61cf403ad235118901be03a800b2de2197c462806f067e148c0e5833900a20a94c1582a311ea05fc38e80db1342338c0504085a45256043b340759142002c0378523067207f402a80570d8623141028c8f241631a419188f480df231400581cb225201bc47a800b19120a440e5833900a2015402c805300ae22840fd824d077e1d8c32c82ad20be0ca4bfd9801026609f44a489bb26be13aa037d4490f16414c037931b114101be00581cb2251002e028805500b2014c0378075026a2524150893123e21fd43fd90530e7e10bc47a833100160d7436888c511be48d4443952705c62282005c06f00ea04d44b0893f00ea01bc09a836100b201544a482a1126247c43f988070ff61cfc3fa87e50fb211cc283838300ee002c042808100a612dc951868320c240fca4392832542576c1fd88c5246a06bc3a287a90e420fa441f85b9293d10be02c805500de01d409a8949054224c48f887fb0f220d6a1b0c06f00ea04d44a4852b127d0d6ea2488c4854301bc03a81351292015402c8053263e221c150891508ea24fa150c07500de04d44a48059034e0a847f7893e854301bc03a81350542258446287f50ff6414c3c8944911ea0d7464588df2a4e44a445042a180de01d409a88c51292015402c924d0a5a1fd43fd87f920a61e44435944911ea033c46f86852f7e1b2419f860d0b9e549c45041ebac6a10ba0bfd269289104d605f8051060e134c09a88b9126a243c494817f2c0a23bca24878b0fb25f4a0bfc0bf09a624a448789351366253209ac0bf09a612d402a805903d604d4493843f292104d60288307017e134c05b87fb0f2251240bf960506621fcc4038139096a01541508933026a5a3a150c52b08ea014418380bf09a602dc3fd8791289205fcb0283310e7e1fd43f28139096a015402992352d3a0f74848887b12465a54b3f41eb816e1fd43ec88b5115a22cc23a950282ff02dc3fa87d911d6239c2399502816f015402c91f11fde249a03ac06f00aa01644aa8943017e24e423a8075091e134c09c84e92a421fec37a8791289101d649c847500a2015402c850509d2123c3fd879128921bd481c8957091e24e428280bf00aa016493c87f50fb2134c489947702fd01be02a805306b602dc33980bf00de123c2698939122605fcbf88883246a419cbe9406f80de19cc03a95212fe2) (ReplayFast.packedGroup 6 0x446c49f4009800e0024450802302de23d2011c007118a008c4aa4009800e2314003895500de252400589050012237c02a805900a6015c54088f52d662584926829703f65d3a037c00700aa015c462806f2e8e23d2037c0070016241400488df12aa1ba47e08961067e144435995888013001c462800712aa00244508007004623d4005890502de252401e854b12c1008e02a80570a224892004c00b000e2414004885f11e9002600389550a22001c00489492b023ed2004c243066a014402a805900ae147c09d95b918ea31b420e85ff047a08fca5d80e718b20d52003c00b00b201bc0048149000e250c10589292512243a003c0090046001c02a80590d6a035c283820b027e040ca5788d0827f1ad402a8059295e22ca081c009000e008c06b850704161ad408195b91129040e06b850709f1035e02a8059113a2364247820b027e062a01ec34900aa016492690f52f7d008e0a480090ce61a4415e803d01ae040c01183c102c9008e02c805300460c146c540238012008c19a816a8047015402c8023020619cc00482bd0d220f0406b8149007a059630084832b05040e004803d000e015402c8053002a04dc081866b060a3a0469785ff21b20b7a081c1370205035e06b8008807b00240038149060a0af419a832d2bd61a44339805900a6015c7a88d71078251940b28f55007a3b4c6328241113a07ec247403d80ae014c6b8803d21b209044ab83611285052685c8008827f47c4ac087f481af0cd429291768013002409f830500aa01640298d8b01ae3a02011c3051d01002609f800900aa016402983790292008c47b88cd0692059a011c009027e05241bc867300aa0164029816911c20d0474380231b2505a6004813f02920de402a805900a60d0c0b3ce8701ae364a0a4c05511c6241c48088cf10621e44436951911f904fe02a81670a5205a40a4813f11c6233c418910d2a2904fe0a4816902ce14a402a8057027e229c12688a4827f001c0b3852902d205240b68009150204fa0b6c05500ae0a8444741498012059c294800702da0524130416d800e2244471805500ae09f20a4c00702924034004816708ae05b43cd81f12a8505b60298765269105a60038149201a00240b38457120e228c47b816902da07c619f8d0731f505b602a8057211505a647b88a3120e01544708341308a1e243cd95428293002400381f1000e015402b8149112209f447141498012059ca06805500ae05a40a48379119a0d24739414980aa015c0a441698a52015402b972306861a0434286831ce60de40d1837d051639c473582e519da386a0b3c05702ce05a40b6805301ae35e2167c3051ea909f6ba388a884c3015402b8891111e228cb918683112d05a60b381692f1a0f72120cc271ea5084e4678343119907c645188f700aa015cba388c882d316bc0b3816d0012001c24b81f102d2084c4a080d71aea0f94491421380aa015c297868111da517447e416b82d645da0f8c16702da00242d7849701ae014c02b8d750b76357c0f891091ae507c635386c7120e23dc1a088e082cf059c226918e82cf18040b680070bfe19ccbcf863d0c8209040108025068e1bac82d9703281e059c0f886910d461a94083812482db084c2ff8213000e0154029860102da34f417182de82db084c003900d04c205b413e951a82db18fc02a805302da0b8c69383291a76158c167432980aa014c3548d2e85c7113486e416d800e19cc02a805305ce05b41ee84971a5634fc2dd8d3484c3084c300800700aa014c1308d3905bf1904bcf911e859f002400382ce84c3084c300800700120b3c02a80530aca1904bcf911f20b6349a109c05500ae39ec10982df1cf20024003867304c20b3a16fc44d0dbe181428f904c84c3523402a805704c10b3e02a805300ae24044ab86f5113a49dc3c6876924521d02130c56502da3952109c05500ae39ec22c860d291a0024003867300aa015c0b68e5502d2159486e8e7882d3015402b890112ae1bd4a2e868105ce0f72004d75d0d1a00249084149860a39c2004c009000e05240b486d900ae015473e860500aa015c2ca859d07ba125c73a85bb2eae39aa0b4d6130d1a19cc2ff9065034613ccc29414980121a340038673029217fca999065126e614a0a4c00901ae168ca3197d903361a9c1bb4009800e19cc0048023136e001c02a805900ae39dc143861b03e5035e339802382d25b9a004c68d0ce6016402980571aee34dc004946320ca4e1c2fe98c480131a34029805900ae35dc69b867330a60a1c0cd89370c3646fa003c67300b2014c02b82cf241e17ec2a880231aee34dc00394632a665d9c4ad80d721c5001e13082cf004634dc029805900ae35dc2fd80071b265cf49e4400780b2008c02982cf000e36ac90785fb0aa216e46d34007859e014c02c80230bf634dc2278d93241e052468e85511b4e15ac2578d9d2562014c02c8009000e020404185af0ba6359c16a91bd0425098690785fb059e008c2a8949300a6016404f8d37029234746d394c51b26098422e82df1b39098602c80531b4e16e46d540238aa217ec90782cf0ce6014c011809f013a584c22c845506fa09841948149252a503c30086710d221a3c31783dd1fe21b4417140238aa217ec90782cf0ce6008ca46826107d21a34a31895b26f10fa6a46805300ae113c6b9805700a6)))) (q (q (ReplayFast.packedGroup 6 0x1fc040d1f109d211d4493407f80465f7c3fa905300fe22cc9ce88d080ff1fec3c8807500de01540298057246a22947f9854b114d01d6037800700aa01640298075129a222403f893323e21fec39f816c80ff039c03a8957000e2224037894d0a1a015402c8053128211d427489150ff6069c39f815f00ef036c004407581ce01dc03780551286016403a9279127101d6073807700ea01bc4a1850d2886404203bc07500de510c005805500ae01dc47f807f066622e447792770f16414c9df407f80de008c33986c30a42035c4944077804601d403794430ce6059c081850d048601dc03f80810106015402c805301ae216439687c7027e10cc36183cd0a4224220b3c50d004619cc005805500b2014c93c87f70f8a05a4361852102ce49ec47c416780aa016493c87f910d614cc23a850d00ae0baca25968f25460cfc30685cf02cd05a602a805924f21fe443587fb0f2214cc23a850d0046002c02b8333085e0baca258167afbe233209fc33311d9040e00588fc80eb001c0738883027e1fe40818074827f01bc003813f110101d60038875001621e4037878f10d601d4a5e823b0c1a0a520a4cb930dbd04fe02a805924f221fa081d7df0045039e0378023000e002c02a805900ae156c07388791112220409f924d0a5a00f43fd88750f2201d415e823b243e05d416740e7801601bc02a805900a6039c4a689070356245423a894081cf01bca2180e72406144c39f806f28861aea073c51300de002c02a805911fe4044926406f80de039c46480e70292008c003800b0afe21cc45388a9091e0ccc90181ab310a1cf4459879f243605aa073c14900160154029816702d2039c4718333310a23e491a80dd28e1039e0b381030046039c0b481490ce6002c02a8059240606ac39c873f0e7a414c408879f261a5494bfc838d0712036c0fb8291067e518c29497c1096a49c44758333245e099427784ed0aee397a081c02301ce15fc0b4816700aa014c0f587790e7a48d40c595cf020507ae2bf930d2ff2573c0c540e782d2059c03780230016241c0f580e712ad07ae901873920a64c34bfc80db2b9a24ca0b4c06f02d2052447b83330016241c0b380e712ae480cc42873912661f6406e895f1281039e0a4806f11ee0ccc073802282d3052401186730afe05a437a88d9066607aa0b4c023029219cc0b4851d245e4cf4466416982ce0524005816911c623ac90180dd0e721f644af88ec82d3059c011867300160ccc9178169119e234490180dd0e721f644af88d482cf05240038877066662140b341eba45e05a6af384ef29d5059e003806f111215fc441805900a621f443f887b2fa60f2c23281ea829301bc00386b7029222242bf887328921e440b381390d75059e003814910e605fc06d95cd00450526037802302ce05240b4895711b6036c2db41698afe1d24ae7817e8293059c02a805302d215fc3a48149031505a6037805500a624cc0b4878f0e7a05b691a88c882d301bc240416780de059c011805500a6015c90192010e6a4354a248313067e05a445988c902d7480c39f881128c614a445a84b72f8105a6011933d1149059e26c8023000e002c02a805313d621e428988a928921e3c39e923502be573c47c414999ca512206bc05900a60f44aa987c52af901be0a4800b01ae04fcc4288f9000e21e4359805500a601ba0a4c0d70d66052428992572405059611d9265243e13c419f8dd10c0d05260a4800701ae01643a683dd27da21ea0a4c00702ca035a09fc007066604fc0a4816590ee01d443f879123f90526011800b00aa015c90187350e7e3ff486a881124ee23b429786cd2b7e5f0410984b7267a23aa09fc023000e002c02a805310f222a447188fd28921e3c3c8873d10da48d4366951911f24cf410940d7804619cc003800b00aa014c06b88791202146c91788e3115251243c7873d246a23e446d80db020714640af40d78d66008c00380d70666039c441851900aa0164029883d0d761f1439f843302be0f141e880db2442062a073c51b22ed035e3598023000e035c43b88e70a62523c1ee40d780aa015c93b878b20a64efc3c58817004614c415188ac80eb001c005805500ae21dc93b887880df2304454402380162414003888700aa01bc4aa92030e6a417c03a8023129101d6003888700162414037895524061cd486a835b11ea1cec3e2873d0e72144c02c805310b255f4359864f0ca60f444b0893108f214744628c711fda5692037c06f129215fc4b086b3000e221c02b88c500ea228410083ee80eb231403a89310cea01bc4a4851b000e221c02a8057245e23d428c922480eb01bc4a4857f12c21acc003888709ea2312037c007110e015402984d90a1a01bc3fd873f02be057406d81a7001201d449840098a425cdc26882532f9a51ac2a9858523a634da003c05500b2001c004852301ae1d8c82f90d501ce0d6c4a488f523e20cd484d893081cf001c02a8057001215fc4b0800b120a035c3b190d524ee23d419a86b30ed2554c49886752615035e00380d71142002c48280532691035e073816f000e0164029894901ae142c3fb87c508660f3448e40e7800e23d4003893f000e0d6c3c587d901ce24c4be9891c81cf001c004814b0592614206bc00700df015402c893f08ea142c2744009800e255400489490a0e1ad480880550047) (q (ReplayFast.packedGroup 6 0x20e02880230ee600146d188292652556c464407f81064ca2028c76500fe0144042407f80fe016444a81fb116502160118773000a222c54782ca81071e243b9805500ae193418a82cb114d01fe03f83990009020633e894080ff008c00294ef01f60f7203ac4390009008e03f806f00ea008c33a8765000a014c02b888b01025e4c38b82508103222c139800480ff01bc03a80230fe61cdc0038383000a01fc054895102de22d422188b880ff0cccc28406f80de01d6c6b800480df1e24003805500ae229c93b95ff06262324452833f18450146029805704a1008e4208ffd108a1f043c48765000e0014029805700a2008c1cc832711a201d47f994bd0d8a23ac306807700de225203bc007070608ec2e7816f0291008e3e08051108a00142f88023116624cc03a989302720bbc6d18894804700142f887c100a221343d08789000e0154029805724ee23ac011946f0a3221f40b7890b112a036ca4d88b2804721140114075926615fc011cfb51251002e41480048013001433f867d11a9001e0048007000a015402b800b1052008c46481ff2416139447b403d83fe482a011c7e9000d002e01180068013001c421800b007a314c3c4876500a6015c004806f83fa094201ec789007a01644759449116501663e0805180b2014c93e403d89ca0012005c843000a00f4272800a807b19d442187f300aa016498f8023019e1fa40379851007a23bc47b924d0de9008e02e800480171fcc3c4805500b2002c0289449004501be00285f10f121d940298057066e002491488c900fe51ba028c7f30f1223aca24800a807b210c3c494490e921adc3f9884500aa0164464924d11725fc41a68872804747c4477400b80aa016445991f11171002600284e5111e51244454007800a015402c800710f2002c2ad88a90046233c0048891312e00f447c89eb16e655ba01ec6c50016008c454800710f2148c02a8057202a625c3f388f92e16238a011c8a90016001c43c8523000a01442f88023120e5764414889110860cec80a87891956197c000842f305660ec90f806b15e1008e454800b00aa015cb5986f711c65d1c448400b801607fc454400b9202001c43c800500aa015c21c8273112222a490588e3057a5acc0b7921f120e23fc19f852d05c1001e002814b0731001601e800b1152001c46780051122002602980570109001e01e806f0106008c004800b000a00f402a80532fbe2404289806f02be036c0ae81a7060a001c269980724e20494483854f2be652a486f8d3c80df002c01e88a90e761da40058005007a22440298057245100f6002803d11160024002803d00de227490187390fb2008c03a888d267a2254a3c889680eb001401e800900de227490188710e7101be01e800500465f7c26a888d20ba07a41ee403d80a600f4b6183dc807b0014011800b05cd00260028023000e014c02b886f001221cc01e887500de07ec1df86532fbe04e452c406f800e002c43c8005052e21ba01ec00710e6002c43c800510de0abc0298057052e07ec1df4009800e21cc0118009099e0014003886f0046014c02b905d10f60f7491482010bca163ca1887668013001c002802300a2016402988830012220423c851d007a01bc43f8c110dce0f7496d887b08ca0f942188c2905f901be0038511110500f6003888911061444003888310fe4b1c43d40098016001c43c888300460024444803d267a21d2004c023000e014402c8c1107ba21ec43f852b1fde11d434383e5097a5772002c00700b201bc03a800900ee0014440888310e621fc7f787f50ff6414c3c8944910ee2ce443a952503ee00ea002c075004601dc004806f0016020405b894311fe480c0d587390e6a1cf482990d50f3e51244778b3911ae4c341c480db067e134ca31968d000a279205bc00b00de002401180770102016405b890111fa3fbc3fa9053267a4e7446740b780ea1434005806f0012008c03b808100aa016405b893908ea13a43fa9053267a4e7446c40b78a1a015402c920303561cd439e905f0f3e5964273408180aa016402988b911521d2445a81ab08ea245203bc00900de001c005805500b2014c03b88b9115221cc3a488b308e606ac48a407780ee002403a806f0016035c59c80b701ba02040bf88ee81af01dc004806f0016035c05bc929031623e405b87f12405035e02a8053246a020439c88d720a65fe2040c05500b2014c0e54077801204e4037800700aa0164440837b10f900260378007001201fc03b80811102142443e40818a1a145c494407f91721434439407780a2008c03a868d0012141426787b70a5201bc339800700ee48bc43b850d11dd01de01180070016015402c944902fe1e3c06d87f923c611bc275888111fe055c3c380d68013008c03a868d00de19cc003805100aa0164029807f0a42133c91787b70a5201dc3fd84e7110222e4477944902fe1e3c06d873d02ba069c004407780fe008c3398521245e01bc003800b00aa1cfc3c8842f00ee5124aff97df114901de02a805310ee05740af81a700ed01fe02a805900fe1ce439a905320be0204011806f000e220445c892901ba4c3406bd7df11ad01fe037800700aa014c041807f110222e491a89288107001c005805500a621e4454923511f101fe011800700aa0164bef807f10e621f443a91f110e21fd203fc05500b2) (ReplayFast.packedGroup 6 0x59c08586c52376051407385e502ae31bc40e877b040a04fc06b93952a4e2b8c0b48b0682cf11140b34169852e0f9476c41678d8a039c09f810b313e46ec0a28157272a081406b8edf02d2059c781416982161b14c4f820523763b7c073813f028a055c9ca80d70d523b9c0b3c3e5052e2dfa0abc6c5313e051408580e70d1a055c1a986a92662601c09c8a3b078629120abc6c5021605140738081140d051609f8145157904fe2fb813e828b051406b810b17161c2c52741458d8a17cc073413f8d1a1aac09f93670c421754321413f828a04fa0a7c201262254920a2c7ff26cd04fe08591bb040a415c04d80d7027e0514a3181a11dc63a3c0db82ff26b633dc571414581361a340a2413f8136035c346813f028b0dd41b894aa827f1b1407385f3021646ec102815320ae023c06b946320ca15249ca813f0c6a44748e58117029e05c40b4413f9d3a3b847838ef7070a2e2c1f28b7e81af02fc06b905706ce419409f8123074504fe31b81232771035e085816b02da059cb31867302ea0c1cc2795570d1a46ec3c9961301ae11440ab8205017e051498f813e828b1b140738145174e149c0b484951a5105d60b6816701ae1144968416d82ae0aa49d1868d021619cc3dd416b8d1a5b1a0b3d1b3260a0e720abc11f017d054e0cd819d28c5052634690570a92162435496d88217239408590572522042c346815282175a340a48dc30215052618283630291042e36280e718224e54b4681570d1a19cc085809f012618944b1863d061e052491783330d52059cc4b81d502d2045c88e816b282a4c020b5c14f1ff212720b4c9cd13b226ac4eb41678666149c88e8117023a4abca9f82628217055c89b864502ce1aa4085814882cf19cc05f8aff245e0ccc068d11d01a1055e0ab965309aa15249e986352a65055e0b380bd02ad059e34697cb09aa11ac9e9863b0c6a419494c92af02bf447412f415788da4394a494149a04a4ee40a4863520ca54cc0d185d482931a340a48153813648442a58375295505266e192d1226e584cc03813f87a60faa085c68d0ce60a9400192e90aea1c4418381cd276d0426bfc80dd2949040e10f8f5e81fb17b454c40e7819a019a06bd4932366518a062cbf92bc62e3205bc81900a101fe34e88430ee643ac4d1807f168102163e9951681071ccc21c407f81ba4fcc16885d121a1019e5db8067180217d4c478ac080cf01fc269806717a901fe82e8bff00fe2c5cbef8bfb13562fa203ac3e500ea2f5409c808280ff2ffc56086d3104201fa041c1db28ed020610885ed0da607fc114407fa57e2fa203ac075180213045f44075896a01d458b8be920ba2ffc95f88210da62b0203ad7df17f612f45f440679582121403a958500cd01d656098d71801019e5db83cf0df22c5cb3b8bff0b522fa2026cf4f048e092476a400f80ce003c05e911d205a5c22007cf9300ce02f47cf843b01723ad405d8f650146447402680751f46159c200807f0212390425480c50302003c07e407f9d6a363c6fe808123be0ebc3844075800a019c02680bd1f3e10ec02580b91d6a02ec7b280a3223a363c08881191c8237f40c0807f1f4a020403a91e123be0e0c1c282d30dfe3df43d1915904de3e9a040cf651b1e090c1258f5722463bba03fc1810aca1122033c005223a363c02790c7239600d47778f891bfa01fc7d280831f26111c04087030e8a02147d18111023e39047128eb51f9e031c25780a500ce477c0d786f11eca090c1c18267055502161d4848907fa1ff464b8e4102163ad2041c04f003202141f8407f809e006403f918d1f2501fe863911d2396013c00a8035010602dc6fe8f891dde01fc7cf80e7096a12241fe98351b7d020e6fe8f891b1e052c0a98082816f013c00c80b701ae0fc47c940839d064fdc04140d7a3963e2403f8f9f218e035c073d8111f45035e25a83fd0d6209ac4df40b788a201fc7cf4085a3963e2488e8d8f00fe3e7c2268083884e3e62040c7a90e4250747d181110b7a390203fd1cb1f1244749f1407798ce60f203ad11d0232363c95591971bf901be228957a80b31a14a2f405788c24d4a02ac5110869014ea15802f2f1a186411696ab0c8101462f394f4807b537caca8543284a468a011d21f04760cfc1c58d0c80171acc7304009967a5e145b74007930a01944fe4005800e00140048843265219f42f898931169001e002800910864ca433e8897000a00244218007265219f402a80570016368c476803d1169002e002800910860162003c00910860014028800b0cfe1a742fa8923000a001c0048843001619fc34e85f529de0f742ca802310ca1e6ca5e828d0c1a4814449400b80a20024421800b11c101460028009108653bc88783dc80470024421879b0efe0014003802300a223dc46688a7055e53bc878933b07b9014600488430efe0014003805700a219fcbf490ed04461a72028c8e1114a51243c6876900ae015490581f70f221adc002805304d610e435d92290afe424cc4b888c80470024421800a80130144011800500de00246d1805990520204994400980ea07dc028806f0fa2501c02c8023000a09ac0b7806d00121a7c25a854b000e0e0c0b7823905220ccc11d80770c1a0a0c1bf866d042a504c46880e5126501d6011800500fe016402887730666020c042985100e90216459952511a1))) (q (ReplayFast.packedGroup 6 0x51ebe585230afe277c30d92110db61b7c2a4926f028e0724a029841066a1ca20bbc57f02ee24acc7388f1101d05de8248e5b06aa5f2c1b285230afe49140dc80a107aa5acc9688d6f016a1afc0bb4249901e09244c3976086cb09ac1b2820486cf048c0074249901e0924bb043658afe0d5490897cb1b86186c36d85490dae0c64048929886ab0d9c1b2869306aa0a14044435586aa0d9c1b683650cee4c64658436d8bd203321b3c35506ca1a34349802f156e1514550435586ce0d941aa857f0d261b141b684c70976039c04486b50a12178ca7c436d86ce0d5432e836d28120e621b6c69506aa15fc1b3836d06ce0d941aa86770cba07dc13597930a2a15fc10094e124110db6b1493c321250d9e346869306ce00bc1b2854501990d9e3468693005e1a540f48b0c86cb1a3434a869306ca00bc55681e916050d9633b83650d3e210c1aa857f0d2619741cc8523202a03342f783671aba5e641e68c5686cf040451f436586aa19741cc8523202a5bbc0668bb126310d5634a832706a90d8e332866906cd0d561aa868d06ca2ab43468ab70d2600bc2c7836286cf487c36a920486cb0d94346869303d200ba1b2c68d0d2600bc2c783550d2a2c0c58683638bce185a1aac68d29290d4e1aa86930c524e3c1cb93670c660d4a1b0c3cd081e3f921adc6b52d9901367a7804d1fc235fa1aac3950bf21a3490c861b285a4194a99930506ca4ab41a9d1e525a10d1e063821286531484268946d113d05de0bb937502f50bbe6de82ee8647178431f42959c86022414a8f3a862b17744f1897113a90c3e1508aca85ff048c86d42fd8c7e1b74b5086da85df2b143a442eb8a9a53a2172d3890ea21902171c4bd07d90b8626484c317a50b3e88e93fa81130bac0448ab5059e5f7c1828beb05c22fcca1b93b9169e178435b8a5285c30b3c1708ab501125f7c5f582e313a20cec18281ff17921a4433986c5300a079c2e6854f079e3bb47c3902f25250b8699e808985de10e40178beb059e02244e8833b300a625c5f28bc9054611cc3ec950303cd02261778beb0a220b945f98439005e19cc0448b8316160b3c0d59667169e0b8491742ef85ca2fcc2bf8be5156a313c58542e596160b945f5808917061acc55a82cf05ce465435d8bc90a3247444e842e786920abc3d0877b0df60e1c3af952485cb02245c18b0b06921acc55a85110d76405c37d8794859f2ad417581e7059e5f7c17242cf956a02245c18a4905ce0bac10082051aba1e6c14b8beb071a06ac4e8818f16164e74167814f0ef604e4a1a418f84020c1499e8c95031d0bae55a98d7005d022604482e78be6079a044c2e7017e13545f582e701122fcc55a86b314a50b9e55a81ff005e017407488430ee643ac0678b4e811302240858bc8811304d40f38673156a24f4242808905cb1be458542e39792156c09c843f09490b860d58ab503ce0b8435a8be50a3a271c5e442e1b1a6201c28281e70ab61194b94907b097e14a4bae802e85bf549c9369112859f2fac1058b4f0d6e57e2151c6b523550a862e2839e852b16cc5b441bf866a06fa0b2c2011a2d020e150808316f2179c0418b790b1e089c09c816515be10e45bd829516fa1acca6e429581062de4544829516c90596113813901062de40b28a1f2856207440c877b15124c6c9158b272d662df20b2c08316f20a8c5bd85e70ce6163c113818b1512169c409881d1ffa1dec8758b27057a5acc867922f16fa0cfc34097a102ca2dd2151c08321ce2de2113c227054307fc544422785422dec1138adf01d2210c40a808316f2178c637422785422dec0418b79044e2a22150cb6501065f7c5bc8adf01022a22041c2a315122dec15088fb059e287c0418b7d29721d3459340838f0a4d9c36b837301050b3e1518b7b16ca17bc54495d91aba2df442180e9221d0a8eb6b82a195120a843c282a306da2c9c2988b7b01d2210c154c773277d0a8e21c853116f50a862988b7b05421d341398a1e85432c9c5be8a8929722dea14ac58f0bda1a24369877f104241ac9d2966485174bcc53140fd932226b44b4897d01fa2742141c18304da06643a3808a8113412434a8c7d26ba50b418080892e2a23a213ec0e9108617c4407946f0d6a019a13dca211b462ca2074c0e90be24ca433e90f731ae2ae2074c0e92d6609ea074c5f10d421a64a4a85f10d4209f46e196b3096a4ca433d8677097e29343d9989701d249c213ec5f10d4243dc5de427b8d321bdc6e187bd107211ac2fc923a84c308141354251941e09841288a1884c30f3c10289ed060a59dc7728a13142e42b4b2442518be2284c33e932e8497092c507424d942229e2125cb3d019a2dc459f42499756191c32990d2800b00148c04247800a3cf2120c00504f508a60029172832700140c94215800a42ea109c00527e907c6002938083d7001437741e5800a4b020edc0050edd075600286f0839700143764011800a00420d7c0050dc50686002871481170014045419d800a1c320bfc0050e2505d6002874e82db038c29f8b3282d728dc62e8a2a82d30f440ff81e50cae19642d594b112b1059ea1183f282af2e4c1124145879a32ba09fc3232315042e26980be81af04fc06b810b2eee4ef437597690d1a02ec140413f81ae042c36280e7027e05142f28157151a27dc8dd87ad103a0a5c3ab822a82af) (q (ReplayFast.packedGroup 6 0x2e8409c8a9f01c602d4a7e89bc816b008c5dc8bc1001219ccbf88bb306722e8405f84b52cfe0cfc70b835e8153042c004406d8b5e08ba011c023019a02dc5514023826e008c06480b7150e0024a668337054a0342011c3830d02032403681e7016a02dc011852f02c602a4360833328aa06d205ac1e70bce01b40718dcd00120e0c011852f09aa02a2011c3830d020324036816b14ca008ca2a885c804722bc0048673245e433c15e87d1280e0dac932806b016a475c4bc80230e9105ae1c180c9019a0b4c108834901be0b6453b82ad280e0a7c3d54163801219cc297853301524c2c54d413783ee179c2c7806d01c65372069c2bd0045032603680e3118627c405bc06d01c602da036c06d01920334282800922ee0cec4e040c9819a034c0368a3715460b4c06440d380da034c0668af881a701b406681e9154501b6069806d13e214140048673202a432a097c867043e208c2df40df8b1e0d3c15b86810422179c48682d90efe1e0c6e0882509561702069c1e900da002406980df20da2b3c09797df23d504be0d6800881bf283c15892331fba0142069c06d0a0a0024339922f22ee0cd41a2406d80da1414004858f0bce0324069952122ee2a1c19a923710aa05644bc40d380da0324069838328aa07ba069ca65001214143398a870d860ce44bc85a10a2e455c54b40c9801250ac40e877b0bce090c98d820501922b3c34880d3164a5b1c0c740d3a85620743bd95f1055a034c00440c9801250ac40e877b2be20ab43b687a10a0a54848bb8335019214644d480d383de0d2c19f820d0569032656e83ad131901b62828009285607a467588130efa2434543952114ed01ae035806d219e0af4578926530b204dc8ae4009819a0024064805d04d210e41cc81630cc219d433187e701a604bc06f8a2a825f038cb7b81e681bf038c5768a9701be2e72069c3351881032600480e301d2211406480d31076002409798d70b4104be1a285052f7219d42688311245e4302069c00902d603ec06480d3312e27c451986f30495034e0b580090be203ec09780c901d2211406684e5003e08c42a78ff7034a05b40e0823b219e08e43978af11dea182c7ac97571fc610dc7a58f4301a505b651882a3145d05ae004812f01d221140718139107504be06480e910823ff442185f1019a038c29181c51bf604bca04833b0cbe0004993817902d614fc5d2416b82da1e243b9881501c6064c0b5853f0105064e0a28a8728aa42142d24179a80e05bc4da416b8686071a097c0cd02d503260748845108617c406682731aba2a8ca3780c91bf6334a064c0e3069a25e201ec51709490026064812f007a0d5c3f580c9025e00f400490fa807b2a840048bb501c605e401e8a350402064c4df850d03f21aec9f08ba30ef6036c165865719e6094a0c9c0cd001210940bc852301920cd40c9909b1745064e0bc852301920cd4550803d146a08040048bb501c614240f693e1024e036c63c403d82f203345e18aa1019200245da80e3066661445d184730a1200f4a04818931ee2164c5d87f901b62f1cb49987e807b00240bc80c9066661445d180cd025e2dbc07189bf1bae1e6c19982bd047600f20bcc12f16de032415e8009176a2eec0bc89bf032603343a68bc3234214b40114193946a2dbc0bc8aa101c607ec96c417980122ed45dd8507025e2a8406482bd01c60cd40bc8a352d662f0c296820110b24cfc3fc86590c9a20b492c8cd882f32eec55080c901c61d349548a52825f2a840bc80c9025e247c0c98ba30cea05ce0b99368832700245da812f15ee03240718473194e1d34017417995ee0abc064812f066603345e18009176a246c5b7834915ae07fc29685330a6e14d4843877520e655e45dd819330a21c845d197dd02d104be51a8af700122ed40718aa101bf142cadc40c984d22a840048bb501922eec28383268193037c066945716de2f0c59e8aa1019228d40048bb501c6142c35d843d26ca26fa06fc0c9124228d2064cb3d154200245da8201075500265508249146a1364161814b0a3e0804004830b066a04ec1b2814702f2082c071883b0fb21aec3bd891b174606241e9913d29f6399c2c985910192037c097872303950d9600482c325ee144433a9793177500261248a3504022cf492f90eb0ee61e6c0668bc30586002428f833921364bda161c9bf049228d407181f9174611e428e990084932a84124836506760b0c1934365849226fc28c8b3d0562038c0668bc30d76372c5d1936518a62dba193d0ff16790b0e97b851130a22eea124c74d005e038c0b789bf0a3202de05b883c82c7058c21c979307310726020839882f305e4104414785865912020c14700820c9a0dcc16f0a95051e1aa80410c361b6c2949211067e03a442687a11096203409c89df028e062c041838705224b4423089e70ad1051e0a383550c361b6c29496b31b860bf4074884b101a010409c869903721bd4262856908c20b94c4485f8828f0d5430d86db0a525acc90883751b864124074884b101a210c3eb85f1008204e40f984570142051c40784f70d6e191c32886f5049a5d0c822848d0ad2069c06d846102e202d496841b98d6e03a442181778272203a0a3c0e9108617c4124404186ca0d540a380e9108605dc8248e5b06aa5f2c291833b125a5024973800103720284020806b19f5) (ReplayFast.packedGroup 6 0xe6403a806d151a2e34bef84d515c6042682e81e91715034e0b2858f246e056442a40c5879e0022042c001245d01d603a80c501ae034c5358067010a1d244bf92c51561034e03a80c501ae019cad68749267a59dc5538abd1562454c00440c5810a01d406b80670d66031499e96772c8604e42f0800902ca0424341813f138a5c740c58a3b0356034c5168b40827f01d406b8067079e29b44eb90af13b104265e2828f1399031603a80d700ce1acc04280c50eee1dc43bd877310323ff43be879b0d7625d409c82af2896410c24284d3062a0844084905d17ed0316062939d1325031603a80d7010a031406e813f273a25d209fc0d700ce1acc35d883b0f42205c08480b51621042606b80670d664c1cac894e309a641740288b12818b019c3598085261a2c444ba81ab02b61aec093873f29464c1c976906f2bbe0cfc0b5408580da01d42988b8b01ae019c3598b89151a01fe2f38a5280eb01b403a8399171901d603a839917f101d61cc807516ae01fc528808518e2019a042c9db010a2c549628be6810b0af49428be680ff0e64ad889db00da01fc14b80c480ff2afc10086b30ca64e1407382cb0f661ddc01788192cb901d608482b100fe07dc87587730f360e6403a407f84d607fc87587730f360ac403ac9db035656643ba8067067e0d049088695162901b60ca807f00ea04fc03689df00ce033ca3f816c80ff01b403f951700ea04fc13594330322021203fc07f032b01d409f89df00da4bfc13e407f80ea04fc0ca826b03ee277c03386790be2311c03f4195832a1d240368075027e277c03385f12b6e0d5c37a87172e0906560368075027e03a442189df00ce1accb9d416da972285203ac06d06060694085800902da01d43a4416d834a042c09c800900da4ecc2f080bf096a172c18181ad01ae019c5ac854f2d3a05940b68bc5292e2f4451d81ff07ca3bb47c8856d032905b603685cb017e12d4085800901ae019c0d281ad02724ecc2f08303079e29b40b641ad93ae062cab686f4834b5f7c036413f834a01b4490806d0fd206940368abf035a2d5c5fc80670602119c19f8be703be04fa0d6c1a5317201b20d2c06d21f62d5c0d2802f14a2316c55f41a580da033c34b8db5037622120c9c60d2d69063ea9c80e682f30f448b4895880db0e640bc806d162a05ee37c800882f301b4084c399157d01b605f84d50012042c183810900da01d65588aa702725a7455e80d7079e42bc03a406d821604e4183800902f22bf406b80670d665a745e885e5153a28ec19b806c82f3042406b8067021604e41838009017e12d41e7816d03fe32a20b6c9cd215e5a744ec4109821604e4004848f13ae2c440c5810917c505ae1568ad5272e281a0b1c1fd2ed504de35d901725ca40d437d865720d1036600086c2819b43dc42687a1222a5b6cbb640a98156184c3cb8801034207c402482d680f70f4489e400181b201ec08b98c70012058c25a8001203a043c88e8029023a04dc6488c17019a315461b8c7b014e156c05481552bf904de35f80d9022e000488e86bd023a05ecc6382650ce609ac67c40d98012058c09b8cbf01b232f41fe90a91971036609b80d9197d04de00481630802101c65e81371971058e03d80bd22c2000435e86bf223a013c132803502da048c08e8163193a30b40b58c8682db000435f82650d7a330464988511842047c63f816b82f6633a0b1c123022e312209bc67521ad03e6203800881c7100400440cdb1863272064c3cd001102a625c8bc680f7000432086190002191433985f8800301ec0008673196501ee0008637000202a4206930519ce318406480cd137201ea054c65f0cba02a407195ef0032408a071c637000102a60008673256217e46738639019900060048673000217e495480bb239a013c66d801907ea339c1fe8dde8003038c32f865d0c76000405485df040a19cc05d91cd223a013c00c83f10e0a5da46418cf88153000413f80bb18c20aac64183010151038e32f825b2ab10336004867519de0fec73440c98602331205bc3d1090d02a633982050635008e08c811f223a306a005c1fd0015002600480a9026a02dc01180a900120324bef8af48193008c5b680e31742033407c89170152156c09b89bd01ba03240f3413781f203340548009123214a456b40c986920abc23882cd0ee21de43b983510fba1e6c24683890a2e0322071c0cd01f200240548023099e038c33386770d22507c57a80db06924c343b887731ffa1e6c83a83890a52069c2cf40e381521484004802301c654f459d81371d2228ca09bc0cd06865d3407c40e3804626f428c80090152351c2f08521019a03e4011867301c60594519922f09962cea066c023016e03345e040f9804602dc54f40a981f202a499e800881f303e40549677001103e607c802317722e845d987a508e6038cc7b40f9819a00240548305004603e409b816317822ee454f8ba116da03740d593bb03cd058eb4e8008826f0024b4e80a900124ecc2f0802301c62ee45298a9e81f304e4011800901f25a7454f40f98152002434880230ce6038cb4e86ad137a17849d08165067628ca064c3490efe1e6c432904301f20e1ca2594bd04f202ac29c8228815302a405bc531001102a6066802317822bd40548b6d153e008c0719103016b0b9c35d40a980462bd406680a90046))))) (q (q (q (ReplayFast.packedGroup 6 0x539a0bbc0010b3105d60009368827f00042cb40038002000a080c00120350386000867080eb371c867823b01c240a4a39405d80ea040400485ef00ba04fc06d80d702ea063c0bb41758872156c1cc814b0bde43dc420884d1ffa1e848a181752db65d4c45f8349297a09bc4f988b10712112c14c81850451063e0e480090bde19fc34e88430ee64c3455797af196104fe06b85ef027e05de0ba85ef2bd905d60e48a67160a5764501413f88720e640e281c90bde19fc34e88431082213440a877d0f420f349d485ad0cae05d409f800d274e5284834838682eb17bc995416ba2220914b8f413f8bde0f342858c56825b0004816918d0776170c18f931482133ed4006410188720e6408097910012017404184c7087204042bf81090bde32c2084c6790cfe2baa080c0090bde017400680750392020c263896d0fba212c9ab92a715d501d603a839881af00041cc940908710336000926080db1344a80825280cf08940cd84fc801b003409680cd00da00240338461188611945c44067819a04b406b80670105035e08080cd025a2b8c00684d302122a32033c001025a03345bf800d01ae019c0808ae3001201b4a278b892dae1354bc9891917162cac1bc9191069e6192096c12d001a02fc25a806d0672002409f810b2cfe04e40c58bc5067e11941f680d700cd059e2578f8c827f00241e58485001a01b419c81c3060e0e941e982a5040a46ec772412d801a218c0364101827e002408083cd1fca206c3ee81672f322a9c8208ab082030004006806d0202172c19c812d02d647045a0416b801a04042e5813f001215145a54167800201b4bf78100825b003408093b30bc204b4004413f801a04049d985e10606172c004969d157a2d54096c1ff1d910406066810117162a34004800d2fbe0c145c480d703fe2dfc033854f0a5e0f947c88a7f1dd90406b3b800c81cf1d2409c84c309150336073800d019a29acbef8001019a003406b80670d6601b42988abd0bce04044fb9015312e1414a7c8aa68203003406680d700ce1accad788c281cf039c169806d067604042d781670bce084400680d700ce0d240668383312e04b41bc8b9304762a9c36f83d10c1a1332096c001312e4054a1c81451e61040600680cd0a622af2073c0cd13ee003406b8067019a01b4b1f8529123244ea066c00d01ae019c06680b501ce033400680d700ce01b40a591bb008241ccabc9671210e02ac2af8185089609bc023822881cf040428280e68203003406b8067019a02d635980b481cf003492e806c819b003406b80670d660334bef9643267a178409c8dcc819b01b400680d701ce033457e806703fe0f44849819481cf003406b806703fe01b49aa8195078a0f44ae98afc819b59bc33784d30a4a4bec0e284d712325b44a20408b80d61f42020c2af06921dd2006c00d01ce04fc080806d001a019c09f8041312e039c2f780fb149e624c55e4075b12e303421c400d800204fc006806d08725024bc98075142a52e44fb4075827e063c0068075011629ac54685f1052e07f40b580cc8117635c09f4075800204fc0c7800d00da10e4291979315aa2cac53e953b2a4e12d403a400d827e03a442687a110823ff4424882510861e242f882d30cf2063c036814b02ea05dc0c98a2311322854b89911103624f140c2826f0156112c045819d0eb61cac00681e1025a5de20c9c13f01d2064c42186b328fe5e644074177800201b40c9813f01d2210c359979302ed064e0c9813f02ea19e40d28a150f9627da0d2c13f00da37ec1394193800244fc0364175800205d4c4a806c82eb000409f85f1031e01b4a04819302ea020a0c9c193027e03a442186b3034a14fc5a041a5847201b419d813f0be219e411d8391219d064e09f80e9109a1e844208ffd1092209442187890ee617c4169867900da052c0d29713222206c49e280ab030a0a44137844b011608b4bed81f721d6064a0d2c00100da04fc2f8818f010650240baccb51711022e1a1971f0626195c15d82b9025a1cc4391880102ea022c309804b0b81064e09f80e910823ff44218789102a17c40c78a8d154e0d0c8428724831f063c09f805d133e01b20c7cc83027d05ce000817282d743dc42187892606064cc37413f957e07fc0c7816b00da06945fc9897027e2f4c17091b4834b00040b5940900d906563598191a27a2b1c35d418f827e039c55f818f2fc22c520c7cabf027e039c92f8b570d6605ac036833b027e08ec11c80cf219e2bbca9a8b8c82d704fc55f8a51040205ac58a925f16ae5acc9c2816da67e195c064913c82d72afc5288201027e54943bd818f157e294410095250eee1f1440c816b17f204fc1e684651fca10b4492802e82d729440b58b57157e080409f925e82d701b40adc0012f2504fe03696c51bf656f203ac3490ee21dcc7fe879b2f36512a036c07500da0e6409f8abf2fbe135406b8a6b20ba019c55e86b306921a142f392ff229a06d42908aa6827f0e640ff813f02b600bc0f4858f0bce2c540b580e70d66542ca6e415b82b600240b5c13f0732252c03a85f302d641e49c2950b1b9905ae2f9839913b64dec1478bd282b704fc0ff8399162a0564bf0910f00cd05661cc950a827f01b403a97df09aa035c82e80670d6604fc58989d90a3202d209fc0d700ce1acc03a97df03d2179c9b18dcc80db) (q (ReplayFast.packedGroup 6 0xa94479972d306e17e406693fb23d21274333866b0c32177c8bf9216819b1864066987280b32acc004400780b2001a029c05900a50e4602c83b286fb01643a1437b80b224ea1bbc0590c590dd602c84b286e701641d0427580b209d2174c05905d10db602c8e44805f0164017436580b233e21afc05920ed0d5e02c98ca869f0164a98434d80b2533a0c4c05903110d2e02c9570868b01649c2434180b23112193c0591c3d0c6e02c950c85930164164431380b21c7a188c0592e810c2e02c957686070164ad942ff80b256f2173c0592b250b8602c88c685b701644a942d780b22f2a166c05916190b1e02c8b50858701645f642bb80b22ada15cc05916610ad602c8b90855701644f042a980b225ba151c05915250a7602c8a8285330164538429380b22ab2147c05915d10a1602c8b0285070164520428180b2295a13fc059145109f602c8a5e84f7016458d427380b22e62135c05916c5098602c8bf484b70164603425580b22c8a128c05917c1093602c8a18846f016456d422380b22d1a106c059159907be02c89b083db01644d241c980b227a20d8c0591495065e02c89fc832701644c2418780b2274a0bfc0591331054602c89ca827f179400441318bb60bfa084d6fb001903ee23c800c81d30af407040e5846e187c36f40d7b06e08649c19886815702ac1414077a23a458c03b40cd8ada0954632864080b3016406b80e504d603ec06640e581d2210c40a85f101c903be09f81ee819b016406b80590212070c07781f70be21b94074884322f60332084c5f101d2210c40a80ef03ee309434c85f101d2210c07781f70dca0422077c0ef00b209ac19d81ca82135cec0cb40fbb12e0162075c1ed00190166641805880e713ec006405da82e003202cc39900b2370c075405980b209cc098807314360174b9d86f480bb016413980731436042402e80e910823ff409882a904e627fc3a0855d101d03ae02e85f10262205403981c90c361a5482481f101f611e40f981a5092e60242c6859d321a03aa02cc00900ba17c4098881500e6054402c8d5d055209441268fe50af105462bf869503cd04c6421825a821301cc21c8273144a03a450d857280b3303409880590106450c00440598d6601cc084879b0f3a1e844078845232a03a453c805914cd04c655782851571042602e85f10af601cc2f880e928de210c4208515102a3ff412688b1278a44440d8971308960a64149818502fe00244008fe50c2503960fb80c90b5901ce13080e500e60cd40c981c904e604e42f8946f148503be074884502110396606843901d221140778131021101ce0398398819b47d44074073840a0334039851f001a10e424281390392136413e4059869219fc15b8151030e1e04bf482db10b6039402c88310f0e09e43c8878910da1e6c84c9111089602a2072c67f030e1e04bf488450d3a0544282812704460034106852909fa199c33580e4841b0834bf4422389b6083611193ac830f0d243c58867041a611484c84db001905461a48151001a061c3c58867308a136c84c418782a2003415b867f0d7221143c0869d2fd216c42da882b09ba01620a8c2b7069219fc35c84d9041a21143c092470d3a5fa416d85b10b6a20acb648059094605440c3420d869214143c58867308a61bc84c909f024e08b4294860d27d1039615b83490cfe21143c092470d3a43c4bf485e10f320834111835101ca43cc0444249897200220fcc465001107169d3800c82a711cc2878c6282930ce406c4143866a056c23b40a7801217cc0ff83cd0b5a206c3dc8461082e104440e87570456050c7728c99022e44740878de1023a355c7148e93014e12a40c08a53071d050e00485f303fe0f342d6881b0f72118420b84b5103a1dec40b83d305a2036c9388108822714840899736825b27fc5398a9519d62b2a080cf871f02138473f401b89aa006c1e9801b204a1484aa3401ba7a61a3400d97df27b24c8c83295330c6204b40fc401ba04a047481293d3017e2394346801b203a045c05e911d002600540a181710c6a4194a99899d02025ae419e41438afe1a340a9987d12ba48e40a1401b8b161b04291858904f615fc124801b0a8e2394bda902502921a341408117017609fcc2086d903890926472940b049209a4004427f9a9a002213dc58b204a0524c3e852311ca5ed41248009022e3534a058269853a09a477d83fd1e0109a620084071df1092647282048367028494c9668829f1e9c2c540f1849214c40448a8b029e03c40ff81e900a22b8440e88190ef648ac875827b170d053e1248531048603c4044814f15c22a2c970942b103a20643bd922b21d62e1cb598b28829f02242c781b3029e2a2a078c2490a0a146428a850b0a2226b4041800d170211e446d84cf0932036c0e1905d078a2a2c5108089040203c2124c269108609245454269970a096e074805c84932054124805101110926124824b8be60022124c77303fe43ac5948d5d0e9a2882122c57f00190006000914084730004427423180024052117c001206507ee00083bc83f3000416341f1800235ba0f7c001076907b600097f083cf00043dd41e1800231320efc0012615072e00093a0838f000482341c58002138a0e1c00128110706000984e83770004c4841ad8002614a0d2c00130b90676000981c832700043ac418f8002) (ReplayFast.packedGroup 6 0x17dc31a863b30d25f7c18286af096a044408f82c100aa026c13393cb238603a4037968100f637d417a83a3259a4b8402689ed0686361a03dc111058202f44d0406f9dbe3b9c6ee8e271d1e3bb422380c7095e084a02ac3050d221abc08882c1002e085c17d939f057a0694302400380de01ec02a80032092022c31a901d20ca54cc00998168117022c1c1805500064124a9492d080ab01ec04e96630126015402780ed0366368c18285d7023e409204ec07b00aa497419d806f00ee447406882630c6e0a9c8328baf2a65000e03d868d00065ae402a8335013a4d6c045838300ae081430d8dc3028648f40ee81f521720c7407083190b3649bc06b92d1223e416cbd9899502e1035e03d868d00de015c42b408b80aa01bc2f0808b01ae0a8c073820b010606a413f96b3051e0f4408d41a980aa06e4073c08b01ae0274017805500de178415c86b701ce625c8a6808281cf01bc04580d705720a8c04e802f0bc209fc2c7823481af015c0e987e90005022e02a805701160cec97380d721fa0f6400140d78116015419d81cb0a960154045989700de00241e6833b03960034041847324ba14142f0809d00ae035c548853d01cd035e06b904101e1035e3ed87df10321dec9df8e8b165d022e04596b30fd2035c02b81a905de312c51241a981164124b5987e901ae186c0f9841927da002206bc08b2d6601bc2f0809d25c22a4459780c919c1022e037820500121a3402a809d00ae000c06b833503a6082cb5c847703ba5e1c970861b247a0f4c9ca81c115ce1be4548407b80de02742fc4055801206a403d81bb00de178404e805703ce1d24045897713de0154548408b8012015c03785e100f606a40dd800303ce1d24232958f1862186c908923d067e14a416e808b01c216349d4881b103a20343d085692a8646da0f3c3cd03fe1be456141cd823609ea0e0cecb0d52605c13441bb8352000c02b81d280ab0f340328054835301ec82486950c365acc3f4923d03e60cf406c84ed03cd022e33595c480f706cc04580d90376370c02b81a9247a01ec90841bb835248f46e1861b25a20b9412b84572359022e0d981a91b86186c02b81bb01165ef20ddc06f013a17e40d98057267a149a0d9c05718e2000a0d4c69506c6000a0cfceb10d523b0a037c06f0006370c0d4416f86ca44f20abc4030011022e1538695224a5534175913680df48ec02b8c7101160dc4047809b012a602c31c82fd0dc219a4037832f207608ca045c08b2d721994890408bb016140c06190c4800705bc001808b0d1a015c0ab41738bce13320b7c00301161a3406681e68007022c34691250c36370c91e92110a9a05bcc04860303660a1c27698a9280a000c0d2416f81161a3491e854d2422627c6e191250cd605bc0d981ad280a0a9c1a980bf0d5209c20b7c08b0d1a48f42a6921128ce05bc0e0929e82df022c346861b00ae5ef20abd4ab210648f2072c2b1055e08da045c09d005e03941b280cd011607fc14c829d05461adca9740e5813a00bc405809d005e163c02b80e50e920a7428885e71d5903969ce90eb046d027631086930f0a4d9cc398595315240b40dd408b80ae04e4c4b82e680f7469cc0b40578afe006c03d83552f96186c02b831d24221b7c066835d035901ee30d857f001a142c00d985100ae0cdc19881e705da0024332802f04b2180c230941a80af15fc006850b0c36022c37b873300f600bc33283550c066144004841900ae535a045c61b0afe07c40458355247a1b740f3831906de0c7c11f819f043a07ec017820506ca0c24765408b8c3615fcc28808b247a1b7418b81e6811715fc30d831d0cca0ca4301407b8afe152c37b94ab2f96039203ac2c930a101ae04e823b18e25e3401783330116371c1b582bd065a049c2c7806b30761f441539137259607dc03a898b0e5e166c30393910832107400682ff0682139c7a187f50bc250c2035c07b0666621404e807b18e208ec0458dc700d600ec199836906d60334ad4408b813a01ec63880cd2dca055c045820b22da00ea045c09d00f631c40668b9304760ccc39387d106fe19b41908609282e2cd203dc09d18e2027419f80cd00f61acc0e681ff041901ee04e80cd04765e34017833f011605bc03d408b8272179ca7c810080f708ecbc6802f00f6163c199825d053e4bac04e833f019a022c1bf834b02720ab415e817304aa0df49ff820c80f70274638823b013a0cfc06681f700f607363598653068a0834139877502de0ba203dd78d005e163c0fb813900f60d7c89e407baf1a00bc2c781f7027203340e6807b01050736bc6802f0d02163c0fb813910a644f4a6e86bb0cb63ff41a6860d2f424814006866d02de0e2cbfa41a3a67e08320b9c00d06820c2c1be928e8203062c041930702a1027611d809d02020ccc042825d02425094a10412186661fba080c09d0476251a04ec33303be0034c2880cd024202741b5819b03460c240b9818907a604020b9c33303be056c210856d00b504860b9833302b65444090417386660dc467497cb30a20d52090c0cd0666077c0ad91a3284a016a066c33700ee0b3a059d897019a0cdc152830108ce4edc06080b3039a17e49ac85953055033619b9851054a0334320875d0c890336066989718a60cdc97481732a22594c1c082ed206103362339129024204540e6989718a6))) (q (ReplayFast.packedGroup 6 0x1f6c3ef87c50e7e55ac0ae84e11a9e4d0c75e41cb80c6065c0c981a70396161c2c480c10a4212d4149835727fa1f6c40c87c52ad61064c39942b005d072e03180070382015423080c92699070635986b5048a08320ddc063032e01540c98003041a1acc0dcc6bb0eda0c92004c415001106ce1f1800883530f7c00441a5878e00220c7c3fb001105fe231800882f71014004417787fa00220b8c40b0011058e25e800882b3130c004414389b215620a0c4d90905003627f800c827b1404006413b883a003208dc13d0019040e20f800c81fb13c400640f78a820032076c13b001903a623f800c81cf147c00640d78a3a0032060c51b0019022e052838e80db14840364005808e0012040c50f048101d6001916680cf022ca6d40638006016e02d860d00c601ac2e7406380c61d24288820d019a0a8c14e80630e9201d41a1806710b9018e14e820d0d6603340e1805510a64354151880f10ca211c10686b30386015441e8819252e002202dc0cd0546083404080630e92016c0e1829d06861acc02a819310a6196c1bd960a80b7083435983330e9a02140ad9851005e141402d83570b1e2372040c08100c61d22040c075019a0a8c10681df03860ccc02a829d0686196a031c51100ea0334151820d0d665cec03140759bfe0832031c0630cb5019e29782ba80c7219419f8343297a0a74867829880ab14640ac831b05ce11e46db806300ce064c0bd817f00aa05dc7fd406786360b9c03a82a903fa019c00483cd0be633840c94063805e0564031831b0012179428c83cd1fca0aa40c3827503262074100876d0ef6572c25a83610f620a4421540678a3207b2031c2e70636146403a405588fe063a009c0bd08c2000c854803300aa14c4c3480630c6a18ec80e91610012447400b8013003200d403380bf0102094cae984a131423b14360846d21ca594c337937d31c22e4c4818d4d1312390c07e408188c242a401980550a6261a403186350c76458480e801700ce02fc10c8029223a0024060808101ce3d8c087811d01ae3b7c71a8eab1eda3c746c28e3703b23c2405283e307c2083c0c080f70429035e05f80e901ae47241e78efc81d3020c14b8a3e81cf002425c80ed0105020605f83e501ce391c25c8083052e0202073c3e51e363c2476c4081940602044f940c18066015429880630c6a18ec23090a930d2458480e801700ce030405f80e9044e039c076ca3f03fa0a5c70b8ed681d300cc02a853100c618d431d8461215261a48b0901d002e019c060855b08c242a401980550a6261a403186350c76458480e801700ce02fc10c8009079e022480e8035223a178485480e9279e20743ab80f102c62812074c0090422020401f94271e3237ac6b2810f023a27bc14d8e3307263a8a060c0bf203a005c10c80090182022407880e709862c246758a4681cf28e46758afa81af0f3c81e40c1a2c261a4044807d1e063c4c2dd8ed080cf086400485e1096a1aa408884d309aa00fc03380891d96084410f8afb079e3d72033c03f00ce3b2c1f2810280cf000c09c8067147e2f7c580818b03fa63ac1714067a8ee0f3c313406380660154298800f00c602f431c95d701821aac35881172152199c24e8009218e019a060c0bd0181018e2988033001e575c31c80bd00c6030609190c730cd018e2988033001e575c31c80bd30d2015485486ab0d62199c08b849d00c600242f680c1218e3dbc7a2821f1e0d030635881170bda431c06082111e920ff479f40c19e122bec6f28eff09123c4204ec3e50011018e854853130d200241f285ed079a3f1a007c0330a62003c031809d00aa1aac332871a80c761a405e8123009e57d4031400f80aa00cc85480bd001e002402790c709aa00d4c52806780ce00242f98e1703fa3bfa033ca0b0df227ea007c089001e141409c84d30f9e1ac2007c00930d2027402a8033215202f42308003009e431c00b8219001e048c2f98067097a2accb408f1080cf1d2452a870b171d003e033800e813b00cc85480bd017e048c004804f218e5a7400b986904320d9c033c03f2fc608841ff8ee680ab015403380c1024602fa033c0bd218e019c00a407b88261d22033d11d0fa1005602a8033215202f4001804f218e44740098015003200d480c8067053e18e4630807b26de027203dc5d906f20d9c091807b27f21f3204ecc610bb20de405e86b100de04740878009013a3efc7d78e0109123edc2ec8295229208bc00498431a9a4c4a04ed22708163f3203dc00906ce048c7ea8f7480cf18fcac6825f0512114c050812b2ca613546a84055848600cc00185f70c7640748b0911d019a005c0098015005200d4ac6921d010a497402a8837215261a40378379223a002405e806721ca594c8d38ec5218a05040838cd11a8a390c00689cf138641fc4ea406f80122b4c30a93eb2941019e2ad911d1eb604740878585308638646a280671ac6473c750406780120f34779821f1ecd015680e801509aa1aa426998692152019c01198430282026c02a406786f200244c48fd080ab0de405e9653218a05046688023062a26247bd403380061a44b2185f70c6a18ec80e803322c2447400b933d2fbe0c14066958d04be099490e81390d5e021492e8111058263ec9cf911720e2531c033860300460034a8283150832404a019c0350066081434882d30006) (q (ReplayFast.packedGroup 6 0x8040c88055001a088c188974c802305240058003002208340a9829d068600ba04ac003041a0a741a1805b038202542949561037500be0e0800300b6083428a802f0a5202520a9c00300b6065c0e0800d00aa06e40c940118016000c008877b02b6054c359919482b71adc8ca4011a77e002c001815302b600440068231049a1acc10085150321056e3598055001600f40c881ed040201a41ba415384d600f400681c88293020c28a800304e61acc35d877b02920ae49df82a28293000c13982a3001601a413f86b3001a080402a8190801717ac001800b001a0f44111825105260ac41a1814718560a0a0a3c00304a20d0c21e81c3027102064d38080827b0b1cadf8080824f1accc69812680170f4400540638d660982005c0630006002c12841278f36449a031c055000601a40318327024e0944111813b89960542077c05500c64bb40018069064e018c02a80ee824f000c034832700c6015409381fb01df03bc06e834302670b2452d412780060c9c02a801f1076414c0ff82d08237230c0b0918880170a0c041800b02a1039e073823082134b141424103998604f207ed63b0599036e04485331cc901c6040818680d70304042406980d604cc199823b0836173c195861d00e201a406d811a80d3173c30e87bf0e5e44dc034983a80e3187411d833304ba1f4415380d901fa01c400c8fb880d308ecc5382c506660cac20d808f00d2615c081960681e70a0c38c825081df07d412840cb8402345c3279596816f015400180970d6a0c9c06b817481331d240e68280812f0d9481a408da5c236f4b408f0905e2327a030c2810e921bd41008ce10bc236d49544045813a4152017c05b041a14540e0883b0fb220f440c80c900c201140ad802f0cb618340ad829d0a46070441e881910a643547fe81490546405c423829106461692017c05b041a192434086850b4a00bc0468298812b20f440c88531ffa20bc42e82990c921a042d2802f011b17846da406180c20a8c036836502f101860dd834302b60a72021c2930a2a5144ab3401f83da037411140118a46039c35a80430006018400882b502b2054a008c0e70a461ad42928043000601840068011003e1bd41a78152803f0d0c00f40118a0a1ad435d87a10d8200441c3826b041a0a5c52d827c80c31494021800d01ce088c041825106860046282885d23421ad428288531ffa217432580108087000c29181d101cd007e1289721018a557a008c50520261b3c3069898801b025c099833502b6026400f80290006003435a86bb10761dec40b87e500c203cc1b2967300860b6c3a4825b05960594a8f81910c9a032c15983c507920044c1a81d105861ebc25a928105e612c2021c0f30d6a20ec40b967303a203cc29286b510b220341ad812718b2010c0d3965f30690186099800d0d6a000c0ad8099012e018404680ef02de1ad432b8095016d03be1e88060812b1ad442c87f9012903b61068749057651448d840b7841a08040d1401f8212000c006801f01da02dc33482bd2c0e1654bc698730c3208f41dc924e816f04cc0ad80b7013204240068003003e03b4104886103a20d94c398eed08320c24809846f01dd0426017815b0132025c00686b5118502360ad8097011a1d22076c021004a167407640b782b6026404b81090402033c001820b06fa0034030830b03a204ecb0e80b682771ad41579013083261cc99a802e8133026409c41098416056c04b813928a20aec3a48357052640fc3ed87d71032000c106900f0bc24cda04cc1330a16251404c40e981d21612076c027047e4ed430484591f7103a6b68814281330cd407680fb22ea149419a80ed01d2051ca69912a812f082c0308133032e04cc00686b50a120f441b28190812b16343248c18811b003428486b504020f440c8406182660a0c00686b502b6018409c88c3005d0186001825102660a0c00686b502b661cc09c818b083214b414982010d7652fc809400d81da003200fd8f1003d003600180e7021201840468095012e026400f800d038e1552084c15b01ce000c10781090276003409e845f2f1d083e19a823d065a0cac33698d08213039c0748335028e52ec62c94532c0e009c1968109183a2eba074c0e9020604f2099c0030386085419a8213024e142c066806b02661acc2e790cf00c61834107967510a504ce099821581da0cd4109c06b04760caa099c25b066a1ad4283823b00d6487c2e7832b055a187430f813313f2068a006c0ed01ce0032107c25b056a02d413d41fb80aa4bb20fac20d01ba07220d7c1af0dfd01b603681c7026a001e0668365040a092c1e981890b5a3b9440e83010ef60e44a928007223a355a06dc56d1f7101b606d800322b6188cbe6806d0b8d07c606b830d0279079e06b807283bf07fc02d836483bb036c0ecc0fb01ae126a0e9c44d1f710746181825b0a5609820e5c293050a56e41414161883261cc017415d8a5e058cbe041298192169202ec1c108c203249a7404583760a8c03181cb008a11840cb80550326000c234846b041a001c9f880c913021f2439f816102ba036c093805d07a607446e2405d824e0b8402e82bb025214cc14e83591b2901160dd82a300c6072c00381d30a42161c65680c9008a0e6c06c40459b1201141b28d5283a7001c0cb81930526031402a81d10b12161c25a80c127fa) (ReplayFast.packedGroup 6 0xa4404a82bd020a0be408690cf00ea48c41028e9a812b010c0b18083012a2abc5168a78812b07fc9df82cb168a02749e3408d800614bc5578bdf03fe021a040c0072fbe04e203bc51900ed01fe3598dcc80ef010c00380770316006c0418aa5179a01fc05a8afa80ff5f7c003407780ee000c5e64077800e14c43598aa500fe0222021c007060e010a02ec09d2fe5010e02180cd0409010e02e81ff0192010c1e98ee480e3031449740138026001a036c6810d060222034c0c525e101961028ee51d5e3e0c37e8f8680c74474b93405d800e017402183d3026a1d24183800300c62a9455781f90a5e3e0c85f8f8680c7017402183d300c50116341804480c7001c1838cbb026a010c09c80bf096a092c32a4061827e3a2a02ec04302890116297804480b7092c99b4053ad3a001a021c10b000d00ee7c58fa1031e3e5201ac685055e0d2402082211cc500be2fb8006801b001c2fb83f68003001c00086ab0d1e3f640038013225a055a000c0070d82010c00086af0cce00bc01a83d70ada4c02000c007267a016c02185e10a4a1a94006802f006a0004a0a803a801b001c82e866f03c2001c24980d70a42000c430933d0a4a141436080bf0026047403b805301e2003455c8a6924b625f2029c52b02c63f2c7eb818f1fbd0036003800310c2417400681ff00a5016e00385210e924cf42f080d70a0a001c05f800320ba015402d86b5003d016e06d8c0515ae2c6202ac6b501e22b944198b8e80a7001c7828f0f01c6004c78640438006001c29280bf267a178406b86b50a42141404680c9206900f682e8006806b1264360802f20460342017c039006a1272006c6b5003e036a003c24b00060034003850b00b61ad46e6400d800e142c35a8064800f010c00380d701f60174034800d00aa0324017903500a600f40658748807b03240fc803c805f00bc02a80430006001c359864f0ca6018c106825b05d2014cad2816303f220242b8405d80ba000c193800701f601b4a2283c5012e001c07d804300ba01b4a2283c50a22018404c406d80060c9c02a80658192025a02ec00300ba0154059805a80bb001c07d8043288a0f14001805b0166000c50481df19c1010e032806d005e000c02e83130086001c290823100aa47bc0594065800e00bc0368521122101760038dfb00da000c00385210102015402e806504d60b1c34184d10369017602a80810006064c02d80c9032e017404a406580da015400183270102019403881c880cb015400183270102132c09980648167000c1938dcc80db01a4006805500da07040c980c90236065a036c06d0496003402a800709a202da036c00300d2003413e81ff00d9020601782a30192000c040806901660ae2040c0cf001a00bc15180c90101033e017827f000609cc359805503de032408d40cb800e5ac414040b782ca032c35a81dc810300bc15c827f04020202059c1df0103092c67040718d761e4441d9053029a4322036c6b300aa05b2029c00300a609f2032c06d0d6600bc02a8007107a1f1403880f103de1a0ca68806510ba14a4064800b083255f2038c6b300aa5622036c6b3005e0154003827f03620aa48648683260e069c42e82810a52167a029c2010419010e017820d05460d0c14e403d80aa1acc02c8377269900be00380b3005e092c06480b6805f4c7c003401f819262c2008c0d70205002e07d81e6800f00bc00f8007001a0044005830101ca000c1938139019a20ec8298365059500be0058011005e0c0414c402f803e001c006829d0e92002c001820d0f8603aa003c00b0022001c180801f0272002c0668003005e010c01e829301e60a12021c06301fa0aea01ec95f096e1f7c844877b0d66194c10695f104f900be00f800b019a000c12d8281005e09ea003c007001500be359801f0272002c06695b903960aec2388042803f002c0668011040a0d94036818907a6045c6f04011801603341028003003e08340088749052604e4017829d01020aea017c00b0022007c3a48003041a04e4198945123ba0aea00fc01f001603341b2401f805e002c0668c95002204e441d93e120a6007c1b99527019e0db2017c0110272002c0018339001a497c13586f5058e0d3c8ee401f8272497c00f40118022000c0ef800b00da377401781c72d5e0d5cbe88ee4805f002c03681688023000c0ef829300160334141806d2a3e1ddc40c8769014e014a005c00302920044005802f001a000c02d8197041a04e4359880f0f365e1414e402f8e9204e40c981ab01d9002e0a48011007a00bc00581390d6e214c86a92cf0f360ac4001925f00e209440b5828280e304e492f86b710b21f7442990d5259e1e6c158800300e240fc25b925302d6096a038c26102d606c201ec149002204e4001803d001a0c9c0808222807b00440a4800b000601c409c80ef007a07240c38fe7321103be128818b02a2042416b4071805e052400881390016000c1ba807104a2062c093815080e30b4c01e81c900e20aaa017c149002204e401780ef000601a41938101901e2194135813d0de903be0a480110272000c0348327056203bc08081df034504061a1843c81df00bc0778148805f000c03483270022052412882230622051c08040118292000c008825105261acc017828300d2088c0a38055027500be001801104a21acc14981490016)))) (q (q (ReplayFast.packedGroup 6 0x35ac0c48f40813f060c13b82d5013e38340bf8246813f063c1e98192805700ac0b78eab1bb6388c753843b04da063406382d503d500ae07c80e307a63ae2002c0b1017a02e405181d7013e02ac7638e211d4a352c76081491d6e031c13b802b03aa06a400240ab816202ec05e80ab1ad236b46c18d1f05aa0e140418159019502ae05e809f002e055409981491fa63dc40d9804b015505261248163031504ce0158155030602ec05e81d722a204ccc5980c7000a1c840d2874503323da2099ce511c9a05dc725406f80de061a02ac187026601540c982490291064e7e48e091f8a3dac75d8d970323012c0c4c43b02aa02aa0c3c1871f663eec0c78fac830f061c7d881771f55061e07c80e31f5105ee04180dd01c905e608b812681c303b407980d2802300440704175801227220b8c02d022e027a02ac0c50265010e02180548067010ca9440078066001a00ac043002a001a0b7c19f000d01be021806e801f003c003416d80860bc2096c043025905ae298800682d3010c1454167808641c20b2c49f000d058602187ec82bb010cb6f415ba75e001a0a9c1b7000d054602187aa829f010c5c9414d80861c1a0a4c04315a5051e021929c8287310c00340678086019a09ed6ff000d04ee02187cc826b010c970413380865282095d8fb000d049e81280068243010cb9e411b80865b9208ad66f000d044e0218902821b010c8be410bab06001a084c919000d040e02191588203010c84740fd8d62001a07bc043115503ce182800681e31aac00340ef8d4a001a076c691000d03ae347800681d3010c5c740e5808626ba041c04301050386021897681bf010c1bc40db80862a4206cc0431529035e0218a6281ab1aa400340d38d5e001a068c04313dd033e0218a26819b010c51240cb80862b9205fc04315d502de0218b96816b010c53a40af80862cba050cecf28523b7204fc007005a027c70a86a90e1e02840578e0b28c244748e5810f1bb201e404780931b7212a405a800103b2126cb9b8cff08fa4714c2b8e131b92158c1f340b587a60282059c03922a20352057c0a1215a001c04f85f71c2902860038e07013e3854387911d02ee382c2fb84970811027e01680af0142027c8e68df2814300b4705817b0141027e016809f015f381c0b880a18246384204fc3b12a550266004898e812f010c07840958bce4532046c04314c25bd203fc00912f5018e17b8006806303042c1402d805a00c404990c68063001c031803f009200b403f84d3241a15b41028f8307e2090c7c683a90222046488e811f006e38f46fc8d8d1d66081c063803123be075c0d74063800e00b4b4e81e2805b3ba40168007008601fc26a84d30222447408f8e3d1d660bc403183d300fa108c2d1902d02ce3e72016cee900fe090c0168f61223a363412f81110232047c71e8df91d6647841699837043e00fa016c02d223a3632016c00704863ba403f802d2d3a0a9c14f81110232047c8e6804f1c7a37e47598f83002e006406391df042e0fd437f803f1f1a0ea40f2407f800e4174003807f0d620034040c3f50126373a03fcf8d223a001c0218f9b02ee3e0c8e68f61204a02bc357983f239651843488091011e024c759814f2dca086c2ab81071eee3e7471e8e0504da111c25381da80eb134c003405989aa001a00dc24b0192001c00d8bef0e92134c99e905d163a301451e969b013a0844410942e8037001c3a48139031603140ff8c25103620743ee877b2a4a0b2c58e86590d220c14931848a8023001c021800b00062a5455c80110e9206ac269933d00024174539812d15961a2c1088085150a59aca894011800e133c290905d0192001c021800315962a54bef8a73025a4f3c04288132efe2a12005c6b30036002cac780110112179c00f40118e9207e43a4958f00b1002e003800b099e0044089889f0cce19acc5480750d550046003800b0a42133cc6f80110b16618c0e7807f03b203dcacf80a1076e5e7a03fc0070a42133c008858b30c61b140058143013e117c22b807f01b2181c0f982571fd501fe021808520b61902008c0070d8a002c29084cf0afa0044a8080e880ef04ac0034011800e1484005857d117a60fc26781d901f6567cad083b7002204ac00380fb0d4a07c4070400b800e1484267807703b203ec00595a1093101de0038521099e1614c7e807709322594be68581022a488c31a844080ef001c333866b08f61aac0e980758c6a180a035c04301e25644534401ba8ea001a004c07700ea002400d804303161b1404181ab02724b140b1815d129e2014408833f29423ff43d094f30c1a010c04181ab2226173c501401b8006010c0418009031606ac03a8b05155e0abc16f8a43273a07fc3b987750f360cfca50838d243e08ec14881208013001c03a801b00122c1455796d703d22f7a004c0750012299c0218009010601dc1a48035155633ac06f89f314f201ac8fa94d0806b5b5c003400980ee01fc021800701062b5c29980c10a520abc1a484d50b06161423081a7268e00d43ce87990f021ed41a89273095e002203fc0070086020c03a96d71602179c0408a0300fe1414836808515a102062f386b301a501d600380752fbe062a03ac043000e01dc0b180830356156c0408691060a000cb3b96430d5e178404697c1100e202440887730fca1e841c4838d067e) (q (ReplayFast.packedGroup 6 0x1b143068f09002619048e680230d8a037c0c381ff01190016002800f0022017a002c009001e005430786110022008400d8005223a004c014809d00323a647178d5b014a076a014cde31d2a38ac6ac80c7014a06040f540198b5e16ec04e80e3014205c474b83471c59005e04083f6801f003c03a800101e2199c010849a801f18342d78fd907a600640078156802b005c0f4860d027e03dc16986810b5e1b140b4802901a23874012821901be023405a8f39257a00443c18f37104a50bc07180151e6900a6667809d012d005e67583490c1a005c31f863d0522030c1c3879d0f0200a416985af2f92051c80140298c7e0b4c2d78e1d053e08641a482d30d8a08442f397011e720ab40a880de802f163c00b8029056e084400885e1069207a416986810d8a1834016809d0b82209c41287a110d20e24a2595bf034e01543a4402d916e27d40128a7a80531a0435988350efe5c0200bc58f002e00441a481e905a6183c30886810b5e1b14306846f0cb20844b8082d91cc61dfc3c18781030a20943ce942f070e012c255829b0342200c45b89f5004a037c53d819d1e6e137c29d40278c565492012c5cf240a0ccc11d8023029e19ac3368665165a08e2011d4070b9e481411d815d0cda1c02002c10f0009008608b80048037047400240198246001200bc0ef0009004606a8004801b12dc006400981e60012003c0c5026d0016001800500b2014c00d800500ea00240768111023e447408c82c1000e0af4082810b03c20bec17c93cb25164b34bab9371044a008401280bd017605040e2825f005a001403a91511a8601940b6818f1dcd001e00480050222447408f801b01da005c09582f925164b3415f83f702a6500c90e8091009a472c003802d002207e40664017824200140b3846d005a006c88e80090222472c02780172eae00fc024939f07ee040408c811f00ea0b4c0ad8067013605f407f819b004600640138d43015a00a431b803b264a09e41148247163d00a6320815f0bfe108a013c00901da00cc03281ad009a259a00dc005001203b42b692df02610026004811100090046469818f008d003692a903e8013014c0028075001a002408c811f00260f4c016800300361d240c58027012602ec08d83f7002205340e283d1008e010a013c00500ea0034004811f223a0f4c00d818b0296431c027802907a238ec7578d891dca06040fe91ce8037004c0fc802c803301e42148df68013001403a800d0272014c00d80190006009c03f800903d22722013c005096a009c1578068804f001425a8749004e01b406284910faa1f7c7fe87e10f4200c4035897c8063001425a95bf0a5e017406d402795962ae41088689013a257c9c6942e803304e404c824b00e21d24534897301ae06ac00193bb0031006e029800d003600fc002802704960d9a013c139000a12d42f08003004e02640628031006e1d24534804514e500de06280dd147a60e44c8899b0fc60274341914a806329bc06e8996804f0844044807b061e14bc01380db258a260a013cad702f5006e10d821901224a1a00cc09914e64d8403840119ee6063c7ba400d80b20016009803d005a00140088057239a006a002c02d0032001401c8063001a01b407e85e11e1204d403e8349006241d4b1f8ad710ca27ec40a858f025100168638203215647b401b8005004d00e677580e301f23b9c8568ee4806314a429980308057000424d4019807a004c01680390056006201cc05f0072004202fd0c7006e001410340398026190488e805f2b1a06f2006c039001a034c07580188073003407e80390c7600b201cc03d001a00ae07c80e30176473402793dd1efd003600680eb01a5003607e812700722b2c05b80d30022199c334866501da60ac006806f052e29740e181610542037c09d889f005642a4016406f81fa034c09380390bc22b2c0768b21273a1ddc3aa81ff045500e601c806f0122034c0769287043101be01c821b00c703b40694039807e084409380fd0026034c00880ed161e29cc05f809d03fe19049ec8d551dce040cb8b88d28023049c02b8013005a006c8e58c1d0072034c33383d322f260fc00880012eca01ca00dc0e301f2034c07680fd024e3dfc006814f00350046093886100ae004c01680e301a603b401e91cb215a51841e9811b00c63e4446980110ac2010a02bc03d01fa034c076801900ae18d49ec85c9005a3e3c0c78f85239600e400282071ec5006607e863b005a02ec8e6804f1f0a00640c7931680af004c32040558a5214cc0608584808f3dcc7ae83851d5d006e0718f7f08ba116c7c397830ac2006a015cf7501c63de200ec08d2cd60362002c0250042007400b8091011e024c05180b9017a02ec0588003007a19141fc80e10236086c0378117021e02ac1ed8055030e581c02b80050056022c02340ab80de045c000809fa2f21282037c0d30cce01bc0009179093101be01e8093017a02e4010808f01c2041c0928003023600941fc83db00de008400b80f502f2046c065408b81f2038c2b3808a80af015c2c586c130fa044a045c33f0042005c0a487490316032c07a809f0156022c0598e028197009400e8017037d02ae0c5809f011637c46f6838505aa032a045c18301160374c598d812216066204fd1511c91011e0238dbb1a42393c0c88e36808f011c04f8f1d1bde) (ReplayFast.packedGroup 4 0x2e0028211069252f436588670cae366a003c001000605ac0038acb155e0184001816b000e2b2c0048a730016232c00888130efa207cc358b5d150a1834012400b8006001c0b580090259001e0048011049605ac001800f0026001c2828085003a002c95c83a712d61a0409740078002003c00886b3049605ac00b8349297a1a14433882316ba001c555401794de1acc00f4013801e004c000816b028a48b428a817314cd004e00081450d66092c0b5801f002640d2008c00301b200440b580da8023000404180050bce002406b8b5d0ea62082000c00100ea008401540018002199c03a80f0800300440008021002e637c250401780ea0004010809f106d00560ff801720e5003e0b28019001e1a1400286b300360d2400b800b10a643e442e80152191002e2828231001605d428b89828037090c00286c50d66036c9ce81ff0eee1dc43bd88191ffa435435d8505049602142d3813b015e164c417876130dd0066002800f0032036c067939d0eee2064064805a803300141a4801713f60a340fe824f0f361e6411688151ffa345412585a6802f0d24002939d03fe2b5c3b880412af20056225877d030a09bc054401383fa27ea007c00502ca1acc537824b1b9a14542858519160203ec08a8996800b16bc00b800503ee00240078011002a))) (q (ReplayFast.packedGroup 3 0x20c28a800b0022003c03b8108801700040058082802300040088013821a00d40008083018a001400384a501c900462308142801b00340fc800500210036002800d002305ac074400d8002000c04180c5027205ac0008083000a02dc0068088801f00041e98083018a001400385e1005e04f40ff80a714da595c10280e701c9002e1248096800b000400780830026179c005801700260014003868103fe179c028801110263ff436485290211005e004809880270004003800f000607a40048b048023000409c8086801f00240008003001e004400381ff0bce464c04340118d660252007c007018a04fc2c781ff004d) (q (ReplayFast.packedGroup 1 0x2007c003000e0014004800f16424e740ff824b0eee2064612400f800e03140ff8515032a001a000c001160100360008bde8017003400080130002) (ReplayFast.packedGroup 0 0x2d6001c0058005001e000c0068009002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39560 : (runProg 6 (evenMask 217) (s39560,get4 s39560 0) p39560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6607 := (m.poolC false [33, 36] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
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
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h50 h64 h68 h76 h84 h90 h100 h102 h107 h114 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u54 := (R u62 (R u50 (R u38 Z2789 38) 50) 62)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39560 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u50 Z882 50),(R Z5210 u100 100),(R u50 Z882 50),(R u50 Z882 50)⟩,⟨Z1823,Z5837,Z1823,Z1823⟩,⟨(R u117 Z2764 117),Z7143,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z308 7),Z4091,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1163 71),(R Z5335 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),Z6318,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3029 57),(R Z7356 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z519,Z4443,Z519,Z519⟩,⟨(R u76 Z1426 76),Z5468,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2346 u125 125),Z6889,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3373,Z7547,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z710 7),(R Z4945 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1605,(R Z5618 u107 107),Z1605,Z1605⟩,⟨Z2498,Z6985,Z2498,Z2498⟩,⟨Z3575,(R Z7742 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z974 20),(R Z5238 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1919 u102 102),(R Z6062 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2856 120),Z7197,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4247,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u120 Z1217 120),(R (R Z5361 u90 90) u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2188,Z6394,Z2188,Z2188⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7414,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4509 u100 100),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1485,Z5502,Z1485,Z1485⟩,⟨(R u126 Z2386 126),Z6913,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3425,(R Z7589 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),Z4969,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1656 u128 128),(R Z5667 u100 100),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u50 Z2564 50),Z7019,(R u50 Z2564 50),(R u50 Z2564 50)⟩,⟨Z3619,(R Z7762 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1070,Z5275,Z1070,Z1070⟩,⟨(R u7 Z1990 7),Z6138,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7255 u28 28),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4295 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),(R Z5396 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2250,(R Z6554 u28 28),Z2250,Z2250⟩,⟨(R u126 Z3209 126),Z7469,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z646,(R Z4619 u107 107),Z646,Z646⟩,⟨Z1554,Z5543,Z1554,Z1554⟩,⟨Z2429,Z6932,Z2429,Z2429⟩,⟨Z3469,Z7614,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z795 76),(R Z5001 u100 100),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1704 65),(R Z5701 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2637,(R Z7058 u28 28),Z2637,Z2637⟩,⟨Z3672,Z7796,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3880,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u118 118),(R Z5313 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2030,Z6214,Z2030,Z2030⟩,⟨(R u121 Z2952 121),Z7302,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4367,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1369,(R Z5434 u107 107),Z1369,Z1369⟩,⟨Z2310,Z6638,Z2310,Z2310⟩,⟨(R (R Z3261 u125 125) u128 128),Z7520,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z678 u30 30),Z4731,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1585,Z5580,Z1585,Z1585⟩,⟨Z2459,(R Z6961 u28 28),Z2459,Z2459⟩,⟨Z3525,(R Z7692 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u1 Z828 1),Z5040,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1767,Z5788,Z1767,Z1767⟩,⟨Z2666,Z7087,Z2666,Z2666⟩,⟨Z3716,Z7844,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z915 u90 90) u114 114),Z5215,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1830,Z5868,Z1830,Z1830⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7148,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z4119,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R Z5342 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,Z6338,Z2151,Z2151⟩,⟨(R u57 Z3033 57),Z7366,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R Z4475 u100 100),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5474 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2354 62),Z6893,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3380,Z7555,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z719 7),Z4952,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5625,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2505 u128 128),(R Z6993 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3591,(R Z7746 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3820,Z35,Z35⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),Z5245,(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨(R u38 Z1937 38),Z6075,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u117 Z2862 117),Z7207,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4263 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 Z1228 120),(R Z5375 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2198,Z6422,Z2198,Z2198⟩,⟨Z3117,(R Z7424 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z609,Z4559,Z609,Z609⟩,⟨(R Z1496 u125 125),(R Z5512 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2401,Z6918,Z2401,Z2401⟩,⟨Z3441,(R Z7593 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z768,(R Z4979 u100 100),Z768,Z768⟩,⟨(R u1 Z1663 1),(R (R Z5673 u100 100) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u50 Z2584 50) u58 58),Z7025,(R (R u50 Z2584 50) u58 58),(R (R u50 Z2584 50) u58 58)⟩,⟨Z3645,Z7769,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R Z5280 u107 107),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z6154,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z7265,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4311 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1296,(R Z5410 u90 90),Z1296,Z1296⟩,⟨Z2259,Z6586,Z2259,Z2259⟩,⟨(R Z3232 u64 64),Z7484,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z651,Z4643,Z651,Z651⟩,⟨Z1560,Z5550,Z1560,Z1560⟩,⟨Z2437,Z6939,Z2437,Z2437⟩,⟨Z3475,Z7628,Z3475,Z3475⟩⟩,⟨⟨Z799,Z5016,Z799,Z799⟩,⟨(R u50 (R u38 Z1718 38) 50),(R Z5756 u107 107),(R u50 (R u38 Z1718 38) 50),(R u50 (R u38 Z1718 38) 50)⟩,⟨Z2646,Z7063,Z2646,Z2646⟩,⟨Z3679,Z7808,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z285,Z3884,Z285,Z285⟩,⟨(R u7 Z1132 7),(R (R Z5318 u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2064 120),Z6238,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2957 121),Z7316,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4376 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1376,Z5441,Z1376,Z1376⟩,⟨Z2320,Z6650,Z2320,Z2320⟩,⟨Z3320,(R Z7526 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z686,(R Z4928 u107 107),Z686,Z686⟩,⟨Z1590,(R Z5590 u100 100),Z1590,Z1590⟩,⟨(R Z2475 u64 64),Z6966,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3531,Z7707,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z847 65),Z5056,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,(R Z5795 u107 107),Z1788,Z1788⟩,⟨Z2674,Z7098,Z2674,Z2674⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z926 20),Z5225,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1841 u4 4),Z6030,(R Z1841 u4 4),(R Z1841 u4 4)⟩,⟨Z2843,Z7163,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z321 71),Z4203,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5347 u90 90),Z1182,Z1182⟩,⟨(R Z2162 u58 58),Z6358,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u121 Z3048 121),Z7402,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R Z4484 u100 100),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨(R Z1470 u30 30),Z5481,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6897,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3386,Z7562,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z733 71),(R Z4957 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1634,Z5636,Z1634,Z1634⟩,⟨(R u57 (R u50 Z2515 50) 57),Z7002,(R u57 (R u50 Z2515 50) 57),(R u57 (R u50 Z2515 50) 57)⟩,⟨Z3596,(R Z7751 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,(R Z5251 u100 100),Z1044,Z1044⟩,⟨(R (R u38 Z1948 38) u54 54),Z6102,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨Z2868,(R Z7217 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4273 u90 90),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u57 Z1242 57),(R (R Z5382 u90 90) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,Z6463,Z2210,Z2210⟩,⟨(R Z3123 u128 128),(R Z7446 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z625,Z4583,Z625,Z625⟩,⟨(R u126 Z1530 126),Z5519,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2408,Z6923,Z2408,Z2408⟩,⟨Z3447,Z7597,Z3447,Z3447⟩⟩,⟨⟨(R Z780 u12 12),Z4989,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1689 65),(R Z5680 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2617,Z7035,Z2617,Z2617⟩,⟨Z3652,Z7777,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z194,Z3868,Z194,Z194⟩,⟨(R (R Z1101 u30 30) u54 54),Z5290,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z6166,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2943 57),Z7283,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4331,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5421,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2281 76),Z6607,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3237,Z7497,Z3237,Z3237⟩⟩,⟨⟨Z656,Z4656,Z656,Z656⟩,⟨Z1574,(R Z5557 u107 107),Z1574,Z1574⟩,⟨(R Z2449 u107 107),Z6948,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3505,(R Z7646 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z803 76),(R Z5024 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u50 (R u38 Z1729 38) 50),Z5763,(R u50 (R u38 Z1729 38) 50),(R u50 (R u38 Z1729 38) 50)⟩,⟨Z2657,(R Z7072 u28 28),Z2657,Z2657⟩,⟨Z3694,Z7813,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z4057 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1141 7),(R Z5325 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),Z6262,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7333 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z481 76),Z4392,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1386,(R Z5446 u100 100),Z1386,Z1386⟩,⟨Z2330,Z6691,Z2330,Z2330⟩,⟨Z3326,(R Z7530 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z699,Z4936,Z699,Z699⟩,⟨Z1595,(R Z5597 u100 100),Z1595,Z1595⟩,⟨(R Z2480 u64 64),(R Z6972 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3563,Z7723,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5196 u90 90) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),(R Z5809 u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩,⟨(R u50 (R u20 Z2681 20) 50),Z7121,(R u50 (R u20 Z2681 20) 50),(R u50 (R u20 Z2681 20) 50)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z967 u67 67) u84 84),Z5233,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1871,Z6047,Z1871,Z1871⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7173,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4221,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1196,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1196,Z1196⟩,⟨Z2183,Z6371,Z2183,Z2183⟩,⟨Z3071,Z7407,Z3071,Z3071⟩⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R Z4495 u100 100),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨Z1476,Z5489,Z1476,Z1476⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6905,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3413,Z7580,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z742 71),Z4964,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1643,Z5652,Z1643,Z1643⟩,⟨(R u121 Z2548 121),Z7013,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,(R Z7757 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3839,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5268 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1981 7),Z6118,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2914 120),(R Z7248 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4283 u90 90),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u57 Z1253 57),(R (R Z5389 u90 90) u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2244,(R Z6538 u28 28),Z2244,Z2244⟩,⟨(R u62 Z3182 62),Z7461,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z632,(R Z4595 u107 107),Z632,Z632⟩,⟨(R u126 Z1542 126),(R Z5525 u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2418,Z6927,Z2418,Z2418⟩,⟨Z3454,Z7603,Z3454,Z3454⟩⟩,⟨⟨Z788,(R Z4994 u100 100),Z788,Z788⟩,⟨(R u65 Z1698 65),(R Z5688 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2625,Z7048,Z2625,Z2625⟩,⟨Z3658,Z7781,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3876,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z5297,Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R Z6194 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),Z7298,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,Z4343,Z436,Z436⟩,⟨(R Z1363 u28 28),Z5426,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z6619,Z2295,Z2295⟩,⟨Z3257,Z7515,Z3257,Z3257⟩⟩,⟨⟨Z667,Z4701,Z667,Z667⟩,⟨Z1581,Z5565,Z1581,Z1581⟩,⟨(R Z2453 u107 107),Z6952,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3517,Z7685,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z814 1),Z5031,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5772,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2662,Z7077,Z2662,Z2662⟩,⟨Z3710,Z7828,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4071,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R Z5330 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),Z6279,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3019 57),Z7338,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z512,Z4431,Z512,Z512⟩,⟨Z1390,(R Z5453 u100 100),Z1390,Z1390⟩,⟨Z2339,Z6885,Z2339,Z2339⟩,⟨Z3337,Z7539,Z3337,Z3337⟩⟩,⟨⟨Z703,(R (R Z4940 u90 90) u100 100),Z703,Z703⟩,⟨Z1601,Z5612,Z1601,Z1601⟩,⟨Z2485,Z6979,Z2485,Z2485⟩,⟨Z3569,(R Z7737 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u50 Z873 50),(R Z5201 u90 90),(R u50 Z873 50),(R u50 Z873 50)⟩,⟨(R (R Z1817 u67 67) u107 107),Z5821,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),(R Z7132 u28 28),(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3757,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5212,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1824,Z5845,Z1824,Z1824⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7145,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z4095,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),(R Z5338 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2131 u107 107),Z6322,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3030 57),(R Z7360 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4451,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1427,Z5471,Z1427,Z1427⟩,⟨(R Z2347 u125 125),Z6890,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3375,Z7548,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z713 7),(R Z4947 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,(R Z5620 u107 107),Z1606,Z1606⟩,⟨(R Z2501 u128 128),Z6987,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3577,(R Z7743 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z977 20),Z5239,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u38 Z1925 38),Z6070,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u120 Z2857 120),Z7198,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z334,Z4251,Z334,Z334⟩,⟨Z1222,(R (R Z5362 u90 90) u100 100),Z1222,Z1222⟩,⟨Z2193,(R Z6410 u28 28),Z2193,Z2193⟩,⟨Z3105,Z7415,Z3105,Z3105⟩⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R Z4511 u100 100),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1487,Z5508,Z1487,Z1487⟩,⟨(R u126 Z2390 126),Z6914,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3427,(R Z7590 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),Z4971,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1657 u128 128),(R Z5670 u100 100),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u50 Z2576 50),Z7020,(R u50 Z2576 50),(R u50 Z2576 50)⟩,⟨Z3620,(R Z7764 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,Z5276,Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z6139,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u120 Z2929 120) u128 128),Z7258,(R (R u120 Z2929 120) u128 128),(R (R u120 Z2929 120) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4296 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),(R Z5398 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2253,(R Z6558 u28 28),Z2253,Z2253⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7470,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z647,Z4623,Z647,Z647⟩,⟨Z1557,Z5544,Z1557,Z1557⟩,⟨Z2430,(R Z6936 u28 28),Z2430,Z2430⟩,⟨Z3470,Z7615,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z796 76),(R Z5012 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1706,(R Z5707 u100 100),Z1706,Z1706⟩,⟨Z2642,Z7059,Z2642,Z2642⟩,⟨Z3674,Z7798,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R Z1127 u118 118),(R Z5314 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u38 Z2031 38),Z6218,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u121 Z2953 121),Z7303,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4371,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1372,Z5435,Z1372,Z1372⟩,⟨Z2316,Z6639,Z2316,Z2316⟩,⟨Z3317,(R Z7522 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z679,(R Z4921 u90 90),Z679,Z679⟩,⟨Z1586,Z5586,Z1586,Z1586⟩,⟨Z2461,Z6962,Z2461,Z2461⟩,⟨Z3527,(R Z7693 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z840 65),Z5041,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,(R Z5789 u107 107),Z1770,Z1770⟩,⟨(R u50 Z2668 50),Z7088,(R u50 Z2668 50),(R u50 Z2668 50)⟩,⟨Z3718,Z7852,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3761,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z5217,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1832,Z5899,Z1832,Z1832⟩,⟨(R (R u117 Z2771 117) u125 125),Z7153,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4191 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R (R Z5343 u90 90) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2157 u58 58),Z6342,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u57 Z3034 57),Z7368,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R Z4476 u100 100),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨Z1447,(R Z5476 u107 107),Z1447,Z1447⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6894,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3382,Z7557,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),Z4953,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5627,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2506 u128 128),(R Z6995 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3593,(R Z7747 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z5248 u100 100),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨(R u38 Z1939 38),Z6082,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u117 Z2863 117),Z7208,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4264 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R Z5377 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2200,Z6435,Z2200,Z2200⟩,⟨(R Z3118 u128 128),Z7440,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z620,Z4560,Z620,Z620⟩,⟨(R Z1497 u125 125),Z5513,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2402,Z6919,Z2402,Z2402⟩,⟨Z3443,(R Z7594 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z774,Z4981,Z774,Z774⟩,⟨(R u1 Z1666 1),(R (R Z5675 u100 100) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),Z7026,(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,⟨Z3647,Z7771,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R Z5283 u107 107),Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z6155,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),Z7267,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4312 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5411 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2264 u12 12),Z6587,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3233 u64 64),(R Z7491 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z652,Z4644,Z652,Z652⟩,⟨Z1562,(R Z5551 u107 107),Z1562,Z1562⟩,⟨Z2441,Z6941,Z2441,Z2441⟩,⟨Z3500,Z7630,Z3500,Z3500⟩⟩,⟨⟨Z800,Z5019,Z800,Z800⟩,⟨(R u38 Z1723 38),(R Z5759 u107 107),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2647,Z7064,Z2647,Z2647⟩,⟨Z3689,Z7809,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z287,Z3885,Z287,Z287⟩,⟨(R u7 Z1135 7),(R Z5319 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2076 120),Z6246,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2961 121),Z7320,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z473,Z4383,Z473,Z473⟩,⟨Z1378,Z5442,Z1378,Z1378⟩,⟨Z2321,Z6659,Z2321,Z2321⟩,⟨Z3322,(R Z7527 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z687,Z4929,Z687,Z687⟩,⟨Z1591,(R Z5591 u100 100),Z1591,Z1591⟩,⟨(R Z2477 u64 64),Z6967,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3533,Z7708,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z849 65),(R Z5193 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,(R Z5797 u107 107),Z1789,Z1789⟩,⟨(R u20 Z2675 20),Z7099,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,(R Z5226 u107 107),Z943,Z943⟩,⟨(R Z1842 u4 4),Z6034,(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7164,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4207 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1184,(R Z5350 u90 90),Z1184,Z1184⟩,⟨Z2167,(R Z6362 u28 28),Z2167,Z2167⟩,⟨(R u121 Z3055 121),Z7403,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R Z4487 u100 100),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨(R Z1471 u30 30),Z5483,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2364 62),Z6898,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3388,Z7563,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z736 71),Z4958,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1635,Z5637,Z1635,Z1635⟩,⟨(R u57 (R u50 Z2516 50) 57),Z7003,(R u57 (R u50 Z2516 50) 57),(R u57 (R u50 Z2516 50) 57)⟩,⟨Z3611,(R Z7752 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3833,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1046 u53 53),(R Z5253 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R u38 Z1949 38) u54 54),Z6106,(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,⟨Z2869,Z7219,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z362 71),(R Z4275 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1244 57),(R (R Z5383 u90 90) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2212,Z6478,Z2212,Z2212⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7448 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z628,Z4587,Z628,Z628⟩,⟨(R u126 Z1535 126),(R Z5522 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2413,Z6924,Z2413,Z2413⟩,⟨Z3449,Z7598,Z3449,Z3449⟩⟩,⟨⟨(R Z783 u12 12),Z4990,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5682 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2619,Z7036,Z2619,Z2619⟩,⟨Z3653,Z7778,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3873,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5291,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z6174,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2944 57),Z7293,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4332,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,(R Z5422 u107 107),Z1341,Z1341⟩,⟨(R u76 Z2284 76),Z6610,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3254,(R Z7502 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z657,Z4665,Z657,Z657⟩,⟨Z1577,(R Z5558 u107 107),Z1577,Z1577⟩,⟨(R Z2450 u107 107),(R Z6949 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3509,(R Z7647 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z804,(R Z5027 u107 107),Z804,Z804⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z5766,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2658,Z7073,Z2658,Z2658⟩,⟨Z3696,Z7823,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z4059 u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1143 7),(R Z5326 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z6270,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7334,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z484,Z4403,Z484,Z484⟩,⟨Z1387,(R Z5447 u100 100),Z1387,Z1387⟩,⟨Z2332,Z6694,Z2332,Z2332⟩,⟨Z3327,Z7531,Z3327,Z3327⟩⟩,⟨⟨Z700,(R Z4937 u90 90),Z700,Z700⟩,⟨Z1597,(R Z5608 u107 107),Z1597,Z1597⟩,⟨Z2481,Z6973,Z2481,Z2481⟩,⟨Z3564,(R Z7733 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z856 65),(R Z5198 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5810 u107 107),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u50 (R u20 Z2682 20) 50),Z7123,(R u50 (R u20 Z2682 20) 50),(R u50 (R u20 Z2682 20) 50)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3782,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z968 u67 67) u84 84),Z5234,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1897 u53 53),Z6050,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7176,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4223,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u20 Z1199 20),(R (R Z5355 u90 90) u100 100),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2185,Z6382,Z2185,Z2185⟩,⟨(R (R Z3092 u58 58) u64 64),Z7408,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4505 u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1479,Z5492,Z1479,Z1479⟩,⟨(R u126 Z2377 126),Z6908,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3415,Z7581,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z745 71),Z4965,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1644,(R (R Z5663 u100 100) u107 107),Z1644,Z1644⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7014,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3615,(R Z7759 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3840,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1058 117),Z5269,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1984 7),Z6122,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2923 120),(R Z7249 u28 28),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4285 u90 90),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u57 Z1254 57),(R Z5390 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2245,(R Z6539 u28 28),Z2245,Z2245⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),Z7464,(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨Z635,(R Z4603 u107 107),Z635,Z635⟩,⟨(R u126 Z1546 126),(R Z5527 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2423,Z6928,Z2423,Z2423⟩,⟨Z3455,Z7604,Z3455,Z3455⟩⟩,⟨⟨(R u76 Z790 76),(R Z4995 u100 100),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1700 65),(R Z5691 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,Z7049,Z2632,Z2632⟩,⟨Z3663,Z7787,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3877,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,Z5305,Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z6202,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7299,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z440,Z4351,Z440,Z440⟩,⟨(R Z1364 u28 28),Z5429,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2299,Z6622,Z2299,Z2299⟩,⟨(R (R Z3258 u125 125) u128 128),Z7516,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z675 u30 30),Z4703,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1582,Z5570,Z1582,Z1582⟩,⟨Z2454,Z6955,Z2454,Z2454⟩,⟨Z3519,(R Z7688 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z817 1),Z5034,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1763 u102 102) u114 114),Z5773,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2663,Z7078,Z2663,Z2663⟩,⟨Z3712,Z7830,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4075 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),(R (R Z5331 u90 90) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),Z6294,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),Z7340,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4432,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1391,(R Z5464 u107 107),Z1391,Z1391⟩,⟨(R Z2342 u125 125),Z6886,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3339,Z7541,Z3339,Z3339⟩⟩,⟨⟨Z704,(R Z4942 u90 90),Z704,Z704⟩,⟨Z1602,Z5615,Z1602,Z1602⟩,⟨Z2487,Z6980,Z2487,Z2487⟩,⟨Z3570,(R Z7738 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u20 Z875 20),(R Z5203 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1819,Z5822,Z1819,Z1819⟩,⟨(R u117 Z2757 117),(R Z7134 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3758,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5213 u107 107),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1826,Z5846,Z1826,Z1826⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7146,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),Z4103,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1167 71),(R Z5339 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z6323,Z2136,Z2136⟩,⟨(R u57 Z3031 57),Z7363,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4463,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1430 76),Z5472,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2348,(R Z6891 u28 28),Z2348,Z2348⟩,⟨Z3376,Z7549,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z714 7),(R Z4950 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,(R Z5623 u107 107),Z1614,Z1614⟩,⟨(R Z2503 u128 128),Z6988,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3579,(R Z7744 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z983 20),Z5240,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u38 Z1928 38),Z6071,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u120 Z2859 120),Z7200,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4255 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1223 120),(R (R Z5373 u90 90) u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2194,(R Z6411 u28 28),Z2194,Z2194⟩,⟨Z3106,Z7418,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z595 76),(R Z4512 u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1490,(R Z5509 u100 100),Z1490,Z1490⟩,⟨(R u126 Z2393 126),Z6916,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,(R Z7591 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z754,Z4977,Z754,Z754⟩,⟨(R Z1658 u128 128),(R Z5671 u100 100),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R (R u50 Z2581 50) u54 54) u58 58),Z7021,(R (R (R u50 Z2581 50) u54 54) u58 58),(R (R (R u50 Z2581 50) u54 54) u58 58)⟩,⟨Z3642,(R Z7766 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R Z5277 u107 107),Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z6142,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),Z7261,(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩⟩,⟨⟨Z387,(R Z4307 u90 90),Z387,Z387⟩,⟨(R u121 Z1280 121),(R Z5401 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,(R Z6562 u28 28),Z2254,Z2254⟩,⟨Z3211,Z7472,Z3211,Z3211⟩⟩,⟨⟨Z649,Z4624,Z649,Z649⟩,⟨Z1558,Z5546,Z1558,Z1558⟩,⟨Z2431,Z6937,Z2431,Z2431⟩,⟨Z3471,Z7616,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z797 76),Z5013,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1712,(R Z5753 u107 107),Z1712,Z1712⟩,⟨Z2643,Z7060,Z2643,Z2643⟩,⟨Z3675,Z7799,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),Z3882,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1128 u118 118),(R (R Z5315 u90 90) u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u38 Z2041 38),Z6222,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u121 Z2955 121),Z7311,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4373 u100 100),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1373,Z5436,Z1373,Z1373⟩,⟨Z2318,Z6642,Z2318,Z2318⟩,⟨Z3318,(R Z7523 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z680,(R Z4925 u100 100),Z680,Z680⟩,⟨Z1588,(R Z5588 u100 100),Z1588,Z1588⟩,⟨Z2463,Z6963,Z2463,Z2463⟩,⟨Z3528,(R Z7695 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z843 65),Z5049,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,(R Z5791 u107 107),Z1773,Z1773⟩,⟨(R u50 Z2669 50),Z7093,(R u50 Z2669 50),(R u50 Z2669 50)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,Z5221,Z917,Z917⟩,⟨Z1835,Z5923,Z1835,Z1835⟩,⟨Z2825,Z7154,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z318 71),Z4195,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z5344 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2159 u58 58),Z6347,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z3045 121),Z7379,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4480 u100 100) u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1461,(R Z5479 u107 107),Z1461,Z1461⟩,⟨(R u62 Z2358 62),Z6895,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3384,Z7558,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),(R Z4954 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5630,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z6996 u28 28),Z2507,Z2507⟩,⟨Z3594,(R Z7749 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R (R Z5249 u100 100) u107 107),Z1023,Z1023⟩,⟨(R (R u38 Z1945 38) u54 54),Z6086,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u117 Z2865 117),Z7210,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4267 u90 90) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,(R Z5380 u90 90),Z1235,Z1235⟩,⟨Z2204,Z6446,Z2204,Z2204⟩,⟨(R Z3119 u128 128),(R Z7444 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z621,Z4564,Z621,Z621⟩,⟨(R Z1498 u125 125),Z5514,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2404,Z6920,Z2404,Z2404⟩,⟨Z3445,(R Z7595 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z778,(R Z4982 u107 107),Z778,Z778⟩,⟨(R u1 Z1672 1),(R (R Z5678 u100 100) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R u50 Z2586 50) u54 54) u58 58),Z7027,(R (R (R u50 Z2586 50) u54 54) u58 58),(R (R (R u50 Z2586 50) u54 54) u58 58)⟩,⟨Z3649,Z7772,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3864,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨(R Z1097 u30 30),(R Z5284 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2007 71),Z6158,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),Z7273,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4315,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5417 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2266 u12 12),Z6602,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z3234 u64 64),Z7493,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z653,Z4647,Z653,Z653⟩,⟨Z1563,(R Z5552 u107 107),Z1563,Z1563⟩,⟨Z2443,Z6942,Z2443,Z2443⟩,⟨Z3501,Z7631,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z801 76),(R Z5021 u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u50 (R u38 Z1724 38) 50),(R Z5760 u107 107),(R u50 (R u38 Z1724 38) 50),(R u50 (R u38 Z1724 38) 50)⟩,⟨Z2649,Z7068,Z2649,Z2649⟩,⟨Z3690,Z7810,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z290,Z3886,Z290,Z290⟩,⟨(R u7 Z1137 7),(R Z5320 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6247,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u121 Z2962 121),(R Z7322 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4387 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1384,(R Z5444 u100 100),Z1384,Z1384⟩,⟨Z2323,Z6674,Z2323,Z2323⟩,⟨Z3323,(R Z7528 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z692,Z4932,Z692,Z692⟩,⟨Z1592,(R Z5593 u100 100),Z1592,Z1592⟩,⟨(R Z2478 u64 64),Z6968,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3534,Z7714,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z851 65),(R Z5194 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,(R Z5800 u107 107),Z1790,Z1790⟩,⟨(R u20 Z2676 20),Z7100,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z964 u67 67) u84 84),Z5227,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1843 u4 4),Z6038,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R (R Z2849 u53 53) u56 56),Z7165,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4215,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u20 Z1187 20),(R Z5351 u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2175,(R Z6363 u28 28),Z2175,Z2175⟩,⟨(R u121 Z3057 121),Z7404,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4488 u100 100),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1472 u30 30),Z5486,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6899,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3390,(R Z7568 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z739 71),Z4959,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1637,Z5645,Z1637,Z1637⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7006,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3612,(R Z7753 u28 28),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3835,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1051,(R Z5256 u100 100),Z1051,Z1051⟩,⟨(R (R u38 Z1950 38) u54 54),Z6110,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u120 Z2910 120),Z7241,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4279 u90 90) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1245 57),(R (R Z5385 u90 90) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2242,Z6479,Z2242,Z2242⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7451 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z629,(R Z4591 u107 107),Z629,Z629⟩,⟨(R u126 Z1536 126),(R (R Z5523 u100 100) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2415,Z6925,Z2415,Z2415⟩,⟨Z3451,Z7600,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z785 76),(R Z4992 u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1694 65),(R Z5685 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,Z7037,Z2620,Z2620⟩,⟨Z3654,Z7779,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3874,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z5293,Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z6178,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),Z7295,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4335 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z5423,Z1358,Z1358⟩,⟨(R u76 Z2287 76),Z6614,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3255,(R Z7512 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z663,Z4667,Z663,Z663⟩,⟨Z1579,Z5561,Z1579,Z1579⟩,⟨Z2451,Z6950,Z2451,Z2451⟩,⟨Z3512,(R Z7649 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z808,(R Z5028 u107 107),Z808,Z808⟩,⟨(R (R Z1760 u100 100) u102 102),Z5767,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2660,Z7074,Z2660,Z2660⟩,⟨Z3707,Z7825,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z298 u102 102),Z4063,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1145 7),(R Z5327 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),Z6271,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7336,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z491 u90 90),Z4415,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1388,(R Z5449 u100 100),Z1388,Z1388⟩,⟨Z2334,Z6699,Z2334,Z2334⟩,⟨Z3328,Z7535,Z3328,Z3328⟩⟩,⟨⟨Z701,(R Z4938 u90 90),Z701,Z701⟩,⟨Z1598,Z5609,Z1598,Z1598⟩,⟨Z2482,Z6975,Z2482,Z2482⟩,⟨Z3566,(R Z7734 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z859,(R (R Z5199 u90 90) u107 107),Z859,Z859⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R Z5816 u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,⟨(R u20 Z2686 20),(R Z7128 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3783,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z969 u67 67),(R Z5235 u100 100),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u117 Z1911 117),Z6051,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7179,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4227,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1206 u56 56),(R (R Z5356 u90 90) u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2186,Z6386,Z2186,Z2186⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7409,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R Z4507 u100 100),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨Z1481,Z5493,Z1481,Z1481⟩,⟨(R u126 Z2380 126),Z6911,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3422,Z7584,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z746 71),Z4966,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1654 u128 128),(R Z5664 u100 100),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7016,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3616,(R Z7760 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1064 117),Z5270,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1986 7),(R Z6130 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u120 (R Z2925 u118 118) 120) u128 128),(R Z7252 u28 28),(R (R u120 (R Z2925 u118 118) 120) u128 128),(R (R u120 (R Z2925 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4287 u90 90),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u121 Z1274 121),(R Z5392 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2247,(R Z6542 u28 28),Z2247,Z2247⟩,⟨(R u126 Z3205 126),Z7465,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z641,(R Z4604 u107 107),Z641,Z641⟩,⟨(R Z1547 u90 90),(R Z5530 u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2426,Z6929,Z2426,Z2426⟩,⟨Z3456,Z7605,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z791 76),(R Z4997 u100 100),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1701 65),(R Z5692 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2634,Z7054,Z2634,Z2634⟩,⟨Z3665,Z7791,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3878,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u118 118),Z5306,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2022 71),Z6203,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2949 121),Z7300,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z459,Z4352,Z459,Z459⟩,⟨(R Z1366 u28 28),(R Z5431 u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2302,Z6626,Z2302,Z2302⟩,⟨(R (R Z3259 u125 125) u128 128),Z7517,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z676 u30 30),Z4704,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1583,Z5571,Z1583,Z1583⟩,⟨Z2455,Z6957,Z2455,Z2455⟩,⟨Z3522,(R Z7689 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z821 1),Z5035,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),Z5781,(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨Z2664,(R Z7085 u28 28),Z2664,Z2664⟩,⟨Z3713,Z7831,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4083,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R Z5332 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),Z6299,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),Z7342,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4435 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1392,Z5465,Z1392,Z1392⟩,⟨(R Z2344 u125 125),Z6887,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3341,Z7542,Z3341,Z3341⟩⟩,⟨⟨Z705,(R (R Z4943 u90 90) u107 107),Z705,Z705⟩,⟨Z1603,Z5616,Z1603,Z1603⟩,⟨Z2489,Z6981,Z2489,Z2489⟩,⟨Z3572,(R Z7739 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u50 (R u20 Z877 20) 50),(R Z5206 u90 90),(R u50 (R u20 Z877 20) 50),(R u50 (R u20 Z877 20) 50)⟩,⟨Z1820,Z5830,Z1820,Z1820⟩,⟨(R u117 Z2758 117),(R Z7135 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z5214,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1829,Z5852,Z1829,Z1829⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7147,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z4115,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R (R Z5340 u90 90) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2145,Z6334,Z2145,Z2145⟩,⟨(R u57 Z3032 57),Z7364,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z4467,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u76 Z1439 76),(R Z5473 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2351 62),Z6892,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3378,Z7550,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z716 7),(R Z4951 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5624 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u128 128),(R Z6992 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3589,(R Z7745 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3792,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R u20 Z992 20) u28 28),Z5242,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u38 Z1931 38),Z6074,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u120 Z2860 120),(R Z7205 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4259 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1224 120),(R Z5374 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2196,Z6419,Z2196,Z2196⟩,⟨Z3107,Z7419,Z3107,Z3107⟩⟩,⟨⟨Z599,(R Z4555 u107 107),Z599,Z599⟩,⟨(R Z1495 u125 125),Z5511,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2396 u102 102),Z6917,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3430,(R Z7592 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z758,Z4978,Z758,Z758⟩,⟨Z1659,(R (R Z5672 u100 100) u107 107),Z1659,Z1659⟩,⟨(R (R (R u50 Z2582 50) u54 54) u58 58),Z7024,(R (R (R u50 Z2582 50) u54 54) u58 58),(R (R (R u50 Z2582 50) u54 54) u58 58)⟩,⟨Z3644,(R Z7768 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R Z5278 u107 107),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z6150,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2938 57),Z7262,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4308 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1282 u90 90),(R Z5402 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2256,Z6570,Z2256,Z2256⟩,⟨Z3231,Z7479,Z3231,Z3231⟩⟩,⟨⟨Z650,Z4631,Z650,Z650⟩,⟨Z1559,Z5549,Z1559,Z1559⟩,⟨Z2435,Z6938,Z2435,Z2435⟩,⟨Z3472,Z7627,Z3472,Z3472⟩⟩,⟨⟨Z798,Z5014,Z798,Z798⟩,⟨(R u38 Z1713 38),(R Z5754 u107 107),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2645,Z7061,Z2645,Z2645⟩,⟨Z3677,Z7801,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z268,Z3883,Z268,Z268⟩,⟨Z1129,(R Z5317 u90 90),Z1129,Z1129⟩,⟨(R Z2055 u56 56),Z6226,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2956 121),Z7312,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4375 u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1375,Z5438,Z1375,Z1375⟩,⟨Z2319,Z6646,Z2319,Z2319⟩,⟨Z3319,(R Z7524 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z684,Z4927,Z684,Z684⟩,⟨Z1589,(R (R Z5589 u100 100) u107 107),Z1589,Z1589⟩,⟨Z2472,Z6965,Z2472,Z2472⟩,⟨Z3530,Z7697,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z845 65),Z5050,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,(R Z5794 u107 107),Z1787,Z1787⟩,⟨(R u50 (R u20 Z2670 20) 50),(R Z7097 u28 28),(R u50 (R u20 Z2670 20) 50),(R u50 (R u20 Z2670 20) 50)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z922 20),(R Z5223 u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1839,Z5939,Z1839,Z1839⟩,⟨Z2842,Z7158,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z320 71),Z4199,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R Z5345 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2161 u58 58),Z6354,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z3046 121),(R Z7401 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R Z4483 u100 100),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R Z1469 u30 30),(R Z5480 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2360 62),Z6896,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3385,Z7561,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),Z4956,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1633,Z5633,Z1633,Z1633⟩,⟨(R u57 (R u50 Z2509 50) 57),(R Z6999 u28 28),(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,⟨Z3595,(R Z7750 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1025,(R Z5250 u100 100),Z1025,Z1025⟩,⟨(R u38 Z1946 38),Z6094,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u117 Z2866 117),Z7211,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4268 u90 90) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),(R Z5381 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,(R Z6454 u28 28),Z2207,Z2207⟩,⟨(R Z3120 u128 128),(R Z7445 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z624,Z4571,Z624,Z624⟩,⟨(R Z1499 u125 125),Z5516,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2407,(R Z6922 u28 28),Z2407,Z2407⟩,⟨Z3446,(R Z7596 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z779 u12 12),Z4986,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1678 1),(R (R Z5679 u100 100) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2613,Z7032,Z2613,Z2613⟩,⟨Z3651,Z7774,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),Z3866,(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5287,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),Z6162,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2942 57),Z7274,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4319,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5419 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2280,Z6603,Z2280,Z2280⟩,⟨(R Z3235 u64 64),Z7496,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z654,Z4655,Z654,Z654⟩,⟨Z1566,(R Z5554 u107 107),Z1566,Z1566⟩,⟨(R Z2448 u107 107),Z6943,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3503,(R Z7633 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z802 76),(R Z5022 u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u50 Z1726 50),Z5761,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨Z2652,Z7069,Z2652,Z2652⟩,⟨Z3691,Z7812,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z294,Z4055,Z294,Z294⟩,⟨(R u7 Z1139 7),(R Z5322 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R Z6254 u28 28),Z2083,Z2083⟩,⟨(R u121 Z2963 121),Z7323,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4391,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1385,(R (R Z5445 u100 100) u107 107),Z1385,Z1385⟩,⟨Z2325,Z6682,Z2325,Z2325⟩,⟨Z3324,(R Z7529 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z693,Z4935,Z693,Z693⟩,⟨Z1594,(R Z5596 u100 100),Z1594,Z1594⟩,⟨(R Z2479 u64 64),Z6969,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3550,Z7716,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z853 65),(R Z5195 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,(R Z5801 u107 107),Z1791,Z1791⟩,⟨(R u50 Z2680 50),Z7103,(R u50 Z2680 50),(R u50 Z2680 50)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z966 u67 67) u84 84),Z5230,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1844 u4 4),Z6046,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R Z2850 u56 56),Z7168,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4219 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u20 Z1193 20),(R (R Z5353 u90 90) u100 100),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2180,Z6370,Z2180,Z2180⟩,⟨(R u121 Z3059 121),Z7406,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R Z4493 u100 100),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨Z1475,Z5487,Z1475,Z1475⟩,⟨(R u62 Z2367 62),Z6900,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3412,(R Z7578 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z740 71),Z4961,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1640,Z5646,Z1640,Z1640⟩,⟨(R u121 Z2547 121),Z7012,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,(R Z7754 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3837,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5257 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1977,Z6114,Z1977,Z1977⟩,⟨(R u120 Z2911 120),Z7244,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4280 u90 90) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R (R Z5388 u90 90) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,(R Z6534 u28 28),Z2243,Z2243⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7456,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z631,(R Z4592 u107 107),Z631,Z631⟩,⟨(R u126 Z1541 126),(R Z5524 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2417,Z6926,Z2417,Z2417⟩,⟨Z3452,Z7601,Z3452,Z3452⟩⟩,⟨⟨Z787,(R (R Z4993 u100 100) u107 107),Z787,Z787⟩,⟨(R u65 Z1695 65),(R Z5686 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,Z7038,Z2623,Z2623⟩,⟨Z3656,Z7780,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1104,Z5296,Z1104,Z1104⟩,⟨(R u71 Z2018 71),Z6182,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),(R Z7297 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4339,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1362 u28 28),Z5424,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6615,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3256,Z7514,Z3256,Z3256⟩⟩,⟨⟨Z665,Z4671,Z665,Z665⟩,⟨Z1580,Z5564,Z1580,Z1580⟩,⟨(R Z2452 u107 107),Z6951,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3515,(R Z7650 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z811,Z5029,Z811,Z811⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z5769,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2661,Z7075,Z2661,Z2661⟩,⟨Z3708,Z7827,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4067,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),(R (R Z5328 u90 90) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2099 57),Z6278,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3018,Z7337,Z3018,Z3018⟩⟩,⟨⟨Z509,Z4419,Z509,Z509⟩,⟨Z1389,(R Z5452 u100 100),Z1389,Z1389⟩,⟨Z2336,Z6884,Z2336,Z2336⟩,⟨Z3333,Z7537,Z3333,Z3333⟩⟩,⟨⟨Z702,(R Z4939 u90 90),Z702,Z702⟩,⟨Z1600,Z5610,Z1600,Z1600⟩,⟨Z2484,Z6976,Z2484,Z2484⟩,⟨Z3568,(R Z7736 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z864,(R Z5200 u90 90),Z864,Z864⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),Z5818,(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩,⟨(R u120 Z2697 120),(R Z7129 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3784,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z971 20),Z5237,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u117 Z1914 117),Z6054,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7193,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4235,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1212 120),(R (R Z5358 u90 90) u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2187,Z6387,Z2187,Z2187⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7413 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R Z4508 u100 100),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨Z1484,Z5501,Z1484,Z1484⟩,⟨(R u126 Z2384 126),Z6912,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3424,(R Z7588 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z748 71),(R Z4967 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1655 u128 128),(R Z5665 u100 100),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u50 Z2563 50),Z7018,(R u50 Z2563 50),(R u50 Z2563 50)⟩,⟨Z3618,(R Z7761 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1067 117),Z5272,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1987 7),Z6134,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z7254 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4288 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),(R Z5395 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,(R Z6550 u28 28),Z2248,Z2248⟩,⟨(R u126 Z3206 126),Z7466,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z644,(R Z4615 u107 107),Z644,Z644⟩,⟨Z1553,(R Z5531 u100 100),Z1553,Z1553⟩,⟨Z2427,Z6931,Z2427,Z2427⟩,⟨Z3458,Z7610,Z3458,Z3458⟩⟩,⟨⟨Z794,(R Z5000 u100 100),Z794,Z794⟩,⟨(R u65 Z1703 65),(R Z5700 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,Z7055,Z2635,Z2635⟩,⟨Z3670,Z7792,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3879,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1125 u118 118),Z5312,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2023 71),Z6206,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2951 121),Z7301,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z460,Z4363,Z460,Z460⟩,⟨Z1368,Z5433,Z1368,Z1368⟩,⟨Z2308,Z6634,Z2308,Z2308⟩,⟨(R (R Z3260 u125 125) u128 128),Z7518,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z677 u30 30),Z4707,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1584,Z5579,Z1584,Z1584⟩,⟨Z2458,Z6959,Z2458,Z2458⟩,⟨Z3524,(R Z7690 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z823 1),Z5037,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1766,Z5782,Z1766,Z1766⟩,⟨Z2665,Z7086,Z2665,Z2665⟩,⟨Z3715,Z7843,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 Z307 7),(R Z4087 u107 107),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u71 Z1161 71),(R Z5333 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),(R Z6310 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3022 57),(R Z7354 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4439,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1393,Z5466,Z1393,Z1393⟩,⟨(R Z2345 u125 125),Z6888,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3372,Z7544,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z707 7),(R Z4944 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1604,(R Z5617 u107 107),Z1604,Z1604⟩,⟨Z2491,(R Z6982 u28 28),Z2491,Z2491⟩,⟨Z3574,(R Z7741 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u50 (R u20 Z879 20) 50),(R Z5207 u90 90),(R u50 (R u20 Z879 20) 50),(R u50 (R u20 Z879 20) 50)⟩,⟨Z1821,Z5831,Z1821,Z1821⟩,⟨(R u117 Z2761 117),(R Z7136 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39560 ok39560)
