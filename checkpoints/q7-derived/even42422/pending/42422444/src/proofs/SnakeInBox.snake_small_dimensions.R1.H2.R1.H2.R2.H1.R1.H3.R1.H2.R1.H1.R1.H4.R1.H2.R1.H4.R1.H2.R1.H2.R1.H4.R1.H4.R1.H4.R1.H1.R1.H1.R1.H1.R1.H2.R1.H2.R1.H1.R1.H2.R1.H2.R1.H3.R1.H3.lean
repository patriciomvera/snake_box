import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s27402 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105557411659787) (lf 57349) (lf 57349)) (node (lf 90068884478223274941366282) (lf 8043600165833586163756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 981896877409255500) (lf 14966972619) (lf 14966972619)) (lf 2023607)) (node (node (lf 253969) (lf 8456585227) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 900825483422728244) (lf 1466419) (lf 1466419)) (node (lf 12765696389844702937114) (lf 1071971068376105040) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3326231)) (node (node (lf 12282159251) (lf 7527172387765978988572) (lf 12282159251) (lf 12282159251)) (node (lf 105565935485086) (lf 7822338321638029361206) (lf 105565935485086) (lf 105565935485086)) (node (lf 129757942939812) (lf 7010555462912068419604) (lf 129757942939812) (lf 129757942939812)) (lf 3162439)) (node (node (lf 4362346525) (lf 1008906378532012072) (lf 4362346525) (lf 4362346525)) (node (lf 1477237857751474246) (lf 8043681241621995257920) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 7449960551) (lf 8560145024297365651492) (lf 7449960551) (lf 7449960551)) (lf 3252619))) (node (node (node (lf 873787397950750852) (lf 112155286781963) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11068532859376786243596) (lf 8265042159511796252716) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1008921229322190992) (lf 1008922871877861460) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2056411)) (node (node (lf 2214731789) (lf 6715389547731715719196) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578646) (lf 109959619084340) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832803997) (lf 8191020978444014092300) (lf 14832803997) (lf 14832803997)) (lf 3277089)) (node (node (lf 981871590655615114) (lf 8486457122796149047324) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115288670369) (lf 1035927978309894198) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 8560181044298291658772) (lf 131407143526599) (lf 131407143526599)) (lf 3490125)) (node (node (lf 1008911880453079184) (lf 1116998268757737512) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15638077641) (lf 8265123235300205346880) (lf 15638077641) (lf 15638077641)) (node (lf 7315726385) (lf 7674701309857208188966) (lf 7315726385) (lf 7315726385)) (lf 3539325))) (node (node (node (lf 188423) (lf 1116998268757737483) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 8265123224305089069100) (lf 3154468903) (lf 3154468903)) (node (lf 1531287650685304852) (lf 1117012562409242714) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 14093884496544902398014)) (node (node (lf 1204243) (lf 1035913683047710748) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 119855223881780) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008928926708908190) (lf 936849886958714892) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522861)) (node (node (lf 6936696433977169445004) (lf 1116978477548781596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8338874188302428700867) (lf 1008916274136809530) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7047274537) (lf 7453205266386399789082) (lf 7047274537) (lf 7047274537)) (lf 3490139)) (node (node (lf 15235113123) (lf 1008922871206674472) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 918844282260521032) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007699) (lf 8781695110963702595632) (lf 1007699) (lf 1007699)) (lf 918820090991050763))) (node (node (node (lf 1663115) (lf 1008926169741606923) (lf 1663115) (lf 1663115)) (node (lf 35737416622125) (lf 981884780365135924) (lf 35737416622125) (lf 35737416622125)) (node (lf 1843413) (lf 855765301315747860) (lf 1843413) (lf 1843413)) (lf 3547567)) (node (node (lf 29139004465171) (lf 918820090991296540) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564735) (lf 1116992771199549494) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 7010483405318030360596) (lf 1859683) (lf 1859683)) (lf 3473723)) (node (node (lf 6375858207) (lf 3892740136) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 116556688949306) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261609034) (lf 1071957877122252832) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3359083)) (node (node (lf 127005875298467) (lf 136347495776296) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854109071898083468) (lf 1035937872572366920) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1126035161941164210) (lf 8560172060188781084734) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 116553870016519)))) (node (node (node (node (lf 548875) (lf 119852807651339) (lf 548875) (lf 548875)) (node (lf 95668988559498) (lf 954857684640153644) (lf 95668988559498) (lf 95668988559498)) (node (lf 16040845519) (lf 1035940071595622476) (lf 16040845519) (lf 16040845519)) (lf 206716307161204)) (node (node (lf 1187979) (lf 819740897712603164) (lf 1187979) (lf 1187979)) (node (lf 3557187603) (lf 1008911876090232884) (lf 3557187603) (lf 3557187603)) (node (lf 9224371956933029675210) (lf 5682263784414951669772) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522841)) (node (node (lf 153933775552532) (lf 8486403079600620503068) (lf 153933775552532) (lf 153933775552532)) (node (lf 35738356162593) (lf 9150503894947532996662) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273252903) (lf 891813891221798932) (lf 57731273252903) (lf 57731273252903)) (lf 3293511)) (node (node (lf 4362346513) (lf 100064014286888) (lf 4362346513) (lf 4362346513)) (node (lf 13490512069) (lf 9150485886046581620800) (lf 13490512069) (lf 13490512069)) (node (lf 16040902862) (lf 828759099599880230) (lf 16040902862) (lf 16040902862)) (lf 3449251))) (node (node (node (lf 4630618117) (lf 126450682773515) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 900814491930394668) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 9150621005030519259220) (lf 6107603027) (lf 6107603027)) (lf 2056413)) (node (node (lf 5436088337) (lf 8043555121041219354652) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 1117004865827602484) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034767) (lf 828747003226963980) (lf 53332690034767) (lf 53332690034767)) (lf 3260711)) (node (node (lf 18143888236565) (lf 8265123215508996046876) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602264933595545760) (lf 900825483422728250) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 135805726941351) (lf 8781695095570539806740) (lf 135805726941351) (lf 135805726941351)) (lf 3260753)) (node (node (lf 2885984291) (lf 1008916274136809512) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 981890280339488832) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657385143260479536) (lf 8781695105466144456742) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 3441023))) (node (node (node (lf 1179780) (lf 1008918473160097803) (lf 1179780) (lf 1179780)) (node (lf 7449600047) (lf 1008900881645305900) (lf 7449600047) (lf 7449600047)) (node (lf 14295802005) (lf 1035951068054077536) (lf 14295802005) (lf 14295802005)) (lf 17248821441)) (node (node (lf 10134659219) (lf 7084369465202851627036) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 123153758814260) (lf 136352328261814) (lf 136352328261814)) (node (lf 193520556818464) (lf 7453340366678639755276) (lf 193520556818464) (lf 193520556818464)) (lf 3391797)) (node (node (lf 8117414155484147122316) (lf 819749693805658152) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953832472922519257092) (lf 109959619084346) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8121032745) (lf 6125057710773940551712) (lf 8121032745) (lf 8121032745)) (lf 3318163)) (node (node (lf 88253503491431971867082756) (lf 1008926169741606952) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12248998395249496195084) (lf 8265096218100487585864) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 679987) (lf 1044939579503476798) (lf 679987) (lf 679987)) (lf 981870486713761803))) (node (node (node (lf 81000833945388945089052676) (lf 119855223881739) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288703017) (lf 1116992771199516724) (lf 3288703017) (lf 3288703017)) (node (lf 2040033) (lf 936842188833816618) (lf 2040033) (lf 2040033)) (lf 3244301)) (node (node (lf 5704687637) (lf 85769020981276) (lf 5704687637) (lf 5704687637)) (node (lf 69823350956079) (lf 8265006136212335362102) (lf 69823350956079) (lf 69823350956079)) (node (lf 1859779) (lf 8781370836397368541204) (lf 1859779) (lf 1859779)) (lf 3350935)) (node (node (lf 14966595743) (lf 116553870114856) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106405347334) (lf 1117012562409111610) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 109412288176132714901618730) (lf 8781695102167609573408) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3506539)) (node (node (lf 126456052375714) (lf 94561892728876) (lf 126456052375714) (lf 126456052375714)) (node (lf 6376005711) (lf 109959619362888) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 8560226103384309628990) (lf 2023543) (lf 2023543)) (lf 136347495235595)))) (node (node (node (node (lf 1138821) (lf 7113965579) (lf 1138821) (lf 1138821)) (node (lf 59926672416811) (lf 7379562415175108132908) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436448841) (lf 112158642618444) (lf 5436448841) (lf 5436448841)) (lf 141303956185273)) (node (node (lf 1302667) (lf 918820090991149084) (lf 1302667) (lf 1302667)) (node (lf 1387172460461703204) (lf 105561572507700) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9224371956382669815962) (lf 6272559594774731063308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293467)) (node (node (lf 50031738724379) (lf 7822338307344378200092) (lf 50031738724379) (lf 50031738724379)) (node (lf 1441187619047604256) (lf 954863183674900534) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407277777123) (lf 1071957876316946452) (lf 131407277777123) (lf 131407277777123)) (lf 3457353)) (node (node (lf 87046201075363972919820304) (lf 123151745237032) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1646791) (lf 918839884214009920) (lf 1646791) (lf 1646791)) (node (lf 131407076245678) (lf 891813892429758502) (lf 131407076245678) (lf 131407076245678)) (lf 3187075))) (node (node (node (lf 1351813) (lf 8456192011) (lf 1351813) (lf 1351813)) (node (lf 8707709976289488486540) (lf 918828889097732140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916691) (lf 1117009264277127252) (lf 14295916691) (lf 14295916691)) (lf 2105533)) (node (node (lf 11879456909) (lf 819740897712701468) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841239) (lf 1035944469373550644) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364451407) (lf 7010501415318493364236) (lf 69825364451407) (lf 69825364451407)) (lf 3457321)) (node (node (lf 10477894764999764770828) (lf 981870489130188828) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5033730115) (lf 1008911876090232890) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 7010555464011580047382) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424597)) (node (node (lf 11208532131) (lf 109959619084328) (lf 11208532131) (lf 11208532131)) (node (lf 8043708269824413548682) (lf 9150620994035402981440) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974965) (lf 936849889374634032) (lf 974965) (lf 974965)) (lf 136348770959367))) (node (node (node (lf 1638544) (lf 1117004867103031372) (lf 1638544) (lf 1638544)) (node (lf 16040468655) (lf 1116987273641803820) (lf 16040468655) (lf 16040468655)) (node (lf 1827015) (lf 1117019159479009382) (lf 1827015) (lf 1827015)) (lf 3252619)) (node (node (lf 10403111059) (lf 8043600157037493141532) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 136347495776308) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321425) (lf 8560226075896518934540) (lf 15101321425) (lf 15101321425)) (lf 3522869)) (node (node (lf 2214846487) (lf 918828887084204072) (lf 2214846487) (lf 2214846487)) (node (lf 14295802051) (lf 112157300195386) (lf 14295802051) (lf 14295802051)) (node (lf 15638257865) (lf 828753601639006240) (lf 15638257865) (lf 15638257865)) (lf 3473761)) (node (node (lf 94569074278532) (lf 119855223881768) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082885) (lf 8265123239698251857992) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 1044943977549987910) (lf 2023635) (lf 2023635)) (lf 85769020735499))) (node (node (node (lf 95118293049477) (lf 123153758814219) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477585) (lf 112155286782004) (lf 4362477585) (lf 4362477585)) (node (lf 16711852233) (lf 104465953628222) (lf 16711852233) (lf 16711852233)) (lf 3244303)) (node (node (lf 117108525670533) (lf 7527136358968959959068) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823216705583) (lf 7527172402059630149686) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638225093) (lf 7010501419716539875348) (lf 15638225093) (lf 15638225093)) (lf 3473729)) (node (node (lf 12819095703) (lf 7113965608) (lf 12819095703) (lf 12819095703)) (node (lf 15503777987) (lf 1117015860944044090) (lf 15503777987) (lf 15503777987)) (node (lf 7315742765) (lf 7010555471708161441828) (lf 7315742765) (lf 7315742765)) (lf 3408241)) (node (node (lf 57727112241189) (lf 954857684640104492) (lf 57727112241189) (lf 57727112241189)) (node (lf 6375989319) (lf 8486457149184428113996) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 8560226109981379395658) (lf 8523800679) (lf 8523800679)) (lf 864785690750451719)))) (node (node (node (node (lf 1204363) (lf 8456142859) (lf 1204363) (lf 1204363)) (node (lf 59926672416805) (lf 9150449846254446313516) (lf 59926672416805) (lf 59926672416805)) (node (lf 101553310987325458780586000) (lf 981901274113589332) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1040507)) (node (node (lf 1695903) (lf 1035913683047612444) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 1008916274136809524) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 7231790286609372577804) (lf 14832853149) (lf 14832853149)) (lf 3473693)) (node (node (lf 120407194837147) (lf 9150503880653881835548) (lf 120407194837147) (lf 120407194837147)) (node (lf 141300197744825) (lf 9150566945342316298294) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407277777095) (lf 8560145015501272629268) (lf 131407277777095) (lf 131407277777095)) (lf 3375437)) (node (node (lf 123705863938193) (lf 954868679756480552) (lf 123705863938193) (lf 123705863938193)) (node (lf 1646789) (lf 8486457142587358347328) (lf 1646789) (lf 1646789)) (node (lf 7449944145) (lf 1044936279760633894) (lf 7449944145) (lf 7449944145)) (lf 3416479))) (node (node (node (lf 13221601413) (lf 1008911878976176192) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 8265096202707324796972) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 1008926171754922074) (lf 14698569923) (lf 14698569923)) (lf 1153058959399813308)) (node (node (lf 1712273) (lf 918820090991247388) (lf 1712273) (lf 1712273)) (node (lf 7010591510958326464662) (lf 1008926169741606964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12913288357382577569822) (lf 7010555458514021908492) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3375405)) (node (node (lf 1279038238836817932) (lf 1008892086894460956) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 105561572507706) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 7305766419586253045782) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359067)) (node (node (lf 11476983971) (lf 112157300195368) (lf 11476983971) (lf 11476983971)) (node (lf 981897982089117834) (lf 1116998269160849472) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007735) (lf 7305766433879904206896) (lf 1007735) (lf 1007735)) (lf 85771235524636))) (node (node (node (lf 614411) (lf 116555346771979) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 864791188308672564) (lf 12819226791) (lf 12819226791)) (node (lf 14967005383) (lf 1130484879725854732) (lf 14967005383) (lf 14967005383)) (lf 3350935)) (node (node (lf 14161240211) (lf 9150404801462079504412) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 900819985864540214) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101206689) (lf 828747003763834900) (lf 15101206689) (lf 15101206689)) (lf 3522871)) (node (node (lf 4228112411) (lf 94565113888808) (lf 4228112411) (lf 4228112411)) (node (lf 14295867589) (lf 1008922871206674490) (lf 14295867589) (lf 14295867589)) (node (lf 61030211084387) (lf 855785095008075808) (lf 61030211084387) (lf 61030211084387)) (lf 3359079)) (node (node (lf 88858040197222780681601030) (lf 123153758814248) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8117504253868195217548) (lf 8486511190180933402696) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056371) (lf 1044949475108126800) (lf 2056371) (lf 2056371)) (lf 85771236130844))) (node (node (node (lf 6346382602072256233604) (lf 126452293746699) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105564995961004) (lf 126450682773556) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232909905947) (lf 138002669437008) (lf 52232909905947) (lf 52232909905947)) (lf 3211543)) (node (node (lf 954848892909928580) (lf 8486367050803601473564) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691372703) (lf 8486403093894271664182) (lf 106115691372703) (lf 106115691372703)) (node (lf 129757943185604) (lf 7674593213570546450452) (lf 129757943185604) (lf 129757943185604)) (lf 3178821)) (node (node (lf 2214846493) (lf 900819985864507432) (lf 2214846493) (lf 2214846493)) (node (lf 57729259987013) (lf 8456585274) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941709) (lf 1071957877390688292) (lf 1941709) (lf 1941709)) (lf 3506545)) (node (node (lf 1333122667527872548) (lf 1116987273641361452) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 14027448519) (lf 8265123241897275113548) (lf 14027448519) (lf 14027448519)) (lf 2040055) (lf 1116987273641295879))))) (node (node (node (node (node (lf 548869) (lf 109955995041803) (lf 548869) (lf 548869)) (node (lf 783720904639398026) (lf 819749697295401004) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 1008918473831350348) (lf 16040714443) (lf 16040714443)) (lf 2039929)) (node (node (lf 385035) (lf 136347898544139) (lf 385035) (lf 385035)) (node (lf 3691421747) (lf 918839882200645684) (lf 3691421747) (lf 3691421747)) (node (lf 12765696388194831515674) (lf 1130534363252768862) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3408153)) (node (node (lf 12282224791) (lf 7822320292945868685340) (lf 12282224791) (lf 12282224791)) (node (lf 864796144030826654) (lf 8043699250522946633782) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892455) (lf 7674638249566820237332) (lf 1892455) (lf 1892455)) (lf 3211591)) (node (node (lf 6509830173) (lf 1035927976698888232) (lf 6509830173) (lf 6509830173)) (node (lf 1477237857751474244) (lf 8265042170506912530496) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 8523735147) (lf 8560226089090658467876) (lf 8523735147) (lf 8523735147)) (lf 3375481))) (node (node (node (lf 1089541) (lf 116553870163979) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 8486403088396713525292) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322158224) (lf 9150593983432754987092) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 208915397509228)) (node (node (lf 3288473613) (lf 7379472334386467536924) (lf 3288473613) (lf 3288473613)) (node (lf 11437512780695877238806) (lf 981896874993221684) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832738461) (lf 8559955859918876213260) (lf 14832738461) (lf 14832738461)) (lf 3195173)) (node (node (lf 981870491076804746) (lf 954848890023739420) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 141300197695665) (lf 1116992771199942710) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526567) (lf 7674755343157132083220) (lf 131407143526567) (lf 131407143526567)) (lf 3178833)) (node (node (lf 1008911880453062800) (lf 918844280247222312) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1908937) (lf 8486484164185122619456) (lf 1908937) (lf 1908937)) (node (lf 7315529777) (lf 8560145025396877279270) (lf 7315529777) (lf 7315529777)) (lf 3359103))) (node (node (node (lf 319495) (lf 105561572507659) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 981879283881033772) (lf 4228243499) (lf 4228243499)) (node (lf 12544308434414017740820) (lf 119855224012890) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 14093884496544365527102)) (node (node (lf 1543675923) (lf 85769020932124) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 1035951066443415604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 1071957875780075532) (lf 1843297) (lf 1843297)) (lf 3178801)) (node (node (lf 8117288054694580748428) (lf 85770363551772) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 1035937872303685690) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 828753601236353050) (lf 66527500754985) (lf 66527500754985)) (lf 3539291)) (node (node (lf 8338730055520019054755) (lf 116555346772008) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 59928551710733) (lf 9150503904843137646664) (lf 59928551710733) (lf 59928551710733)) (node (lf 1007667) (lf 882809992917844030) (lf 1007667) (lf 1007667)) (lf 954848888546885639))) (node (node (node (lf 1155085) (lf 1008926172627337306) (lf 1155085) (lf 1155085)) (node (lf 3288719401) (lf 1008906378532012084) (lf 3288719401) (lf 3288719401)) (node (lf 1745097) (lf 936830094608564244) (lf 1745097) (lf 1745097)) (lf 3383707)) (node (node (lf 46731190509587) (lf 954848888547131420) (lf 46731190509587) (lf 46731190509587)) (node (lf 35738356244535) (lf 100064014319670) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 7453205263087864905748) (lf 7181492323) (lf 7181492323)) (lf 3506491)) (node (node (lf 10805829787) (lf 105557411659816) (lf 10805829787) (lf 10805829787)) (node (lf 12027628456416746422278) (lf 1008926169741606970) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 109412288176133265261609002) (lf 7674701306558673305632) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3391851)) (node (node (lf 127005875364007) (lf 8456585256) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 9150620998433449492552) (lf 1695823) (lf 1695823)) (node (lf 991349) (lf 7674737351848366751806) (lf 991349) (lf 991349)) (lf 116557561364520)))) (node (node (node (node (lf 286739) (lf 119856096297012) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 1008900880973905964) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 9150621000632472748108) (lf 1712209) (lf 1712209)) (lf 206716307144808)) (node (node (lf 1302673) (lf 85765799608348) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 1035933474257109044) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029675162) (lf 5903624713299868942348) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195163)) (node (node (lf 18790744086) (lf 900805694495195164) (lf 18790744086) (lf 18790744086)) (node (lf 175926223028272) (lf 8043735279319965663286) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808136231) (lf 936849887495585812) (lf 61029808136231) (lf 61029808136231)) (lf 3342663)) (node (node (lf 6509830161) (lf 109955995090984) (lf 6509830161) (lf 6509830161)) (node (lf 14027399367) (lf 900825487046672448) (lf 14027399367) (lf 14027399367)) (node (lf 16040902830) (lf 7010555472807673069606) (lf 16040902830) (lf 16040902830)) (lf 3473785))) (node (node (node (lf 4630814725) (lf 7114014731) (lf 4630814725) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 7822338316140471222316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1745107) (lf 1035944470984310868) (lf 1745107) (lf 1745107)) (lf 2056381)) (node (node (lf 5436219409) (lf 8264916049926136627228) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 112158642372660) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701915) (lf 7453178237092054122508) (lf 69825498701915) (lf 69825498701915)) (lf 3309863)) (node (node (lf 18143888236557) (lf 8486484144393913319452) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595480224) (lf 918839882200645690) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143297191) (lf 7010501420816051503126) (lf 131407143297191) (lf 131407143297191)) (lf 3342673)) (node (node (lf 6644080675) (lf 1035937872303685672) (lf 6644080675) (lf 6644080675)) (node (lf 99740291233317385788735498) (lf 8486511185782886891584) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657385143260282928) (lf 8560226092389193351210) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 3473791))) (node (node (node (lf 13422952580) (lf 1035940071326973963) (lf 13422952580) (lf 13422952580)) (node (lf 11879702699) (lf 9150593961442522431532) (lf 11879702699) (lf 11879702699)) (node (lf 990909030104334484) (lf 1117015860944126048) (lf 990909030104334484) (lf 990909030104334484)) (lf 141303889002688)) (node (node (lf 10403094675) (lf 7379517370382741323804) (lf 10403094675) (lf 10403094675)) (node (lf 16644513974) (lf 126450951569460) (lf 16644513974) (lf 16644513974)) (node (lf 1585320401457250336) (lf 7674701295563557027852) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424565)) (node (node (lf 8117414157133615890572) (lf 94561892663336) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13490495683) (lf 954875276826345530) (lf 13490495683) (lf 13490495683)) (node (lf 7047028777) (lf 6493992592248802672672) (lf 7047028777) (lf 7047028777)) (lf 3375457)) (node (node (lf 10773096719422698307588) (lf 1035947767908483112) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12249124497688531386380) (lf 8486457146985404858440) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 111830139851395718072385586) (lf 909834889216999492) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1008892084880637959))) (node (node (node (lf 81000834017446539126980612) (lf 1035951066443415563) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477613) (lf 100064014286900) (lf 4362477613) (lf 4362477613)) (node (lf 2040009) (lf 936845487368699952) (lf 2040009) (lf 2040009)) (lf 3326221)) (node (node (lf 46731190509573) (lf 1116978477548388380) (lf 46731190509573) (lf 46731190509573)) (node (lf 69823350956063) (lf 864791191127326774) (lf 69823350956063) (lf 69823350956063)) (node (lf 1859747) (lf 6272631656766815633428) (lf 1859747) (lf 1859747)) (lf 3375425)) (node (node (lf 10671579287) (lf 119852807651368) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106338197510) (lf 119855223881786) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 828753601907441700) (lf 1941613) (lf 1941613)) (lf 3539307)) (node (node (lf 126456052433063) (lf 864785690750517292) (lf 126456052433063) (lf 126456052433063)) (node (lf 5302214727) (lf 1117002667207360584) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 8560289153779092930622) (lf 8523817079) (lf 8523817079)) (lf 8456044555)))) (node (node (node (node (lf 1204357) (lf 9329000500) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 7822284272944942678060) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223437) (lf 1117004866230616140) (lf 6510223437) (lf 6510223437)) (lf 17249018041)) (node (node (lf 1433739) (lf 954848888546983964) (lf 1433739) (lf 1433739)) (node (lf 1387172460461703188) (lf 918844280247222324) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101305051) (lf 6493920523659648335884) (lf 15101305051) (lf 15101305051)) (lf 3375389)) (node (node (lf 50031738740763) (lf 8265060165114212745244) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926222913568) (lf 954863185017077814) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108608643271) (lf 7231979442191768993812) (lf 128108608643271) (lf 128108608643271)) (lf 3490121)) (node (node (lf 106113677910173) (lf 7114014760) (lf 106113677910173) (lf 106113677910173)) (node (lf 15638012103) (lf 9150503900445091135552) (lf 15638012103) (lf 15638012103)) (node (lf 131407076245678) (lf 909828290939273254) (lf 131407076245678) (lf 131407076245678)) (lf 3219847))) (node (node (node (lf 1613957) (lf 918839882200645643) (lf 1613957) (lf 1613957)) (node (lf 8707709974640019669132) (lf 9150503889449974857772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1794259) (lf 8486511200076538052698) (lf 1794259) (lf 1794259)) (lf 1941725)) (node (node (lf 14026940557) (lf 85765799706652) (lf 14026940557) (lf 14026940557)) (node (lf 105015642742935) (lf 116555346772020) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451359) (lf 828753600296828940) (lf 69825364451359) (lf 69825364451359)) (lf 3522857)) (node (node (lf 10477894764999764770828) (lf 8486511165991677591580) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 6644342851) (lf 1035933474257109050) (lf 6644342851) (lf 6644342851)) (node (lf 8781695141208057757862) (lf 855785094336987158) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473749)) (node (node (lf 11476967587) (lf 954875276826345512) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 1035933475868033088) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958563) (lf 1044936280431722544) (lf 958563) (lf 958563)) (lf 774704900767711243))) (node (node (node (lf 106507) (lf 112158642372619) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 94566456573996) (lf 11745452199) (lf 11745452199)) (node (lf 1826967) (lf 126452293779558) (lf 1826967) (lf 1826967)) (lf 3260675)) (node (node (lf 12013723795) (lf 8264961085922410414108) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 8456585268) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025113761) (lf 8781695091172493295628) (lf 123710025113761) (lf 123710025113761)) (lf 3359031)) (node (node (lf 4228128799) (lf 954857684640038952) (lf 4228128799) (lf 4228128799)) (node (lf 13758963909) (lf 1117004865827602490) (lf 13758963909) (lf 13758963909)) (node (lf 136904835915977) (lf 8560036935707285307424) (lf 136904835915977) (lf 136904835915977)) (lf 3490145)) (node (node (lf 1368103) (lf 1035951066443415592) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 8486484168583169130568) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 1071965575314260038) (lf 2023603) (lf 2023603)) (lf 1116978477548142603))) (node (node (node (lf 112710479093893) (lf 126450951569419) (lf 112710479093893) (lf 112710479093893)) (node (lf 91880723694654925561987088) (lf 116553870164020) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16711950537) (lf 104465953677374) (lf 16711950537) (lf 16711950537)) (lf 3260687)) (node (node (lf 85771907383428) (lf 7822284264148849655836) (lf 85771907383428) (lf 85771907383428)) (node (lf 96111964126363120197550110) (lf 7822320307239519846454) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15906660549) (lf 7674584206371291693076) (lf 15906660549) (lf 15906660549)) (lf 3506497)) (node (node (lf 14966579351) (lf 136347495333928) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177416278210) (lf 123153758814266) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 893005) (lf 855785095276511268) (lf 893005) (lf 893005)) (lf 3441009)) (node (node (lf 57727649128487) (lf 981879282806980652) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449731143) (lf 954875278302806092) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 8781695125257353756746) (lf 8523800631) (lf 8523800631)) (lf 864785690750451723)))) (node (node (node (node (lf 1335443) (lf 900819990360948790) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786292772) (lf 7527172396562072010796) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123709085556937) (lf 9150566961834990714964) (lf 123709085556937) (lf 123709085556937)) (lf 1007723)) (node (node (lf 1695919) (lf 85769020833820) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 1035937872303685684) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305037) (lf 7305577262904345001996) (lf 15101305037) (lf 15101305037)) (lf 3490077)) (node (node (lf 120407060603027) (lf 918820094346887196) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691323553) (lf 981884782781349942) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777063) (lf 7453367392674450538516) (lf 131407277777063) (lf 131407277777063)) (lf 3391821)) (node (node (lf 123708011454621) (lf 981890277923356712) (lf 123708011454621) (lf 123708011454621)) (node (lf 15638012101) (lf 954868681233039424) (lf 15638012101) (lf 15638012101)) (node (lf 7449944113) (lf 1071957877524906022) (lf 7449944113) (lf 7449944113)) (lf 3441021))) (node (node (node (lf 11074183301) (lf 1035933474257109003) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 954857686116761644) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 1035947768177016922) (lf 14698569875) (lf 14698569875)) (lf 69826438225983)) (node (node (lf 11879587985) (lf 954848888547082268) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925158) (lf 1035947767908483124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321435) (lf 855785093665898508) (lf 15101321435) (lf 15101321435)) (lf 3391789)) (node (node (lf 1279039888305586188) (lf 1035913683316555804) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161584323) (lf 918844280247222330) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 7674701301061115166742) (lf 1908841) (lf 1908841)) (lf 3391835)) (node (node (lf 12013854883) (lf 1117004865827602472) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 7822338331533634011208) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 7674701315354766327856) (lf 974947) (lf 974947)) (lf 85765799510027))) (node (node (node (lf 1155211) (lf 116557561544788) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 900819985864507444) (lf 16040452263) (lf 16040452263)) (node (lf 14161600663) (lf 936825696159399948) (lf 14161600663) (lf 14161600663)) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 819740902544556060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559213) (lf 954863182198292534) (lf 12953559213) (lf 12953559213)) (node (lf 17248821409) (lf 7453178241490100633620) (lf 17248821409) (lf 17248821409)) (lf 3359035)) (node (node (lf 6375596059) (lf 1116987273641295912) (lf 6375596059) (lf 6375596059)) (node (lf 13758931077) (lf 1035944469373550650) (lf 13758931077) (lf 13758931077)) (node (lf 59930565173291) (lf 891813892027105312) (lf 59930565173291) (lf 59930565173291)) (lf 3408231)) (node (node (lf 88859811084653856798556166) (lf 126450951569448) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707800064226900869260) (lf 1008916274808094792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859795) (lf 1071971072872398928) (lf 1859795) (lf 1859795)) (lf 3489988619))) (node (node (node (lf 7526974222789667537028) (lf 136347495776263) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318457409680) (lf 7114014772) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909840411) (lf 130854232694894) (lf 52232909840411) (lf 52232909840411)) (lf 3227927)) (node (node (lf 116558702747780) (lf 864776897476165660) (lf 116558702747780) (lf 116558702747780)) (node (lf 864796144030826654) (lf 900819988146356278) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 129757943185572) (lf 8560036929110215540756) (lf 129757943185572) (lf 129757943185572)) (lf 3195205)) (node (node (lf 4362346527) (lf 918834384642424872) (lf 4362346527) (lf 4362346527)) (node (lf 57729796874311) (lf 136347898544186) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941677) (lf 7231979450987862016036) (lf 1941677) (lf 1941677)) (lf 3539313)) (node (node (lf 1400875) (lf 7379517379178834346028) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 8486484170782192386124) (lf 14966989007) (lf 14966989007)) (lf 16712130743) (lf 1116987273641295883))))) (node (node (node (node (node (lf 155659) (lf 112159514787892) (lf 155659) (lf 155659)) (node (lf 95669055742090) (lf 9150404810258172526636) (lf 95669055742090) (lf 95669055742090)) (node (lf 14966972615) (lf 9150593979034708475980) (lf 14966972615) (lf 14966972615)) (lf 1693419988264583272)) (node (node (lf 647215) (lf 136348771008632) (lf 647215) (lf 647215)) (node (lf 3959857203) (lf 954868679756480564) (lf 3959857203) (lf 3959857203)) (node (lf 122610245001371) (lf 1071984262918291560) (lf 122610245001371) (lf 122610245001371)) (lf 3424537)) (node (node (lf 100066162565266) (lf 8043681221830785957916) (lf 100066162565266) (lf 100066162565266)) (node (lf 105015575691422) (lf 8265060179407863906358) (lf 105015575691422) (lf 105015575691422)) (node (lf 61029942616135) (lf 855785094202769428) (lf 61029942616135) (lf 61029942616135)) (lf 3227975)) (node (node (lf 53328528777233) (lf 100062672109608) (lf 53328528777233) (lf 53328528777233)) (node (lf 13490512069) (lf 8486403099391829803072) (lf 13490512069) (lf 13490512069)) (node (lf 8523735143) (lf 8781695104366632828964) (lf 8523735143) (lf 8523735143)) (lf 3408249))) (node (node (node (lf 1409392645) (lf 119852807700491) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577741) (lf 900814490588217388) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229187940496) (lf 1008922873220038740) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2105595)) (node (node (lf 5435957261) (lf 7527046286976412385308) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 1008918473160097844) (lf 101717107957927) (lf 101717107957927)) (node (lf 8265136760400524181660) (lf 8781316788803793485836) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3211559)) (node (node (lf 981871590588432522) (lf 9150539909450900865052) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 141300197630113) (lf 100064014712886) (lf 141300197630113) (lf 141300197630113)) (node (lf 127008828350631) (lf 8560226080294565445652) (lf 127008828350631) (lf 127008828350631)) (lf 3211601)) (node (node (lf 1335331) (lf 954873077803057192) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 981890278997311552) (lf 1663051) (lf 1663051)) (node (lf 7047094321) (lf 8560226090190170095654) (lf 7047094321) (lf 7047094321)) (lf 3383707))) (node (node (node (lf 581639) (lf 1035937872303685643) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 9150566939844758159404) (lf 4228243495) (lf 4228243495)) (node (lf 1531287650685190164) (lf 1117012562812010586) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 17249018081)) (node (node (lf 1812111379) (lf 1116978477548339228) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184567) (lf 123152416636980) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332689952801) (lf 7231979437793722482700) (lf 53332689952801) (lf 53332689952801)) (lf 3244337)) (node (node (lf 8117414157133615939732) (lf 1116978477951549468) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 46734412161093) (lf 109958276907066) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273269289) (lf 936849887898239002) (lf 57731273269289) (lf 57731273269289)) (lf 3162463)) (node (node (lf 1351717) (lf 1117009263874179112) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 918844283602698312) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 891817192172601406) (lf 811091) (lf 811091)) (lf 954848892238331932))) (node (node (node (lf 42334217805837) (lf 1035947767908483083) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477615) (lf 1035927976698888244) (lf 4362477615) (lf 4362477615)) (node (lf 2040021) (lf 855766400827375638) (lf 2040021) (lf 2040021)) (lf 3178765)) (node (node (lf 3557007381) (lf 981870486714007580) (lf 3557007381) (lf 3557007381)) (node (lf 69823350956091) (lf 7379562420672666271798) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913024035) (lf 7674566191972782178324) (lf 6913024035) (lf 6913024035)) (lf 3522875)) (node (node (lf 10805829783) (lf 109955995041832) (lf 10805829783) (lf 10805829783)) (node (lf 98531217785703672605851654) (lf 1035947767908483130) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261412394) (lf 8560145022098342395936) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3441003)) (node (node (lf 100067236438178) (lf 136347898544168) (lf 100067236438178) (lf 100067236438178)) (node (lf 5436465227) (lf 1035937873914544200) (lf 5436465227) (lf 5436465227)) (node (lf 958549) (lf 8560181067388035842110) (lf 958549) (lf 958549)) (lf 123151745089547)))) (node (node (node (node (lf 548899) (lf 123154631229492) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 94565114003500) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465229) (lf 1035940072937799756) (lf 5436465229) (lf 5436465229)) (lf 141303956300009)) (node (node (lf 1433745) (lf 864776894657396764) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 105560230330420) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956933029609626) (lf 6051198665889813790732) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244315)) (node (node (lf 18790744084) (lf 9150485866255372320796) (lf 18790744084) (lf 18790744084)) (node (lf 175926223028256) (lf 8265096208204882935862) (lf 175926223028256) (lf 175926223028256)) (node (lf 108203214782563847118798918) (lf 999900282278887444) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408201)) (node (node (lf 6510092321) (lf 116553870164008) (lf 6510092321) (lf 6510092321)) (node (lf 14027399367) (lf 7822338327135587500096) (lf 14027399367) (lf 14027399367)) (node (lf 131407076245678) (lf 855785095410728998) (lf 131407076245678) (lf 131407076245678)) (lf 3506553))) (node (node (node (lf 1155205) (lf 136347495383047) (lf 1155205) (lf 1155205)) (node (lf 8707709976289488486564) (lf 8043699245025388494892) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698586323) (lf 1117009263874359380) (lf 14698586323) (lf 14698586323)) (lf 2105581)) (node (node (lf 1187981) (lf 774704904928591900) (lf 1187981) (lf 1187981)) (node (lf 101717107859607) (lf 981901273039798324) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034719) (lf 828750301761896460) (lf 53332690034719) (lf 53332690034719)) (lf 3326247)) (node (node (lf 15944730714125) (lf 981870487788011548) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602263833815416992) (lf 954868679756480570) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805189808295) (lf 828753600967917590) (lf 135805189808295) (lf 135805189808295)) (lf 3375445)) (node (node (lf 2886000675) (lf 109958276907048) (lf 2886000675) (lf 2886000675)) (node (lf 120410416455883) (lf 9150593972437638709312) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657385142991847472) (lf 8781695107665167712298) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 3506559))) (node (node (node (lf 13422952580) (lf 112157300195339) (lf 13422952580) (lf 13422952580)) (node (lf 11879702695) (lf 1008900882987483180) (lf 11879702695) (lf 11879702695)) (node (lf 1728711) (lf 123153758896224) (lf 1728711) (lf 1728711)) (lf 3162371)) (node (node (lf 12013707411) (lf 7527091322972686172188) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 1117019159478976564) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401457250336) (lf 8191210129628363997196) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3473717)) (node (node (lf 1302559) (lf 864785690750451752) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 981896874993221690) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500509225) (lf 8560027928508030550048) (lf 66527500509225) (lf 66527500509225)) (lf 3408225)) (node (node (lf 11611185315) (lf 119853881704488) (lf 11611185315) (lf 11611185315)) (node (lf 12249124496039062568972) (lf 954873079279550536) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056439) (lf 936856486981271620) (lf 2056439) (lf 2056439)) (lf 1008892084880637963))) (node (node (node (lf 81000834017453136398098442) (lf 123152416636939) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4362477609) (lf 105557411708980) (lf 4362477609) (lf 4362477609)) (node (lf 15101239497) (lf 1044931878425788464) (lf 15101239497) (lf 15101239497)) (lf 3162383)) (node (node (lf 46732801187861) (lf 85770363158556) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576148527) (lf 9150449851752004452406) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007363) (lf 6493992585651732906004) (lf 15504007363) (lf 15504007363)) (lf 3408193)) (node (node (lf 12819095707) (lf 123151745187880) (lf 12819095707) (lf 12819095707)) (node (lf 127007486189767) (lf 1035951066443415610) (lf 127007486189767) (lf 127007486189767)) (node (lf 893035) (lf 7010510435711887654948) (lf 893035) (lf 893035)) (lf 3285391)) (node (node (lf 1035927981531652258) (lf 900814488306352172) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6375989323) (lf 8043735291414593568844) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 8781695121958818873412) (lf 8121147495) (lf 8121147495)) (lf 94561490010123)))) (node (node (node (node (lf 1335429) (lf 136347495333899) (lf 1335429) (lf 1335429)) (node (lf 59926403964965) (lf 8043645201829859950636) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436448785) (lf 8265123246295321624660) (lf 5436448785) (lf 5436448785)) (lf 16712016057)) (node (node (lf 1695883) (lf 981870486713860124) (lf 1695883) (lf 1695883)) (node (lf 11363716796102272647188) (lf 954873077803057204) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14832853205) (lf 828743704692031500) (lf 14832853205) (lf 14832853205)) (lf 3391773)) (node (node (lf 85232590831888008332066826) (lf 8486421093999130017820) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691421881) (lf 8265123229802647207990) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108608643239) (lf 7305766418486741418004) (lf 128108608643239) (lf 128108608643239)) (lf 3195211)) (node (node (lf 123705863954589) (lf 136347495383080) (lf 123705863954589) (lf 123705863954589)) (node (lf 14027399365) (lf 8043735284817523802176) (lf 14027399365) (lf 14027399365)) (node (lf 7449976937) (lf 936849888703545382) (lf 7449976937) (lf 7449976937)) (lf 3375485))) (node (node (node (lf 10000375941) (lf 981890277923356679) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488437388) (lf 918828890439909420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728707) (lf 1008926170412744794) (lf 1728707) (lf 1728707)) (lf 1941693)) (node (node (lf 1319057) (lf 864776894657495068) (lf 1319057) (lf 1319057)) (node (lf 135802505322647) (lf 1117009263874179124) (lf 135802505322647) (lf 135802505322647)) (node (lf 12913153249393756454942) (lf 7010510422517748121612) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195179)) (node (node (lf 1279039888305635348) (lf 1008892085552283676) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033746499) (lf 105560230330426) (lf 5033746499) (lf 5033746499)) (node (lf 9076843046387410583718) (lf 936849887629803542) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490133)) (node (node (lf 12013838499) (lf 981896874993221672) (lf 12013838499) (lf 12013838499)) (node (lf 981897982156300426) (lf 1116998268758081600) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 958547) (lf 1071957878195994672) (lf 958547) (lf 958547)) (lf 85765396856839))) (node (node (node (lf 221195) (lf 981901273039798283) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 1116987274044571692) (lf 12819226795) (lf 12819226795)) (node (lf 1630359) (lf 1117019159881777254) (lf 1630359) (lf 1630359)) (lf 3293443)) (node (node (lf 14161207443) (lf 8486322014807327686684) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 136347898544180) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345490593) (lf 828744804740546580) (lf 141302345490593) (lf 141302345490593)) (lf 3408183)) (node (node (lf 6375612447) (lf 981879282806915112) (lf 6375612447) (lf 6375612447)) (node (lf 14295834821) (lf 112158642372666) (lf 14295834821) (lf 14295834821)) (node (lf 16712016073) (lf 828759099197227040) (lf 16712016073) (lf 16712016073)) (lf 3514795)) (node (node (lf 56628003282983) (lf 123152416636968) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912724033677) (lf 981894677043822664) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056419) (lf 936859785516154954) (lf 2056419) (lf 2056419)) (lf 1116978478823964700))) (node (node (node (lf 112711552835717) (lf 1117019159478976523) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751783085) (lf 119852807700532) (lf 106114751783085) (lf 106114751783085)) (node (lf 136354475966664) (lf 114361558278224) (lf 136354475966664) (lf 136354475966664)) (lf 3293455)) (node (node (lf 116558702747794) (lf 8043645193033766928412) (lf 116558702747794) (lf 116558702747794)) (node (lf 96114251522628260181950494) (lf 8043681236124437119030) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15235326117) (lf 828753600833699860) (lf 15235326117) (lf 15235326117)) (lf 3522881)) (node (node (lf 14966841503) (lf 8456142888) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 1117019159478976570) (lf 1646665) (lf 1646665)) (node (lf 892973) (lf 936849888569327652) (lf 892973) (lf 892973)) (lf 3457393)) (node (node (lf 57727649128485) (lf 1008900880973856812) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449862223) (lf 9150539935839179931724) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 8781695128555888640080) (lf 7986798647) (lf 7986798647)) (lf 1008900880973791243)))) (node (node (node (node (lf 1597587) (lf 100064014286859) (lf 1597587) (lf 1597587)) (node (lf 11068532859376786292748) (lf 7822320301741961707564) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1008921229322191048) (lf 981901275455766612) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1007707)) (node (node (lf 927837191354318986) (lf 1116978477548240924) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 65425170161687) (lf 109958276907060) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101304989) (lf 7453151215494289850380) (lf 15101304989) (lf 15101304989)) (lf 3522845)) (node (node (lf 711654513434574986) (lf 8043735265026314502172) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115557171377) (lf 9150593966940080570422) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805324288199) (lf 7674728321559367811092) (lf 135805324288199) (lf 135805324288199)) (lf 3440973)) (node (node (lf 1008894837821505680) (lf 1008911876090232872) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15638077641) (lf 9150539929242110165056) (lf 15638077641) (lf 15638077641)) (node (lf 7449747505) (lf 7231979452087373643814) (lf 7449747505) (lf 7449747505)) (lf 3473789))) (node (node (node (lf 13221666949) (lf 105560230330379) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 9150539918246993887276) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 9150621008329054142554) (lf 1744981) (lf 1744981)) (lf 14093884496544902529118)) (node (node (lf 14027071633) (lf 981870486713958428) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651925142) (lf 119853881704500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967070927) (lf 882806691430170636) (lf 14967070927) (lf 14967070927)) (lf 3457325)) (node (node (lf 88521223397525) (lf 9150620974244193681436) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624729795) (lf 954873077803057210) (lf 13624729795) (lf 13624729795)) (node (lf 8121032807) (lf 8560145016600784257046) (lf 8121032807) (lf 8121032807)) (lf 3440987)) (node (node (lf 15235080355) (lf 112158642372648) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 8043699260418551283784) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 8560145030894435418160) (lf 974931) (lf 974931)) (lf 864776894657298443))) (node (node (node (lf 1269899) (lf 1117009263874179083) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 918834384642424884) (lf 16040583343) (lf 16040583343)) (node (lf 14966907031) (lf 720657312494387220) (lf 14966907031) (lf 14966907031)) (lf 3482023)) (node (node (lf 1220629) (lf 864776894657544220) (lf 1220629) (lf 1220629)) (node (lf 12953559197) (lf 1008906378532044854) (lf 12953559197) (lf 12953559197)) (node (lf 141302345375905) (lf 8781343814799604269076) (lf 141302345375905) (lf 141302345375905)) (lf 3391803)) (node (node (lf 4228112407) (lf 94566456066088) (lf 4228112407) (lf 4228112407)) (node (lf 14295801989) (lf 116555346772026) (lf 14295801989) (lf 14295801989)) (node (lf 59930564976683) (lf 936849888300892192) (lf 59930564976683) (lf 59930564976683)) (lf 3424615)) (node (node (lf 88859811120685952419553286) (lf 1117019159478976552) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8707854109071898132620) (lf 9150593976835685220424) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859763) (lf 1071984267011932264) (lf 1859763) (lf 1859763)) (lf 105557411561483))) (node (node (node (lf 7527046280383705464964) (lf 136347495776267) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105564995960976) (lf 136347495383092) (lf 105564995960976) (lf 105564995960976)) (node (lf 12765696389844703002698) (lf 138004682702958) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3277079)) (node (node (lf 1237015) (lf 9150449837458353291292) (lf 1237015) (lf 1237015)) (node (lf 105565935550638) (lf 9150485880549023481910) (lf 105565935550638) (lf 105565935550638)) (node (lf 127558517031076) (lf 6494019607249497178132) (lf 127558517031076) (lf 127558517031076)) (lf 3227973)) (node (node (lf 53330676293663) (lf 954863182198259752) (lf 53330676293663) (lf 53330676293663)) (node (lf 57729796874309) (lf 7527172407557188288576) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906480301) (lf 7305766427282834440228) (lf 15906480301) (lf 15906480301)) (lf 3391859)) (node (node (lf 58827831877675) (lf 7527091331768779194412) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040730831) (lf 981896876067078220) (lf 16040730831) (lf 16040730831)) (lf 2023655) (lf 94566456066059))))) (node (node (node (node (node (lf 286731) (lf 116553870114827) (lf 286731) (lf 286731)) (node (lf 94569476931722) (lf 900814488306401324) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040714439) (lf 1008918475173527628) (lf 16040714439) (lf 16040714439)) (lf 1693419988264583272)) (node (node (lf 81605370723245044590002182) (lf 85765396955164) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187619) (lf 981890277923356724) (lf 3557187619) (lf 3557187619)) (node (lf 120410684874907) (lf 5534689831825006821388) (lf 120410684874907) (lf 120410684874907)) (lf 3490073)) (node (node (lf 2214780949) (lf 8265042150715703230492) (lf 2214780949) (lf 2214780949)) (node (lf 1581121) (lf 918834386655871030) (lf 1581121) (lf 1581121)) (node (lf 61029942616103) (lf 882806691967041556) (lf 61029942616103) (lf 61029942616103)) (lf 3260743)) (node (node (lf 53330676293661) (lf 1116992771199516712) (lf 53330676293661) (lf 53330676293661)) (node (lf 128106595147973) (lf 900825485704495168) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826438324327) (lf 828755801064947750) (lf 69826438324327) (lf 69826438324327)) (lf 3424633))) (node (node (node (lf 2483134469) (lf 123154631229498) (lf 2483134469) (lf 2483134469)) (node (lf 103915460010125) (lf 9150485875051465343020) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 1035944469642133588) (lf 1728595) (lf 1728595)) (lf 2056429)) (node (node (lf 3288604689) (lf 7822194192156302082076) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957911) (lf 112157300195380) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 7010438364923710062604) (lf 1826911) (lf 1826911)) (lf 3227943)) (node (node (lf 1286173) (lf 954848891365916700) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595545776) (lf 1116992771602710582) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805726941383) (lf 8781587009179482718228) (lf 135805726941383) (lf 135805726941383)) (lf 3244369)) (node (node (lf 2617548835) (lf 981894675969933352) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 9150566950839874437184) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657385143260479568) (lf 8781587019075087368230) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3408255))) (node (node (node (lf 13490069637) (lf 109958276907019) (lf 13490069637) (lf 13490069637)) (node (lf 7449468967) (lf 981879285223211052) (lf 7449468967) (lf 7449468967)) (node (lf 14832804037) (lf 9150621011627589025888) (lf 14832804037) (lf 14832804037)) (lf 17249018049)) (node (node (lf 1812127763) (lf 85770363109404) (lf 1812127763) (lf 1812127763)) (node (lf 12886417590) (lf 1117015860944044084) (lf 12886417590) (lf 12886417590)) (node (lf 193520556818512) (lf 7305766414088694906892) (lf 193520556818512) (lf 193520556818512)) (lf 3375413)) (node (node (lf 8117414157133615939724) (lf 94561490010152) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 97926090784102505085681668) (lf 1117002666804314170) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121032777) (lf 8560145018799807512602) (lf 8121032777) (lf 8121032777)) (lf 3277151)) (node (node (lf 29140078370853) (lf 116556688949288) (lf 29140078370853) (lf 29140078370853)) (node (lf 12249124497688531386436) (lf 8043735289215570313288) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811059) (lf 936853188446388286) (lf 811059) (lf 811059)) (lf 981870486713761799))) (node (node (node (lf 80999653353768227677749252) (lf 1117012562409111563) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416605737) (lf 100062672109620) (lf 35737416605737) (lf 35737416605737)) (node (lf 1843401) (lf 1071947978631921702) (lf 1843401) (lf 1843401)) (lf 3195149)) (node (node (lf 5704491029) (lf 1008892084880883740) (lf 5704491029) (lf 5704491029)) (node (lf 69823350956087) (lf 7822284278442500816950) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892579) (lf 8560009907512451268628) (lf 1892579) (lf 1892579)) (lf 3309887)) (node (node (lf 12819112095) (lf 112155286732840) (lf 12819112095) (lf 12819112095)) (node (lf 12027736542807803314182) (lf 119853881704506) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 109412288167125515646877738) (lf 8560226086891635212320) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3457387)) (node (node (lf 126455515504802) (lf 819749693805723692) (lf 126455515504802) (lf 126455515504802)) (node (lf 5436465223) (lf 1117002666804592712) (lf 5436465223) (lf 5436465223)) (node (lf 958517) (lf 7674755366246876266558) (lf 958517) (lf 958517)) (lf 126450682626059)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126450682724363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 1116987273641410604) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 1117004865827848268) (lf 53331750395977) (lf 53331750395977)) (lf 16712130745)) (node (node (lf 1695889) (lf 900805692213231644) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 1116998268757737524) (lf 12282388627) (lf 12282388627)) (node (lf 9224362949183415074970) (lf 6124985642184786214924) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277083)) (node (node (lf 1269787) (lf 900805695837372444) (lf 1269787) (lf 1269787)) (node (lf 1441187619047604256) (lf 8486457137089800208438) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 108203214782563847118798886) (lf 1044936278552674324) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424585)) (node (node (lf 53330676293649) (lf 119852807700520) (lf 53330676293649) (lf 53330676293649)) (node (lf 15638012103) (lf 8265060184905422045248) (lf 15638012103) (lf 15638012103)) (node (lf 16040706222) (lf 882806693175001126) (lf 16040706222) (lf 16040706222)) (lf 3539321))) (node (node (node (lf 1220741) (lf 136347495383051) (lf 1220741) (lf 1220741)) (node (lf 8707655931444491223180) (lf 8265060173910305767468) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916739) (lf 116556689129556) (lf 14295916739) (lf 14295916739)) (lf 2105565)) (node (node (lf 10805715085) (lf 9150359765465805717532) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669479) (lf 1008922871206674484) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825498701903) (lf 7453205258689818394636) (lf 69825498701903) (lf 69825498701903)) (lf 3408169)) (node (node (lf 18143888187405) (lf 9150566931048665137180) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 981890277923356730) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 7010510428015306260502) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391829)) (node (node (lf 6644129827) (lf 1117002666804314152) (lf 6644129827) (lf 6644129827)) (node (lf 120410282221763) (lf 1008911878103760960) (lf 120410282221763) (lf 120410282221763)) (node (lf 1657384043480219696) (lf 855785096081817648) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 3539327))) (node (node (node (lf 1638532) (lf 1117004865827602443) (lf 1638532) (lf 1638532)) (node (lf 12819243183) (lf 9150620983040286703660) (lf 12819243183) (lf 12819243183)) (node (lf 1728663) (lf 1117015861346893920) (lf 1728663) (lf 1728663)) (lf 3195139)) (node (node (lf 14161191059) (lf 7822239228152575868956) (lf 14161191059) (lf 14161191059)) (node (lf 16644571321) (lf 126452293746740) (lf 16644571321) (lf 16644571321)) (node (lf 193520556703776) (lf 8560145011103226118156) (lf 193520556703776) (lf 193520556703776)) (lf 3506485)) (node (node (lf 2214846491) (lf 900814488306286632) (lf 2214846491) (lf 2214846491)) (node (lf 13758931139) (lf 1008918473160097850) (lf 13758931139) (lf 13758931139)) (node (lf 16712016103) (lf 6494001599448057430048) (lf 16712016103) (lf 16712016103)) (lf 3440993)) (node (node (lf 11611185285) (lf 1117012562409111592) (lf 11611185285) (lf 11611185285)) (node (lf 12249124497688531337228) (lf 9150539933640156676168) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2023651) (lf 936857586492899398) (lf 2023651) (lf 2023651)) (lf 1035913683047514123))) (node (node (node (lf 112711552868493) (lf 1117015860944044043) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288670225) (lf 109955995090996) (lf 3288670225) (lf 3288670225)) (node (lf 16711950549) (lf 1071953476190060592) (lf 16711950549) (lf 16711950549)) (lf 3211535)) (node (node (lf 117108525670547) (lf 7379562406379015110684) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823216705591) (lf 864791192469504054) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007331) (lf 828752501322055700) (lf 15504007331) (lf 15504007331)) (lf 3440961)) (node (node (lf 14966579355) (lf 126450682724392) (lf 14966579355) (lf 14966579355)) (node (lf 15503794375) (lf 123152416636986) (lf 15503794375) (lf 15503794375)) (node (lf 7315742797) (lf 828759099465662500) (lf 7315742797) (lf 7315742797)) (lf 3375473)) (node (node (lf 26940786663461) (lf 918828887084269612) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 8265096220299510841420) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 8781587036667273412678) (lf 8121147447) (lf 8121147447)) (lf 94561892663307)))) (node (node (node (node (lf 1597573) (lf 136348770959412) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 864785693569187884) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223433) (lf 8486484175180238897236) (lf 6510223433) (lf 6510223433)) (lf 1153058410315186360)) (node (node (lf 1433759) (lf 1008892084880736284) (lf 1433759) (lf 1433759)) (node (lf 1387172460461588500) (lf 981894675969933364) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14832853197) (lf 7010429357724455305228) (lf 14832853197) (lf 14832853197)) (lf 3440925)) (node (node (lf 85232590957989897410068490) (lf 918820093004709916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389105) (lf 981884781439172662) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726957799) (lf 7674701299961603538964) (lf 135805726957799) (lf 135805726957799)) (lf 3342667)) (node (node (lf 106113677893777) (lf 900825483422728232) (lf 106113677893777) (lf 106113677893777)) (node (lf 15638012101) (lf 8265096213702441074752) (lf 15638012101) (lf 15638012101)) (node (lf 7449976881) (lf 999900283486847014) (lf 7449976881) (lf 7449976881)) (lf 3391869))) (node (node (node (lf 11074117765) (lf 1008911876090232839) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 8043735273822407524396) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 9150593986731289870426) (lf 1728659) (lf 1728659)) (lf 1810621)) (node (node (lf 1450129) (lf 900805692213329948) (lf 1450129) (lf 1450129)) (node (lf 135801968320663) (lf 116556688949300) (lf 135801968320663) (lf 135801968320663)) (node (lf 105785658228184424664121374) (lf 7453232280287582666764) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309867)) (node (node (lf 1279039888305635340) (lf 9150593952646429409308) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13356277955) (lf 1116998268757737530) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266164902) (lf 7231979443291280621590) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539285)) (node (node (lf 15235063971) (lf 1008918473160097832) (lf 15235063971) (lf 15235063971)) (node (lf 981896882577490058) (lf 105561572851776) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 958515) (lf 7231979457584931782704) (lf 958515) (lf 958515)) (lf 85765396856843))) (node (node (node (lf 352267) (lf 1035944469373550603) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 100059450884148) (lf 16040452267) (lf 16040452267)) (node (lf 2023575) (lf 136347898544234) (lf 2023575) (lf 2023575)) (lf 3318163)) (node (node (lf 12013756563) (lf 819740901202378780) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 864791188308705334) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123709890896033) (lf 5903651739295679725588) (lf 123709890896033) (lf 123709890896033)) (lf 3424567)) (node (node (lf 2080595991) (lf 1008900880973791272) (lf 2080595991) (lf 2080595991)) (node (lf 13490495621) (lf 981901273039798330) (lf 13490495621) (lf 13490495621)) (node (lf 136355080093896) (lf 8560081971703559094304) (lf 136355080093896) (lf 136355080093896)) (lf 3539297)) (node (node (lf 56628540153895) (lf 1117015860944044072) (lf 56628540153895) (lf 56628540153895)) (node (lf 8707854109071898132676) (lf 981894678385999944) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056403) (lf 999913478834339920) (lf 2056403) (lf 2056403)) (lf 85770362912779))) (node (node (node (lf 112711552966797) (lf 1117019160754192486) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751766673) (lf 123151745237044) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 114361558327376) (lf 1794139) (lf 1794139)) (lf 3326223)) (node (node (lf 116558232961156) (lf 8265006121918684200988) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691372719) (lf 8265042165009354391606) (lf 106115691372719) (lf 106115691372719)) (node (lf 15637979301) (lf 7010510426915794632724) (lf 15637979301) (lf 15637979301)) (lf 3547567)) (node (node (lf 1318945) (lf 100059450884136) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 136347495776314) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315497005) (lf 1044936279626416164) (lf 7315497005) (lf 7315497005)) (lf 3482023)) (node (node (lf 10920940892388331929636) (lf 94565113954348) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14027448523) (lf 954875279644983372) (lf 14027448523) (lf 14027448523)) (lf 16712130791) (lf 1035922479140667403)))) (node (node (node (node (lf 1597603) (lf 105557411708939) (lf 1597603) (lf 1597603)) (node (lf 11068532857727317475340) (lf 8043681230626878980140) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8265082710607389065360) (lf 8486511196778003169364) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1007675)) (node (node (lf 1187857) (lf 774704901304713244) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 1117002666804314164) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832804045) (lf 7674512144379207122956) (lf 14832804045) (lf 14832804045)) (lf 3178785)) (node (node (lf 8043492070650799079562) (lf 8265096193911231774748) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557105825) (lf 9150620988537844842550) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108608413863) (lf 7674737328758622568468) (lf 128108608413863) (lf 128108608413863)) (lf 3457357)) (node (node (lf 1008911880453079196) (lf 105560230330408) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1712329) (lf 954868682575216704) (lf 1712329) (lf 1712329)) (node (lf 7315726417) (lf 7305766428382346068006) (lf 7315726417) (lf 7315726417)) (lf 3506557))) (node (node (node (lf 13221798021) (lf 1116998268757737479) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 954857687458938924) (lf 7449485359) (lf 7449485359)) (node (lf 1531287650685304900) (lf 1035947769519194202) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 14093884496544902529086)) (node (node (lf 14027202705) (lf 1008892084880834588) (lf 14027202705) (lf 14027202705)) (node (lf 9076626847213796245654) (lf 1117012562409111604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967070879) (lf 909828289194442764) (lf 14967070879) (lf 14967070879)) (lf 3506477)) (node (node (lf 121506840682645) (lf 1035913684658733084) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235375299) (lf 981894675969933370) (lf 15235375299) (lf 15235375299)) (node (lf 7047274569) (lf 828750302701420570) (lf 7047274569) (lf 7047274569)) (lf 3473755)) (node (node (lf 12013887651) (lf 981901273039798312) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 8486421118188385828936) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 8560226095687728234544) (lf 974899) (lf 974899)) (lf 864776899690758172))) (node (node (node (lf 1400971) (lf 116556688949259) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 954863182198259764) (lf 1450033) (lf 1450033)) (node (lf 1108007568218308758) (lf 138001058529300) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3514795)) (node (node (lf 5704425491) (lf 900805692213379100) (lf 5704425491) (lf 5704425491)) (node (lf 12684992669) (lf 100062672142390) (lf 12684992669) (lf 12684992669)) (node (lf 9445746397716005126304) (lf 828750302298767380) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3440955)) (node (node (lf 6375596055) (lf 100059182432296) (lf 6375596055) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 1117009263874179130) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030076604459) (lf 1044936279357980704) (lf 61030076604459) (lf 61030076604459)) (lf 3457383)) (node (node (lf 88859811120685952352403462) (lf 126452293746728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854107422429315212) (lf 1008916276150272072) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1728691) (lf 7674728344649111994430) (lf 1728691) (lf 1728691)) (lf 109955994943499))) (node (node (node (lf 7527046286980775231620) (lf 136348770959466) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564995944592) (lf 8456192052) (lf 105564995944592) (lf 105564995944592)) (node (lf 12765696389844703002650) (lf 1044949471014486096) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3293463)) (node (node (lf 10256632915856606773254) (lf 864776898818342940) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565935550622) (lf 900819989488533558) (lf 105565935550622) (lf 105565935550622)) (node (lf 129757540286628) (lf 828759098391920660) (lf 129757540286628) (lf 129757540286628)) (lf 3342661)) (node (node (lf 2214830097) (lf 981884780365135912) (lf 2214830097) (lf 2214830097)) (node (lf 12101532530700077023300) (lf 7822320312737077985344) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1957999) (lf 7674701308757696561188) (lf 1957999) (lf 1957999)) (lf 3473779)) (node (node (lf 90067113590792198824411146) (lf 7822239236948668891180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 9150566957436944203852) (lf 13893198023) (lf 13893198023)) (lf 16577781943) (lf 3892740107))))))
set_option maxRecDepth 524288 in
private def p27402 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f21d9c06107650ede03083b68413017c104420380be080a102c05f0409081e02f820689171884245448d8c421232247c621091d1226310848880f7016c03d407980b601e208fc05d023d047602e811c8247017409144918c421242778c05f1de1388e0188e229c4b02e47124f3784ba3ad2795c6cd0d7b1ddc35e4ed58af218e20a1c165020905060a186370281338e2be822c995f32bc0958129193932be657812d19c509ce11e80a7061209ca3a4c1651e550bd632880ff096219fc37382f48e2f1304219848e8dcf1d2437346ab8dd21c5a339c0530146085c0138066896b003c76a86aa810f021c339876d0e8e12d271cc0311c71164e12b85929e6b00c40264e9580be18ac3138e9504093cce339808680970dd40254e278062389a798c39907ad3cbe05f8f2d87f60272751cea300d53cae08280131c4d3a3e0168e8e9e53004c0824f27898a12d24a5c94d12960b944ae4e93866a3a4a792c0570ca13c8e19a8f029e4330d42c38c329e3f1c0c38ac7930e293c7602f824b01390ed603083b49e370acc1824f198c420ee603083b89e2f093404e4f1182b201547884f15811e026c13d4f138812096c2c74f11818e3c3e14d86509e1b0a641824f0b8df20d22784c08f04f93c1e12b858e8cef19dc04344b98c7612e2782c08b012e09ea781c55f0755196632c83688cdb19b40434f019d0e076a3bec7990efa172a77fc1b304693a46045809704f91e0600780871d22193a35bc7490d6d1bf63c086fc9dfb0cac167470b8dd21c2a77dc31704f93a8e75180868cdf19bc0434edb80be3b6a77ccee3062507fe16881fe9def015c0ff4ec58bc63b1277ac26706253bce172830a9de3092c1044eef8f4e1b763cc86dc9ddb153c30b4eeb805e389a774c46315651cae39586e90cd53b9e126827c9dcb17ac25586d89dc71e1c3774ee18066013a76fc0b51dbb0e8c0284edb8372094c1044ed99dae2acc07388c29daf039407489229dab1d2432a46078c0e3b4e31187850f321e5a768c6cd0d631ddc3584ecf88c22d72766cb5d01ce23a2304c5e30852182232fc65f0e693b2e2358ec9816e0142763c46b00a13b162f586068e771e6439d4ec38a9e13ea760c01300913afe136830a8f0f1e243c346758cea021a397c7990e5d3af62f3828505253aee05b8e9c9d730a141484eb785160bbc16a47a38f4a1e8c7384eb587fa0272759c40909813ac612e858e8d6b179c35a4e8b82e23a2a35ac2851d61080610080871d221ad271bc0311c6d1a9e3c086a68ca301043284eb1852206f416a46db8f4a1b6a757c5e7052239b430346678f26199a320ce5d0c813ab62f18e5d1ce1198e33187a31cc13aae2c08c429d531e4c35a4ea783360cb2750c0431d413a960a7812b010e01a4751c66d0f22199232cc70b010e196433b46718ce2021a382c7810e093a860d681da9d3f0cd41b54e258062389274ec02f00913a6e74b81e48cf71e0433d4651810e19c4328867b01fd3a662af847b13993a5e00a80488d1f1db4347468b8f261a2a74ac23503660822380c7910e013a4e04386710ca21c141b14e918f2619ba090c05d02413a3e05680488cfb19f43b686a88caf195c3554e8d8f4e1d8e3cc87629d170aac0824e89816209ea743c6ab010e195c33a4e858732013a092c05d01a20492361c273010e1b0c3c8866c9d0706c40f24e818c4e1754740804f07460e6427c47758b52197632e87749d03189c2ea8031006613fa73fc033009939f62f5863f1cf738143024e79802e007c0e84e198066386273bc63f1cbb1e8c33187958f2a188a720c0b704f50bfe02e812485fb0bfc04b82fc8db3105c2a38e408cc3198436c41bd9cba1b6a0ddc1bb037a1782304c4410e6a182432fc65f0f1939d60c184c89ce7044409a4e718bd63982737c417098d39b63c286c98f321b2232dc7870cb61bbc1854e6b836a0082734c5f30c81399e0c6830c8da71e943694e65898e398e39787990e99398630c86408d971b2c186865b0ddd397e3d18e5d8f4a1b1a72dc293036f188c0db86ca9cb3178c3044e578506075c14f4e558d2e1cc63c487308e731ce43d286928d0f197c3434e538e5a39463d287389c9f196c36b82a09c9b1a5c725c7890d9539260e082570405391e16e86389c8b127c2bc835907ad390e30c863d0b4e1e8c3d2876e9c83181471fc4c7084b1e1c3c4874e883b107404784249c7b17cc173829e9c77004c00e835e88b3117422c80da9c7302dc0244e378746013a064c0c901e538d616d86389c67023c04c819c9c6302d40254e2f8e0e14763b6867c8a270dcc289851d0bc138b604a8020836f1e243cd41b5836a06dc2f04e2b88120272714c4ab0995389e05a80488e8b1e443a241a389360f820cfc1a30116067a712c3a10099388e05b804c9c430e6c0264e1f81760c8413e44dd88321c043c8872289af137426b86389c2f018419c8e169c3b0cdc1b94e1b87f20e341b94e1981720e540254e1787a20fdc1d84e158c460c2c3cb87990dd9384e25182df0c71384630e83a70ade11f431187390f4a1e52707c61d0ade0e9c2b24e0d8436382e31186bd0eee1e72704c49b0c71381e30e83a7090538163c18e038f4a1e8a700c5e30bde18226ffc42f086200826fec57504d616ba6fdc61f05160b8c1694df98ae60f1a302c5e30c0937de20884171809) (q (ReplayFast.packedGroup 6 0x3d21e4c5830c7d0b5e7ee87690d36014c16b87cf00aa04dc09c83c9030621aa1e4c2d70f9e3efc43a846f1ef2215a187c6950e990b5e16b88651f7e21d41878faf01d2203a187c46510ad0b5e7df887509320f24310884b0c72191c41d8879061e037402a805710520b9416b8fc50dbd1f9e3b08fc08793015402b82df0fee203c414828505b21b8435e85751f210c3e24c86211f7e21d443c805500ae212c31c8647079220ec0a5817710520b9416b86dd0dda1f9c187484b90963f44435484b8ad621e47df88750c32016402b88731f821d8423788570d7f17943bf43c99f7e21d443c805900ae191443583c90fee01dc42585731f9d0f267df88750c8e20ec322886b10f2186402980570aea09ac10e86b90d7e1b0472887210c4617941e488569fd70cf41b94fe98d3a04e27f3c57b0c713f167e2880e8fcf09b43f34fe58efe19742d743d380720f4c19c835e9fc70a0c36882909fc31cd43cd4fdd90f2016402b8fdc9fbf12ac2644fdd90e63f062b68fc09fb710b42254fd985ca0b5a7d8c5730ca921162b98f7c879321e402a805900a63ec47d98865092a112c1a1835506b22114425840f07913f5e1ac844a8acb15c43ca87590ac93f56300845e9fa7180415e4fd190f2016402b856b0af2212c7e7c8731efa3ee47e04fcd85060b9c1504fcb8efe1d842b3433b8bb613ec27c803f06760d7a7e4c35909fd3f1e36f8fc59c963af27e1c4a709153efe7df88790bc6186402c80570f2a1d644398fc18b0615927dfc56d10e53ef60cd83289f771a6c3cd4fb98eb21c627dbc4eb00413ed62cc863c9f6712ac2404fb180aa0164213842d090621927d7c05500b23dd47d6c4290e7a3eae39884409f5317ac72c4fa786a60f827d2c7851cb13e8e24b8ed49f431e1c22085bd1cb13e7e0c684ce9f3b104c2b983ca9f373e6c1494f5989d63d627cdc5bf1cb13e6620584c69f2f10b42444f958866122a7c9cee306193e46029805705ba0b7c41d87f71f1f09ac10e4f8d81da04e27c5c7610efd3e2631185b91cb13e1e3ca82850db60b627c2c28505b13e0e0d982029efb01640298f7c9f031e1c3b24f7f9da639627bec41307953dee02a8053030e04da7bcc0ed101d3dde3c38e589eeb10a4241470980861c2438286570ce2001c0ed4f73802607427b8c497091d172e287875f0b953dbe01c807a9edb0ed41dc833903453dae33387028f2701043c98e2f01fd3da61e080290f493d9e24e814a9ecb00b403d414381a2050a7b1c4bd086612227b0c16b01a204727afc57d07bd3d76047808d0b1d388605b80331c413d6e0b581049eb313a40104f578866124c25d8488827b032c0b1813d02393d560528029078a01aa293c08b04f5148629085270bc13d4e25086389ea3022c1804f4f816e0e7e1cf80509e9b093c18b8f48863f0c9418f86389e9703dc25081469e9302fc13e4f4787d219b2269c4d303411dde3bb801b01e50c7618e86389e8b05c4127831705560bea7a1c49f0c71072e35181ca9e83093c0ba8f2e9c5705d47154f3f865e0d8a79bc1711e6d0ad615a82b10bc138ae12e8e2a9e7b0a141694f3b878a01a21cdc39b009d08a614886c90dda0c2a113c229044e18e218cc319059d3c8e28c85909e231b6c3ca4f03866e0d7a780c6ad0e160d9a160c157018e0b0275bc08b060938762038e1c9d5b1424117c32f06c908ae117863504550f5605983d500f93a9631186f506193a8e72e863c9d3f1e6c3a984c69cfb1c843cd46a98d52147407f4e698c2a155a160c67b01fd0ae615c85d3058137e606380fe85eb058417a47a580a63a8a3d0c0431e01190630c86408f3f028475241ff80ae07fa3cec0591e051e6602c8f2289730fd425c4797848a3c423c9c3ed1d3d1e4630c8eac8d6b187c35a47898c3e3ada3bbc03b03a11db630c8e7c8ecf186473445698c3615a22b2c61b0ac9159e30d85668ac7186c2b145618c361582240c61d090111f630e847c83b3010c0ec406b80a601aa08ac0550229045e02a811686cf01141b34365808a0d92033c05300cd0d8e022836286d701141b54369808a0da20efc04303bd076e02181da83bb010c0ee40ff808203fa1d4c059075101a6029806880db014c036475d882637e214ac5e705290a4e2f38292852f179c14b44458bca1112221c5e5088511062f284408523179c14843ab80b20eaa31ec6190c790b4e30f82d289071874241447f8c3a11fa16cc61f05b10b5e30f82d685ab187c16a460b8bc6182a21fc5e5087d18fe30c863e8c87186432147558f121d72387c7890e1d1b5e3c486d68d0b1e24342471b8f321e5a37bc7990e351aee3cc86ba8d2b1e6434a466d8f2219b2326c7910c991bd637b86f48dcb1bdc37246d18dee1b42360c6f70d811ace37b86b28d3b1bdc34e46898dee1a223a9c7550ea51d063aa87408e6b1d5439a47218eaa1c82389c7550e251a6e3aa869a8ec31ddc3b3475f8eee1d7a38fc7770e3d1c463bb87108eb31e943b046ff8f4a1d62374c6e90dfd1d1e3b687468d431db4350464f8f26193a37dc7930df51a8e3c986a28c471e84311479b8f3e188a3cbc7970c451dfe3ce86228cab1e6c31145cb8efe172a007c655001d194e329800e8c9f193c007464d8c9a003a79cc2d102b2090c1794eb98bce3ae2724c05f1c910ec603083b080ff016c03f407d80b6) (ReplayFast.packedGroup 6 0x186444043cb843a45042b5846110b20f2c2338846879701640298411068a0f2c38e8731218908762b59141043a016402b85651f8215ec3fe45658ad6186c2f38f8a843b186c2f3805900ae159402c805300ae382c10e859d0efe1c7c1e551418bce15ac02c80570af2213430d8f8b1f82214a89fce0b043944f60bb825f0659204630d85648fb720442bd87ed04d21f6a390c7210ef12046408857b0fda15ac02c805300ae087435c87591f82206289dc7710b5144e612681eaa26f06c40f451359f023962899c5af1f7e182a1b3c32f06cd09ce1068272a263100c2c944c1881205d4260508f835a423a897c575147544b68958be50b022fa2895c5850b062f82894c5ff09ce14ba892d125224f14f42a489aaa24b26bc2a08be2a247069c12281d89ecb02b47b25121885a122a88fc16f01f5447627780209cf717ac73d863ca237146484c511980560df41a450d5880243522c5c5fd0a5d16262c4809b0b15445e2c2863f0f521b5c3aa829f0b8e143a88ac5cf0baa176c0dd9113849a079a67fccff1c7233ba888c32f07ce3d54334870506c5443e05b8edca137142c84d510d8946052a033c12f00cd442e214843ea2131d34267509d834e427276ac4a31da9441e35281d89ef33de42674cb780a6016465b51058626133c881c7530de54406771860a80cf085c03350f7894243da87fc5770e3543f61358312a1f704bc0508068a1f3176c22550f78856112a87acfbf0b4d43ce2fe845e80d7085c035432389ce13e218ec323063943c60d381d8a1df1614286465f8cbe182a86cc58505ce3fba1bfd0d906fd43b63688296a1d718147368292a1d306b43d04ea184823a82873c7a31d891e9601387a4a13b07bc84e50e58cc24112825d04b1d79438e2df8292a1c31e143649044a1bf1d3c86ec6850219436e27384faa1b31c4c3c650d78aae139c27f50d5890a13023cfc0550f3d14de36482968a6714dc2e78532a1a710ac24f8fd6a1a317ac31e50cf8afa01dc1f050cd85ca39c21d4c3350751432e3c286c90521413e827860aa1931b2c75e50698bf60b1483450c78bf2185a862c0e9088908a61418228a1871b24860c6ed217f09b418950bd8b1e14da354c6a903bd42e62f890b8907720ec3a550bb8bf241a285cc4c70e96380c85bc5850c7942d6173876721670c2c858c6f50f5d215e16f8856a15f1b2414950ad852642ae725874ea153126431c50a7a0463af2852c7a1214700341b550a18af6140284fc4e70a69427611d87a0a137091c0ed508d805a4232742c0331d0942662038372a12f026404781a09e37096478d509586720ec2849c47b022d37e60ab8df8a12310d419f85e0a11f09040ef4f63892e0eb47b1508d815a0132845c35d007613fa844c403067e0eca39cc7610e7d04de23f8739026d421e2f68604a10b10ac841c6010bc138d63248e34a10300bc027507f8b7a16fc813507d893a137a83dc433091221ac22f4e8d8ada12ac83d85c50b7a1584746863ca0f712ac2b6827f1cf941862739060a0f315dc03283cf8efe1c7c1e74e7d895611f23aece7d0eb941de2c084e30ac141d616f857d00ee08c2839c34b06ae0082838c2e7061941be193825f0b51410e2f39042a0db139c1b78534a0cf07142f39066a0d717dc834c6470c2d419e32a8e4b0521419625384caa0c7178c7bf50618aa213e282fc2ef1ff5172e0eb85caa0bb10442d3505b882e407a82ccf790991415e2f1861f1efd4156701863ea0a7128c1ee50518aea1c6a66cccdf19b204ac64a504f8f0a1b2475e504d8526412e368878f1cb141262bd8230a08f0a0c0728292a08b0a0c149503585ba016c02e9034a07f071c141903f05213fa67f48622a08706dc75c50418f0a1b2475c503f8da21e3c81b503d8bde40e62f19038a0771e1c81b50399da640de2a48604a06b12740cd81469f431e6c32a87351f4140ce0448011009140c60748293205f408c814502d81d240a2815c3a708f94086030805d092a4082814c4290881409e22090258526408e36887369e97016c00c801100ba3d2c0a05021885a123a288c5110bc1407e3bf865d0b4d40763b086e0a0371dd43bf501989ce178280bcf8b0ac5400630f871a9ff7187c7fd42a18bde0a82727ce4f0f511986368900085430a8472c86610f1d405621183dca0270a1472d5011895611fa807c06100ba4036219848ea017197c22040938126022413d50098cba1dfa7d5cfab0ca9401e7f0843ea00b187438d50038c6e0cb2800c78f0c093ffe12981b903cd3ff601c807c9ff715c40fe87950db60b4a0dfc1bf038217827fcc1b103cd0eae1f5833506d63c7c1d54ff78086069c3264ff587de0cd4285836a9fe7142c1b44ff1892e3e52664c3bd078a33227f7c5f10c7d3fb605d816901391e8e3d187829fd710a423f4fdd877e0ef464c4fd18bc63b4c7004fcf84d638527e2c5a91f7f19743c54f91807603da7bcc7530f353bde06b82fe90f31bb418648758352084c77b407f89fe15e42bd807e8a0b0fcc282836490e7026c04781e7002a0132435c3ff1fd509fe3a087ad0e7e1d842c185610b7618f2112c225016201f213cc27f011a09e2432ce4b0ddd04fe194813f0c71215e25180770295212e12783049077380c31e48298ea61eb2407c7310f511fde32386388f9f17ac30440fb8196047207ac0fb0026))) (q (q (ReplayFast.packedGroup 6 0x25ca93fc7871c0149f630c861b18ad49ee21985e0a4f310041d952778c361c6a910d2211f7e469a936c4e724d949d68a58ad2a4e7162c12d81e4a4e30a0c72d4f0b838e2732326c64d1e1549be27384fca4db0dbc2c5526b877e16aa934c18d0625499e21f871f0e6538fe71f8e58a47f48fc2bb856f147548fe5f98571145527be4f7923f13ed49962148e06a4c7160c2d35261802a007c1af52198c3648627bfcf890da20a442e185bf1efd40462149010a4bf301c1a28bdea4bb15d4303525b8be618fa92cc5490a7a274a039c4a30af2005c039835b238944be2b6912ea22f17cc88b465f8cbe110a92bc2830bde0a7a92ac2670615405602d80610112025480a52538b924132590c5eb0bde17b459052518826105c549524f8bc61c6a926c41323cd492e27185810ac5492630e861b1579491e2a3853f1599491620985a6a487151c2a48964a483151c54e51478bc6451a91fc577154d421e76290869e97022404881a11e95396e2f38e5aa47b187430d8c409f131e3c7c451c5a38a0f7a91dc339076548e62f5904ca46f160c868523588263a7a919c3a71d1928d6919856f0ae228d2919ca530aee3042907c56d241d48c62a3860aa45f16f4241522d8ada15d452152118ada4842915d22b0ade15c4519522b94a215dc6074a318ada28c2914c1970655489e859863ea44b071c14852239f8a3b12910c5850a7a169a8d1c579234543d687a8ec4a43f037486941b5836a074290ec10f0905486e2c185610b7618fa90cc6190c3a310a90bc54722bd48560e391daa39b17bc8e651f78c3a47da909c71b0dda0c4a908c57514a1483e2ba8a52946315cc2ba8a30a41b17ac2f78b24a2cf459c2dc85c32099482e0c384c8a413060c09a52078bce1a5c34e8e4b0c46170c14946cb81ca060436552058bfe13bc2f052038c3619528b3c5e322cd181e2f18606a293178c8a45167a39a19542df9166981b17ac2f68c0ca403061c83851ff892a10b401f803b08953f8e2f38fe2a3fb0b9c70a51fb8ae21c6a32dc65b0c09478612f91e0a3f303a429b51f38da247ca8fbc429200d47d672591f38b7e0a428f8c0e919d147be0c386caa04b409422251ed8bf60b1415d51eb8dfe1e0a7dbc50109f60d6c7db51e9a1663f2a8f3c18d1ef1437686e86eea033180480c50078bca401a865d0cb1c0147968cc8294a3c71cdc344810ca3c305dc18951df88d62a728eec5eb0c3247328edc283052143b68768622a3b31dfc3b084e30b0e15824f7c5710ade27ba7f1cfe30c45475e0768ce8a3ab061c752519d84be08b2674d07f23391b2e17386ca99bb3374674812b1949474e0878f94a3a31b3c36887350c46170422151cf81da45368a68442a39b179c7bf4fe19fc211128cfd19f15a5472e19e83ff0765432e14190caa393139c8e3c5fd0bc114de29b8e58a38b0ee41fb83e0a387060c7bc4e0b80c200840798e0aa38306048dd4f778dbe17ac7bb51bf85b61fda8dec417099d46ee1738f92a373435c28051ab812e02648d5430182da0c027c2c10f1f09421e8438acea07740ec3b251b7882e152c2d351b585060a528d9c0e9052546c62f58608a35f191431c4ef99df23962304c0e90c11404e3ac876e9f9717cc173863e867f0cfc1dc45398bfa14e20dec1bd1e7939b630f87db8bce404a39ccebd1cda3b122dac7db0b6616d42b3873909051f6e3ca8fcb1ca21f6a8d6c33f067213e20e0c1c1036613ea8d5c209003e0ee289ac5ed226a41da8d4c53d22d742dc8b587a8a34f14f484351a58a8e18128d1c35320c146860b580d1023d467e1738a66a33b39648cdc785229f1b24397914ea33317242205197817a108a365c6cb208946560748440a3271c6c32a87851c96438c30251918a9e139c8c643238a9e0c8a8c7cfe1088542de2f890b6a31b17dc297518b8b0a309a8c4ce4b052d14de29b87849cfb10a473e517d81da45f28c3c4370bc1394e2148f751ca610fa8c2c43702023f528c1c5db0202036a8c0c10122ff10dc06d5179a2f2312a8bec187208a45ee4328312a2f312ac6205177812e0682212c4cf084a182a8bacf85037a3ae28b9c581185545c626785a306251e8e3d18e588ad3138c2c38568a1c343847004f939f2638028b7c35b22db073c27f516b8f0e3b128b4c6df22cf392c14951658bc6179455a4fef8b0a3fba8b1c5c705b13f2e30d8fcaa2c30b9435a515f8c32457638d87851d89456e30c85eb20713e2e7e0856d1f1545661368fe484fb092c13e4d0d9a16337c2628d0ca2af3e047e05155888a408c14b5153830e04d28a8c187099e0c3c09a4eef9dde18fa8a7c441229b17241494f878c3e3e1a7f4c5e501da3fa28a5c619229317ac7bf51479da6182a8a2cf6108bd450e30c861b15a545060c38f7880cf029c03350ef8be243ba849c0b500a11e4e0af879280d7009c0354e8d8b063a327f9c15b212509fe2b6827e9e770fcc7f940a5814a3cea0ffc24303fd1e761f7879c8f330fac3cc44b982c212e286ac16f21a943ee01290faa19f128c8674f1b82e23c6a83bc56d20ed445617387669eb703447ad4f7d8a2a4452705c33908951f6e2e284828acb015402b8f84843b1f6c2b2821c8797104c263421d843a45042b58f7d079621b2434c6190efd211e30c861d10d1159638f85648e3b179c30f877e8acb08742f3856b0efe) (ReplayFast.packedGroup 6 0x4bc6544d7784ae08223d5c61b0ada1eac3b08561243616cc72e47ab8f561dfc2d8863e9adf35bc6bb8db303de36626b7cd6f03ea07c46c44d6f9ade07cc6b550b18956380c72892c70c7916d630d85b4a0e342c483853cb8bca1c6a656c017009932a66568129195104b60968d3e9f7f3efc2d753c98aea3f929e3c57b1c690abe0f581e7055e06ea9e2c2dd028d4f0e0dc851b03cd033e06780f2a7830a2c16a53bf82de04729dec10719291ba61e290fb223219ae374866a873f02e41cf4933806207442bd84f891f324cc0c688f8a77702d40b281a09d87139c76153b98372094c0f253b79d0600c404680489dcf02dc77340c9805e03229dac02f01ed4ece05a81a0a7631c241b287a1801200343d050b39fde09b485953afa75e2ebc0c188fea75f06340c089388547010402182a2a727393473953398c4218e2837c2e10ee241ba911c3c905c24e4a7dac75f0f550dfe1bf86049ba3160c99c832b04be488a263c74d0f4e3ed426345078a16141c6e849b98ada15cc4dc4e4f8be6393c3b353ad82c60472329c3310056194a9d5c1bb03d13cb605c81751e594ea61f5833506c54e9e0af80fea73f4e7c3765121892a44829d2c5730eb94e8e7268134a7430b8c9cd539f8dba4e6a9cec0ed20894e6e14282d4a7330a2c14f5397821e1e229cac4a11c8d3efe7df8604a017402c302539384be0c9a9c8c57b21f213fa9c7c54904d215d4911535986aa4182891c257037f06fc10444b5834e12d48914067804a019a979c07725e545be2be916e9f9315e47e4406b814601aa9a8c49326a14b9624c92e496f315ec9ac43db8c322de217ac04105e904fe16e813e87b30f6c31983d8a2f745ec75e4fe18bca3f829c6c27704ea02729c5c1811ca94e260728ebca70f38ec97d538581da3af29c1c5a106254e06739937f9c9a3af29bec28526f703948264e558852039c2208e551ce54ade95b92f0a6f315b42b98c0ea6ef08d4119827504114dd62558766a6e70b94913537180b601841ef536f80ba0184247536d82020afa9b5d30f262d4da62ef8fd2a6cf17442e980da85830b043465365815a01f29b1c4e906a213e29b0c50109f613a41af535f85ca29ba9aec5dd0b9e0af2807c499201d14a629485e09ecf0b740cd8f66a6b717fc29a4431885a10c417f535989d6073427d41c1838208228bbc08d22ed4d5e0b182fea6ab052c0a380cb1f214d4e14782fea01f403c7168020a64b4c945dc529d82ce050273ec60125391cf639e8e7c843707f410d535189763e529a7c28526814d36106830a96f3187c30d8b78a697187430f8b6aa6930d44217844aa68f07ec79e51878bfa461a9a2c63102954d0e1729254a6630184998533d8c424cf29a0c2e505a94cfe1718a6aa67b4c3c84152e582364b92102c24b0409420e21990828e2f1c5c246533b83fa0b4a20fc08b083d4ce6170876ca66f36bc65d82171ae54cd601f84f8a667199c052c02901493dce00d8f72a6630ce4010532f8bc6457a996c9c103ae307a995c25504114c6e98d89f888f31b743be847905a945962f39164a65309640f35319a6322952993c5f31f994c965bd82e3164d4bc6172830c9c5b126421d811b1c5a49e42474e2d89324bc424583b3023638b2991c11909154c262ff930f0bc14bde97b93088aef15dc1105321838e45d20fbc1c703ed4c7e0e38eb8a63b2e741728b5e9ea302347a8531b94fa07f4568531998ae07f45bd53178c02461a987c28d261d0f5601c83d4a62b0a9c2f05313889e1782988c43325e14c3e1478020a61b096c0f34e058bd63812985c63d0c8617c45ba82e517614c2659b82ef15d94c1e20784cea60b103c1c15303a0e6180421b828f0bc14c0603b90529f0f179c7c352ff85ca0b4a97ec26d12d94bee01e80f6a5f32cb41778ae6a5ef0b9c1728ae08207040c7ea52f5974e12ac5d647a98dae1ea28d7c49d235d033e06680cf0bc14bce2518f5ea5e312642444341886a0d020deceb905ca06f2977d0411d894bb613690b4a5d70b947f752e988224b82973c5730c454b9621d848aa5c70b944b052e18ae63f9296fc57320712ef620b84131779406e136901a9c87160c72152dd8b062faa96dc5fd0a614b66046808b06054b5e2ff8530a5ab186430d8c2ea5a70b9c18552d1858e185a94bd2970f294b3e1738e5d1fdd4b362538662a23b138c2b144ed8bfa1784276911c869b0d3422552cb8b9211fa3d1c5eb0f4541562c185628e571cac20c458b8bba162a3b7d0550edd47a6173858323d146ce14191b2a593043c0a252c78b7a11fa962c4131ef14b0e07491998caa396c3989198a58309ac93452bf8e361bb487e483b9076132272fd1151cbe476a95ec18d22094aee1358dfd20ef41dc18552b9816a052a95bc86505254ad627185f50b024ace0eb850e878f0e9c1e352b188263f92957c411078d4ab61419030a55703a48124e059cb2381431f50778cba1bc220fc099083d40ee2f6903b20ed4aa62a4826d22654a9e2a48978a54b17948f352a384da28428a5c5e322954a86135826913354a7e13485a8a53b10d42f0529b8b06488a94cc26b20354a5e728847ea52b0d142078e6522151cf639e873122154a4e20b8bbaa52309b44aa528fa0e613e2946c5831f954a2e13585a8a5130d5c27e528785064a160748e5aa50703a414b528184d2)) (q (ReplayFast.packedGroup 6 0x321c9d38e2f27510ace00d8241046e090c0f68c5901aa0adc1598c97224639a2121cead0a06100c64e84091942101c64d8241046e030400d8083041232441218c97060a3c6c14c8793190d3ab612082370032006c041809d284a079a294c5230a5109066478241192208dc74dc01b041139a61218c90995b16641d18ca2872b101c041825120663b9a1b4c5030a12328c1d18e68848f097405b8efa82eb0e8405f805082cb094475a414d81720142042c657211d020e0428c9f01060fa4650816508a2326a041c1750106021464f824502ca326c74d8c8f029a022c1c88f351d92323484e8c928107021464f82451d36323c02a8083191205ac0b68c87000e325a122c0a9283d05d6281816519360e440b28c9b0132022c656837282cb05940b9417186ee3cfa0b2c085193e0f9c0ba8c8702d6322402a814d1d36323c0218165191602a40b88c97048a19c43828099012e0dd41b48f3b0a06164465241dd86ea0e8c1cc8ca31d5a32620bac085193e002c64580a907ce3a6c6478043029a022c0ee8c9702da322402a8175048e19c43828369071b0dd402842479d36323c04c8247048232947838c9082eb3a6c647808b02e907760428c9f0016322c1f380a91d36323c0458245000e05d62848edd194502160428f4f192502160ba8ca30016322c74d8c8f029a07cc11d80a702e60dd41c6839519363264284832f27623c040424175874205ce0458050810b021474d8c8f0a120fc40ee8ca102e605d4643829b192d50ae053941f8016322a74dc08b1dba507c74d54298552325aa0fcca302a6324c1cf81de9d37022c04b8e9a9e4f09ec64947478e8e1c1a37dc455193514160048c9106d6140c7ff437d853207920a9c0b70092002c6458153002e008c019839f1932328c64f837d0016322c05b80510722326c1f3832f0a0a1c0c38386fb0e8e0d241dd8d2324f20edc65084771e4d386e1cf8c9e8d530e346568e1a86cf1ab4385836683bf169464f400b9dbe328c1cf941f193d001e0ae80410536001433886510d4e002c0ef4005800a001c35446598a060dd41b78c9b008a1962a13c237049a093c6478c97035a0a6c0ef867d1bf1054e0a88153190e0acc64b54258a36508e651941d811e022c046808901723b9ca0e8c9ea62f096462c801b01ae508c2f093170bfa07b2a11c01b04b2148c15481eca7f70e2c64f53c387260142887c3930a3e21cc1b94ee7816e0272336c153047a19b2754c11d19113a5e02b82430ce114161b285050a0614246528c8f1d2e4c32715c5a519450f9611580a9008a0f9402c910f1926387c9fd867102a605540a78c971942322402e859d194a3d747154e1f846e08e411d823f1922323c9e18ca484570ddc0dccc9900660dd402741a58b3a324a0a1c1b9036208ac64f83e7008a082c6518e1f191602a477382db046618b4319814b02860c5c64a41438372324402b81a50036325c1948143048604743378ea919113b9e0dc81b11dce08aa796c3f11e5a3282a10c59d193d38c60098e30a83f387ca0ec5a51925387e64a941d04a2387aa0ec5991949050e0a9815d02b2322c6438c89055a050aa0dc2ad19290aa61548c94a8330cd41988c9b19320e2473f50e980ae43a2a0bce250b36328aa0ac1f303de328c646859d1c4a327a796c3eb07ce327464f80611e59504e24282fea823142c19783f306d549567e3939a8a23145c2884387870e446a66cd25510ca4892006c00d19b14c9697b9324a81f2e7447e80ed151d27c64f888a701d2227a4f8c0e501ce27c2991c499264550367ee8d1c9a47503469183c1193d50361e283bd1939502e00b83729d533aa40ff40f9806a03e2a04c92101d22302a03c0e901ce231aa02c2e505ce2b72446d405031a060c4465405933a060444b540381ae0472a00cb1316c20b8c5cf53db901e442a9b8c0b71cfd471e17293da9a83061c7394cdb8856471a657c413099d32ae0768e5a901715e49b848058852039c22047b990161ee44028813074e018402d805d195e336c6a0812f1955336e030805b00ba32bc66d53ff81ca459a9b8c49f06b24dc2838c28520611c5e83891148123188404a809100c2017438b4ced80b6017c31686310465004600880890099084e109820f19d94ff62be8e129f9f15d47e752b7850a4ada9fdc705275140562bc901506a64dc29fcc43309213ede2bc8fb6a71f160c9c753bf8af213e27b8c49f06b243e47e44f2f8c3615bc38d4f1d84663c7411a4eff803a10e47b893bf09110eb616f80770afa046c08c8021075a3bfc83a43ad8afa09d49c683ad09123cbc1ee53f78c422d9a8b6c57b06ba45b203dc0b100f54fd627581cd1f914fce30d856d20c54fc614480e105254fbe172939f25e14fb678b8530a7d717bc33091daa7d3069c9f3c23b03b54f9649280e911894f8e0748acca7c317cc30c82ef1ced4ace2fa92b283ef3b440fb53df8dfe1b1a9eec1fb23394f6e30f8e149ea70b7c7a9504f81ba413a88fd11f09114f6630e8654a7af15ec27d53d5882216ba9b5d36b00414e660eb9398850f0a1c14943198c260c629e9c26d12a54f462628190a79f08e479953658c42125431c4eb189564342016c02d26c936ce177828b05a532a62f79036825b1024758400d9b6604b46544003842e003400181cb83961a929e6c5790a014b1e250844a9b67) (ReplayFast.packedGroup 6 0x3040258c8701aa4e9c340870b0cf60014647815f0082090406d86511d2e141206dc0d11912036462c942b19260934157850302b503560028c8f0532012c18284a701a2322406c801b21e607a2002c04b190e001414d81b9192d001606a8c93060a326c06d8ca50a1607740258c8702be0904060815b000a19420dcc0d519260c1464d80db194a142c0ee8083053206e20eec04b190e0304125824f1922325c14d8267274d036e06a8c930096321c0af82410182020c12882b702ea194406d82990536322c64b831b05f505d600d80570411036e06a8c9304a20adc0258c8702be09040608651277a0a6c1238c9681ab012c643815f060a326c0208241002650ac06a8ca501b6056633b870b03ba013a06dc01b01b50356a15804b190e057c1828c9b0482142ca0a80d481b7015c6bb8c9081ab1c243d0836a81a3036c64b80d1192603541828c9b1e5a036c64b80d1192603540418f0d00aa012c643815701a2324ca15824281b7034406d8c9281a3034465280190106094415b8ee701a232940258c8702ae01541828c9b008209041f1840307fa19dc64e8c9f0e160cd4115836281b70354a1580db191e012c6438797060a326c00c808304910356a1580d1194a036c647804b190e055c1828c9b04820304041825d04ae325c648829b05a2056418b811707e20f9c23b8ca1193e134475940d181b6323c0258c8702ae01541828c9b07e6034406a8c9281a303441828c9b01b6323c285804b190e092ca138c9081a30c1464d80db191e142c0258c87010605d4068942b02b6324c14d8c9703730c0c64a40d1860a326c1f980db191e142c0258c8702ae015402082410cea19dc32b870b0372324ca0a80d08373012c64380db191e06e464a829b192e05d4041830283730c141fc8c9a82eb0c1464d83f301b6323c285804b190e055c02a824101820a64328815b860a326c0258c8701820064041809f048a027464f83fb07ee32843c98c9c81b7006c06d815b2856444c649415b821e036c0ad801b03720c5a0adc3051936012c00d83f3194a096c0ad81ec81b7006c06d82590552079206dc0db194607fc122942b193e05d464941ff8a06325c06d8ca30a3607fc1828c9b194a0fe61f983178096321c02a815704870304120865083ff0c1464d8ca507e6012c643815700aa010412080c1003a006c14c8243192650ac0f293b90cde19dc04d8c910d161c2c168811708ee0ee464e833506d5036e08783051936012c00c80830a76036c12d81ff04930f8c1f3824883ff012c182810f0a76036c12d82b7190e055c02a804104823ccc28e81ff1bf1036e9b3858b0a5e176c06d4303862e0c0a182c0130722013a155c04b190e00640418f41017e325c78b829b191d099e33e908e848709340ffc01b06f9076612080c1003619440dcc29903d1056e147917e82b31a4437386b70d1a1a9c0d6829b03fe07641338f388097012c0468ec081ab50ac285909d191a1674a0b8c9e81a3428c84d404b8df6056465280d50032020c025809d013e090c64780d119120154120850b07e6002c645814f0e1242920acc04b0b1d035600c8083009602740ac8c970486323c06a8ca5282a324c64a82ab062e4b6206ac0190486323c02584b9194603540698c590a221642025c159192e090c647804301a2322402a82410032023c1f181b90096056c64d8305194a3cdc204840307f2327a182d4150609056e1218c8f03723a6c64883e3011e010c0688c8900aa090420283ff080e328464e8ca502b611ec33b86ab28321e72182cc951e8a324a025ce9b1922034464480d50096326c20283ff080e32842488c9d1d323292025c305193e090c64781b91d3632441f1804301a2322402a824100963294204840307f3328464e815b04563a4a025c1ad07c6034464482410026426c28586ad21d21c2c0ad804b19420cd42008c9c860b06e474d8c9107c6023c0ac8c970486323c0688c89048200641fc8f3707f6326c6528ca10a16056c87441b982b2325c1218c8f01a2035412282b7193e32941fd83f7092206e46448245193e0fdc64e83fb194211ec1fc8ca50016322c0538c93060a05d42994305991e091464f83f91936142c4e541b9a82a324c7a68c9480970f8c047804b06c905660688c890182006c0dc83050d1e05642048403194232747f982d104110566182868f03720adc0688c890486323c06a80d30032006c62c84590a0614842888c9b194612e410481590482030400e82d121d2045c1f584770772327225cc08303e63b9c64944598b2206e2182c1b9056e034464481590486323c021805501aa034c120801d1e660c14650845907ce117464d445983720344644815900aa09041218c8f00860adc799801901060f8c124c24901390c1662c83e907e2326c29093fb21310ade00c8083013e091404e83fd193d06e60688c890486323c00c8083194a06e404f8245013a327c1fc83fb07ee326c6508c9d08f60ada104c20919210ade7fa8747097106e665280d1191205641218c8f0086015412082b70ce21c1422a8c9b282206e479d42b781a603441fa83f31942116464d4243a836090a159c5250a5a1782124c0b9193d090e00d81e48483090411b801b03ca09041218ca5049250a2121c241046e030400d8ead07fa101c2048403193e326c6508c9d048607b414c822b0566)))) (q (q (q (ReplayFast.packedGroup 6 0xaf615e82bf04b2001a22bc469144110262b992c4880f17947d5440585ce42ca1fdc5ef0c0d0fe620992e087ef17d414f43f38c3e0a2c3be43e58c324b3a1f1c7730eaa4aca1ecca0f08d6281a1a3c029068e19ac03443b18dea4bc21d0ce4f0f4e1ebc36486f507423af21d5c5f30506179c30c871b1cb61b543768fcd0743041c978439ba0823ea21cac58722390e1e2f392c286fb10c40a0437b873a10721b4c0e501d223ca1b3ceb9052e0d9607280e911c50d8e1a993cc866b39c4193c7a7062f1b7439d92cb05a90c1608e812302de1222181c3c50782379a17dd40901ce039455842b787c2125c1dc83d8855f051c01a8144855707f40b242a98ac6407416942a789f213a48e24273a23e4032133cfbb1ce5047e065811e84af4bdc5934255895620ea129c031009d09267ac84fc848f179c70a424589ce154494442438c5e0f82120c2df028908de2f58c390bd62b042f589d10a92182c3c286c908c2307407490e2845f41dc2d4422b81ca396a104c5b9228d07fe00e801701e507b607380e9117d077e0ee891d01ca2ab20eec0e701d222f20edca4b082628ca0ecc38f0a3e21aa0ddc62d0c6a0c9a0d1c41b034506e632482dd1f7906b62fd864720d247b415e83271efa4c4a0d2c53d15950646141937a82eb03b4853844482cb15b4925415f8b0214fc2d3415d8af613fa0adc1b7242905660fe8db282a302cc03c41438afa4c0206dc5dd0b9e0aea06ac2dd065502763179344810705b494e408181523d1a005c46b059d001e0dd81e6800b002c2818151000a001c649400582a2002c28180d5193602046528005194640cc04180db193e0ff470c809d1932096c12b8379065e323c64881f31e023a8206dc0051c55002e0028ca3283a035464d80051946050c6478509010232948198083000e324c2d281f3193e0ff470c809d1932095c1bc8c9106ce3a82003c0d5193602046528005194640cc0058c8b0106001c12880db193e027464e824507ce0dec204833519420d9426287050e4e10647ee8153806601220a1c0d5193602046528005194640cc041825b261a054404e83fd193e050c2d28f2682a30014a1140d5800a328c0408ca5072a324c06a80b903bd03560408ca5072a324c2038005194640cc0058c8b0106027411b825b04ae09746478c91192e07cc0d680d50a06076c35386c504e632342d293fb1e6903560408ca5072a324c0028ca301aa077a07fc04d10e6502a06ac0b90d51020670d8081000b03fc652800519360e4c88d8085802e013a002c0ff194a03546498e1f01a2327c122800b19160014643815100820f9c1d193bd1dc238dc64c8c8d06ee054c3388705010a03041b48c8e82a7015c3ef8c9103de323c28d8ffe81ff035464980d12841035681980ff01aa329207fc0d1193e002c6458083072a036c64d83e51939035676480d1195a327a002c005193e03461d0814c800b002c6458005010603440aa814f1942322422e8c9b07ca504c64e40d181a2002c6458c9d07ca035464d40d181a2324c819808301b632940688c93016e32b402840db8806094477340d581a2324c05b93c281a300140418c5901a2326c64a839300a20414027808f08b60a9c00b851281a3034464c8033073503461f38e1f0016322c1228377065e114c65084c5192a01140058c8b000a020c7458c9706c60c2438387050d4219c40c88055024e3aa2060c3e706ee08ba042c3e700a23a14027808d193200541bb832f03ce140c1b240818b32328a025c105089e115c98a4009866e0e1a003c0bf02c9001600e830519360344644800507c60fc41f583e71942327464f84850762435420d814c800b507c0038175000a328400480d5191e0c1464d804b190e0104120801302a20562003c0d5191e0c1464d804b190e090406d808102a632942858007192e093c12a8c93192250542ce8ea1193e1ab43858ff52822327470b8c988103026c06a8c8f000a32841828c9b0096321c0608081048a50ac64f8c930556094412580ff194a324433f850b0109054e06a8c8f0096321c12080c104ba095c64b8c9102ba0a6c79240db81aa323c0028ca101a232240258c87048203042428c9d00b2036c0a98ca504ba325c0ae8f0e82a7036c0688c89000a32842428c9d08ee035464783051936012c64382410a16001c1d58c970abe095464840db81360014650804b190e030404082452856327c64982ab04a2092c07f8ca5192219e438a815281ab035406d82531922015c120824d192650ac0258c8704b2325c0ae80130cb2013a0a9c0d119120c1464d8477090a1e6464e40db81aa0934649942b0096321c12c8c9702ba094c648805703b103560028ca101a2322406c80d70096321c12080c10036316400480d5194a14a40ba81ed053219440ae9317192d035606a80d11912036400e80130032006c62c81e503ce4c2428a8153034903560028ca10032020c64f83fb01720272004c0190106027c122809d07f6327a002c01b000a323c004825906fa0014647800904b2012c643815f0482030406a865100ae3b6c64840d58036036a004c005191e006c06a80092856324c12680db82b6140c0f34009992e036c1828c9b0182012c64380d5274e1a04385867b000a323c0af80d11912035c02082410036194474b800919220dac12985031fa607b206dc3051936) (ReplayFast.packedGroup 6 0x29dc54490cd15911bee9d78cde8dab061c95b46c588a63d847ca46ad821e3f0a355c61d177a31da354d04d14fd0c16182848e81af035c091437f8a8e0dfa352c41708222fe2351c575251512462f884908d2306340e943af875e3bfa346c2dd245114b62b69054843715c410d44d382d2134a1f5c01b0a590ea61f583a882e30f9c0b8434d893e0d320b5c4951f2d04960b5812488f3187c23c46818c323f8a33fd0d1261519e61bb91108cb30b6c9bb46578bce3dfa326c5e31f11184e2b6921a8b5b17948e8452d802638b2294c62121051456146920489cb02bc7b744458bc6179c55f4437807639aa213c24d1fd9106e24d857908363cc20e9d2f11dc63ea20d2c187220904ce22281a502662b4c5688ac5151a0634294860b0f1e1bd421341a5834a2b4c27285730aea2a9c4fb81d3153a15543408acb0b1225c42c285410c2637720e9c445158a105c0e98acb0a7e2b4c2c28133151a10dc28a85ac886f11145628133151a1de43a98f9e83a718943168133151a204c2a784e706462de48b7834f004210dc98481d289cb477c2228ac5082e450c0998a8d08ca4a9455941a5888a2b140d28aa708260694553857308ca2acc8a185e5088a2b1409991e71519069623581a5153a1114562841714f615e40998a8d031a13944fb8e130c422b4c55e8e2907630ec43ab44e5953a450c2ba8445158a04cc546818d082e15e426792a50ea22acc32e83591bfa0c8c29f8aca834b11ac4618445158a04cc5468187153a105c267874d0e5e119455980e7100a11048a88abd0b7a043c24b8f95094e06921d6c82924150e06272864c84ab161480f413384aa0e04568865907022b442f1914315a63b143c2813320a227da099c38115a219fc09988c305ba09545698ec50f0a1cbc39d878d0ea614b455e843326464c441d784a309163d8c409857d00ee4e341d681cf046914b62f584a3088a2b1425584c90db205dc54e86571dd10e06235852d0c8e04cc461825509460b742228ac5153a11945598381068615e431c83230c422b2c2c48ad3157a17c42c284ab034a320a1c0c445158a105c32384a305ba0e04386838287031cbc8858abd0af24ce212acaa704aa2b445698381094e1a340d2438195a6450c553825515a211145628381157a12ac2358a9d252a11945594381954e09545688445158a15cc09988c326220e942358465153a2acc2f283450eb909562b985e324e904ce569825515a219e4099425584aa1114562852d08d604cc54e874f082e1c3c1c04255888a2b14099874d0ea21d2c32e8e030cf22b44296867b154e0954346c5f10be62b2c2888a6684ab1a542228ac50306095431e8abd094e125c7ca810f026a037407390d3156514b629691de8cf31d3c3c385291d8904ce2228ac50306132426784a70956102c20b8413157a2a74553849708c62acc2358ad10bd619e43c287870d2a1cbc099468b8b0a116a0e9ca67233e1a2c56985f3088a2b142558abd0c4210cc34686ef0dd61e1c36b8e030c7e43642bf8acb0bfa139c2f082811c7a074c96d853b0a9e3b14568468d8a2a0c2a345c97114ce4bb4569425b8bee464484f90db04b63a0a340c57323462a9a33fc4a715a617ac0d24679a34a469c54e91a3159519ce0c38716834b2b4c2228ac50ce62b440d2853b22d62b2c2a886788cf715cc92241a58ce62b44569867b159606948b5467b8ce62b442fe867b0cfb139c84f8f130a5d19ee2228ac506de19e636c8a9c8ce72b4c3398acb216e1eb43a98445158a11ac7378a9c8cef063426446738bf21144273854f213e3c4c8c641c383c2070a0dcc2c503711116222846915a119c60889296888b1114569451d9f8a1812222c529088a129c76290e70f0a29ec1728a8d0bc63a0428e90008caf10a4814847f0b170374964452189ce3f22222c4450c8a2b4456985eb0c922a344b8826d206e1e3c37a8ef314f51116569844508d22b442f585210ad615d42b989f7154e126c53d846708c22a749208ab3234a1e143c5878f0e5e1c4437a858b1186195c546866b83024bc22c5ce130c422af41c190290686037486784d910ad1486569866b08d22b442c58521151919ae234866a8b1711a456884450b1514762b9851d09362a9a1c0c57f0b0a2b2c1c083612321148674085208cdf039c80545218bc619bc4fb857b1c6a126c290915e8cdf15d4997466b8a522b4232cd2412346069232bd1431d0214749e5458ba55225c2289c59706151116289840b15a6162c553849b09be05dc234846715a22a742f591a50f0a1e3c3c386950e5e1bd409988c303362a34213d2f114f504ce2f2914301ce16442209029088a27dc2138abd068615f424583e1021e018c09945918aea19522c5cad3228615cc2088a9d08e64524568453382da0482296c54b12e114a62a489708a4315cc553451d8ad615d471a89f68a2b09b44b8451388c22aca288c54f20d1143e2b6929a8a0b03b422244d181da04d2202ca9b1502296c20289648973160c2c28c5087fb31542c08c568393125c2bc83af069e0f7a070c3fd0845000e0f781a70086085c01380530d4a000c33386a30c9e19cc03581c9051215cc0708e5a8923138c2c3850e88bb2e7c07688fe88b71dbc2d3420180ae08020d0c0bb034111662c28fef1f6a143a07bc541256900f601e84491c7603da14ac2850529)) (q (ReplayFast.packedGroup 6 0x1d745958b391662186437d846b16511d7631b846509921c54219838701da481c30c85c316aa2dcc149818722a61b3c2d6813b021e1d4c1e2906509151c5647688e30c320e1a264c63709911ab6905875d22a516de5c783451705132630f84650d5a16dc45d93cb0dda13222dbc61f0e2a11ac2db93cb0dda19ac5558aa10df62b222dbc61f156e2abc172818725e23a9437686eb0b6216dc36e8e031cc21d749a0471595062a2454286fb08d62a0237dd3cb0e9a17941a2840f1fc2133c09783ce8d5b119414285e70c3e1bec65586ac8df7179c30f86d5122223cc926891e8dab0a1430f92848d8b17949e586ed0e9a1324311869d0d8a2b243358a888d8b18dc0c180e71cea1d7409a44c9918e22fc26488b48d5b1f6c31186f501ca249c479891f09930b9473344bf830e4bc21ffc5e720b10f462f285e715090e7623587ac867b0a1411543018bce03b48cc425781da1f6a113c5e50bce25a2042c58527c1002e042846b001612ec25382df0e2a15cc16d822704ae1ab429d833d06020e745c68b4b1222061c1ff4301971e0c045a7439d8a760cf48eb86fa84af089c042800b0976129c16f82570e2a15cc219863726de0b6c5bc83d1073912f62b68bf2873b1bec2648c0d1cb21e143c686c90ea60e74595938915050f46315863520c240641479072873b0c049058b4e86031b5438583a0844f0b7c31b808504ae180421982db0c5618d41e88353044e13fc2ee86c50601089e04283530c5618dc16f83af001612f43188635044e0e7415b43d185b60b7c12b800b097e02148d18637086618ac31a88b9107640341e884f90d8a17743008301859e0c0241dc601107522e604288738c6e18ac318863506a60d8c11383e090773d84a0182cf05791bee47088f11172246c48c82850df51eb631b86350f4742347708709873e0f8237dc5eb0e1641345a580ed11c11b56538870b1555021600584bb0e2a021423a46ad923213265fa8aa901da1b521ffc1d30743246c8eb8bf6867b2a0c5388aab15520b948734301a0320af2042c085009e18dc16f86c50016095c30084330c5618d400981cf060a3b0c18085dd057a49e430a835b27990c0631a81d99dc213fa005c2570c0210cc31b936f05be18ac31a8f9509123d847ea833d001611ac83d901907423b0a005c00b086618dc244825705be3e547b08fd505b60c040ec82cf05710c06219863709120b7c7ca8f611faa0cf49b7862b0c6a0c0480c90db0743073c9874301886618dc24482df1f2a3d847ea83ff067a180416d863506e61c24167935c857f3ddc9a7429d8c560acc161400b84ae18dc7ca82df02da500c2948f610c020b6c1808259057e10cc2448fd507fe0cf4273800b06e5095e38a82df05b60a7435686fb07420b8c17288db280203b4674825708d203d40cf93af058e337a1d0c2db05be1c5417e86370d8a13240bb83a108d20b2407a87468743132416d82df275e132437d86ad05b60b7c38a829d0c6e063414287a30742129c7ca810f27421b7c72586d70526041c99347a38302234a264c2db05be1c5414e86fb050a1ab42198637061a1bb437986c90dba1d4c149939b021e4d4424584a709921e8c07689390742234a3d1cc2507422c3237dc6ad05b60b7c38a829d05fa1e8c53588b105ca1bec531818711621eb452f46fb9162297c23480f50df51e8e35682db05be1c5414e82e310763e4c3d18181118d20ee35682db05be1c5414e82e305fa03d441d8469118a1bec55a483b85be0b6c0cf82df0e2a03d435682db053a0bf431b86c505c620ea356c2db05be1c5414e82fd0d5a2a4452c88b5150a0bbc4398a8f08d203d40cf8a8901ce060c670487385b61ab452c8a9105be1c5414e87a38be60bbc31b87a31cb2129c3c28f950dba4e5a37dc2c901ce3412356c2db05be1c5414e84330c6e1ab416d82df0e2a0a7414286fb15da2324573846901da2ba40c18873094e42b4264487388d617e416d863705be1b14318907b1053153c96846fb85b60b7c38a829d0df621cc2348bb925ee20a2439c6370df63e5408782df0e2a0b6c14e82fd0d8a067c4398b9f11fe03a49d788c3a6fe1342439c2df05b60bbc07a883b858e1d1a37dc2df0e2a03d416d829d05fa18dc36284bb033e0b1c37d82ef0e8d1bee0cf8b9f01d21bea414c2db0e2a0b7ca078aed050a18dc7ca810f22d24f02356c6ad1192475c57346ad8bde396482587850f06117436e8e0305de1e243568766853b18dc362829d16722b5c2f98b2d14da2374076828326f6411459b86cf08d22cc43d0c1830f411e6666f861519cd0a7617e829d0f3229fc4598a7714e6295c17381870f5b03d40cf80e719c11e6607a819f06ca1e6416486150f59204e3d086ce8f5b0d943ce8ce70f421bcc9c147a18d0e04323cec18d0302239a3ccc19f05fa337c68293af031a501214ec2fd08d20b2414e8a5715b62b84354c36519d10a7614e8a7f1166470453e429d81ea0a0c1b28cd51a0a0a7417386a916f51e5e2b68ecc8f2715b45b743a185c60a2c1d091148ee715b44a1476f8ada04ca3aec4a723a51d4615982be8e8f34146ac81071a651b56554891916a62e4c60286d518251c5638a871788c60d7402747158c6e118c21990810895033e16f862b22da033a387c1c522c11c3609492f08e170b943d1470988be0e3c1c284f88e0f) (ReplayFast.packedGroup 6 0x2e6a0bfd2f9095605fa1f7c5ef1cb21e1436e828b07de1e249bd8a9087df04449bd8a86876323cc7eb88f085430a2c1718f93020e0a8209ac18102690eae2b693ca873b09b4779436784da227219ec30d1dc63b1219acabf1ce6231217ad407124e039455b41b78ae606da178c5830ada407a175c5dd230507762b68e5a8353044407688c283132de4947417f82220cd20b9cba915222e7c22e81788227501c0bc40a380160b7c105846908c245940b981dd014605fc089892f071624940bc88ea822717ac72c87850d920d9c08986a911c5044e2f58e590f1e1bd43c286dd0d920a141728ebd057e074c3858ef305a6381407481df02260624258823f03521f0c23c91dd0ab608020bfc619118a22cc2f590631cb20b943c78e050dea165c77940a383ba05cc23484610016028c0c082eb05e229f40bf8a7485e3060472a81d3157d0bae55a81d314e5028e0c080e5256e0bc436582e905d60cf45af882316ae17ac72c92391df21e143c1878d0b920a2434a873b1c061a1c09d810901460bd432890d107de11f219ec0e503024adc6748b6923c640a2178c0e503020cf4178830d16d21bb414ac72f205107760b9846108d2002c0ee8295073a03b46748b7b271631121cec0e516c230741b2cebd03024e4a19ec18101ca0bc45af938118350bc618686ed0dde1b243c38f9a852b2adc53f938b1581077616f88c708d20b7c230800b03ba249a12bc547228d07762618257125e239411b81dd2095095e12b86a911d5095e0bc91f1071505e6853902882e71184234800b05be0b6c0b9825708c22a440bc91d7173d05e62348bb882e70b6c16f8173041605e45438a85151e05fe07387ce82f305cc30c9165067a2e9c5ce838b166e20fc0888429100a39547d5872d0e6e05e40bf8e510db61a74368848308fe4e6c7c6829507da0bc41e187a4867b05cc2f580e5209605ee6748b2c82e723d447988fd236222d2005c2df05b6002c1ce833d08c205cc0bd825791fe23f446e88b5050a0da491c417b88c205ec30c91650caa392c8a5870682f7095c9ff8a9082e70cf42309351021e130c16f800b08ee05cc1d5817b01ce03948a58ab682f705ec1b280e9057e249a1d5c173067a0e74230916500160eaa0bdc8c711661edc3da8fa905ca1c2c0e9878f1c0a0fd40bd81890dea021c11f8ef2875711848b3914b14fe2adc30f8fa085fb3af40c093a282e70b7c1ce8637067a118423393511ec212ec16d800b0866095c17e86011faa41ec167817287174f9407380e5156905ce7b0875102e6500a17ec0f505fa0b2497b8f610e8e38c49d6433d87560b6c16f800b073a0e2c300914b06790eae16d82df00160e741c58601067a17a41d5905716e50eae16d82df075623fc1d88a9087570b6c16f800b073a0e2c300833d07560eb41d884c911d90ec61c5860105b60b7c005839d0bd20cf482b819115c50eb699f8a7e8757178c17e83ad118e0eac54843ad87622ce41d68aee8763178c17e83ab11da236c1d6c61f23990eae8ea82c918e50cf619e8945189e2b545dc8b7b164e061c2f383fe867b0cf45638937175a1b2c58e433da5ee186417e83ad07620eac47e833d166d0eae30c91d507550ec646291d5151d0eb61648c70875723ac1d588d887170e7416d82df00160eb41c5825707624ffc47686d5124d0ec653f8ab70c3e1b121c5c3ad0c6e10cc1c5848b094e40341ce82db05be002c1d885e3275e131c9ff8ac90d5a29fa263d3af0bc60e9449c88c711da23fc30f924d1236250c90f8ebd22f6412c36686cf0b761d843a985610b3a13321ffc61f05c63a921d8c4a70f590eb631b84330716122c1ce82db05be002c1d887910c3218dc219848b094e0e7416d82df00160ffc17284c70b62179c7308ac7075a2312263c6190c8216fc2638ac7045624da3c8c619094e2eb447e8a8f0bce1c6c3a68e748e0f20ec59b44c78e361d3433b43b1876217ac2f186190c6e10cc1c5848b094e002c38d84c7265d0ec61d885eb05b60b7c47b8b3126fa2a221d8c5e30c3218dc219838b0916129c16d800b07621e4472e87068f230ec431b84330716122c25382df00161f6c17287908fb7178c30c88b3030e41621d8c00b23b90e2e1c583b10016452a1c5c3b105be002c1c587db14fd0e2e1d885e305be0e2c25382db0016187c4398baf275e4162439c00b0762178c16f861f0e361d341c584a710e62b2490588c690e7187c1d885e305be0e2c25382db00164ebc82c93ff12710ec616f838b094e0e7416d800b07621eb64a28c4f15aa2ee45bd81870bce1ab630f905887630b7c1c584a7021e0e7416d800b0c320ffc1d88a8f050a1eb21d8c6ad158e2314905818707611ab617286190bce1ab21ffcb71166e23ac53e818707fd20eea078ebd151d095e4a28ad516f630c430f82568fb74ffc47647ad8c32179c3ca86db0f5a23f49a788ea8f5b1864115475d93ca09b45dc47518c561d4238acf110f110e3e17193c0871710cc31b848905be3d8422f91cb08660b7c7b0845f0f5a0e3c1c588728d5b3c449cd44c985ca0b8c46d439d88d20b7c1ce846500160b6c26486ad14da22cc53f8a7314ee18649e581870dda0c4c13689608d5b0b6c16f800b073a132423287150eba2d842f382df0c6e119400586190f361d4c311869d05b62cb45ac83650d591d7623284c90e2a))) (q (q (ReplayFast.packedGroup 6 0x22cc458846b05c6063445b830d0de61d4c8de41a985b60b7c05180a1030a040c0d488eb11b20b8c956818d1cce2494379875308c646f448641a98c620b6c2fe8828830b239c45f893708ca048e838891e8207237445a88fd050a22d481880e388ca23ca062c5ef21d5028607180c502463af4368878f2462038c09180c500160b7c0508103030a06a42318ebd0d921bb473382e5121d06a675e86c90dda1b3c34d84bf1a82063e2318bd6830b038c062812302063af4367869b0142002c16f818f1a8206120c7c0c501c60b7c674812303523af4368878f0f8a240c46781151242063c44941a99d7a1b443c78e00830b33a475e86c90dda247425f8c1c82f7104c2d7410380160b6c16f80a101c6048c062817b08c623bc0818b8082f733a475e86c70db63944142861f1cb62e544798111035502860718123050a0314051800b05be0b6c105817b17062e8447b883708c604445cb8429030a2ba475e81a90d8e1b3c72886db0d361cd47ba847f05aa04e422183ed02c20bb40508f68830b0b6c05181231072038c0628115175617b414282db21d6150c4ce417b81c6048c14280c5001605ec0c28111046e41320c2c0e3018a028c16f890708c633a448f417b81c603140918ebd0d8e1b6c05182df269e06140bd8938830b038c06281231d7a1b1c36d8285071e028c0058bd110c608dc58a90eb022a49620bdc0e3018a048c75e86c70db60a149a786cf0d36394430f80a31cb604e40318bdf08c605ec1e18f75184905ee07180c502463af436386db050a4d3c728800b05be118c1d086370c6a0d4c1538f5f0a760e9491790ea824705ec07180a30246002c5b1861d018a118c5a085470f2605fe2f1919282f7038c0518123018a33a45ac412381c603140bf817b05be33a409188e282f705fc07180c505b605ea0bfc0e3018a0b6c0bf818521c22b5a0c2c2df018a0b6c0bf88dd030a2ccc2f68e590f421e320d7c1830219061630082db05be028c0bf88dd018a180c0cf8183019e0b3c66f40cf89ce033a0bfc00b05be028c07180c502fe23943ce8185209a17ac47641858b7e39643c687531fbe23b20bfc0e3018a048e0c3812306263be4376816f8b7e42ba091d1670b42061c8b3860b0f1a1d4c19940e385b6028c00582df01c629dc5368a750f3a048c3a781848247038c16d8a6d001629d40628731205206bc2318a7281c7038c051800b05b603140918a8915720604739869b0de64bc4564412381c6002c16d80c502062a1c3488ac08207060c30f85e31ce6099c34b869d0f0e1d5c305859f099d038e16f800b117a028c45f88b305b605ba06cc12301b2007408140c581c6002c16f80c5053a077a062c2df01460314071812102fe0b6c5428691156d0a7606282df0146038c090817f05b6039c0b7c8b5075a231a090c1ed155d038e315863705b60b7c00580a30c060374071817f018a0a8a081c60101ae04848d0809902de040c0b6829d06e50a8e0cf84630856112c9a490d306ba0a8c3dc82008547067c2318a6314b6298452e82c9116229640c3840f022234fc6ae841f0241031607180dd00160b7c16d86370c560314151842b0896118c9a4835d057e080407288c8857f03943df420188564c3c84290191eb20bac090809902de0dcc08141ab85b208040d5848085470b6c06282df06d108062ae8b9a835712ac5cf40c581ca03120c7c5ed0a8618120bec187217d053e2a890da822b15440be40c582fe0a1430f85e30146002c16f820b018a04543e5893905ca17ac0e9870b1f523814258839b057e053c3c2878f0dba1c6c23c86f505a606ac2ac8ef30472029c100411585be002c051817f018a0a8c07183ad0fb2236c08a860b1cb214ec2f6893f02fb18ac31a8b7920c2139c981411585be05fc00580a3018a0eb430f85e30f0a1e343c7871b0ea61bd48b882df01460b6c9d740c5850a1f1c3e4892912620b940e9870b1f5212bc15f817d031e1e143c780c5022a1b7437a868f05a64f3c77943b189ce05721d6c4ab0e150e069cf830c8667168c26742a381ba180c05184750c6e10ac770844a854315b48a3417f81460b7c16d80eb02fe118c0d782a101ca239a150c2df05b603ac0bf8463035e0a8c2a382a08547039446f42a18c161e343a9818d01ca133c20b88de835f0b7c0518a77116629bc0c384170a8e10920c2cfdf14fd05fe005817f14ea187416f88b3014629dc16d80eb0bc6061432a91410f0e104c20b91a714e229bc8d18a78830b0b7c3cb417f85be002c0bf80ed11ca18744458549228e15b4474417f85be0b6c07582df11c6028c5ac8187131a152488090be81c70b6c16f80e301d6028c0bf88e7031a46ec476417f85b60b7c07180eb0532028c0728a77030e3e4c8dd83ac82e7138c95940eb91ba039453640e38bde178c00582db0c3e0a2c1508173030a0dd48318e5927e615cc3c287830e5e1b4c0bf82a301c603b40758a8710022a0c214910b23460fcc19983811515061616d80a3054205cc005828b0bde178c72c93f30f0a1e0c3c686dd0e5e1b4c3a982a302fe038c07680eb15122a1c4008a81022210a488586d9082e4f0416c83f3066612a425684cf05da06bc0c2878082ff0b7c16d88fa82e7028c00582db05be0a8430f85ef01ba18dc831857302e610ac1f783b082e70a645cb8b9511e605fc0b943ff8ada) (ReplayFast.packedGroup 6 0xc5e2b685810b4d0bf6145828514c50bb62d682930b8617248c742eb8ae6417216cd10d094618d41f042d58f1e3b12169c35f0af2436a164c18504a50a9e30f85732085048609080c08547160c3d5429d9bfe112a14ace7d26d5099e31085e1042710ec21c80208363139c4994185806201240468ff9073206c40c2851b0a4624ca0c2c18501fe084a0c2d3b70062012404681851ff1084e0188049011a3fe41cc81b10a4a24ca100c95b04d626820d4c5e701da43b20c2c551225104de20183b281ff0e4c887851f003e03fc04681e682433dac7aa4115a34e3e040b241038426001205fc0bf084503ae25c83fc81c70ea478f93a8819f3b440fc40c9838a3ae2051c5730f290286087838080170b7c31b862b0016028c050810301c60454064893711d6033c49280eb031a037495b894481d70634231890d0856112c3ea88eb21a64d241ae891904024c1c46c875705c61bd473340cf822a028416f843d0716028416f81150192040c47580e31d7a1b2437683671de62512064c0a30142002c08a80e3020603245b880e506ca30da064c0a1001604540718103030e032406780eb2186273a067c10301c6048408880a1022a0324816872f0e9a033a090c103019203b407181870142002c08a84d10d2e392c398902901d74e145b440cf830e3f7c5bd40c981c6061c05180a105be045408180cf05b618ac09080eb033e0b3c0728cdf0192204c14940c988560a041418ae10c02032415e412181c6061c050800b022a040c60d8b5f02220b4a08ac0e30206033c05182df05b611940908137030a061c07281a9033e03d408a902d0e6e1a240d7411596b626342358115167906a607282d4830b04dc09082df08ca038c081818506ea0a7408180e3024204dc0c6902d01d2478a0c2c18520620a1423588de830b11ac481413781c6048400580a305be033c232810305b604dc4958895030a11ac4824185923a067c07a818d01d2045209bc12108ca040c005813703da2d5a09bc12101c6002c05182df019e040c16d80ed030e11940cf80f508d604dc0c281ed022a2d9209bc0ed030e2cfc95b8bd68243002c05182df019e1194071810305b604845b189c9125230549c286c90dda048e0c090be824311940908b6d11ce2d64076819f01ea06044c8846b022a2d02090c1230222039417e40e382060284051800b05be0b6c31b863501c62cc45d088f7175a04442328b9708d64e1407684290d8e1b3c728869b0e6a3dd47c68443074a018c1a183df0b6d038e071800b05b60b7c59788f501d707b408140e385b6028406780eb01c62e745d8861d0206179c2318b890a7e105c090901f0b022ed2090c56d1769038e16d82df014203ac07180a30016040c2328b2d022204840728183033e03d466b846b01b1048616d82df0142033c07580e308ca2cb40888b9902062b9c2fa812127361b7c36b93991331048607582db08ca4be45cf40e381c623f2075c2db05be040c83880eb20521cdc344902d0e6e1b440748ebd035e2372081c0a300160b7c16d810308ca04845428a87116a2a2453681831ca9048616f810308ca028c00582db026e04844b5896112d2223472a4121824229dc0c3846b035229ba090c26d03020c4c376869503020484235826682432ae40908e7284cf06040d48267152d04de16f888705be028c45f818d1166033c460826d06261bac70192eb118d04562a287988207028c00582df01420b6c31b862b0c6a040c53e88c5157e04445478ac7030e04543a684cb0816105c2098a9f1552118c55a8429026e018c7d3411594fa231455f8111151e2b1c0c386950dba1cec19a838f1fd603741518ab48207028c050800b157e0a5456340cf8142028c0058115019e2b1c55f8103052b12ac56a4103814204540678a7d0206002c55f811105b62a3c0518ac7030e0a5418b8878852b29f454782e515a9033e05180a105be002c08a810305b60a5459b8ba70222033ca078b9d054e3eb47f542a7a5ea2ee2067c2db0142045414a8b370206002c5d3811101462eb42fe8bb9054e15cc5c980cf21a50a9e16d8b370c3e179c7c3879b0f2a1d048588fb30abe2ed214ac0a30142045408182c9054e2dc414a8ae123de2dea14ac00b022a02841538b690206028c5b88187052a0b243158b7b05b21b3c3a98fde85b310ac149828120310a9e16480a301420b7c005811502060b6c153818705b24adc62242d982060b6c16f800b0146028408a82c9054e0b569bf8d40854f0a9c61b42958592028c050800b022a040c16a8b7116d22d7c0c382950dda0c4c136899485ab3af436386cf0d921b6c34d86ed05aa044461b84bf18890b569a79153189d0b4e9f78c308593039408142bf9d7a1b3c34d81831ce50a9e75e81110d8e1b3c36d869b269e4ebc739426795322a540c38e5483db060c07288131d7906164c792b713a1040e00582df02060284497811588d618d4089c2531d85040e05080a305be18d408188bf126e3b0c1918465038a0d0c48f81ed22a9040e16f80a1030a040c23587d50229040e16d82df0142040c089890d05be06340d4889c82270b7c31a82db0142040c133811308ca0a7644981ab1205044e089874d0e5e442c1a18322822719dc255811311d9099e462846b116e221c0d5c18d035309b420b9104830b0b6c16f80a30142040c0c281a9118a)) (q (ReplayFast.packedGroup 6 0x4f323e1c56d265d1eae9978b128f3b186c2b683fa83271f0c0c98aeb15be0ff44c2860b0f1e1bd41ce8b2486bf4e74099419383261f0c1af83fd0bde18143c186d30f0a1b24099904711361f2c17387aa86bf064c1fe85ef0c0a1e1436487c30f3a23ea0c9c7c9100a0ff42f786050f1e1bd43c186d30f0a1b7436487c30266476c1fe835f0f9648540c9435f92b20d7c4c947c98f8604cc40283fd0bde18143c786f50f0a1b243e191b30f92270c13692d3185d1f261fe85ef0c0a1e1436487c8900b0ff42f786050f0a1b243e1899f100a285c90a8132900b1f0c1fe85ef0c0a1e2c38887850d9204cc8d9904523b62e6c06e81c509424e447b8834306aa2e443e38b868fb7178c3ecc56d24ed1f5630d85e30ca91f3e27b90ce8f9717bc8ed865b03de495a05dc33501760f7a34bc5510d2d1f268ed9045038a0374250871727211f1e20883828f8b4f2c4b447c387fa0a8630d82a08f7f0144846908125711ee630d83fa8f6b03c40778f588f5b433c99881428f57411c4a147a58ada19523d0c417062d19463288ac88f3b411c09947998bce3cba38ac0a90e29150e2b685428f2f0e847db44d38aa249b225ec55109790ebe24b83ae885f02f426943eb803a0faa1d0c4e907410d36217834c8f2708d477882328f23179c80046718c3e19c23c0c61b202d06b616281ac896b010c25a47518c8a4b42396c5e3242d096e2a7825a82bf15b40af41918bde0642336c0a70cd902060aa80808e2b05549e8465380b2194a2a1c543265d09ce30f904283270b8c50640fb8af213ea04cc2730766026407d81928cdf170430d92d50cde250a385c3db228d1b161358ef28d5b160c3b887a7244616a229ec64b26c910de0cd849d1ece032c9e243ef86860fba1fec53d0a921ab40c28983030a1ab431f84370a9214ec29e86c508c625f41fe895e8e0f47c409946ad886e14f42a486c50d59046604581188d8b15b44ed91a313711ab62a486911fa11aa64a9826b13311a8e0c184ce8d2f0dbc5bc84e724e612f2348c61f0c36264a33ec5db0d223d62331c429205518fe30c861b164912f62fe906c886f12f421b452381da409225ec5230a8e14ec27393d7038a12f492145238a8e137c1d68fd10a8e148a2bec57d1e8517a627382ba8a5317ac31f43fd8cae07141fe834324dd148e0c292a689bf15b42ba8a24897b061486592a6889340cc29d844901de0922244c61f0c3628321eac2df1fcd0e861a793be83cf3ffc0f3436d8ae612f215dc359277d0a5629484eb201d097624e86491c8d084e1098488849b15b42b98c0883c3186430d8c52830b0614230854903c210dc233818483c30614233825303c10916838898a83c340cc29d90db24de189c126824506964c3c27385ff206614ec1b7829503c2427a126c603049a0b3c29d90db0af215ac93785ff030a490c9c382bb09ce4f5c9378f6703360f541b6424d8a7649bc86d862709ce40cc126824506964c3c12e829486db436c319862d0a46137a126d2430ad6093215dc54727fe223a12ec5ff03c20e841b6825d057509362a391dd136106160c2843708c6152412685490cfa0d0c0c285e90c3615b4331467d8a9214ec280856b030a17a430d867c831315ec0c4424d830a17a430d81c50ada09322f4c53d13b50936831914b0bd1079e0f3824d0459198e8a586628cfb452c83185ed13bd10de2a39126830b10dc27385ff206614ec1b7909f03c20614839867d230906160c284fc886f10dc34b853b09ce4f5c0e790330af64d8c21586a28a47114433e443789ce17fc81985231ee639e434b842b086e00fc351ce81261110de819853b09f2189c31984368a47139c819853b09f649bc313869706a2336c14685228d2f180c23a452389ce0d7429141e383c6163a070cf5d01c11a4607792c68cef27c42b88ed88cc7418c2de85ed200e30aa328ca7705ca2a22326cf5909f117a632685bf0bda1b441488ace8b6f060447c45ada61e42122d0c4ab17a5167e1298ee10a01165e2b783a723b1157624986388ab7004c03e4401a6d2001a0c9d121080209ca08cc19305ba126408c82af855e01f49e2455983260ca2139c42d092a09ca292c621085a1782291cdff2611147e2f584ab1c7d10de21b844a89a33ae44328ef2899b15cc9ec44cb83c24d6a264c6191ced0db62ff853126b60db42c74435886a13b21e1c3c31775131e12f8fbe88ff097c23f44bb88262efa257c5830cf511fe170847e864f0bbc9ba84ab02220c9a256c6630d8d12a603b84a3028d120e1778e030db61d9c25393c1021e4482240c1110e2911fe324819b01a90fbe25183ee88fb2df42098b8288f311e41dec47d077e0ef465e447d9b960f1465f4479998237541e08dcc84fb09f40a4445d85fe4f120b2c1fd0b02059480986a28887215c8f0833487bf0b7c1ef41dd8506077221cc181062510960c080e52191107e18581fb04be41d2201c3ad228d0ff680385bd20c50fce2be91be87df0b7c03b92f302920e9490e43ed85c23f3a1efc57d00ee08ca1e1c41317910eb630d861917d10ea61ae908b089509f69ab814a817702ec13e43a183c24b5a1cdd02323690e4e1a190c4871f192416e8ea68703075c2a0911686cf12547ed43658af63d4a1afc2e3269a37ea062c28301890cd616f80770afa08d2199c2df0af646ba188d1030621) (ReplayFast.packedGroup 6 0x90408787b90f1240e49f9857318211ee61ed903927e61eae2b98b50864b0b7c1928e8f0469149e3e385ef207e1f1c518848923990e4e0cd864905ba180c1658526867f15b430d9038862f03b483f919b0c0905fe1fe9146812f025c1fe8393062e0cfc31f855d03260ff43dc817f12be297409983fd02fe1eac4f3938f14d51eae16d857b124a298421483a70f5640ec53247ab8af6139c0a7815d0f56296a0bfc0ed02fd1ee631f855d07fa178c46b88b1119a22243dc88a10caa181c0e391f48f73064c16d857b124a234421483a70f7240ec46a47b98af6139c0a7815d11961eae1a19267255d0c5e1c9855d012e0ff418b87aa8abb15b44454317862e0ff48eb899e862f0e4c0c983fd11ae2334469856d0826182c40291330f160b6c2bd825f0cba231c18b814f11a90e4e04b83fd0bc617bc302878707260db496a865487270ff42f786050f0a1b243e3939d0faa1f1c1fe85ef0c0a1e14364939d0f0e178c1c9920311350e4e3e383fd0bde18143c286c9273a064c1c986490f0e0a0c2f192250f7222b416d857b0aba4f6449647b987fa1ee21c9c3fd0bde025c1c9836d10c90e4e1fe85ef0c0a1e1436487c7273a0e4c3eac56d0ae6245a1c9c7c707fa17bc30287850d924e743c5865d0ebe0a0c1c988911226245c91280f7114a24542bd814f120246dc2c1891a87271f1c1fe85ef0c0a1e14364939d07264fcc44d43938f8e0ff42f786050f0a1cbc1c983fd0bde18143c286c9273a1e1c3ea84e71292057420188ab068a29623eac7d5126a24ec209922112851f1e099856d07fa17bc8a18606867f2c042b987aa854310442634097867e0d5404b857b116d05ee2b9817a83230a84099409787fa118419f8355100a17bc30287850f8e277c31a862d1292064c30181910596025c1d18d6e9293154493748059462178c3058785129220145338a030f3227f2402c9e7100a04ca4a4c949100a26124efc33f06aa22de1d185008323097c2f786050f1619743c28a311156295c53385af0826064445248ab8bc622ac5338a490f3228ba455caa51e5e04ca3e3c6c90bde28c42f189df208a181c06e861d0c3627da388c0b704690cfe455857b0c0646e41a1846107fa182c3c587110f8e0cfc5828a7115e10cfe3e383fd0c161e2c38888ab0af6180c8dc8343067e22dc53c8a71144129e653c856d178129e61fe860b0f161c44301857b23720d0c538c417070522de2f787c708c24fcc60147c787fa22ac2bd819305b611843e388b70ae6100c305878b0cba103c463825f0b5d22de57b8411116d2966305878b0e224c123e3c573067e1f1c510c3ad23991f1e30188ab0af646e41fe860b0f161c441a187c6867f064c45582db08c20cfc52e8a6314b6103c2bd83fd116f15cc52c433f87fa17bc302878b0e221184455857b0c0646e41a18a21116e0cfc1c14a2194420ff42f786050f1a1d4c92886a2898f131c4634a2188c222ac0c982db154a15ec1fe8a2114da2966899825f118f423411a48ab87fa118451888c714b2107445548c794b2231c2ba8a668cc317bc330921494db10449288a98915722ac20184170c06451c1658c76915711849ff88aa94cf071c32b4a5987fa295e4f7899e944315cc55249f786ce2732463c3fd08c2231a4efd14313bd231e30182cb120e231a4efc94721fe259a463c41d228e100c4638c7693b715ec11a499fa286451a04cc1ff013126762f1871b265e186c60849938c3e23924c1c6370469158e477836d0ac62c4461392b3138525fe2ab84fc924b19242ae44879e92121c0a14201924a0802384ce850c6e18d4747870892e315046058065149d254644e89bb00ca256a492c26d124924fe2a08c4692672db4493c1eb16dd172e14585ca924b09a450c425981ba00da0f5cca923d603da01bc829006d025e89c81eb04b2025c19549078aea15cc4a8459984da3be21ebc57525310cfe20b8411122505462cc856080f3471401a815100f20f5c047833e920b040c67548ff8bc64cbc30385ed181a2ecc9268c488dff1bfc3ca46ab883a187430f86ab16c5237646e88ff031a24da28fcbef0a3e2fb247fc8dd11f9203e407902891ef019489f48f39a3234f40838d6491df23bc2c1918a91e3188485443b5999e37a41e28de084cf005c00f806104ce0ed2477d173185d23b630c8ea291c7160c61848e1a8024be417282e715b506766fb819c91bb060c0c08bac8abb18842ae468b8be21a2a46dc62f064a4f1246ccb210c0902fe78a80be853734d46e3829b1b2905ae22891cb02d515de0328576886b461c21a80209193348ca068d1a918f105c20889b6833b2f0c2098bdc812f023404b819c88b7160c22d48c38af23d0a460c54f20d5108671980bd084122fe6e98d9b0a123772425c4170306039c86f84ce8a4f0cb4194884b049e149a1f1c3e30cf522e631084991fcd19f67ac85ac853b0d7407883668167202c1ac867c806f3dc44058359093e15e49a491c5006e0a749fa8079011e02cc1dc8e4491670ebc987488b8ae62c1a386d34f0e1a3af243cc1c712fd21ce45680ed1475219696a860690c73dc41ac93f5039e0a721f7d029221603741f7405f80be016c119483f89c6161c959453d801614f241dc6030aad20e68468e21046920de2c182ea90530d641b348058c3647ea3e5c61b0ada181a3e4c57921ae))))) (q (q (q (ReplayFast.packedGroup 6 0x11ac028804f01163ca2396c54f27ad0f7601f80390f25016e02d806107b90c0e1818cc919951c4613684d08e17179c30f856d0b060a8c80087950f4e1b6c321847b269d19f62a593d48cef19242db46618bce43b22d3c0f727be411226ec3c509ba030228dc6610cee26b433e853b0cc226bc281856d13623b142c1929b0f16358473d876d047a197428c851b02c2169c6ad8d5107d202ac9d8467d8cc226bc1fe8d5e8cc3198444784650e222692330c4690e16431c32386610cfa420442b471181ce03d466f470b8a9e1c2a33ec67d132d1c2e4d589b10b0a16246b0467d84f2253c1358d548cef155c8928d5e8cc326a44d1841d0826357231fc09b1e1118e6747871100a1177e84b91968b6f15e470445ad9d1e4ae402841638c6218bc04e814902c64eca01ec03d0b2f0d649e6458b9ee200f22b1c62f2005156e0c2876c8ab30bd42c282fa8a730dc432a452d89e615ec3c9452796f200840e7879680eb15ec00a81cf00ea196228fc55520d104f6300930f027a008228ec57b039e0d748dc44f38af613ac0e684fe89e312ac732902887e7188424b83f2898f3f7c7319028868318041a044598be21162150c359054112262f1860b0f0a1b24397871b247e27bc33b91e489030a3c8c044758a7e05aa224c57513f110fe62b93190862315221bc177260d10c62718780822303b47d68110884f15d43964401885a1002201c3590f91100631091ff03690f4e2ba85410b0a0f4a1f5c57507a7402494f43c38bca179c54a439789e203ba1bec37d258d0dc62ba856d12b10d6e1a7835b261d0d96726813a86ab25040768c2c869b433c0a18343074a1cf217bc2f71d110ae62fd84010571040e0028103042e33f21a0c28f26d90c860ff834c863b18b431a832c85d70b7417c855884ab186412a420f81d6334c6d6820f1b810af62c18132856b01dc16f84a310ae051c06592fa855f3af42c5939a852b0abc24482fe851b476c09941118222404213ec61d132509de30c865484eb186c2cb424d8ae648d2112c61f0901084e2b68dd0841303c42244205860e16da0efc12703bd070e141828512ed07060468eb7065505ae2c282ea827f0174030848c824b0b744784097807a10dc273815d0af6053c9eb800b1071024e16f88b880974cc4109403d8126012c01e8125086e0b7c04b83551e960a8209ec1010579049601e80930096180c3258125086e12842bd82df0aae0e5a092c603007a012c1fe80930c960f0c16f88b90c161e1439792190af6451c12685ed024a0d0c8dc412586da442c9f9857317f900f62308467007904662f58606807b024c1fe8603078615ec8dc857b007a0b7c24e8e3b25f60d9413e403d85be15ec24e8f571172136c8dc803d07a6052a049c09308c6049402583fd01260464301864b0c161e144ce860b0f1619742b58a31049a002c9b2813d1822301c3d08bc4827b15b46018bc11dca2ff208cc12500960ff4305878d0ea615cc201813d275e046447f413d8c3223fa092c4610125046630d93071899024e1fe809306da1dbc12683170bda15cc9f989168097012c231809681df176c3da92c6812f0ff413a40938412451c997866e80fb0d741a8867c80970a34301804b0af609dc73f91b88097180c0e08475051a025c025809301623ff403e80f121ed024e78281190126049421893531d02406430082bc81273c1478a809309420b7446d93c50292065c18d8e8101e203bc09f827b1e2e3d6412882b9087e115429c897e8233128416e8321278a052c07782fe8097024c14e81c306a246e411280931e2a04640e1842d06a20fac14e8f59094205ac1a0897f0bfe46e431693490c42081416e804b052a04f42428329056a117a14ad3c51f2a0c6c21384530571070e14e930f0529012e1f5829d1eb210b431084a106420c749e2843f12fe17fc0e19309009605ac1b88485068112262ad832484eb0f6c13a44758c06070421b847508bb15ec740825c855f066c24e82dd055d070614681c109ce10dc13b8e7f02b909d68a3836d23e21dba0e0c28d0c0610dc2bd82db04ee09d48dc85571ede0704119428d851a0b7421b857b118d0a3621b857b05b63d9411a409981320d9a0e1c28d03850dc621a80210bbe0dc422f443f8c4e0d441ae84f30b5910de1fe83c394621c2a1cbc4fb0baa18e21b2c557237200e49b043258336127421b845c812f025c2ae863f02fd09062b687aa812f0f6c04b85ef07fa26e430341eb84d64f4a04bc0970f8e07ac1fe82411d020d946768717054312840ae87b5272109065188661091240f20f5c5270542057427384e107fa17bc302878b0ebe1e143b182410af6025c16f921903d60db42b188ef03f6467428e41eb87fa17bc30287850bc61f1c141852705420574270877d09ce0904214832517fa07ac5fd42a18686090404b81930a4e15ec1fe85ef1d02097490c82a121b62de42c481e9072e0db4477851d1b0a07bc6d443978bde18143c5875f0f0a1cbc885832517f603dc5fe43258bde4b7a150c3fd0af6025c16f832506da0e5c0a782a117762fdc5f784170a3d0a8626382a107850e5e30183970aad0c961a183fd0c0a1e143b1872f0af6025c16f843f221617141928bfd1802143c9ee852c864b486496f42418f8e0ff404b852709320b7c45c857b03260c941ed85ef0c0a1e1436e90e501ba) (q (ReplayFast.packedGroup 6 0x60c263422b959a31542f3861f04562c7c62883678ada0d9a1b2c0e5208e060c1b243678be60bbc25c8e76868f4f6c9ba40df8be6037a181ce5b0ad623c2115cb750c3e2b342f3822b1d7a392c32a856d18a108ae62a80dd27c630a411584a10856112c1818c47068e30f456685e709560d9c1ac8c0a86cf2dd430f824c868f0c0c62380dd27c630a45ba8acd0bce187c1b38343068e302c1da806308c62f8c2078573079d0ed606e93e3185208ac25082dd0292046c1b3862110ee01f21a3c0dd27c620a46144303a7c61184614422b927a2b345ba828518a2187c2b6822a857f179c30d87810b8e396a156c61923f90aa627f86270bc10a7e2b685731781040e081890484873d649df421b9af236d410b8cc2840b0a14145895e83ff15d494f41f78c4647cc30341d58bee3bb20e7c19f19bd07362f9829f0f521d9a0acc0e5057d04862a0826903ae07dc90a40fb85de0aa2079c2690151037e0ac82ef1ddd035607d8096818315b41fe929a8153071c10d8f2b263d029e37a86d10dca1c3204ecaa11d722d22023cbeb17120b945a34043a6be2a02019c1cf039a0082001ce8f008e14d414c80a9014e3a1401980d101aa0e8c06f8107000632c46658cc5194e0ab42298455196a33346638043047607bc07f815507e20ddc3ef8e868007037c0838033008e14d405480c101aa0e8c0278023002e3b7404780d11d0a0a64097800301e60ab40908d7f1af635f41e2809d0149048610b80670cd21a9c07f8da11b3e19e46ce40ff847607bc87840f3815200cc06080d51dba023c1d1804f002e037c083800300460344742864d0efa34e469d8067078a0272001c3a301fe11541b981d50efa3194281800281bf00cc74780a9018203541d1804f0046005c76e808f01a23a1412f800519e2344c68b8217078a3d5404e8d1501fe0dcc28185ad08aa075204ec3770139035671b8032818300cc1d19080813b19a437e812080673a140548e8f00663784667809d21023a7405c8de90182360410b83910cf23792060ce8f1d0a00cc04e8e9d01720ed46f4908106ea333c6f080a9014e0b246d18043047603041c88de4818300bc014832f07ce1e7c6a380cb276a03cc21e8127068d027674280331bc23a3c6678053015214d4023817711e634641cf82ad025e37a46d180a5008608ec3b68664806700cc05481f503e60e7c2d28d7f05923682019ce850152097c29a804700663a3c0bb80df073e377c6f4818501820eec181809d21023a7404786e901aa07fc1d940d59d1e035416e862f08c6051a04ece8f073e332c054825f006605dc68b8107025e34ec44e809d01aa114c4d0907d031a275a06fce8f1d0a102c0198047015216941da825f02ee030437480df0b3a38144de40df9d1e1c24121832a8183097c747817713761c241218efc81533a3c1cf8e85040a0dd41d1839101be38e41648dbb197236dc6de8db91b1602a41f3850909ba03040c193330e05037e102839107463a14023839f0a6a3a3c06f8d811afe32c46b88d7d1af63aec1e2877d19e243ec15686691ada1c1428480c0840b3a141cf8e8f1d9242046dd8cb91b6e34041e2810721f634c433484550e0a05c46dc40df9d0a011c1cf853500660e8c1c880df1bd2378c6dd81851d76345c0838d3b055a36840f8850924de277206fc39107460dd47428047073e14d474780a901be061410286e9808e00cc16740df82ee37846f28dbd199e0ed4015832f1d76014c68c88f3025e43ec15683470cca368c06f8ff6840b0e8c1b18204848718b4121420581520e441d183751d0a0e7c0198e8f040a37846f28dbd199e0ed41978ebb1552346407480e5068d08161d18e8500663a3c0bb82050c5a18cc31a832b1d76052c3748005071643e427e46e980661ba41e2926f214226ec4b889188dd314d402380331a26193409782ad113a07c46ce42058746081229ac04700660b2a0d8c1f112a1011e747817719760e7c7428dc71b8600a41e280470e8e341487d86690dfa06c40288253016e4cdc29a41b186ea0e446e28121865e0d22023c39f1b8e420401783a30092372405b81208067011c01980b91b8e3a3c0d880b7266e32ec6b98e851b863d541e286690dfa1ba484083a3072237246e2832f22311ba60238e851b8600cc05c8dc71d1e06c405b933702ee32ec3a3853588aa19e46e24033808e3a3c65d81b11ae601440248033005e370c682839f1dba0e446e38dc91b8a0cbc37441b188d6094a090c5a51b5d011e023812100620b241298049011a023c0d885530bee0e2485e41b184a6154c16485f7072214d427781b08243048474280470a7649ba326cd37020e344a090c615024116b663080051a02000c6784121808e140c7478177199e36047658dbd042e04846f283912102115447941219d1e333c1cf8e851bd204846f04003834e000c0f793e6808f1854023846b08e31e2484085ad0c66167a0eaccf7020e34ba0a3c14b028e032c9da404788d20754238864d02ee18543238ec7016e011c19587898c6a167a326c64702ee012404480b7065618d430a8e850c991df667881071a5511c6009846b009d0816742850083ab0b1c102888d1d1e05dc30a839f1d0a11c42a08d19199e37a41da88f300a643ec15686651b46010c0ea876d8102114c6f5447181ea11c4840420591f208140c18baa8e7b) (ReplayFast.packedGroup 6 0x3a3c0c980c9000211e44dd81d71611006e07582011b69006600e8019059200c423580250c02040498782c31d1e38e4167801b26560c548248f72804b11ac1654009811a09449f64001804a3a3c000800902a6363a004c001071a32cc004802907223642014c3c500520cbc1a481690df10106341810c804b0e7c6ca400980a2000600080ad196500060208d97016a354405c8d95098a0fa4004809f00a6029420c87250e461ca433386a1004a1c540348001004e02046b58e391b1209840364025804a33d405a8d51008a022c093812b00d5029605c8d95078a02bc6c74025817236540208d97016a354426283e90012027c012812f014a363c057872b00d102be02280b91b2a023c1dd83bf212a364a022c47701a604146a18045196604ac09b40458082011423b81052242350c0698127015e35440948cf5019a03e2082c0d3024e0114045940281a704dc0568cb3017236540208d9707d20114004809f011613140828d8d01a634b40528d8f020e047c67a40a5878a1cac05241058082365c05c8d95020a1c54184815c820b01046cb81550172365426283e90d3e1d1425b863b1eba366a069c0d30562041208fc3992101010602084511b2101ae08f8d42808b01ac0a18d91008302b46598e851b1e02e46ca80b71b12010402280b91b2a0f9c1e281491b1a002404f812d0982130c0b88418829302d46a880b71b12014c05c8d950cda19942d281491b3104b605c8d95078a0f9c022800908ee04b46a1848501c6364a096c029017236541e280b51aa202dc6c4879f047a04b20b8c7270e0a05c20b4c70102e1050e228806b80d6365c05c8d95098a04da035cd97028636440568cb300d604de05a8d5080d7014c02280b91b2a0fa4004809f011e01ac040872308320eec1df83c5032a364a035c169017236541f48009016e362411c8d8703321c9c39287050cce01ac9d48d9280d702e46ca813700d635ac0d98d76826f0eec1e281370672363a0ccc0090172365404f808f083216941dd83bf1b32364c84481372262145c1334195a476363a0a1c14302bb02dc6c44143817236542ce85a51b36050c6cc40418b3a366a004c0b91b2a00246cc80b70b4a3622004c15d06ea02e46ca808f02d2002428c845508a221ac6968d97016e02b405a83bd196e01046c48cb31aa2052433280810472164c6c341699b3602e46ca80b70b3a36220aec375017236546c883771dc2363a0a4c06b1c6e35aa0a1c08f011a3c8a096c12d1b1904563769342819716246ee40bd829207ec7c240bb85c6028204dc4f316f2155493040958af217ec310832309ce0d6c93d407f8af6167a037c89301ca25a2030c56d0f010176172870a80b70e2c17d81151db101362ea916f0af6016c27c8353211a18ac0269371011a3a54118405b8c5215ec02e806109ee088c02d40618c5617642ea85cd0bae15ec1548353107101762ea916f0c56007c2bd805d046601fc7108ce280bb18a42bd84f700b617548b7806f0091016e71283e0803f02ec00f885705be12a4065805d00c201dc02d80950c4a007c42b82df0952032c02e8077013600cc1a781c925e642448d58ef68137007c42b82df0952032c030833501360cd412582df003e12a404a862500c2121c0df40958c4a007c42b82df0952032c02e85d10ba6173c8b780950f2e0574306835309da155a04dce9105fd025604a801f10ae0b7c25480cb00ba01dc019834f03924bcc8d582fe812b007c42b82df0952032c02e806100ee016e1ef907500663a440e482fe803f025402d801f003a005c26c87ac80b7025416f857b00b63a0426b405b80ee15ec82980950946016c05e809b05be018431f90751d2a136c76a40bd8332065416f857b1eda23c426a92e500663c7204ac061012a192c05dce8127f902560309097017a02ec1d08094817b050c05e8218812b128c80a816900c2425c1dc8f19012902ee0308555232e1f3c05d416980c200cc05d409580c201dc25182df023610ec9728149085e05a406685f9219e06842f084f506690186030809509ee3894867406180c2128c19a82a104560b7c03b82b50a5908ae2bd8e81063d025603080770af62de4115865880c301840448095206a0862115c3a105be149c7138857019612a210cc14325e60d4c21140c981922dd210ac3a70545084616f81bd8bce187c2b980a31d4a188c36d81770971028605080dd1d7a1b1c36486db0dda107c79e40a1894601dc16f8857029205dc05040c998aa2b341158bb105ca084412f82151d7206f435a86d10d92392c0fd810f0dda0324623843d1816137483a8218842b08441158bb109ba085410cc26b149d08561158bb105ca085479e82110db6071412f85e70c3e0cd40518c0a842b0714108825f03f6083452784dd05be15ec116421184562ec4172830b0dea179c1158bb105ca187c18584d10dda071436e8f3d03f6188c10a8a4f04220f7c26e40c984562ec42f3861f1de612fc49e8623019206f410c8a4f05be131c108c573181503262b5822b17623bcc12f81fb0422293c16f84c7045a0324605861f159a179c36886230ade314221ecacd0bce15cc9ec843c89bb08ac5d882e5159a109449e44c7a5e23bcc0bb825f09520cd4087870e85db179417644b98da20aba21ed3511879102e24f8862845708ac5ba43cf8ada17cc2558e42876b))) (q (q (ReplayFast.packedGroup 6 0x15ec5318b791d0a0c8c56181e90b02075c2a0801d8b1236a2004ca8902662b244b6826d01822b1c235801d158604cc544896d04da2b240608ac70a9e17dc2738583026e2a944068a9914da10742a58dbf1bea3a4431f80090b1d05262d89226826f04dc4b6409f8e5e1cec04f4137826e0074561854b23462a6209bcac90266160c2b68a89026e19441174137a5fa2a2200ec01d0a8225b200ec503003a2b1c84387831c062b2409b8a88803b2b24544801d026f4bac08e401d8f4e11940188ac90c3203e200dc01d02922b1c0ae8a89026e27d4099811d0a22298c17e801b1591007609b89f512da04cc5618541023a0aac3b1801c82bb27d44b6813302ba2b0c2a08165023905764b68149158e05742a5846b1531057609989f5026e25b40a48ac70a9e0c1c13c82690c3631b41f54137826e04ca0adc3750b3d05264fa81330ae2452c56441478ede06145648ec5028e1e120a1c11d0c0a1e143b78142828f04740a1c5e3200104de2c18ac8825f179c2ba879a825b043c92a412b89b2177a093c3a10a4d033e13481c7019e489208ec12716e211ac08e4127824e118c08e4127806247c453b411d823a00c45a0812b024e2dc42a38a77062e239c32b85730aea2d3c00f8a0a824f04ac08e8031025a26440938a0b04d207e435786c9250629da093c57b022604bc5988a7705b6191c5b68991025a049c162906916e604dc12f8edf065904de08e803114ee03a45a0812b03f233fc35980f50ef6007c0b58b4e825f2644096812b168209b40fc86b30d621dec378843911ce007c5a785730cf904b65a0854b132104ae53b81c51322071c505908d1d920092094c6151a1504762328b71023a07142018096823b04a453b846516e22d044c8854d023a2db42f686050f0a1b24095829701ba29dc2328b71168226442a6811d16da17b4302878516de00dc3cc8b4e8257007c5a7846516e22d044c8854d023a2db42f686050f1619740b58b72825311945b88b41132204745b68a0b04d215342f686050f161ac40fc411d88ca2dc45a089910a9a182c3c286c914ee11945b88b4113221534305846516e2139c07e81c5023a17fc2f188270f0e0a4414b85c3050203742928b63099a16445a7840b141504762328b71168226442a68add0bde18143c286c902522db4273811d01f904a6232899116e2249c56e412795ba140c093893316e1049e56e8465006203a42d38b6e823f03a41cd90c4823b07148ed8a76821b27e40748a3c82172f0459d8a1b01e62a4a082c3691169040e072893681fb3f2404b40fb84da471a07cc3ab026503be07682ec81b700ec3bb40d3a66a13ea066c5f1244d006e82f85b3003502f615d8359101603ba05cc0e701ca297a05bd08d028d02be2b6858321e902b60eb8000814b10047e4409f88520fba03bc4a305be01dc05e83de808b06140224031955e00c451c89c10bce00b45cb8b590c3e027c13684251c2a247c2b980a117dd027e5ac802d172e0b94612405b8eea1c72016c5e700b600b483485110a3e14ec60f8bc9184a027c5f785730822095204fc05b006228e4016851f00ea013a02dc031147215ec016805b05b60226235808184a618e2036c3231d86096c01f8f0280d70c8c034c38504b5016e58689c1172e09b402d8aaf006228e42bd802d04520a0c0e2830b1d861bbc60f932d0dae0fda02dc2e7184900b661183fd005901162ad8ec50f1e1bd4289402d984215b4016403198422d6455780f3138100be2f3815a805b4cbc61240298ada15d4524401d8ee207fa00dc57103fa0a2c07d40198732006c23582cf00321404319846306c64284016846b012e252406486350c5a13f427585cf0bb6006c9bc801d00923a740099165005205dc93e80eb0c461e5421f86891c0617c431e84a70722117c07e810a80530b2c064814b071600144a8802904f6094407585411a5100a6195932b05f2040c08e858901d63374457401d89d613a404b808d011e02e405b80b504060ecc016814701ea0e2c46481031465006e00c8363012e11ac00e839909fa14044a490a109d64c3488993290376006a012c00b13b50076747801906c6025c23584bd00020324012804902a6005c27e8501214218cc31a8463005e00a40a3801d1ade27844e2895b12e61604074821b1c92040a00ec0c904f209ec78a831b04a20ecc06d927d003900a61c5800519de06c468740258192023404780b9016e16346b7805b13760e248e58478803b459400e80eb004a1504014401d946201aa00cc06d003200c402480891eb20e642318189011a3e0c1218a31059212f4047858d0172389c71c8e8f08d60e442338f91010203ac00e80691be900760ed820f003a104c02240818bda0ff404083fd09f218d4319814b0ab234842858cfa81033214303406d803200c402480891eb20e6427c863308c618d40c48243059212f47138e8f038a11ac06483fd03c2051c244406b8bda418a00cc3990031016e02d800080d3369c2848dee80b7141c45f4045927e275a014cda91bda334c6f981d707822c22012d27d13c2261c4f28367132900762a089ba80330b2400c8341003a12f4018846b1d1e012471c808f01723dcc005857b04620adc0fd83b300620124046808f0b1a38e471382c9017200942b18e8f0722118c9aa80f500520ff402d8d0e8053032407588be804b) (ReplayFast.packedGroup 6 0x3f642f28f108603159440c42f9903e159440042d780aa015c419881f0ae60b0e7c3880084ff09fc02a805900a6015c7ce87190db60b0c415883d1fb22202161c05900a63e7438c87590db615cc02a805705f2159c8b1883084ff015402c80571066214c4268fc10ed61b947ec8820843b0874234821d04fe0b0c230885c84ff21f402c80570ed209fa161c2c30fa60154029869b1f1a2052161c87d05860874324805500b2015c04982bb0b6a219a161c7fb043f21f43f488150ae2014c02b81c705861ae410f42c380b2015c3ac827f9f82220a10ec2c30612087444182c306120874433805500b23ecc255887d00b209fa10ec30f043a0c0402c805505ae3ecc232885e85af1d0c37285650615087610e805500b2015c7ba8e530e7e0d0c3b08303026620642b4832305ad0c3e404846510aa03a4412830d9f8e1592184c2c310de21842328009005a0c0e0748fae85870bb432382c31062186418183090617119441143098ffe01540298fe9043a04943dd43038aea15cc3f783f310410b0e323805500a60c0c10e8125058600243db846b1006039c158830f02710b0e02a805300ae159437086e30e3e1a6c7c687cd108a3e1c2ba82c28607016402b83010aca1b843b0846510b23f0442f430188ca201a17ec7e70dc10be602c805300ae3e747dc8fc085db20542f388830c32016402b8f8b10f90b0e3e083f30f65099e2f391c283cf44f4958413d84ce0022080c463210101f623184a100161efa02fc2970edd00461768463027a15ec005805f0022040403e82fc8023002c2bd82f905da421409e801109d610ac8e486010602111c7f381e706320b0a180c463027a15ec17ec465237104f623182528023118c17c82ed210a13a4275842b23921194008851d02790bb623185d505d90be62ee846305db45b402742cf8c46396c3688285052e26540e38a0e859347c489741f786ae0d2c987836f0aa2139c0fb843485774de400f9210856f4ee489c822c856b01941b242b1882e1a8a156c6cf0ea61a8a155c2ef070102e605c88cf01d222c2154c417097502063df863301010a8630c83d285031864264871b20dd09ee134857684e30bbc50442679d7a0472130c32100f1095e134826d142d09460968269254507ce0f982511a9e07d46a9425183e207bc6ab41f39a9635240f98d4c839b0a0c72f82e7216a07bc0e6424b81d20bb2122ceb90239090e0c2860484731f6c2f58fa48467071c13942318aea00ba115c5e7048e09cc311825f038a1b949a3822c845315b48a4422385b60134461421b84da030210cc2ef24b501be03780e701d2221a00ec6190e361e9c37686550dae0b9c156830d04e20072107c1c501ba3dc404b4203812e165c29084630aad0806817904483ef13bc26541e189ce1cb20edc80b081507262b686ac827f15041f1404b827e012a0dfc56f078d06ee2ba8f8e836715b422d41b181ca48220d0c54f24dd06662ba825682bb097c1fc412d82ba265c09689b105ca262a0aec96502ba05a41d6864705ba11944c589a5050a40c40748303134d04b60b4819912ca057407481a1134e126409684a71362262c75e907f095906861228964825b25947ca812d1315066623289a482d73b24346805082bb06644cb888f034226a40c3816b02d20eb4232819f134a146c30a8965060215ac0ae8500834311a40b4419982d211a444789650332269407689b102d20eb44d483b5134e0c040d083f30ae6268a0d0c575129d05ae4478965038a0eb40cc816b13490666232816882d705ac0d441958ade05c62f181f682d715b44d64169935e0ff44d789b11d8a1e1c2f183ad0f4a26b20aec3430ada242c5e681751689051e2ba8573144e007c5e141438aea28a209bcaff026e14ec0a18af102ba2bf404b8ec50f0a1b240a3415d8ae614ec2f3854f15f211a457b841304a9050e29d89790bce050c465815d0a9e2be42c2816b13f605a4572826d15f615b43ba886882d7179c1d683ea82d3191c16d804d11862bcc076816882bb050c465853b15fa155c76284e70f0a1e1c364872f02ba07143e480fd0686473c579415d9196206c2f383ad052e03740768af3081616444fd414382ba25e209bcaff12f204dc57e82cb0bd6152481b87850d92050c04b8147838a3ae456c41438286007c05e89fb15e6071c8fc414391960394687829701ea07142f4803c826f2bfc4bc83ad026e050c0a3815d119603940b4816513f505a61f9804d05b62bd42be85b715e60ed457b41658bce16440e3918882bb007c4fd8ad901e62bea0a3c97902862bfc16381d515f216142a080ca8287179c1d686470c8a2b9457b818d217e1bb438d856d15f504de578897900fe27ec0e3857304e62b62034c1851d8900761418fcb222a1a0471e83f502aa4272004c133003a00240348511028e2b1a034c01b003a15b430d800905b62b0c2c0896d0a8201a45638647058a2b242c485f118f61c6c3564069958625b42a085ed028500764b6801d158e298c2f7833e803b006c2bd8465026e25b400e832300d201b200ecac30b020574232801b026e026c53181d70a8207a400e415d88ca006c09b809b154a298c2a78555158607a4536841d12da16040eb85891b4d04de23280310bca0024531861b00360fcc55c896d085204dc29d854f1586138c2c085f50b96047209bc01b12da)) (q (ReplayFast.packedGroup 6 0x2f9c00f8bc325ba04521a4c233144d0d0654f8b4717ce0cfc22e8a26867f03cc0b44339a08e42ac158419187fa475c0c8433587fa0642195c0091e7a0472190c5750ada283218fc76f0e350c7609887850e5e061416491470b82465496a4241838a1c6c081c76f1d72090206dc103001100de01b80db04c315e429080fd093e162c1ac82608637178c18d4245848a002218dced302610aae2b98170806712649aa402189d22de42bd803300420f74280421f8262236209bc13714b5079e0f38408807b00f41cb80fc83ff087c09841b38366032c5ce8185173e18642f583ff0c0d032e1ff8a8503fe032c5cc8b2d04e607140f041ff942626640ff8a848197032c2c28b9e83ff08cc59640cb933215041558b9d03fe0f445cf8619173615b4065861506360bf42358b7e863715ec239859e81972e6c2b685030b1226642a082ab173a07fc54283d1173e18640658c7d0aaa2dfc17e833301ea0da468841ff94262cb44cc854103fe0c6c3b842d781560fa416b430186020bca155cb9f0c3208a45cd41b383662e645cf8ae7165a0aac4cc41b38366064c5ce41b3863a2dfc18f8031082e26642a58ae7173e17cc5cd88e103650c7e2a785f70ea10c760c9846b17390c6e364931f150908ce2ba82328633396c2e48406862b2be44848a9b17962f648be8b84861f388c9b88500861b0b7474086768617126c02693c683b3094c0ec430982621e140c285e30e364cbc9a5430392d6086c09941f783ee4182180c6e705ad05c60b885b90b863aba17ed05b00610bb655082ef14dd014e1769106803b014c00e408780a6021a17cc05309690bb6029864e85af014c33a400f80a6003a161c0530d850ade085812c854f303c51981fd16a5078e2ff935b03c614ba08ac5730bce104c08a427fa26e0ada0cac5e70a96105c0ca427b838e09ea0cac2692791063e49691d7183105be30287850d92063c14b825902dd063e30287850d923ae447291d716ad05be1fe86050f0a1b2475c8b670f322d32090c54103fd02ce9509291142901e60598c4500f211ac5eb40b395820ff40598a470aea48648a340b3816615244e840b381663074090801f062e24c2090c097038a300490c8195188502ce0c7807993a202cc622854d0c161e143648079024207148ed8ac0824301e44e880b3188a153430587850d92025c5609215148e007c823893080f327440598c450a9a2c6c0908ac102de025c2bc827f12620c5c60e80fd0b160d6424f84e9002201e213fc0b3188a05bc04b8121187e27442a6860b0f16197400f8a471d5607fa0b7cac113a202cc622854d0c161e14364816e82432b044e880b3188a153430587850d9204840b7c1c51d722daa090c4e713a202cc622854d0c161e141ba809701fa1f2460e834301d2197c0b792528167274405981210a222b0458d828304fe15ec52380cf8a96033a13fc121158202cc2888b1b05060c8c1a1846525563072059c0b313a230fc2a2837502422b0430a8b6b050a033c52381bba12606ea121c417257902ce0598b1b20d204865d4846908ca090c56040b3987e27440ad857b148e04845604073812e01cc05980fc8487307461c818d082e442411ac0e9229d08762ba8187257d06ee74782db1d92094c18e8234827325042c18944822b09cc3c8901f0ee207d42d5409f838a0a9a03bc0dd00ed01a62f2862280cb027c1a6874d1f31016689f86bf1022197493540579552231403289f880ab15c41ca4053822a016402983070326015402b888100d21e1436e82c280b304541fe80590eca1e1c30540598c36045402983070326178c02c80570ada159c2dd8ed30485014e08a813900a617bc2f5881c80a704540298e58827304540298131830a182a029c1bb026208743c2827f02661e1474081150bc6014c17693c70926211c38d40538d2a0154029857305ae1f447c6813901ba21640ed884c85db1e1437b869500aa0164029886d1f3a0b5c0d887d085af007c426427f8c3615b49278114843b1e1410e876300ae01647e086c90ffa20643f59215103908763c286dd0439087e3c285e32009087610e813282631e14098821f0f0a04c4099421f8f0a1b7410ec565105504c636e8131103215944184131822a016402b915700d104560988831026204543eb813105da087410f846f10e1087e098805500a6217c10f86e30d363e3440c421f82620c0210ec131043a3dec34986db0601087610e88428263045402c8057026209fc3e882fd043d09fe02a805900ae09fc7bd86990d261d8436d8fc105873f64415427f843a06ee02a8057103e20f42b682c2826304c40dd421f822a087402a80570f763f643de413180b2015c7e0876b0dca045402a821f1fb204c43dd421f843a0be2098c05900ae3f043b586e50d3a01540298fd90ffe060409841bb85da11a4436413181ca04c208ac115105e087408a8841102a179c0dd87fb00aa015c30f8565061a45d436e86db01ba071437684430146213a0ddc21f022b087423482d704fe01540dd81150fde1fb418193ee837709fc3f9881f00aa015c184411585ae015402b81bb023a3f6436e81150fc906ee0dd86ed258106ee02980570d7606ea184c80122ea071c3ee43038fea06343f942d784fe1ff4418805500ae206499087ea84ff007c23282d704fe015402b884910e2047401885730c32) (ReplayFast.packedGroup 6 0xb94752402d808e11a40238465005900be2558064805b00b4021802f15362f2c5e980e902f22d0a01fc4e703b100b6016802f808e00bc089402d808e00b401f812d058a010c5ec8a9b17962e140c68235218100fe0168043005e011c1d6803f0c8e14440928a9b17962d0c0968909050a08cc6558a230ae6018201fc047005a00bc04983231d86153c27381d5007e18bc048809524c23c0c71d919126b63c4c02540938786010c5ec8a9b17962e140968093121203a40218a9b075a0594511801f177e15cc1c34093808605f437687d917c101861f98bbe805b011c04980610bee00bc09b83231d86153c27380d304b60d0c232844d1e0600b45508009152a0bb41a38a970c420fcc0da402d808e024c030802f1d86153c23284e701a60c8c12d8f03038a0d0c09b812d075a08c408f8a1d07e60eb4023809300c200bc2a78465026e04b411884e701a60c8c12d8f03005a2f1c50e801f167a0564481409381260184023802f1d8607145948a8104e615b45c3409381262a845ef809d121e042c0498aff050601840178047075a419c761410b8ae6050c00f8bc4813b02742b68be8813b179c1d6871b0dda05f40964093826e018409682e7008e00bc1368ebf23d21bb43648ec3038a0a32030c04700c2119402180470c8e2a6c0218be515f22e1417383ad179617947e78a23003a15cc5df801f025a09b418a4061808e010c5ec8af9075a01842328a9b025a2f2c14182311446024c8188bd281270b6c0218a9b008e00bc1d683f311e20aa45df89090ae6099a030c04708ca010c5f28af9170a0b9c5ec83ad179617947e78a23025a09b42028315039a024c2d0404380c2010c023864704a2042c11183c280c3018404e8587008e140c0858589078611bc116410b84a201842f88043025a027416d80470c8e1f642a0875b039203dc13d409d80c204cc2f3812d0a82027414f8bc104aa104c1078bda813b011c0218133013a242c12882db0c8e0184026830b1f46088c5ed8bd5179a12ac076880f216d010e04e8061008607ec4858b8702162d120d8c10f036107ee09680610ada010c2f387d9075a1dc43ad8503225a150424885a9203607bc1398b2880870184021812c813b0274281825100c217c40238589225a04b42a08281058a010c0fd812d0a82140c8968251075a179c80d801f053d07ee04e80470a06094403085f10b1244b4096854105020b1401782df051646bc0fd841d08fa09d46fa861111e10a060968047005e0b7c14591af075a31ec00f829f083a376c80d847d0c8e0a02145c6290f7d09d65c38b81170648cc5be422d883a179c0b48c8083f7007c128409d84a20b7c0308503005e04b413f809d026e07ec1c082e7170d07ee030858703ae140c1d685890ada03dc63386fe813b00bc1288061008e191c092809d02662a5c740939527fa0f0c13a8a92813b04dc2f38047005e191c0928251075a3a049ca93fd013a0a7c943409d80c22f345dd8275178d01865f484e304a2140c01783ad1542179c096912d0a8215b43ec80610c461dc40fd86d10b52097c1368b8b05b608b40e2809c84f70b1409b425184f6094413583070a060eb42c4912d025a15041f5827918dd094613d83071452161409682510a8227b42f38a2509be1f6489d427b85160f0c15b89ed04f62a8215bc2b7008e04b423285030a820cfc2f383ad225a0faa19fc0470c8e00bc1d68a1d01d20cfc22090290b92287c09288a309be32aa19fc0e9008e180c39b86d11d7a0f6215bca8114222e2c2f3827b854204b210cc1d7015a185467d40439502010c85940a984d64dca017c57b005e02a42b58579025a09e4128820f083a2a045378a93154229b463580fa815300bc10c8b870c6a18b431386331fce2844096825101522ca210cc2190c6618d4313802f0c5a3f9c2bc85e70ad60eb431186f5025a094407d90bf02ee0cfc13d82b6867f18d431686270c663f9c503427b8bce15ac31a8633075a1dfc35e81c704f60884330806301ba052c46f410ba5d6029c3d7402f8af604b408583410ad60eb419f8afb005e289219fc10b02650a2e23280468217042c2c18219825a15ec19f410b808e04b41a483410c6a18cc3168627075a04dc7f3857905160cfc085821905de1e9c36e933b13da045422b4349825a0d0431a86330c5a189c2b58fe7075a2b64537802f140d0d062bd8341008e41a429d82c50c6a18b42b583ad025a0754895858918f60fac14085f114450d06096833f97d22a845a480f31451083e234804682d349440044147a7d6083c0624047808e051c1fe85e3075a137c38d8168828f011c2f183ad067e0d0457d81310f0a1c6c14f801f121606440a3434182660ff41d683fb27d6031414f81c501ba007c7b8890b03222f3219fc3fd0bc60eb42b687d902d3181c3c285ef026204da0a3c0111799011e0238a9e803b179c1f2801c808f0d044868147067e2e241d6816905be15ec5a38047045505a65138169068224340a38273168d05a60e38168817b155c05e4341867e2e242f383ad168e2fac05392e717862d1c5f5833f1712029c3d792eb0192011c273812d0e223afc0e286ed1f921b249c28bce867f2a7c5a38341144e0cfc5f3434197ce0d044868a9f0bce0eb42b686230da22d1c9c28bcf17d6160c9f0801115f90d065a3834117ba2a7c1d6812d0692)))) (q (q (q (ReplayFast.packedGroup 6 0x14ec2aa854f005a031c06bc2e5023a06544c740c78aea09ac95d822f082e3c82062c46901570314055800d03260ff4098878b0d62035c00f8097038a031c5d289cd01b309b40fc40c780f215b406b80ab001a007c04b81c5018a064c09887831c061e2c32e87850d920a641fe85eb0a1e48dc1e4926301b23ae4063823d02c220d417986e705ad036605580c506062a1a06bc0d701b202ac062819302621e143648eb90fb62d9a06cc0d7018a02cc055807901823c2c52140d781560314543813313e609ac0608078818f02ac09887850d92003400f8097038a031c4b58eb9131d031e055800d003e031c1818078818f02ac04b81c502621e1436482911d72170c2df92df16990316055807907fa3b143c380c50bc648b413b40c5815601e4006801f012e07141fe80c725de0312063c0ab00f20ff476287831c061e2c32e85eb001a04cc55184af0a1e0f2423f8008818b02ac03c83fd1d8a1e2c32e857b001a007c06380c5001204cc2578aa2818f0b74324819b04ba084c9fb40c5801a007c5a6811d015601e41fe8ec50f161974257800d003e025c0e285eb00fa47e460c40ab818a2ffc2b98b691882273c55f923d088a02ac2bd800d018a2ffc0638ba700f2160c08a8c37093a3a0471a40c781f601e2062cb69001a007c5228c41018a2afa049c411005901061fe82aa801b024c020802d08da01e406b85e30c32031c089800d012e07148f88297036e2fb2006c04101ae024c016800d0836468c1d2892b226a24b2006c0c70226003404980d7008201e4016818123e21b2c58583530af204c40d1878500c61a5409d40c7801a024c26180d7046e22f40c080c6801b003403c80d70c3208a45d240d7808200b40498473157e01e40068ba7125e03940c092b716d1010606c8040818f16644b540418216035c04984c3001a077c0208a87157e060411b8e5900f21e143c681d323761a5434381350212055c06381168083042c04984c300820d0c08f823700f23ea49be87850e5e14145ab411f80820d0c08581df01ae00345d38c1b0302409411a81750a0a0a0c14486830e6e042434e813502ae045e16081168083042c0ef80d7001a047c5d38c1b030208d402041258ada0c6208fc10b03be024c261823701ae14dc0e283750f92025a085c0d7117a24bc06c811319d2247206cc4610125035e234809281a70ff48278f708127003404980d7165e23d40f68a86812701e406b8093117a061c53a9249097e0b943758e0301a6111455f8043067a165429440d3812622f453a80d7097e1bcc3a988bd012b11ac085409381ae034c04a80d701a6239403c827d012624741c3856d1259024e1728011012622a2069c07901b215b40698b6681b3179c30c818700861c6c376817d131d035e004800d023a2e84494807901a70b94212409d87fa051a04ac00d11ea225413688d1125a47a403c4093917a179c00688f50c323f3a006c093001a034c04a81310f0a11143ec4093813a035c00680d300f2186404a81310f0a48b406c809281af035c00680d300f2186404a81310f0e1114185811f1f622a8a08fc00d01a6035c1858097038a01e42f58095030a05ba06bc0d7001a111404a80d302621e143ec8c3481b3003406980790bd602540c2816f038a098404b40d7813a003406980790c3202540c280d7005a105c0578199031e025400680d302621e343a98011056222a206bc00d01a602540988785088a1f64231800d031e034a04ec00d01a601e42f58619012a06143b78606801b0254162846b08d2119407a809d20d2044c62f811f001a036406b85330359047e0168929082e0534094400da11a424c006409d88ca22f4234800908d60274016411381ca03a448e40d381a62da491e80ab125e2afc22280e51d7a1b44973830b17fd034e55f8b69015624bc04a801118364e14367868701da06bc61b40ab815601e2062c0f3139d02ae4e78a450aea111413b8e4b157e4c7c5b44095812a02ac55f8b19088a03145228575139e4854725827700f1031603c8095015603145ff85730af62afc58c8283125e111430c82770efe392c3aa865d01a603b460d89cf0522071462080f701924d6486d802d0a7620da069c095015603145ff85730c322afc9388b18818b0254055892f157e034c062807881a7037407681db1835031630c809501562c6455f81dd188102ae05580c5117a064455640c5815601e41fe85eb0c32181c2b6818e815702ac03c85eb0c320ff406981db06160374303856d0226031458b411380f20ff4762878d0ea622f4004846302170ac401640d3812e0714303857315464fac58140ab87fa01e430c80ab0aea0254222915c815702ac4f991f1146d02ae03c80ab08c600b2055c5eb0c32151c055814724ba2802055c42713e50256234846b005a119403c8095001224a458a803103be46cc14186cd0d9e148c3af873506860d142208bf90b8a15e44e483230a96034c619409580f21194235802d01561864235802d02260254468891d23660a0c074823506324aac367875b0ad60d0c39a844106461714085892a82272254235802d05620ce43a682351615042e2a280d38b0a4aca055c8bd013b212c556409583be06bc34186c9046a41145854093a7963062048c0ab0316133a032c03101d20022030c8e31859012e5bd858316ed011e2c28c428087) (ReplayFast.packedGroup 6 0x3661fe8ec50f1e1bd4060856d026a0c5c3b740c18082030409d8467005a11741fe80d9012e0714762878b0cba086c41b8a8325de2caa06cc097038a0ff409992ef166a3b143c586b101b104ee06080411462456a060c0c10aea452a060c01f02761184020830d001a0ff476287831c06064c0609237142e07fc8668320818304f40c98299001a0ff47628785096612c40a1821b018215b43f889eb04de098c3c88300828717ac0998609147504f61fe8ec50f06380c2f583c904ae196c50b413b88ce15e424987a281f3027c069c463016218042008072815f4e1409940738c06080a01ec073012e1484810803c813f118c07c404180821a444f1856d02fd010606983fd00821f0c23189c28083010404f83fd01a600b420b80af138603e600880b081a73ea43c385e301a626e413b40d39f521e1430c80d323ae03e2069c09f003e3ea43c285e301a5027e1b8914a813b3ae40e2809c808b1dbc8a34041808a010409887850d92027c004889701ca04f204fc461013d034e3ec889a813f027c02081310f0a178c3ec89c2813f47c4348804102621e143b787c4808b027c02081310f0e178c022845d0d2214e2022c045003e26e4348831b0081011634885e3008204c43c386550aea25344ae894b0089027e02081310f0a178c3ec89d4813b034c04b40418326027402083930012255c4c0811d13b2070c177927f0dbe4cec4ea4041813a178c020895f12ea251c4b0820520be04ca020c1c302760104231809e8083025c4838040827700b404d8547038a0a449f586d105aa262204fd1a316420ff403790ea813b064c04f809d05b61a442f1857b0616249404b800d038a04ec4af8975110e259c4b08573044904ee2f181c305221b444dc8622813b027404fc19308ba002408e801f012e027c4db409d8012260444b809d006203b48704041838a01044b389bd112225ec30c809d035226ca09bd3f9001904d644d894311d20e7447d412da2420032092c5e30e364cbc2dc866e81e303c4963411f868a00b2089d22b24fa27e498d88c515524a0447b410996be39b455a40d7a4aa3af408786c7259a122a06ac5e70f29033e5918b7705de315a065cdbf1b06085c66840c58c66260a03bceb91d7a071403b4079879619ec0bd83f5047e01e205bc0e909e102ce30d81248163094c04dc097013602c407e859710160e5a058c0970136007c056c3fd07b6451c164876e815744bc38d409b812e026c290883b0b2d026e04b857907fa180c01691b90686026c05580ad0c36182c1d58784815b00b41fe8603012e15e48dc8343013602ac05687c3138d02b601683fd0c06025c2bc91b90686026c055861b0326178c0568b130ada160c9c782fd061627fa056c02d07fa180c04b857923720d0c04d879d0157064c04b83fd0266483430287850d9202ac58889c3185e485451d830b00623b9420b86d9001a0dfc25383611fe217f4219914481570ff490686050f0a1cbc862409b87fa180c2ab8b2101aa138404d81330c0a1e2c3c1875f0da602ac18b88d71286226c49d92b31cae18ec8d440ab9622270c61388ef2565026e1fe8b210f95024624b800c80f30f2c657809102aa0b0a023c5fb0c2d0036059809b01ae00b4023834500f200344b580b112a9003604d80d7005a011c1a280ab08ca003406284e7016d011e03c80ab08ca035c023802d16162ab451b8283019e26fa03cc0ab08ca026c06b800d05ba011c016807906860d14585857b064626fc13f80ad182d01e6055846501360eec06b8047005a15ec03680cb137e25ac4e590c50e66197423a80788197035c04d83bb0156011c232806d018902b6056861502b5031606b802d01360314207854b07061c4c3bc867b00f2161441b8c3a818b031405584650136035c023802d162a0024018828301d20d1481240b1808e03a49559155050621e204dc0ab08d2035c006809b094615e43d1409b969a187c06b802d17f202ac0898aa3177a10740238b03136a152c0ca8a2d0af6026c03681e917f602b40eb86151b49011e00680ab01ae02cc74082dd0c8e3b5416282eb0162107435581090bce032c28190690a7600b4352807905e2011a058c2dd0c8e3b541c78325066602c2084c00d0156035c0598e8105ba191c76a80cb20d214ec162802d154615cc20880790d1611d4170877903720ca43a984370011032e00680ab01663a04834853b058a191c17582dd1daa153c5fd8abb16ca15cc2f3861f03ce30cc1c781b9064a0ccc17b40b181620a52059c0b302122e8c06b8a87005a02ac0628ba10226032c20b82350ee2057c5d241098212035c273800d016f07648498633016d042605980ab01ae00b44cd854b0a9e2a1c00685e908de10743528ba118fe065450a808185be0202059c0ab021202cc0628009035625aa08bc35106ba4c3a089c4650155042e29f802c818f0b9411540b78c6a02da059c0ab08d2031c05980d7005a003400f810b17f201e430c85e7139209b42a592e88217003403e800d003e01e406b8bbd0c32179c0c68f9f08121d3411a8bec808f162461d80471bb502ce05580b3021311ac01640b394820c1c0598242818f0314063802d01af11ac05540c78aea09ac03c80c70a9618642f386230dea49a44e440c780f218642f383ed018e01e4135861904160c1c13c80d71b79031e03c86190156)) (q (ReplayFast.packedGroup 6 0x382c04c8579075102960fd80fd0082061c06f8185015a0294064805520260482052c29d0c36408424a842d0c42139c80c85150bfe4c241478117040e0744052934904922524104837b033a31a41f54097812e00ba04dc1f70191025e255856d2466025c0cc916502fe10a400f80af0ce2061a04bd2330332118c0168417002206141e7853b0bd2491a02bc5e700ae316a039cc03031a2e4202fc28505060462029c11b001900be02f80970af6014c01784610a79017e0298461012e014c017817d016205d40e9805f031e19cc008817880a7029c0e480a7005e05f40588073041e063c0898299014e15ac0bd802f02fa02c40b9809b1c961cc43aa813303da4fc48a68293052e0a1c1a185c70b7e07140158501076214ec06480eb08b2143485980cd04760cbc0294113814e044c0bd40a7839a00bc0bd85e500be188c0be818f016204cc053813480bf04cc058802f02fa04d4172805e841f0b9409a411382f200bc0be80b105ce01cc04d818f1c960d7a04dc02f02fa1bbc75f809a806f00dc0894109806e0422030c03700c1012e01b804a81b700dc06d4205806e0a9a02bc03700ad04e601b8138840700dc167410d806e04320ffc03711b9032601b80c883f700dc98d41f9806e11220f6c03706a9067601b819c83cf00dc47141df806e1d720eec037071503ae01b80ea83b300dc99241d7806e4c720e9c03722f1073601b927c839300dc90841c3806e1ec20dcc03710a106de01b8816836b00dc3fc41b1806e22120d6c037166d06ae01b8bac835300dc5fa41a3806e2c220cdc0371465066601b8aa8832b00dc5c94193806e30120c8c0371231063e01b8940831700dc5474187806e29f20c2c03714d105fe01b8ab482fb00dc5da417b806e30b20bcc037164505d601b8c4a82e700dc43d4171806e2bb20b7c03713c9058601b8a3c82bf00dc525415b806e28620acc03714a9055e01b8bb8829f00dc6094147806e2dea0a1c037189d04f601b8c30826b00dc5bb4131806e2d4a092c037141d046601b8ae0822300dc5af4103806e20b207ec03715a903e601b8a0481b300dc47e40d7806e23aa06ac0371329034e01b8944819f00dc4dd40bd806e27e205bc03712b502c601b8c56815f00dc46240ad806e25ca055c0371341027601b8986808b00dc4e2402f806e01140178c2c808b118c022402f806e025c04e8c4b015a2ddc017894118ae179413b8e4b015d027601b809d001a00bc4a0804516ee315c2318c2d022204ca022c03716ee04cc14285e7012e315c0558045189602b413b8e4b08c20d5414940ad8616027a022c03701562ddc04e84c3008902ae01b81330bce00b404e809718ae49f422e82bb189645e420b8e9e813f00dc9bc402f806e04cc04e800d012e315c22e8c4b00fa30b405b802f0826303a04ec037012e0b6c62b887f16ee0274616809f128204cc1aa80ab0ad64de449283af092e01d46258433270a41fc36780d70d36033c99e8f5901ea06c424040ab806e027404f813306aa2ddc142927d1cb501de32a87951c961b6c03b409f806e027415d8c2d16ee1b54099409d812e01f401b809712820274625801108c62c8c01683390265027604b84950c424f1a04bc0370266294404b8b76813700dc4f0409784662782039c0370575017e01b8b7724fa179c15d8fcf1d4a03543118a5102ee1b6c36882df045618cc1574045806e312c006802d18ae49f44a08327164604cc0888c2d002229440ca89e0808300dc15e8ad4807b4b940064037813a010401b84e701fa071402283db002217fc09887831c061e1436485e30802091400681251d6215fc2698ee5005900de02080f9001a01140208037007a0714301805f08c602f202fc1310f0a1b243c385e302064f6201bc0450082004402080d300be025c02280d9012e00dc020405fa432011409887850d9201041fe8073038a046404f825900bd025e02280110081011602084630161010604b8041015a02ac30d83fd008a025c02080ad015615ec04d81c507fa15b40b840ab8af6026c0e283fd241a04cc30287850d9205c49f5829716221574076801f11ad026e0a7809a80830ff410f87850082178c3ec870680830ff42f1821f0f0a010496a80aa80830ff404e821f0f1619743af8031012e0104477813d026a007c33d8bf102e62fca09ecb13161e150c588413587fa087c3c5875f0b1223bc04b83fd0082180c07a82cb1a220bec76c82f5107e02e204bc13d02621e1404b81350d92178c3ec8b5d1db23af209ec1310f0a025c09a83fd0bc60c5c09e83db0ee61c6a09ec1310f0a025c09a8ce904723b6209ac3db0bc60c7a04bc335012e0c72092d20f0e35025e1ed81310f0a1b242f1801f0482025a04fc097038a040a04ec09d013e483c02085e3024a1e14364871b0b86186c5299225228504961fe860a813f04d4185819302621e1404f801f07fa049409a830b032604c43c2809f013a007c1fe85e30ee61dbc18b813b8fb230ba09ac3fd012e071409a81310f0a1b241ed8103228d04d623380b081b328d418440c18b060e9c70385c50ac1027606c80c107fa3b143c286c900824cbc190876f263e027439c856d10e5036606c830b012e07141fe8ec50f0a1b24081932e81b30ff42f586190c0e03041fe8ec50f1e1bd43c286dd0d921dbc2b6813501b23b3c04e870d0365) (ReplayFast.packedGroup 6 0x12bc20684150126099413680d50c32028c701858305ca010c97582150c86055406484a7010e1544273803d036a070c0c4404b806e06cc0d686d5031500862bd858305be14ec9eb850121b6138401083430cfe015c042401d803a062c02a81ac803b007402585e7006e186401f86230dea43f40bb86c104d6091c172820b0032075c098805f0686047c06a8203038e0a8406e82210192018c026906080bf00dc30c826b048e0b9403d8619025e1cd42f380370c461b448a680dd04d6091c17290330dea43f40bb871b0ee21b041108063029618d431580d502860a8404d404b830e05fc36286f50c3200dc034403fa2ca00fc01b804b00be002a025c02f22ca00fc01b804b0036056407d815a803700bc079801a809702ac0b780b70b0602a201fc111035a073400f8125009600fc8d18077014e035201fc04b035a17940e683d7007e032203bc5e507ad017e30f8076803b00dc04c805f017a076405080bb003a03e466c809c803b017c0ec80bb0bce007408981588177179c0ad8ffb005d02860ec80990bce00dc050817102ae17cc2648583005d02860ec80bd0132006405d80bf0142068a05fc2df003206f205dc2df006e02ec00e81bd029d02f604c8037035a046400e81468133061c005818b030a459430f82e31f9e02f2042c4a7007901ee0e380d480eb065436e86ed019e3bca02bc3a702a206fa02ac2330155013631a814a807f150406a403b8af6176c03a81890675003603e9279001900de2b6802e806b129c042401188ca004416584632126118c846846502021184869819d083a342c63a8c77006a37640088d5d020e34d47ad845308aa35140a0812d1bae373c06d80e108f602c49d24035820200d42158717089500d671b86330a7611942318037006a46e201bc10108c2434c232805508c606740088121005d00d601f853b006a00ec1a1846508c6040402a861d08c2434c0ce8573006e00242f380bf1fca097c062403788ca118c08080550c3a128423090d3033a107401b800b018a179c0ae40378c3a015c01b403f88ca118c0808055094218cc29d846121a606740c891b90686034c026802e8077119423186332372040431b84a10c5e434c008835d09ca3dbc03d81c0806b1194231810109421184869819d083a004401a4037822e4e9201ac2cd033e07fc6ae401188ca118c027842b06ba03c4231835d007e00ec3e484610022072406e8035005e186c20e819d00ae080c01b403f80220054103846106ba005c21590d3089618cc02a8099007e00bc30d81c90aae03040b940bf817e064a04fc0d701da044200cc4a3013e031c02c861d094245943ca8e510032046c331802e8237031c25091650032016408881b3027a0b9408d40c780b2187425091650c461bd43ca86db094606640988195029e09cc14286370c664bfc77980c7041a066a08dc6410b7a05d200cc49d00b218742508019095600c42f284a3032618cc08e85730f2a1b6c0d582e50c6e00241958247045609cc106815e8033128c0a78573093a128409e80590bca055c251814f0c3a05e40b78019026a046a0bcc13d023e47da0bace11005d05ce017819d083a36ac6f883a70409050e05380930b5d04d620981428243064c0d183cf029d033e0ca826d019d046e29d9158822f0e9c0174113839a055c0ec8fce81d7043c042404d837e1c8402640e388c2038c23481dc81c703747b38467211903860cc80e50321037e6608db1042e35d2066cd35020e3572060c10b014e274c44c896f015a099a05fd07902bd010605e801b8082006a057c00b017a02bc3b780fd0c32188c37a818121f900b61bb802c81630de401640ad882e00b2053c54b0059029623b84a4813311dc1db409788ee0bfa006c48b00190216246800c80fb123c00640758876003202cc4990019015624a800c809b15b4931403383de4fa2005c04d0c42061c07e876f00aa45940058493278e0162005c00b033201540bf9165009a18840c3857b01fa18643b781b7001200cc05786fb005a104c03a81f7019209542a080ac80eb1dbc0c28697010a0322019c055009a002c0cc80fd22ca18643b7800910d21c7c20982df22ca1dbc1268f79094e05dc98883a5274a3e741a18063006614b202ac07d08c20024026818701fa02bc0088463030a00b4241874b05610136006804d01fa025c02a404d82fe45940058199001a061c07e86190ede1afc3cd87610e82013202cc18b01f602b2026c0fd0ede00bc020821501820b44707400b81fa002c185818b003e11843b7861922ca1c6c37680af0cd6061a005c01f015e0024005846303b600b406e82b10e9e1a140d7400b81fa002404b800d008200bc00f804d077618643b781b722ca002c0c58433030e0ebc03a93e120021e540c2875b0ee21d64459933d2032138405680c90ac246dc2a080e321dd002e07e8009012e003402683070c96002c7d1405588c2002200dc1fb005e061c07e805901be061400d80c9014e015202cc1fb005e07e40c3861f22ca05fc056826900b206642bc8e0d07d610c40e2853b21b6032200dc461005e061c056826901fa07ec0fc861f003602640068e8d24660e940cc84630a4239140e280bf01c231bc7064099805e06dc31080a5013102a605482e50b6216fc7fd40a78ec61dc409080ac8133125421684e7203214541478117060a))) (q (q (ReplayFast.packedGroup 6 0x191c16e8ed506da009402182830bce1c743c882730e3e1d8432e874d038a00844e1802b12a6417c4e3402b801600dc0098615003a003432382dd1daa00444d987e1007a00c4183820b07aa4f5c850807900b213841a180568043002c0128011006e004c30a801d001a191c16e8ed506da09cc0e2871d0ebe4b54021823100422fcc51580f703c22fc2010c00b002200dc96a803d0062010c01282310bce004c30a801d001a191c16e8ed506da188c37286d104e607141628115081205dc477802b03c218cc01082ae8087002c0098615003a003432382dd1daa00dc008803d00620b14012897d16022b6c30f81151622160c589403b88d60202006c00b006e004400982c5004a00ec021804d160202e42bc8045012218740b289ff00962c440e2800c809b002c01d8013002200dc30a8025009a0394488857900a7003c2cf404d80160094021803b002200dc02689110af2011431b80910c3a08c404488a6809b004401b803d006200940c18813208d010e0058037002200f40188013058a0094037897d112641143678753012900ee01b8011007a00c40128413008600ec0378893055a4112021c00b006e004401e8031082615cc1dd801301ea0b1401280b9119e060c1338c5d0842318a01dc573004a00ec026861b008649c2026c037002200f4018802514760ad4491403b877615ec015804d001600f400882db0026185400e86471fce02942bd802b01ea00dc0128ed710b6309c01d8052809b00dc008803d0062104c2b980250c36099c49084e30099011600580130c2a007402240538016004c30a801d058a183c28185412756086201bc025006e03a42e185c1204e009201bc02501d200da026c581027d010e005801100260b1401280b9046227c201bc00b00260b1402185750ada00dc501800b0ad6004c30a801d004a08045188091008b1c243fb40378016004c0088615003a15ac8df80250ada15cc022820100b203d404882c516f200ac0f48c09006e26e2022c025008a024481487370da20a5c0e2804b8016004c30a836300fd01160058013058a2c1a021c319004900ae0058013058a0044036800b00260b1403540138016004c021801101ea0114235802c8027002c235804300220bd40718065008a0bec056802b094e004a016cee1073e01440278d071a16023c00b802d06e63422022c8c10015010e022800b0086065c2aa8050808b42ec00540438086003c0dd40438016191c16e8329065a093c720403d88d2002a01bc54104310096005846908d60024056800b004a00dc834873c806f002c2348009004a114c30a8013801611ac0088e8f21023b241299093073e06ec68680df002627c2012c00b08d6424c012801380160b7423586471d1e42040b587bf009e05040b680590026025a012c00b08d6424c012803d006d0106053806e807b002c162861508d200242358e8f1d92094c1cf804f00a2005404681e5007a060c44f8887007f029c065403d802203d40f9806f19c900de005801101ea17e43238617006e034400580cd025100de005803588d6424a012c00b08d63a3c7648253004900be08580a712dd00ae05690b8804327fc1388a3e803b002c235800b0c5641a400586471d92014484981c0803742fc4ea4019801611ac053400f88d6002a006c56d0cc1002e008800b001a0102005c00b001b003c006809f0031003e006803703ba39b2006c0190036008400c800f039a003422e801f01d200c403081150351006601b8109039a0c62007c019005e07342f3800d006e038c38d801d0ee2160c010802b024a09a415083eb0b56032405391a3001d00ae079810c804300dc02286d501a900760ac816f0466051a00dc0e9022100660e685e7006e080a007c11d082604c2006c02f0036003c006861b01b2062c2f280370c461b449c281ac801f00dc00680190036003c2f2800d015d003e2f2802f0c36188c37286d10fb21e9c00e80210b06003a010d385028d003e2f2861b0c461b4407682970efe1d8434e802105ca0ba40818cab01de4fc414382bf0b8e00ac2b083310ca6003c34786b710ea16fc7c68ff311d900862f284c90b7e32aa00ec02f01a6035c09c819105ca4d3c02e82a30c86043c04883a50069006e00d802e803300bc00c801b827a079c0d980370222075c022826d029203ea00cc02f001a179400c801b01ae1f64376812301a9006e0d68019805e00dc00680190bca186c13b80690d7e392c3728761003603649c2818a803700bc3ec87a70b060b941e48613042a190c2df83a5094e4d04087813680331794017861b02ae034c03486d1028e00640ac93850015006630d826b03fa23da006c037007e003409e814f028e00640ac801b02dd00660ef814701fa39b406e8273038a055c16f8019039a01a437a85e50146394435f871f03620c4c0bb814b028a018c038810f1f0e00bc93280530af63d649eb84ff0a760d0c02d855f07990036017804b003a00fc00c800d02fe04440d4816103ae0842006c58322ca012c00e803f003200dc0108199026206e40cd807500ba4d3c172810f001a14ec067822e801b15ec01d800d235a01f2010c5830c3200640518e030db61d6401e802105ca184c26482150c860e942df84a701d64d02010d0330c321afc38f80690da2061c0928021038a4a0a01ec6190d7e19742c1901f0b52) (ReplayFast.packedGroup 5 0xfc005862f0c621efa000c037073e00047478e85007e00f4023801700920e8c76f8edd005a0b64045808f02d20ecc074847906fa4a4c0324049807a3a3c01f803700960122023c00f009d00fe008803d007e003c0238065015a0e7c0004047801e029c07a8d0f000e00b201fc03d01ea00fc037804719bd016e15282b2800b00dc002400d801a041202cc00d00e5015e006917680ab0034354404d801a04aa025c00d02c5002e0ea800a8093431c0054047801a2232022c00d212d010e2fb800a808300340d9403f801a067a01cc00d12c500ce0068a90804f18540054023801a2eda002c00b08d6002c011853b004e001401f8d02804f347c0588e851a390016002825319e5001600581c500860014027801703424262002c1f50086071429d8e1d008214ac01c8cf9000a069c01380328087166c6934041866e387400882d28067042c0194027804e085c0e5403f801611ac006830f0af609e201dc01f06d900ae00682c68027004c44940038056000c01ac00d036606347cf87570dea4bc453940038016010c01d8035000500ee005800d0056000401b861508d601044b18e8f2126094c764803b116a020401f89ea808300ac01b84c305ca06347cf87570dea01044b08ef5010227a2020c00b001a000430a819f19ca01046b34043801600347a88ec68077060c0738ce4806f002c23590808007000c6b1402b807a0022011c1291a49005600988ba800f153c0054001801611ac0058e8f198200546ae8c7921023b8412980511d92342c6e68d75011a36c406680670e7a11542298669053217ec6e78dd7089e1c14353832f07e20dac07f8503000e000200acc79002a00f4006800b21263bac747819f22ee4ecc9dd816302ce011c2a982b8802b002c00680b51d1e3bac3a490931c4e01240a98d0b1a6a35d400a80231b9a030c23983a30722067c8bb93b31bb2373c0f28083065e00046e3829b03e20be2012c0250d2225d44f1856d070d009600889c68043002c0108009006200ac1a1925f003e15e452683231892042c012800d175e179c1eb8581189900ae010802b0062092c004402b8aea15cc526801f180d008600489390022004c0768020804b186c62640218166313200ed0dd217d004e005801308d611a400681b304da00c405681a48027002c00987e312fa089c0378469001a002c23580f50366060400e8031033e02b462e915119ca069410e810f083a18549e98481024d0076005800d08d2073a009c9c70016004c2348030802700340d992010dd6380c94689c2801b002c021800d006e004401292d500262634118803b1411004e0058011006e004c30a801d001a)) (q (ReplayFast.packedGroup 4 0x24002800301d20104032818d000e18642f3800b04da01bc00f84091365002e0088009000a000c074804100ca063400386190bce484c2b6801100763b62004c011000a000c074804100ca063400386190bce44bc00b40078022000c00280e90082179c4e3826d007a0194934813b0dd9000e008803d0012001c0c68033001e02b40a68002800f003c0088007156e00f400480ad0069001e0058013001a04cc2c18015000e00646b48f5d001e014200ac1330b0600f40048589002a003c0174015802235a4007804d015a000a009c02525c600e2006c5e50066009453f826d0c3e1dbc909400b8022001401e80090016005403780e7001a09b401080268017003c2384005801e00f40058009015a0534002400b8022002c020802b0ad6014a005c011007a002c01882350dda00ac059801b030200a42b98935003e0162005c011003a18642f3818d0812008c93490bf00160154009801f1365008e0c686f30ea6133c010c00f0159002e1c3823500150076011803d004a00840c6801c8043004400780208047004402080b3004500ae18c85c10b86409a013c18d06223e7a000c0270001001e003802a802f010400b92128057000401e802b008a015c273804303c6163c22685311d02016a00bc1eb0081002e3a692690b463e7a000c00f0002) (ReplayFast.packedGroup 0 0x803d0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27402 : (runProg 6 (evenMask 217) (s27402,get4 s27402 0) p27402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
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
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 30] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h56 h64 h68 h76 h84 h90 h93 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s27402 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4263 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1046,Z5214,Z1046,Z1046⟩,⟨(R u71 Z2018 71),(R Z5731 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u7 Z304 7),(R (R Z4719 u117 117) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,(R Z5340 u90 90),Z1235,Z1235⟩,⟨(R Z2319 u46 46),Z6685,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3430⟩,⟨⟨(R u107 Z535 107),Z4991,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5454,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R u114 Z2612 114) u122 122),Z7119,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3642⟩,⟨⟨(R u12 Z770 12),(R Z5095 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1843 u4 4) u44 44),Z5590,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R u56 Z2826 56),Z7537,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3854⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4379 u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1102 u30 30),Z5251,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2080 u120 120),(R Z5770 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 Z336 7),Z4922,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1364 u28 28),(R (R Z5362 u90 90) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2393 126),Z6898,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3472⟩,⟨⟨(R Z649 u93 93),Z5016,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1649,(R Z5502 u127 127),Z1649,Z1649⟩,⟨Z2651,Z7156,Z2651,Z2651⟩,Z3677⟩,⟨⟨(R Z809 u76 76),(R Z5125 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u68 Z1863 68),Z5625,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u56 Z2891 56),Z7600,(R u56 Z2891 56),(R u56 Z2891 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4463,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),Z5285,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5833 u117 117),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,(R Z3234 u64 64)⟩,⟨⟨Z387,(R Z4947 u90 90),Z387,Z387⟩,⟨Z1392,(R (R Z5396 u90 90) u127 127),Z1392,Z1392⟩,⟨(R Z2451 u127 127),(R Z6996 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3534⟩,⟨⟨Z699,(R Z5052 u117 117),Z699,Z699⟩,⟨Z1706,(R Z5525 u93 93),Z1706,Z1706⟩,⟨(R u56 Z2673 56),Z7301,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3739⟩,⟨⟨(R u65 Z856 65),(R Z5150 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,(R Z5659 u117 117),Z1931,Z1931⟩,⟨(R u57 Z2943 57),Z7732,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4079⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4623,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1184,(R Z5319 u90 90),Z1184,Z1184⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6135,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3339⟩,⟨⟨Z446,(R Z4968 u93 93),Z446,Z446⟩,⟨Z1553,(R Z5429 u93 93),Z1553,Z1553⟩,⟨Z2507,Z7073,Z2507,Z2507⟩,Z3594⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R (R Z5550 u93 93) u127 127),Z1765,Z1765⟩,⟨Z2740,(R Z7452 u28 28),Z2740,Z2740⟩,Z3801⟩,⟨⟨Z958,(R (R Z5188 u84 84) u117 117),Z958,Z958⟩,⟨Z1976,(R Z5698 u117 117),Z1976,Z1976⟩,⟨(R (R u121 Z2964 121) u122 122),Z7774,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4149 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4283 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5225 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),(R Z5743 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 Z318 71),(R Z4906 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1245 57),(R Z5345 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2342,Z6885,Z2342,Z2342⟩,Z3439⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z4997,(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1614,Z5462,Z1614,Z1614⟩,⟨Z2623,(R Z7130 u28 28),Z2623,Z2623⟩,Z3649⟩,⟨⟨(R u12 Z775 12),(R (R Z5101 u84 84) u127 127),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u68 Z1848 68),Z5596,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7578 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4403 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1121,(R Z5257 u127 127),Z1121,Z1121⟩,⟨(R u57 Z2089 57),Z5781,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z343 7),Z4929,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1372,(R Z5371 u90 90),Z1372,Z1372⟩,⟨Z2403,(R Z6922 u28 28),Z2403,Z2403⟩,Z3503⟩,⟨⟨Z653,Z5029,Z653,Z653⟩,⟨Z1655,(R Z5509 u93 93),Z1655,Z1655⟩,⟨Z2657,Z7172,Z2657,Z2657⟩,Z3692⟩,⟨⟨(R u1 Z817 1),(R Z5131 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,(R Z5631 u127 127),Z1893,Z1893⟩,⟨(R (R u56 Z2900 56) u64 64),Z7632,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z3883⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z4527,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R Z5294 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2177 108),(R Z5846 u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z415 65),Z4953,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5402 u90 90) u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7003,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3564⟩,⟨⟨Z703,(R Z5058 u84 84),Z703,Z703⟩,⟨(R Z1735 u50 50),(R (R Z5531 u93 93) u127 127),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u56 Z2684 56),Z7398,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3756⟩,⟨⟨Z885,(R Z5165 u84 84),Z885,Z885⟩,⟨(R Z1946 u46 46),Z5665,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2947 57),(R Z7739 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4091⟩⟩,⟨⟨⟨Z269,(R Z4647 u127 127),Z269,Z269⟩,⟨(R u56 Z1195 56),(R Z5325 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6473,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3375⟩,⟨⟨(R u12 Z456 12),(R (R Z4975 u93 93) u117 117),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1562,Z5436,Z1562,Z1562⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7081,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3613⟩,⟨⟨(R u71 Z740 71),(R (R Z5078 u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1790 u43 43),(R Z5564 u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2745,Z7488,Z2745,Z2745⟩,Z3808⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5194 u90 90) u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1986 7),(R (R Z5704 u117 117) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,Z7789,Z3018,Z3018⟩,(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4299 u90 90) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1080,Z5235,Z1080,Z1080⟩,⟨(R u56 Z2042 56),(R (R Z5749 u117 117) u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3115⟩,⟨⟨(R u71 Z324 71),(R Z4910 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5351 u90 90) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2347,Z6889,Z2347,Z2347⟩,Z3447⟩,⟨⟨Z609,Z5002,Z609,Z609⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5469 u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2640,(R Z7136 u28 28),Z2640,Z2640⟩,Z3656⟩,⟨⟨Z782,(R (R Z5108 u84 84) u93 93),Z782,Z782⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z5604 u117 117),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7590 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4419 u93 93) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1126,(R Z5264 u117 117),Z1126,Z1126⟩,⟨(R u121 Z2119 121),(R Z5788 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z363 71),(R Z4937 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1379,(R Z5377 u90 90),Z1379,Z1379⟩,⟨Z2415,Z6950,Z2415,Z2415⟩,Z3512⟩,⟨⟨(R Z673 u30 30),(R Z5035 u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u1 Z1666 1),(R Z5514 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,Z7239,Z2661,Z2661⟩,Z3710⟩,⟨⟨(R u65 Z840 65),(R (R Z5137 u84 84) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1919,Z5645,Z1919,Z1919⟩,⟨(R u57 Z2933 57),(R Z7692 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3966⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z4548,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R u71 Z1165 71),(R Z5308 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5864 u117 117),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3322⟩,⟨⟨(R u65 Z424 65),Z4958,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R (R Z5413 u90 90) u117 117),Z1461,Z1461⟩,⟨(R u108 Z2485 108),Z7029,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3570⟩,⟨⟨(R u7 Z710 7),(R Z5062 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u114 Z1746 114),(R (R Z5538 u93 93) u117 117),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u114 Z2695 114),(R Z7413 u28 28),(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3761⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5171 u84 84) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1951,Z5680,Z1951,Z1951⟩,⟨(R u121 Z2956 121),(R Z7752 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨Z290,(R Z4671 u127 127),Z290,Z290⟩,⟨(R u56 Z1202 56),(R (R Z5329 u90 90) u93 93),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u108 Z2282 108),(R Z6533 u28 28),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3385⟩,⟨⟨Z484,Z4980,Z484,Z484⟩,⟨Z1568,Z5443,Z1568,Z1568⟩,⟨(R u114 Z2589 114),Z7086,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3617⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1805 107),(R Z5570 u93 93),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u62 Z2781 62),Z7513,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3827⟩,⟨⟨Z974,(R Z5198 u90 90),Z974,Z974⟩,⟨(R u7 Z1995 7),Z5712,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),Z7835,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4201⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4311 u90 90) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1089,Z5245,Z1089,Z1089⟩,⟨Z2052,(R Z5764 u117 117),Z2052,Z2052⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z331 71),(R Z4916 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,(R Z5356 u90 90),Z1341,Z1341⟩,⟨(R u126 Z2384 126),Z6893,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3455⟩,⟨⟨Z629,Z5010,Z629,Z629⟩,⟨Z1639,Z5486,Z1639,Z1639⟩,⟨Z2645,Z7143,Z2645,Z2645⟩,Z3671⟩,⟨⟨Z799,(R Z5117 u84 84),Z799,Z799⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5612,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R u56 Z2884 56),(R Z7595 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4444,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),Z5270,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R Z5822 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4941 u90 90),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1388,(R Z5390 u90 90),Z1388,Z1388⟩,⟨(R Z2427 u43 43),Z6983,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3527⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5041 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R (R Z5520 u93 93) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z7258,Z2665,Z2665⟩,Z3733⟩,⟨⟨(R u65 Z849 65),(R (R Z5144 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1923 u117 117),(R Z5652 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2938 57),Z7698,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4575 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5314 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2226 107),Z6032,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3328⟩,⟨⟨(R u65 Z431 65),Z4964,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),(R Z5419 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u108 Z2498 108),(R Z7058 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3579⟩,⟨⟨(R u7 Z719 7),(R (R Z5069 u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 Z1755 114),(R Z5544 u93 93),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2720,(R Z7444 u28 28),Z2720,Z2720⟩,Z3784⟩,⟨⟨Z938,(R (R Z5177 u84 84) u127 127),Z938,Z938⟩,⟨Z1972,Z5688,Z1972,Z1972⟩,⟨(R u121 Z2960 121),(R Z7761 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨Z294,(R Z4707 u127 127),Z294,Z294⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5335 u90 90) u93 93),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2308,(R Z6552 u28 28),Z2308,Z2308⟩,Z3424⟩,⟨⟨(R Z491 u90 90),Z4986,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1585,Z5449,Z1585,Z1585⟩,⟨(R (R u114 Z2607 114) u122 122),Z7102,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3632⟩,⟨⟨(R u12 Z759 12),(R Z5090 u84 84),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1821,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1821,Z1821⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z7530 u28 28),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,Z3831⟩,⟨⟨(R (R Z996 u4 4) u28 28),(R Z5206 u90 90),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R u71 Z2010 71),Z5725,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 (R u107 Z3047 107) 121),Z4245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4267 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1072 u117 117),(R Z5218 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2019 71),(R Z5734 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3071⟩,⟨⟨(R u7 Z309 7),(R Z4731 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1239 57),(R Z5341 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2320 u46 46),Z6708,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3433⟩,⟨⟨(R u107 Z538 107),Z4992,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1604 u127 127),Z5456,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2613,Z7123,Z2613,Z2613⟩,Z3644⟩,⟨⟨(R u12 Z771 12),(R Z5097 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1844 u4 4) u44 44),Z5591,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u56 Z2827 56),Z7559,(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z3858⟩⟩,⟨⟨⟨Z35,(R Z4383 u93 93),Z35,Z35⟩,⟨Z1108,Z5253,Z1108,Z1108⟩,⟨(R Z2081 u120 120),Z5772,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R u7 Z337 7),Z4925,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1365 u28 28),(R Z5365 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2394 126),Z6899,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3489⟩,⟨⟨(R Z650 u93 93),(R Z5017 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1650,(R Z5504 u117 117),Z1650,Z1650⟩,⟨Z2652,Z7158,Z2652,Z2652⟩,Z3689⟩,⟨⟨(R Z810 u76 76),(R Z5127 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u108 (R u68 Z1864 68) 108),Z5627,(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,⟨(R u56 Z2894 56),Z7603,(R u56 Z2894 56),(R u56 Z2894 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4467 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5288 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2161 u46 46),(R (R Z5834 u117 117) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z389 1),(R (R Z4948 u90 90) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,(R Z5398 u90 90),Z1393,Z1393⟩,⟨Z2454,(R Z7000 u28 28),Z2454,Z2454⟩,Z3545⟩,⟨⟨Z700,(R (R Z5053 u117 117) u127 127),Z700,Z700⟩,⟨Z1712,(R Z5527 u93 93),Z1712,Z1712⟩,⟨Z2675,(R Z7322 u28 28),Z2675,Z2675⟩,Z3741⟩,⟨⟨Z859,(R (R Z5153 u84 84) u117 117),Z859,Z859⟩,⟨Z1934,Z5661,Z1934,Z1934⟩,⟨(R u57 Z2944 57),(R Z7733 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4081⟩⟩,⟨⟨⟨Z247,Z4624,Z247,Z247⟩,⟨(R u56 Z1189 56),(R Z5320 u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6151,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3341⟩,⟨⟨Z447,(R Z4969 u93 93),Z447,Z447⟩,⟨Z1554,(R (R Z5430 u93 93) u127 127),Z1554,Z1554⟩,⟨(R u57 Z2518 57),Z7076,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3595⟩,⟨⟨(R u71 Z733 71),(R (R Z5075 u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1787 u43 43),(R Z5559 u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2741,Z7456,Z2741,Z2741⟩,Z3803⟩,⟨⟨Z961,(R (R (R Z5189 u84 84) u117 117) u127 127),Z961,Z961⟩,⟨Z1977,Z5700,Z1977,Z1977⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7777,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4152 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4284 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,(R Z5228 u93 93),Z1076,Z1076⟩,⟨Z2030,Z5745,Z2030,Z2030⟩,(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 Z320 71),(R (R Z4907 u84 84) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R Z5347 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2344,Z6886,Z2344,Z2344⟩,Z3443⟩,⟨⟨(R (R (R u12 (R Z571 u4 4) 12) u28 28) u44 44),(R Z4998 u117 117),(R (R (R u12 (R Z571 u4 4) 12) u28 28) u44 44),(R (R (R u12 (R Z571 u4 4) 12) u28 28) u44 44)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5465,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R Z7132 u28 28),Z2632,Z2632⟩,Z3651⟩,⟨⟨(R u12 Z776 12),(R (R Z5103 u84 84) u93 93),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u108 Z1849 108),(R Z5597 u127 127),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7579,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4407 u93 93) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1123,Z5258,Z1123,Z1123⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5782 u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z344 7),Z4930,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1373,(R (R Z5372 u90 90) u127 127),Z1373,Z1373⟩,⟨Z2404,Z6926,Z2404,Z2404⟩,Z3505⟩,⟨⟨Z654,Z5031,Z654,Z654⟩,⟨Z1656,(R Z5510 u93 93),Z1656,Z1656⟩,⟨Z2658,Z7206,Z2658,Z2658⟩,Z3696⟩,⟨⟨(R u1 Z821 1),(R Z5133 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1897,Z5633,Z1897,Z1897⟩,⟨(R (R u56 Z2902 56) u64 64),Z7680,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,Z3884⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z4535,(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R u71 Z1158 71),Z5296,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2187 u122 122),(R Z5848 u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u65 Z418 65),Z4954,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5408 u90 90) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7004,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3566⟩,⟨⟨Z704,(R (R Z5059 u84 84) u93 93),Z704,Z704⟩,⟨(R u114 Z1741 114),(R Z5532 u93 93),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u56 Z2685 56),Z7400,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3758⟩,⟨⟨(R Z887 u50 50),(R Z5167 u84 84),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1948 u46 46),Z5667,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2948 57),(R Z7742 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4093⟩⟩,⟨⟨⟨Z270,Z4655,Z270,Z270⟩,⟨(R u56 Z1197 56),(R (R Z5326 u90 90) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6513,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3380⟩,⟨⟨Z458,(R Z4977 u93 93),Z458,Z458⟩,⟨Z1563,(R Z5439 u117 117),Z1563,Z1563⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7083,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3614⟩,⟨⟨(R u71 Z742 71),(R (R Z5080 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1791 u43 43),(R (R Z5565 u93 93) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2772,(R Z7491 u28 28),Z2772,Z2772⟩,Z3809⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5195 u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1990 7),(R Z5707 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),Z7794,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4187 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4300 u90 90) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,Z5237,Z1082,Z1082⟩,⟨(R u56 Z2044 56),(R Z5752 u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u108 Z3116 108)⟩,⟨⟨(R u71 Z325 71),(R Z4911 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5352 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2377 126),Z6890,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3451⟩,⟨⟨Z615,Z5005,Z615,Z615⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5472 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2642,Z7137,Z2642,Z2642⟩,Z3658⟩,⟨⟨Z787,(R (R (R Z5111 u84 84) u93 93) u117 117),Z787,Z787⟩,⟨(R u68 Z1854 68),Z5606,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7591 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4427,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1127,Z5266,Z1127,Z1127⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5818,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z364 71),(R (R Z4938 u90 90) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1384,(R (R Z5378 u90 90) u117 117),Z1384,Z1384⟩,⟨Z2417,(R Z6961 u28 28),Z2417,Z2417⟩,Z3515⟩,⟨⟨(R Z674 u46 46),Z5037,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u1 Z1669 1),(R Z5516 u93 93),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2662,(R Z7248 u28 28),Z2662,Z2662⟩,Z3712⟩,⟨⟨(R u65 Z843 65),(R Z5138 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1920 u117 117),(R Z5646 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2935 57),(R Z7695 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4551 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5309 u117 117) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R (R Z5865 u117 117) u127 127),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3323⟩,⟨⟨(R u65 Z427 65),Z4959,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1469 u30 30),(R (R (R Z5414 u90 90) u117 117) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2489,Z7036,Z2489,Z2489⟩,Z3572⟩,⟨⟨(R u7 Z713 7),(R Z5063 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u114 Z1750 114),(R Z5540 u93 93),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2700,Z7421,Z2700,Z2700⟩,Z3762⟩,⟨⟨Z917,(R Z5173 u84 84),Z917,Z917⟩,⟨Z1957,Z5682,Z1957,Z1957⟩,⟨(R u121 Z2957 121),(R Z7753 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4115⟩⟩,⟨⟨⟨Z291,(R Z4695 u117 117),Z291,Z291⟩,⟨Z1203,(R (R Z5330 u90 90) u93 93),Z1203,Z1203⟩,⟨(R u108 Z2285 108),(R Z6535 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3386⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4981,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1574,Z5444,Z1574,Z1574⟩,⟨(R u114 Z2592 114),Z7090,(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3618⟩,⟨⟨(R u71 Z749 71),(R (R Z5086 u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1814 u67 67),(R (R Z5571 u93 93) u127 127),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7522 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3828⟩,⟨⟨Z977,(R Z5200 u90 90),Z977,Z977⟩,⟨(R u7 Z1996 7),(R Z5713 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),Z7842,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4324,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1098 u30 30),Z5247,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2067,Z5766,Z2067,Z2067⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z332 71),(R (R Z4917 u84 84) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R Z5358 u90 90),Z1358,Z1358⟩,⟨(R u126 Z2388 126),Z6894,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3456⟩,⟨⟨Z632,(R Z5011 u127 127),Z632,Z632⟩,⟨Z1640,(R Z5487 u127 127),Z1640,Z1640⟩,⟨Z2646,Z7146,Z2646,Z2646⟩,Z3672⟩,⟨⟨Z800,(R Z5119 u84 84),Z800,Z800⟩,⟨(R u68 Z1860 68),(R Z5613 u117 117),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u56 Z2885 56),(R Z7596 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4451,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),(R Z5273 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R Z5828 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3231⟩,⟨⟨(R u71 Z368 71),(R Z4942 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1389,(R Z5392 u90 90),Z1389,Z1389⟩,⟨(R u107 Z2428 107),(R Z6992 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3528⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5047 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z5521 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,Z7260,Z2666,Z2666⟩,Z3735⟩,⟨⟨(R u65 Z851 65),(R Z5146 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,Z5653,Z1924,Z1924⟩,⟨(R u57 Z2939 57),Z7700,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4576 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5315 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2230 107),Z6081,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3333⟩,⟨⟨Z436,(R Z4965 u127 127),Z436,Z436⟩,⟨(R u126 Z1541 126),(R Z5421 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2499 108),Z7062,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3589⟩,⟨⟨(R u7 Z720 7),(R Z5071 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u114 Z1757 114),(R Z5546 u93 93),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2726,(R Z7446 u28 28),Z2726,Z2726⟩,Z3786⟩,⟨⟨Z940,(R (R Z5183 u84 84) u117 117),Z940,Z940⟩,⟨Z1973,(R Z5689 u117 117),Z1973,Z1973⟩,⟨(R u121 Z2961 121),(R Z7762 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨Z295,(R Z4713 u117 117),Z295,Z295⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2310,(R Z6565 u28 28),Z2310,Z2310⟩,Z3425⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4987 u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1600 u93 93),(R Z5450 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R u114 Z2608 114) u122 122),Z7105,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3633⟩,⟨⟨(R u12 Z764 12),(R Z5091 u84 84),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1824,(R (R Z5586 u93 93) u127 127),Z1824,Z1824⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7531,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,Z3832⟩,⟨⟨Z1023,Z5210,Z1023,Z1023⟩,⟨(R u71 Z2012 71),Z5727,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3048 121),Z4247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4272 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5220,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2021 71),Z5736,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3092 u44 44) u64 64)⟩,⟨⟨(R u7 Z316 7),(R Z4732 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1242 57),(R Z5342 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2336,Z6711,Z2336,Z2336⟩,Z3434⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4994,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5457,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2619,(R Z7128 u28 28),Z2619,Z2619⟩,Z3645⟩,⟨⟨Z773,(R (R Z5098 u84 84) u117 117),Z773,Z773⟩,⟨(R u108 Z1846 108),Z5593,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 Z2830 56),Z7566,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4391 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1118,(R Z5254 u117 117),Z1118,Z1118⟩,⟨(R Z2082 u120 120),(R Z5773 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z338 7),Z4926,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1369,(R Z5366 u90 90),Z1369,Z1369⟩,⟨Z2396,Z6900,Z2396,Z2396⟩,Z3500⟩,⟨⟨(R Z651 u93 93),Z5019,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1652,(R (R Z5505 u117 117) u127 127),Z1652,Z1652⟩,⟨Z2655,Z7165,Z2655,Z2655⟩,Z3690⟩,⟨⟨Z811,(R Z5128 u84 84),Z811,Z811⟩,⟨Z1871,(R Z5628 u117 117),Z1871,Z1871⟩,⟨(R u56 Z2897 56),Z7625,(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4495,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),Z5290,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5837 u127 127),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u1 Z392 1),(R Z4950 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1427,(R (R Z5399 u90 90) u117 117),Z1427,Z1427⟩,⟨Z2463,Z7001,Z2463,Z2463⟩,Z3547⟩,⟨⟨Z701,(R Z5056 u127 127),Z701,Z701⟩,⟨Z1723,(R (R Z5528 u93 93) u117 117),Z1723,Z1723⟩,⟨Z2676,(R Z7357 u28 28),Z2676,Z2676⟩,Z3750⟩,⟨⟨Z864,(R Z5155 u84 84),Z864,Z864⟩,⟨Z1937,(R Z5662 u127 127),Z1937,Z1937⟩,⟨(R u57 Z2945 57),(R Z7734 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4084⟩⟩,⟨⟨⟨Z267,Z4631,Z267,Z267⟩,⟨(R u56 Z1191 56),(R Z5322 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6199,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3372⟩,⟨⟨(R u12 Z452 12),(R Z4971 u93 93),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1557,Z5431,Z1557,Z1557⟩,⟨(R u57 Z2522 57),Z7077,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3596⟩,⟨⟨(R u71 Z736 71),(R (R Z5076 u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1788,(R Z5561 u93 93),Z1788,Z1788⟩,⟨Z2743,Z7459,Z2743,Z2743⟩,Z3805⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5192 u84 84) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u7 Z1981 7),(R Z5701 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7780,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4288 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,(R (R Z5231 u93 93) u117 117),Z1077,Z1077⟩,⟨(R u56 Z2033 56),(R Z5746 u127 127),(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3102⟩,⟨⟨(R u71 Z321 71),(R Z4908 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R (R Z5348 u90 90) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2345,Z6887,Z2345,Z2345⟩,Z3445⟩,⟨⟨(R (R (R u12 (R Z572 u4 4) 12) u28 28) u44 44),Z5000,(R (R (R u12 (R Z572 u4 4) 12) u28 28) u44 44),(R (R (R u12 (R Z572 u4 4) 12) u28 28) u44 44)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5466,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2634,(R Z7134 u28 28),Z2634,Z2634⟩,Z3653⟩,⟨⟨(R u12 Z777 12),(R (R Z5105 u84 84) u93 93),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u68 Z1851 68),Z5598,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7588 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4413 u93 93),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1124,Z5260,Z1124,Z1124⟩,⟨(R u121 Z2115 121),(R Z5784 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4933 u117 117),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1375,(R Z5374 u90 90),Z1375,Z1375⟩,⟨Z2405,(R Z6936 u28 28),Z2405,Z2405⟩,Z3506⟩,⟨⟨Z657,(R Z5032 u117 117),Z657,Z657⟩,⟨Z1658,(R Z5511 u93 93),Z1658,Z1658⟩,⟨Z2659,(R Z7217 u28 28),Z2659,Z2659⟩,Z3707⟩,⟨⟨(R u1 Z823 1),(R (R Z5134 u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1899,Z5636,Z1899,Z1899⟩,⟨(R (R u56 Z2903 56) u64 64),Z7687,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,Z3885⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z4539 u117 117),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u71 Z1161 71),(R Z5297 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R (R Z5849 u117 117) u127 127),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3317⟩,⟨⟨(R u65 Z421 65),Z4955,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5410 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7006,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3568⟩,⟨⟨Z705,(R Z5060 u84 84),Z705,Z705⟩,⟨Z1743,(R Z5534 u93 93),Z1743,Z1743⟩,⟨Z2686,Z7409,Z2686,Z2686⟩,Z3759⟩,⟨⟨(R u114 Z897 114),(R (R Z5168 u84 84) u117 117),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1949 u46 46),(R Z5668 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2954 121),(R Z7743 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4095⟩⟩,⟨⟨⟨Z271,(R Z4659 u117 117),Z271,Z271⟩,⟨(R u56 Z1200 56),(R (R Z5327 u90 90) u93 93),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u108 Z2279 108),Z6525,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3382⟩,⟨⟨Z459,(R (R Z4978 u93 93) u127 127),Z459,Z459⟩,⟨Z1564,Z5441,Z1564,Z1564⟩,⟨(R u121 Z2547 121),Z7084,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3615⟩,⟨⟨(R u71 Z745 71),(R (R Z5081 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1797,(R Z5567 u93 93),Z1797,Z1797⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7492,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3823⟩,⟨⟨(R Z969 u67 67),(R Z5196 u90 90),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1992 7),Z5709,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),Z7817,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4307 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1083,Z5239,Z1083,Z1083⟩,⟨(R u56 Z2046 56),Z5761,(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u71 Z326 71),(R Z4913 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1312 u28 28),(R Z5353 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2380 126),(R Z6891 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3452⟩,⟨⟨Z621,Z5007,Z621,Z621⟩,⟨Z1633,Z5481,Z1633,Z1633⟩,⟨Z2643,Z7138,Z2643,Z2643⟩,Z3663⟩,⟨⟨Z788,(R (R Z5113 u84 84) u93 93),Z788,Z788⟩,⟨(R u68 Z1857 68),Z5609,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u56 Z2879 56),(R Z7592 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4437,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,(R Z5267 u127 127),Z1128,Z1128⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5819 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4939 u90 90),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1386,(R Z5380 u90 90),Z1386,Z1386⟩,⟨(R Z2423 u43 43),Z6962,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3519⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5038 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R (R Z5517 u93 93) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2663,(R Z7252 u28 28),Z2663,Z2663⟩,Z3713⟩,⟨⟨(R u65 Z845 65),(R Z5140 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1921 u117 117),(R Z5648 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2936 57),(R Z7696 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4057 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4559,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5312 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5868 u127 127),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3325⟩,⟨⟨(R u65 Z428 65),Z4961,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1470 u30 30),(R (R Z5417 u90 90) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2490,(R Z7043 u28 28),Z2490,Z2490⟩,Z3574⟩,⟨⟨(R u7 Z714 7),(R Z5065 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u114 Z1752 114),(R (R Z5541 u93 93) u127 127),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u114 Z2706 114),(R Z7434 u28 28),(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3763⟩,⟨⟨Z924,(R (R Z5174 u84 84) u117 117),Z924,Z924⟩,⟨Z1963,(R Z5683 u117 117),Z1963,Z1963⟩,⟨(R u121 Z2958 121),(R Z7754 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4116⟩⟩,⟨⟨⟨Z292,Z4703,Z292,Z292⟩,⟨Z1210,(R (R Z5332 u90 90) u93 93),Z1210,Z1210⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z6549 u28 28),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3388⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4983,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1579,Z5446,Z1579,Z1579⟩,⟨(R u114 Z2596 114),(R Z7097 u28 28),(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3619⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,(R Z5579 u93 93),Z1818,Z1818⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7526 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3829⟩,⟨⟨Z983,(R Z5201 u90 90),Z983,Z983⟩,⟨(R u7 Z1997 7),Z5715,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),Z7848,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4367 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1100 u30 30),Z5248,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2077 u120 120),(R Z5767 u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4919 u84 84),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1360,(R (R Z5359 u90 90) u117 117),Z1360,Z1360⟩,⟨(R u126 Z2390 126),Z6895,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3458⟩,⟨⟨(R Z646 u93 93),Z5013,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1643,Z5492,Z1643,Z1643⟩,⟨Z2647,Z7147,Z2647,Z2647⟩,Z3674⟩,⟨⟨(R Z806 u76 76),(R Z5120 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u108 Z1861 108),Z5615,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u56 Z2888 56),Z7597,(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4455 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),Z5275,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,Z5830,Z2136,Z2136⟩,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z369 71),(R Z4944 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1390,(R (R Z5393 u90 90) u117 117),Z1390,Z1390⟩,⟨(R u107 Z2438 107),(R Z6993 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3531⟩,⟨⟨Z679,Z5049,Z679,Z679⟩,⟨(R u65 Z1698 65),(R Z5522 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2671 56),Z7263,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3737⟩,⟨⟨(R u65 Z853 65),(R (R Z5147 u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,Z5655,Z1925,Z1925⟩,⟨(R u57 Z2940 57),Z7703,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4071⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4583,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5316 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2233 107),Z6111,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3335⟩,⟨⟨Z440,(R Z4966 u93 93),Z440,Z440⟩,⟨(R u126 Z1542 126),(R Z5424 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2500,Z7067,Z2500,Z2500⟩,Z3591⟩,⟨⟨(R u7 Z722 7),(R (R Z5072 u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 Z1758 114),(R (R Z5547 u93 93) u117 117),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2729,(R Z7448 u28 28),Z2729,Z2729⟩,Z3787⟩,⟨⟨Z942,(R Z5185 u84 84),Z942,Z942⟩,⟨Z1974,Z5691,Z1974,Z1974⟩,⟨(R u121 Z2962 121),(R Z7768 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨Z296,(R Z4715 u117 117),Z296,Z296⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5338 u90 90) u93 93),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2316 u46 46),(R Z6568 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3427⟩,⟨⟨Z493,Z4989,Z493,Z493⟩,⟨(R (R Z1601 u93 93) u127 127),Z5452,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R u114 Z2610 114) u122 122),Z7107,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3635⟩,⟨⟨Z768,(R Z5092 u84 84),Z768,Z768⟩,⟨Z1830,Z5587,Z1830,Z1830⟩,⟨(R u126 Z2818 126),Z7532,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3835⟩,⟨⟨Z1032,Z5211,Z1032,Z1032⟩,⟨(R u71 Z2013 71),(R Z5728 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 (R u107 Z3058 107) 121),(R Z4251 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4275 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5223 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2022 71),(R Z5737 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u7 Z317 7),(R (R Z4905 u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1244 57),(R Z5344 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2339,Z6884,Z2339,Z2339⟩,Z3437⟩,⟨⟨(R u12 Z547 12),Z4995,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1606,(R Z5460 u117 117),Z1606,Z1606⟩,⟨Z2620,(R Z7129 u28 28),Z2620,Z2620⟩,Z3647⟩,⟨⟨Z774,(R Z5100 u84 84),Z774,Z774⟩,⟨Z1847,(R Z5594 u117 117),Z1847,Z1847⟩,⟨Z2836,(R Z7568 u28 28),Z2836,Z2836⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4396 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1119,Z5256,Z1119,Z1119⟩,⟨Z2083,(R Z5779 u117 117),Z2083,Z2083⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z342 7),Z4927,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1370,(R (R Z5369 u90 90) u117 117),Z1370,Z1370⟩,⟨Z2401,Z6908,Z2401,Z2401⟩,Z3501⟩,⟨⟨Z652,(R Z5020 u127 127),Z652,Z652⟩,⟨Z1654,(R Z5508 u127 127),Z1654,Z1654⟩,⟨Z2656,Z7166,Z2656,Z2656⟩,Z3691⟩,⟨⟨(R u1 Z814 1),(R Z5130 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,Z5630,Z1879,Z1879⟩,⟨(R (R u56 Z2899 56) u64 64),Z7626,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z180 68),(R Z4499 u117 117),(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u7 Z1148 7),(R Z5291 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2173 108),Z5845,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z4951 u90 90) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5401 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7002,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3563⟩,⟨⟨Z702,(R (R Z5057 u84 84) u90 90),Z702,Z702⟩,⟨Z1734,(R Z5530 u93 93),Z1734,Z1734⟩,⟨(R u56 Z2683 56),Z7368,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3754⟩,⟨⟨Z875,(R (R Z5156 u84 84) u127 127),Z875,Z875⟩,⟨(R Z1945 u46 46),Z5664,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2946 57),(R Z7736 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4089⟩⟩,⟨⟨⟨Z268,Z4643,Z268,Z268⟩,⟨Z1193,(R (R Z5323 u90 90) u117 117),Z1193,Z1193⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6445,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3373⟩,⟨⟨(R u12 Z453 12),(R Z4972 u93 93),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1560,Z5433,Z1560,Z1560⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7080,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3611⟩,⟨⟨(R u71 Z739 71),(R (R Z5077 u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1789 u43 43),(R (R Z5562 u93 93) u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2744,Z7481,Z2744,Z2744⟩,Z3806⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5193 u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1984 7),(R Z5703 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7782,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4295 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,(R Z5233 u93 93),Z1079,Z1079⟩,⟨Z2041,(R Z5748 u117 117),Z2041,Z2041⟩,(R u108 Z3107 108)⟩,⟨⟨(R u71 Z322 71),(R Z4909 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R Z5350 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2346,Z6888,Z2346,Z2346⟩,Z3446⟩,⟨⟨Z599,(R Z5001 u127 127),Z599,Z599⟩,⟨(R (R Z1630 u30 30) u64 64),Z5468,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2635,(R Z7135 u28 28),Z2635,Z2635⟩,Z3654⟩,⟨⟨Z778,(R (R Z5107 u84 84) u93 93),Z778,Z778⟩,⟨(R u108 Z1852 108),Z5601,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7589 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z3864⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4415 u93 93),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1125,Z5261,Z1125,Z1125⟩,⟨(R u121 Z2117 121),(R (R Z5785 u117 117) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z362 71),Z4935,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1376,(R Z5375 u90 90),Z1376,Z1376⟩,⟨Z2409,Z6940,Z2409,Z2409⟩,Z3509⟩,⟨⟨Z663,Z5034,Z663,Z663⟩,⟨(R u1 Z1663 1),(R Z5513 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,Z7218,Z2660,Z2660⟩,Z3708⟩,⟨⟨(R u1 Z830 1),(R Z5136 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1902,(R Z5637 u127 127),Z1902,Z1902⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7688 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,Z3886⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z4547,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R u71 Z1163 71),Z5305,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5852 u127 127),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3319⟩,⟨⟨(R u65 Z422 65),Z4956,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5411 u90 90) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7007,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3569⟩,⟨⟨(R u7 Z707 7),(R Z5061 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u114 Z1744 114),(R Z5535 u93 93),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 Z2694 114),Z7412,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3760⟩,⟨⟨(R u114 Z909 114),(R Z5170 u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1950 u46 46),Z5670,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2955 121),(R Z7749 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4103⟩⟩,⟨⟨⟨Z289,Z4667,Z289,Z289⟩,⟨(R u56 Z1201 56),(R (R Z5328 u90 90) u93 93),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u108 Z2280 108),Z6529,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3384⟩,⟨⟨Z473,Z4979,Z473,Z473⟩,⟨Z1566,(R Z5442 u127 127),Z1566,Z1566⟩,⟨(R u121 Z2548 121),(R Z7085 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3616⟩,⟨⟨(R u71 Z746 71),(R (R Z5083 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1799 107),(R (R Z5568 u93 93) u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u62 Z2780 62),(R Z7512 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3826⟩,⟨⟨Z971,(R Z5197 u90 90),Z971,Z971⟩,⟨(R u7 Z1993 7),Z5710,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z7826,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4308 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,(R Z5243 u117 117),Z1088,Z1088⟩,⟨(R u56 Z2047 56),Z5763,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R Z3119 u122 122)⟩,⟨⟨(R u71 Z330 71),(R Z4914 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5355 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2382 126),Z6892,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3454⟩,⟨⟨Z625,(R Z5008 u117 117),Z625,Z625⟩,⟨Z1637,(R Z5484 u117 117),Z1637,Z1637⟩,⟨Z2644,Z7140,Z2644,Z2644⟩,Z3670⟩,⟨⟨Z798,(R Z5115 u84 84),Z798,Z798⟩,⟨(R u108 Z1858 108),Z5610,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u56 Z2882 56),(R Z7594 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4441,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,Z5269,Z1129,Z1129⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5821,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4940 u90 90),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1387,(R (R Z5381 u90 90) u127 127),Z1387,Z1387⟩,⟨Z2425,Z6965,Z2425,Z2425⟩,Z3524⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5040,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R Z5519 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2664,Z7257,Z2664,Z2664⟩,Z3715⟩,⟨⟨(R u65 Z847 65),(R Z5141 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1922 u117 117),(R (R Z5649 u117 117) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2937 57),Z7697,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4571,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5313 u90 90) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R (R Z5871 u117 117) u127 127),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3326⟩,⟨⟨(R u65 Z430 65),(R Z4962 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1471 u30 30),(R Z5418 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2495,Z7053,Z2495,Z2495⟩,Z3575⟩,⟨⟨(R u7 Z716 7),(R Z5066 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u114 Z1754 114),(R Z5543 u93 93),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7442,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3764⟩,⟨⟨Z926,(R Z5176 u84 84),Z926,Z926⟩,⟨Z1971,(R Z5686 u127 127),Z1971,Z1971⟩,⟨(R u121 Z2959 121),(R Z7760 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨Z293,Z4704,Z293,Z293⟩,⟨Z1222,(R (R Z5333 u90 90) u93 93),Z1222,Z1222⟩,⟨Z2295,(R Z6551 u28 28),Z2295,Z2295⟩,Z3390⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4984,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1584,Z5447,Z1584,Z1584⟩,⟨(R u114 Z2602 114),Z7098,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3620⟩,⟨⟨Z758,(R (R Z5088 u84 84) u93 93),Z758,Z758⟩,⟨Z1819,(R (R Z5582 u93 93) u117 117),Z1819,Z1819⟩,⟨(R u62 Z2792 62),(R Z7529 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3830⟩,⟨⟨(R Z992 u28 28),(R (R Z5204 u90 90) u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2007 71),(R Z5716 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3046 121),Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4371 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1101 u30 30),Z5250,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2078,Z5769,Z2078,Z2078⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z334,(R Z4921 u90 90),Z334,Z334⟩,⟨(R Z1363 u28 28),(R Z5361 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2391 126),Z6896,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3469⟩,⟨⟨Z647,Z5014,Z647,Z647⟩,⟨Z1646,Z5501,Z1646,Z1646⟩,⟨Z2649,Z7153,Z2649,Z2649⟩,Z3675⟩,⟨⟨(R Z807 u76 76),(R (R Z5123 u84 84) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u108 (R u68 Z1862 68) 108),(R Z5616 u127 127),(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R u56 Z2890 56),Z7598,(R u56 Z2890 56),(R u56 Z2890 56)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4461,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),(R Z5276 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5831 u127 127),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z370 71),(R Z4945 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1391,(R Z5395 u90 90),Z1391,Z1391⟩,⟨(R u107 Z2440 107),(R Z6995 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3533⟩,⟨⟨Z691,(R Z5050 u127 127),Z691,Z691⟩,⟨(R u65 Z1704 65),(R Z5524 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2672 56),(R Z7297 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3738⟩,⟨⟨(R u65 Z854 65),(R Z5149 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,Z5658,Z1928,Z1928⟩,⟨(R u57 Z2941 57),Z7725,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4072⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4587 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R Z5317 u90 90),Z1182,Z1182⟩,⟨(R u107 Z2241 107),(R Z6132 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3337⟩,⟨⟨(R u12 Z444 12),(R Z4967 u93 93),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u126 Z1546 126),(R (R Z5427 u93 93) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2504,(R Z7072 u28 28),Z2504,Z2504⟩,Z3593⟩,⟨⟨(R u7 Z723 7),(R (R Z5073 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1760,(R Z5549 u93 93),Z1760,Z1760⟩,⟨Z2735,(R Z7451 u28 28),Z2735,Z2735⟩,Z3789⟩,⟨⟨Z943,(R (R Z5186 u84 84) u127 127),Z943,Z943⟩,⟨Z1975,(R Z5692 u127 127),Z1975,Z1975⟩,⟨(R u121 Z2963 121),Z7771,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4143 u84 84)⟩⟩,⟨⟨⟨Z298,(R Z4716 u117 117),Z298,Z298⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5339 u90 90) u93 93) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2318 u46 46),Z6683,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3428⟩,⟨⟨(R Z519 u43 43),(R Z4990 u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5453 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z7118 u28 28),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3641⟩,⟨⟨(R u12 Z769 12),(R Z5094 u84 84),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R Z1839 u44 44),Z5588,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2825,Z7534,Z2825,Z2825⟩,Z3839⟩,⟨⟨Z1044,Z5212,Z1044,Z1044⟩,⟨(R u71 Z2016 71),Z5730,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3059 121),(R (R Z4259 u90 90) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27402 ok27402)
