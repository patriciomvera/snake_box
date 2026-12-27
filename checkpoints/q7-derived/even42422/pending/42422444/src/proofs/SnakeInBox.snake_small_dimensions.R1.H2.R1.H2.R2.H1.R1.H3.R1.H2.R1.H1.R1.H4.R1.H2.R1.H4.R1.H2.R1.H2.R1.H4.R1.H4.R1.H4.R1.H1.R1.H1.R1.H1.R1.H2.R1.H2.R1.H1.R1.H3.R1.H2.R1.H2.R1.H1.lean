import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s34914 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981886979388424203) (lf 1071950177185234986) (lf 90117)) (node (lf 59926672416811) (lf 13422362676) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436448841) (lf 134701315031078) (lf 5436448841) (lf 5436448841)) (node (lf 1810621) (lf 7453223277486374420500) (lf 1810621) (lf 1810621))) (node (node (lf 112711552835717) (lf 864793387331960860) (lf 8191264200311683235902) (lf 112711552835717)) (node (lf 1387172460461703188) (lf 8043681238323460374586) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 121510733373595) (lf 16443572312) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309861) (lf 792716002353086486) (lf 3309861) (lf 3309861))) (node (node (lf 12416458901) (lf 837769590141796392) (lf 12416458901) (lf 12416458901)) (node (lf 106115691421857) (lf 119860458373196) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108474425509) (lf 792708307113869320) (lf 128108474425509) (lf 128108474425509)) (node (lf 3293511) (lf 8191264180520473935898) (lf 3293511) (lf 3293511))) (node (node (lf 11476967587) (lf 8412553061706957799468) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 747674511809495052) (lf 44535120437257) (lf 44535120437257)) (node (lf 202317387923504) (lf 7010483400919983849484) (lf 202317387923504) (lf 202317387923504)) (node (lf 3252619) (lf 101166076330020) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597573) (lf 14630469643) (lf 7453376415266868084784) (lf 1597573)) (node (lf 103915460059277) (lf 1117015860944044084) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107586579) (lf 101166881923120) (lf 6107586579) (lf 6107586579)) (node (lf 3482023) (lf 792714904183635988) (lf 3482023) (lf 3482023))) (node (node (lf 3288473609) (lf 954873077803057180) (lf 936857580050448454) (lf 3288473609)) (node (lf 7010591510958326464662) (lf 8412697184591615311930) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034767) (lf 7453151213295266594824) (lf 53332690034767) (lf 53332690034767)) (node (lf 3375405) (lf 936831191234412566) (lf 3375405) (lf 3375405))) (node (node (lf 85232590831888008332066826) (lf 918839882200645672) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 125358553464916) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288199) (lf 74772696825864) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375445) (lf 7453250305681208459296) (lf 3375445) (lf 3375445))) (node (node (lf 55528088969221) (lf 8265096202707324796972) (lf 55528088969221) (lf 55528088969221)) (node (lf 12175256455500821782538) (lf 792714906532446228) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2023651) (lf 1044928581433901068) (lf 2023651) (lf 2023651)) (node (lf 3539325) (lf 7674611237864660615206) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9463472261) (lf 119852807553052) (lf 936853188446388286) (lf 9463472261)) (node (lf 1564849) (lf 7527136373262611120182) (lf 1564849) (lf 1564849)) (node (lf 12544308434414017740820) (lf 12349038660) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3162383) (lf 8781559987581718446100) (lf 3162383) (lf 3162383))) (node (node (lf 14161240211) (lf 1117012562409111580) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559987) (lf 9150503900445091135552) (lf 105016045559987) (lf 105016045559987)) (node (lf 123710025212065) (lf 6125012661583527231496) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522869) (lf 7674584209669826576410) (lf 3522869) (lf 3522869))) (node (node (lf 1279039888305586188) (lf 981901273039798312) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55531042021443) (lf 9150621013826612281444) (lf 55531042021443) (lf 55531042021443)) (node (lf 136355080093896) (lf 127552476348424) (lf 136355080093896) (lf 136355080093896)) (node (lf 3162463) (lf 8191210140623480274976) (lf 3162463) (lf 3162463))) (node (node (lf 10846928731713944436742) (lf 900819985864507444) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12249124496039062568972) (lf 909811794976522266) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8121147447) (lf 909804096448970764) (lf 8121147447) (lf 8121147447)) (node (lf 116553870016523) (lf 7453340380972290916390) (lf 116553870016523) (lf 116553870016523)))) (node (node (node (lf 13490004101) (lf 109955995041820) (lf 114361558040656) (lf 13490004101)) (node (lf 11215908654132547092496) (lf 119858981978166) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1108007568218308758) (lf 114357464334404) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3162395) (lf 1044923084546768918) (lf 3162395) (lf 3162395))) (node (node (lf 1237015) (lf 954857684640038952) (lf 1237015) (lf 1237015)) (node (lf 35738356211743) (lf 126456722931776) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504023779) (lf 738665111585325064) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 7674638252865355120666) (lf 3408193) (lf 3408193))) (node (node (lf 53330676293661) (lf 16643981352) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217785703672605851654) (lf 134699301765128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941733) (lf 1044916486805815308) (lf 1941733) (lf 1941733)) (node (lf 3539301) (lf 7453232293481722200100) (lf 3539301) (lf 3539301))) (node (node (lf 1400875) (lf 1035930175722176564) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 134702523777060) (lf 5436465223) (lf 5436465223)) (node (lf 1153058410315284664) (lf 8781325800401094754324) (lf 1153058410315284664) (lf 1153058410315284664)) (node (lf 105557411659787) (lf 7453277332776530870314) (lf 105557411659787) (lf 105557411659787))))) (node (node (node (node (lf 155655) (lf 13422362635) (lf 936849889374634032) (lf 155655)) (node (lf 59926672416781) (lf 1117004865827602484) (lf 59926672416781) (lf 59926672416781)) (node (lf 101553310987325458780586000) (lf 936839990213214246) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248821441) (lf 6494001592850987663380) (lf 17248821441) (lf 17248821441))) (node (node (lf 13691617421) (lf 981886979388424220) (lf 999903577189843006) (lf 13691617421)) (node (lf 30239992635415) (lf 109963645616186) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 5460866824533992112136) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260711) (lf 792716003695263766) (lf 3260711) (lf 3260711))) (node (node (lf 101165808402580) (lf 981884780365135912) (lf 101165808402580) (lf 101165808402580)) (node (lf 106115691323553) (lf 125358016593996) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099005867797004452) (lf 891813890416492552) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3244363) (lf 999883785980543002) (lf 3244363) (lf 3244363))) (node (node (lf 15235080355) (lf 8265006130714777223212) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614601) (lf 1103490769752735756) (lf 114912455614601) (lf 114912455614601)) (node (lf 974899) (lf 7674566187574735667212) (lf 974899) (lf 974899)) (node (lf 3449251) (lf 855774095059959844) (lf 3449251) (lf 3449251)))) (node (node (node (lf 106663500726404) (lf 1117018059967332363) (lf 909823887658270768) (lf 106663500726404)) (node (lf 103915728511117) (lf 15301640244) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916691) (lf 891809491497566256) (lf 14295916691) (lf 14295916691)) (node (lf 3178761) (lf 101165002588180) (lf 3178761) (lf 3178761))) (node (node (lf 5436219409) (lf 1117002666804314140) (lf 127556905533514) (lf 5436219409)) (node (lf 9076653869361651826838) (lf 8486511182484352008250) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321435) (lf 5682272789415183171592) (lf 15101321435) (lf 15101321435)) (node (lf 3506477) (lf 1044946174291296278) (lf 3506477) (lf 3506477))) (node (node (lf 12483518610) (lf 1026926274868150312) (lf 12483518610) (lf 12483518610)) (node (lf 5033746499) (lf 8486511200076538052698) (lf 5033746499) (lf 5033746499)) (node (lf 135805189808295) (lf 7674737322161552801800) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490133) (lf 7674638256163890004000) (lf 3490133) (lf 3490133))) (node (node (lf 88253503491431971867082756) (lf 116559775957036) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698504387) (lf 1103496267847827476) (lf 14698504387) (lf 14698504387)) (node (lf 1859763) (lf 1044931879968833548) (lf 1859763) (lf 1859763)) (node (lf 94560953008139) (lf 7674638259462424887334) (lf 94560953008139) (lf 94560953008139)))) (node (node (node (lf 11074117765) (lf 136347495235612) (lf 111063023042628) (lf 11074117765)) (node (lf 1958059) (lf 8265042165009354391606) (lf 1958059) (lf 1958059)) (node (lf 1098999269653364884) (lf 111063023444042) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3293455) (lf 8781587009179482718228) (lf 3293455) (lf 3293455))) (node (node (lf 46731190509587) (lf 1117015860944044060) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015911211163) (lf 9150539929242110165056) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709890896033) (lf 7453178234893030866952) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522871) (lf 6494001596149522546714) (lf 3522871) (lf 3522871))) (node (node (lf 6375612447) (lf 14227767336) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 1103458883646619656) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857723248842) (lf 6051198665889813790732) (lf 130857723248842) (lf 130857723248842)) (node (lf 3318163) (lf 87966836359200) (lf 3318163) (lf 3318163))) (node (node (lf 10847144912192639614982) (lf 1008906378532012084) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912724082829) (lf 1103473178908606496) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130743) (lf 999876089399148556) (lf 16712130743) (lf 16712130743)) (node (lf 94561490010123) (lf 936839987327434790) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 352267) (lf 125351036878876) (lf 122058139484248) (lf 352267)) (node (lf 3691421747) (lf 125356540198966) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769417) (lf 1103496271203270726) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293467) (lf 7674584207470803320854) (lf 3293467) (lf 3293467))) (node (node (lf 1252030385236402182) (lf 1116987273641295912) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1432179870104207390) (lf 112163608428616) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 1892579) (lf 747672309497905160) (lf 1892579) (lf 1892579)) (node (lf 3522881) (lf 101165405241370) (lf 3522881) (lf 3522881))) (node (node (lf 10625756967207516225552) (lf 954857684640104492) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13490512067) (lf 909801899774525448) (lf 13490512067) (lf 13490512067)) (node (lf 15906676909) (lf 6493929530858903093260) (lf 15906676909) (lf 15906676909)) (node (lf 3309935) (lf 7674611236765148987428) (lf 3309935) (lf 3309935))) (node (node (lf 1342104577679573002) (lf 918839882200645684) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 6375989323) (lf 909817292534661156) (lf 6375989323) (lf 6375989323)) (node (lf 1007675) (lf 7305604288900155785236) (lf 1007675) (lf 1007675)) (node (lf 125351036878859) (lf 936849888971980842) (lf 125351036878859) (lf 125351036878859))))) (node (node (node (node (lf 286731) (lf 13690830859) (lf 7453340386469849055280) (lf 286731)) (node (lf 11068532857727317475340) (lf 1035944469373550644) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027423944) (lf 1103478677137915946) (lf 14027423944) (lf 14027423944)) (node (lf 3195139) (lf 7453250299084138692628) (lf 3195139) (lf 3195139))) (node (node (lf 253969) (lf 12482723868) (lf 127556636950596) (lf 253969)) (node (lf 11437512784544503578646) (lf 112162668904506) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990912328639266970) (lf 6493884492663606050824) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3457321) (lf 936849887629803542) (lf 3457321) (lf 3457321))) (node (node (lf 1269787) (lf 900822184887795752) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 8412697198885266473044) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808365607) (lf 127555697967112) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457357) (lf 7453223284083444187168) (lf 3457357) (lf 3457357))) (node (node (lf 1351717) (lf 7822320301741961707564) (lf 1351717) (lf 1351717)) (node (lf 114362699792520) (lf 936825696562053132) (lf 114362699792520) (lf 114362699792520)) (node (lf 811091) (lf 738667310608580620) (lf 811091) (lf 811091)) (node (lf 3187075) (lf 7674755351953225105444) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 94560953106460) (lf 936845485422542896) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 7379535399074901999670) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698569923) (lf 1103496269726875696) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 855765298966937620) (lf 3293449) (lf 3293449))) (node (node (lf 1812127763) (lf 1008922871206674460) (lf 127558247759960) (lf 1812127763)) (node (lf 16711688377) (lf 125356808634426) (lf 16711688377) (lf 16711688377)) (node (lf 53332690018337) (lf 6272568599774962565128) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244337) (lf 720660607338283034) (lf 3244337) (lf 3244337))) (node (node (lf 119859250946194) (lf 954873077803057192) (lf 119859250946194) (lf 119859250946194)) (node (lf 14161600707) (lf 126458467762266) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 909801897425715208) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227993) (lf 101165807730720) (lf 3227993) (lf 3227993))) (node (node (lf 94569074278532) (lf 123156845821996) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921869) (lf 1103472078725873686) (lf 44535388921869) (lf 44535388921869)) (node (lf 958565) (lf 101164465717260) (lf 958565) (lf 958565)) (node (lf 112155286536203) (lf 101166210383910) (lf 112155286536203) (lf 112155286536203)))) (node (node (node (lf 319495) (lf 954857684640038940) (lf 909835988728627270) (lf 319495)) (node (lf 1071961176731369638) (lf 112162400469046) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 16577716423) (lf 16443572408) (lf 16577716423) (lf 16577716423)) (node (lf 3227925) (lf 7010456384819777716246) (lf 3227925) (lf 3227925))) (node (node (lf 46732801187861) (lf 15301640220) (lf 46732801187861) (lf 46732801187861)) (node (lf 855786745484361882) (lf 9150566950839874437184) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1153045214564941984) (lf 7453205256490795139080) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3506491) (lf 747682206444732442) (lf 3506491) (lf 3506491))) (node (node (lf 4228112407) (lf 14630469672) (lf 4228112407) (lf 4228112407)) (node (lf 97926681115941660810297348) (lf 675614719150833672) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130857051963562) (lf 828743704692031500) (lf 130857051963562) (lf 130857051963562)) (node (lf 3490145) (lf 909815091565248544) (lf 3490145) (lf 3490145))) (node (node (lf 126456052375714) (lf 12214255668) (lf 126456052375714) (lf 126456052375714)) (node (lf 130306155323533) (lf 909815093914058784) (lf 130306155323533) (lf 130306155323533)) (node (lf 2039929) (lf 5903633724897170210836) (lf 2039929) (lf 2039929)) (node (lf 954857684640038923) (lf 909818390100131878) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 42334217707533) (lf 837769590141796380) (lf 130857454469230) (lf 42334217707533)) (node (lf 12550856883) (lf 7822284280641524072506) (lf 12550856883) (lf 12550856883)) (node (lf 12691900407449987481672) (lf 936859781019861066) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3490077) (lf 7453232285785140805654) (lf 3490077) (lf 3490077))) (node (node (lf 12282159251) (lf 105557411659816) (lf 12282159251) (lf 12282159251)) (node (lf 12953575607) (lf 119860189937736) (lf 12953575607) (lf 12953575607)) (node (lf 1859747) (lf 6494019600652427411464) (lf 1859747) (lf 1859747)) (node (lf 3195205) (lf 855768597501820954) (lf 3195205) (lf 3195205))) (node (node (lf 1335331) (lf 11543150636) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 134705744773128) (lf 1646665) (lf 1646665)) (node (lf 201218077802574) (lf 6272586616372495335436) (lf 201218077802574) (lf 201218077802574)) (node (lf 3482023) (lf 792723698934480932) (lf 3482023) (lf 3482023))) (node (node (lf 11611234467) (lf 1026926274868150324) (lf 11611234467) (lf 11611234467)) (node (lf 7449862223) (lf 134701180977188) (lf 7449862223) (lf 7449862223)) (node (lf 2105581) (lf 8781343814799604269076) (lf 2105581) (lf 2105581)) (node (lf 425995) (lf 909820588183814186) (lf 425995) (lf 425995))))) (node (node (node (node (lf 548899) (lf 14227767303) (lf 909823886718697520) (lf 548899)) (node (lf 97318390292621) (lf 1026940568519524404) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 909820591472197674) (lf 6107603027) (lf 6107603027)) (node (lf 3293443) (lf 792714902841458708) (lf 3293443) (lf 3293443))) (node (node (lf 2214731789) (lf 1026926274868150300) (lf 127557308121156) (lf 2214731789)) (node (lf 105015777091751) (lf 8486457139288823463994) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305045) (lf 5682263782215928414216) (lf 15101305045) (lf 15101305045)) (node (lf 3244331) (lf 855766398478565398) (lf 3244331) (lf 3244331))) (node (node (lf 50031738724379) (lf 1008908577555300392) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445602264933595545776) (lf 8486511196778003169364) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13208400242012120989734) (lf 855758701897170952) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3211601) (lf 828753601639006240) (lf 3211601) (lf 3211601))) (node (node (lf 24741763391493) (lf 8265060173910305767468) (lf 24741763391493) (lf 24741763391493)) (node (lf 1663051) (lf 1103464382010146836) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 7674593209172499939340) (lf 2023669) (lf 2023669)) (node (lf 3416479) (lf 999889283538681892) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 105557411561500) (lf 999895880608448560) (lf 4630618117)) (node (lf 8707709974640019669132) (lf 8412553067204515938358) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972369429) (lf 134705745100848) (lf 48933972369429) (lf 48933972369429)) (node (lf 3244301) (lf 7674737328758622568468) (lf 3244301) (lf 3244301))) (node (node (lf 12013707411) (lf 14227767324) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 9150485886046581620800) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585320401457315872) (lf 675614716802023432) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391797) (lf 720660608680460314) (lf 3391797) (lf 3391797))) (node (node (lf 18143888187405) (lf 954875276826345512) (lf 18143888187405) (lf 18143888187405)) (node (lf 42336097181763) (lf 125359358771296) (lf 42336097181763) (lf 42336097181763)) (node (lf 136904835899593) (lf 936823495189987336) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391835) (lf 127555698163744) (lf 3391835) (lf 3391835))) (node (node (lf 125355869642884) (lf 126455380754476) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388872717) (lf 792716006044074006) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007269) (lf 1044939576550342668) (lf 2007269) (lf 2007269)) (node (lf 136347495137291) (lf 101166210547750) (lf 136347495137291) (lf 136347495137291)))) (node (node (node (lf 9740205138888510980100) (lf 11543085084) (lf 936859785516154954) (lf 9740205138888510980100)) (node (lf 4362477613) (lf 9150539923744552026166) (lf 4362477613) (lf 4362477613)) (node (lf 122059885166742) (lf 909831586588475454) (lf 122059885166742) (lf 122059885166742)) (node (lf 3227927) (lf 8781343815899115896854) (lf 3227927) (lf 3227927))) (node (node (lf 10182981059645083369476) (lf 94561490010152) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105565801365676) (lf 9150593972437638709312) (lf 105565801365676) (lf 105565801365676)) (node (lf 6913040483) (lf 6493992579054663139336) (lf 6913040483) (lf 6913040483)) (node (lf 3244351) (lf 7674611231267590848538) (lf 3244351) (lf 3244351))) (node (node (lf 35736342749213) (lf 1035953265466703912) (lf 35736342749213) (lf 35736342749213)) (node (lf 43435608825923) (lf 1103473177297993736) (lf 43435608825923) (lf 43435608825923)) (node (lf 892973) (lf 7453151215494289850380) (lf 892973) (lf 892973)) (node (lf 3391845) (lf 127554086961184) (lf 3391845) (lf 3391845))) (node (node (lf 26940786647049) (lf 954865381221548084) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898132620) (lf 1103473179177041956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 206716307144792) (lf 675621312529612820) (lf 206716307144792) (lf 206716307144792)) (node (lf 1026915279751708683) (lf 8191291208715307974694) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 81000833945388945089052676) (lf 1008906378532012060) (lf 7453376422963449479230) (lf 81000833945388945089052676)) (node (lf 12550824083) (lf 8486367067296275890234) (lf 12550824083) (lf 12550824083)) (node (lf 12765696389844703002650) (lf 114357464399952) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244321) (lf 7453250300183650320406) (lf 3244321) (lf 3244321))) (node (node (lf 10805764233) (lf 123151745187880) (lf 10805764233) (lf 10805764233)) (node (lf 35738356162593) (lf 126457259802696) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134604257418382426148) (lf 792708305771692040) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3162439) (lf 127553684144154) (lf 3162439) (lf 3162439))) (node (node (lf 2886000675) (lf 9150404810258172526636) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852103) (lf 666609718919331852) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315529777) (lf 7305604284502109274124) (lf 7315529777) (lf 7315529777)) (node (lf 3391859) (lf 792723700276658212) (lf 3391859) (lf 3391859))) (node (node (lf 12550758563) (lf 954873077803057204) (lf 12550758563) (lf 12550758563)) (node (lf 53331750412361) (lf 1103478676869480486) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007261) (lf 7453205263087864905748) (lf 2007261) (lf 2007261)) (node (lf 864793387331960839) (lf 8781559999676346351658) (lf 864793387331960839) (lf 864793387331960839)))))) (node (node (node (node (node (lf 155653) (lf 1026922976333217803) (lf 101166881472560) (lf 155653)) (node (lf 24741897609229) (lf 954875276826345524) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223437) (lf 1103490771497566246) (lf 6510223437) (lf 6510223437)) (node (lf 1153055660864929980) (lf 7674584206371291693076) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 11543879812) (lf 900822184887795740) (lf 8781560010671462629438) (lf 11543879812)) (node (lf 11363716796102272647188) (lf 8265042167208377647162) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245066955) (lf 134706147213400) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162407) (lf 7305703369191469744150) (lf 3162407) (lf 3162407))) (node (node (lf 12416360585) (lf 864791188308672552) (lf 12416360585) (lf 12416360585)) (node (lf 106115691389105) (lf 9150593979034708475980) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307766132901) (lf 1044931879700398088) (lf 130307766132901) (lf 130307766132901)) (node (lf 3342663) (lf 1044946174559731738) (lf 3342663) (lf 3342663))) (node (node (lf 12013838499) (lf 9150422824656682041388) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 1103473177566429196) (lf 48933166948361) (lf 48933166948361)) (node (lf 1007735) (lf 720652910756888588) (lf 1007735) (lf 1007735)) (node (lf 3375481) (lf 127555698196516) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335443) (lf 1026943867054456843) (lf 7674737344151785357360) (lf 1335443)) (node (lf 103915728511141) (lf 15033172020) (lf 103915728511141) (lf 103915728511141)) (node (lf 1745107) (lf 134701986119728) (lf 1745107) (lf 1745107)) (node (lf 3514795) (lf 1044931880505704468) (lf 3514795) (lf 3514795))) (node (node (lf 5435957257) (lf 1008916274136809500) (lf 127556637098054) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 9150566947541339553850) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034719) (lf 7674512142180183867400) (lf 53332690034719) (lf 53332690034719)) (node (lf 3391789) (lf 7453376400973216923670) (lf 3391789) (lf 3391789))) (node (node (lf 85232590957989897477251082) (lf 954868679756480552) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 126458065109076) (lf 5033730115) (lf 5033730115)) (node (lf 128108608413863) (lf 127552476184584) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391829) (lf 765699903489130528) (lf 3391829) (lf 3391829))) (node (node (lf 29140078338053) (lf 8412670155297269645356) (lf 29140078338053) (lf 29140078338053)) (node (lf 120410282221763) (lf 134702523645972) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023635) (lf 828759097855049740) (lf 2023635) (lf 2023635)) (node (lf 3383707) (lf 765703202024013862) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 123151745089564) (lf 104465953390654) (lf 10000343173)) (node (lf 1958065) (lf 8486367065097252634678) (lf 1958065) (lf 1958065)) (node (lf 12544308436063486509076) (lf 134703463465030) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3211535) (lf 936830092259754004) (lf 3211535) (lf 3211535))) (node (node (lf 7748434236364146507923) (lf 14630469660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559963) (lf 112163071557696) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345490641) (lf 6272586614173472079880) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359031) (lf 738675007189975066) (lf 3359031) (lf 3359031))) (node (node (lf 2214846491) (lf 1008922871206674472) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 126459138850916) (lf 46734412161093) (lf 46734412161093)) (node (lf 136355080077512) (lf 5534689831825006821388) (lf 136355080077512) (lf 136355080077512)) (node (lf 3211615) (lf 1044939577892519968) (lf 3211615) (lf 3211615))) (node (node (lf 10847144904496058220550) (lf 918834384642424884) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124497688531337228) (lf 1103492969715548186) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7986798647) (lf 8191264172823892541452) (lf 7986798647) (lf 7986798647)) (node (lf 119852807553035) (lf 7674701309857208188966) (lf 119852807553035) (lf 119852807553035)))) (node (node (node (lf 13422895236) (lf 116553870114844) (lf 999913478834339920) (lf 13422895236)) (node (lf 12953460909) (lf 8412724203990356328502) (lf 12953460909) (lf 12953460909)) (node (lf 53332287332425) (lf 16442392644) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195163) (lf 6125057705276382412822) (lf 3195163) (lf 3195163))) (node (node (lf 10256632915856606773254) (lf 1008900880973791272) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576148511) (lf 136352327729216) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876195) (lf 1044925282630533128) (lf 1876195) (lf 1876195)) (node (lf 3440961) (lf 792718202718519322) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293649) (lf 864785690750517292) (lf 53330676293649) (lf 53330676293649)) (node (lf 12027736542807803314182) (lf 1103490769484300296) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1941709) (lf 8781316788803793485836) (lf 1941709) (lf 1941709)) (node (lf 3359079) (lf 7674593222366639472676) (lf 3359079) (lf 3359079))) (node (node (lf 10994520700901422022666) (lf 1116994970222805044) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6376005711) (lf 1103486373316771876) (lf 6376005711) (lf 6376005711)) (node (lf 1121531563521933496) (lf 6272586620770541846548) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 112155286732811) (lf 792726998811541546) (lf 112155286732811) (lf 112155286732811))))) (node (node (node (node (lf 286727) (lf 954875276826345483) (lf 101166881636400) (lf 286727)) (node (lf 11068262641749675245580) (lf 13690830900) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 123709085556937) (lf 134701315194918) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303889002688) (lf 828753600833699860) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 112161729912964) (lf 1008908577555300380) (lf 127556100227134) (lf 112161729912964)) (node (lf 34638307581975) (lf 7822338323837052616762) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253867210) (lf 5534653800828964536328) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3309863) (lf 1044931880639922198) (lf 3309863) (lf 3309863))) (node (node (lf 101165137297544) (lf 1116992771199516712) (lf 101165137297544) (lf 101165137297544)) (node (lf 141300197744801) (lf 126457528238156) (lf 141300197744801) (lf 141300197744801)) (node (lf 1099008066820260004) (lf 909828288926007304) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293515) (lf 127553684307994) (lf 3293515) (lf 3293515))) (node (node (lf 12013887651) (lf 8412580083304722071596) (lf 12013887651) (lf 12013887651)) (node (lf 128106595147913) (lf 909804098395127820) (lf 128106595147913) (lf 128106595147913)) (node (lf 1007715) (lf 720652912099065868) (lf 1007715) (lf 1007715)) (node (lf 3473785) (lf 909817289648930852) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1089541) (lf 15301640203) (lf 8191264192615101841456) (lf 1089541)) (node (lf 130304007577741) (lf 15435874356) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794259) (lf 909823889604427824) (lf 1794259) (lf 1794259)) (node (lf 3211529) (lf 127555698065428) (lf 3211529) (lf 3211529))) (node (node (lf 1204243) (lf 13422362652) (lf 1071967769371279434) (lf 1204243)) (node (lf 9076653868811560468630) (lf 9150593969139103825978) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15034212570) (lf 5903633718300100444168) (lf 15034212570) (lf 15034212570)) (node (lf 3522861) (lf 999881586957287446) (lf 3522861) (lf 3522861))) (node (node (lf 14631002258) (lf 1116998268757737512) (lf 14631002258) (lf 14631002258)) (node (lf 6644392003) (lf 9150593986731289870426) (lf 6644392003) (lf 6644392003)) (node (lf 9076870068535266394310) (lf 891787498916200456) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539285) (lf 792721501253402656) (lf 3539285) (lf 3539285))) (node (node (lf 88255274378863047984037892) (lf 119858310889516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119860459299010) (lf 936830094608564244) (lf 119860459299010) (lf 119860459299010)) (node (lf 1728691) (lf 101164465553420) (lf 1728691) (lf 1728691)) (node (lf 3489890315) (lf 792724799788285990) (lf 3489890315) (lf 3489890315)))) (node (node (node (lf 11074183301) (lf 327708) (lf 114361557975108) (lf 11074183301)) (node (lf 1564839) (lf 9150485880549023481910) (lf 1564839) (lf 1564839)) (node (lf 134155184283796) (lf 134704134553680) (lf 134155184283796) (lf 134155184283796)) (node (lf 3326223) (lf 999880487445659668) (lf 3326223) (lf 3326223))) (node (node (lf 46732801122323) (lf 15033171996) (lf 46732801122323) (lf 46732801122323)) (node (lf 855787295844221098) (lf 116561118134336) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 141302345375905) (lf 7674539163777948139528) (lf 141302345375905) (lf 141302345375905)) (node (lf 3359035) (lf 828753601236353050) (lf 3359035) (lf 3359035))) (node (node (lf 2080595991) (lf 1008926169741606952) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021381) (lf 1103463281693196296) (lf 55531042021381) (lf 55531042021381)) (node (lf 130857723248810) (lf 6124985642184786214924) (lf 130857723248810) (lf 130857723248810)) (node (lf 3342687) (lf 7453376406470775062560) (lf 3342687) (lf 3342687))) (node (node (lf 12282290339) (lf 1026920777309929524) (lf 12282290339) (lf 12282290339)) (node (lf 121509793849485) (lf 1103478676466827296) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023655) (lf 127552744783884) (lf 2023655) (lf 2023655)) (node (lf 819749693805658123) (lf 91265371242534) (lf 819749693805658123) (lf 819749693805658123)))) (node (node (node (lf 614411) (lf 126450682724380) (lf 15570763864) (lf 614411)) (node (lf 3959857203) (lf 126456051843126) (lf 3959857203) (lf 3959857203)) (node (lf 1549291054346960968) (lf 134703462678598) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3375389) (lf 738672808166719510) (lf 3375389) (lf 3375389))) (node (node (lf 10256632915856606773254) (lf 11543085096) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1432179320012849182) (lf 9150539933640156676168) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 15504007363) (lf 7453232278088559411208) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 127555698114586) (lf 3547567) (lf 3547567))) (node (node (lf 10625756967207516209168) (lf 1008900880973856812) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15503794375) (lf 1103496267042521096) (lf 15503794375) (lf 15503794375)) (node (lf 15906480301) (lf 7453160222693544607756) (lf 15906480301) (lf 15906480301)) (node (lf 3408241) (lf 765702102512386084) (lf 3408241) (lf 3408241))) (node (node (lf 12550774955) (lf 954868679756480564) (lf 12550774955) (lf 12550774955)) (node (lf 7449731147) (lf 1103492970386636836) (lf 7449731147) (lf 7449731147)) (node (lf 1007725) (lf 7453178241490100633620) (lf 1007725) (lf 1007725)) (node (lf 136347495333895) (lf 101166478983210) (lf 136347495333895) (lf 136347495333895))))) (node (node (node (node (lf 548875) (lf 981901273039798283) (lf 855780692129726512) (lf 548875)) (node (lf 11068532859376786243596) (lf 1117009263874179124) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15034097868) (lf 1103490771766001706) (lf 15034097868) (lf 15034097868)) (node (lf 3227907) (lf 7674611227969055965204) (lf 3227907) (lf 3227907))) (node (node (lf 647185) (lf 900825483422728220) (lf 127556905418820) (lf 647185)) (node (lf 11437512780695877238806) (lf 8043735281518988918842) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305051) (lf 7453115184498247565320) (lf 15101305051) (lf 15101305051)) (node (lf 3522857) (lf 101165136805910) (lf 3522857) (lf 3522857))) (node (node (lf 32437673631771) (lf 918836583665713192) (lf 32437673631771) (lf 32437673631771)) (node (lf 141300197695665) (lf 8486484175180238897236) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808136231) (lf 1071957875511640072) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490125) (lf 7674584212968361459744) (lf 3490125) (lf 3490125))) (node (node (lf 29139809902627) (lf 8265042159511796252716) (lf 29139809902627) (lf 29139809902627)) (node (lf 1044949476249747592) (lf 134705744805900) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 811059) (lf 1044925282898968588) (lf 811059) (lf 811059)) (node (lf 3219847) (lf 909817290588504100) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3489988636) (lf 8191291214212866113584) (lf 4630585349)) (node (lf 8707709976289488486564) (lf 7822257256844736544822) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569875) (lf 936845487771353136) (lf 14698569875) (lf 14698569875)) (node (lf 3326217) (lf 909808493555908628) (lf 3326217) (lf 3326217))) (node (node (lf 5570256915) (lf 1026937269984591900) (lf 1071978764487606360) (lf 5570256915)) (node (lf 136352328261814) (lf 126456320278586) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332689952801) (lf 6493929528659879837704) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260721) (lf 7305631313796454940698) (lf 3260721) (lf 3260721))) (node (node (lf 18143888236565) (lf 1008916274136809512) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 136354072559706) (lf 15235342531) (lf 15235342531)) (node (lf 136904835916005) (lf 8191264170624869285896) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277145) (lf 909828290536620064) (lf 3277145) (lf 3277145))) (node (node (lf 125355869642914) (lf 8486529189186280128556) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928551710789) (lf 1103473178237517846) (lf 59928551710789) (lf 59928551710789)) (node (lf 958549) (lf 127555697999884) (lf 958549) (lf 958549)) (node (lf 123151744991239) (lf 891813892429758502) (lf 123151744991239) (lf 123151744991239)))) (node (node (node (lf 581639) (lf 1008900880973791260) (lf 936857586492899398) (lf 581639)) (node (lf 1450033) (lf 8043735279319965663286) (lf 1450033) (lf 1450033)) (node (lf 14966907031) (lf 134706147819630) (lf 14966907031) (lf 14966907031)) (node (lf 3277077) (lf 7453178242589612261398) (lf 3277077) (lf 3277077))) (node (node (lf 46732801122309) (lf 1117019159478976540) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953559227) (lf 119859653066816) (lf 12953559227) (lf 12953559227)) (node (lf 1153045214564843680) (lf 7674566185375712411656) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522875) (lf 6494019610548032061466) (lf 3522875) (lf 3522875))) (node (node (lf 6375596055) (lf 1026943867054456872) (lf 6375596055) (lf 6375596055)) (node (lf 97926681115943859833552900) (lf 1103466580228128776) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1941613) (lf 7010429357724455305228) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 1044946174962384928) (lf 3514795) (lf 3514795))) (node (node (lf 26940786663461) (lf 864793387331960884) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062970472298815690) (lf 936836691678330912) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1693419988264583256) (lf 6124994653782087483412) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 981879282806915083) (lf 1044946175365038118) (lf 981879282806915083) (lf 981879282806915083)))) (node (node (node (lf 24740957888517) (lf 864791188308672540) (lf 909831583300091966) (lf 24740957888517)) (node (lf 12282388643) (lf 8043645209526441345082) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 936859781422514250) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 7674593214670058078230) (lf 3522845) (lf 3522845))) (node (node (lf 10805764245) (lf 112155286732840) (lf 10805764245) (lf 10805764245)) (node (lf 12819325111) (lf 9150593976835685220424) (lf 12819325111) (lf 12819325111)) (node (lf 1876069) (lf 7453250292487068925960) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 8191210137324945391642) (lf 3227973) (lf 3227973))) (node (node (lf 2617548835) (lf 7084369473998944649260) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453701) (lf 1103512759717183496) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958119) (lf 6493947545257412608012) (lf 1958119) (lf 1958119)) (node (lf 3506545) (lf 7305703376888051138596) (lf 3506545) (lf 3506545))) (node (node (lf 12550774955) (lf 1035933474257109044) (lf 12550774955) (lf 12550774955)) (node (lf 1712209) (lf 134705745002532) (lf 1712209) (lf 1712209)) (node (lf 2105565) (lf 7010483405318030360596) (lf 2105565) (lf 2105565)) (node (lf 837769590141796363) (lf 7674755355251759988778) (lf 837769590141796363) (lf 837769590141796363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14227767307) (lf 936845484885573680) (lf 77978150488493595035746308)) (node (lf 130304007577771) (lf 14630469684) (lf 130304007577771) (lf 130304007577771)) (node (lf 5704933443) (lf 134705745051690) (lf 5704933443) (lf 5704933443)) (node (lf 3318163) (lf 7305703368091958116372) (lf 3318163) (lf 3318163))) (node (node (lf 3288473613) (lf 1035933474257109020) (lf 15569977412) (lf 3288473613)) (node (lf 105015777091735) (lf 9150539925943575281722) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305037) (lf 5903624711100845686792) (lf 15101305037) (lf 15101305037)) (node (lf 3260715) (lf 8191210135125922136086) (lf 3260715) (lf 3260715))) (node (node (lf 32437673615379) (lf 1026922976333217832) (lf 32437673615379) (lf 32437673615379)) (node (lf 9445602264933595480224) (lf 9150593983432754987092) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 128108608643271) (lf 1044939576281907208) (lf 128108608643271) (lf 128108608643271)) (node (lf 3244369) (lf 7453232291282698944544) (lf 3244369) (lf 3244369))) (node (node (lf 55528357437477) (lf 8412634126500250615852) (lf 55528357437477) (lf 55528357437477)) (node (lf 50033081294923) (lf 675621316220600340) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007267) (lf 747674509863337996) (lf 2007267) (lf 2007267)) (node (lf 3441021) (lf 127554355396644) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2483200005) (lf 109955994943516) (lf 127555160703024) (lf 2483200005)) (node (lf 8707709976289488437388) (lf 9150422830154240180278) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972254741) (lf 127555160989744) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260685) (lf 7674755343157132083220) (lf 3260685) (lf 3260685))) (node (node (lf 14161191059) (lf 1008926169741606940) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909034) (lf 109964048269376) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1585320401457250336) (lf 8781325793804024987656) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424565) (lf 6125057707475405668378) (lf 3424565) (lf 3424565))) (node (node (lf 1279039888305635348) (lf 1008918473160097832) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55530236715075) (lf 9150621011627589025888) (lf 55530236715075) (lf 55530236715075)) (node (lf 136355080093924) (lf 8191291192222633558024) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440987) (lf 7453340377673756033056) (lf 3440987) (lf 3440987))) (node (node (lf 1368103) (lf 136350985551916) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 1103486372377247766) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007253) (lf 909804095509397516) (lf 2007253) (lf 2007253)) (node (lf 229387) (lf 999900283486847014) (lf 229387) (lf 229387)))) (node (node (node (lf 79791760605864921497911300) (lf 100059182432284) (lf 111063023157322) (lf 79791760605864921497911300)) (node (lf 3288702993) (lf 116560447045686) (lf 3288702993) (lf 3288702993)) (node (lf 135254830104726) (lf 134705745215550) (lf 135254830104726) (lf 135254830104726)) (node (lf 3277079) (lf 6493974572352735019030) (lf 3277079) (lf 3277079))) (node (node (lf 14295408787) (lf 864785690750451752) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 123158187999296) (lf 1564735) (lf 1564735)) (node (lf 6778806339) (lf 828752500516749320) (lf 6778806339) (lf 6778806339)) (node (lf 3309887) (lf 765696604954247194) (lf 3309887) (lf 3309887))) (node (node (lf 53328528793629) (lf 1117018059967332392) (lf 53328528793629) (lf 53328528793629)) (node (lf 56629748359235) (lf 1103478674856214536) (lf 56629748359235) (lf 56629748359235)) (node (lf 7315693645) (lf 7674512144379207122956) (lf 7315693645) (lf 7315693645)) (node (lf 3424613) (lf 1044957170078826528) (lf 3424613) (lf 3424613))) (node (node (lf 1333091880732508196) (lf 981886979388424244) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1062970472097464460) (lf 1103475378200330276) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 136905775456441) (lf 7453160227091591118868) (lf 136905775456441) (lf 136905775456441)) (node (lf 11543085067) (lf 1044949473899970598) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 81000834017446539126980612) (lf 1026920777309929500) (lf 891817185730150462) (lf 81000834017446539126980612)) (node (lf 837769598262853778) (lf 9150449853951027707962) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12765696389844702937114) (lf 999913474740699216) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3277089) (lf 7674611229068567592982) (lf 3277089) (lf 3277089))) (node (node (lf 12416458903) (lf 125351036878888) (lf 12416458903) (lf 12416458903)) (node (lf 175926223028272) (lf 136352864600136) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134604253569890156580) (lf 7305703361494888349704) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3211591) (lf 7453376403172240179226) (lf 3211591) (lf 3211591))) (node (node (lf 3422871587) (lf 100067101294636) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453641) (lf 693631316280950796) (lf 44535120453641) (lf 44535120453641)) (node (lf 202317522370640) (lf 7453178237092054122508) (lf 202317522370640) (lf 202317522370640)) (node (lf 3424627) (lf 1044931881579446308) (lf 3424627) (lf 3424627))) (node (node (lf 1417261) (lf 981894675969933364) (lf 1417261) (lf 1417261)) (node (lf 5436465225) (lf 134702523793446) (lf 5436465225) (lf 5436465225)) (node (lf 2007229) (lf 7674566191972782178324) (lf 2007229) (lf 2007229)) (node (lf 864793387331960843) (lf 936842186887659562) (lf 864793387331960843) (lf 864793387331960843)))))) (node (node (node (node (node (lf 286725) (lf 12482723851) (lf 891813893100847152) (lf 286725)) (node (lf 59926403964941) (lf 1008918473160097844) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510223433) (lf 1103492970520854566) (lf 6510223433) (lf 6510223433)) (node (lf 17249018081) (lf 738671708655091732) (lf 17249018081) (lf 17249018081))) (node (node (lf 13691363460) (lf 918836583665713180) (lf 936853182003937342) (lf 13691363460)) (node (lf 1387172460461588500) (lf 8412616119798322495546) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245066907) (lf 134705745477726) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211559) (lf 7453277321781414592534) (lf 3211559) (lf 3211559))) (node (node (lf 12416458889) (lf 918834384642424872) (lf 12416458889) (lf 12416458889)) (node (lf 106115691389089) (lf 123158993305676) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099008067021611234) (lf 8781442887394336833544) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3162443) (lf 8781559990880253329434) (lf 3162443) (lf 3162443))) (node (node (lf 15235063971) (lf 102266124582956) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852041) (lf 1103478675124649996) (lf 48933703852041) (lf 48933703852041)) (node (lf 974947) (lf 7305631306099873546252) (lf 974947) (lf 974947)) (node (lf 3408249) (lf 7453340379872779288612) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597587) (lf 15033171979) (lf 891809489148756016) (lf 1597587)) (node (lf 97318390243469) (lf 1035953265466703924) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 96765278191664) (lf 14698586323) (lf 14698586323)) (node (lf 3547567) (lf 909828289731313684) (lf 3547567) (lf 3547567))) (node (node (lf 3288604689) (lf 1026930672914726940) (lf 8781587038866296668234) (lf 3288604689)) (node (lf 9076653869361651925142) (lf 119859250413626) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913153249393756454942) (lf 666607517547266056) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440941) (lf 7674755344256643710998) (lf 3440941) (lf 3440941))) (node (node (lf 85232590957989897410068490) (lf 981890277923356712) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5570601027) (lf 136353669906516) (lf 5570601027) (lf 5570601027)) (node (lf 127008828350631) (lf 1071931485487398920) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424597) (lf 828759099197227040) (lf 3424597) (lf 3424597))) (node (node (lf 55528894341157) (lf 8486457131592242069548) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980291) (lf 101165002874900) (lf 13758980291) (lf 13758980291)) (node (lf 2023603) (lf 7453277316283856453644) (lf 2023603) (lf 2023603)) (node (lf 2684583943) (lf 828759099599880230) (lf 2684583943) (lf 2684583943)))) (node (node (node (lf 11074084997) (lf 125351036780572) (lf 127556101013566) (lf 11074084997)) (node (lf 1400999) (lf 105565330604086) (lf 1400999) (lf 1400999)) (node (lf 134155184283858) (lf 111063023394890) (lf 134155184283858) (lf 134155184283858)) (node (lf 3244303) (lf 8191291198819703324692) (lf 3244303) (lf 3244303))) (node (node (lf 1220629) (lf 1026943867054456860) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 8265096213702441074752) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025113761) (lf 6493947543058389352456) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408183) (lf 8781388854094412939290) (lf 3408183) (lf 3408183))) (node (node (lf 2214846487) (lf 1026937269984591912) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 136354743648356) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906463915) (lf 5682263784414951669772) (lf 15906463915) (lf 15906463915)) (node (lf 3244383) (lf 909815090625675296) (lf 3244383) (lf 3244383))) (node (node (lf 88859811120682653817520134) (lf 954863182198259764) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510062301387) (lf 909811795379175450) (lf 121510062301387) (lf 121510062301387)) (node (lf 16712130791) (lf 1044946173620207628) (lf 16712130791) (lf 16712130791)) (node (lf 125351036780555) (lf 855775194571587622) (lf 125351036780555) (lf 125351036780555)))) (node (node (node (lf 106507) (lf 119852807651356) (lf 127557308973136) (lf 106507)) (node (lf 12886352044) (lf 9150593966940080570422) (lf 12886352044) (lf 12886352044)) (node (lf 66526963769429) (lf 16443572292) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244315) (lf 6493992586751244533782) (lf 3244315) (lf 3244315))) (node (node (lf 1252017190627065862) (lf 1026915279751708712) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11732417495893935570974) (lf 7822338331533634011208) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15369789635) (lf 6494001586253917896712) (lf 15369789635) (lf 15369789635)) (node (lf 3473729) (lf 909828290133966874) (lf 3473729) (lf 3473729))) (node (node (lf 10625612834976808796176) (lf 900814488306352172) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12027736546106405347334) (lf 909801899371872264) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1941677) (lf 6124994649384040972300) (lf 1941677) (lf 1941677)) (node (lf 3457383) (lf 1044926384021225508) (lf 3457383) (lf 3457383))) (node (node (lf 1342096881098178570) (lf 12482723892) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 7449747535) (lf 134701180813348) (lf 7449747535) (lf 7449747535)) (node (lf 1153058410180968632) (lf 7010456383720266088468) (lf 1153058410180968632) (lf 1153058410180968632)) (node (lf 116553870114827) (lf 1044931881982099498) (lf 116553870114827) (lf 116553870114827))))) (node (node (node (node (lf 548871) (lf 981896874993221643) (lf 127555698294832) (lf 548871)) (node (lf 11068532859376786292772) (lf 1008922871206674484) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123159329734856) (lf 134705745018918) (lf 123159329734856) (lf 123159329734856)) (node (lf 3162371) (lf 7453232284685629177876) (lf 3162371) (lf 3162371))) (node (node (lf 139275) (lf 1026922976333217820) (lf 936857579513495620) (lf 139275)) (node (lf 65424633159703) (lf 8265060181606887161914) (lf 65424633159703) (lf 65424633159703)) (node (lf 999920078253867162) (lf 5682227753418909384712) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326247) (lf 8781442895090918227990) (lf 3326247) (lf 3326247))) (node (node (lf 101165808402568) (lf 12214255656) (lf 101165808402568) (lf 101165808402568)) (node (lf 106115557171377) (lf 136353133035596) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099008067021611172) (lf 936849886690279432) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3342667) (lf 1071941381092212762) (lf 3342667) (lf 3342667))) (node (node (lf 15235113123) (lf 9150449846254446313516) (lf 15235113123) (lf 15235113123)) (node (lf 128107132035209) (lf 909804098797781004) (lf 128107132035209) (lf 128107132035209)) (node (lf 1007699) (lf 828752500785184780) (lf 1007699) (lf 1007699)) (node (lf 3506553) (lf 936838887815807012) (lf 3506553) (lf 3506553)))) (node (node (node (lf 872488965) (lf 15435874315) (lf 1044946176036126768) (lf 872488965)) (node (lf 103915460010125) (lf 16643981364) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728707) (lf 1103492971191943216) (lf 1728707) (lf 1728707)) (node (lf 3227913) (lf 7453340371076686266388) (lf 3227913) (lf 3227913))) (node (node (lf 1543675923) (lf 1117004865827602460) (lf 127557308186704) (lf 1543675923)) (node (lf 12953526455) (lf 123157785346106) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 6051207670890045292552) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 127553415872534) (lf 3178801) (lf 3178801))) (node (node (lf 14631256219) (lf 12885426216) (lf 14631256219) (lf 14631256219)) (node (lf 97322144410151951708749891) (lf 123159932829786) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9076870068535266394278) (lf 1044943974328483848) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178841) (lf 1044931881311010848) (lf 3178841) (lf 3178841))) (node (node (lf 125905692565667) (lf 8412724198492798189612) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 134705744871444) (lf 1679437) (lf 1679437)) (node (lf 1108019663920054450) (lf 909828289194442764) (lf 1108019663920054450) (lf 1108019663920054450)) (node (lf 102258473926663) (lf 1044931881713664038) (lf 102258473926663) (lf 102258473926663)))) (node (node (node (lf 73735) (lf 94561490010140) (lf 12348751940) (lf 73735)) (node (lf 1958055) (lf 109963377180726) (lf 1958055) (lf 1958055)) (node (lf 14967005383) (lf 16443179096) (lf 14967005383) (lf 14967005383)) (node (lf 3178773) (lf 127553281654804) (lf 3178773) (lf 3178773))) (node (node (lf 29139004465157) (lf 1035953265466703900) (lf 29139004465157) (lf 29139004465157)) (node (lf 855787295844155546) (lf 8265123235300205346880) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1153045214564942032) (lf 693629115311538184) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391803) (lf 7453232287984164061210) (lf 3391803) (lf 3391803))) (node (node (lf 4228112411) (lf 1026940568519524392) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 675614718748180488) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130857723052202) (lf 6272559594774731063308) (lf 130857723052202) (lf 130857723052202)) (node (lf 3408225) (lf 891800693055733792) (lf 3408225) (lf 3408225))) (node (node (lf 127005875298467) (lf 1035927976698888244) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886871693) (lf 134702523744288) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781943) (lf 1071933684510818316) (lf 16577781943) (lf 16577781943)) (node (lf 837764092583575563) (lf 7453376409769309945894) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 1155085) (lf 136347495333916) (lf 130854232637528) (lf 1155085)) (node (lf 3557187603) (lf 136351656640566) (lf 3557187603) (lf 3557187603)) (node (lf 1549304248486494280) (lf 134705745281094) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3391773) (lf 6494001593950499291158) (lf 3391773) (lf 3391773))) (node (node (lf 1237139) (lf 100059182432296) (lf 1237139) (lf 1237139)) (node (lf 106115691405495) (lf 116561655005256) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504007331) (lf 7674593206973476683784) (lf 15504007331) (lf 15504007331)) (node (lf 3457347) (lf 855768596159643674) (lf 3457347) (lf 3457347))) (node (node (lf 15101075617) (lf 1026915279751774252) (lf 15101075617) (lf 15101075617)) (node (lf 15503777987) (lf 936823497538797576) (lf 15503777987) (lf 15503777987)) (node (lf 1957999) (lf 675616915825278988) (lf 1957999) (lf 1957999)) (node (lf 3441009) (lf 1044928583044513828) (lf 3441009) (lf 3441009))) (node (node (lf 1417387) (lf 981890277923356724) (lf 1417387) (lf 1417387)) (node (lf 6375989319) (lf 909817292937314340) (lf 6375989319) (lf 6375989319)) (node (lf 208915397509228) (lf 7674539170375017906196) (lf 208915397509228) (lf 208915397509228)) (node (lf 136347495333899) (lf 7453340383171314171946) (lf 136347495333899) (lf 136347495333899))))) (node (node (node (node (lf 286739) (lf 1008922871206674443) (lf 1044939578966261808) (lf 286739)) (node (lf 97318390292645) (lf 14227767348) (lf 97318390292645) (lf 97318390292645)) (node (lf 15034097864) (lf 909820591069544490) (lf 15034097864) (lf 15034097864)) (node (lf 3252619) (lf 765693306419363860) (lf 3252619) (lf 3252619))) (node (node (lf 9961593097067841011718) (lf 981890277923356700) (lf 114355115524164) (lf 9961593097067841011718)) (node (lf 105015777091763) (lf 8265096210403906191418) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853205) (lf 630578720528236552) (lf 14832853205) (lf 14832853205)) (node (lf 3162411) (lf 127555698081814) (lf 3162411) (lf 3162411))) (node (node (lf 50029859676187) (lf 954865381221548072) (lf 50029859676187) (lf 50029859676187)) (node (lf 141300197630113) (lf 119860995244116) (lf 141300197630113) (lf 141300197630113)) (node (lf 13208400242012121219110) (lf 7453340364479616499720) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539277) (lf 738678305724858400) (lf 3539277) (lf 3539277))) (node (node (lf 55528894275619) (lf 9150485875051465343020) (lf 55528894275619) (lf 55528894275619)) (node (lf 127556839325832) (lf 1103512759985618956) (lf 127556839325832) (lf 127556839325832)) (node (lf 679987) (lf 828753600296828940) (lf 679987) (lf 679987)) (node (lf 3375485) (lf 936838888352776228) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1409392645) (lf 100059182333980) (lf 1044949474571059248) (lf 1409392645)) (node (lf 8707655931444491223180) (lf 8043618185729653817398) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 134701986283568) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 936830091722784788) (lf 3178765) (lf 3178765))) (node (node (lf 10134659219) (lf 1035944469373550620) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 136351925076026) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 7453160220494521352200) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309873) (lf 7453205266386399789082) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236557) (lf 1026930672914726952) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 8486529217773582450784) (lf 14161633475) (lf 14161633475)) (node (lf 128108608659657) (lf 1044946173351772168) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342681) (lf 936849888300892192) (lf 3342681) (lf 3342681))) (node (node (lf 125355399856260) (lf 9150611975841031946284) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 792716005641420822) (lf 42336231399437) (lf 42336231399437)) (node (lf 958517) (lf 7453340366678639755276) (lf 958517) (lf 958517)) (node (lf 123151744991243) (lf 909828290939273254) (lf 123151744991243) (lf 123151744991243)))) (node (node (node (lf 1122313) (lf 1026915279751708700) (lf 108863999901766) (lf 1122313)) (node (lf 35737416605737) (lf 8265096208204882935862) (lf 35737416605737) (lf 35737416605737)) (node (lf 16577519767) (lf 909831586185822270) (lf 16577519767) (lf 16577519767)) (node (lf 3162391) (lf 693636811892932630) (lf 3162391) (lf 3162391))) (node (node (lf 10182836931262867980292) (lf 15435874332) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12685107373) (lf 8412724209487914467392) (lf 12685107373) (lf 12685107373)) (node (lf 1153045214430625952) (lf 720650713075810312) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3162431) (lf 765696603612069914) (lf 3162431) (lf 3162431))) (node (node (lf 6375858207) (lf 1117015860944044072) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115943860034904068) (lf 1103469878763061256) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 893029) (lf 666609715228344332) (lf 893029) (lf 893029)) (node (lf 3539297) (lf 8781559994178788212768) (lf 3539297) (lf 3539297))) (node (node (lf 22542605918217) (lf 900822184887795764) (lf 22542605918217) (lf 22542605918217)) (node (lf 990906280989769868) (lf 87968782680096) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 206716307161204) (lf 6272568606372032331796) (lf 206716307161204) (lf 206716307161204)) (node (lf 1008900880973791243) (lf 8781559997477323096102) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 42334217805837) (lf 900819985864507420) (lf 936853181466968126) (lf 42334217805837)) (node (lf 12282388627) (lf 8265006138411358617658) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 134705745313866) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 747680007421476886) (lf 3178785) (lf 3178785))) (node (node (lf 10134659209) (lf 116553870114856) (lf 10134659209) (lf 10134659209)) (node (lf 105565935583414) (lf 123158724870216) (lf 105565935583414) (lf 105565935583414)) (node (lf 59930162274341) (lf 765686709349597192) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260741) (lf 1044939577489866778) (lf 3260741) (lf 3260741))) (node (node (lf 2885984291) (lf 7527091331768779194412) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964805) (lf 666609718516678668) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449976913) (lf 7010456379322219577356) (lf 7449976913) (lf 7449976913)) (node (lf 3539313) (lf 7453277329477995986980) (lf 3539313) (lf 3539313))) (node (node (lf 1400995) (lf 1116998268757737524) (lf 1400995) (lf 1400995)) (node (lf 44535523156041) (lf 127554355683364) (lf 44535523156041) (lf 44535523156041)) (node (lf 2105533) (lf 720657308803399700) (lf 2105533) (lf 2105533)) (node (lf 1026920777309929483) (lf 909820589123387434) (lf 1026920777309929483) (lf 1026920777309929483))))) (node (node (node (node (lf 1204357) (lf 1008926169741606923) (lf 96762929381424) (lf 1204357)) (node (lf 103915460059301) (lf 1026943867054456884) (lf 103915460059301) (lf 103915460059301)) (node (lf 5704933395) (lf 101166881873968) (lf 5704933395) (lf 5704933395)) (node (lf 3416479) (lf 7453277320681902964756) (lf 3416479) (lf 3416479))) (node (node (lf 5435957261) (lf 1116998268757737500) (lf 130849266401348) (lf 5435957261)) (node (lf 101717107859607) (lf 116560715481146) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804045) (lf 6493920521460625080328) (lf 14832804045) (lf 14832804045)) (node (lf 3309867) (lf 1044939577221431318) (lf 3309867) (lf 3309867))) (node (node (lf 50031738740763) (lf 1116994970222805032) (lf 50031738740763) (lf 50031738740763)) (node (lf 9445602264933327044768) (lf 123159530176596) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407277777095) (lf 891787497708224520) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260753) (lf 7674593220167616217120) (lf 3260753) (lf 3260753))) (node (node (lf 29139809902597) (lf 9150503889449974857772) (lf 29139809902597) (lf 29139809902597)) (node (lf 99739700883462732043010058) (lf 1103473178103300116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007251) (lf 7453250294686092181516) (lf 2007251) (lf 2007251)) (node (lf 3473789) (lf 828755801064947750) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4630683653) (lf 112155286634524) (lf 1071953475720118320) (lf 4630683653)) (node (lf 1450155) (lf 102266795671606) (lf 1450155) (lf 1450155)) (node (lf 12544308436063486623812) (lf 1103512762401538096) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3293453) (lf 909808494495481876) (lf 3293453) (lf 3293453))) (node (node (lf 10403111059) (lf 1026940568519524380) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909018) (lf 8265060184905422045248) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401054597152) (lf 5903651732698609958920) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3473717) (lf 6493992588950267789338) (lf 3473717) (lf 3473717))) (node (node (lf 1279039888305635340) (lf 1026932871938015272) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 46734412128323) (lf 126458870415456) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108541542600) (lf 1044949471886704648) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490139) (lf 7674701306558673305632) (lf 3490139) (lf 3490139))) (node (node (lf 56627600613411) (lf 837769590141796404) (lf 56627600613411) (lf 56627600613411)) (node (lf 12249124497688531386436) (lf 134705744887830) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023543) (lf 7453376395475658784780) (lf 2023543) (lf 2023543)) (node (lf 3489988619) (lf 127555698212902) (lf 3489988619) (lf 3489988619)))) (node (node (node (lf 9740205152082650513412) (lf 102258474123292) (lf 127556906319946) (lf 9740205152082650513412)) (node (lf 35737416572945) (lf 8265123229802647207990) (lf 35737416572945) (lf 35737416572945)) (node (lf 135254024700054) (lf 134703462531140) (lf 135254024700054) (lf 135254024700054)) (node (lf 3293463) (lf 7453205264187376533526) (lf 3293463) (lf 3293463))) (node (node (lf 14295408773) (lf 900814488306286632) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244535) (lf 9150611986836148224064) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913024067) (lf 7453223270889304653832) (lf 6913024067) (lf 6913024067)) (node (lf 3350935) (lf 792718201376342042) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293663) (lf 15301640232) (lf 53330676293663) (lf 53330676293663)) (node (lf 56630151012419) (lf 134702523547656) (lf 56630151012419) (lf 56630151012419)) (node (lf 7315693613) (lf 666609716570521612) (lf 7315693613) (lf 7315693613)) (node (lf 3457381) (lf 6494001601647080685604) (lf 3457381) (lf 3457381))) (node (node (lf 1333091880732508168) (lf 1008908577555300404) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1062970472298815628) (lf 1103478676735262756) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 141303956185273) (lf 7674521155976508391444) (lf 141303956185273) (lf 141303956185273)) (node (lf 100059182432267) (lf 999890383050309670) (lf 100059182432267) (lf 100059182432267)))) (node (node (node (lf 81000834017453136398098442) (lf 1116992771199516700) (lf 7674755366246876266558) (lf 81000834017453136398098442)) (node (lf 29140480991253) (lf 105565599039546) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765696388194831515674) (lf 134705745363024) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195173) (lf 765694405930991638) (lf 3195173) (lf 3195173))) (node (node (lf 12416376969) (lf 136347495333928) (lf 12416376969) (lf 12416376969)) (node (lf 175926223028256) (lf 9150539935839179931724) (lf 175926223028256) (lf 175926223028256)) (node (lf 107598678076771388835266596) (lf 7453277314084833198088) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227975) (lf 7674755346455666966554) (lf 3227975) (lf 3227975))) (node (node (lf 6644129827) (lf 7527109346167288709164) (lf 6644129827) (lf 6644129827)) (node (lf 48933166964745) (lf 693631316683603980) (lf 48933166964745) (lf 48933166964745)) (node (lf 202317522370608) (lf 7674539165976971395084) (lf 202317522370608) (lf 202317522370608)) (node (lf 3473779) (lf 909828290805055524) (lf 3473779) (lf 3473779))) (node (node (lf 26941055131685) (lf 1008916274136809524) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223439) (lf 101166210834470) (lf 6510223439) (lf 6510223439)) (node (lf 1941725) (lf 720657310145576980) (lf 1941725) (lf 1941725)) (node (lf 918836583665713163) (lf 999892582073565226) (lf 918836583665713163) (lf 918836583665713163)))))) (node (node (node (node (node (lf 548869) (lf 12885426187) (lf 909828291610361904) (lf 548869)) (node (lf 26941055082509) (lf 1026932871938015284) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416017) (lf 1103496269055787046) (lf 5436416017) (lf 5436416017)) (node (lf 17249018049) (lf 1044925283435839508) (lf 17249018049) (lf 17249018049))) (node (node (lf 112161729912964) (lf 954865381221548060) (lf 8191291221909447508030) (lf 112161729912964)) (node (lf 1499191) (lf 9150485882748046737466) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 134706148212846) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 7674638250666331865110) (lf 3227943) (lf 3227943))) (node (node (lf 87970997764232) (lf 954863182198259752) (lf 87970997764232) (lf 87970997764232)) (node (lf 141300197744825) (lf 9150611993433217990732) (lf 141300197744825) (lf 141300197744825)) (node (lf 9003074085041039229092) (lf 101164197117960) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195211) (lf 936833390794637338) (lf 3195211) (lf 3195211))) (node (node (lf 12013854883) (lf 7822284272944942678060) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035271) (lf 76974068891660) (lf 128107132035271) (lf 128107132035271)) (node (lf 974931) (lf 7453205258689818394636) (lf 974931) (lf 974931)) (node (lf 3424633) (lf 7674701308757696561188) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597603) (lf 1117018059967332359) (lf 7674755358550294872112) (lf 1597603)) (node (lf 130304007577765) (lf 1117018059967332404) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916739) (lf 1103490772168654896) (lf 14295916739) (lf 14295916739)) (node (lf 3383707) (lf 936849887495585812) (lf 3383707) (lf 3383707))) (node (node (lf 5436088337) (lf 1035937872303685660) (lf 999910174259609674) (lf 5436088337)) (node (lf 9076626847213796245654) (lf 8412724206189379584058) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1576312652513787934) (lf 8781316786604770230280) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3457325) (lf 909809594007109654) (lf 3457325) (lf 3457325))) (node (node (lf 120409073868947) (lf 1008911876090232872) (lf 120409073868947) (lf 120409073868947)) (node (lf 6644342851) (lf 8412724223781565628506) (lf 6644342851) (lf 6644342851)) (node (lf 131407143297191) (lf 7453376393276635529224) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473749) (lf 7453277327278972731424) (lf 3473749) (lf 3473749))) (node (node (lf 55528894275589) (lf 9150539918246993887276) (lf 55528894275589) (lf 55528894275589)) (node (lf 14698520779) (lf 134700107071508) (lf 14698520779) (lf 14698520779)) (node (lf 1859795) (lf 792710506137124876) (lf 1859795) (lf 1859795)) (node (lf 2684583947) (lf 7453277330577507614758) (lf 2684583947) (lf 2684583947)))) (node (node (node (lf 10000375941) (lf 126450682626076) (lf 108863999754308) (lf 10000375941)) (node (lf 1564843) (lf 7822320307239519846454) (lf 1564843) (lf 1564843)) (node (lf 134154714497172) (lf 134703731900490) (lf 134154714497172) (lf 134154714497172)) (node (lf 3260687) (lf 1044949472692011028) (lf 3260687) (lf 3260687))) (node (node (lf 29139004465171) (lf 1035951066443415580) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015911276699) (lf 8412670166292385923136) (lf 105015911276699) (lf 105015911276699)) (node (lf 141302345490593) (lf 693629113969360904) (lf 141302345490593) (lf 141302345490593)) (node (lf 3424567) (lf 6272640667264605274138) (lf 3424567) (lf 3424567))) (node (node (lf 4228128799) (lf 1117009263874179112) (lf 4228128799) (lf 4228128799)) (node (lf 55531042054213) (lf 136354877866086) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040681643) (lf 5903624713299868942348) (lf 16040681643) (lf 16040681643)) (node (lf 3277151) (lf 936836688792551456) (lf 3277151) (lf 3277151))) (node (node (lf 10847144912192706764806) (lf 981884780365135924) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 130306155323595) (lf 1103472079396962336) (lf 130306155323595) (lf 130306155323595)) (node (lf 2040055) (lf 8781559983183671934988) (lf 2040055) (lf 2040055)) (node (lf 327691) (lf 909818389160558630) (lf 327691) (lf 327691)))) (node (node (node (lf 221195) (lf 123151745187868) (lf 1071971072872398928) (lf 221195)) (node (lf 1466419) (lf 123157516910646) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 134706147213380) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277083) (lf 7453223278585886048278) (lf 3277083) (lf 3277083))) (node (node (lf 1252030384766599174) (lf 1035922479140667432) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1432179870104240158) (lf 9150503904843137646664) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 15369789603) (lf 828753600028393480) (lf 15369789603) (lf 15369789603)) (node (lf 3506497) (lf 936849887898239002) (lf 3506497) (lf 3506497))) (node (node (lf 10625756950164884652048) (lf 918828887084269612) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12027736546106338197510) (lf 1103492968507588616) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676941) (lf 6272568601973985820684) (lf 15906676941) (lf 15906676941)) (node (lf 3285391) (lf 7453250307880231714852) (lf 3285391) (lf 3285391))) (node (node (lf 1342104577746755594) (lf 900825483422728244) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 5302214727) (lf 1103490771363348516) (lf 5302214727) (lf 5302214727)) (node (lf 1007707) (lf 693635711039127572) (lf 1007707) (lf 1007707)) (node (lf 119852807651339) (lf 909828291207708714) (lf 119852807651339) (lf 119852807651339))))) (node (node (node (node (lf 155659) (lf 1026932871938015243) (lf 1071957878195994672) (lf 155659)) (node (lf 11068532859376786292748) (lf 1026937269984591924) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 123159329734856) (lf 1103512761730449446) (lf 123159329734856) (lf 123159329734856)) (node (lf 3187075) (lf 7674593213570546450452) (lf 3187075) (lf 3187075))) (node (node (lf 139271) (lf 1116994970222805020) (lf 108857557303364) (lf 139271)) (node (lf 11437512784544503578662) (lf 9150503897146556252218) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253801626) (lf 5903588682303826657288) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3408169) (lf 909828289865531414) (lf 3408169) (lf 3408169))) (node (node (lf 101165808386184) (lf 864793387331960872) (lf 101165808386184) (lf 101165808386184)) (node (lf 106115557105825) (lf 8265123246295321624660) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892455) (lf 101164197281800) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 6493992592248802672672) (lf 3391821) (lf 3391821))) (node (node (lf 8338730055520019054755) (lf 105564659515436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127557309112518) (lf 1103496267310956556) (lf 127557309112518) (lf 127557309112518)) (node (lf 1007667) (lf 7453223273088327909388) (lf 1007667) (lf 1007667)) (node (lf 3539321) (lf 127554355232804) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1409359877) (lf 16643981323) (lf 8781560002974881234992) (lf 1409359877)) (node (lf 130303739076749) (lf 7084387493895012302902) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728659) (lf 909823890007081008) (lf 1728659) (lf 1728659)) (node (lf 3260681) (lf 7674701299961603538964) (lf 3260681) (lf 3260681))) (node (node (lf 1812111379) (lf 13690830876) (lf 1044957173300052048) (lf 1812111379)) (node (lf 16711622839) (lf 9150611983537613340730) (lf 16711622839) (lf 16711622839)) (node (lf 53332690018385) (lf 6124994647185017716744) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211569) (lf 7010483408616565243930) (lf 3211569) (lf 3211569))) (node (node (lf 119859250946194) (lf 918844280247222312) (lf 119859250946194) (lf 119859250946194)) (node (lf 13624729795) (lf 125358956118106) (lf 13624729795) (lf 13624729795)) (node (lf 9076843046387410583718) (lf 7674755336560062316552) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211609) (lf 855785095008075808) (lf 3211609) (lf 3211609))) (node (node (lf 125905692565637) (lf 9150593961442522431532) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 1103469879702585366) (lf 44535388921925) (lf 44535388921925)) (node (lf 991349) (lf 936849886958714892) (lf 991349) (lf 991349)) (node (lf 102258473926667) (lf 855785095410728998) (lf 102258473926667) (lf 102258473926667)))) (node (node (node (lf 188423) (lf 864785690750451740) (lf 15570763844) (lf 188423)) (node (lf 1958079) (lf 8412634131997808754742) (lf 1958079) (lf 1958079)) (node (lf 14161600663) (lf 12349038680) (lf 14161600663) (lf 14161600663)) (node (lf 3195157) (lf 6493947550754970746902) (lf 3195157) (lf 3195157))) (node (node (lf 46731190509573) (lf 1117018059967332380) (lf 46731190509573) (lf 46731190509573)) (node (lf 846779546229620890) (lf 8412697187890150195264) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1013431976714698912) (lf 828750301493461000) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3440955) (lf 7674593216869081333786) (lf 3440955) (lf 3440955))) (node (node (lf 6375596059) (lf 1117012562409111592) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 1103464381204840456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 129757540335786) (lf 6493920523659648335884) (lf 129757540335786) (lf 129757540335786)) (node (lf 3440993) (lf 7674755349754201849888) (lf 3440993) (lf 3440993))) (node (node (lf 15503646887) (lf 1116992771199516724) (lf 15503646887) (lf 15503646887)) (node (lf 121510062301325) (lf 909815093511405600) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023607) (lf 5682272796012252938260) (lf 2023607) (lf 2023607)) (node (lf 918828887084204043) (lf 7674755353052736733222) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 42333143965709) (lf 426012) (lf 127558248497246) (lf 42333143965709)) (node (lf 3959873587) (lf 7379562422871689527354) (lf 3959873587) (lf 3959873587)) (node (lf 1549304248956297288) (lf 1103512763877933126) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3440925) (lf 828753600967917590) (lf 3440925) (lf 3440925))) (node (node (lf 1499287) (lf 102258474123304) (lf 1499287) (lf 1499287)) (node (lf 12953575611) (lf 8265123239698251857992) (lf 12953575611) (lf 12953575611)) (node (lf 1859779) (lf 1044926382142177288) (lf 1859779) (lf 1859779)) (node (lf 3178821) (lf 7453340374375221149722) (lf 3178821) (lf 3178821))) (node (node (lf 15033958561) (lf 1116987273641361452) (lf 15033958561) (lf 15033958561)) (node (lf 126457260597442) (lf 134699301928968) (lf 126457260597442) (lf 126457260597442)) (node (lf 7449927759) (lf 6125012663782550487052) (lf 7449927759) (lf 7449927759)) (node (lf 3457393) (lf 828759099465662500) (lf 3457393) (lf 3457393))) (node (node (lf 102815948431523) (lf 1008911876090232884) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 1103496268921569316) (lf 7449731143) (lf 7449731143)) (node (lf 2105589) (lf 693635712381304852) (lf 2105589) (lf 2105589)) (node (lf 425991) (lf 855777393594843178) (lf 425991) (lf 425991))))) (node (node (node (node (lf 548883) (lf 1026937269984591883) (lf 891809487940780080) (lf 548883)) (node (lf 103915728511147) (lf 1008926169741606964) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728595) (lf 1103492970789290026) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 828759098391920660) (lf 3260675) (lf 3260675))) (node (node (lf 1140957193) (lf 1008911876090232860) (lf 999913472794427460) (lf 1140957193)) (node (lf 101717107957927) (lf 8412670162993851039802) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853197) (lf 5534689829625983565832) (lf 14832853197) (lf 14832853197)) (node (lf 3195179) (lf 7453340372176197894166) (lf 3195179) (lf 3195179))) (node (node (lf 50029725442067) (lf 981886979388424232) (lf 50029725442067) (lf 50029725442067)) (node (lf 7121298999747529801888) (lf 8412724220483030745172) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 13208400238163494748198) (lf 7674701293364533772296) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3178833) (lf 1044925284241145888) (lf 3178833) (lf 3178833))) (node (node (lf 29140078370853) (lf 109962706092076) (lf 29140078370853) (lf 29140078370853)) (node (lf 127557309112456) (lf 675621315817947156) (lf 127557309112456) (lf 127557309112456)) (node (lf 111830139851395718072385586) (lf 7453232280287582666764) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3391869) (lf 1044949473765752868) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2483134469) (lf 102258474024988) (lf 8781587024572645507120) (lf 2483134469)) (node (lf 8707709976289488486540) (lf 8264979114614571089974) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972369477) (lf 96765278355504) (lf 48933972369477) (lf 48933972369477)) (node (lf 3195149) (lf 81369766592532) (lf 3195149) (lf 3195149))) (node (node (lf 10403094675) (lf 1117009263874179100) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 8265042170506912530496) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457315920) (lf 7674521149379438624776) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375413) (lf 7674566195271317061658) (lf 3375413) (lf 3375413))) (node (node (lf 15944730714125) (lf 13422362664) (lf 15944730714125) (lf 15944730714125)) (node (lf 1017928978064261315) (lf 9150612004428334268512) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 136904835915977) (lf 8781559980984648679432) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359067) (lf 101165807894560) (lf 3359067) (lf 3359067))) (node (node (lf 1026915284114751620) (lf 125355869110316) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551710733) (lf 1103478675795738646) (lf 59928551710733) (lf 59928551710733)) (node (lf 2040053) (lf 855760900920426508) (lf 2040053) (lf 2040053)) (node (lf 136347495137287) (lf 936849888703545382) (lf 136347495137287) (lf 136347495137287)))) (node (node (node (lf 9740061023700435124228) (lf 1116987273641295900) (lf 127556637884486) (lf 9740061023700435124228)) (node (lf 3288703017) (lf 8412670160794827784246) (lf 3288703017) (lf 3288703017)) (node (lf 135254830104774) (lf 1103492972131467326) (lf 135254830104774) (lf 135254830104774)) (node (lf 3211543) (lf 8191048005539336503318) (lf 3211543) (lf 3211543))) (node (node (lf 10182981046450943836164) (lf 16643981340) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953559213) (lf 8486511185782886891584) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 1044923083607244808) (lf 1859683) (lf 1859683)) (node (lf 3211583) (lf 7453250302382673575962) (lf 3211583) (lf 3211583))) (node (node (lf 1318945) (lf 15033172008) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1103472077786349576) (lf 1630279) (lf 1630279)) (node (lf 893005) (lf 7305577262904345001996) (lf 893005) (lf 893005)) (node (lf 3375461) (lf 1044949473497317408) (lf 3375461) (lf 3375461))) (node (node (lf 26940786663433) (lf 918836583665713204) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062963875027697804) (lf 134705744969760) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1693419988264583256) (lf 6493929535256949604372) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 1026915279751708679) (lf 936839987864404006) (lf 1026915279751708679) (lf 1026915279751708679)))) (node (node (node (lf 80999653353768227677749252) (lf 981884780365135900) (lf 104459510775870) (lf 80999653353768227677749252)) (node (lf 12550824099) (lf 8412580091001303466042) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844703002698) (lf 134704133767248) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211553) (lf 6494019608349008805910) (lf 3211553) (lf 3211553))) (node (node (lf 12416376981) (lf 119852807651368) (lf 12416376981) (lf 12416376981)) (node (lf 1581121) (lf 125357748158536) (lf 1581121) (lf 1581121)) (node (lf 13134604257418382426180) (lf 828759097586614280) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3342661) (lf 909811792090791962) (lf 3342661) (lf 3342661))) (node (node (lf 6644080675) (lf 8412535047308448284716) (lf 6644080675) (lf 6644080675)) (node (lf 40136939708425) (lf 1103463281961631756) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449747505) (lf 693631312992616460) (lf 7449747505) (lf 7449747505)) (node (lf 3359091) (lf 7674638258362913259556) (lf 3359091) (lf 3359091))) (node (node (lf 1532075) (lf 12885426228) (lf 1532075) (lf 1532075)) (node (lf 53331750412365) (lf 1103512761596231716) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007277) (lf 7305631310497920057364) (lf 2007277) (lf 2007277)) (node (lf 12214255627) (lf 1044946175633473578) (lf 12214255627) (lf 12214255627))))) (node (node (node (node (lf 1335429) (lf 1026940568519524363) (lf 127555160539184) (lf 1335429)) (node (lf 95119232770189) (lf 1035951066443415604) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586627) (lf 134702523875376) (lf 6107586627) (lf 6107586627)) (node (lf 3449251) (lf 7674638249566820237332) (lf 3449251) (lf 3449251))) (node (node (lf 2214731785) (lf 12885426204) (lf 1044946177512521798) (lf 2214731785)) (node (lf 135802102669479) (lf 8265123232001670463546) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 666607516205088776) (lf 1826911) (lf 1826911)) (node (lf 3326251) (lf 909809593067536406) (lf 3326251) (lf 3326251))) (node (node (lf 85231410240267290920763402) (lf 12482723880) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 8486529211176512684116) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 936823494653018120) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342673) (lf 1044926383752790048) (lf 3342673) (lf 3342673))) (node (node (lf 55528894308389) (lf 112161729380396) (lf 55528894308389) (lf 55528894308389)) (node (lf 12175202411205714526218) (lf 1103478675661520916) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2007219) (lf 765688908372852748) (lf 2007219) (lf 2007219)) (node (lf 3506557) (lf 7453250308979743342630) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4630814725) (lf 116553870016540) (lf 909831590682116158) (lf 4630814725)) (node (lf 1450151) (lf 7379562420672666271798) (lf 1450151) (lf 1450151)) (node (lf 12544308436063486623764) (lf 16443179076) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3326221) (lf 1044946174157078548) (lf 3326221) (lf 3326221))) (node (node (lf 12013756563) (lf 1035947767908483100) (lf 12013756563) (lf 12013756563)) (node (lf 11585104749883086422042) (lf 8412634137495366893632) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025212113) (lf 6051225685288554807304) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506485) (lf 7453223280784909303834) (lf 3506485) (lf 3506485))) (node (node (lf 1279038238836817932) (lf 13690830888) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55530505150531) (lf 136354475212896) (lf 55530505150531) (lf 55530505150531)) (node (lf 1117020816129425608) (lf 999873890375893000) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539291) (lf 855771896036704288) (lf 3539291) (lf 3539291))) (node (node (lf 56628540153895) (lf 864791188308672564) (lf 56628540153895) (lf 56628540153895)) (node (lf 12249124497688531386380) (lf 765696607303057434) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8121147495) (lf 7674755338759085572108) (lf 8121147495) (lf 8121147495)) (node (lf 102258474024971) (lf 1071957877524906022) (lf 102258474024971) (lf 102258474024971)))) (node (node (node (lf 9740205152083120300038) (lf 105557411659804) (lf 1071967774337515594) (lf 9740205152083120300038)) (node (lf 4362477609) (lf 8412697182392592056374) (lf 4362477609) (lf 4362477609)) (node (lf 135254830006422) (lf 134704133701700) (lf 135254830006422) (lf 135254830006422)) (node (lf 3326231) (lf 720658409657204758) (lf 3326231) (lf 3326231))) (node (node (lf 116558232961156) (lf 918828887084204072) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356244511) (lf 125357211287616) (lf 35738356244511) (lf 35738356244511)) (node (lf 6913024035) (lf 7674584199774221926408) (lf 6913024035) (lf 6913024035)) (node (lf 3375425) (lf 7453277323980437848090) (lf 3375425) (lf 3375425))) (node (node (lf 53328528777233) (lf 15435874344) (lf 53328528777233) (lf 53328528777233)) (node (lf 12027628456416746422278) (lf 1103486371437723656) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315497005) (lf 8191020978444014092300) (lf 7315497005) (lf 7315497005)) (node (lf 3506533) (lf 828753601907441700) (lf 3506533) (lf 3506533))) (node (node (lf 1333091880732491784) (lf 1026922976333217844) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5436465227) (lf 792723702625468452) (lf 5436465227) (lf 5436465227)) (node (lf 1153058410315284712) (lf 675621313871790100) (lf 1153058410315284712) (lf 1153058410315284712)) (node (lf 102258474123275) (lf 127554489614374) (lf 102258474123275) (lf 102258474123275)))) (node (node (node (lf 81000834017453136196747268) (lf 12214255644) (lf 909831584239665214) (lf 81000834017453136196747268)) (node (lf 1387172460461703204) (lf 7822320309438543102010) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 121510733439131) (lf 1103512764549021776) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227941) (lf 8781415873493153955862) (lf 3227941) (lf 3227941))) (node (node (lf 10805747849) (lf 426024) (lf 10805747849) (lf 10805747849)) (node (lf 175926222913568) (lf 116561923440716) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134604257418382180388) (lf 7674638242969750470664) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3260743) (lf 909811793030365210) (lf 3260743) (lf 3260743))) (node (node (lf 11208532131) (lf 8043618180232095678508) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852101) (lf 1103472078054785036) (lf 48933703852101) (lf 48933703852101)) (node (lf 202317522141232) (lf 693631314334793740) (lf 202317522141232) (lf 202317522141232)) (node (lf 3539315) (lf 936849888569327652) (lf 3539315) (lf 3539315))) (node (node (lf 26941055131661) (lf 1117002666804314164) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 1103486373450989606) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941693) (lf 6493992585651732906004) (lf 1941693) (lf 1941693)) (node (lf 954865381221548043) (lf 127554758049834) (lf 954865381221548043) (lf 954865381221548043)))))))
set_option maxRecDepth 524288 in
private def p34914 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44fc36cc6870f021b6218ed00703ae342a18bc31d0bea0c5a91ecfb524770a2c747523982a21a2a386c6dd0e1948de3c88660a46b019404d8207006e01da919c0ad01c548c61c4845ca45f487c22e522d81ea1172915c17f036948a61b5845ca44f025432387670e8e12928d2d1a503d148960228062a42f02c490b52238712018a910c6470129479e02891e6a43f0e2c0315177a2ee01ea329c7670ca5487617c8164a4370544905521980d203aa90bc28b01c5485637c8628a4271dd437586e905fd48461d68410a41f471c0b447078df61bf63c987068c8b01349074641812a190432287910f0218a437e920f80b2001c1af520d87021022904c14d00ce4822905c28b0d154826058828b01d5481e0f48015023d4816016807aa407466c34c5201812a19148cd805aa3ff08948ba464b8c960252072c04d01c947f605a80dea3f7466c38d51f98402433a8fbc25704b224b28fac641012906e60dc81c28ef31e643bc8596a3e701340ea803100ad0b9615b82e4a3e3466c35851ef809a01648b1d1630c5145f604f914d83ae1a2e026917d0e921a2c0e08015000a45328bec04d0c6219748be51ed809a03a28f5c31123d3089413251e78162052c03482b70516047c8eb91790cc9479619083e122b7006c04a915b0c21478e3a4869c8de71e0437947038dba1c0a8bbd1770129087e024821f23c306040d846438c8602528efd1bd05fd47768ce8164a3b7013404b807700b247668cd8638a3af02c407141e3856e078a8eac06903c5474e07186df03cd474612a82fea39f08fc15551cd847608f411c51cb87f212da8e4c23f04651b363cc86cca38f45e433c51c58ece1a6a8e1c07723831a743a4863ca37f08948c851bd8f0e1b8a8ddc5d5237317b43c287990f2d46de35e86918ee21a42311c6230e5146d6299852ca36707948a8d1510d311ce63cc8738a3630e1c20851af81c61b7e8bc86988d971b2c3d186df235b097c17d5125a24a1b2a3c3c7890f0d192632480948e471e6439151ab8b6a09ac14051078d2a441c130518d82f2463489f462785f6189c36551a984d609fa327c64f0f2618aa8cbc5b504d6465a8d3c1e5234b02548ad8696a3471e4434a51a18082018a8cfc7810d0d467633c919b8f0218b28a1c05103ae450a8ccc04f01c903ae02780eaa32f09fc88c82bca32b1e8c36551938b6a09fc89585d4a28700bc02b46378f2618da867c5970bda433c3bb47578b2e450c3ab51918092020a8c7c06900a205e48bf918d83ca462e34291898f261a5a8c3c05122fd45de32087910c69186e02080828c1f1a0c345860f0c3618a43809176a30b191404a5177a2ee016a8c1c7810df9460634587490e0145fe0bc81c2a2fb015c00180e2a2f7011487046af8f261aba30ac615012945e63c086588c2b19643c0864481d7025432286150cb203aa35ac61b0d6945de0038360a2eb01240d841a18f2219520cec19f12e106660cc81a1033a25b28aac04f22a945ce0278031013e45c602b913d812a44f4314516f8ece199a8b6c0fd08b945ae1238232a2d30a1c17a5149a2921a0a8b3c14b01c5459612582a6a2c7183c32a80e4a2c31e44341515f8f26198a8aec247046d1be63c886f8a2b71e4c32151598cea059a8abc0a502ca025489e8674a2ab02c48a9c0950c8a454630a865901c9453e32d87670d1145360718057229719548a4c7910c51451e33b91458f26193a8a1c7a30eed450630d868a83731a2c04a861b0c9106ce0d9801f037144fe0bc81c08d5b098404a86ad227b1e44320513b808e020a3b7c57d0c4318843b751398042009c0d847958f2a17b289bc3f307a544d61ab845c8e9f11a4202874e8d9316ec24e84448c4b18943645119a2321b2a899c5bb0bc106260c381890b59188e311878ca26303bc153512f823204ea896c49f080a12da895c7850d731e6435c461f8f0e187c37182faa253094c17d5127a1de00a2313c6270dbd449631386df05f9448e17e829122431b7c361c7a30d85447e0df8fd6a23b1c8c3cc874ca237058417e46bb8d760bf430f86e2a2331e8c35b510b850243c62f690f10d75187617e86e10c3a1e5c885511784d206fc147477b8ef6165a392c7890e491cde39b87a30cd5445639e87530da1444e3d18736a22319bc887c7890d75108620c8421069a006c37787910c1944362b18497074e0f4a3a7c5d3096e1e1c3c4874ea217155c2f65109865e0eaa2f2c6050bc9441e3c886aca20b0b5416751038b8e178a36ac7910da9440616b8602a1ff172c1b750fd8dfe43ee3b3865aa1f30dbc290c51b0a4216b287bc55521eb16c427f90f38bda1d6c878c7890f3543be0c181850b5911662e5836f08b143b62e385dea1d716842d3845aa1d3181c2f250e78b8a178a3a0c7910e81439624d83dca1c7263416a8a7aa1c30e3403150df8ad6180a86ec4c50829117e22f85a308b1130e26584c90c0512fe26184bf0c05436e26284aaa1b30e241b750d78712105286ac5ed05f61e5c3cc86e0a1a711dc868c5ed0e6e433e3d18794a19b16bc2ea84f921971e143acc7990eb1432610690c78bda1a9c3b8879ca18b126c30150c3818204aa860c5af08d217622ebc5af0b82175a85fc427085200a285ec55904b2160285dc5e904de0b7415d50b984b2156410650b7837e076a2e9c5af0ba542d620084051605) (ReplayFast.packedGroup 6 0x1e842f647978f3e17b23bfc7970bd91df63ce85ec8eef1e6c2f645978efe165a376c77d0b2d18663bb8596865b1bb4196401b8c32006a30bc6170035184e309801a8c23184400d460d8c1a006a874c09f009a4772873c051227d4046058804f22cd3f560a192388d5f16d48d446958b8e44ca2f2c5b70bc91a1e2db90e68bc716dc87445078b72141a2efc5b70bbd14162dc85048a1b16e428645098b721422285c5b90a15112e2dd844a888f16ec22344458b761112224c5bb089117862db85e2867316dc2f042e5849e3f541f283ef05c9025604a83391f82404434b8f3b1dde3fb462c8c550d3a34543308e2d01ee40fa341d10703c919860eb80a5028605e40338051015e04cc01791430c521e4430686610d061a5400d868724711a7607e903e8d2f03ec81f4687824245fc89f81e509ba107c15c85c323f10ce604a86af0d2e1a7492e83391d9a33246bd8ed71d6a075c03281ff02f2079432d91b28673053419c80510d0e33cc6ce8f210142075c01682f9026a47768ee80568673019c7cf8ceb1e36365c15b80a1026a00b40ff8338a4bb4974903526983f606c292ec0f300d249746f58ecd199235ec0bc81ff03ca18b634c87810c5a496a92ec06901e6053415b926502f207a434c878101f64972933cca1026e324a932c0691b2e38340ff80af026e079c333811e8d2f025434b869d9dbe3e9c7f08067029a0adc0bc81e90d3a1d24334900701f63c9c91c80f71c3948e603380af0266047a34bc6af012a1a5c76b8f9f19e605349038f2105f248e470880f71fcd49862778028a473028409991dd2285481e07d8fe68daf1af4353c7710d4d1a5e3578095240e49843438cc924ca37ac07b8ee48d0f05e4034814d056e1a1c0f486970f261b5c93380f724723cca933c2b7029a48e46fc526199d63b3478d80a1029a0adc17c92611c1a03dc7da5265814205e403491430c521e4434a81e503f607f48c88ebe8d0f01a40bc82b703d21a643c086870c5a184c02880af235e04cc66880a103ae00bc8bf801b00b6143c18f835b06e2498e1b78f4aa4c304cc92fc66302c9481e03486af012a481c0bc80fb01e649743c0869903d20adc772525d8c5a342c712925b8142450a92cc3d10985481e04a80fb1f691abe04a86af240e03f47f352578ad608ca903c0f9240d495692a81350266356292acd87026e37e2929c069056e07a434e87490c7a46bc0018076a40f481c926c0fd1dc9481e0bc9207235e02bc923c0fd01ea3892903c0fd01ea470e79981331c4946ce05282f904c146be034814d056e491c08f46af81fa3ed2331c0690cf619dc3b387930d36198c903465b8d5e1a5a19cd1c303cd025619c80951f8240447778fed1d2e019c0bc86551e76029432d8db503fe04d40f2869d0e9218f403b80351c5a45d6081903e8cb73bbc058814b00ce493c0bc805123651956082903e812b025476f8fa71fc2196c7424095812a19548ba8ed71cf2367404d92511e420be409a814d242e471c0b2517580d205e48ba8e531ad6053415b809b03fe07a434e87490c7a19a474781051cba04d403b8003023d45d60bc806902a20a2c32d8d7b03fe079492686989f9b1a6432cc7810cb2485a32dc28b02a205e40348051056e46ba32acf9f1d9a39c46cb8069029a0adc05881ff03ce1a743a48669023e04d409b8f1b01fe3832172cfcf07123f3204ad17505ca3b5c04a8e788c8f15ac1e94095829a019c0288041242e195432d87910ece19d432392511e42029417c809502d20ff40318ff7071a3fca928c1051fcd0b961728e53051605440bc9251249b1e049268ee4a4a301a434c81e5249f07ec30d524d80a21964919924b820637aa924c1051dc90b960bc806900a2053415b81e90d321a5c3c087930cb21a1c33b86d724920294925828b227e0974172524b9d1e041472e5249829a485c74781051cba0be40b281330206376a90bc14d00a2485a8bad1751d9946360589151809e45428bace710162013c0a68f9f056e45d219cc3391f8240447778d151d2e075c028918d248b02c40a586290f221954072518d814246328e9c0b122c7052c050805122c6450a8c6c057006641ca19cc339231a3e7c6758ecd1ce20adc0a680b1009a45d68a8806903d2079c0b8817503f645d47b0518da31a48f41458e531d0a32d473c8067029a0adc0bc81e90d321a5c3c087930c5a1b5c8e98e5d24730be417351d3814204048e951d7815e376a8e9d1431bb546368eb8cc91dbe394c05081d724710ce619c918d247a474c7d38f9f19d63b346cb8069056e028401681ff03ce1a743a4863d00ee04d409b8f1b2483040470651d385164904729518da31a0ce4033814d23ae3e9c7cf8ceb1ce2365c15b804d016207fc8e951d7829a019c02891d71fc23a1415b8179235f02c48d781e8a3af01440a68067248a0adc0bc81e90d321e0432c8687227e075c8eb8cb4a48b053473c8cf303ae491219ccfc120223bbc7f68d151d2e36d4028806702f2075c05080b1005a07fc0f286990d3a1e043a486130c5a18f400d805b00f60ce4839518d9d9a332476f8d7b1dae01440eb806503fe4632923c66703d14916050868aa48712ac8e2c42b0921199e8e28666a483019c028828b1d0a32d473c8d6b03ae028415b8179005a07a434c87810c5a015a36dc7490db548fe028814d05ca)) (q (ReplayFast.packedGroup 6 0x45ec7a94f5582f207f40f286991e6645e408180fd1bf23f1c72e425b8152002c04a825b1a5e3d54024928503f649dc04352858016096c048817903ca1a648bc92851a154966042925902dd4a160808ca1015e4a127aac179251e3d54650528f99ba07f40f2869922f202440578d0b250b03ec8cc8cb484b703fc12d928500154a361e88086a50b05e40f2869922f2024407c81051c4a3a3c7e3c0af23310b96005817905ca3f1c6c38cd103fe07948f1863d250a08d66c39255046a37e27e3c1791f8e324c0ff81e50d32478c8bc863d250603cc65a928b82964a260589198a507324c933823519413f1e07f810501f236b40ff817903ca1a648bc8fc6846b00d403b4231846a17fc11842e585ca4a0c668928582063cca941c0ff1eab040468542e5801602541728cd11eaa186a93cc1b1030a153a7aac17900a201a40fd918f03ca478c7aa86490296397407e8f329eab15bc1278f548eaf15543a9401b82f207f48c7801b03c90b96005875705ca342a38bc71708114646024822d01050b9665082e503f607f48c88cdca4ef0f448fcc24f0a99477687d9198a32f158c30142e5815e05e40f2869922f203ec1728cb4803705e434c919f0382170c33f865123c60144034801a8eaf493c005817903ca1a648bc81051c4a02bc07c82e51d1d006e01d801b035206ac06b84dd04fa15541a084f708361d5a82fc24f20bd3f1e7128e8f015e0b960a59198801702548cb8f1b23f20b946758fb5014a3f1c6cb800b03fe04d401680f700ee39c431c8fd381624a127e3c2e519d63f4c0ec8f61014a01247e391a983f6020a183c30723513f1e7da8fc71c1a03dc7388fd124ee18a48ee927900b13f1e7b092831f8e3f42943c6b7222611da7e3d1dd005e02bc02c862b228a035c21d8fc6a5073ed40998e0d01ee39c40588fd124ee18a4941800503ca1a64942d17901c94a0e9418059070a3f3a941c049180a020c042822f045a0f3c7e3860307060c1c2ee8059056618a414381a12021499603b800503c9002e0528d9703fe04d492e814300d2383493280af006a01dc31c86350c76194491b91a30cf6035c06a812103ca059c20c86af00161adc382926da226128423b51f9a32e3c6c04a926d23f233aa940c07724fa18e28fcd1f91f6949fe03482610d061ac4002927da336015a93dc143026600bc87451f9814a47e470680f71ce249dc314805724f300cc7e35277816249d60d080e4a4e705d4018927183ca480c02b51f9814a050c099802f00ae43a431482f7034248dc8fc8fd524df0ad417a526da32e3c6c1728094a4d7159411b525d806e05d4920c077247347040f242e59f6a02940a1806901fa39c402780b124723d8491282e522a548e60fe8175246745440f2520d80d207f40ba8682a32f465c6cb81ff013645cc675802d1f6a03ec0808e711c1a052c058813700ee18e4902d179233147e6143829b202239c28fac5ed0dd20bf28cbc095232e1e747068fb5050e0a6c0828e7119d60284017901121f618bc02c8fd123bb0e0c7e351db80ae452c8085197812a30148b98ceb232e07647b08fb51fa60c140248083010a05bc117822d0936180c8d4c5dd0565465e7da917319d6028492080fb1ce200bc057814b22ff015c8bec62922ef06848cc5173820a3ed28b3c0ff02020c728a1c1370f4144fe07e8e78a2671c4c3cb51078d1243ec0715103882a496420850ed8b9e0aaa3d1d17901c51e8605791ae8553439c34490fb20210a8615085a505511e7e8c083608f3b04047da479b80ca45da0dcc0510371108620f84208c1f014c3074799828a45ca22cc45908b5078e03481e28f27028c906479180ca476a3c4c5b722051e060a2923281cb0514072477f828a45f23bdc06524091dc62f491968ed3012c0d8405b809a016a02bc04d00ad0176026805c80b3013402c405f809a017a23dc5e708f511de2f3847689f716c427d44fd8b6213f208fc067023d070602881c080f7019403d407f80ca01fa0f2c06903c904860338120824b019c092436380a60d8a1b0c05306c101de0328076873f01ac1cf435f80a60d7a1b3c05306cd0d9602983648247019c09141c580a207120e4c0510391070e02881c2838f01440e340e7809e039a074c04f01d1038e02780e2873b01ac1ce43a180d60e8203cc06500f101f6032807c850716d414142818b6a0a02142c5b50509110e2d98442888316cc220443f8b6610fa13fc5b504fd07a603481e88bab16bc2ea42bb8bd20aea23ec5e708f911e62f38478857f17a415f42bd8bd20af22ecc5af0bb110f62d9843c83cf01a40f344ff8b6213fa27bc5b109ed13e62d884f88ecf16dc87647658f121dea363c7890d8d1d6e3c4875a8ea71e643bf470f8f321c3a351c7990d4519b63cc866c8c271e0430947318f021cc233fc7810cfd19463c086508e0b1e448fa460d8f221832375c7910e091ba637586e88da71bac36946c18dd61b02355c6eb0d551a4e37586928ce71bac33947518ea61d4239ec7530e791ca63a987288e271d4c38946718ea619c2196c77106591d8e3b887648e231dc4388475d8ee21d7230cc7a30c311d2e3d187628dbb1b743a547358dba1cd238fc6dd0e3d1bde36e86f68e931d243b446818e921a023a3c7670e8d1cce3b387328cf71d9c33d46118f261842378c7930de119f63c9867c8bdb) (ReplayFast.packedGroup 6 0x4062117cbcf012a096c7cf8c171dae33cc02881d701420c1c708804701ee39e40a580b102023c843bf8287063a3fcc34183fb1ece08bc7fb43fba2fa47ca18ec0f71cf23b5c0a580671e061c14314805700663fc2183c0a11dae019c02882db015e00bc1838f21028604cc92d86290c5618bc91b8705228a19ec7ea812101aa035c0b3826b0576106425086d10e7a11da183ced7015e03ec8b18e7884b72f3c04a8f4f02f20fec12d81d303ae33746648d35009208d418e868304ae079466480f7196a01245b3869922f24044143822f860e020c117822d0c051a0e1e78084863b33246508133028602bc33382b5014a2f4465a829b063a1a0a5e8c133028602bc33382b5014a18b40f2825521260592316c699063a45e4143901084b73d3c0bc8bcf012a0b6c12d80a50c5a2f045e28cc9188e37ac07b8e530efe0a245f682011dee00cc02b8629234631cc0f4462d87f6096c7a78bd10c5a03dc02391a917db02940bc81e50d32466c8bc8057000600cc0728e9e8c5b18b40248bed03f6021c1e8927898e70af48ca879498e3491402b4649a4ea18a2003c7050c9618a4381800687f73d3c0bc8051179e02541fd81d303ae33746648d2f009208d40a180a90c910fee7a7817900a22f3c12d80a507f6332477e8c471bd6011c07b8e53028a31ca1fdc25b1e9e2f441fd8047009218b21fdcc7101ee46a40a180a502f201440f283fb0d323f4c7524c71828602940bc805118e231ce8d483fa98e331c463986611c75096e7a78bcf04b6332475a8be902023afc5f680492351311e0bc925b17d218a475f91a3009249da1fdc06903ca1a648c4919b0c860fec02f400780b6001c1af462d97d218b40998e00979f01046238bcf1f4e3b7c7f0805102f2019c0828f27020638748148133015e018c80c8389007a10ec30e9020a13f1bc41d6834e979f2f3c76b81051e42050c08180fd1c223fd473c8133015e3902849d1c7233139067208ff0979f3d3c0bc8bcf020a3ad408180fd1bd6493c72980ad03ca05148a84bcf9e9e05e40288069188e010411a806302060e341c48e3f2152424c84f8133179d3fe621d803d0c393d3e0058ecc988f02546238fa71dbe409c02880671ea604140818f271c3a40a40a180a71e9d3d4e1f2824f205d311e04a8c471f3e3b5c7f9805100ce02a4781810502063c847088ff502863d3e09984b51e971c148ac4f0387ca093c7fc4c478082311c7668efd00a205e4031810501fa3ad47298145249e02a403481e52312190c78183e107163bea623c06900820254005823500a205e4052810301fa49dc0a186990d3646248bc867b188e190a7a2c43b01ad0ff61fe816697a30254005823517a2050c08180f7196a02c402391a91c6705e4919464980d238cc32491e324ed38ce1f2824f1a6d2f46052814302f238cc5b28b6919422f4409980af0cce006c15a8cdd00920c7493b4ea982ce19e4328919f0c26461c26e920c863b050c34d867b063a0592719c179008203f471992769c8300f421d80d722ee1932719c0a50286014403486990d3646248bc867f22de19ec3218c471c8204cc0578fd50bd238cc8cc8e6722f63aa2720d2891bb5311e0a18c47026602bc0b3824f1c820f9425a90aa9c8346647524e3382f207f401d801b0b6a06a2623ce3b07ca093c7204bd1850e0a6c1548cb4979f00f421d80af0c3b0c8406b86530c2d0c7617b82f4846b002c0bc825b03ae0c7430e8d8719a23ccc0ff809b03ca478c31e8103046918760eb81d302f2459c30e8dad1c4a07fc04d8137006a490230ecbcf03ca478c31e8bd10152026c30e8c931b1e45ec6e24bd1820a4a0a5e7c1ff020a324a30ec1051a5d0c760eb81d302f20144034831d19a23c447998f530082018c08180fd22f60e2c6fc8e5d1e9e3d147a580af02962f3a18ec61d03a605e40288069063a3df482e804101fe03e4031917b1c4a3a3c1c59059209202bc0a59051179f02a401e91e48c3b04040eb8179020a03ec65a8ca1015e1874341c25703c918760a5915084b7002c0bc8069012a0b6c12d80a1188e38cc5e78bd11b0e07fc0f2868323c618f430e877aa4e304046d64e33988e096c050800b02f238cc0808dad23a707fc01692709c67311c12d800b1c6603ec5f681ff1ab2474c6b54bed82f2079434c919b17d938ce0bc8dad1c4a07fc92d920303c9311e623825b1c663ccc05080f71cba02c40a58f45006645fa333c11f0cce07a2719cc4704b62fa47888049001605e49428df8988f096c623800a836f43bc0db4c47814205e4719804923224a3c948913b03f649fc0f282f70d32466c02f8c4720b649641c29058a5234a3c719804902f23894942d28524b5483606a920d01ad4a3e7198049020205e45f692858c52468c93bd1a903c938ce5f48f7d17d2040407d8e0123a6399a5f6c0a124b6015c0198e3297d302840fe92728c5b05e402880690c5a07f47008be917da02bc92d802f0c5218ac8b091a30c1a45140e0918703d2137406a80d70b860ae4906c6af08363d5630c86b68c5b02840bc927303ca18b470042e582f2014403481fd241a00ec8c781e50d3219fc8cf8613035606a40e084dd0aaa09a42e182fd0dc21d643bc832509ed096e172809b04b6361c7aa8c929f8f0c841b04f55813604146d6425b85ca02a4048800b04b633447a78f551e22))) (q (q (ReplayFast.packedGroup 6 0x35ac1f892088f3b0104031840b0109079e0b7800b048601a40f38c2b189234543ce8d369893186c020822b010a126c1e941e7801636fc0f38c4584561532617c263062236b430d8d0a985701a46da8dc70f3b0adc0a683e52349079e697861b1b7d006e0058241003633ac7cf8fc103ce365c04b879d005a3b34617862900b218d403c8c491f9e0dc4908479d9d9a079c6cb8135026e3c6c3ce8e0c980b13140b741e7801609046028f9f1d9a3f046228ecd1f3e079c78d8fc1180a006c675809f056e305417b81430cc6059c61786290016019c02c8c2b23d23d82615c371095a01340ba81e92312190c1fc84151f9d3016005824100163b340f38f1b02663834023808303f6006c67591bf1ec23ed47cf81751f82078c34c9179185602c46024c2b81ca301607b8e7083cf006c675800b1f6a3e7c7668c050622132c7e780a3185646fc7b08175056e07a434c919b03cd132e0b7826509961324114822b0c05079e8df8f61006201640f38fcf18930e147e84c45800600148d74c2f856e48dc8d18c2d002a07a2616c2b7029a047a0f3c371180a0c4413282292205006e766800b00363ed46cb8f9f1856079c0818e0c83cf04dc05782b7029a450c08f817102ea19a47b091e3008a49a40f3401b80163b347cf91731e363ed400d8c2b84823f0260cc4e90a9d305e21186c8982b050c92f4bcf86420d7a00dc2b7028601040818e0d015e04cc333817102ea3d8411281b08017006c00590069717143c1b746ed82ce01e4330c6370ced002e00d800b1fcd1926016813521d108d619686ec845f138c2a740958ca218e2005c01b1dca002c0bc8095003608d474f80392091025600d8ee5003636b411a800b003602541178d0b028619240eb8047014a020c0bc806900a207ec0f2918f2312190c2b7905e8c93311462486611c490c7685583f1214d08be18e822f000608d4005801b0c3a050c9278e32845f006c117803d20910c7600d86490c3a002c11a924f06391926020823502860294005817900d2014400d822f015e018c82e838d0716416482491e520a1187607a8e8e863b050c0bc918d03c908be712801b812a0b6c117801b1f4e3b7c7f08c2b185e36940bc861d1e4e050c09a80990c9233f401682bb040a40a45b3831d00b12d9e04c862f0cf643540b246498206369476f8f27026a02643168e1d006a3e9c0a18179015e199c15c82db19ba06848cc80fd1d0918b6101925c8c3b3f8476f8da5020a33f430e81011c3918760bc8137015e00b404b806700a240b407d8e852052052c902863900f20eb430e9027182e104230ec38523dd0aee0168097248101f609b80af005a025c0bc806700a2015c314862b22c2468c306914521ce461c0f281e90b86137410182b92419006e117809500162d9c052801b1dae35ec0bc81ff03ca1a648cd8bcf1dae35ec0bc924b014a04e401a8c2c8037006c03e8d9d005a04d460a8c1903ae050c05282db21d2015c314862b246e18dc8a28077041217b436982bb1c2203dc73c80b10efe42ec08f42bb815e3f5406a826b057501f60bc807d005a3a7a03ec1d7014a2e2c5c686611ab203dc6b580b100fa00cc6dd407d8c92015a00dc01b19e601f489f43fd877201e203ec01b1b3a04d467981031c223fd405881431c81006e0bc814300ce0294028801b03a60ff4015861d1e0631c40ff8135006a079434d918923c619ec321863d02ce01f41fb81031c76438471f461d82f2074c1fe8003028618b430e81ff24651876081861c87fb029474f8c931b8a363c638917b1b7e050c0ab80b11b8212d4849810324aa059a00dc17900a2006c7548f031b7a0ff2781cc93196a00d407b8ca087fb040c1fe803518e13aa600d81791d3e324c638c0fd1ad5006e0bc801b0c5a31c46dec1030056438430e80351c7d187630e8d588c5b02c40a180a5192607fc09a81e50cce0ad43164c71820605e402883fd006a187601e8dba87fb055c92a814300ce02946ac8e3b03fe079434d91890cf60ff4321401b816205e4033815700a23a7c5c58b8d1926040c92a8c711ab2006c6c79225071236ec6e08dbd0876187274fc0a5026a30b2638c2a9051a0a2405881790286019c052815700a2495433385e9185a2e2c6df8d590036370425a8ea8985b07fc9204b67801608bc5b38ed71af63ad40bc81ff0136079434c919b020a2f3e66481d7005a015a5b3c00b045e08d46ce8f21020a33cc0eb809b16ce03ec73c4b67805a31c239ec629060f0684945400b9d9a002c7cf422f812a0b6c5e7822f1f4e3b7c7f08cfd00a205e403383071e4e050c04f8c2d03aa2d9c39e8e8501ee387405781330cce0ae466e8705049e40bc1f883ef2056114c810473d8162027c0a1873d23dd34d68bb8cdd8c9a19d406a816518e709fc35c86e105f530b604f814300ce05e402882db16ce015c314862b246e45848d18705228a439c8c381e904de170c6168e85052203dc3628e1d0e72093c057813301ae40bc306812108360fc423b4c2d816245fa5b3c03320310c1e76f80671fc205e40288c2d01f604047428e1d029602c4017830716ce07547ba902d2322305c8814c47a332453c0e44c17870e408480c832117db46645e8d0fb0c2d2d9e0a580b10e7a45f402e473da0520c761c19018860f014481380a3060e01643148f530e090c1e813825b8702) (ReplayFast.packedGroup 6 0x3ad411ace5301f63b92091c12300fa002c00d82351dde0cf475a82e303aa3afc6bd802d02f20d6402c86290c5618bc8d186f10cf607940fd811b027201d46f5804b0ed206cc01184f301be3bdc21a835486b33bdc1c18efe867b3bbc7728d7b005a05e4188810106b2016431491a3067a07921accee51af600b46f583f706e205e40348051051602b407186570cba43ec308914124420c7c1ac81c917163bea171cd7b005a05e41fd920b00ae07a4729862922c2439c16e8ee501f63ad48748139079d08d67778235028e3ad417181d51d7e47ac77242e385c618a48f983d085c705e48b091a321ce0b8c0f442359dde08d42cbc1d507a346fc75f42359dca482c11a8e52879f03dc6f54235978601a402891bf1d7e49cc8f981fb0c52022438282350b2e3bf41e883cf04ca0c3618686028b2f0f841f18efb08a63c021fbc0fb1ca5079e016838107720164089d1d900f101f603e814d18561a5c3ce407d8246006c03e81d502f2002c08981e7207e36d401683f71e7604d415d81fb20e6046c33c8677233618dc02c807906e20e041d6841120f90fde1888667026e0aec19ec1fb04c9079e005801b024601f40ea811302f201a402882b703d21a6434d918923c6466c8bc916f0cf6190c31e9217067a0fdc2cb81e7185a000c02c837101ee36b4799807902ce0eb41ff84ad081e41620f3c0f703ce36b22cbcd6b1cba00b409a816700b201e425683f906e20eb42078ea487ef49546168003015e01646ac8df906e201e40b383ad07fe12b42078e3a867b006c0bc82b703d21a648bc92170016048c03e81d50226081407981011d1d081619e80fb040a36b219ecd6b2286376a089c113057346fc7c2423586260992089c17900d2014415b81e90d321a6c8c4919b22f245bc33d8643242e08d415c833d185a000c057805902260fdc17b91e906e23c440b384ad07f210547c843f7856e30541aec0f71e65044e6fc8e0102ca0894089433da37e3df4788813301ee380215cd1bf01f63df211ad1bf1ccd046e0b2811385ee099203ec123003605e40348051001601f40708235029a30ac15c8db5005a015c314862b234618dc8a281e90226046c07980790c1a38b406b833d20e50ae60a68c5918aa05e403480510cc644ec71680af005e015c314862b22c2468c306914521ce461c0f484dd0b860ae408980d70836165c3128290846b002c00d812300fa05e4034805106ba0fec0f485e9056e0ae462a8db5005a015c314862b0c5e45843828637228a19ec87391870b8608d471680f31e7604d403c8167075a12b41fb841320f908d691b823487f71a648cd8057006600b46dd435d8016006c091807d07f6198c1ae46498ac6153a20fd12105f50d760bc806900a244ec71680af005e015c31491610e0a18348c3835d20f2090c841845307e242021fdc179056e07a434c91bf233647cc02b80331f1508d605781370c1a048403c80d709ba0d7420f833d046908168a18e2480fb05e403e8e97056e07a434c919b23e6015c733802d0d3901f63ce817904a61a2c1458c5518b201f479d83fb1b6a00b409a8057057608145b343fb8f3a1a2c14580b107f63e1432491e880fb1e74345828b207e02c41fd8f8518b2315432491e91b6a01f4333c1011c59192617b81790cce3a5c15b923f03d248ec34c8311233639748f986491cce1a768df8d6a8ccf0bdc345828b207e0c4479d927b1c5a19246da913b0cc707ec11292731f09048e0058241024519560d09158865b138c28241e7826a3cca091c01b02463bbc66486550c5a35ec9248eb5028e2f145e0817900d2014414581e71bd600d409c8781015a195c32e90fb0c2e18dc8a2918922824884932807901ae0724102833d083613741ae832d0ef918b69248eb502f2186c0fd81e50d3245e43168655a49a394a316c05105161e046f581e782063b92091c01b02f201a4028800b03ce19546158c2f0c5a2d945b48d1519a20adc8d792530cc607a4059820502ce1a6c8c4916f0c861e5493681228c5b094c638869d0c5a30ac0bc8e970162199c15c91751d2e02c479d8c2b1c5a00d469a4c7182f2450c8f38c92985f01b40bc813524aa334479d82b703d21a648bc921701ea397232ac17919ba195468a914323ce31c232ac65502f2450c8f38c2e99bb01b40bc81371892345493382b703d21a648bc921701e632d2624c65502f20adc0f4869922f2485c617c0f901fe376a0f3c01b02f201a4028800b03ce30bc6158c491a2a334415b91e70cc607a465a81670d3646248b786430246128469984531a4e090c1f78d369893006c0bc8c490036337434e8cdd1d2e05e4615918d249e079266ec179235e479c0578c93a48e376c0818e8e985f079c00d8179185e34548d791e7015e31c665a80f3194131266da91af23ce02bc6b580f51ab1311681f8179235e02bc7124c2f803605e46178db5056e07a434c9179242e03e46b54c2f82f2186c0fd81e50d3245e407c8105207e485c747479d829a052c74b41e7803605e400581e70f3a345466882b7026607a4650869922f2485c65a80f71a151e760bc8c2f0f3a36d2617c243188a186a615c14d02863cea3ced255056e03d40f48fcd1ad5079e005824302f201a40288c2f02de079c262879d1a2a34dc69982b7029a0fc48d2479d8016090c0b784c501f21e746da8dc71b86)) (q (ReplayFast.packedGroup 6 0x1b8a6e0c2ed04e20b2a6dfc4d909f136f624c84449b7714e43b34db5884a11126d2c60705620ce26cec32f06dd365e3be86210b01363e13486c104fd361e39487969ad7125421284489a6f1c8c3ac84f70b2210f269ac06500d2083a699c5570eed34be2ab869c9a4f03bc2e784609a2b173c1524d0b8846111a675c5a70a0933761d3831499a31b3c88791aa992707cc8824c7189c6152262cc497074e122a62bc6710f2d31562e780ef08b5312639d8c458e4a10fa617c7850ba530ae3c3843f0b0e174a60ac3a500512fae215848c97870b543014bc1a37a0bf2107c259041d2e2e068813e96d31c54355821096cf07cc2a54b658bda160c2e947a18f2a09ac8ca82be8f3b07cc165476584d60afa34ec06b00ca1a7236fd1b90ba51a7620183be8d2f019c032868382c204f233ac41908f9199e03583eb0e09198e00e81b08cc3125c2484659809606d231ec659029618f232cc6591ca2054c779465982a205340aa8e568c7b053c0a68e9a8c5b0d8490a805a8c3b00d402780990bc61e040d086348bc704e403b45978b7206d2269c4e90a91133e04d83b500721e6a265c03306ee0d841fdd21500b10fe6020808487eb02f409443d18ad60f6a1e7c48521850d7626985f3099d0d6e03b866102cd0d662f185e502dd0a260eb8be902f20134034802f24b602b4314862b0c1a45848d1914521ce461c0f485c305120a2c26e8771057a0364367841b0ec90cf605081d702f2474a18ac42b092612a424542a9816e04a2117c09d00720ee403d422b8ac208ba102c129025a030424541238062016a03ec4f124c1006e19983310b59002e005801b00fa048c1028cf3013e025c7908d9d1dae08ac8df8f66845709041154235a292070a115c1d502e63fb411592071cf108ae1459217229e0702102c12300fa0244102822b02063f9a115cf211dae384405781331fce03f473c8e411fe90816928812380fa024400d800b0552027c051809702462f0c75a8efd1af608146f58047227608ac3418229061e4962102c59704823bbc11a828b015a441c873412380fa0aa404b809f0036002c0918d8724e2081215cc747094d081610282411b6908160bc82b703d21a648bc92170409048e03e82a90146027c00d800b02460ae412083148573075415c913b044a3df45f58f910622132a18ac12300fa0aa404f801b02f20c5479d82b703d21a648bc921706ba397218ac179227607ec0f28699233e439c0798101247a40fa091c00b0482048a15cd1bf1e21048e03e82a9013e006c0bc808d00a2002c0918f3b1bf20adc057802f03d21a648cd919f0c2646fc18f8f1103aa01748c3837106b6143c93141238552006c005812303aa0ae48df8f7c85730ae40bc82b703d21a648bc9217237e03ec733412380fa0aa4046801b0016048c71280af005e0cf481f430f862a0c3c301433d82f2014415b81e90d32466c8cf861300ba461c18f837106b6143c1b79050824703ec051833d011a048c057802f06b20c4462b84ca86b305e402882b703d21a648cd9179233e184c02e9217230e0c7c1b8835b0a1e0dbc75141239c5a048c6ed433d82f241f415b81e90d3245e490b8ea501f64162154c07d0036002c1548cc9067a0904777433d8c5a35ec04c92491d690aa6005824105510b8e2118444845708ac94642a985c60aa400d8359067a342a1acc103207e479c30e42e380360aa41e78d0b018a0b8c61780f506b10f3e081833d81ee0f3a171cc4907a2342a154c01b02f201f415482e3067a0fe41fa8c4487f30fe405791af1b6a026479d43f99bf202646ac43f582f2023402880fd0082018c1fa8e2d1e7641fc05780a720fa0e248398ff920f10fd60bc91e723ae46ba19ec01b0552311400d817905520414171cd150f423282154c17907ea0aa415b81e90d3245e490b82e3067a03f48e143f599ba0f441ac80f91a150d660bc8359079d0f4607d8105079f05e468a8cb5056e485c36f81e886b336b430d81fb03ca1a6481f86591d1d0cf6650813319a10b8e72e81331bb50aa671681331e75048e14582a880fb002c120807c8237106423b407d80fa3f9c03e8ed71fda053400d82e300ce0144005833d03aa3d9c8df8d9d0236048c1ac921701ee39e21acc02d0cae43ec31b862f244201e402c83ad06e20fd42088ff2824704d40808f2082373d9c8df8d9d1dae05340288e11015e04dc1ac92171cf23b5c7b391bf1b3a384409b806701f63c841e781fb023604dc057802d00ce19e433b86752336194431b915f0e0a016406a80d700f2047c09186af0abe0d0c1de87130d7d0f3e016879100ee0dc431a863b0e0a19ec09181671fe612b420a4359805a195c87d8637228a18bc03c80d700b20d0c7f8433d9dae3fb40a6920b1cf20f3c6ce802d00ae18ac31b83f900ee01e42af835900ae18ac8a28629246e05349058e7904a602bc1e880d5023e0b741fb833c87f304dc1ac43cf9fda3b5c0a6920b1cf20f3c1ac43f782e647cc8a481c0879f05349058e79079e02bc01780570c5248dc8b0811f07a20b740e0817102e647fc7b343d181f649ec79043cf81f63c84099835981ee3842171c00b04820b8a19ec6af0dae0832171c07d1fda33cc7f38ed702063844057814d01fa041473c8f211fea04cc720407d8016090403e412387f20fd4376407d80fa3bbc091814702a2) (q (ReplayFast.packedGroup 6 0x47643bd4cc18c4610fa65fc5c7067132ee09c81331af932d6310877c988b31143bb4cb19b0e10f2657c5e70ea532b63ac87530b1613e2654c5c70c0e0ce2653c78f0ba932866f281391ae9327e09981351aa5322e09b8d8a97d338a477481371b6124c64a28939068a24c20c6c18b031a16b25dcc09b014a323a5dac0a101463dda5cdc4af094d2e5e1888264969b3fec11e90308c9f15546df43fb883211e21cdc4ff067b432c2ea432b885a114419985ac858f15f4146c6210f150a261fd835e84b715442b183aa81671cd4319407188ea0e72006c1ff00ee47048ea400b8b5216942d58305050e041408080fb08b6117412782c7048e0a2432785110166002c6648c99198600d4006824b048233046628179013607fc91c807a801b0ed4663400b820a040407d85ab0b4a116c22e8287060a093c16382890c9e16a4123851101660034133814b0162466432b915f169a002c01a825b1941002e2f38247049e01c4146824b00150a360a580b12332195c8a286370dfa096c6fc813701ae01e403f85b30126026c125824119e23394101828d073e0cac906425b829602c40328ca707d6383404d8241193901c6123807119420ed464f40718162052c0328137049609040388cf119e6026c1cd8e0c80e3466432b86372312019403880771c1a07fc1cd8cfc80e301c404d8ce501ab05e40f2400d848e32d464b8cbb196232a401a8137001a436c65b400d87d602741d880790c6a468c375839f0742003400c8667023a07a2059c5a90b4a16ac07d845d050e0c1422d824f048e0404144864f0a2200b404b825b067a03540598b9b07622e5c02c838504823a225cdc2411d092e5e319871f0c5618dc04b802d00f204dc0b78ddf1bc212b41c283e5081102ce12780b30aee39fa059c3f3049e099c16d824b03fe025c0168b971bc2374c0eb80b2972f025c016813716f6387206ac2870512096c19e83050b56169407d845b0c9e0c1412380fb0202099c16d824b0482035486d8e8681ab30146ee8e7b1ce604dc06a433d8b4a16ac07d830508b6091c163833d01f60c14163824f1cb209042bb8e4e84b70a2404b802d0b4a16ac07d845d08b60a1c18282c7049e040412d8b9717360ec41ef824b04822ed4319871f02de12b420483851c023b8a5dac05700b20e1477181d71da12e6e12d85a9060a093c12382c70c9e144478282410aee3b7a5cbc287020216ac2d280fb08b61174144825b060a091c163833c96f7476403b433d980a3b6412582411d9e0cf47704b518ea21e5a12dc097009a01941238305049e16a40a580b12332195c87d915f169a11cc2888c0516a2096c1209221204e0fac81b425b96a200b404b80b10296466487d862f00b2195c31b8065070a2e5c09b80790762090412d4b51812e00b4058814b233243ec317805900ca2d441c28b7b172f0b9471e4b7b805a025c058814b233243ec317805703ae195c31b813700ee07fc1258fa296a300b404b80b10296466487d862f00ae075c32b863716a204dc03b81ff04963e825a8c24b1c1d0b9605183df1c190a2614383050b56169407d824f08ba091c2d4828905ca052c05891990cae457c5a684730a2215425a6d26f024919fe01e8f448a234424162c5630a950b06019802f1aa90a2617283050b56169407d845b020204141259169058a0a1c16382c104820a22160c2c1058a0ad4163824f04822d445a6802b0a222dec0278c99198633346608cc7197e02b403481790876074c0fe91d50d3219fc398861303560cec0b784ad08d52dee050816f095a13145bd81d700ae18a431791a30e662e5c0bc91d503fa3b042bb8ec4972f378c76d8ed507062df621d846a96f73b1c75d81d917d1193e254816e8a233b4c6628ec91dc63b7475e817907060754708805c864b0e0c21d864f00b10a266b88d731a8a32345be8b7b051235ba163c2c705e90b9607d810105ca144419282411ad10c962d285ab01f6116c0828305048232cc19280a3180a3a1a327c64f01ad2d468c8804916990c9607d81050b4a16ac22d8241196600bc1438305048e39dc1258e6d04ce0b6c17a82c1058e393c5a680af00920c940ea8e64864b01a40bc805117722ed402b862922c218348c384dd0b860a443628779064a3a02288c2411bad0b96143830501f6093c080810504ce0b6c125824705ca374c6ea8c971bc2075c05082f5058e373c28880b380ae02cc315451180663762059c06902f201445cb8b9b00ae18a48b091870b86144414886c50ef202cc30883251bb10b96143830505ca0bd206ac02f03ae496c0bc86290c56468c8b09145230e170c14886c50d721b345f481e90d5e035405782bc85cb03ec2d585a508b60c14127810505ca02a40508c05196d0b9616382c1058a0ad42d285ab01f6116c082830505b6092c64582e51cfe05bc26285771cf50b962d585a508b60b945a6c59f02de131c260808321be0212172c5a50b56116c0ab802b0092359c34c919b02de131470e8b4d16a232a46578cad015e074c1724e1da4b6016473983851ce9359e0f48dc502f2398a6b2c3230c2218aa645cc8b1ace359492d81791c2318a48d181e89c1b013c8a94e018aee3c326fcc0ad026e37ae0a592050cca047a6edc1750406475232dc2610cb647526e3c50b0ace15a40454dc582ea07f40f24615828a18540744dc3a21e) (ReplayFast.packedGroup 6 0x1e02350c0970ef51a762b08c708c1f181465f42b1856232a22a2c5130c1d0f3e03380690ec90f0620184b6877f1fc43e7855300d6019403485650ac20efc2f3869d0fa6207c2a281a5069208441e783c08d3b1fc441183bf177e15943e783ad00d601942438089171915162b085650aa6019403487d3103e204c0d28b690a890f3e3558714877f1fc42da85532266154c2f885fd0fe21f3c41183cf00ca01ac34e86a1077e0fcc0b684d48a8b01ac03285530f9e1a7435085650bfa019c034844b1b7a44ec21290c31af615146b843cf8b6a154c4038565079e17b43558d350fb50f3e2a987cf0aca15842fe806700d601945df83cf235e0f0440e86a90ce21eec415813f06920314224881a977f019c0358069178a15145df48238fe21f3c2fe85f10aa601ac03291bb104646a41df51bb8ac215943e785530d421a748d7c7150d5620728d4c3f30999208e38a86ab0aa615942b0881d80ca01a43ed87d5105520560b684d08fab069410846a18f9e17f42a9806b00ca01a42b285610faa208c0d282110d4a1a84354910f22261c4c1e08349102a207422480c505092076033806b082e109423e881c8f9f1f3c2b388108f9f20ac8d485650f9d46a62a9806900ca069410891a58d4a443c35585b504fe163c2f647cf8ac61f3a8c6c271054545fe0cf84f8a2fb1d64347464188760362144c023003a06d2000c6410002004c1445177852e07428bac17f03a1096e12d854aa2e7028430751698b560a9a780c32106c5183e780860ea2cf05e40e450a38096037a645d0a319163ae28b1c499089124be1a48347125d44fe016913e890b03042425159a29e03a28aac04121c1454e2768028a2a30c8c1d7839ca28714741b7513f812e4a02808c0c1091204c232ac14b0caa4042426c56309de0e942a44831906244fc426819f10a944fe0cb819b10d120c64188845034a20ca895c02f0142015a891c5cb0a55441e0f98232a207156c27b51018a26070a874c4190879437e2aa857aa04300d481050cf818a35f2865c61f0bb12d465a884bca157121c0955093828a424a854d0fd06cd428e09c81331afd424e0528e0ca1230bfc25e87510dcd420e2d185ab055542061b98d06a0fb051483cc0ad233141ce8de85d8a0bf096417f505183ae486a81fc5550bd90f6624b83d8a05f04e404c8078a05b00d409b80d6a0571944332502182721bb280cc03501320252803c5a708913fe6145877e9fef081c03d4ff389c21412189c4a50dba197a186c31306193fc60b981c08c47188c2ec4fed8d820a127f3d1990cbe1b742534fe18b5616942304fd39fa634241c190469fa70df41ba8d069f9f175489582809f8342441c190a29f4f0ddc1be909a837305e40dc4f9f850a374c27f4f9186f642521fbc1d507ed3e2e1bc83751a3d34b669683751a453e165b1837516c13df62118dbc9eeb329c6e84f6783aa3dfa7b0c3710a853d4e2c482809e9f13140834f458dfe460c87d9185001e466279dc4e10a0d3b562d385a108b933be76a8cee9e67150c2a084e10a153c9e24384aa9d671ae41424d8586ee412a04ac139012935e66bc8eb3026e36126bcc139026635e2790c423093a112278dc3a70a913c46194839c997b052c8aa4c998f0a323e35c827e991b323464d8c89026a3262646cc8d191e04dc65e4c8d827204cc6464f05834a157427f409580f2025406b4f039df63422780c019000a18b277ec03300b20d3c378862a9c2315747084efb86f60e048234ef78c521be41af4ef38ad2180a777c43d0aaa361a639c26918e53b9635c86e11dc3097c17f44cb8642132a76fc64f1dbb374c13f4ed9885612aa76bc6f106993b560e98d029da71ae41404ecd8e5646aa764c1d703aa3dba3c8c03306ee1e42763c4e10a5d3b160eb90048c8b18bc37f837b0c893b0686c85cf00353afe8a580e88c1f183c0e14ebd829605348914ebba2420bf275ac32106ea0d7a757c173038519a637987088c7702bc09b8120890b1214098400d856e07fc31d811f00060054006463b8cd245bc8f1863b03c6001403b4ea9890e4422752c15101c53a8e025850a9d3f2f042ec4dc185a6370239bc73702793a6e16986029d2f108c747c5cf0b593a1630491009cff164c1414e7b8b9e116a73cc5870b1233ca73bce770eba13e42c285930baa44ac1414e778d7a1e2c1418e758b121752738c555033e0a0c35e86bf0eba1ca427c8591087d399e2aa8463068e34da731c76b0b01397602380869cb3138c1158e5784921522729c3a707b538762708e1c9ca3138c0f6854a87871df438883c29c9f15740cd825504253906129857c9c7f06446bac5b51ae938ce6738fb106ee3eca3b6c75b0ed938b6270836b0a5d389624f84ba9c3b14d42824e11833613fa700c4d90b62433a6fccb51097137ce20584d49bcb1ca421e4de38ab21d4a6f0c1570275376614086c10f1e174a6eac4f91ba71d7435e4dd184d20a026e7c5cb2451360613491929afb12642254d75a1e21aba6b9c6b90d5d35be2e08d698b5e46ea615c5af08ca1e5c3bb87291855359e20c843e99fb373c6a181351ba133ce21f82810e571b043954cf18efa18842bd476f8ede1df2664c77d0eba13da663ccc70ba932862f48752993f328464f8df3026e3602650cca11d5d329e3608ca6998f18943c74cc584d6442a661c02d00b2))))) (q (q (q (ReplayFast.packedGroup 6 0x28c1fb534f83b2074c673534d9a2240340eb8fbca68f173c21782750b594b9e9739346a69703bc62a845f085a0dba898c5cf22614d2654e86af14294ba607782a0a27f343c89f8db08f4316d43d04a59a5d229629a3cafb164a118c59f53459f4a3b2467b400180a60002545c55715154d0e05c80bb0b594cce2168336946f09ac1348a36a37746ec25d4b3b87fe4cca4aac955037e2cea9a0c25f11fd4cfe2338a149d673acc3b5533d8aae365a99dc5cf01de117272cce590ba94ce60df89bca66f155c50553359416155c6b453338686118c84a4f0584be1dba6bdc1a51e0a10ec6bd52838b9614b2501c1a5250527e6501834513f14c0698087948e331bf438c53318b8a181429b85dea2a7119450a4edd9dba13e2275c5cb0b5a13ac8a9532f8e4210fa996c42d09d64942995c5b121a94ca688983faa64f1bac31a53258e561102991c0c508954c863ad864ea5230694948530f834a4c3a98fcdd319514c7629b8766a5234a444b8531b868e2bfa2bec25f0af94c663a986e120bd4c5e32186fd0f9d4c5612f840524254c4e0cb8958a6231aac3b05213a42616023b6c76d0b0147a673391e8a61f09a476f530d8956116a985c6210dc94c262168369066d4c1e12b857ca60b10b42d6530384b21dba980d11308f14bfe0cb89508bc317242f0526784ce499a97ec5670a094bee2018580931309642be48e3a5f6262412f88e2a5f7096412b89268bc30abc2f04df988ca37e297cc5c10ba94bde3c587630a29448e1269122a5eb09a488552f38c1a1bbc1a7450989c214228c6c23d0635434686883fa85db0ab417650ed81de43b2176cdc1048a0bb48c652f18b0e32c25b2cb650d8209fc2c785890dbd4bbe2c7827ea5db2c141a18af4a5d715042824e759cea09fa973d2e7163a11a4576420d84ae0832974ca6508c6292a973c46508ce2bd272cc5bf1455284e72c89ff1442118c5094e59a5ce396423489f8a5cf27f42338a0ca5cb29542338a48a16342b47ac84b321614b8e97082caa10f17042df8a6a8af7100c2bd4e978b5e3a5a7a0d2e3210e12d47a052e3896212bc79e52e184ee09e401442e580d60b92885c5b522152d963c78b64a28f035c8a38166a5bf161c23e4fa79f4e11e296ec5330bc146362e7918ca48b105c2ca9244a5b7099c13f52d9832e09fa96bc5671c3949169228448a5ab065c93c525d8b824972969c75325a31b8417f52cf8ada15f2966c5670a1545fe8bf85830b1e3762647d0cd0f0a164c6474f05834a15641cd8f051dbb162476e52cb85b6187a964c16109714b1e2da866f0ce6443c2f6858f05014b160d2819f11c54b0e2e684ed0b594b060d2819f11d14af62d385a3257945fe2d7917ea57f3edc0eb8d0ca57b073429852bb8b5e1b7a8dec16123794ae62d482caa56f09c441152b5833623fa959c4951b6945fe92e87770b1245fa958d25d0b7e2352957c19712a54ab60628448a55709c417982caa5531254212804b0891363e2da8d8ea54f095486a52a58b6e09c42e485aca5470694949461f8c3e1752950c55d0ea537960cf8c728ebf37943af529f834a067c46d4c2b81a230aa94ec6c1252d4a6e231834708794a660ab835ca52f162413f52958df63ad2949c19712894a460cf88eaa51f1d2c3c1528d89b216fc866528984d2170c30c52858b7e2732894c2db22514a0e0cf88e0a503374c14242a784e217341534489891216b2658c5b31961326605690928baf32642eb4de18ce2378293fc5bf0ba949ee232925ca4f309a413f4fed9fda17b293bd2751671363e6c785eca4eb1194939c0d11cf149c60248084a4df05848fa526d84a608ca7e0c4651cf339e47e052698b2a1102933c19104fd499621981270919498e036823aa4c31afc36087290bda1634220525f9f4e110292ec5b50dbd361e6c38442a4b304ac8825255a1e613e264cc2691931494e27092518b9616b2927d1ab050209a451c524d8b5e16c4513524b880a12f2924cf330a19491e2aa8e96a48b0314140524182ae0bf291fc5b70c0a180a8efd1df0ba548f6077845ea477172c29852398bd233162da8cc49eab09a47aa8dd0a467169c2d08456a45302f40954fc18ba61e1435c87231f81485e64c85d8a41b102c26652098ea61ddc3c2910f1ea61752903c1610281481626c8555199140be817843ea3ff034414251ef8a663fca8f5cd87088147a63b5857aa3cf171c22b51e5a21e0a128f1c25f1095475e7598784a38f03448e351d3885e16b28e3c161238737446e1cdc305fd46f617f91bd0ba9470601081b4a36b17148da51198eca446435751bb8af20bfa8d7cbc10bad46a60d7850aa2ff443c14051778b5e16cc5095151a21e374230ac04f0c2944ce12f8d96a20f171c2d6502f8e560a12816c161027540861c385310a753fde05b80de9f8310fc7d3c59505011e862f487a09d2f46e42ec4e778b82274272cc46308ca27fa729c16116a10d6e04c835a8c8300f43204655813e1952728c0992041191605186449bd710ac62a4d7b8aaa39da69ac09f02cd2e6e1f18b9a995315548bf4c718aca441a5e2c0af20592efe01b8ff697733e9c7e04b8d8bfe39625b4c4971ca5208e2dd8e9687fb02741fe481d816237aa2f1c0350bc5079e04e81e6830f061c8bb47cf87be45423c0c035205d1dee2b28e508e2b02845dc46a9809e) (ReplayFast.packedGroup 6 0x2ec62dc85b70a852dfe917923117e62f8407e8bb1015a41f432b865f228a1cd4a1891a116fe00d409c80d6a8630dc41c6846b096a2fba918c5990b3a48941b8943118a203f45de907d0cbe1cd423584b5246231f2a18d225008a45ec90f8371286203f461f8c4b188612d41f0846b1d6a50ce37c872ca86316642ce845ca45f16642ce8bcd17ae2f1c07e8045245d50be2fc85ef095a1354a17943117ae45ec5e35431a86248948d0806317c22dfc01580fd013204e48a38bb0a85f17e42f784d5095a16e42db803b285e50c48d0854318a22e4c07e80990272451c5de543186e20e342358c510e5a03f40d0907d177950be2dc85b717ae0e342a1542d833e268aa15c19b12d150a62dc85bb162e250c0cf8a0ca84f0dac29d54258aaa13fc3b086c125de43daa11c555191d50861e484109a6f157469b4dc183e63702a0fc49f08ad1e0631b8780a83b0524728541b8df21bbaa0cc38718c9503e2dc85b7281e233aa0bc5b90b6e289c06888cea82b054483c541381464e1a4fcc5b90b7627e45074bc18b822f02a08c8c901a22c6aa07c5b90b7622cc23288c4a74723e406888428db700f49d142e98db60ba2a06c5cd0555502e941923b06d6150aa04c565280f13a42a550459f7a3a541459044a36f46dc9aa5405816e42aa936c2dd21760bec0f0926ca8070b742f490d4a8030aa43304d37834a323a617cd37185d4ffe0f79104a7fb15b42bf53fb833e323a9fcc5e70eed422e1c0901c9ecb422c014476d8eda13fa677c42b25c9338e7b28cef19c53d967b281d703aa3dea7b2cf6503b23eb29fbc25f11c13ca6051809f1e51488602680a1244119660bf8658a7eb4f2c0ec91f0a7e7108c99d53f18b7612543015147815a05148a353ef8bfa180411b466986460e7c334834ea7db010404353eb81ee112a9f4c42318a9122624482cea7cf15940f982cd059616a405f90ab0a9d4f962b3850ca7c70f2472e454587de15129c7c09700b53ac62e181bf271d189e85d82dd0c4d360e2d987529aef35dc09b81331b0535de6bb81391d6137a66f48d56a7c3008403153df9aba37bc09a8dfca7bb379c09a8df49bd337dc09a8de8a7b70dd4190817907de1e7a9ecc375087622829ebc95b11fa069447453d5832e066c513428d851a16029e5c03127951ace33d86b2a7a7075c9c253d1a1de19620fac57303ea152a102c2c904094f3e239812aa3e347c413053cd851603a29e5c1d900ad4f26317873308d54f1e0168058a78b126426a53c384de0af26b8c06900ce35c2907c17503fa196a37bc145241e038a31fc6f70c7d4f062b485049683181426a450789c214cc2834b1f966a2c7c2328b40a77f0fc41f284b6a73b15849ce53bd809e0144149428f85260a3c0278bd0a7770e9c3304edd81de0432647cc8f0b0a3b72647cc8f0ba94ee63028766851f0a3c149815123314ede2d585a508b54ed61e48412a22b445423c53b3814202a466550a587d20f8c1f890a4a76315ac13253af864600fc30b5201809a48020c4c18903a117962f28414a75b054c83c53ab87da3ad29d4c3e11d694e9e1f3832906bd4e96057814302410c9605e90aa861700bc192430186160c0430153a386420dd49d0c43b06994e7e1e4808500420eaa9cec4e30a954e569ca86e0a3d310142aa91e882cb051c0b2539b8142016a5b3c4e916cd4e6616e9390a72f0fbc0b9879ea72b1b349c8539381a237429c8c26b0579059604f8165233a0162146c28d0ba9342667385131a11330666085d2a71f09bc16e828e8f3b0b543ce538d96ce07cc95c4b678aca2d9a9c5c4e9247519161f08644a71315ac8d44c7185aa31c25dfc09b177d2da62b18b688bc702642f1536d89264db29b7c56926dd49362da924c9e8b172430282af06713af60a18ebc87af013c7a24095806a02521eac3d70bfa0f523cfc5130f3e44029c3c381006601629c2c6890c5e4e0e02b8005038532f60338cbca70301148934dc39b8646aa950c5b12541361e2d98d86995b16c4656537f81a246aa888d11123552f065e085d4a6fb152c1228530a6f733347618ef11da239540ea920aa6f32ee46a0537781e20dbc22e508b935e422a9bac0ef18aa4dce2d58d14a6e3168c2d280c2801b026c0064a598b521684152452f8b9a14ba523ca4714b14dbe27381ad0a0d326664c8ae2a27f343c7c0913f03aa3ee2982c5cf26094b2e96590eca6db12a45f5536b8bce17a455251d38b96474a7b5cf6b1fc6369c1018f789ed73dac0fe82071b3d3dae6c881ff1ed54da616e89d0a6cf26bc747c42b1d1d4d9611e82430a954d8e12a81de87fb00e41fe46638046198a541cfd11a62075c8144a7f94fe2a0c2338a9494ff119453f52e5866a0eaa523d2e508d2291a35dc6bb04fd4d86687900b03ae3ee28bbc5b522ed4d7e0779131049634529aecee305f23ae29adc2ab0565408e7ac8d4120763ab43bf8fde99332ad416e8a6c949733fc80d83772045292603583eb1931291e5238a4908ca292a9acc55f127d4d162e689af0b593b262af821299b74d1466d8ec91ebd4d5e12a820aa6ab065c0ed4a7f88d229fa9a7c1970d5d422e2e791d29323264c23289908dbf16bc84386de935f09cc8454995932a26bc23189a6a68b4d3c9a2508b84ea00a27ffcfff21160adc7854f2fa08212d479753539f723e040ea8d0ea6a3)) (q (ReplayFast.packedGroup 6 0x45ec6ad546d8152075c1bd8544a8d7350c2298d5ea8d3351c0a39467849e354a905d20b1a85516ea2d8d50a8cb0be46a95463a3060d92a2dd45b28b151862bb8d62a8b705240a38d5f1aa6516c1258d4aa8bf0ad48ea545b88a6355c07e8c8928b651761278d62a8b70fbc289945b09963552a2dc09f28b303ec6a3545780424382a2ac0fd1aa1514e289832107de0d9a0d4c17503fa06a48ea8cd127213e46a298f911a41514e1b983771a7151460cb8a28a89f2b8455982dd14d551365348adf05ba2ac2a25c98f12f60b744c2544995962b6c2328ae2a88f26ec4d884651351511623289ef08ca034444b54439592227406889f4a88326bc68a543fa87e38ec1da8d5aa87f0ee41d78d58a87b43ec9d7543b81ea50aea158c4ca87316e4915543780420dbaa1ac6572312078aa18c14501d1330e04b8cc2a85b011c06f542b812a2e8aa14c0951901509e5b78095169534462db82b318a1327e70683d7002e0d7a624cf831f7a07546884853993e214a23bc419189211daa0bc0bf0251503e52d8a9d05ba2b2a9efc8f1253e24a2108c55f04214e8e2f48a88a4d30344934910aa6b70584897525188464942988c40309794b16068910a9917322c9ef52a38b5e4b4a6f4c5e902c24b4a6bccd791bd147c609a8166a353460c1b0516b804e009413d5007893a401c9664661804a10c40948660a20b00940f982790456441409383aaa2bb15a48d44f6183e60b546c0c08504712f8e27381ad259909b613680c7050105965b8816518f913f62ae8213262213f21cdc38118c905961bd8c6c812b03142cc859d0736059404a810b18a20c161c5845c812b0e6c04a8be3060a05941cd85b90b3216dc2ce942708b92dfe05180a118610c1604a810516fe0e6c2db8b71177a30e401780ad01420c120b2c095178e04145d88b71005e02541cd85b702ca2f1c5bf8bbd015a105463e80a3060b016431481a1282a039c62d8287060a0aca5f1c5990b3e16dc1208311047e4d6a5bfc165012a0dc45e3810516fe2dc41c2841518f92f8605680e682f705cc0bd827e838b05cc0ea81c4978f16e42db854318a10e6e04a80fb18a22dfc1cd49f988a60e421cdc09501f60e6c04a89f901f603e45ae802f0b7216ec5e381b317c24a8c47a942b141d2f1e17b85fb0bde07ec1318319183e092c0508bfb00b2075c8f84b7f8b7216dc7b049f9812a05940b7439b887630fa0b2c5b90b760e6c5908165073627e4a11839b285927e62dc85bb13f2067c59049f98b7625221cdc1650b7203441cd896b91a2067c425439b82ca034421d85b9284a23420b5c5c11b01059604a816d018a16dc0b2816b0566042c62885f90b3217dc2ce845d08b60e2c26291a1187e0f7421d89f882d7059404a816d02ae27dc2db8a2d0b7628542cc859d08ba119c500836b1cb21e3c374859b0b32167c2fb82fd05b60aac122824d0a95059604a80fb0b7630fc21d8a14812b03142fc85ef0b6e02540878107285210ec1cd816509a203bc159845322ba17e42f784d506e22f8c11f8b7f04862f5c5b88c6d181a321c04f816a82cb031404a810701de50a40b2839b12d616dc0c880c5012a043c2fd85ef0bee0acc131916b063525ae2dc85b712d6119451388fd033625ba4b5c5b911f228740cd896a873750a421d80c5012a041c2dc80ef07362f1a957c55504be1db21cdd4290876031404a8107021e17e42f785b705660e6c268826308a62f8c8aecbb118c92f8e2f785fb28620c6a1cdc0950b6e0594a14843b0b722f8c5108a1d139217041cd4be3818a16dc08782b3087617ec2f785f708ca2f8c131915d06352f8e2db88fd0b722d845f291bf009206d4611817f03ae30025e3c1b317c90c0e96292af135905ae0ea854482cb2f8c0b580c5012a041c2db810f056650a406885f90bde0594a0b8467274613445e38453060650c445553a381a250d4a07819f2745505e06885b72462505aa1ac5b7095a1194a079231833e21220b2c0d102ca16dc46b4165818a041c13485b7021e0acc17b80d301a203842dc85fb0bde119c2e08cc705220b6c18d816504c606ca1cdc55507352f8e062809501de041a0b5d429012a031408780d102d62f1e2f785fb0b6e0acc18d85b90b36098c11f8243281620c4918416596ae2f1c0b28be282d716dc0b5846514d946762c9827e82d7031408780d10b6e0acc083830305ee034c2fc85ef14ce1344229943117622f5c5b88c6d013e0df402c919d02d550c62f785f909aa0dc41278b7f04962f5c5b88c6d181a321c61c809f03ae1512a17c19f0ee150a60628095020e50a407785bb14b550a62dd8a15285250b62db85bb164950a613480c5012a041c14385b7021e0acc07085fb0bde17042ea87850f061ae4361829105b60c6c93c826325474a8c2dc85bb285a23829e4c5b90b6e14ea951c5b90b764a8a918c5b90b6e098c0d9853b17e548be1c38542a2db0c6c159507da7920162810c09f00b12dfe2dc859b0bf617bc2db853b16fe0c6c11f824324752dfe2dc859b0b3216dc127824b2041025604a843b18ca025421d85990b3a2ec41c5916d187d02562dc85990b6e167404a8bcd17ae03f422e838b0a850256a178b7f285212d404a80fd18a2312c1c68bb0812b50a425a85990b3a117483e91a117622e4c63e8bbd0132103c05683ad012941f61c5838918f9) (q (ReplayFast.packedGroup 6 0x54464f4b75a9262dd4122946f1a95000e0018d4a9ff30fbc1ba8ea58642527a6a2c4e30a152de66a68147290d2dd61be8545272d08066ae8d611aa2090c6a78ff923ba32246a28d4729260fcc752805f0c621ad42b68b7516f2093c1248d531a9a46cc1008cf0a3bb43841c6802101fa450c46e845e9ff309346a581d728e232226a2d475191235140eb91dc9a8b3574a4982491ff235343148d4523bb09346a54ff9a8ea322402f8ea5870635526a2d16121ce03ec6a1828b28cd1a26208849b082906e6a3c8d4681c7159411d40c182623512002c02501da350c0028d570182351407183ef07da0f9c1f08d631abe35646ad84870756436c7938d4708160934121824f1a96353c6a988dd1ff23222071c1b91a9600146ab80ed1a86038c7528d630a26003c6a98241048e353c6a6946f230e1a3438191dc81c706e46a580051aae03b46a180ab0122524c6a78689048608f40718d631a9a1974289948c9d4b06e46a580ed1a8602ac12782491aa635340a8828b243106e61228d4d00d208fc6a7949301da350c1258d5302a206e23d1c3771aa907061248d4c837302ac70640c181da04449b88005085e1172002cea519120704287800501da350c0128b7727a6352c1458d53037202440a58d45017e030412382411a9a353c0bc81d703864584314805f06e243e46b041b981da350c00293d31a960a2c6a98ea519121e8c0e0850f0482091c6a78d4d2926075c0dc53d3a9360702752c1c106d6007403147a39d4a1e8c6a94ea5838200140768d430516352c29382450f3d1e8e0e08247049e1e7a344c0ed1a8609046a9823f0516352a0e0c02506de07048a78d5a838303b46a181c102a251620e0c0ed03823224a488d430156466487d862f292d0706012836f07163582002c01d000a07040318c88838307046a79493004a00141b7850f1d4a43ec9e9949c83830094002836f0f46090c11e879e800b3a9487d862f0d1232240028d4b047e353c8a78d5b2926525a002c68919123a9487d862f0cba45041b880050382353c04987a28d133a9432f94750712351c6ad8d5d0d12353c3d1947d848651f20e0cd61070e525c6ad400583ae46a400281c09d4b03b46a180ab01cd1e8e0768d43009e02ac012823f048208f46a58d531a9a054403487a3230a52446ad8ea5229f0e1c6b04ea586de143c752914f22cd51a614381d0a8cb149429485aca8b3354c961c24128fe353a95ec273257a4b0a9e6c3e523094ea60288d4d00d218a43828d51270f354c0a88d43028e51628d4c1d7273544066aa8d5706420f8402983712922090c6b191011a8e08fc11e82411a9635346a98513028e46a4a435181847e352a880cd5707c23554a489475191208fc6a5851309951a263818d550d124ea46ab46899ac2518425a815729220e2c6448d55270e18bc33d9469049e51940b442b9a8ea351c1c688dd1abe05241218d6307e2018c6aa917b1a92143c11f8d4b02e644046ab90d7291612b40e182b90d114406a3a8d4711ba357c0a493cd23024402a38c1d328e235225cbc32107de0dd428783610e0618cc01990211a8e52846a58b9728de353aa50c03306420fbc1ba850f06c21c0c319823f1a9e4f6e0508058972f143ca3a8c891a964f6c0ea8d511a9209045cb82151aa635340bc80fb1a86355414581c923034604a2953db9a9608f46a693db1aa94e5e1228d4a91bb35746b093e11aae51d46a3917b1a9223746a78d55047e090419083750486352c6a98d63028e4e5c9e6d455279a350a46ed17b27c2355c6aa832106ea3544a3a8d47014a094c6a480fd1a860514a4f83ef1ac609341248d4b1a9a08c40e988dca93f0f5c1af48dd83fa2372a4cc021243d4f869f0836f293252766a5949b8a463582a4cd4751a8e52646ad949b293a522c031549d86de143c2298d43028a45646a994910372091c6a6549ba932356c1f28d63228635828acc28b22b2071aa4cd4751a8e114c6a1814506de143c0018d63049e354c14580e9049219746a6948da282459a001d4751a8e350c0a2948d0005525e9c38d54a923028c0539490a92b0dcc5e75493814a0284a48cd4728ea32229e5c0a12795523e32f870306c9185630a8069048a3532a2bc48304b54526191839ea1530f8438d91831d69311e85480e8802b0e249f090d880231a343818f00801f0544027828b001e4614075919f002a0722007c00f0022311a3cfcd6307ca0fbc1f88d5b1aae357c1b6836b09d2096c25484148e0308c40fe81d911b919f60ba81d5038506a68a4805a80071e7c3808d570006523c28790d928ae3582001c6850d12462433e90fb01d2466414580030162354c91282471a92353412081a91a9d523e75792251a911c06289870123bb514c6aa47018dfe1c0487d9141233200540e1479f86e20e246ab8d5506420fbca29879f0dfe00548ee548d9a8605149e6838d1ac14f366aa8063244a522c6a48d5703a6514c6a786ff048243ec9e68d52a91701146a481d31a9e51546a18d51020a351c0a28173004209041b78d530a1e0a2c8ac81c8a9130e2c291836ea90f01a48c25485a292071aa41c1c12292017aa40c1511aa20a746a1547f8aee5172a3ec3e51ac551ee2bb8d5aa8f30c446a854778146016aa3ac1051aa151ce1f78364837301a40dc5471a2f63582a37c1d303ae35846a48c890aee) (ReplayFast.packedGroup 6 0x7cc16a823896ef16d486a4b758692440a499c58b219923762f983dc8f4725440cf931f04fd13ee6e984fa8e9310b41b6845c8e17012c022810a8e032cb450d89510e021c2c7be8b148e1716fc59885c114c216242de858508ce2bc41b580ef1daa1d24347879f165e14d4763870b037626ac12b93548f3f15549fd47498eb21ae465492d9165e26ac385c53527811c064a885bf1662170453085850bb21e143ac86b919522cbc2708701162a3d4c06888c28e0335f495b80c523562a9208ec11d1b52364c0fe8da08d03102c872467d8aaa2ce2325cf91070234aa316c56b0821185610585718dae09fa2a8c5690a1515162b6939c874343c496a432d8ac20cb2186c565281208cc2b68e40851715940f9854e84030e9c32441e98bce07062d990d0837302dc095418d814a461208ec11d1fca080c7bd411d840e07fc7b640c18ac6134a002c4b3094d000e0018d53000a4b0c6ad4003861a000c6a680051ab606e41249460800700146ad81c103720a2c6a580031912075ca49804d00d246148cd8d55000f00cc1c09476800b08040018c8903720a2c6a581d729263554019800524fa1c22002c545000e355c002850f06de0c7c0c68d59038248441cf4005831a35640038d570a8a15c42a882471a9a0a2c6a58179038206e40018c8903ae00148c3868523121bf40f482b508220eb41d08473023a03022b8c1b90516352ca49818d1ab201ac0018c89009a07040eb8d55006645c22a8cd5302a20554a354545800e453c6ab418d800e355c2b880071aae143c1b5828b000e355c0dc82530a8a09446a9832f0382352ca49800516ee43fc0078d43089e0634014802b0a8a354c0038d57038206e4a49828b1a96003c6a184531abe05540018c8903ae01343e391708a8b001c6ab8003191206e41458d4b03ae091c6a68d61070e367428791871aaa45840198629241646a20e0c0071aae07046ad85450aa2358c1f58d590ae3453c6ce41c183720a2c6a59493000632240eb81c123ba354c1f2945c8aa315140dc828b1a96524c0018c8903ae07048ee8d53048e1e7a2a2c1b90516352ca4980031912075c0e091dd28cd07060038d5708a6357c1f183f10382356a003c00319121e8c0038d5b03720a2c6a580031912075ca498545038308046b1400783720a2c6a58003191251b46b181c10516352c0018c89037251b46b194670516352c03483e1000632241bd81b903ae524c0268007061b054446e428b837209346b1947b048a35341268d630372524c0018c8905160dc415c8d49061a35846a883871aae35746aa8b9716e90c361b8824d1ac6524c0018c891ac20e1c6ab8d5507de0c840198ef700b50ae601881d900b618a48d18dc485173584122824d0516355c291836f1b3a0ccc2a8428b800632246aa8377051609146a681b904a60ae48ba87011a910ae60018c891aaa0ddc019828b049a358c1f782451a9a01a41258d5303720ae40ec8d4916ea354215cd49300063224a409200851709346b183ef0372524c0018c890a1e3554019832106ee18b40018c891aaa2e5c6ae41b99a9e46041868d5b1a9e51f46a781b9057235341868d5b2922000c644804d0ae201a48c2919f22ce192c36e86150482354c1458d4308a635745cd8d5e8ae335443408d4e861b353c6b08615047e352c186823d1a9a05e41c384150d1246c40dc8265276207ec2b88685231207922b8c2650006322433e91671a920a1c1118d51247e0aca186cd610c2a0e1c1008d630d1246c41d681b9061a0f1c6ac8d5507d60c8c1cf870b0e9215c230ad1811aae000c6448d5506ee355c30a8d55064208046b183ef0372000c644804d06c2460c12089331aa6351c11e809f16f124ce6ab86150402358c1f781b9048235446a980fb1aaa350c190828b02a2311a46ed45b1a851a0612093868c2b355c6ad83e1000632241bd94910372013411e8d4d1aa209049c39463290d0c365bb830d1aa106e611f8d4b0a1e35840dc82431ac6144c6ab86151b3a1a046ad91b104ca1a241e846819ac2090c6b1823f1a96144c6ab850f0c2a36746ac8003191235541f983eb00660e04a1f866909e614f230ac3711ac2090c6b183871aaa08f40018c890066356ca48823f1a960f9412093a900b106e611f8d4b0a1e35840018c890486358c120823d0a26355c6aa8033037214f46ce822a837335840018c8906e20e1c6ad949107ca4ea481081b8835707540b9803128ee06ac34086308353071401881a88007000c6b043d7a86e018a15cc23d1a9d000e15c8d630006355c1c594992285000ea2a8d430006356ca3a8d47292235741b3c3e1028a0de41b38013193d0ae615c8d4f000651ea1b3c37924310ae61218d631aaa51d46a380031ab60ae403180211aba12d41bf83671aae4f84a44835d12650d9e0018d5b1aba0dfc1f2949128ea351ca2a8d43028a3a9215cc0031ab60e2c8804003a8aa0e3446e80031a9e0ae422f400386ce08046b19455071a018c010948900050d9ea4982011ac60e34a2a8d4328ea351c46e8d5f07e205146ab90e1003e0f5c6aa94530642352c1b3850f28d2185215cc38d057250dc90f49339266522c6a55219828a527a7e3c3e106e63f1a905c3831ab947766a1815124152dd61f78d5d29260df45ba8d4d00d247746a5946f0a8947766ae837d049645d46a9829d1a86)))) (q (q (ReplayFast.packedGroup 6 0x51c0af80eaa5630f64a3d85af05aa17a43a9874d28f20aa424f92b1144621bc96484651ad62852958c5e907b20b54a3d8d75032216bc3ca919502224e4416d87a103c209aca0b82a907ea10ac22e8d6b28fe232c3ae88b908ca518c958547f8b5e1e5c33892c528c204f4951806d28fb094c118547b85aa0aa408883a305ae0f6446b8b3f145a2b8c55a81610b6a17a43cb86711ad64864592547985aa0fd4a3ac42b08b551be46b8a2d156a2c94662c5e91989514e2d78ca113c94e5e1238230a6834fec48f526992c2097c5714e25813201ea6c3c2dd27852af62da80d1248e223a3aec2dd10fd0e8e16a83a30b8e10ac9b684a928a50e8e16a83a307b20b5c3ae89e505ae0b541ec83a30eba18041718a9d0eba29f42fa86010eba22442158d871aae2af26c3c0d1258e163c5488aad0502058481686bf224e05040888751077238942464abd81a216d42f68797258a1b043948269050a49a4528819106923514927475d8bea18043ae4ab7957a0d0c55b475d85c64e5c43785e90eba28542d98a231ac34d046f4475d93d227bc4f585b30efa1d746c389e71b764c744f88d6113e5361e6c1874d0b660d0c1ff84631b0e12f409c83c2a72f0b8c9cb546d9126118c44b53978b6a17a46ab8767272e35d43ca86c3113e25ac425887f0a6650de75888d4a72f09ac2da85e9258a17b488586e9234e51845f5d40f05f90e8e2fa876705aa2fac1d185c7085617ec9dd83f5282e4e5a662c0d119892fae2e385f528de1d9a1ecc5f5286e355c5f584a92566155c1ec946d161951be21593bb07ea0e9ca3a845c87b317ec16b82d5286e2faca37842b07b24eec60285cf07ea0aa4a0b81071d8211721ecc2d5286e173c21585ff27760e9c1fa941707b208842a69477849e093415554758c0217fc1c383d2a8e317fc10b82430a9951be21584e92776505c747546da8d2282a93bd277145151ae5119273163951a658288af24ea2bfa98fc25f080a4c7aa33ca1d10d205844f854638bf651941554beba86e10ac16a860117d60fd473d5461963a058445c545d81a2232aa2dd1112431511e4488a9d24ea2ad2a1bd43705ae155ca2385ff28b22b0aa23c2d50aae4acc2ff9437288e51662719455874e45c29e9c3a30952133420593d2a86f4acc2ab82d505ae50da075c3df01d5514e1fa845aa88f2bfc4578a0b15222944068826905ba0a0435b86b9232a1b849cc82fd022205849b68b04a86f15545848adf08562c844688ab1145229a406893bb249e044435b919527314fbe3008db4a7cf155c2aa8b08a7c3171c34a93eb08b94f4e2158beb07ea11629e3c5a508b94ec614a82f4a75349cc44053a582524db293bcb2124ee23429cbd0f908b94e3e154936ca70f277c54b8aa7111a49d4557537182521242097c0bf025d494606d80dd00513e2e0a18f8a931315644c4520d893648321b3c0a706cd47b60a291ec8cc316ec92843a3874619829aac2d527cd48860349220801b05340064f1187ce3c4299ec3e1292907d627681f49e5302847945261812e4f1a8f8c02d271d45a609993a49ae301946b84b658b6a2d92893c5b324c11f562ae87d49be7126c6f9508f862641e2846c1b3036a06049f7463b8c7640ac5e24f918096449a7c5c09923e10a7e14b829f003534a624d84d50be20f4a68ec5a322d1192e3258f9106fa3e2a325c64b1a3a0e0c1bf8d289a3b42341c28d1c8c97192c8474f039e06414a956d2ad22fd30be1a48465185d4c7e0b09090a603136426f92f2a5a313cc29d52cf81ba111a2bdc5570af54b0e0e6818ea553046498042c7858e1752940c36b0b96108c22b527d8ad62f0a850c5590eed3bce2dc8ef28c97192c85041b7a55206da106c5590419496620884cc88870344221521981a204ea909d27f241f32843c2520b89f2374c86851e99666046446b51dd8b9611725a6c1e1047a2d342628f2aa34f2b2c068889ea303155444c51719cae153a8b5c069234d3cbe7979042a29f198c8515149a2d6006a880c1f9031d434613582829b7f4a046df50cda502193a78dc19f250232a2152d1650549358e7ce82b71f5d358626c8b74988b16cc6224d5f9abe358c6b089a91e36265c29c89b69e370ac413288eb1e3625c27e6c40326793db60b092129ea7365c3a984b525a13c6e279819f1cfe06cc5ef4e7f833e15542d9877d0eee43dc3ae910f087639fc6544d458ac23512752c76b259d358e6b18d609ccf067c6ad4e418bd209bc3bc4d639ac6368612f88ea9b2710ac62c4d638562263a6b0c4ad288d357e23189a88c7f00e41a6863f00f1356e2da877d0bda1d743608d5a9abb15740d287590d72356e8ce84f89ab308042d393ba95932b246abc2af197d35563b382b29aa710941d394010891354627182010ace351449ac21f16d124c61f59148925f24bc49e8931125e0d0c49a492f925e24c26a7c6091d3535361f684b106be50cc2354d4b8df618ac1af809300b1352616e8aba9a8f029417c82b7241d350e1f484b109490c2e057830a80e30fa40384d2b9b3a113c27485ac996305e47e681e299131ddc2c584f6883b07cc882925882bb118c2da8405068e155473391e921ea32c45a8874d277e06540d3841b083a058c0ae915a98af315c8974c47808e02125cdc5631e352e5e124884c89f7067c27d828496f313c410042398aca) (ReplayFast.packedGroup 6 0x884116811f029a20745418bd517a23ff41898e7c97ab3e64735831388ea0fa4189928a97a305d40f18699233645e49e5928b169b32e40828e9295073fd47c98ea702ea50d4945481d81f603e482d814d1a1e0134050906900ce11d41f49226823f422483f8fef029e11d41f484a50e8a1d1c8bc92212516346407c8e98801b17d4300807f09a212b4075800d2112053c08f8e9908be43ac94586770cbe41fc36e879188ea0fa4252411f81f6410a006c5f50c0201fc268811101d60b5416b811f013600349ba8791103a3a4c079906917d211d43ae8888903b32f41f490688f2317d4006860100fe134408881fb150603cc07c905b103a343c8268be90f22415240ec5f500fe03ac2fd8455103a16a4884920d1a552a0e03f80eb08be43ac40ed05b0cef17d42ff8a82801b026c0a682530bea180403f84d1095a03ac2ff810101f6041422f90eb001a19dc359881d15070cbc884920d03da152c2b9836e903b2a0c7538d3124363f4233bceab1a7e41447ee400d81360534122824d0a2219dc3598e4b1ffa04dc00646b380ce11d41f49227197a013465c46779d4e0c7465e411f9b9236c408080fb020a000c6b68c952516028487d8cbd0c5e0fc492d8dcd049a366a03fc07f023e36c47be84c5023e17d440e867682d3029413086b302d119de086810f024303b4a16411f80fe13140338f7d095a03ac08f804d024219dc6c58dfd273e08841168229285a3d447918f151e5602ac7a48175006235949e54677895a131403f811f0242050c04f8677169a35b4945865d22f243ec8a086790c5e05a45e88da7044636448f9823f1b352f4616a82d727960be46c88db7043a092c17a8d9f1b360a1c0eb90e6969b131408f805500fe12b40908677020e01347be80eb05aa0b5c2fa85ff03f64e7c110822d0452311ca168df301562f545a68bd105ea092c1438d571e66408a5e8c04d00ce3a6483f8fef1f1241dc945832302ea00c45e84bd580ce3f8c7bc9029203a3a240ba943d25152d3604f814305f205a49fa86791cd61a6e8bc928a8cef0b5416b80ef01ee0bd40018e31044208b41148e151c0a38840ec8d468243015407582d505ae0314057802f020e03bc22982f50d3604cc04f81210cf219dc8cd915f00b23f543ae907b06ee41da34dc0671e9a3cfc0a68d8b009a4e7c110822d04523d447918f151e563d2419183e702ea02848ad4121828604cc69a411f80fe1314256811f169a1a6c87d928b02412d3625684c500fe047c05782d505ae19e433b917922be4a2c5a6813317aa03bc07e82f5192a34641108c2d19e92f562fa8cb9103a35b234dc4ad098a01fc08f869b02432d340a1813302ce029409080fd1ada08a47444b4d99aa03f472f469b8d36031403f84c5095a17d4070814b020e2d3440e811103f6362c6458167014a369c10b8d9f03c609046db4b4d8296031408884ad169a362c6458167014a369c10b82231b3e05d46c84b4d818a038408385f5103b0fe46f991a0823f03ac08f928b22f243ec33c881d169a040c64a8221045a33d40ba8ce0969b000c110822d1c2a05d4702481d903a047c0a580b1009e019c5ea81031bfa2d34052816697ab32549cf822d1a6233849d78d20969b019c0888c8b273e08b471e8e05275e38da40ec1210206000c1148e20824332541148d0080ff13147be84ad01d60b5416b85f503f6331403f813502863e2c1ad8679006a00b48bc928b023f047c07b81031971047e6ef80fd194901fe036936b098a127c088807f2772355c17a8f3f029a04846458dfd015e00d440e80fd19aa025c03b8635246e047c3aec75d113d207603684c50222322c1f98e5f020e4a2c40e917b0cae0adc78a86371e4648d45a6412181ee040c72f8cd52516195c87d86370c5e048203fc2b301de397c945865721f6457c31b91450c5e01fc0818cd502431a8493083ad1e920ed41bb8f5122123d3203fce5f029602c45ea806d0222322c6fe8121178a00d47a4841900fe0eec1da90d2998b37e46624e7b8b9e4594a204df983f603b479b813502860d6c015803501be38a2662ce93251645e433c8f8b1e6d30ae21186610a3647725f5c3b117d5292675c8e551dfe3b8c5248f0c97d70f7c3cd46df86e2016a09dc13b0cde19ac88791131f4d0f667668d6687470344963921881d717d430082d501d61b7c9b683f5022212a418a82d707460f6421585ff27a6116c73d84cd21d6117c2e581291b3a07b49b2801d070e02142828231032251bc5f5928d14562acca27877097d75134514877115611b7e9c78d7c81d71804215844501d512de9b489e481d70b5c16a83d9074603ac2de85cb0b9e12dc51188cb155a2c7451b85e9258912dea379177096e17a4a2389e4896f12dc44f89f718562b2a25bc4b710de49ec45c44b782c21b7c8fa8465281d03ae1d182d705aa0f64215860101d6123424f93ef28de45dc21584b7144621bc4fb89e5142a05842f48df8896f12dc4658aad198a2c7225bd4470bd212dc3a986e10e9a1e146158acb28c24b245f592e701de373c93f8b22896f224445c85e908ca3a5a075c2d505520e8c07589e5155a35aca2340eba8f616bc16a9479025202ac24382a9093e0fd408883a305ae0f642f48795232a4ac44fb9391100e2b6c44f85af0f2e19c43a9874d1ad62b2ca2491a7243249746ef84b71c7a)) (q (ReplayFast.packedGroup 6 0x9341c3934d125918f61c38504863b117c87591090bfe45c20f4c49f001a03ac16a82d70bea0c7431e8d57113e29f45698acb15c604642338abb08162b0c2ab81e88d67073c974469b913a119c449463d81d60b5424f82d70c7911de08c841908ed1a2e34d86788c7b291444f8a7d13ee2b4c56591a70832046423c91510e750c7624f80eb05aa0b5c30085f509aa055c18e4477a22a4f0a1f5ca2f2726274a18ec89f14fa27dc56991a70277046409d42b78b4e16a476a84e909e2030c1b7802901021a0214fc54f0a9a16a401bc24d21d9003616a82d70bea07ec01b8d57001a0a7c87189d31efa4ea4538429f85ae03ac0068f7d00fd0a5688492e508b9045656489f515a2510c1ec400d83da003430085f5099a13540ab80371aae03bc08a82d501d63df4110831d020a0fac226829f0bfe0a54120824321da16a42a542958c0217d426a8105025a03bc1438295049e11dc16f868b0d660adc70a8e7d19ea3fec31e8fa28d6739546668ed127664532345cee3056e3f8a23bcef1210a38c474c90131a3218f47e242958bea1804266844d09aa04146ab80ef0b9e0a1c2fd8251052a16b423b8d411fbe3c2c7568e4d215a40ec31ec0a3005e075c8ed44778a364e7429d429f81d60b549b5812d05ae17ec14b824b048a072c14f9465049a08fc061802906de0dc423b81af0c7a404c74f92688c7b18f47838ee31db63b0c66680a9057118f615b91e91ff640042ba8e9687d700dc08a80ef0bea355c2e782d501d604b42fd8ed508ba4d1c2d5842d07d643b412281cb039e00a48ae84778a763ffa1f5c03701de3b5408a831d0c0217d400684d5020a355c143815705b6092c127923b05fa1b8437186b90f0e17fc1f583911e6635047cd8fdf26a242b21f5c1910d5e0e443258e5913fd0c762fa8601001a135401b8f7d044203bc2e7810b05ca1174189d37304963472172c2a100420da403142a181de0b94385806100820dbc0e782a105d309049cb4115806e17d4300800d09aa04547be822085cb26bc73d4221820208841208247049644c413a942d214608c2110c10101de17ec52c92e9268e0914a1690a3022f08fc1184115806e17d407582d50c02003426a812d1afa05a40778def1bbe390c94590fb044232940828e28806f18042fa800d09aa133424f82d501d604b416b82f5006e183c08080fb020a35f408a811702d237bc6528ddf1c864a2c87d82218c5e504c71b421d937a21c40688a3282d3279444880d11539045e08b814f05ba3bc48428e991a324a2c87d862f282641da0a7c9d1023f21fc0688a5a822f37bc718875d05ba0464530411580fe04b4538888113a629cc0688def194a377c7218477022e045417240378bea0bd430084d502ae133424f812d006e29f451e89e5156a224413491af0b823764062811e806f055c01b814f05ba46bc8f48ef0829f055c53089d110fe04647788ee90276040408fc0d11afa503a01bc037020235f403fcad313ee2b2c8d383d8806f3ba4821875d02322b4a006c2d501d604b40068ee900fe0b54075812d0452003411181fb02d203bc01b8241023d00de72a8d7f1d8600dc2568eb9048205141ad8099029e322a0b4c2d501d604b4006807f045235fc1118ec3006e12b416b81fb05ea3bc408f8eb9028e0d6c04c8c8b01ee053e081823f26f5047e00682d501d604b403f82171de208a46b88d7f05ae301408080fb020a3c246f78e5508be43ac31e8ccd282a013c33b809722f2047c77f407f85aa03ac096800d00fe03bc72a82871dc612b416b81fb1dd2053c0b48ccd01424fd410e815101d20ba432e421d9dd23bc414c8ed103ae243c3b888f082d304140818eb91bde029405686f6829f0b54075812d001a01fc0778e55050e07ec0a78ccd020a040c75c935d1bde18747788d7f273e093c524414f85aa03ac096800d00fe03bc72a82871dc60b5c050814f1de20a64768877f03ae3ae43458c0502a63c220a7c2d501d604b4006807f01de395402785cf050e0b5c16d815126ba03a460291791e12117c9db90eb055619dc1228eff1db60fa4a43407f85aa03ac096800d1dc612b416b82f51de23ba403f935d180a040407d81051e12117c875863d1bde3954666867720f2013c0508eff22f201ac08fc3e9230901fe16b85f503f601fc6aa811f199a03f408290e10206395475c802b008205446bf8c8b06b5047e0fd80a127ea075c7618ed1043a0934a04917480ff01fc75c810101f604146f78e55199a44ac8a5941480ff051c0b4400d8c0217d403f84d1001a047c07d900b0bea180403f84d1023e03ec07c80f30222088c11481fb047e2fa489f411f829e00342fa860100fe12b407581fb08be43ac33b811f042e08a4111831304420e241e8925886272a0c83f4221822218f41108bd502ea0c4c9458eab1ada32e404b86b28627195c32f91890dba078c3c89088829f003403f84ad01d60b5416b83eb08be43ac33b8241023f40e4814811f1d1100362fa860100fe134425680eb05aa0b5c00683eb08be43ac1898677214e3a9c0a7928b0cbe1b74127831d094d0fae07782f48627091c11083131d56053c1f487910e8e48845a64313848e08840a5928b0cbe43ec36e87910626488469f810520d10c4e1f5824f216508867fe8e7d023f053c189400d8c0217d403f84d1095a03ac0fd800d273e) (q (ReplayFast.packedGroup 6 0x1d3c20282bf1c820c9c25084a3097a05f40af915a83830b5c42f91810bae138c0a7c1910aa1030e01b826f0bd2031430082d70b5e112c4f582bd0d721d4c13f855503223514563403785ba0b5c5e0826f0b820b742e88037198e0a4201bc157050e0314070801b85660422006c0eb05aa0b5c0fd800d003600dc0e0814f0442096c2fa860126d603146be9177053e0adc2e082dd04de0bd406182a1117210ec069812d1dda3af417284d502ae2f02172c4ad07e6102c457855723ea0d6c1e140c3818a35f415b82dd01860af63c292f8856f0b7430085f510de286c50a811908ee4f0c24f86cd09a21b84920429f818a35f45168b2501a2235a12dc14f0036088416e826f038203ac12d8a2d05021adc8ca91e92785096e0a7801b044203ac12d85c105ba17543c286cd278621bc08c8a1a84b717041378fce8443053c16a81c104422ad42e08f7513c9088616a80c51afa05a20a7c03705aa0b5c0758a3d0bea18040a741c1806e03ac16a82d70c0217d40e08a3d029f298443f89d10232053c8d582210d7e3784268414f818a35f40a74221893e2744135887f14c204648d586b72226465423c82bd08323df4a0741c1803603ac0e082dd044221bc50d88ff02321b2c9e1422184de0884425895102324e64367910f05024dfc0628d7d1291088616e93b90442097c63982fb12d61b8c29986c7286d088616e80c30dc246b2061c26f0d721b3414093c3018a04646be80c283834ee400d800d01d60b542fa85ff0382127c9b58aa513ca16d413482211b7614cc5448ab3123e06fc12f825b0aae2a4460b84e3153a05a48b8841905020e64943425b8bda365c349838503b9088655885b5123e067c93c910f05ca1dda0e0d3b90c1e171c07586010bea17fc26689bd03d20e1c22d90eb085a152209dc25f121100de7be8036822f097c42440378bea355c077825b0bd2003430085ff006e22e446b886f0542212c73f88d1022e133422f90eb0c79045e00d884b04be17d46ab88d710de03bc12d85e9027622bc2ab8d75254606440ab8116827717fc340822d1a8900de12d80eb006e030c08c85f51aae0b5409680ef0bd2003409d8a2d142a119c21d84391402088424f847903821cec2ab85550f0e282c51492d71cb1088630085f5099a117c1c38ef8827703ac07785ff0cee006c01b80d1129217d46ab825b01d6030c08c82d7018a03bc24f813b0d5e06440cf8b21022e055c6028ee10dc21b3415b9390822f18042fa85ff09aa154428685a906563b52061cb1501a2286a01bc2d501d604b407785f51aae096c00684ad1126127c01b842f04ea030c9af8101022e088458a8b330e02286c653937e844317a408c813b235628b450a84670382155c5008df3141504ee35b86c122261e3c23c85870832175459241178bd2235c43782a104d6442c6f98557115d00de077811714920b5c16a88930bea355c24f917701d604b412d85e9003612b40ab8c05044228cc01b813b1506286c20c8119255237b42ba8df08443224c16b8c0505aa08849d8829e854322e423388aa844303bc2e785ab08ba042c1508021243e38aa08bc221285a428c17480ef0b9e19541558245022d19562ff85f51aae428c30084d505aa207407785cf0b5611745a685a9052e037c0218333285a03ac096825b050e006c256865505be2f545e8825305f21c546718e611e3e486c66b4bd59be644248b84bd186de143c941824319c63a2c8ac8fac8cab50b485182e90caa3d0a5a6c3871e65195608190a3285a0ba474e8d1b1dea36e409a865495a3093c8764ac983c251f240ec81d04ea4d7a541c26b05021afc338912f166629663808fce946721bc8f18dc28277285409d8b1484b717d46ab825a9107220c6dd89e3863a22324dec1e908bd0cae2fd844d070e0cac87c425b81d60b542fd936b146624744f185b504b603144de8aaf033e0a14360903e84b703bc12d8a48946703bc12d8a331493041c30085f509aa03bc2e780eb0bfe07b452493650a9e4e7c14a82311be64892524c0ef0bf616a476a84e91d8128ce16a85fb137a247c4f28ab105ca4fea4dec4e31efa4d1c8518d448667009401080de85cb155455842b785b60a7e07782d501d604b42e785ff03da0a7c14a83a5056e152c01b85ab137a117212dc0ef0b9e03ac172845d1daa16ac216803703da096a01bc24f006d0b9616a82e5020203bc075812d0bfe28cc19981ed056e44242a6824f053d28ce449844d05ae03bc60285cf01d617ec2ff85ad137a45c24ffc169050926f62e78295065e26bc04090e4912703ac17286010bea17fc0f48677a1d6117c33b917085cb173c0778f7d26be16ac13a845d103a0884172810a903b03bc0848edd0f23010c06f477f86de3b5200dcf7d00351dc616b89f68def14cc34dcac712460c762aa8e6683d303ec268401b85ae2b2c07581e90c0217d426884cd0bf617fc18e85c72772183c07d845f276e43ac1c3801b0a9319dc8a18548863b0b5c16a80eb001a07a456986010bea13440ab81fb063a1a6c37b90e313ea510c897866f221e4dfa37bc46714de279c36ec11901a2516a18ec2d701d607a430085f509a2483418e80ef01f603e457185f50c02133416b82d501d62b4c36e839919de442422b85bd0baa10643c286b90e7211f444f811907d51b760f682d70bfe45c4a38854d2466) (ReplayFast.packedGroup 6 0x64479d88ce864f00dc42485f505ae0b5412d888f05ba045c193862705f6233c0f086e50a6a502431088a90ada10142bf43c38bea180416b82d5006e096c2f3931d0ece14cc1e1883704d60f421e1c5e705aa278c1e18439863a21ea1e8c83b0f4e1e94422855502ba442c991883e87870b7419388a504be101431382fb03c21b94a04862127f90c9e2f3831c84b7179c42f889d0ece14cc0bec8392302399c44c414f8b823f3a01bc25b02fa053c1358037001a03ac2ff91ab0d6e444c8ca832707863f3c2c385bf0e0204643b2847d03c20e6460c8b3c878746ac360878f21810c9e00688cb02fa00dc0a791ab0d821e3c860825b8c020b8c0be8037029e0c9c8d586bf0ce2096c07583d126b60f0a1e8c03702fa096c7e0814f04d617a488591ab0d821e3c450855511660adc93f88b487873f0458a43b78aaa2b1a193c2d704b605f401b860105c63f04565425b84b600340be814f006e03ac8d586c10f1e0c9c1db811915de0adc93f8b28876f05f401b814f23561b043c7825b001a228c15b927f118d0c9e00683b7064e232a1dbc17d006e053c13580eb14b10c9e0be8037029e46ac35b826b0d7e19c488985e9001a1804885813f00da0b8c19383b70cea2c72193c17d006e053c8d586b704d6444c006860105c651a430083d107324b7c7e7425b801a2ce42aa817d029e00dc91c414f829e108c0be82d5001a096c0758a9f0bce00dc17285570d922a320a7c17d05aa003412d80eb153e179c01b85af152a39e453f8327029e2a9c2aa9208829f0b5429a8aa924fe1e1435c84e3029e0a12193c2e50aaa0cb455342e58b5e482212dc2e505aa0b7c01b817d04b611944438327153216fc48a825f23790c9e16a82df006e05f400682e504b6119453f85d1056e24543cf938684b70b5473c888702c2096a172c2df05aa05f401b82d71f8229c212dc25b05fe477c37085891da5096e0b0917f0bb21e343a8825a82fb0b544f2800d01d6174401b85af0bfe17a40be8a1705be283419387210f061e546b38a130aaa287470e82e4864f1804075800d006e0b5c437817d13de0b7c50b8a0d083204642d79113232a19d423c8d870732127c4e483270f0a19b4650813f00da0edc1e88a04864f0f0c193923c8787174450985d8864f0dac172d27f143d0b7e30082e282fb03ac50d82d7006e21bc0be81610ee105f62f485af225e315c33786730ce21c943aa86e7027a27dc17e82ff05ba05f450a93e913a104f62328d66806f09740068037027a07068a98a22827b09740068037027a51ac433413d806e03ac50d82d7006e27dc0e0803704ba28540fd886f0fde033c08c81610bb23a7c3c2878d0f1e0b7c33687390ea21ba409e8675097a0bfc04d8bea854326bc01484f1104509763009322806f0314300844b006e0b5c8d34037838203142d7800d01d6180422582a101a20974172803704de046458893fb128100de15080c5006e180422580d104ba0c9c195c55514ad0c9e15080c50c02112c068825d064e15544a2432781d603140e0860108960a84068825d064e1554588432781de00342ff8327033e49da193c6af0d821e3c19385870ba90c9e35786b72226046488c81e108f211f424f839921d6153a172c5e9053f2c5c18e894284bb0a840688601018a0a7c22581c10b5e09746508785078617fc14f81c10bd203ac30080c5089609746ba819105ca0a842d78ca10f0a0344137811924fe2c4a12ec2a1019a0344075800d0c02031414f844b038200dc0fd8d4503221abc35b86bf0d821ae488986710ea21e3c37083270786058488d82ff05be0cac24f8b151032252408c84a118aa0974341879b082e0edc23e43c3801a0adc93f8b18865705848dd432781a2295448382e982c23b82172c5351e750af67c0900b03a63ee2150c0c5001a1804150844b1196119445c42a18542176215bc5ff1c390a860e0826b0f0a1ae435782e512d50a7e0e0826b01d60a7c15082b701a222ac4618419057a2344172d217057f06446a242bd8c464a6a15bc601018a112c45c80eb0c0203142258b15053e0704150811902c209ac2ec92170f0a1e3c0c8866d0d9a1ba434182bf05fe01b456442a1801a51740068601018a112c58e429f8ba2003430080c508964b9a14ad39505f909be2f48de91aea17b43d08253032219cc0f0823100da1a0a12dc579097908862028e5283830314300844b05aa279416a8037043a0704075800d0ba217ec11080d11112179c55e93871d2e155c44284e3268e15449c481ad182a2e32110c2d50c020b5c06181c105aa221c0068a9502c224548398ee08383180416b82d5018603ac00680c50896070454a8a93110e05842f389150442097c951422185aa00340e080c50c02112c1108555152d088616a8037018a1804225821d01de173c07585fb09c64d1c2a881af035a2e3401483a505290706232888b01a2277201bc601018a112c01b82d502d105f624f85790975030e062888113a603442258a70806f17042d7800d01d60b5c2f4826f006e030ca22817d06e2491c95d85d30aae1e143c187230d8607049de80c901a2033c4f687e113e227a420c90e925ae3904193930113e505f616b800d006e030ca2280eb04de17a42e085af2576174c3c287830f1a1b3439186c30ea24ef40e080c901a2033c4f789ed0fc2279c08c841921d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c75841158232106406886dd26fe056435b86bf222619c4394867508f22e2c22083e9076a00e471284a70e8218d203fc12f022e00dc00680eb05aa0b5c30085f50bfe01fc53a8acd112e2b6456b811905c62b14068811515aa36ec9bf80d108321adc35f91130ce21ca433a8b8b08820e6403683db156d045626c8927033e1554905407f80fe03ac16b8ad281871504196407f80fe0b5c30082e3159501fe20c85e7001a0b5c097811705aa17d403f846301860edc08a946d1b7605f21dbca7914de355c6dd8a2f14ee0ece13485c30441045608c86dd26fe12c499486b6818700dc16b8ae280ff0b5c07581fb05aa00dc21a86010bea01fc6ab811521c501fe061843500fd030e44080c307d609be3958d66825f0b5c09789f684431554700412f8c020b5408b812f05c6003407582d704de17d41108d5711da23e447b88ef04b7058408c825a844317d46ab82210657179c2f489da8443097c19582210dc20bfc17d816105ba2722110c6cd053e088450b89c90232361a110c25f02c20bfc37186c7076636ec11083d108c628521d9c9cb1d622892110c9fb02320882195c25f13ba27640b082ff0dc2360c2aa89df1b76275415bc46307a10a7e2d88555194109be16a885d022e21ac09785f51066097c6ab885b04bb0b7420f8eb0845b0b7475d8eb0844321840b089d513ce096c4e0412f806e28b208bc037025e28b416b8037025e2b8c16f811682b710646b383fb0cea110423184a1076613d401f8668822f056c006803701d604bc08b82d50bfe08845558aa31536058411686e105fe097c48e422d8832179c2da86b90e461d4c1428d670882118c27a8a871c3a2aba110d1ab0d7e19c40af81191665057e8168b3e82b700dc097811701a20974592412f822e172c00682d70c0217d411685e7056e088409785df0a66056c0af80c501a2112c14f860105ae003408b822d056e08842fa812f02b6057c062844b01a2172c2ef8533023216d413783278aaa2c820afc1190655056e2e585df0a66046413585e702b646ac35b86bf222619c4897815f124e0c7456a415f8bce12c488583fb05c60eda0adc0c501a2112c34d412f84420adc08b822d0bce003407582d505ae18042fd85f5064e04bc06280d108961bdc3b3412f825e1d9c1358533124e2b5473882e3158904be08c83d923561adc35f91950ce24e4489782db02b6057c5658cbf0ece14cc2e5842308964f849f58c2b02064f44291812f26f50c9e11681170442046415b800d064e0cae195911120590cae2fa87670232179c29985b50bea355c8d586b7221e46546c383c314c50c9e11681170442046415b800d0c0217d406280d108960c9c6ab876714aa14cc4a182dd285e2c5a193c601018a112c15b811701a208b411081190b6a17d40b083270a66355c137825b06550c9e2fa876684430adc08b822d001a0b5416b85f50bfe07ec193850d0442179c3b38533099908862f38767263a14cc0b085b50a9208841e8855512351526488831d1509143653a85e7263a29bc20287f90ff616d48f78a770aaa0c743cb8b5119e2365c3a8815b02be4efc3564327856e08b42f385cb05aa0b5c2fa85df0a660c9c53b831d121d0c9e2fa85cb0bbe14cc15b822d0bce003416a8327099b246418e8aa6864f17d42e585df0a6632fc15b8117045a4c7416a860102c2179c48f85b504be3b847a986e70aaa1d445428463080a13a454b84bb0cc24fac24f93b6856f045c11685e70b96003416a82d70bea0adc4ee89d3064e177c29988ef13be097c2d885551ea50c9e4e98161263a27541e888ee856f08b408b81190bea4c7400682d7056e27f44f3816104b6355c4e042b7845a045c00680eb05aa0b5c2fa82b7064e27c423bc5330ecd0c9e16b82d501d6003408b85f5045a046415b85cb0bbe14cca33825b1aae272a15bc601056e0c9c51185b10aaa3582193c9ef08c60b8c4f542b793ee13cc08c85f50b9618042fd82b7064e108c22593e10ece1a549f58c2b27a2148c0978ec31da207540818ccc864f16c42f38327141a10641a38eee878715543bb4327a63e0ade08c85f511f2058412d8d5711d9096e16e91251b0d08b607582d505ae17d41168a7313da24942f487670a660c74567422d8bea045c00680eb05aa1804116931d1aae1d9c299825b153e29744a58b2705ba0f0a12dc16104b62a844a68a5f04be471c6e193231621096e2da81610aaa096c48b93151501096e2f48de924de04ee16e813a845b17d44ed8a170bd2355c3b389c70a660b7450c85550b6249ba08bc2d701d6045c44a8865006e230416a88890bea21046ab876710ee14cc16e83c31179045e01b800d0bea0c9c08b8d571191057612f81de822f17d416a8037064e11dc2f38117263a223c15b88cf0aaa48c46ba41178bfe17d416b80370bf6180412d832708ee16d42f384cd0f721edc454840505be22dc0ae88cf09c2045c9a38d970aae22b49c4822d0aa20f6c0d68c14845b4e241168dc6899b17d46ab832688ef355c43643d184be101484843278bea0b5c16a800d006e096c193888b10ce21e446482dd0ece14cc42188c50787097c6f243278bea0b5c16a803704b6179c193886d10ba216c3b382dd0a6620cc434825f0aaa4caa193c5f505ae0b5401b825b0bfe0f0c43e8327111e21f416e85b50bce045c86a8c730aaa) (ReplayFast.packedGroup 6 0x2bb457a8ae9081a123a22cc5e715e212a422c479b95da179c57886051156124c2db923f0eaa15842b28ae915ee265c1a4807501122e1a3aec5e715e21d743cd87a10bce12a457847a18eba179c57884590f374acc97344598bce2bc424984591b6a2bb222cc5e715e24e8c2158cdd26da0c5457482c9075211641278411273a0d7457b80fb069231023aecafb14021d7457685e715e212542128afb0bd64ab23bcc40318f11dc616492428ebb39e406888aa8e9b1dac4c4448f88061d32102c497074e0804102848e80fb01f42d64755892e465a3a7d05f261626222a2c1e10a891d361a48c608e771594301472b8ace4392390c5e721a51c56190834c8e0f41547dc851320d91bde2d593c68d9f074c5ac46cba2c218a48d446c787e64ff2362c7590d724674654414f84d2053a356c09100b11a6e2ad8c2e8d03136497b467789ba4c0227bc4d909ed14a60fc82ce8a4b16c49024317a24e0a042c7859523d50a5e1228230852b010c031415b82b604dc09a8dfa82b7000c0998d8882b336cc09c8f38823b05642938291047e0474125831702da435c0ad411d847e46841488623048a056408e823100c6010c8068e2b209e342c835843b27ee261a0add06520e215dc80641598a4a14a429386230522040c08291a100c6007412582970b56073c11f82451a1610ac2268511052a04c40ad82b30bbe4ee42f885f321ae0f4c0ac415b9b4a056c34484150c121342300cf5b096a42ba14bc063003a007c1488681052e091433b42978a5217fc2fa86010bbe519414b827b1d360aca33bc6810496041429482910cee17c4a3285df052e08fc8b646818bee091433bc5250a4e152a0acc35d0462056408e944b1e82214a0adc23107aa0d740ad466b9d5a3d646e5861d1c99107e1dc803906e60c847e3941b069d03a620f80e88027327c009949e8cd305140a88f3c8907120c9724655a91e466231ec0a7279918d616a82ca8c4705fc1268245008a4e740da457f8b9e117476a85518b5614322a4d0bf089114369828f64888f49442234351887600f41a844df9d0e396c25a8e88899b10cc2188028894f15ac3404479809e014c741443991d20964495441f87de523a1fdc6ff21f650c21f5c045036907a624986050856183c2e384a903d2116a1ecd0a30a150f4602481b4877717a455a42fd8aca13c40f8854a8583016c8f882c085bf0b540f9926a85a316d40688fec856f14e43c4429582560b42148c38b0a460f5a116c37b22e508863ae8890833b13bc278925082bf119c232899282b74b9c7b589971362267c59d89a882b3372c85889b1119601d4582412f825e3d5c25790b08277255c08a8b38825f12c48584117a52223fc08ac19b033903ae87e928a81a7449c140407f9abe268203dcf110e0e4e9a01bc1f32739003603d82d5006e003444785e9025e01fc06988cf1cce2122069c07f00f60b5401b800d111e17a40978e3f1a8901fe03d8037001a034c03d800d006e155c4568555119e138c9c4811711a60b54447807f0bf606b45c68849074a00a409d934710f9034e2aa8d45119d0036006803701d601ec03f812f05aa034c5558601022a0b8c58d411596560464068937f0d7e19c40af40d3806e03ac03d807f025e0b540b080d302b20454772894e82b3056408c807f02c200dc03d82d5123a3b9409782d502b2046401b807b123a034c0688435001a0a140c8819f1a8a4e1a0acc12f01a6034421a807f02c200dc075807b0b6a0b5490c866f0cd619cc8878725222604542f385ed288e056c8684115a6fe2a8a069c2df006e2c9403dc07f025e0b5430085f503f60b8c069811502b201ec54e85f505ae0b54097807f0c020b8c069811502b207ec03d8d5702c20464a07829480f7058436e80d1083205842f385b504421afc36086b90ce21ca42f686e1028248646b3844105fe01b404d811108c600e41dd8cbf00f6330c31c9179251608b408080fb020a325a116c22d01ee040c655422d99fa03f464d422181a205846e882851aae24040cf924f1b760adc5184159822a179c03f85f50c020b5408b82e3025e355c1168159044220d443a8dbb087105660ac883e844309a42f3841904420a4409d88828523229c6dd831d1199088641d88471b76170c1108844845b17d46ab811500fe034c30082d5022e0b8c09783d1106e1e9c41f8847106a09ac16e8463045a170c1ec86c50dc21d3414880cb05f60bf484984a123950f462fa8d5700fe0b5411686e110fe097c17d82dd112108b61b885f50ece355c16a8117025e1ae429e822d10e20ede15f9278845b1ae40bec2bf0d5d05664508dbb063a22ca08ac07f01d617d416a8117022a222445f88411aae21dc09dc2dd1d621b1c37191ac822b034c30082d5022e0b8c03f80eb022a2a4c589894102c217d46ab822d14a50456069807f02c203ac2fa82d5025e03446ab81151b864dfc35c86e102760bf208aca35122e097c8e340d381d600342fa860105aa045c171807f025e07ec0698b29153e252c45d8b0f26fe1adc3618eb11aae2972069c60105c62ab42f385f5022a22c4463841901a6355c43c91ab10861adc3618eb081a71ed43d9826b0b6a034c0658d5710f2170c16e88431d621b1436386b90d9a1de437192792176137c26e86130d32371417d41158bea046408a8b191aae29549cc86cf1286)) (q (ReplayFast.packedGroup 6 0xab40b6881c95274d0c1ec4a8d86124ba23d2c273258511863d280290b560db42304a8788022c2a542c1bf16451d7e2e0875e92eb15642ab89749507034499293929503155c97d4a7f8a6a142253cc5e71d2d29de2ea878b0c424bea53ac5570ab2259a539c569047529be50084011415297e74b8a5d8bd2247a08fc11f05c929660cb816a90d321a43a94a578a3a442434e49e393c61d7252ac46721d1294e2ad855d11bd24f6472855f127926360a9908e92fb15642ab897c8873263421c4a4ba1ce462c06a4a49a18648a422d498d84be263251fc5f10a15220e0248882931b095c4c64a3583c208ae1cc822a8edf16bc3b74a338ab2155447249d983362762518c25f1ed925fe2f385e912fd28be12b82c6871f104c1c7499d8ab2155c4ce49258ab24c0a1bdca4b06f62492167c1f3059d287e9908776943b094c9314a19934e2bf403a88b6942f35dc9ee8002912f225c0238238930315544c04a0d9b0e283485d49818ab22602506c1e102223562502c5e7166527f62ac8555136927ee216910693e713bc5cb89d485bb2ab456d82dd14cd27be2ac89a893db179c53049e7865e45c24f1cc9908ce503a324c5631cae19224c8d0b51321277e205856321c927762ab8555160d276e302833893b316c492a454b8a3e152a3adc75b0b2613e24eac3a50c91274e1b48394933715642ab85551335272684385d4928325044e48383070a406a4e4ccff06fe33e24a0c9411a01271e03a8ec8938307547eb49ad89c615848b8491b92364de24d0c4e90f490dde6bc8c8d06ee35dc00189a1026a379a3d2d1d30f4a00a21bdc38106f6405a4d0cdf506ee37da4cac4e90cc1264e4c9899507060dfc69e49959a460e1484c4993a13642b41c08d4093232b9c2018af2929f158c4a74963848a09349ce494f893a0f6a4a6c4991d09245e7e989169287419482783b91b652506845903084073d7c6ca82031f3924ce1c1837d208d1ac605082610d62466c8cf9382924f00bc0168002924b33e41b98cfa92372ee469649199e0624646c28d0c922f245c82649199df6420248bcd0f06ee415248ac68f03bd1e6e2e780ef0f35244694785d4921315646b448a78baa1e143c38759114d240624f929891f31a6c6e848ef8b2211021e0c4030aae15ec98883c10b024efc0a4915691a7401c5f181af0a91233e8d08ce68ebf09a43af48cd85ba46b2463c2dd1b0e04cc5e048c197c6112a167c1b9059d22fe0cf9278917b4b5442c48718a6a21c245dc1bf13e522d60eb8f24915f4a7c9ef819b12c51dfe270877e891f119424748a58b062292002c3e3000913de2aa84f685070b5414144e589ca4bf2453c5b1191122962f58932914705246a1489d892e354a002c14900090cd619a9456835307540d448978aca3d8244ac5b52511224e2f48d7482bf26544c8815f08d22682445c36d2665222684a901d0aee4272443c5f10bea08ca441c225010d22060688ba5258921f647c846511e921ee0b6810e90e30dac270912310e121e62e0928490ef2c8c2328b3c90eb2b0c16e8a9090e3172c71640d384d203441a480d290d703b43bf4837906e08ca09fc111027d21a62c6843c90cf09148e447f98ff23b1a41dc42f107510962f8842490cb15a4742486181de3d3c62a485f885e03c422e485d935e44c242dd35911d5214e27093c0909316e42719346908717a454e483b8b9e4dda41bd271046d0a962d485a105491fee912810a8eff13943bf47f98c460e523f0c96d134649d44d647b991a226dc03a8b0885470bcc151444b893a111424e842724a2112a3dbc23307a208da212c5fd09a906de21281b68f6b03c42bf41b78b7606da297c1cf0a5d1ece1b593f28f4f0b549c647a5885a13aa3d0c419264a46aa3cdc4a928e91de624d84d48ee32bdc500855527f624da3afc0d11f9d1d763ae8a3f0eba3524537475d95120b7452647378b62332234dc0c51a15161e2d7921289fb1cdc23e43b189fa161c1d883af1b55161e82483b91b5913f66d79059076a412a247c3490d3616142c3875f22051166274937c889310ec885433d8aaa35a2169c5bf1ad10a0e0f992b90515081675184488117179c57892b30bce2bc41418d5105060b4c57a820527462ba42068403067a4d54455899700ea2e4404580491a890cf6169840d15ea2ba42018c7b0ef22bb42c6858315f64b9c455845919810a0e57682d315ee123c19e93a3040a4d544cb88ab0b1e17ac2c58a0101a206946ea8282867b179c6c98af085a7179c57884a905a615842f38af109264e8c2dc8d4f1576138c9328aed067a18145e188ab07b2265c50080d104b24d945d0433d95f62bb42c78583115611647e78a0085a7179c57893a315ee0b4c1d38c590b4e07dc32442d395da4e8c2c58ae906920cf43cd82d305aa22ac55d89971402096403a81a509f90cf657485830b162bec19e8b7488b3034450042c98f4a0b249dd42058bce2bc4959820508b2179c57893a30eba125c1d387710f491d763d384e308b22bd43ae85e715e22ba420684030856171c12587a1049e46d23d3c4590bce2bc49d1848f092e0e9c3d282c923891e962b183a723f1081622c85e715e208142068af515d2100c63d875d0ef31de42588bd3056205ba3bcc77915d11e8649b8af90b6e4e8c9528189149a06fc604420598b2169c102448f95ee) (q (ReplayFast.packedGroup 6 0x1e2c31087850e1e34bc1e042638366098a0c5c55d13b1047e46f88410316047c1368d3702d6064418684bb0ebd0c3616a81f318e208e44ea808104824b8a136c5c10baa1e1c2d889f70aaa09b44b882c927f2286a136c5d50f1618842b18913217a125c1d39136823f062c42089d11a6e25ec2aa82c913da161c08f418b91be210447b890f031617040a785d50f0a1b34186833d118e09b40b4433d8b8217543c286b927260cf41368a70861b237c2e085d50f1e1ba43c286cd02d606444208563113e2244006926c8317243c47b8841120a1dac3c2927f0baa21fc53585830b121554962800d191e296c0c889951e420c340c580b904f5241614f8a3c878716c41e148f791be24142ea87850d9a23dc69b897b029e263c42c88c7130923de46f89050baa1e1442089d11246155447b49238d9a27dc50689e4924308e4129808125c124162e089051ced244e2ea87851a6e4a842f38a1a91bf244c46f8841124209b62aa849d04d9248642085b11cee17542aa8785194227941648caf1435237e46f85551565237e48988df108228544878a230aaa0b242328a791435237e420856b09363a142cf88df121d244e48989210977155425d4921922621042d88971154215643c287530bce286c5b4913b1ad5244e48989710aba4ad445249139a6e1d7e4bd89a90ebe2162487ce7713ca0cf62f4833c920b34dc4bd48f78b621d4c656832b034a25fa38bc6eb0e2d23b60408b6885930e9c14582830b4e0b2246fc2ef0f391d5e2d88756908313cc42048db8ae62d9a453c34714a921a62f38950908321040378191284521060378191140e2292037c1a71a8a01bc584483b84ee20ea41cc1bf1449069e41c88410aae069a420cd4500de28a241cc5571a8a01bc41c483d84e2094a41cc8d116422abc51447b9801a0b622bdc56f0a290b961a4844084db4c8c172406f80de155455e8a0a84a71e748948c70824b034414284f524bd01be037812504e2094c136855b155612ee17280c51ad634dc434858684db156c1368d690b7e2654515426d8bce4acc50d425384a6156c9fd826c824b04942ad93fb05ca0314685855b04db229c1a48948824b04942ad89e504a617a42d785ed10de19cc9598f7d1a16286c51180c526b5094e2ad8aa7114d049613181250ab64fec4fb4125824a098c2ad88f1034f1a6c172412584c6156c4538349124501be13681a700de12ec2e085d50f0a1e3c35c86e9117e15ec3dc8c7104a6090c09282fa8f73259c55b87b88af735142d78a0713ad12ee3cf89c2867f11cc884426d834e01bc1318a410b8227a465388be834f156c03788a7069222949fd855b158a04545558a1480df01bc48285c1107a16bc2ea87850d72069c4798d372726237c49c8aab1942244a0d3c06f120a170413189210baa1e14366883d1a8a24f44798f75129a2aac463891280df09b42ad84bb191e06540d388a705ca0d2419f80c504fa15ec48685c11ade17542f385e90f061b0c9de806f129235ac6be894a8af720fc41a8d6b1ade179c42044bb84c609b448182631072156c69b8d6f01a6236c2f489231556243a136c55b114e0d2447688f51ade179c95988f6824b0b6c3d3406f8b8217543c786e90f1a1d443c586210f0a1ae4336826d02c21a5c88d86170c260b848b781250d0601bc1dc91850af60fc425d48a78b5e229c2c285831991034e2ad80d2958b16bc4f28e77241e1752503c555140d2ade2ae855b12cd2abe06882e585ca160c2c78fce940f155c50349fb8b6e27ea41dc4f122011e96012883a845b075c11644ed89da1e9219ac5a70669275627789d494ef109c36447f98b6a3d5229ac5350ff121ae270886a94bf17a4292422d87c208b2097c49f025d0ae605082b8929b156c41e89390ebe24123dcc19b1149161e34d82e484c71ee41318a770aaa2abc4a6934127f617a42c3895714be35bc4af8469121a1ecc49b494da8d22534425894924ea255a4a6c55b27f51ee655787b9129a098c53b8555156e2af69fd893e956f2adc2f4826b27f6212c9628948956f247c0b48a9d033e0d247cf4ab3a7f62434425875f1291098e3dc8d4515662ce49f38263156217a46b78e971ad229a423484650b7e2bdc59087b316852ace6a28a770f724f9c5578ab10bd209ac4a68b21258a2342557c2630f712aae44b8d0a9553170452d4aa78692285253bcd451452282c3dc8aa71446123c50a855b155229dc4f24aa98b5e17a46508e971ad21e142348e771cb21ecc5004a779b8231c473b825314ed2a9e55387b8929b16ec4a64aa794163514514855b02da098c4f285e91ad239dc1568f7d1039098e1318c7094b3373c29d49d79942275a4a6c56512991ee66a287b9154e266c69b93fb11d522964528a58954f35143dc88ff022a22944cd8a598b5e43cc45284f90b0a35a23dccd4514b21ee44db8a2912ba065c04482ad1b192a8e12b92fa94b329646a28a5294b3296408a8d4515462294950878515412a8e08a88a5133635bc4bd4a599a8a28a45348a59136d2a862ea8d371ced0d161a4834515d92a7e1a484fe94a723ac4ae8d3711fd24f6529893c902b182440a45d388ce0d0c2e9499f8aae267a078c5cf01e210bc986484390861d4a54cc423088d21a62f389aa8ba716bc43487850ba6160c97848698e4621a2155d1a713ed07360e682aa952b) (ReplayFast.packedGroup 6 0x3edc38c8ce6822700cc81040eb80023df40898d9501d6048473740eb81c20d9c0898d95227615ac1ab8fb100022fec22f84a9001a06e425f8ecb01d63eda089c357000212b438f8fb7022639bc22f84a9098a06e478c868b1d95044e1b3800100da126c089856307b50d9e7dc8c471b2a1d147da836715b639ba1b3c7451f6a0f9c6238d951f620ed47dc8375179e01ec37f847321f60d9a3a2cc471b2a1c7c7db8357000212b40898e6f0e8a26142628f190d165014765468b8d163e2a089cfb91f620dd407a8ce724c218a437c93ab1f760c9408947459f723ec41ba8001095a2f3c37f90fb0e664a2c2378ecb00de02dc851471f9f723ec41ba8001095a0f8414a809d215210220ffcfb9070a4984319871f012e0004256840907ca3efc0ff8ad51f4919ee05d80b917f6129687c8fbc82bf0e0c7dc41139d960004256838324c218bc33d8f8b15dd0016930809702250006252800500020f2462340018002339c0af80050e3b0e347de420387de3ad2000cd95000202dc765815f06e2498431481a1016a2c4a000c00502be000485183711b2a498431586371ebe104c1d68cc3177e080c11e8fa4894b3ef438e80f519ce3ed4002815f06e20e1c7d984a5008e00048fe871d9f6a00140af83711cde3ef41c3838d1f66339c56b93a71b2a1bfc62390fb075a4a2c03d8ecb08e606e2303cce700ba49849a68c49237e3652252cad71b2900167d88fb91f6e057c1b886071f76129478c83e3095e001405387470e3a0a5420444a59f6e181c7dd83e31f7212bc0798e6f0f9e054c76581b908e6129407f874519ce466ca0947cf9f6e03cc737928b21f618bca09871781fe339a303c6071e3203fc0af87171cde3edc67394130c52068437587cf15cd181e0af86071cde1c5e07a89f88c0f3edc7dc84b5014e057c1b882950c0e3b2c05b90ab0e2e04aa303cfb702be181c67380eb1f661c561c58fbc8c0f03840ab837980aa0432075c0eb26790a561d683b9188e36520afc60702be150c7de415f8002181c7dc8a13018a00043038fb917fa1c5414a855902bd0a560fd85530c0e0a542798fb11f72339c1c192490aae330c6ca8379044a29547d2831f12cd0de6303837910d64baa38ad10b25ea099c8988a468c0f17447dc8fb1197e181c20a8fb706fe0a5467394130c5e1ccc23784b502de3c62322c29519cd0de605c8bfb09c2474a000c37919ce2c3c7db80011cde3ec495994130c5206841b343798e2a0a52000c0f519ce3ee45878fb7070a00047d9843508a63eec257846b01e61cb478c874100090d9e94581b91d9500067dc8b0f1f6e0de41f086451cde0d9c78c80ff19ce028c0008cbd02a23b2c7d782a905de05ba322cfb9161e3edc32284b515df03cc78c46459f722c3c7db8379086a11ac07a87330c8a339a38acb0f1f7a2bbc7d98c1706e23edc21a8c471b2a1c547d84b13a51639ba38ad33d00720ee438a4aef982e0dc47db84350716339c7d892b30066504c8848c470c563ed41d886f115dd2c46a0983af06463b5c3154b0f982e104a583d43308d92bbe191834c95b703d456d4ae7a5163b2a56dcce715b30df456bc32907ce3bdc9304acd959a1bba56ac3e504863efa31fc3b90c7d2b3e8ec822e8f9f06e423984870f9e3ed238bcfb508e60f7c38b87ce959b1be499e4ac98aee3e920ffccc303fe2b1e1248f9c958b2eb43014abd836609947bd4a35a6fe1adc88991950cea28d43b247f9883203443fc4a1d82c21ba433982ff143a481a55bd365106d0c5e2d9831691df1ca4477422b83c208ac23e4ab3813e3d2a557cfd72062075c69c4079a64e01e2340c5bf0d0249fa553d3d7154e4f54960896e954f256c9ea89b494f316bc53c4aa18b8a4b7254ac559260d29e62f6929d1ad1262e29993b892ff095c0df91b725a91d366ae874c8b4725fc4c541cd8b56168c0e6498b9252095c4c54a7194021abc5444a55835e06b401445a18b4216a48e74a5383a63fc2520c3b9069f0dcc31c86f323060c847e3834f0a1e4b4246ec5f111b922be45793df13e2065c4c54a1f93464a4c5074a0d889a43e248dc36f1235281e2aa8a1e940b158ca2a49ed89c6159c8b849d985aa138c01b81f32712275412792e293af18244e148938322224a4e1c5b913851146228844d21dd1c663c987190f9d1e4e1ef83af0f25261e12f8257130d089e11382649387159c86249958b92276a4c2cfb307da3eea492c929124a239211bc247048208da4bfc25f04b2239225ec1610979252e273894b1b791fee0f784ec87b30f643fd415b82b63adc0ad8cbb1bd91fee3fd850a92cf028477e494da6de00a40d793e489cf15a427381ad0a15252e2d3915d217d251e8d083d4927b4fcc1b492509273125c1d39370924716e41dd8a0504e2138c74749138a721782487c559196a4c1a2a5c4e9048a152a482c8d114520344590490184ca150c7bd48f79efa2a5246fc0d1128d0cde274836d074a0cda463c2710f390d161a2931a8e430b54167452d8ae614b20a0c40b0936158c1e989df073201b43908901028122be27988ae858b15cc1624715a8361c52448c0ef06d6373c76c923c909b15542c044a78102129a420c28921451d7e1d284ef26111c3e19e8f908b0f11944a44115822a294a25dc84d058a07e401443c18ae607dc162433d804e4702136c78d0ea2)))) (q (q (ReplayFast.packedGroup 6 0x45547de409d80263ed40358147011e339c19180011c1610ec01e91850de60d341d683b507f23652047c04d0706027c89e81128113055c000810f021a0224123824100263ed47ce8fb11f4a3ef41c6917b1ebe371434f870d242224c2044cfb7049e3efc1208ac8808346846ca40358002382c09c82948027004c6ca808f008202247dd80351d963ee40008e0b010a0f247db8fb106fe12bc21d846b0002382c057872f0e5a45140d0867f275a04cc05f408f81123eec0098d951f720e6467382e7013a02847db8fa507920c044418fb306fa0004705806f1f6210ec58393aa8113000470580131b2a3ee404483ad07923edc7d8808f19ce504c31586f10db63ecc054c4530215023e04480131b2a3ec41e48fb7075a3ee40008e0b0152023c7d940bf9cde03e478c40a98112004c6ca80a90102487c7de40a98002382c0098d9501123ec41e48fb71e420eb401a8ecb015e020c0008e0b1f7210ec01e837f008201246738f5f282618ac378914506aa280c32040898026365404480011c163ec401e80351d9602bc03380131b2a07ec05480410092339c7af804d03da3e740ba81e50d32466c309941306423edc1808fb28153004c0428d94811f2b3436d408d803a09e46498082806b004c6ca80351f76121c855812d0046007405f808501061e741e681eb05aa093c120877b0f6d00d604680131b2a0e6401a8fb7013a01047dc84af093e000470583f91f623c8421d88b106ba03e473780eb1f7a487c7d9408d802636541cc80351f6e02740208fb9095e0f8c0008e0b07f20eb47d8803d08760dfc04684090e36460c8bc86f30e624eac9d6834d06aa11c47d98e6f063e047c1fa8455135e0a8a046c0351f6e3ee40098d95073202741fc8fb106fe0004705803d075a186c25783e30222023c04680a701523c647d280f9043246fc7378f9d1ebe05d44c6842109f9027667380a305cd00d60098d9507322fec1e480351f76027424083f90112339c17380a1013e3e9478c8565061e08a4261816e813b004c9cf8d94806b121c9cf40139f720004705803500263c6404c813902ce3eec04e8ecb1f6210ec1928e6f228e12b4793409d80263c640008e0b027202743288142813b19e409040138732004c1838fbb19ce3ee4000809d1d960c94085409d812e0004705813703fd004e7dc80011c162fec009832f1f6210ec04e838921b210440a580f91cde080c76581b91789080e27482c3058a07dc098409d802601b40008e0b17f63edc14a81371d9603e47378379013a3eec754848713be12aa04ec09d07c6080a1bcc32f21fe0b0c855947502550b0e6ce8023003a02fc4d040139f623ecc7dc82c301f239bc0008e0b06ea03ac0098331a1ba3eea161c3710e3a004a0a9c0f91cdd03ae9d690fd2755004e7d98fb90002382c7db8295013a04dc76580f91cde004c7938fbb095e03aa009c3e10002382c5fd84ad01d63eec24384c721561304096802500260eac0a8919705863eba075c3e102a603aa0b3c399060e000470580351f7202640a4813909621bb414a8167075a19e47d8918327563ecc1c48410829700047058fb908223ec421d83ad065e43fc1cc814b1f7651d420a84ad060e03e4a0e8f18860f339c04b82e6829711cc0008e0b08a6121c7378ecb029618ea180c36728410b9e7dc8fb50002382c673802f05ce3edc1c284af00b218bc3998b7d1f610b9e7dc8ce7060e104c0008e0b005e2fec1d683c9078a0f1c6ca8fb1070601640028629027204dc36a81a11e323b2c9d6816f1cde0bdc18083f51f5e0ad40aa82e6860f339c2568fb90002382c0178fb1070610ec83e42959f6e3ec414a837f1f710a567db8fb10002382c7dc801787fa18e4328809d087619fc00b863e840701940008e0b015a054c70641438002382c09980af1f7219fc7d841218002382c3328fd502423e9411e82411ac504860a181211f7e02940b38fb91f62000470580af021219fc258864d1f761be422982031f650486121824f1f4a04847d741ff86163ec2084c157000204220dcc3070c990486052921c81d702b47f340b9a82647ec3c9400180023ec405c8e6f016a03ac7db82951efa03d467381ff024103ae00080eb1efa02e473780b51f623ee407a8ce7070606e2075c0b91cde3ec47dc8001095a18bc3998379066203d4673838308de3ef47d88fb9017239bc00080eb1f663df407a8ce70706114c1b780b50a36428c037849b01e6134451f8770866303ac7d98001066236f4199437981d63ecc1b3c3871f7904361278fbe817303ac7d98fb117f6043401280b9017602dc765836706f2339c01983df1f6e117c39e860688bf0e1c87c43df86f2339c08680b71d963ec439e941286f303ac7d9810d0e2a03ac7d980250cf50d9e05d80b9004a03ac7d98bfb06e21292086cfb11f7204341b883830c8904360708001021a0de467380431efa037a086c10d1d963ee400084ad2516197c87d87350c5e11ac21a871703734984090d42d1b29043602781211f76054c08682a903724acc07f8ce7056a11cc06f8001095a011c0258d951ebe019493080970c52489c8d183f11bb62b1c7df410d824203840758fb300020d74086804324450486070804f01d63ecc7d890ab03723ed4239806b02423c6408681450086018c1c48fb707be029c98b41219f62000425684c501fe) (ReplayFast.packedGroup 6 0x156451793cd2179003e044854306e214ec28785a3036609941c6838b01720acc143800e81733dbc8019009200a00fc20f8fc70642368c37d909f27d9003e0448543071a055c05485a30366099408180fd001e39946eb8e8109be10ec09d8d7d143d003e13280890a860e2c2d180fd08f2040c1c6853b0a1e06cc05c86a90cbe1c0c06c80e7001e22ba073cf711eee3f1c7b9400f8d5245e40a280890a76168c002924d001e1f1451989250c7a365a06ccc2518663f1c61440b99c32386c70f83fb1f8d022605485a3000a49340d982651ef6403461d88af0566022405c895d01b23a2c0738103001d039e0d9900d01b23a2c7bd81991a06027c14380e701960162073c1b31ef611a4233813b1efa287a06cc29d01fa338a007c157249a038408380550a1e003c06bc559136d003e2f690d51b2e1dbc34983e5014e003c0ee40cb8c5206848f640b984ca168c80682b3050e06cc7bd88af05fe3cb4372810101f604143108e231d16340c01d80ad01ce43ec31780b911ca015c05190bc817309942d1900d1e5a03ec74582b3249a001405481b31ef622bc044850f050e041468182ff0202388c05680e70cba45040e28fad053240540a89179009e1b9431089b7032e1d3c85e87e901464f32044c1b31ef6022417f86e30f0e17542df89b326262892044c2871876022405c895914660b4a05cc1b31ef602e44d98197144902e68068d030206388c07e8e8b0d5243ec056804f03663dec01d8c3b0b7e49fc3c587830d2207740de890912da1f6430e827d0c2e36a426e93ed0c323c8420d8a1e8113055c80681b31ef601540268031013e02e40838e8b018a051406581bb048a3f9403480d701b225b451285590b7e0b1c146856f070a022206cc175032e26cc2df927f1f9e1e2c8b585930ec615ea06bc95914661e642df856f058d032e02a8ce31f5a256490d85bf0c3d02e6143829d07ee3eb2054c5a304ca02a429d903a8153168c132900b0b46001405488af04ca0acc05c8543207502e661b90cb05b63a5c4cd8a330aae15640cc896d032602e44d18f2108961b2407b81cc817339e4065901d0fb21f5c1b892f306420dac81240a98b4606cc04ec2651ef101ce24d806e800b06cc21c8aa7120227f49268005013a10e41328bdf015201cc6ad88fc80e712b41b88bdf1ab627d43f587ed00e502a64b78e6711d1027621c81b3154e09944808005095a0dc44fe924d136a256c414882715ba01ce5ef85ed254e243c6cb86e90d261aac1f283f320be077c1098bb5028e2acc0398088800b09940d98439154e24041b88bdf13fa49342f6877d013a02a437486930d561b0431089b5144e256c59b905f03be084c1428aa302c20012054c265036610e45538bdf13fa49342f6877d21ea356c04e86e90d261aac31088fd12de288482f81df042642f40b081e6813b24ac4fa831d15b90016017800480e300345394041825e1804858401380461ed2004c949150a296a000cfb11f7201041b880011c160024673802f013a004c7da843b16220d9c7db40418012339c7d8815f1f62002404e80131f6a00047058fb91a1610ec085845500820eb41da8d9500e20ebc2078fb680e30eb44ed80b915d501060008e0b1f623ee421d8009021603b40098fb500823eec1f4832319ce00bc1a686ef0dd60e74038847302563b2a020c009013a00040544009813a1c540008e0b1f62004c7da80091f6e0ebc7dc843b06fe01044a38ae480830004685400980123c640a98fb91f6202741c492251ebe01040008e0b015a013c0098fb5064600f40048f1900d60364308865701ad03660098fb506460ed40008e0b087600f40868353015a002478c819501b20424326410d8002382c0048f190dde04260d080d7a75a0cc204ec0091e3202740098fb51f660ca40008e0b01f2339c0178fb915b20df46ca93a71a961bfc3788fb10e661b6c21d83ad08da02e693881a6813b3ecc0098fb506520f9c05c809d01ae195a04ec0131f6a3ecc73780b902124e9c1b8832907ce02740008e0b015a014c03594151f5e48947af803b073e1c243098175048e3e72084c0131f6a0ca41f386fb01af1bf41cf409d9cde3ecc0098fb50002382c673802f1c6602749d340b98002382c73780131f6a3ecc1f383ad1f620ed46ca83f919ce38cc01e8bcf013b1bfc38190fb0c661ab483c4035898a103a004cfb101ae027401a8d9500123edc25980131f6a02e446740d7801202747db84b3014e004c7da83e90002382c1b88fb1007a0c8c1d784090e361bcc9d08fb8817f0ed4728409d80263ed47d880090002382c7dc809d1d9602fc2399229021102fe7d880091f720004705843b096202fc39680d706e211aa06bcfb900263ed40048fb107d20c8c45187430dfa48441ce40bf80263ed4004874111450276057813308ea19fc815916880133eec0098fb500120f9c7d98453021100260048fb08113013489e9020801302247d781471f72004c7da806b0002382c21d808f19ce027402780091cde04346ca80bf01ae0eb41fc40d780263ed419180011c1600f41a686ef0dea1bac329839d01ae11cc09992291d9504361da9018813b004c7da806b1f7202247d78147011e339c0008e0b013a02fc6ca8099076a1e0432140bf86e2468204ec0131f6a01ac7dc80891f5e051c0478ce7013a029c04c8fb71b2a)) (q (ReplayFast.packedGroup 6 0x16d412c806500d20efa210cf4514450efe30a858f08510496092806700d6019441087bb077e206c33a873f0ce611e21dfc3bf1efa20921dfc7bb084e0494033806b00ca208440387f10d2e058433784fd221e106440d832f11f21fda092c7f10f7620bc2138807024a1814412869702c219c43738ee10f8d0496210880505aa109c40387bb105e16dc0338461104a1a5c0b08455077e19bc40d8bc3221e1c9406883a3092e497c0928811068620ac6dd880888c3108440282d508c220ba22ac3bf27e110863dd84551ad60314210445580ce019440d84550da219c423ccb8b0fe111c63fe81a9101d11ae2d8903e88c3124c1df923e88bf01a4351820e884310843f84455879e1fc2223cd870fb910e60328069041d10a60328069041e15648634427856220ba210ccd1079d107e2e880dc88371744002441789e6105c0fd80e8882f1574452440f8ab225b21d8c6970f550c961928a2281bb03747be816e81bb0cbc15984171a16103c0ce832f1efa0374959841b083e1084213840d0761109e4568ac102c22c0a210d2b301ba01bc0ffc1ff0369107e8848063122d106e57b811f15e622a40b08ab8882f0674197841715ee047c57d4417833a3df42068f351e620dfc79b440f988e342a204c36d0a810e3e29d8396859f3df4209419da566305c0ce81ff804e10220cec00d05c617f460b8a99033a07b4180419d9efa305c1b48d0b084606741c782b103fe03dc52c41ff867a103a0ced2b3182e108c0ce8409088d0676685819d081e064417185f30d2a03142118f7d2566305c197800d06d20e3c20d80ff071a03d43118dcf08ba00042d285bd059e0bd420b8c991e5e07fa20dcf7d182e0da42098390882f4dac6b485d50f0a1ae41429336881f0b8c2f986951a16036c2fe84231efa4b3c60b832f001a16ec6a288971b0207c454c827b265a0da429d838e833b342c06d82e30bfa108c9678c17065e003408180f71b9e06742078d45112e36040f88a9904f6274c4fd853a881f342c06d8423065e16ec15985c702a61c3a204c56509e207c41fd43f580524b849ff432f87ea09cc13a83fd081200a419793f288130fd42b285a922e10ff606e8d0a87f70eac2a743f784fe288a1facd0b033a208a1f1c1d51f190f7e2f6910b0d8209ac142891d032e260a1e8c5cf051b0dac14643cd808a0e420c5c4d903150f265d18602878f290411743c582fe0f421d7c19f1b7d0e8699c89e0873f10ac861408581060214006925686cf140c29e435584d2170c361874b112a0a4c28b841701c244d21a9c23b008a42321a8c8d501a22c8a19bc429084e29546a24331a3ae1752192d1ab15590c7e7b38d0c861f1abc5564307863a24da180c4e3156d0bfe12f8a8085f703440cf828509f623bc35f40918ab20242173c08b06390b4e2f387f884df09bc6e84013803a004a163c56523990b0e211833682270e0c08942c18b961182151c56528a9083e2ac820e853313bc4f3429583ae1ac2146c53514fd09f62ab8a78845309c406b841c843b00c43658a52842715644cb42098b6a42840cb91e484070a2409541ff92aa29920f5c2f3118d079e2ea87850f1607163518621037342e42a28988827306e42ae81a504b2084c2da90f1050a04e498c41b9834a15748d241a981ae35120d3c4e3126a08020d1c4e51299066678d858b0639065624e88d282cf1ae445f4163812e2dec160415f875a069a0a9c5390659052e2f68d970dd20fcc17f81571681050e2aa85b1195d04ce24d927c825f0bb408f412d843a0a12090c0d1062d04362af87768213046451a40ed8b72494a074c11712ba51444db40e782324b240b086830cea128425182ff0412133a06cc5b910c9035e271828b035a06bc88283a90051032e2df89110a2902e624d923e8153344c0eb900e8127342468940918b6a0e82044c5590b6a065c4878545219100662aa819f1cce163c76f400f833e097c2aa8cad1229001600c800f000a021e2aa88a48033045c007c005036609942d180890a76150c287800f00320acc14380871e1e040407d81051bfe399466c80ad005e0dc45f090fb0c5e01640488093176a19541c38f72810f4934002800f0b4622bc17f86e30f0e17542c180d725a500662d181b304ca3dbc45782ff0dc21b8c35c87870baa162404380c50031021e0738e1680330a04514400f8112150c1b8853b0a1e02a42d180050366099400780b901b20acc0438cd901d24084314862b22c21bc40658e65053a03dc7ae8dff039200641a88f7081970dc4065902081d300cc7b84087915e021c0cc88e5034623ea043c37101b2055c2878087020e0a74074809f03523824073c1b301cd03a60d98c9d01cf01bc053cf211209021e07380a70132027c0b18cff192204ec023840b010d039e1b880d901ee143c07380e91966341428f943119ca19740b99141039103a62879021035218a40d080e90a3e50c474640e9a86239b2073c37101b203dc28780e719660514074836b19f5039e07b83710a1e40840d48629034203b4073852323da39b2076c3ef2862132c74040e7a04218a40d091ed1d05036628781b31ede33dc018809f204206a431480010df2147c291900f28e6401205cc15703660a1c2e082b30baa3dbc0878cf70f161e3c45780c5009a00c404f90210c421ba40a7919b05f623ec4b687e9028e) (q (ReplayFast.packedGroup 6 0x1e605689511662010c03c8b2d1e8a0ac45308ad3037e097c2b084e312c64d947d54079880a12b4598895100860dc41588ad304be01e481884ab2696298411f911e80f312b41b884148087010c599846708d201e458a4043808602b601a8b2e80f7059c50d404392a20ac4569804314c201ec58a8463165a181423b8b3104be286c4bf825d135615845528099801a128203dc95105622b4c60b88c31602155c2008a3100f33df459640439e8a17241578b2d0672118c2f982e3162900d650d8951063a162c2c787a2804315640b09318803b15cc1b789f30821005e0318043209e38ac00b906f003a415c835832108760dd40758d4d1d2a03e479c401d802e41bc03180430056007491291a1209e38ac835843b1b66314401080f91d2a4eb432b86fd228a2f14775812b06f211cc82e83b506460fa41ce4021a09e38ac835843b1b663ce40ac8149096239441ad80bf075a250c0af81fb20ba44242f28d6b1431005e0318043004200748d080171c56413c6d98159026e3bac8358129025642ac2398d6b20ba0ed401a905706ea01ea01ac35901f20dbc18a816f023a0a9c1779045148d005e0328063008638ac82792251f0600ac010801f002e415c229836f15323a548358509023a013c056843b0cfe22cc00088a10c9a05cc19d860c802f018c0218e2b209e00ac00e801f234236cc190801720ca00d479c809901ae3bac09590ab08e641741f383b500f20e7206bd1a11b66018c00f904f008638ac00b9065006a3ce491280af20d610ec1ba85e52032057c4544035806a41ac22593d8802f413c03180431c5646846d98373002e41aa065ca23146e0fda041c8df11f901ae59a8953037e298a034ca0910da01d44b74067a67e2802032c06900ce049403287850baa16fc41685890bb20efc6a28811032208442b887f080cf019c034c12510561f1c3cf87f080cf0494032878500d617542df882d0bb2019c03487db0fe20efc6a2819104521202035c12500ca1e1497c87f680cb032c0c8806500d60494186806e80d71b3406b806700d6020c22387de810701ac04186cd024a0f3c97c87f280d7032c0c8806b00ca1b340ca83cf1009065619787e48197020c35c81250baa4a5c3f8406b80d6019c39c867500ca351425184291041019635180d700ca01a406581911a8a12bc04186cd0d46049421c87c9079e49fc3e685d5105a170427492b70f95032e10780830d72049473a87c88107020c105866d01ae3df41d88a228107032c041820b0d9a0edc0c881951a8a109a0cac20b0106032c1db86cd079e06521dbc6cd079e1ce435c806700d609fc2ca889d08fa2002065c0830d9a0f3c10586b90ffa032c3e683b724f20cbc3f943b78d9a0f3c04181911a8a109c0cac19f0f7d032e36686a300ca01a43ea8211057e109a041c20b0e721ae4351806700d6065404183b703220a1413f80c50b2a35ac065821108fa2032065c06700d6032a1dbc4a30107082c35c80d70106064414280c504fe16540ca86a300ca01a46b583b70fa64d5c3e143b78e72019c035847c8107082c24e81950d72020c6a29245083a0e9c39c86a300ce01ac0328069076d107624e86b9248a1ce4351806700d60194034894f008e35ac1dbc3b70faa032e23e87d28107082c53b820b093a065420e808303f2152404181f924a1020e134859308aa020c6b880b700523514065841f024911561348593093a049480385490196107e08f87f481970494011883b09e213b425d81bb105a15b4065441d832a035c092820b0d720bdc2e88281018a401c002419581ae082c3c786e90d7207cc20e89d512420b240ca819104fe099c1018c92883b1ae410580d7024a065417b841e876f019c035847d103d06566a28191050a09fc0628267032a09f60d4841c84171b3413e820b076e202c23c87ff059211544ec881688ab0edc105878f0dd2204c3f287390d72019c0358455032209fc2ca847c876f09f41058739024a019c035867508be11c4214881f076e07cc16a92ab023d11c6033866d00ca1f8c5c587b088ab049406b83b7107a047a214c2c908aa10a43f4445f80d6019c39c867504161b3422f84f30fc620341e7847088bf27646a883b6841712bc6a281910416117c25244398872035a105c6a301ae019403487d1041609543e044af8d46035c03284af09661f4472787c0896712bc35180d700ca01a425287d51c9e1ef2252c7c900ce19b403284a488bf019422f80d6895f1a8c06b806500d2083c3ec44a597161ea213ec3ad0946064413e44a380de049213ec7f1024a1ae413f858f04f90846032806904210efe09292d7182e2024233881a81af049406b85d50fe204942e087f709460efc40344a380ce01a41e786d3223206442c18d4508d620aa240d119100911e61e787e488ab1b34336806700ca0f3c23c44278fd20f3c40143b78e721b34033806b076e11541e7842688ab1ce436687ff079e0eda213c67510010ede033806b08a9035e2138125023e20ac3f884810f0a0edc35c89d91a8a035c0c892db08390ede36683cf0d720edc3f944a183e6276418044818f0a1ae43ed87f10f8e4b543fb447997161eba230c7850b5e32ba22ac7e50cea1f9a213c427100d10a614f87de884f1fc43c286cd079e0efe1768804824b109c40383bf024a1f6a1dfc7c7077e065c3f843bf8fe2) (ReplayFast.packedGroup 6 0xacc17b831b04960254605829518690a6e0178307050e0a7414d8c0b089630d214dc29d050e03ec01785b9036607ec183843b05362f2c5fc81130c5218ac8b0863722ce178c608821f17090a6e07d85bb050e0ab414e829b08962b2c5ff82f9179111e65b785b9051216ec04a90a3169511c65d8808916e21124640445f987e0c1c2dc85b7183e2d740198c510a8614ec1c383710a1e310c22f80012352118631486f91e01117e1838c1f01420934629845587de132a225c1d7290a46a2224c38318c9111e019803117c90c4607f942a86130c441848d14881f090411f90ec860f166c2fb936485cf31f45b8839b0111062e2dc8a28811707b49b2926a811324dc500818b0112103c04593b915f214cc18e8af68317103c18382af081e0b9c550818a85cf2bdc49b82e714010c1e20782b1060e2aea217cee10dd211aa183ca0103162bd44558a4d04d216d417b8307081e022c0b08021132e10bc2aa855715ee2ba428389d903221d7435d442f8b6a022c3a986e105d224da0c5caf9011324dc500808905ce2bda044c307011202645448a01031610bc574418b860e026454484e3140a22ac01a810911822bb2044c18b088e265c12c808b126e0224500418b81162bdc49b818b12ca2bdc00c8936888f2aec158840e860f2804183856115ed10e615f816a881f2bec3b88afb0872103c03384470f09083654a85450419111e2d7808b1bc5103e4cb8a0115f610e403387850d720afc13f840f14e110e65268afb0ac228040b58191249110be2ab88931a890c1e045830688532a1c57c409b8136081c130442784ca3dba20fc5c3235a448488b437980ce1e1435c82c10d5e2602198c5d105660004198837884ef09dc294420388ce080a1dbc555076d107603387850d7235140c8841c86570cac3a9441d876a076a207c26707ef276413e4331959605ac4398a4301a216fc19843e98bae25d45b243d181a24cba1e7c54103450ede2d783b6877f47841fd43b7a372019a1daca750d5e25f21d8c8b5199d0e7603389c8861f0c3c511437985de23c2073c9cf037e23f203dc0670f1e1ba43c687510f0a1ce439186b90cda043403d934906e6288c4fb89e510de1fbc23280e721d10dce35789fe851f0a3c27082710b720cec286435b88c2019a1acc5af27f10c9e6548dd301590c56885859518890bbe45d89be85831554207428f835a1fea06cc49b01b1094e2ac899e821b019c3c285af0ea6179c03d406780ce3df4033832f021a08ac4d88d450ab206440ed8a22821b0a3c033832f0bb211a408687b304a504361478067065e17542c185af182e35141e88ae90322265c0868a00851f019c19784230b7617642ea85bf0b7a26e459e841708d22d0c57c8d451a1643bc49e420388d22c72033c2030baa16fc2c485830b0a17640338877164639642338af9051e2d0c16084a7035e01ba147c555051d0b060778d450b7206b42bf836910922952033c2030baa16f40778749062a019c16085b909c20cec9a242c181de16742d3842f089a0cec27382c080cf176417780670baa160c1ac82eb864e0baa1acc46706b10c562ea85bd05de03bc3a482030ba2217c99d8ed5062a0cec2a1852e86b30c1c57b433b835e351218ac59d0a5e150c2bf8a5509da091c0e642ef85de17441b580ef1daa1bdc0e78ad128150bbe10185691c390bae590894927f62852146c94904270c7450a42038baa16fc2ec828d04062c8c4dc8d7b1686082c6a24203851a080c2ec85d105d6154c4f7846704263874002428d840617642ea85bd0ba23964033828d00090bae10181db03221744153cd4500090a3e2248736840723dc2ec85d50b7e1744973889110ed0436101810c84a72bdc20b899684572ce420b89b08423174458f84171349083e0d9806e841706442ac81da8407443c3c38e7483b729e42c1858f232507262dc8a9280cb01945f6408f80ca023a0cac0651e950636032867682f701940c6416780ca0a3a0afc06522b50566032920082530194849412580ca184208ec0650e0903ae032861281af47dc6d0898e817f4654889811904561d92056c31d033e4bba03cc3a513d9010e2b890b8806b01e4599804315e200d4056407b943601ec59880bf165e00644a840bf80f22ccc021891315e102b60a98b2e80f7010c5788079166614dc2f04079943601e44d5807b1a6e2cba03dc8c3015a01ec58a869b015a05ac530804315e20a14360878f0baa16fc1e88b30815b01e497f89aa80f300d45978079162a35140c888c300f7034493a82850e02329a03cc043033a2bc2021c04312a201e459985d90f0a1e3c35c86e9015a2cbc03d8a611436067c3578d5d154a26ac138812f19262b4c101825280f702b4597895100f22ccc02185d900f61e12056c0791666010c2ec87850d7202b46a2819124f2286a056cd4512a201e459980430bb21e1435c8a1b03221abc55280ad166229841768ad304be254403c8b33008617643c5869103b606ec53087850d721abc55282710b7e4b2a056ca610a1e02fc0568d44817f2b4c50d895104be01e459980430bb21e3c374878b0d221e1435c8ee1235a051c15f81db0d5e05ec17586d9039102b60c880791666010c2ec87850d72286c35782ed154901e603c80bf0c0a11dc05640bf943601e4596840512a2010c1b8841518f242b418e8533165d))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c02e8bdd008e2fe40b98b5b00222dfc2db805b00a6143c2dc854306e208d4091405d808e016c029850f0022017404a8b6b16b215dc757809b96e22dcc346851d0e062d8c7e38b60812b014c2db804700b601742878011060e16e45bf8095180e15dc6068c0f0a8614741b88c03024618a437c8fc71801025602985b7008e016c02e80310a1e00442dc8eaf22c218a48d483710a8631f40038c6480bb143c023801116ae2f645f7822d0aee2f9c5f9851d17ed016e02d805d16ae075c5ec405d83b21b3a02dc30716b62f740ea8bf880a7011c00883070b7216dc29d8b71187231f46068577190e0b9c1b882490b6e16e429d8c7d060e30e40eb857916fe306c029817900b6064402e8b4712b6193c3b086c1012a0a1ca4140958b6e23f41838c391a220bdc357865a80bb16dc2dc853b1836014c8c78a4b251a05ac0c5405b80a60c1c61c85b90bf616dc2fb8bf3046606ac553821d050e047a023c011060e16e42fd85b70bee06ec023853b048a2dc461c8c7d00a6016c5f9823303b22a9c47388e50aee1a0202dc3070b7217ec2fb817f0535014e2dc81fb03660c1c61c8bf303fa306a023c0530022026c2dc80bd00ba06cc029850f0022011c28f809500b631a204ac2f90a1e16e42cd85990b6e14ac2a183710aee31bc6338bf71f8e485404a40bd80a60044291852718fa15dc643405d80a6004402e809b96e2147c5b9857716d50176029801100ba31a4636851f0aee31ba02ec01100ba147c023c165008d01760fd80530a1e00442dc859b0b3216dc295854306e2016c02e8c6700663f1c37d87030c6e18cc1178095172a0f145fb405d8aee014a02dc30716fe31fc22a8c5e80a7004418385fb0bee30e46188523184e014c02d82450465016e18380111872148c6138c3100a62f742dc80e880a70c1c2dc85b728720f140d98c2300562e140fd83c6808f0e4c044401188e20a542dc85b7002232045f88387088e14ea008c0f308e20dc40088295060e011c02d82f90136091c029862900ba2f748d48bd880bb0dc4183809517f2075402e4053860e1be48b0814d00a602f20a6c30717ba2f645ed81d7230d02f65fc81d51d5d014e0ec8eaf00a63c04600409b8496004204ac1d92735016e02380f308e20dc40088295060e0e1c61c8bf305f2076405080bd00b5011e2388371052a053417c80f3070e2fcc1838c3903b2028402d86310d6a18ac31b9419009a00442fc859b0b3e17ec2f785f706d202545628155008e026c1258c75181a0c8c0b98125015600a4123818e82ab2fcc1838c390b7217ec2db85f704762e4c0028aa704c60eb45df409b860e30e405081d90496303410e82871a220bdc130809b03f64f8c5c9414d88e20e5428793c881e716dc2dc8b710a7611c42ce94271b9e03dc5ae40bd8c524584757824b1819014e7578c02802305542878295069a0df41b8801116ae2f9c17c8be508c20c1c9ed8bdc80230df41b8834d02aa143c18385990b3a05645ad8b7116be2d8c0298b61064200440e980bd16b100460ac837d16e22d840aa834d16c60dc428780f316b2004475740f396c62d84190805316be0dc428785990b3a02f628f8b7307de0d848c18457060e2d6c2ce80bd02f62d54a1380f31b9d02f62fc85bb0bee051c0a8814d16aa2d3c5a990db098a02f42438413284e50b41ed415986fa0dc41a681550a1e0c1c0188159184e0764050805b0c5245847578c03057209146094159806205541a6837d088e0dc42878307072a056461181d90142016c31486f922c23abc600851f28e6319a0acc03106e2143c183832106c611240ea8c1f17f2147c61e83ef06c21c0c3199021179604040ac444980620dc4287830700ba18a437c916106c23abc1f78bf90a3e30f202ec37100b90d8e190803106e2143c0ec80a100b618a437c8362888f0dc4287830719022dbc61a8c6b006207640508c6300b60c8431486f922c20d841f78c830a3e3abc605437d869a16e42db837d0a8632021bec0891f0a02241c1837d18b90d360aa834d0b7216dc917434d96e232041b5844901110c6604a8ac482ab0c6414a93c916e22fcc1838c39190211240aa82490572306a0acc095173d05561838b7118722fcc62d8c85190e02840ec803102aa0fc40ac4319852a0c1c17c93c918ca2dc461c8bf30142076422390dd098a104c1b883ad00b618ac31b86f1177e2e4c9da8c7506460d3418385f90bf617bc2fb8c8108762b140b781010631111e18393c918722dc414a8bf303b2316c63285b90bf617bc2db8bd70636111c31886b5236607ec00244478226320217cc44716c200fc5ab429588e20dc422f83070bf216e42fd85ef0bee0a541c3941916e230e401982f9158a196460691a90c52068407b8bbd02022f5c0a285bb233202ac85142f988e20a541c39428852b11c423c829507290a6e3db81b2852b11c42dc85b70b3a14ec14a80e11b9d0a562db85b908be14ec28781b303f60c1c2cd85990536196407b81010a622ecc5db8baf052a0be41278bba853716dc2dc845f0a76143c0d981fb08e20dc418385fb0bde0a6c5d38b99173e00cc23e82b301f60bdc18d829504962e7223ec307173e0a1c14e844b17390a6e2db85b908be14ec287847106e216746e7802f0b7206cc18380fb08fa0a1c14e829b1802112c611447d83f60c1c2fd85ef0b6e) (ReplayFast.packedGroup 6 0x3bc9db816d0ba2324c00241b7914e119c44c927313e102160db808502b205bc17886b2836f0564156816e810b05bc0db815901de0ab4108801f04e644c418482452456021414b421182b20ab40db80ef04221c2c156800d00de15ac0408867151a08ea108c159055a06dc00681b500de15ac43382f125d106de0db81590422127c6f5803524ee019c3c28723082e08ac42c89711352034409e4211836e0564033878d0ea21e143ac8157063608ac20b84b9063208444b48a030c9d0c6e033878f0dd21e343a887850d720c6c1918319141e25148e8934f15960bb454b432394462c74462813b23fd0c6e3f088548633119425c41b782b203bc2e7832f08464c340db8c1700dd0c4612085a126c90c1e1a18088860b16d43ca43038ad6126c0dd42f9801a05720f4c1e900690bde325839101110bce16a82a0800f001c8a44013800e004a173c00714190ae600384508543001c39d429b800e148214cc007232d0a5600389a084ef001c3aa4261800e3e4211ac00724f908ce0038d4e845f001c95e422d800e122210ec00727a106260038188840b001c9c04201800e4d1a0fec007260907e60038e8e8397001c9b341c3800e4d0a0ddc0071d0906ae00390ee831f001c261415d800e180a078c0070b5902b600385a70aa101060ae810301fa01046858061000e4cec0c7857e80fb29743ab404182ba0ab408281031a1603f403080670f0a1ae42e8838b07120cb4020835d084a00140f5807d015a001c14c89af065a019c3c786e90f0a1ae45908ab115be173c22691ab0b5a10ec12f91ad203e0b6c2d0407d865a29741db895c80830cb402081b300fa0c0c2328a03143d01f67c78e071e2e3e5c21d84b5163901060f58007065a019c3c286b90b9e0da40d589af01e201f42268041064a2c7418780d112d506ae88680070aca0da4006936709e206d40f68d80831f1bdc76a80670f0a1ae40e59083048e0bcc0c781a983220dca0aec1ab0376041415681031afa06443cd810d00ce1e2c348805503521e6c2ab81c311e605744f441a9835223d20e1c03508160d7424f80670f0a1ce408d83991a510706138827c837735140d582ad00c204140378df30ba200140f689d5110e26bc20741b180ce1e142d7832a83570154156810303560704790806e8357288c23280670f161a440c88d0b10fa06a60ae89ea833748940bd401d800e02240ac817b122e140443d810f098646442088b690f7226b40fb801d0a21036e0bd9225182e3df406d85d1081a02244c984090c95036e20683fd02f605642e880890846342c06d899314aa001c0d88541030613aa0c5caa90ba905ee6a2815882f322f44374173892e00d20b5ca1524f2296a0b2d2bb0b82296c2e98a5082c70d140444159823e014e0298a6882ab093c3bd414f859206a200dc561049a006a0a6c5550267025412f8e628247100404440f9868e0222079c4f3083502f600689c2814f1564086409b800e04ca04ac19f0d89020e156935e80bf21242718423093a0814150405d83364d8a02dc4f1004607e413b82010255014e029828702d60644037814f018a047c0534053850e011e08f8a2880370914a03400780a6016c00385990b3a0c14003801b008d014e02d80070bf217bc02e838d01fa03e426a805280bb001c07e8c5080b72ec45e380070037040c00d85f90bf617bc2fb8318803732045d8801b19060c1c61a800719020e342bb8c768037011c003810500b6031400d8047000e03f42cc859f28ed006e003804701fa0c1c2fd85ef0b6e006a02dc047000e17e42dc85fb0bde16dc2fb805b0206150c562405b808e001c07e805a8037093c18d801a80b7011c02d80070bf216642fd85ef0bee16741828ac480b7040c0034053800e30fc626838b071a312c2fc85990bf617bc2dd85f70b3a0c445e684b5163a10ec91683c8808f2f1c0038c510716001c2cc859d28761172008c37f0111001e0238011060e16e42db80530a1e001c02d805d16b630445fc8b7f230e4584314805f06e2150c61c405d8b6e016c00380530a1e011c00883070b7217ec2fb805d03661edc0b8809516fe020c60381c322c218a402f83710a8631f2041c30716fe026c04485f7060e17ec2dc81b30f6e05c4287805f0c5245840e18082813716e42db83710a860e6a04ac0070bee0c1c2fd85b900ba06cc3db817100b6014c287804700222dac5ac85770136070a02dc053008e00442dc85b700b602545b88543017a0dac5b140bd86ae0e4204ac5b90b6e075c6038c0d0a86020e2878c01282618a437c8fc706d6300a02dc3070b72014c00885b718622d6c5bf8c390a86308c287830706d6309c1f084ca800f004418385b900b606cc10f81fb000e30c45ad8b85012a308a003c00700b616e40d981fb043e011c008808303ae301c5c18c01012b0ee41c08cc28107004402d821f0302165c01585b9036607ec02985b70105001e02d821f002206042cb804b005616e40d981fb00a6011c2db8095000e020e5b58b4916c215dc11783b916e22dcc1a7851d16c5001e2fb85f907ba143c2dc85b70b76001c6038b8f18be2ea449783710896058c1438083023e2412003c50f0aee001c6328c0118ce08b428e8c5c800f143c00386290c561be431b8fc7045e2e4c5ca851d171102561838c3116b62e146118acf000d016e183805d1872)) (q (ReplayFast.packedGroup 6 0x4c029401d8aca13a40f693650ae60942009c0170026007413380670f0a1ae4056827f032201ba00ec01304ea09c42d589390026007406d80cb01820222065c563094e050c4d740c1802e019c00980cb003a036c18182eb006a126c2d5878b0c421e14391807d01da06dc1cc80c10c8e097c36340ed806a019c3c287390236127c62a40db802e01cc00982710196099c03387850d7213a432483a7021a0b041bc8281143e034441840cb803a126c00985ab08890076009826700ce1e1435c801700fa032c00b832f0039032e03989b725b228a2056c0731451017e078828b25ca0b5414581f30459004e009805f014f13a40f682c480bf13a40fc801700e6029c4db4013802613a43308017003b01cc93b4013802e23dc009401789d2158400b85cd1092387402f8d45003a07f407881f914aa33ac1fd8a5723c2011403dc41105ed007602f8017003a16ac03d89af06da4cea03dc27104ce35140c880670f0a1ae442485af06760ed49d2827f0655017e00b801d0ac213a402f850b00920114025872b00f616ac430407b8b9a158427480f100f61734227857308b101ee03d81cf281901ee123824f2739017e00b884909d2017c13989af182a222a02fc56103ea0a5200ec32d002e13a400e8d4500be06bc03d81f904e2019c3c286b91a8a06441da841d28a501ee00e8d4500be01140d78561002e387452b840d01122464156826501ae0dea02fc01d1a8a158400b84e900f6017c07983be80f735140c885611c3a0224033878d0ea21e1435c8849051e0cbc0d68a55061e080c056836d225a349a00ec0170ac20074a2c854b22624ba407784ab048e3f8428e939c803b158400b801d055a032c13894591a8a064403d40cb802e1584274854b21da091c162405fa272351200ec5610586017a00bc5611fe6006c076801710e2022406d82030bb21e343a887850d7205ec0c884e9003a055c16281f72496032a00ec17b032221c404480db002e03b40d3803502b2453c33182030bb21e1439c86b9003a087c8f080450256147434e839902ca044450b8c8d070210540ad41658cea05aa095c08902560dda0acc07d040617643c286b902f221fa076c01d02f606040ac8663085603b40fb827a82b305ec0c8887101b6005c044820302b200d42f38164802f005c00dc5730ef5005e2b0817b003621c400b832d0cc644e400e8181043e05f424d83db0466151c13d938b05ce20520bec16d0c12092434e817d09a212a41d5417d89260eaa00ec5732739005e03e88710036158427485d10566007400b93652699007643880db011201f40be846703161e3c374878b0d221744159817b032213a40cd801d273a1474499891703be46840d88986803b036c044856100fa119c0c5878f0dd217441598181043e06c48f08769130e011400e89408363036c0448467159601f42e882df13c646b20cdc56126c905f62e882b300fa21c42b0801b09d2066c9b2936082b30fa453a411592360222079c5012272072a03ec11502b223ac03e8d45032203cc03382ed0f0a1e2c0e2892c82b301f4079812f85aa15a425040f380e6257409788ff01e611a404481591a8a06440ed8c17033a216a0acc58701e504be6a2819111fe17643c286b90d5e247a079c0f300fa045403387850d7204bc511817d155904be08a812f065e305c3cd885b021904be09788ff022a019c3c286b900fa053e15f8284825f212c47f80d1129103ce0a78c17025e053c03e811500ce1e1c2d7806f02b223c44798d330b0608a4079897082b301bc0c8807d022a019c3c286b90f0e16bc13f82850b1e0314699893b22c635ac19b803510b632ba0a7c84b00fa04540ac806f0452053a0acc07d13b235140a7c8ff022a019c3c286b90322082c14280d111c104be1768115822a01f208fc869029e297208ac8ff08722432079cd450322079a03ec95d00e7047c08a811f046e08bc0d880670f0a01f40978a91025e03cc2b28759091e0564556819100e606ea11bc07d09e6004a117c5e9076d06c60d8855500ce1e142d78842845712742a44115865e03ca043c8ed05920e9c11584cd280101f608a811f00ce1e14043819f00fa06c60f580f28287102c24d83a507a5045608f80670f0e03cc2e88115028615541ac8035001a182c13b41438aaa047c0a18cdd036108ae0f88b78822b047c0978067022a1e120a1c0670f0a03cc16481430069045614f89e481e71554079811f00ce1e143ac811509f2135c27982630f1618841158035173644342b683f321bd08ae08f855506b5045627981148423122c01a41598ab62a7a06ecb23037e2522009c21100260224042815901de0a1c2e880050a8646840fd80dd002e080c081866a8423004c0ac840d011217442a18992802702142e8800501de03740098107039b210403740138ba2021400280dd103a07ec077828702060104009853b1eb2393475683f90c3a372a009c06101de173c3a4836b1b9e004c014822f049e07320acc5d1000a02142e780ef001a3df4108818f0be2056403742118bfa01cc0acc289067a428c0838623040a0fe411b9082810b1744042816d02b2131c2608005031f003415041598ba202140ac879b247a03bc8758c55085a05b410887b906260414115856522e2063c88481ed058a0e3c1b7422b810a05b420d421182b202143cd85cf1492) (q (ReplayFast.packedGroup 6 0x3c403780d30255021e042824105bd02160f9863504f21e9c14182d5059a15949e78243040a20da040c1f30aca02142d4854f010216a416a808a81030204046408583e6159416a879d0482093c41b82df0a9a02061d2808080eb27640e0807500ca03c203ac569086a01d404c83f704ce16942d481c900a60acc44040758aae2764095406982e608141e9403580d2019c01a805300ca00140d7814300fa0822034c2ed006b019c029806900ca156404c808501e601f403792c725ea179c0f381ed03fa0844102803500ea04fa042c09900de04b40788259238d01a603480530b6a02142ac8777221e021c6e8806e810b02d404240c59a8a072a05ac069010e014c104806680d3014c03481b700ce050c4bf806e80d3179c03485eb010e014c033806501e2050c0cb819902da072c43892e6810f019403ec26d01e101a60f6825280cb342c03e806500d20cf4128854324a206140c18661244a045203ec07d00d209447be8c17035901f660b82cf04a2019403e8249028501f6032806904a2033a032c0651a1501e66d78ee7026e389a032c2e300ca03dc05a849d03ea1264034825101ea103417b93cf067e114c0d3406584a201a43bf85fd0a0a142c21185410b9601940e1826080d33df40349281041a07d4171406984a2067460b81a9036e01a40e5853b09b209440e585b1036206cc27c8bf521e501a612881b71a1603140ce8c1702320b8c72e81f50bce01a42da8277050a3744065819700f101a60d4816b00fa021c073806904ae365c4b18b8084ef179c128819d182e06a487842759eee087c66c4263845a337a128c2e30be6171c34a81f50932108c68580f7041a116a08cc4231b7a0b8c0fa820d27d1033e2a18f96815b02b406880ce80bf138c02f92671a8901ce08d847b023201ca0b5c16b1445080e22682f683f3048c2c041bb83f2080c10541a7881a06b4128905882db0c542c6902e82ab07b40dd40d9834e0364304816d0ad20b5c18081552319069e0d3830304e9069e0e581a7028606dc13183af00a509d613181cb036e06c4866805280eb01d409542738ab2019a136c26d00a509c636b89c684db034404c426385620264158826301a2014a131d0cf01e1094e0fe8814840f36bc80482071efd094683184751dcd01d603a80668493072c0cf805284770814324405986e201620c5c371031505f61b8817c846f0dc41af423386e20d92044c407011108be1c08088845b0e0c044422b880a0222114c3750111087e1c28088841f118c044420d88e612aa098c473026100d624680348417124401a4205874e00d2101c3a9006907fe23f803483fb12a401a4127824e00d20fcc431006907de219803483eb125401a41ed892600d20f3c42b0069022e2b2808a83bf15542be41db83a63aba032c5cb0e91013e0278064839f16c450341a58aaa1db20b5c40302d5010e0d2874d0ada501c0f090b900861d6c35240db8b860b4a003c00706dd02de135826901b502369388aaa81030b5402d8081005208ac05b808c839b0ffc0444013802650420e5c0131689039e00980e680d3004c03441c580260f7a0dbc013168d06c60098aa6835f004c49141ad802626420d4c0131339069e00989dc8337004c1dd418d8026510a0c5c01308d905f6009846e82f7004c53d417980262bf20b5c013141105a60098b0282cb004c456415b802623220acc01310ad050e0098960827b004c4d3412d80262b8a095c013161904360098ab481e7004c59f40f180262c92076c013151d038e009898281b7004c51d40cf80262a6a065c01312f102b6009888e8133004c46b4087802625ba042c01311d101f600988fc80f3004c4854073802622da037c01314d9019e00989ba80a7004c516404789360a62020c25f1489004e02980ad008201cc4a5856500ce004c04c804700de1b043c7839c80df06a40374073815a0674033806f0322010402380ad0aca004c03e809900e60e743c2878b0d7218843578aad24ea11943d6888505fe09b2039c0ad0aca004c020809900ce01bc0c88047073a076c3c28d731515019e0208d45015a305c03c8a5513b206440238013073a1e1435c88490181014e00985d10a820cb4020c07300a602b419785cf019e010403781cd05120cf40658061040a10ac0ff4041819e019c3c286b9015a0cbc00985d1010a207404380cb008214ec03989051c99021e0568047002601cc2e880c5010e040c8d5828104ce1c844468a9724ea2ab4205838e819f02b419780130ba214fc06783330f4a1e4408a40cf815a0214077800d0aca041c8d092250622038a065c0ef010a041a023c073145202b42b28013013235142e8804700ce1e144248a5528a6155c50580c38ebe0f3a023c0731452004c0238879018627942f49334818704bc056404780e6011c51480ad09c60a8a023cc17015a004c03e804712c6030c06c8d4513b20e740c8878f06621ba425b91ac818721bc5118013015a00d40238c17075a21e42e885af13a228ac3f78a1524fe106423287850e4604f421e80c313b20324067816906e2063472040c1a4f21abc09640ad80fa004c1ce878b0c421e1435180ad182e01bc1078253032208340ed8970815b01f4009839d0f1618843c286b90d4602b46a28191041a21644b891ff135102b60398a29120a03a4142401789d20f02009c01700e6) (ReplayFast.packedGroup 6 0x14032807d0b8e419429c80290716412c6868039036a06ac2278ff7021500e6019807d20c201240258daf1c4e025c21d80590166062a016c00500fa183c2e3853900523c9c82c802d08a60ae438581b4805b06cc0fd802900fa414c1e683e7065206d411b8171030206ac37d8fe9090a4624a2f4029800a1e24002807d0a7200a47bf80e9005200b47f48245000200847bf81d3047a4022016c1fb00523dfc03e8ee702ea0084016800100a2074c18f9009071601fc8259053048200fc190904101d61a640f1402d8052159400688668053001403e8539067a0a240d98079005205c40c0817f1fd200e40168020807300d4002807d0a720a2419e8079005205fc000805103023fa40c1817103660fd40fd8ee70716412c829832100fe00e4075869903c6410489882f480733b9c03f81fb007200f46d78e27044a03d407f90091d223cd4658812920820fbc041c24f20cd01fe05880af1d2203d4713402d83f601f47738d0d257e402411282411b5e410404b802d03c6480c02c407980fa418477380610092012c686904b1b5e01e47138097061501f6002807d0b8a0ce42f885f50106468491291cd000a00d403e8aa1010617149128f7f2342276c343906104ca04ec103820f00ca01fa041c08320c101f6830807d01073434116904a80fb0f5c82990610452412a013c02725c207bc31a406d806a035c2134043806a06cc07480d704ca09d4046402180fa00d449688ff0086255c42580d102c20084041895d0aaa021c1d19239258e24fc088891f240e15ac0368c9305be16a49b24083806a001401088ff1096010c4ab892d02a615a4044893f13b2022c48f4021800a00d42e388ff1096034421a85b5125a010c4ab88eb0106035c132802112ba2e842b084e30391026601a81b301d2035c1328bde811b00d40d980e901ae0272044c20f060e0734221911d0979010e021893f011a257404488fe811b00140a9807d006a010c49f83070b66048c2ab892d135a0e641de87130ee642f4475811f0f2d010e01a8005011a18142b1804308ee02641f98f45121a23fc4968d45032249e435e8621217a23ac04d88c11096247c04589488133126c87283d32342367417b4043806a001447f895d1e8a24342b1892d0aaa0264475930f0086257a04cc00511fe3d1448682690c0a026c4258a5d258a01f2046c563000a02340a9895c811b001424d933112be305c4a4840b11fe13647a2890d07a6212c06d82048113212c03e80878ab60d240904083806a24b427981b311d6045c06b826517be04e203ec065129101d651188cb00ca019c06880750cfa2ce407c831680eb01f415f807480fb154c2ac855713622c144ec80ca80eb00d403a862101a20c5c91c816d25da2ab4008858113b2238a03ac0d10d7a1c9c142925f032203e46a28b3880d3155c0fc406780ce2c8403a8949142a296c002803502a62b2c12f85c70b6a2064034805f163a01cc4c585e701ba2c8c97a8d8f060a2ddc8998f0506aa15bc06380cd03260b8404484dd02bd01a601a8acb0aa6155c4f78aff001a27640348a9d163a096c0404075800a054c1578d5701de17c455087a5054a0f62033c067163a01cc2f3828c80e707a40024069800a15ac05c4067806a15545658161129210bc51885e707e6100c57f856300d1017e1158a3080b725fc43f40538c1e001201bc26b04d228f201ac2b10009009667b822d2005004e8c19486800b01940298013004a02b40024025804a019c03e8143033204bc0e5402583f6004c2da8025006a02b40cd81c4806b07ec01a4013856a01f4002c025033600148858267010602da002c0050026014c0c68025247200da009c053000a0634012923900e5001602985b5004a0014009805b033617b4360805e80270a9c0d9800501e2014c01285610132019c16882590bce021c040812a800b064400982bf0009004e04c8053004a016c0cd80f1002603442da87970e5217b436092c526fe165407682e50189004e02985b5004a016c0cd85ed0d8203c406887970e5219cc2b292c524be004c2ca8d45039603e40a0840b00d1004e36080d100b6004c0068a1c80e7016c0bd4037806a05ea012c5530aaa072c01b8273016a139c040805309c64e244ec8075011a00940148201259a27b40c8839901821adc889810d00e612c407886dd0131009601280c2811b12b496b92e68103138c04040758aae04ac2aa81cb09c6154c03a8081840a45c203ac555039609cc4ec810d01e215540e580530832026405f83d080bf1abc0568284806f014c03a808d05ae15540e58553006e27644eb80cf163900de03a808d0aaa072c27185570aa605e4040816502aa042406c80ed0b96017c13e80370516214c35b85ab0a3a0e64889941f023502362aa81cb0ab2023203ac5550396156403a808d835204f4029815909c600d40718109047501d602985550396154c03a80b501e20234067c15b01972ab4045c08b021205ca05ac55702550236078849b013215540e580750aa60434045c4e327124dfc08486b7040a46542a781e103e21d9408881bb041607dc014401380260c92043c58f04e209fa040c55702d101be3db817f110d016e0f5808700ea07cc2b281cb05aa01bc63888370322012402d89d525c200a464988db024e06dc2f381ce80df021c03a8081039646fc029830d0132)))) (q (q (ReplayFast.packedGroup 6 0x9c001801f00c6035405680f70efe0722031c0270006004c08180b100c6042c84a90750196083c06f410b80c603fc842822d1a2d03fe06580f9019d033611689c11f2902c600180270026040c00f80d5015a0bdc29e851b0386148c28e90a3009e2d9c02280e904c62aba03cc16316410106020807c809f347c1f18fc8808303e41838078803f004c00180270166009c0818d3d215a08b484c40138042019400180270206007c0018013008233b40418cff03a6210466f40418486011402082410f4d010600f80030026009c0208ced017203dc0808cb719a6018c68b80cb1a7a018c68b8083019e051402580cd037a347c1a58341009e02c41548cca8083000c0818026803f000c01381030006004c032823f003d00d601a804081fb00d447140f5806a21d2002c4210009035e01a80d681e7052c00240f1806a168a077c035157903b601a822681d72a8400240e7932a0012072c0350f71038e01a82aa81bf00d416e40db856e001206cc0350441035601a8d5481a71d9c00240cf806a5132066c035289d032e01a940e818f2d0400240c5a3de0012061d23f0009030665f8004817f1a1c00240bb806a05ba05cc2af000902de01a82d8816b177c00240b38bba0012057c605000902b62ed80048157172400240a58b8a001204fc0351585027601a8872812f00d444d4089806a29f2043c035113d01f601a8aca80f300d455f4077806a213a031c03505e9016601a89f680a314cc002404b8a6e0012024c03512e5011601a8264807f14e4002403386720012018c035148900ae01a8ade804700d4570401f800a020c013865919be33fc69e8537010e007c122942d0461007e0028023007d004e0098055072d004e00280130006009c01582af000a00d429c80270bba176c07b8101008a3ea47398f1d04ca027c0a28049043a0194019803100b218a431581a10c6e007c04f942d03f6366403b81351d9e08e415440498176012403290a2809300d47d48265013e0134019803100b218a4315919b234618dc02582410091012e0fd82190436085c6cc815d00ee04d476793cf03fd01267e185ab03f63e8431a8175290e078c76784852022090c8528fd8808b001429b8539004e176c026823f0cb20914126818904963ddc7438f29206e00c433480590c52047433383f1204e0cd481940339ec608fc7bb402b8026000c010802b000a00d40ea85370a72009c2ed803300f20bbc08080450aaa06942c0876b0eea1d64374864f09f2273426b81c300922334025833d043a0e841cf83f4809300d417781fb03aa3e5478981130c52468c06a86271ed207cc1d040459072272a019c03504ca06cc7bb402b8042075401380131d66213400285370a722d0c0028539037e0abc5344013813a0194009401f81560392009c055072e001401a8013003e00ac0508003004e14e429b80451f923d8c6048fd700661b7c3178733055e040478e807d086e012402888f11252240c27a92f480a305840be4049908e211441983b3106901160028027007f0abc0e8402b800a028401381d91f2e3d8c7c68537049600cc0e88f87050e0a7473481511d7e016200fc023003e037c00140138006012c041828901bd000e00280631c8e14e4044803f012e387c0018013194606d4024800d0042075c707824524d5004e0028003007e018c723853907d5000e00280031c76025c70f803f0112018c7238539004e390c2ee85db035605fc0c08e0f1c2601440158ca3071604140568e391c6a37ec72293ab014a05241f68012805700fc0c08e1302fe383c04b8e1f011207ec031802b1c69000e04b8e1f007e0114651800302fe383c04ec1d7004100ae0eb80a10066027436f4003800a018c7238539007e011465180971c3e02841cc808903f606d401580491c6a000ca1f86a10c72466c02c4045800a00fc0318e470a7201140da80631c8e0e2c71c83e7015e462401f808903f605c40c081e51c2502be0318e47071638e471a92951c8502b62418565031e00341e58352812f001401a803f00c6391c29b823f1c1e022411182150a72009c1218e49067a025c651838b008a38e412092e3055e144ca278e2e812f00fc04482250006018c493809700b200fc11f8e0f0112085470981fb013b18a48d180d4807f380c04e80211c3e01945d580ad033e00fc50a40ad800a018c72385370486392429c8b43047e383c0ea851319460e2c71c409d8042380c0318e47004e390c0ec81d31946383c1c58e391c6a041407e8dfb1bba029412681451ff23922044c035000a018c723853904ca387c0d98e030042021e01a825f115d018e7218e35045a328c03180871c3e391c7218e35045a328c1148e390522383c0228e0303a60082043c0351c6a390c1168ca323424894132800d058d020e0a9800480ff019c459407d80ce20fa03cc005055e009a01fc5550b0200f66c1876a80734ee4002402d80ce218a013c005006a01f401485390a6e009c7bf8021005a419c01e819f168600e456f403d800a00d4016906700fa00a401380210a6e28ac4fb803984be402411f8001063e144c1c59052805b00840138f7f048640240e9824d000100a63c48004804f0014014807d20ca14e414481b303f600b4831803920a60f348f383ed036a079c0b8818102fe04c47f48001056a009c8ea8699230608cc28980828073) (ReplayFast.packedGroup 6 0x35c81d8083003e008403a8065041e02444d4401f803e00b401080350bd617a451e832d013229a400880951d49007e032802d14b6008418e8a69003e154c2ac855712f629444ec8081147a042443f401f805a008401c831d14d2299c01a85b509c600b401080311f9a44cc52880250455007607480ee802f0c542c6858f19e5004617e856505aa07cc3d382410f6d00060598000801702b4000400380ca000400b801f0096041417b8523002200dc0058003003a33e410f901a80173f2410f8ce880070004008801f020a005c02080330006347c2bb8d248007000401b8011003e012c082801705ee143c050821f03ae000c0178057270a18a407d90fb22c23a849d681c72436425c83a820300160a6a01bc0010022007c0258105002e014402082f70a4600cc6908fcb007600dc0eb901c8077000400f8105002e0bdc291801c8023000400f804b020a005c028804105ee148c01d8011008608bc00e8d0080870004008801f00a2012c020803b020a005c17b85232062007602282410039004600f80510096010400b8011000610ec03c40418002007c02080bb0936005c082804f00a2012c021404f8ad603940614041808202ea023c06710a10106000801f0096005c08280510166026c021403b925e097c02040178002007c02580172362103426490dd016626f200bc001003e012c0598689002e18b417c4017803e012c20a80170002007c05980b7008d007e05280b5007617c402780c5003d013e05284e90a5900ee000810500760dac1ca403b814a02d405784150002041402280d7207640d410f8d02806f24bc44440338096147403d402d8172000200ac5e708320054016800101f216cc05c846b078614942aa86250e4a43dc39b84410b0a164c0bb84db007603244e893bd02ce049434281db01e6365c24d8a6e805b28a400ac00101720054016830701a210d42f3803325ea4e4c2ac8b09136e1ae437080af093608d407f91ad004100ce00080b9002a29a2016c0d1083202bc18b8a830f42155c5278a390ab2026c4bb401581a20052014c25904be2362013c5e700e5009601f92fc803f17d42f88245009d005607c8555062d00060108015003e031c012806501b608fc000802714562c8c5a1819f033210eca124027837e009c12092e8804f274400c8a68804b005400f802d004e08fc62780c70486008401480db070e1c1c012402d803e0054063824320da313c02281fb00420fcc2ba906b007e019406080530be2018c00080250e0e06f4054838b08064d4c6878191042a08947f58db111ba0aec57f82d114150096515831d1685007e0298075082a007a00ac021002a029407580bf009600cc057807500ca009412f802b00fa03e4107904c804b005405f804b014a00cc057806500ea03ac010900b1842083c0354015804200b4011803704be402c03090051b3a00948d0801507aa10a401340618452400a01bc029005a28ac0118021007e2d0c12f85551842399a016c029005a00fc036802100de00040df803700aa032c055803300c201c4443824725d101c60108001037e0154065833d10b900de038802d007e01b4010806f000206fc66d809303220a2412780b1006e033460b90a30176043a01bc0e713a229a404280371dbd02c61f982f680e300b401f802100de00041c5838726c2009c02980a9096a02ec1d8402d80de008403880b1005a009c029841480df093412280d3048a03042fa85f1007e01bc03640d3a73a14f2065c9d114d2003c0184071804214f48d080d3057a0194029807100ea032c06b822b1abe156460e8d9681a745ec0138053000d02a651180191671024e00080930151033620980268127024c2898ec480db06cc074806c8197011406b8c20818f012c05f40b1a6c2489415e40638bea0914046804f847e01ba016c011043e341a00fc22b004d004e03388b8801303d45284007845601d2001c0270006004c0818101000e02bc21280c70ef2034c9e281ed06660bdc8a1836f067e134a003c02100c6000c013810305ee007c0698021000e148c02780650aa600245118b1d005a31e418a404f9a3e3f2402781d701da406a016c009163a004c01380030206007c069800700a2154c51180b901f208b45318b6d25e9002600980270006040c00f80d3015a0bdc05880cb045a040466984b11a76080c0048065004203340288b21043a337c0cf802c819b0ccc1b740cb8162009c0018103003e034c056802102020bdc7a384b1212e080c065800700a2148c10e804e8197018c01040b180ca002400f80d3004202c40038062816331e4028806b84262c82004c013004e000c081801f01a600841078d3905ee425403180070a462abc07680cc800f004c2f880d3000e00240358065016223d2035c0650012001c00980270be2034c05c806b016314f42b49095008a083c07e901a80d7154c4838c6125e9002600380130be2034c05880650ac224ba003c0270006004c08185ff017217c406980ad000e0d9c0358009019a288c69c8ced00ca083c50881bf1389001e081800705ed01ae01381030be2034c1b3804e8013004c0138003020617c406980b106ce02b405c85ff05ee019400380cd00d6002467640b18ace14f2003c2450496061c165800680d70c1c07c80cd1a7233b466f820f032e01ac2b4899880c7009c05c80650026)) (q (ReplayFast.packedGroup 5 0x24016887f000a002c0108009005a006420f812f01b10066004801511a100260028021005a0064041825f00521b843b591ad05d201a4000800b005a04bc06f80bd001100a6032806701a21ae40a7401f8a2a14642c8843f0452110200cc0050042002c00a8a69083e0b6c04280ce801700840058019005a016c002401980ca002c0028197008a00542da806701a20a148878019036603c45ef90a080330194002800b032e019c06882850d7a18843538019032e06e200cc005001600b44bf8030801700b40328047000a007c03b80d10032001c0058045009206fc2b084e312c6072406b8e08803f216401680d712f60194023800501a20064003800b04d2170c0df939323861af435b81570d221b0c0ee829300aa03842b084e30392041a00cc015136d00060008006802b001400c8020800b00840028007003e01445154005800a016412f8007002a007c01f8029047e093481e4029800e016412f850f000a14f40148fab037e00b44e84029848608f49ce4015800e016412f850f000a00542b68a29007e158427189ad273a367412293651f56144c812401d8a7a001a002c01d000a06446a2801f802a28a200ec007002a28a402c8051003a28ac01689d104ba04bc4f2400592e2001c00a80051446019450a8a29007e083a002c005002a01445144005895a016412a8015145228ac00289d1216e1a3c34986a30eea06e200ac4f3000e005400f804b013203a40e78a2a803f007c07c8059002a00a4279808d01d225c40d2821f005d007e0328a14802b007c00380150096016451584f70ec21d64374876b03be15b48d682db0f4e297c4f2401f80ca001c0008a150692282c019801d003e21ba019c5e70bd205cc11a89e4803f155400380010b6201646cb842f07e6055c0b0801e802b019400380010b6213cc02c801d142a155401689d110de500c02f89e514460b5400a81ed054100be708917d00b900960258006803f1de4511401d84be0162008c01500e5001e19680650042001c02c825f142a16cc01689d114521554008940313c900460328007004228a400e8555003e016450a80110ada00f40ef401f8042001c02c825f0bd2279419680990022090c61d4007865a001c2c58021004a007c193802a804b001c04c85e90b16179c01080af03da0c9c1798ab0803f001c2c5801f0042097c00d8327004a2ce2003c0650042001c017831d164100be010831d004200e4003801f167200ac12f8025a38e234200ec0d70039001e01c8083000d006e0328012800f009400f801b26de00b40e88007034621ac017400780ca01d4003840d215a3f6c10780dc805f4f04012c039008a) (q (ReplayFast.packedGroup 4 0x44005804d0aaa025409986e10ed6028c8d68ee103be051c25a83e5011e0bec0ca40078006002c0008003004200940028009001e2d0a001c0830003000c00380510012000400685571615003600480010006001c0288019000a2c2c01488d48003000400a8003000e01440028021001226e400980270411000600a849b0006003400040198006001c0288009002100560168003000e014400280210012008c0088a6b00ea097c8e388d4802701941a8400180023bca008c0651645000e00180190041000e032807f00060014468802f1611000e00188d100ca002c001807f0026083c0088b3880270194001807f003a001406880170ab2004c046800101a209bc00b855302e60be2009c02d014e25da001c01d0002019400a800b000a000c010877907e6004c0cf80f9255d0056002800b0042067c00a8065163a08ac0a64019803600140cf801581f25092005c02100ca001c015807d001603e40258009000a025c0688198801700140158555033e13fc3b086c100ca067c03e88bf050a034400c400980ca0054010800b0ad2020c01881bf0b86002403e8005010e038c9c986bd0d7e1c443b18729025e007c044856d01161a7404f83990aae0c1c09183bc802b002400a802a806300240168030805f155c014c30702410066016809c8013) (ReplayFast.packedGroup 1 0x40128009000a001c00180110026155400b400380062d0a003c0031686001c0108003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34914 : (runProg 6 (evenMask 217) (s34914,get4 s34914 0) p34914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [57] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h63 h64 h76 h78 h84 h87 h90 h98 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34914 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4391,(R Z7684 u108 108),(R u1 Z4 1)⟩,⟨Z1080,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1080,Z1080⟩,⟨(R u56 Z2042 56),(R Z6418 u98 98),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3209 126),Z7089,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z292,(R Z4966 u78 78),Z7784,Z292⟩,⟨(R (R Z1311 u28 28) u30 30),Z5524,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2330,(R (R Z6694 u52 52) u108 108),Z2330,Z2330⟩,⟨Z3495,(R Z7240 u98 98),Z3495,Z3495⟩⟩,⟨⟨(R u76 Z584 76),(R Z5088 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1635,(R (R Z5731 u63 63) u127 127),Z1635,Z1635⟩,⟨Z2590,(R Z6835 u108 108),Z2590,Z2590⟩,⟨Z3649,Z7385,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z843 65),Z5229,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,Z6049,Z1831,Z1831⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z6937,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,⟨Z3854,(R (R Z7527 u28 28) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4647 u63 63) u127 127),Z7712,(R u65 Z23 65)⟩,⟨Z1110,(R Z5401 u90 90),Z1110,Z1110⟩,⟨(R u57 Z2102 57),(R Z6495 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3335,(R Z7124 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z340 7),(R Z4992 u78 78),(R Z7823 u108 108),(R u7 Z340 7)⟩,⟨Z1388,Z5560,Z1388,Z1388⟩,⟨Z2403,Z6742,Z2403,Z2403⟩,⟨Z3527,(R Z7267 u98 98),Z3527,Z3527⟩⟩,⟨⟨Z621,(R Z5116 u84 84),Z621,Z621⟩,⟨(R u1 Z1663 1),(R (R Z5778 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2647,(R (R Z6859 u98 98) u108 108),Z2647,Z2647⟩,⟨Z3707,Z7428,Z3707,Z3707⟩⟩,⟨⟨Z880,Z5270,Z880,Z880⟩,⟨(R Z1895 u53 53),Z6127,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 Z2955 121),(R Z6980 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3879,Z7573,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4913 u78 78) u84 84),(R Z7736 u28 28),(R u65 Z62 65)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5432,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R Z2161 u46 46),(R (R Z6539 u28 28) u98 98),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3382,Z7162,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z431 65),(R Z5034 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1474,Z5606,Z1474,Z1474⟩,⟨Z2484,Z6766,Z2484,Z2484⟩,⟨Z3570,Z7315,Z3570,Z3570⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5149 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1720,Z5855,Z1720,Z1720⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6879 u52 52) u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3750,Z7458,Z3750,Z3750⟩⟩,⟨⟨(R Z938 u23 23),(R Z5315 u90 90),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1949 u46 46),Z6269,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3022 57),(R Z7023 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4151 u84 84),Z7599,(R Z4151 u84 84),(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4940 u78 78) u90 90),(R (R Z7759 u28 28) u108 108),(R u76 Z182 76)⟩,⟨(R Z1203 u23 23),(R (R Z5487 u63 63) u127 127),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u107 Z2241 107),(R Z6611 u98 98),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3441,(R Z7200 u52 52),Z3441,Z3441⟩⟩,⟨⟨Z493,(R Z5063 u84 84),Z493,Z493⟩,⟨Z1559,(R (R Z5646 u63 63) u127 127),Z1559,Z1559⟩,⟨(R u121 Z2535 121),(R Z6802 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,Z7348,Z3615,Z3615⟩⟩,⟨⟨Z774,(R (R (R Z5192 u63 63) u84 84) u127 127),Z774,Z774⟩,⟨Z1788,(R Z5998 u98 98),Z1788,Z1788⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6899 u52 52),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,⟨Z3783,Z7495,Z3783,Z3783⟩⟩,⟨⟨Z1023,(R Z5335 u90 90),Z1023,Z1023⟩,⟨(R u7 Z1984 7),(R Z6362 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3120 u108 108),Z7052,(R Z3120 u108 108),(R Z3120 u108 108)⟩,⟨(R Z4263 u90 90),Z7637,(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4511 u63 63) u127 127),(R Z7692 u28 28),(R u1 Z9 1)⟩,⟨Z1092,(R Z5371 u90 90),Z1092,Z1092⟩,⟨Z2052,Z6431,Z2052,Z2052⟩,⟨(R u126 Z3306 126),Z7096,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R Z4971 u78 78),(R Z7791 u108 108),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨Z1355,(R (R Z5531 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2339,Z6713,Z2339,Z2339⟩,⟨Z3503,(R Z7244 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z5094 u84 84),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1640,(R (R Z5742 u63 63) u127 127),Z1640,Z1640⟩,⟨(R Z2610 u98 98),(R Z6841 u28 28),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3665,(R Z7392 u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z853 65),Z5240,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1851,Z6074,Z1851,Z1851⟩,⟨(R u57 Z2941 57),Z6941,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3861,(R Z7535 u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4687,(R Z7719 u108 108),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1116,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1116,Z1116⟩,⟨(R u121 Z2119 121),Z6507,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3351,(R (R Z7133 u28 28) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z344 7),(R Z5000 u78 78),(R (R Z7838 u52 52) u108 108),(R u7 Z344 7)⟩,⟨Z1392,Z5567,Z1392,Z1392⟩,⟨(R u107 Z2428 107),Z6748,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3533,(R Z7281 u52 52),Z3533,Z3533⟩⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),(R Z5121 u84 84),(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨(R u1 Z1672 1),Z5818,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2659,Z6864,Z2659,Z2659⟩,⟨Z3713,Z7439,Z3713,Z3713⟩⟩,⟨⟨Z885,(R (R Z5276 u63 63) u127 127),Z885,Z885⟩,⟨(R u117 Z1914 117),Z6150,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2962 121),(R Z6990 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4055 u78 78),Z7583,(R Z4055 u78 78),(R Z4055 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4919 u78 78) u84 84),(R (R Z7742 u28 28) u98 98),(R u65 Z67 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5447,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R Z2187 u98 98),(R Z6547 u28 28),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3388,Z7166,Z3388,Z3388⟩⟩,⟨⟨Z447,(R Z5040 u78 78),Z447,Z447⟩,⟨Z1487,Z5615,Z1487,Z1487⟩,⟨Z2495,Z6773,Z2495,Z2495⟩,⟨Z3579,Z7321,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,Z5954,Z1729,Z1729⟩,⟨(R (R u117 Z2766 117) u125 125),Z6887,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3756,(R (R Z7464 u98 98) u108 108),Z3756,Z3756⟩⟩,⟨⟨(R Z943 u23 23),(R Z5320 u90 90),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1954,Z6298,Z1954,Z1954⟩,⟨(R u121 Z3048 121),(R Z7031 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4191 u90 90),(R Z7607 u98 98),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4946 u78 78) u90 90),(R (R Z7763 u28 28) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5498 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2259,Z6634,Z2259,Z2259⟩,⟨Z3447,Z7210,Z3447,Z3447⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z5071 u84 84),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R Z1578 u23 23) u63 63),(R (R Z5662 u63 63) u127 127),(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6810 u98 98),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3619,(R (R Z7358 u28 28) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R Z783 u12 12),(R Z5198 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u107 Z1793 107),Z6007,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u126 Z2816 126),Z6906,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3824,Z7507,Z3824,Z3824⟩⟩,⟨⟨(R (R Z1049 u23 23) u53 53),(R Z5341 u90 90),(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨(R u7 Z1992 7),Z6377,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7061,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨(R Z4291 u90 90),(R Z7647 u28 28),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4551 u63 63) u127 127),Z7699,(R u1 Z13 1)⟩,⟨(R Z1101 u30 30),(R Z5377 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6450,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3319,Z7112,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4978 u63 63) u78 78) u127 127),(R (R Z7801 u52 52) u98 98),(R u7 Z304 7)⟩,⟨(R Z1364 u28 28),(R (R Z5541 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2346 u125 125),Z6720,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3512,(R Z7252 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z599,(R Z5103 u84 84),Z599,Z599⟩,⟨Z1649,Z5762,Z1649,Z1649⟩,⟨Z2626,(R (R Z6846 u28 28) u52 52),Z2626,Z2626⟩,⟨Z3675,Z7405,Z3675,Z3675⟩⟩,⟨⟨Z864,Z5248,Z864,Z864⟩,⟨(R (R Z1866 u98 98) u108 108),Z6083,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u57 Z2945 57),(R Z6955 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3866,Z7552,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4904 u78 78) u84 84),(R Z7723 u108 108),(R u1 Z38 1)⟩,⟨Z1123,Z5419,Z1123,Z1123⟩,⟨(R u121 Z2126 121),Z6514,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,(R Z7141 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z398 1),(R Z5014 u78 78),(R (R Z7849 u52 52) u108 108),(R u1 Z398 1)⟩,⟨(R u76 Z1439 76),(R (R Z5576 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2461,Z6752,Z2461,Z2461⟩,⟨Z3547,(R Z7299 u98 98),Z3547,Z3547⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5128 u84 84),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u65 Z1700 65),(R (R Z5831 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,(R Z6870 u108 108),Z2665,Z2665⟩,⟨Z3727,(R (R Z7445 u28 28) u98 98),Z3727,Z3727⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5297 u63 63) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1928,Z6178,Z1928,Z1928⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6997 u28 28) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4079 u78 78),(R (R Z7589 u28 28) u98 98),(R Z4079 u78 78),(R Z4079 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4927 u78 78),(R Z7748 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u87 Z1177 87),(R (R Z5463 u63 63) u127 127),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u107 Z2232 107),(R (R Z6562 u28 28) u52 52),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3415,Z7179,Z3415,Z3415⟩⟩,⟨⟨Z459,(R (R (R Z5046 u63 63) u78 78) u127 127),Z459,Z459⟩,⟨(R Z1499 u125 125),Z5630,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2503 u108 108),Z6787,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3595,(R Z7328 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1736,Z5963,Z1736,Z1736⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6891 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3762,(R Z7475 u108 108),Z3762,Z3762⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5326 u63 63) u90 90) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1966,Z6327,Z1966,Z1966⟩,⟨Z3071,Z7038,Z3071,Z3071⟩,⟨Z4215,(R Z7619 u108 108),Z4215,Z4215⟩⟩⟩,⟨⟨⟨Z263,(R Z4952 u78 78),(R (R Z7768 u28 28) u52 52),Z263⟩,⟨(R u121 Z1274 121),Z5511,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2268 u12 12),Z6653,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3456,Z7221,Z3456,Z3456⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z5075 u84 84) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u87 Z1584 87),(R (R Z5686 u63 63) u127 127),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6818,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3633,(R Z7366 u108 108),Z3633,Z3633⟩⟩,⟨⟨Z811,(R (R (R Z5207 u63 63) u90 90) u127 127),Z811,Z811⟩,⟨Z1818,(R Z6022 u52 52),Z1818,Z1818⟩,⟨(R (R (R Z2851 u23 23) u53 53) u63 63),Z6920,(R (R (R Z2851 u23 23) u53 53) u63 63),(R (R (R Z2851 u23 23) u53 53) u63 63)⟩,⟨Z3830,(R Z7514 u98 98),Z3830,Z3830⟩⟩,⟨⟨(R u117 Z1056 117),(R Z5346 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1997 7),(R Z6386 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3201 126),Z7067,(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7661 u98 98),(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4585 u63 63) u127 127),(R Z7706 u98 98),(R u1 Z17 1)⟩,⟨Z1105,(R Z5391 u90 90),Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z6471,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3325,(R Z7120 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z336 7),(R Z4985 u78 78),(R (R Z7810 u52 52) u98 98),(R u7 Z336 7)⟩,⟨Z1372,Z5546,Z1372,Z1372⟩,⟨(R u126 Z2386 126),Z6732,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3521,(R Z7261 u108 108),Z3521,Z3521⟩⟩,⟨⟨Z609,(R Z5108 u84 84),Z609,Z609⟩,⟨Z1654,Z5769,Z1654,Z1654⟩,⟨(R Z2638 u52 52),(R Z6852 u108 108),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3690,(R Z7413 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z876,Z5261,Z876,Z876⟩,⟨Z1871,Z6102,Z1871,Z1871⟩,⟨(R u121 Z2949 121),Z6966,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3875,(R Z7561 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4908 u78 78) u84 84),(R Z7727 u108 108),(R u1 Z42 1)⟩,⟨Z1127,Z5425,Z1127,Z1127⟩,⟨Z2140,(R Z6526 u52 52),Z2140,Z2140⟩,⟨Z3375,Z7153,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5020 u63 63) u78 78) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1464,Z5596,Z1464,Z1464⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6760 u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3564,(R Z7303 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z663,(R Z5138 u84 84),Z663,Z663⟩,⟨Z1713,(R (R Z5842 u63 63) u127 127),Z1713,Z1713⟩,⟨Z2706,(R Z6874 u108 108),Z2706,Z2706⟩,⟨Z3735,(R (R Z7451 u28 28) u52 52),Z3735,Z3735⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5306 u63 63) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1937,Z6191,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7007 u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4115 u78 78),(R (R Z7593 u28 28) u108 108),(R Z4115 u78 78),(R Z4115 u78 78)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4936 u63 63) u78 78) u127 127),(R Z7754 u28 28),(R Z163 u12 12)⟩,⟨(R u56 Z1197 56),Z5471,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6579,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3425,Z7187,Z3425,Z3425⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z5057 u84 84) u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5636,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u57 Z2509 57),Z6795,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3609,Z7338,Z3609,Z3609⟩⟩,⟨⟨Z761,(R Z5178 u84 84),Z761,Z761⟩,⟨Z1766,Z5978,Z1766,Z1766⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6895,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3776,(R (R Z7484 u52 52) u108 108),Z3776,Z3776⟩⟩,⟨⟨Z982,(R Z5330 u90 90),Z982,Z982⟩,⟨Z1974,Z6350,Z1974,Z1974⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7045 u98 98),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨Z4231,Z7624,Z4231,Z4231⟩⟩⟩,⟨⟨⟨Z269,(R Z4959 u78 78),Z7776,Z269⟩,⟨(R u121 Z1280 121),Z5516,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2318 u46 46),(R Z6675 u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3471,Z7232,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5081 u84 84) u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1614,(R (R Z5701 u63 63) u127 127),Z1614,Z1614⟩,⟨(R Z2582 u52 52),(R Z6831 u98 98),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3642,(R (R Z7375 u52 52) u98 98),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z823 1),Z5220,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1823,Z6031,Z1823,Z1823⟩,⟨(R u56 Z2894 56),Z6925,(R u56 Z2894 56),(R u56 Z2894 56)⟩,⟨Z3835,(R Z7518 u108 108),Z3835,Z3835⟩⟩,⟨⟨(R u117 Z1067 117),(R Z5353 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2035,Z6406,Z2035,Z2035⟩,⟨(R u126 Z3205 126),Z7076,(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨Z4369,Z7677,Z4369,Z4369⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4399,(R (R Z7689 u28 28) u98 98),(R u1 Z5 1)⟩,⟨Z1082,(R Z5363 u90 90),Z1082,Z1082⟩,⟨(R u56 Z2044 56),Z6422,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7090,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R Z4967 u78 78),Z7786,(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R Z1312 u28 28),Z5525,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2332,(R Z6698 u108 108),Z2332,Z2332⟩,⟨Z3498,Z7241,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z586 76),(R Z5089 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1637,Z5736,Z1637,Z1637⟩,⟨Z2599,(R Z6837 u52 52),Z2599,Z2599⟩,⟨Z3651,(R Z7386 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z845 65),Z5233,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,Z6050,Z1833,Z1833⟩,⟨(R u57 Z2938 57),(R Z6938 u98 98),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3858,(R (R Z7529 u28 28) u52 52),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4651,Z7713,(R u65 Z31 65)⟩,⟨Z1113,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1113,Z1113⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6502 u98 98),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3337,(R Z7126 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z341 7),(R Z4995 u78 78),(R (R Z7828 u52 52) u108 108),(R u7 Z341 7)⟩,⟨Z1389,Z5564,Z1389,Z1389⟩,⟨Z2405,Z6743,Z2405,Z2405⟩,⟨Z3528,Z7272,Z3528,Z3528⟩⟩,⟨⟨Z623,(R Z5117 u84 84),Z623,Z623⟩,⟨(R u1 Z1666 1),(R (R Z5782 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2649,(R (R Z6861 u52 52) u98 98),Z2649,Z2649⟩,⟨Z3708,(R Z7430 u108 108),Z3708,Z3708⟩⟩,⟨⟨Z881,Z5271,Z881,Z881⟩,⟨Z1902,(R Z6130 u28 28),Z1902,Z1902⟩,⟨(R u121 Z2956 121),(R Z6982 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3881,(R Z7574 u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4914 u78 78) u84 84),(R (R Z7737 u28 28) u108 108),(R u65 Z63 65)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5438,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R Z2162 u46 46),(R Z6542 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3384,(R Z7163 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z436,(R (R (R Z5035 u63 63) u78 78) u127 127),Z436,Z436⟩,⟨Z1476,(R (R Z5607 u63 63) u127 127),Z1476,Z1476⟩,⟨Z2488,Z6767,Z2488,Z2488⟩,⟨Z3572,(R Z7316 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z707 7),(R Z5150 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,(R (R Z5856 u63 63) u127 127),Z1723,Z1723⟩,⟨(R (R Z2718 u84 84) u120 120),Z6884,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3752,(R Z7459 u52 52),Z3752,Z3752⟩⟩,⟨⟨(R Z940 u23 23),(R Z5316 u90 90),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1950 u46 46),Z6270,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z3033 57),Z7024,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4159 u84 84),Z7600,(R Z4159 u84 84),(R Z4159 u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z4942 u78 78) u90 90),(R Z7760 u28 28),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u87 Z1210 87),Z5488,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2253,(R (R Z6614 u98 98) u108 108),Z2253,Z2253⟩,⟨Z3443,Z7202,Z3443,Z3443⟩⟩,⟨⟨(R Z514 u12 12),(R Z5066 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1565,(R (R Z5652 u63 63) u127 127),Z1565,Z1565⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6804 u52 52),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3616,(R Z7349 u108 108),Z3616,Z3616⟩⟩,⟨⟨Z778,(R Z5195 u90 90),Z778,Z778⟩,⟨(R Z1789 u43 43),Z6002,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6900,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,⟨Z3784,Z7496,Z3784,Z3784⟩⟩,⟨⟨(R Z1044 u23 23),(R Z5338 u90 90),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1986 7),Z6366,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3121 u108 108),Z7056,(R Z3121 u108 108),(R Z3121 u108 108)⟩,⟨(R Z4271 u90 90),(R Z7639 u108 108),(R Z4271 u90 90),(R Z4271 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4515,(R (R Z7693 u28 28) u108 108),(R u1 Z10 1)⟩,⟨(R Z1097 u30 30),(R (R (R Z5372 u63 63) u90 90) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2067,(R Z6434 u108 108),Z2067,Z2067⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7097 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4972 u78 78),(R (R Z7792 u52 52) u108 108),(R (R Z298 u69 69) u78 78)⟩,⟨Z1358,Z5532,Z1358,Z1358⟩,⟨(R Z2342 u125 125),Z6714,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3505,(R Z7246 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5100 u84 84),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1642,(R (R Z5746 u63 63) u127 127),Z1642,Z1642⟩,⟨(R Z2611 u98 98),(R Z6842 u28 28),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3668,(R (R Z7393 u52 52) u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z854 65),Z5241,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1854,Z6077,Z1854,Z1854⟩,⟨(R u57 Z2942 57),(R Z6942 u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3862,(R Z7540 u98 98),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4691 u63 63) u127 127),Z7720,Z35⟩,⟨Z1118,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1118,Z1118⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6509,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3352,(R (R Z7135 u28 28) u52 52),Z3352,Z3352⟩⟩,⟨⟨Z387,(R (R (R Z5001 u63 63) u78 78) u127 127),(R Z7839 u108 108),Z387⟩,⟨Z1393,Z5570,Z1393,Z1393⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6749,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3534,(R Z7287 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),(R Z5125 u84 84),(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨(R u1 Z1678 1),Z5821,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2660,(R Z6865 u108 108),Z2660,Z2660⟩,⟨Z3715,(R Z7440 u108 108),Z3715,Z3715⟩⟩,⟨⟨Z887,(R (R Z5291 u63 63) u127 127),Z887,Z887⟩,⟨(R (R Z1919 u69 69) u103 103),Z6151,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2963 121),(R (R Z6993 u28 28) u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4059 u78 78) u90 90),(R Z7584 u108 108),(R (R Z4059 u78 78) u90 90),(R (R Z4059 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z4920 u63 63) u78 78) u84 84) u127 127),(R (R Z7743 u28 28) u98 98),(R u65 Z69 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5452,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z6550 u28 28),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3390,(R Z7167 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z450,(R (R (R Z5041 u63 63) u78 78) u127 127),Z450,Z450⟩,⟨(R Z1495 u125 125),(R (R Z5616 u63 63) u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2500,Z6774,Z2500,Z2500⟩,⟨Z3589,(R Z7322 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z716 7),(R Z5165 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1732,Z5958,Z1732,Z1732⟩,⟨(R (R u117 Z2767 117) u125 125),Z6888,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3757,Z7468,Z3757,Z3757⟩⟩,⟨⟨(R u87 Z954 87),(R Z5321 u90 90),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1959,Z6306,Z1959,Z1959⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7032 u52 52) u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,⟨Z4195,(R (R Z7608 u98 98) u108 108),Z4195,Z4195⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4947 u78 78) u90 90),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1242 57),(R (R Z5502 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6638 u108 108),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3451,(R Z7211 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1579 u23 23) u63 63),Z5670,(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨(R u121 Z2547 121),Z6812,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,(R (R Z7360 u28 28) u52 52),Z3620,Z3620⟩⟩,⟨⟨(R Z784 u12 12),(R Z5201 u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u107 Z1799 107),Z6010,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u126 Z2818 126),Z6911,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3827,(R Z7508 u108 108),Z3827,Z3827⟩⟩,⟨⟨(R u87 Z1051 87),(R Z5342 u90 90),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u7 Z1993 7),Z6378,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z3181 62),Z7062,(R u62 Z3181 62),(R u62 Z3181 62)⟩,⟨(R Z4305 u90 90),(R (R Z7648 u28 28) u108 108),(R Z4305 u90 90),(R Z4305 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4559,(R Z7701 u108 108),(R u1 Z14 1)⟩,⟨(R Z1102 u30 30),(R Z5380 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6466,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z3321,Z7113,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z306 7),(R Z4979 u78 78),(R (R Z7806 u52 52) u98 98),(R u7 Z306 7)⟩,⟨(R Z1365 u28 28),Z5543,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2377 126),Z6725,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3515,(R (R Z7253 u28 28) u108 108),Z3515,Z3515⟩⟩,⟨⟨Z602,(R Z5104 u84 84),Z602,Z602⟩,⟨Z1650,Z5763,Z1650,Z1650⟩,⟨Z2632,(R Z6847 u28 28),Z2632,Z2632⟩,⟨Z3677,Z7406,Z3677,Z3677⟩⟩,⟨⟨Z866,Z5251,Z866,Z866⟩,⟨(R Z1867 u98 98),(R Z6094 u52 52),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u57 Z2946 57),(R Z6957 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3868,(R Z7553 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4905 u78 78) u84 84) u90 90),Z7724,(R u1 Z39 1)⟩,⟨Z1124,Z5421,Z1124,Z1124⟩,⟨(R u121 Z2128 121),Z6515,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3359,(R Z7146 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z405 1),(R Z5015 u78 78),(R Z7850 u108 108),(R u1 Z405 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5580 u63 63) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2463,Z6753,Z2463,Z2463⟩,⟨Z3548,Z7300,Z3548,Z3548⟩⟩,⟨⟨Z653,(R Z5131 u84 84),Z653,Z653⟩,⟨(R u65 Z1701 65),(R (R Z5837 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2694,Z6871,Z2694,Z2694⟩,⟨Z3729,(R Z7447 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5298,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1930,Z6182,Z1930,Z1930⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6999 u28 28) u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4093 u78 78),(R Z7590 u28 28),(R Z4093 u78 78),(R Z4093 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4930 u78 78),(R Z7749 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,Z5465,Z1182,Z1182⟩,⟨(R u107 Z2233 107),(R Z6566 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3417,Z7182,Z3417,Z3417⟩⟩,⟨⟨Z460,(R Z5049 u78 78),Z460,Z460⟩,⟨(R u126 Z1530 126),(R (R Z5631 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2505 u108 108),Z6788,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3596,Z7332,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z723 7),(R Z5172 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1737,Z5966,Z1737,Z1737⟩,⟨Z2772,Z6892,Z2772,Z2772⟩,⟨Z3763,(R Z7477 u52 52),Z3763,Z3763⟩⟩,⟨⟨Z971,(R Z5327 u90 90),Z971,Z971⟩,⟨(R Z1971 u98 98),Z6331,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7040,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,⟨Z4223,(R Z7621 u52 52),Z4223,Z4223⟩⟩⟩,⟨⟨⟨Z264,(R Z4953 u78 78),(R Z7770 u98 98),Z264⟩,⟨(R u121 Z1276 121),Z5513,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,Z6655,Z2295,Z2295⟩,⟨Z3458,Z7222,Z3458,Z3458⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5077 u84 84) u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u87 Z1590 87),Z5691,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2560,Z6823,Z2560,Z2560⟩,⟨Z3635,Z7367,Z3635,Z3635⟩⟩,⟨⟨(R u1 Z814 1),Z5209,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1819,Z6026,Z1819,Z1819⟩,⟨(R u117 (R u87 Z2864 87) 117),Z6921,(R u117 (R u87 Z2864 87) 117),(R u117 (R u87 Z2864 87) 117)⟩,⟨Z3831,Z7515,Z3831,Z3831⟩⟩,⟨⟨(R u117 Z1058 117),(R Z5347 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2030,(R Z6394 u52 52),Z2030,Z2030⟩,⟨(R u126 Z3202 126),Z7073,(R u126 Z3202 126),(R u126 Z3202 126)⟩,⟨Z4315,Z7673,Z4315,Z4315⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4587 u63 63) u127 127),(R Z7707 u98 98),(R u1 Z18 1)⟩,⟨Z1106,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1106,Z1106⟩,⟨(R u57 Z2091 57),(R Z6486 u52 52),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3326,Z7121,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z337 7),(R Z4986 u78 78),(R (R (R Z7813 u52 52) u98 98) u108 108),(R u7 Z337 7)⟩,⟨Z1373,Z5549,Z1373,Z1373⟩,⟨(R u126 Z2388 126),Z6733,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3522,Z7262,Z3522,Z3522⟩⟩,⟨⟨Z611,(R Z5109 u84 84),Z611,Z611⟩,⟨Z1656,Z5772,Z1656,Z1656⟩,⟨Z2642,(R Z6854 u52 52),Z2642,Z2642⟩,⟨Z3691,Z7417,Z3691,Z3691⟩⟩,⟨⟨Z877,Z5262,Z877,Z877⟩,⟨Z1873,Z6103,Z1873,Z1873⟩,⟨(R u121 Z2951 121),(R Z6967 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3876,(R (R Z7562 u52 52) u108 108),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4909 u78 78) u84 84),(R (R Z7728 u52 52) u108 108),(R u1 Z43 1)⟩,⟨Z1128,Z5429,Z1128,Z1128⟩,⟨Z2151,(R Z6527 u52 52),Z2151,Z2151⟩,⟨Z3376,Z7158,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z422 65),(R Z5029 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1469 u30 30),(R (R Z5597 u63 63) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6763,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3566,Z7307,Z3566,Z3566⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5141 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1715,Z5845,Z1715,Z1715⟩,⟨(R (R Z2714 u84 84) u120 120),Z6875,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3737,Z7455,Z3737,Z3737⟩⟩,⟨⟨Z917,(R (R Z5312 u63 63) u127 127),Z917,Z917⟩,⟨Z1943,Z6198,Z1943,Z1943⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7010 u98 98),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R (R Z4119 u63 63) u78 78) u127 127),(R Z7594 u28 28),(R (R (R Z4119 u63 63) u78 78) u127 127),(R (R (R Z4119 u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4937 u78 78) u90 90),(R (R Z7755 u28 28) u108 108),Z164⟩,⟨(R u56 Z1198 56),(R (R Z5472 u63 63) u127 127),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6594 u52 52),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3427,Z7191,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z470 76),(R Z5060 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1553,(R (R Z5637 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u57 Z2515 57),(R Z6796 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3611,(R Z7339 u108 108),Z3611,Z3611⟩⟩,⟨⟨Z762,(R Z5181 u84 84),Z762,Z762⟩,⟨Z1768,Z5986,Z1768,Z1768⟩,⟨(R u62 Z2789 62),Z6896,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3778,(R Z7486 u52 52),Z3778,Z3778⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5332 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1975 u98 98),Z6354,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z3106,Z7047,Z3106,Z3106⟩,⟨(R (R Z4251 u63 63) u127 127),(R Z7625 u52 52),(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z270,(R Z4960 u78 78),(R Z7778 u108 108),Z270⟩,⟨(R Z1282 u90 90),Z5519,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2319 u46 46),Z6679,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3472,Z7233,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5082 u84 84) u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5707 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2584 u52 52),Z6832,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3644,Z7377,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5221 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1825,Z6037,Z1825,Z1825⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z6926,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,⟨Z3837,(R Z7520 u52 52),Z3837,Z3837⟩⟩,⟨⟨Z1076,(R Z5355 u90 90),Z1076,Z1076⟩,⟨(R u56 Z2036 56),(R Z6410 u28 28),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3206 126),Z7077,(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨Z4371,(R Z7678 u108 108),Z4371,Z4371⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4419 u63 63) u127 127),(R Z7690 u28 28),(R u1 Z6 1)⟩,⟨Z1086,(R Z5366 u90 90),Z1086,Z1086⟩,⟨(R u56 Z2047 56),Z6426,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3302 126),(R Z7091 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R Z4968 u78 78),(R Z7787 u108 108),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5526,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2334,(R Z6702 u52 52),Z2334,Z2334⟩,⟨Z3500,Z7242,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z589 76),(R Z5091 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1638,(R (R Z5737 u63 63) u127 127),Z1638,Z1638⟩,⟨(R Z2607 u98 98),Z6838,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3661,Z7387,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5234 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1836,Z6058,Z1836,Z1836⟩,⟨(R u57 Z2939 57),Z6939,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3859,Z7533,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4671 u63 63) u127 127),(R Z7714 u108 108),(R u65 Z32 65)⟩,⟨Z1114,(R Z5403 u90 90),Z1114,Z1114⟩,⟨(R u121 Z2115 121),(R Z6503 u98 98),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3339,(R Z7131 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z342 7),(R Z4996 u78 78),Z7836,(R u7 Z342 7)⟩,⟨Z1390,(R (R Z5565 u63 63) u127 127),Z1390,Z1390⟩,⟨(R Z2423 u43 43),(R Z6744 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3530,Z7278,Z3530,Z3530⟩⟩,⟨⟨Z625,(R Z5119 u84 84),Z625,Z625⟩,⟨(R u1 Z1668 1),(R (R Z5788 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2655,(R Z6862 u98 98),Z2655,Z2655⟩,⟨Z3710,(R Z7434 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z882,Z5272,Z882,Z882⟩,⟨(R u117 Z1903 117),(R Z6131 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2957 121),Z6986,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4049 u78 78) u84 84),(R Z7578 u28 28),(R (R Z4049 u78 78) u84 84),(R (R Z4049 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4915 u78 78) u84 84),(R (R Z7739 u28 28) u52 52),(R u65 Z64 65)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5442 u63 63) u127 127),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z6545 u28 28),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3385,Z7164,Z3385,Z3385⟩⟩,⟨⟨Z440,(R Z5036 u78 78),Z440,Z440⟩,⟨Z1484,Z5610,Z1484,Z1484⟩,⟨Z2489,Z6768,Z2489,Z2489⟩,⟨Z3574,Z7319,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z710 7),(R Z5151 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,(R (R Z5862 u63 63) u127 127),Z1724,Z1724⟩,⟨(R u117 Z2755 117),Z6885,(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3753,(R Z7462 u98 98),Z3753,Z3753⟩⟩,⟨⟨Z941,(R Z5317 u90 90),Z941,Z941⟩,⟨Z1952,Z6271,Z1952,Z1952⟩,⟨(R u121 Z3046 121),(R Z7025 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4167 u84 84),(R Z7601 u108 108),(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4944 u78 78) u90 90),(R (R Z7761 u28 28) u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5492,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2254,(R (R Z6622 u52 52) u98 98),Z2254,Z2254⟩,⟨Z3445,Z7204,Z3445,Z3445⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5067 u84 84),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1574 u23 23),Z5653,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u121 Z2541 121),Z6807,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3617,(R Z7356 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R Z779 u12 12),(R Z5196 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1790 u43 43),Z6005,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6904,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨Z3789,(R Z7499 u52 52),Z3789,Z3789⟩⟩,⟨⟨(R (R Z1046 u23 23) u53 53),(R (R (R Z5339 u63 63) u90 90) u127 127),(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨(R u7 Z1987 7),(R Z6370 u98 98),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3123 u108 108),Z7059,(R Z3123 u108 108),(R Z3123 u108 108)⟩,⟨(R Z4275 u90 90),(R Z7641 u52 52),(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4523,(R (R Z7695 u28 28) u52 52),(R u1 Z11 1)⟩,⟨(R Z1098 u30 30),(R Z5375 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6442 u52 52),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3317,Z7101,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z302 7),(R Z4973 u78 78),(R Z7798 u98 98),(R u7 Z302 7)⟩,⟨Z1361,Z5535,Z1361,Z1361⟩,⟨(R Z2344 u125 125),Z6715,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3506,Z7247,Z3506,Z3506⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R (R Z5101 u63 63) u84 84) u127 127),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1643,(R (R Z5752 u63 63) u127 127),Z1643,Z1643⟩,⟨(R Z2612 u98 98),(R Z6843 u28 28),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3670,(R Z7394 u108 108),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z856 65),Z5245,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1863,Z6079,Z1863,Z1863⟩,⟨(R u57 Z2943 57),(R Z6949 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3863,(R Z7541 u98 98),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4707 u63 63) u127 127),(R Z7721 u52 52),(R u1 Z36 1)⟩,⟨Z1119,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1119,Z1119⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6510,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3353,Z7139,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z389 1),(R Z5010 u78 78),(R (R Z7844 u52 52) u108 108),(R u1 Z389 1)⟩,⟨(R u76 Z1426 76),(R (R Z5571 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2454,Z6750,Z2454,Z2454⟩,⟨Z3545,(R (R Z7288 u52 52) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z5126 u63 63) u84 84) u127 127),(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨Z1680,(R (R Z5822 u63 63) u127 127),Z1680,Z1680⟩,⟨Z2661,(R Z6867 u52 52),Z2661,Z2661⟩,⟨Z3725,(R Z7442 u52 52),Z3725,Z3725⟩⟩,⟨⟨Z897,Z5292,Z897,Z897⟩,⟨Z1924,(R Z6162 u52 52),Z1924,Z1924⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6995 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,⟨(R Z4065 u78 78),(R Z7586 u52 52),(R Z4065 u78 78),(R Z4065 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4921 u78 78) u90 90),(R (R (R Z7744 u28 28) u98 98) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5453 u63 63) u127 127),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u107 Z2226 107),(R (R Z6554 u28 28) u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3412,(R (R Z7168 u52 52) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z457,(R Z5042 u78 78),Z457,Z457⟩,⟨(R Z1497 u125 125),Z5625,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2501 u108 108),(R Z6775 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3591,Z7326,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z719 7),(R Z5166 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1734,Z5961,Z1734,Z1734⟩,⟨(R (R u117 Z2769 117) u125 125),Z6889,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3759,(R Z7470 u108 108),Z3759,Z3759⟩⟩,⟨⟨Z958,(R Z5322 u90 90),Z958,Z958⟩,⟨Z1960,(R Z6310 u28 28),Z1960,Z1960⟩,⟨(R u121 Z3059 121),(R Z7033 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4199,Z7612,Z4199,Z4199⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4950 u78 78) u90 90),(R (R Z7765 u28 28) u108 108),Z247⟩,⟨(R u57 Z1245 57),(R (R Z5508 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z6646 u52 52),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3452,Z7216,Z3452,Z3452⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R Z5073 u84 84) u90 90),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1580,(R (R Z5671 u63 63) u127 127),Z1580,Z1580⟩,⟨(R u121 Z2548 121),Z6813,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3627,(R Z7362 u98 98),Z3627,Z3627⟩⟩,⟨⟨(R u76 Z803 76),(R Z5202 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u107 Z1805 107),Z6011,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2825,(R Z6913 u108 108),Z2825,Z2825⟩,⟨Z3828,(R Z7510 u52 52),Z3828,Z3828⟩⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),(R Z5344 u90 90),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u7 Z1995 7),Z6379,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7063,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨(R Z4307 u90 90),Z7654,(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4563,(R Z7703 u52 52),(R u1 Z15 1)⟩,⟨Z1103,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1103,Z1103⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6469,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3322,(R Z7114 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4983 u78 78),(R (R Z7808 u98 98) u108 108),(R (R u7 Z317 7) u23 23)⟩,⟨Z1368,Z5544,Z1368,Z1368⟩,⟨(R u126 Z2380 126),(R Z6727 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3517,(R (R Z7255 u28 28) u52 52),Z3517,Z3517⟩⟩,⟨⟨Z603,(R Z5105 u84 84),Z603,Z603⟩,⟨Z1652,(R (R Z5767 u63 63) u127 127),Z1652,Z1652⟩,⟨(R Z2635 u52 52),Z6850,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3679,(R Z7407 u108 108),Z3679,Z3679⟩⟩,⟨⟨Z873,Z5256,Z873,Z873⟩,⟨(R (R Z1868 u98 98) u108 108),Z6098,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u57 Z2947 57),(R Z6961 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3873,(R Z7557 u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4906 u78 78) u84 84),(R Z7725 u52 52),(R u1 Z40 1)⟩,⟨Z1125,Z5423,Z1125,Z1125⟩,⟨Z2136,(R Z6518 u108 108),Z2136,Z2136⟩,⟨Z3372,(R Z7147 u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z415 65),(R Z5016 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,(R (R Z5586 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2472,Z6758,Z2472,Z2472⟩,⟨Z3550,Z7301,Z3550,Z3550⟩⟩,⟨⟨Z654,(R Z5132 u84 84),Z654,Z654⟩,⟨(R u65 Z1703 65),Z5838,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2695,(R Z6872 u52 52),Z2695,Z2695⟩,⟨Z3732,(R Z7448 u28 28),Z3732,Z3732⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5301,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1931,Z6189,Z1931,Z1931⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7003,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4095 u78 78),(R Z7591 u28 28),(R Z4095 u78 78),(R Z4095 u78 78)⟩⟩⟩,⟨⟨⟨Z141,(R Z4931 u78 78),(R (R Z7750 u28 28) u108 108),Z141⟩,⟨Z1193,Z5466,Z1193,Z1193⟩,⟨(R u107 Z2235 107),Z6577,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3422,(R Z7184 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5050 u63 63) u78 78) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 Z1535 126),Z5632,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2506 u108 108),(R Z6789 u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3606,(R Z7335 u98 98),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z725 7),(R Z5176 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1738,Z5970,Z1738,Z1738⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6893 u98 98),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3764,Z7478,Z3764,Z3764⟩⟩,⟨⟨Z973,(R Z5328 u90 90),Z973,Z973⟩,⟨(R Z1972 u98 98),(R Z6333 u108 108),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7041,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨Z4227,Z7622,Z4227,Z4227⟩⟩⟩,⟨⟨⟨Z267,(R Z4954 u78 78),(R Z7771 u98 98),Z267⟩,⟨(R u121 Z1277 121),Z5514,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,(R Z6666 u52 52),Z2310,Z2310⟩,⟨Z3469,(R Z7223 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5078 u84 84) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z5692 u63 63) u127 127),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2579,(R Z6825 u108 108),Z2579,Z2579⟩,⟨Z3637,(R Z7368 u52 52),Z3637,Z3637⟩⟩,⟨⟨(R u1 Z817 1),Z5211,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1820,Z6029,Z1820,Z1820⟩,⟨(R u56 Z2881 56),Z6923,(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨Z3832,Z7516,Z3832,Z3832⟩⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),(R Z5350 u90 90),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2031,(R Z6395 u52 52),Z2031,Z2031⟩,⟨(R u126 Z3203 126),(R Z7074 u98 98),(R u126 Z3203 126),(R u126 Z3203 126)⟩,⟨Z4347,(R Z7674 u108 108),Z4347,Z4347⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4623,(R (R Z7708 u98 98) u108 108),(R u65 Z21 65)⟩,⟨Z1107,(R Z5397 u90 90),Z1107,Z1107⟩,⟨(R u57 Z2093 57),(R Z6493 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3331,Z7122,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z338 7),(R Z4989 u78 78),(R (R Z7814 u98 98) u108 108),(R u7 Z338 7)⟩,⟨Z1375,(R (R Z5550 u63 63) u127 127),Z1375,Z1375⟩,⟨(R u126 Z2391 126),Z6737,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3524,(R Z7263 u52 52),Z3524,Z3524⟩⟩,⟨⟨Z615,(R Z5113 u84 84),Z615,Z615⟩,⟨Z1657,(R (R Z5773 u63 63) u127 127),Z1657,Z1657⟩,⟨Z2645,(R Z6856 u98 98),Z2645,Z2645⟩,⟨Z3692,Z7418,Z3692,Z3692⟩⟩,⟨⟨Z878,Z5266,Z878,Z878⟩,⟨Z1893,Z6118,Z1893,Z1893⟩,⟨(R u121 Z2952 121),Z6976,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3877,(R Z7568 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4910 u78 78) u84 84),(R Z7729 u108 108),(R u1 Z44 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5430 u63 63) u127 127),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R Z2157 u46 46),Z6530,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3378,(R Z7159 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z424 65),(R Z5030 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1470 u30 30),Z5601,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6764,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3568,Z7309,Z3568,Z3568⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5142 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1717,(R (R Z5846 u63 63) u127 127),Z1717,Z1717⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6876 u52 52),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3739,Z7456,Z3739,Z3739⟩⟩,⟨⟨Z921,(R Z5313 u90 90),Z921,Z921⟩,⟨(R Z1945 u46 46),(R Z6226 u52 52),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z3018,Z7016,Z3018,Z3018⟩,⟨(R (R Z4127 u84 84) u90 90),(R (R Z7595 u28 28) u52 52),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4938 u78 78) u90 90),(R (R Z7757 u28 28) u52 52),(R Z165 u12 12)⟩,⟨Z1199,Z5481,Z1199,Z1199⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6602 u98 98),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3428,Z7196,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z481 76),(R Z5061 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1554,Z5641,Z1554,Z1554⟩,⟨(R u57 Z2521 57),Z6800,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3613,(R Z7345 u98 98),Z3613,Z3613⟩⟩,⟨⟨Z768,(R (R (R Z5182 u63 63) u84 84) u127 127),Z768,Z768⟩,⟨Z1777,(R Z5990 u28 28),Z1777,Z1777⟩,⟨(R u62 Z2790 62),(R Z6897 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3780,Z7490,Z3780,Z3780⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5333 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1976 u98 98),Z6358,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z3115,Z7048,Z3115,Z3115⟩,⟨(R Z4255 u90 90),(R Z7627 u108 108),(R Z4255 u90 90),(R Z4255 u90 90)⟩⟩⟩,⟨⟨⟨Z271,(R Z4964 u78 78),Z7782,Z271⟩,⟨Z1296,(R (R Z5520 u63 63) u127 127),Z1296,Z1296⟩,⟨(R Z2320 u46 46),(R Z6682 u52 52),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3489,(R Z7234 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5086 u84 84) u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5715,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2585,Z6833,Z2585,Z2585⟩,⟨Z3645,Z7383,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z830 1),Z5224,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1827,Z6039,Z1827,Z1827⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z6927,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,⟨Z3839,(R Z7525 u28 28),Z3839,Z3839⟩⟩,⟨⟨Z1077,(R Z5356 u90 90),Z1077,Z1077⟩,⟨(R u56 Z2038 56),(R Z6411 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3207 126),(R Z7078 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨Z4379,(R Z7682 u108 108),Z4379,Z4379⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4467 u63 63) u127 127),(R Z7691 u28 28),(R u1 Z7 1)⟩,⟨Z1088,(R Z5367 u90 90),Z1088,Z1088⟩,⟨(R u56 Z2049 56),Z6430,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3303 126),(R Z7093 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4969 u78 78),Z7788,(R (R Z296 u69 69) u72 72)⟩,⟨Z1341,Z5530,Z1341,Z1341⟩,⟨Z2336,(R Z6710 u52 52),Z2336,Z2336⟩,⟨Z3501,Z7243,Z3501,Z3501⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z5092 u84 84),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1639,Z5741,Z1639,Z1639⟩,⟨Z2608,(R (R Z6840 u28 28) u98 98),Z2608,Z2608⟩,⟨Z3663,(R Z7388 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z851 65),Z5237,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1850,(R Z6071 u98 98),Z1850,Z1850⟩,⟨(R u57 Z2940 57),Z6940,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3860,Z7534,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4685,Z7718,(R u65 Z33 65)⟩,⟨Z1115,(R Z5406 u90 90),Z1115,Z1115⟩,⟨(R u121 Z2117 121),Z6506,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3341,(R Z7132 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z343 7),(R Z4997 u78 78),(R Z7837 u108 108),(R u7 Z343 7)⟩,⟨Z1391,Z5566,Z1391,Z1391⟩,⟨(R (R Z2426 u43 43) u63 63),Z6747,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3531,(R Z7279 u108 108),Z3531,Z3531⟩⟩,⟨⟨Z644,(R Z5120 u84 84),Z644,Z644⟩,⟨(R u1 Z1669 1),Z5817,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2658,Z6863,Z2658,Z2658⟩,⟨Z3712,Z7438,Z3712,Z3712⟩⟩,⟨⟨Z884,Z5275,Z884,Z884⟩,⟨(R u117 Z1905 117),(R Z6138 u98 98),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2961 121),(R Z6988 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4051 u78 78) u84 84),Z7582,(R (R Z4051 u78 78) u84 84),(R (R Z4051 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4916 u78 78) u84 84),(R (R Z7741 u28 28) u98 98),(R u65 Z66 65)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5444,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z6546 u28 28),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3386,(R Z7165 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z446,(R Z5037 u78 78),Z446,Z446⟩,⟨Z1485,Z5611,Z1485,Z1485⟩,⟨Z2490,(R Z6771 u98 98),Z2490,Z2490⟩,⟨Z3575,Z7320,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z713 7),(R Z5155 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1726,(R (R Z5868 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u117 Z2761 117),Z6886,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3754,(R Z7463 u98 98),Z3754,Z3754⟩⟩,⟨⟨(R Z942 u23 23),(R Z5319 u90 90),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1953,Z6294,Z1953,Z1953⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7026,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,⟨(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7606 u98 98),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4945 u78 78) u90 90),(R Z7762 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,(R (R Z5493 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2256,(R Z6626 u98 98),Z2256,Z2256⟩,⟨Z3446,Z7209,Z3446,Z3446⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z5068 u84 84),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R (R Z1577 u23 23) u63 63),Z5661,(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨(R u121 Z2542 121),(R Z6808 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3618,(R Z7357 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R Z780 u12 12),(R Z5197 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1791 u43 43),Z6006,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 Z2815 126),Z6905,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3823,Z7506,Z3823,Z3823⟩⟩,⟨⟨(R (R Z1047 u23 23) u53 53),(R Z5340 u90 90),(R (R Z1047 u23 23) u53 53),(R (R Z1047 u23 23) u53 53)⟩,⟨(R u7 Z1990 7),Z6374,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7060 u98 98),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨(R Z4283 u90 90),(R Z7646 u28 28),(R Z4283 u90 90),(R Z4283 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4531,(R Z7696 u28 28),(R u1 Z12 1)⟩,⟨(R Z1100 u30 30),(R Z5376 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6446,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z3318,Z7102,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z303 7),(R Z4977 u78 78),(R (R Z7799 u98 98) u108 108),(R u7 Z303 7)⟩,⟨(R Z1363 u28 28),Z5540,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2345 u125 125),Z6716,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3509,(R Z7251 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z5102 u84 84),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1646,Z5761,Z1646,Z1646⟩,⟨Z2613,(R (R Z6844 u28 28) u108 108),Z2613,Z2613⟩,⟨Z3672,Z7400,Z3672,Z3672⟩⟩,⟨⟨Z859,(R (R Z5246 u63 63) u127 127),Z859,Z859⟩,⟨(R (R Z1865 u98 98) u108 108),Z6082,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u57 Z2944 57),Z6953,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3864,(R (R Z7544 u52 52) u98 98),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4731 u63 63) u127 127),Z7722,(R u1 Z37 1)⟩,⟨Z1121,Z5418,Z1121,Z1121⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6511,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3355,Z7140,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5011 u63 63) u78 78) u127 127),(R Z7846 u52 52),(R u1 Z392 1)⟩,⟨(R u76 Z1430 76),Z5575,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2459,Z6751,Z2459,Z2459⟩,⟨Z3546,Z7298,Z3546,Z3546⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z5127 u84 84),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R u65 Z1698 65),(R (R Z5827 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2663,Z6869,Z2663,Z2663⟩,⟨Z3726,(R Z7444 u28 28),Z3726,Z3726⟩⟩,⟨⟨Z909,Z5296,Z909,Z909⟩,⟨Z1925,Z6174,Z1925,Z1925⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6996 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4067 u78 78),(R Z7588 u28 28),(R Z4067 u78 78),(R Z4067 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4924 u78 78),(R (R (R Z7746 u28 28) u52 52) u98 98),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5458,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u107 Z2230 107),(R (R Z6555 u28 28) u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3413,Z7177,Z3413,Z3413⟩⟩,⟨⟨Z458,(R Z5045 u78 78),Z458,Z458⟩,⟨(R Z1498 u125 125),Z5626,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2502 u108 108),(R Z6783 u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3593,Z7327,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z720 7),(R Z5170 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1735,Z5962,Z1735,Z1735⟩,⟨(R (R u117 Z2770 117) u125 125),Z6890,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3760,Z7474,Z3760,Z3760⟩⟩,⟨⟨(R u87 Z961 87),(R Z5325 u90 90),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1965,Z6325,Z1965,Z1965⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7037,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,⟨Z4211,Z7618,Z4211,Z4211⟩⟩⟩,⟨⟨⟨Z262,(R (R (R (R Z4951 u63 63) u78 78) u90 90) u127 127),(R (R Z7766 u28 28) u52 52),Z262⟩,⟨(R u57 Z1248 57),Z5509,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6650,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3454,(R Z7217 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R Z5074 u84 84) u90 90),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u87 Z1581 87),Z5680,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6816 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3632,Z7364,Z3632,Z3632⟩⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u79 79),(R Z5206 u90 90),(R (R (R Z808 u72 72) u78 78) u79 79),(R (R (R Z808 u72 72) u78 78) u79 79)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6014 u108 108),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u56 Z2831 56),Z6919,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3829,(R Z7512 u28 28),Z3829,Z3829⟩⟩,⟨⟨Z1054,(R Z5345 u90 90),Z1054,Z1054⟩,⟨(R u7 Z1996 7),Z6382,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3200 126),(R Z7064 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩,⟨(R (R (R Z4309 u63 63) u90 90) u127 127),(R Z7656 u108 108),(R (R (R Z4309 u63 63) u90 90) u127 127),(R (R (R Z4309 u63 63) u90 90) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4567,(R Z7705 u98 98),(R u1 Z16 1)⟩,⟨Z1104,(R Z5390 u90 90),Z1104,Z1104⟩,⟨Z2083,Z6470,Z2083,Z2083⟩,⟨Z3323,(R Z7118 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z335 7),(R Z4984 u78 78),(R Z7809 u98 98),(R u7 Z335 7)⟩,⟨Z1369,Z5545,Z1369,Z1369⟩,⟨(R u126 Z2382 126),Z6731,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3519,Z7259,Z3519,Z3519⟩⟩,⟨⟨Z606,(R Z5107 u84 84),Z606,Z606⟩,⟨Z1653,Z5768,Z1653,Z1653⟩,⟨(R Z2637 u52 52),Z6851,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3689,(R Z7409 u52 52),Z3689,Z3689⟩⟩,⟨⟨Z875,(R (R Z5257 u63 63) u127 127),Z875,Z875⟩,⟨(R (R Z1870 u98 98) u108 108),Z6101,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u57 Z2948 57),Z6965,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3874,(R Z7559 u52 52),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4907 u78 78) u84 84),Z7726,(R u1 Z41 1)⟩,⟨Z1126,Z5424,Z1126,Z1126⟩,⟨Z2138,(R Z6519 u108 108),Z2138,Z2138⟩,⟨Z3373,(R (R Z7148 u98 98) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z418 65),(R Z5019 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,Z5591,Z1461,Z1461⟩,⟨(R (R Z2475 u46 46) u64 64),Z6759,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3563,Z7302,Z3563,Z3563⟩⟩,⟨⟨Z657,(R (R (R Z5137 u63 63) u84 84) u127 127),Z657,Z657⟩,⟨(R Z1706 u98 98),Z5841,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2700,Z6873,Z2700,Z2700⟩,⟨Z3733,(R (R Z7449 u28 28) u108 108),Z3733,Z3733⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5302 u63 63) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1934,Z6190,Z1934,Z1934⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7005 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4113 u78 78),(R Z7592 u28 28),(R Z4113 u78 78),(R Z4113 u78 78)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4935 u78 78),(R (R Z7752 u28 28) u52 52),(R Z162 u12 12)⟩,⟨(R u56 Z1195 56),Z5467,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6578,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3424,Z7185,Z3424,Z3424⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5056 u63 63) u78 78) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1541 126),Z5633,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,(R Z6791 u52 52),Z2507,Z2507⟩,⟨Z3608,Z7337,Z3608,Z3608⟩⟩,⟨⟨Z758,(R (R (R Z5177 u63 63) u84 84) u127 127),Z758,Z758⟩,⟨Z1765,Z5974,Z1765,Z1765⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6894,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3775,(R Z7481 u52 52),Z3775,Z3775⟩⟩,⟨⟨Z976,(R Z5329 u90 90),Z976,Z976⟩,⟨(R Z1973 u98 98),(R Z6342 u52 52),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7042,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨Z4229,(R Z7623 u108 108),Z4229,Z4229⟩⟩⟩,⟨⟨⟨Z268,(R Z4958 u78 78),(R (R Z7772 u98 98) u108 108),Z268⟩,⟨(R u121 Z1279 121),Z5515,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2316 u46 46),(R Z6674 u108 108),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3470,Z7227,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5080 u84 84) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1606,(R (R Z5697 u63 63) u127 127),Z1606,Z1606⟩,⟨(R Z2581 u52 52),(R Z6829 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3641,(R Z7371 u98 98),Z3641,Z3641⟩⟩,⟨⟨(R u1 Z821 1),Z5216,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1822,Z6030,Z1822,Z1822⟩,⟨(R u56 Z2888 56),(R Z6924 u98 98),(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨Z3833,Z7517,Z3833,Z3833⟩⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2032,Z6398,Z2032,Z2032⟩,⟨(R u126 Z3204 126),Z7075,(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R (R Z4367 u63 63) u127 127),(R Z7676 u52 52),(R (R Z4367 u63 63) u127 127),(R (R Z4367 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4627,(R (R Z7710 u52 52) u98 98),(R u65 Z22 65)⟩,⟨Z1108,(R Z5398 u90 90),Z1108,Z1108⟩,⟨(R u57 Z2100 57),(R Z6494 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3333,Z7123,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4990 u63 63) u78 78) u127 127),(R Z7821 u52 52),(R u7 Z339 7)⟩,⟨Z1376,Z5559,Z1376,Z1376⟩,⟨Z2401,(R Z6740 u98 98),Z2401,Z2401⟩,⟨Z3525,(R Z7266 u98 98),Z3525,Z3525⟩⟩,⟨⟨Z620,(R (R (R Z5114 u63 63) u84 84) u127 127),Z620,Z620⟩,⟨Z1659,Z5774,Z1659,Z1659⟩,⟨Z2646,(R Z6858 u98 98),Z2646,Z2646⟩,⟨Z3696,(R Z7421 u52 52),Z3696,Z3696⟩⟩,⟨⟨Z879,(R (R Z5267 u63 63) u127 127),Z879,Z879⟩,⟨(R Z1894 u53 53),Z6126,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2953 121),(R Z6978 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3878,Z7572,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4911 u78 78) u84 84),(R Z7735 u28 28),(R u1 Z45 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5431,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R Z2159 u46 46),(R (R Z6538 u28 28) u98 98),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3380,(R Z7161 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z430 65),(R Z5031 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1472 u30 30),Z5602,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2482,Z6765,Z2482,Z2482⟩,⟨Z3569,Z7314,Z3569,Z3569⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5147 u63 63) u84 84) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1718,(R (R Z5852 u63 63) u127 127),Z1718,Z1718⟩,⟨(R Z2716 u84 84),(R Z6878 u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3741,(R Z7457 u108 108),Z3741,Z3741⟩⟩,⟨⟨Z926,(R Z5314 u90 90),Z926,Z926⟩,⟨(R Z1948 u46 46),Z6247,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3020 57),Z7022,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4135 u84 84),(R Z7596 u28 28),(R Z4135 u84 84),(R Z4135 u84 84)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4939 u78 78) u90 90),(R Z7758 u28 28),(R Z166 u12 12)⟩,⟨(R u56 Z1200 56),Z5482,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6610 u98 98),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3430,(R Z7198 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5062 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1556,(R (R Z5642 u63 63) u127 127),Z1556,Z1556⟩,⟨(R u57 Z2522 57),Z6801,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3614,Z7347,Z3614,Z3614⟩⟩,⟨⟨Z773,(R (R (R Z5186 u63 63) u84 84) u127 127),Z773,Z773⟩,⟨(R Z1787 u43 43),Z5994,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 Z2792 62),Z6898,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3782,(R Z7491 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5334 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),Z6359,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3118 u108 108),(R Z7049 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩,⟨(R Z4259 u90 90),(R (R Z7628 u52 52) u108 108),(R Z4259 u90 90),(R Z4259 u90 90)⟩⟩⟩,⟨⟨⟨Z272,(R (R (R Z4965 u63 63) u78 78) u127 127),(R Z7783 u108 108),Z272⟩,⟨(R (R Z1310 u28 28) u30 30),Z5522,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2328,Z6686,Z2328,Z2328⟩,⟨Z3491,Z7237,Z3491,Z3491⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5716 u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2586 u52 52),Z6834,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3647,(R Z7384 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z840 65),Z5227,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1829,Z6046,Z1829,Z1829⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z6928 u108 108),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,⟨Z3841,(R Z7526 u28 28),Z3841,Z3841⟩⟩,⟨⟨Z1079,(R Z5361 u90 90),Z1079,Z1079⟩,⟨Z2041,Z6414,Z2041,Z2041⟩,⟨(R u126 Z3208 126),Z7084,(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨Z4383,(R (R Z7683 u52 52) u108 108),Z4383,Z4383⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34914 ok34914)
