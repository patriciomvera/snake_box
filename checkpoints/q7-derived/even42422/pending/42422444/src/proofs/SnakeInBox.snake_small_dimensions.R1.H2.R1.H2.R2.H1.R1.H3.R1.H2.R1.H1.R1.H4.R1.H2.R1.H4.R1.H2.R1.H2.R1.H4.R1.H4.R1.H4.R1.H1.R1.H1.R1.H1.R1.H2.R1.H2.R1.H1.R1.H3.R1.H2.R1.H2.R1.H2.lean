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
private def s29284 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026930672914726952) (lf 155653) (lf 155653)) (node (lf 11068262641749675245580) (lf 765696607303057434) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728707) (lf 828753600833699860) (lf 1728707) (lf 1728707)) (node (lf 3162383) (lf 936853181466968126) (lf 3162383) (lf 3162383))) (node (node (lf 647185) (lf 125355869110316) (lf 647185) (lf 647185)) (node (lf 11437512784544503578662) (lf 134705745100848) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690018337) (lf 7453223280784909303834) (lf 53332690018337) (lf 53332690018337)) (lf 3522871)) (node (node (lf 1269787) (lf 9150593966940080570422) (lf 1269787) (lf 1269787)) (node (lf 141300197630113) (lf 6272586614173472079880) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108541542600) (lf 7305703376888051138596) (lf 128108541542600) (lf 128108541542600)) (lf 3375461)) (node (node (lf 8338730055520019054755) (lf 125358956118106) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 828743704692031500) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 1044946175633473578) (lf 8121147495) (lf 8121147495)) (lf 12214255627))) (node (node (node (lf 1597603) (lf 16643981352) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486564) (lf 134705744969760) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14161600663) (lf 936830091722784788) (lf 14161600663) (lf 14161600663)) (node (lf 3326231) (lf 15569977412) (lf 3326231) (lf 3326231))) (node (node (lf 1812127763) (lf 1026926274868150324) (lf 1812127763) (lf 1812127763)) (node (lf 12953526455) (lf 909831586588475454) (lf 12953526455) (lf 12953526455)) (node (lf 1859683) (lf 909828290133966874) (lf 1859683) (lf 1859683)) (lf 3473729)) (node (node (lf 12684845205) (lf 8265123232001670463546) (lf 12684845205) (lf 12684845205)) (node (lf 15235375299) (lf 7453232278088559411208) (lf 15235375299) (lf 15235375299)) (node (lf 7315693645) (lf 1044949473765752868) (lf 7315693645) (lf 7315693645)) (lf 3391859)) (node (node (lf 94569074278532) (lf 1103466580228128776) (lf 94569074278532) (lf 94569074278532)) (node (lf 12249124497688531337228) (lf 6493947545257412608012) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 141303956185273) (lf 909823886718697520) (lf 141303956185273) (lf 141303956185273)) (lf 1008922871206674443))) (node (node (node (lf 10000375941) (lf 8043618180232095678508) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 101166210785318) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 6493992586751244533782) (lf 1794139) (lf 1794139)) (lf 3227943)) (node (node (lf 1243039680132456452) (lf 1035944469373550644) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 846779546229620890) (lf 134705745313866) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 107598678076771388835266596) (lf 7453232291282698944544) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195211)) (node (node (lf 2214846487) (lf 9150611986836148224064) (lf 2214846487) (lf 2214846487)) (node (lf 43435608825923) (lf 891813890416492552) (lf 43435608825923) (lf 43435608825923)) (node (lf 202317522370608) (lf 909828290939273254) (lf 202317522370608) (lf 202317522370608)) (lf 3416479)) (node (node (lf 126456052375714) (lf 1103512759717183496) (lf 126456052375714) (lf 126456052375714)) (node (lf 5302214727) (lf 1044931879968833548) (lf 5302214727) (lf 5302214727)) (node (lf 1941693) (lf 127555160703024) (lf 1941693) (lf 1941693)) (lf 864785690750451752))) (node (node (node (lf 106507) (lf 8412634126500250615852) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 909820591472197674) (lf 3959873587) (lf 3959873587)) (node (lf 1810651) (lf 792716003695263766) (lf 1810651) (lf 1810651)) (lf 3457325)) (node (node (lf 12282159251) (lf 7527136373262611120182) (lf 12282159251) (lf 12282159251)) (node (lf 12819325111) (lf 7453115184498247565320) (lf 12819325111) (lf 12819325111)) (node (lf 131407277777095) (lf 936836688792551456) (lf 131407277777095) (lf 131407277777095)) (lf 3277145)) (node (node (lf 1843361) (lf 136352864600136) (lf 1843361) (lf 1843361)) (node (lf 48933703852103) (lf 7674755336560062316552) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007219) (lf 936839987864404006) (lf 2007219) (lf 2007219)) (lf 981879282806915083)) (node (node (lf 11611234467) (lf 675621315817947156) (lf 11611234467) (lf 11611234467)) (node (lf 101553310987325458780586000) (lf 6493929535256949604372) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3449251) (lf 108863999901766) (lf 3449251) (lf 3449251)) (lf 426024)))) (node (node (node (node (lf 155659) (lf 1035940071326973992) (lf 155659) (lf 155659)) (node (lf 11068532859376786243596) (lf 909811795379175450) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 48933972369429) (lf 7674611227969055965204) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293455) (lf 8191264200311683235902) (lf 3293455) (lf 3293455))) (node (node (lf 2214731789) (lf 864791188308672564) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957927) (lf 12349038660) (lf 101717107957927) (lf 101717107957927)) (node (lf 1585320401457315872) (lf 7453232287984164061210) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3473723)) (node (node (lf 10404368998033136959498) (lf 136351656640566) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9445602264933327044768) (lf 7674539163777948139528) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15906463915) (lf 909828290805055524) (lf 15906463915) (lf 15906463915)) (lf 3506533)) (node (node (lf 29140078370853) (lf 9150612004428334268512) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980291) (lf 7453151215494289850380) (lf 13758980291) (lf 13758980291)) (node (lf 2040055) (lf 891813893100847152) (lf 2040055) (lf 2040055)) (lf 1026922976333217799))) (node (node (node (lf 1409359877) (lf 918828887084269612) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488437388) (lf 792723702625468452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122059885166742) (lf 8781559987581718446100) (lf 122059885166742) (lf 122059885166742)) (node (lf 3277083) (lf 8781587038866296668234) (lf 3277083) (lf 3277083))) (node (node (lf 14161191059) (lf 954873077803057204) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 134704133701700) (lf 1531963) (lf 1531963)) (node (lf 1876195) (lf 936833390257668122) (lf 1876195) (lf 1876195)) (lf 3178821)) (node (node (lf 10805747853) (lf 126456320278586) (lf 10805747853) (lf 10805747853)) (node (lf 55531042021443) (lf 7674611221371986198536) (lf 55531042021443) (lf 55531042021443)) (node (lf 1941709) (lf 7674611237864660615206) (lf 1941709) (lf 1941709)) (lf 3252619)) (node (node (lf 125355869642884) (lf 1103478674856214536) (lf 125355869642884) (lf 125355869642884)) (node (lf 130305886871693) (lf 7453205258689818394636) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007707) (lf 7453376415266868084784) (lf 1007707) (lf 1007707)) (lf 1008926169741606923))) (node (node (node (lf 73735) (lf 8043645201829859950636) (lf 73735) (lf 73735)) (node (lf 4362477613) (lf 134701315031078) (lf 4362477613) (lf 4362477613)) (node (lf 12765696388194831515674) (lf 6494001593950499291158) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3408169)) (node (node (lf 1220741) (lf 14630469684) (lf 1220741) (lf 1220741)) (node (lf 12953559213) (lf 134705745363024) (lf 12953559213) (lf 12953559213)) (node (lf 1099008067021611234) (lf 7010555469509138186272) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3391821)) (node (node (lf 4228112411) (lf 7822338331533634011208) (lf 4228112411) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 127555697967112) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974931) (lf 127555698212902) (lf 974931) (lf 974931)) (lf 3539325)) (node (node (lf 26940786647049) (lf 693631316280950796) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731143) (lf 101164465717260) (lf 7449731143) (lf 7449731143)) (node (lf 17249018049) (lf 909831590682116158) (lf 17249018049) (lf 17249018049)) (lf 1026915279751708712))) (node (node (node (lf 1155085) (lf 8043735273822407524396) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 101166881923120) (lf 12550824099) (lf 12550824099)) (node (lf 14832804045) (lf 936849887629803542) (lf 14832804045) (lf 14832804045)) (lf 3211569)) (node (node (lf 10805764233) (lf 8265042165009354391606) (lf 10805764233) (lf 10805764233)) (node (lf 175926223028272) (lf 6493920521460625080328) (lf 175926223028272) (lf 175926223028272)) (node (lf 127008828350631) (lf 8781559994178788212768) (lf 127008828350631) (lf 127008828350631)) (lf 3440987)) (node (node (lf 2617548835) (lf 123158993305676) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 8781559980984648679432) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859795) (lf 127554489614374) (lf 1859795) (lf 1859795)) (lf 11543085067)) (node (node (lf 1532075) (lf 1103478675661520916) (lf 1532075) (lf 1532075)) (node (lf 14027423944) (lf 8781325800401094754324) (lf 14027423944) (lf 14027423944)) (node (lf 3178761) (lf 999910180299456586) (lf 3178761) (lf 3178761)) (lf 864793387331960872)))) (node (node (node (node (lf 548883) (lf 14227767336) (lf 548883) (lf 548883)) (node (lf 130303739125901) (lf 1103478676466827296) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308436063486623764) (lf 7674638249566820237332) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3227925) (lf 8191291221909447508030) (lf 3227925) (lf 3227925))) (node (node (lf 3288473609) (lf 1035927976698888244) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 111063023444042) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025113761) (lf 765696603612069914) (lf 123710025113761) (lf 123710025113761)) (lf 3211583)) (node (node (lf 12550627475) (lf 109963645616186) (lf 12550627475) (lf 12550627475)) (node (lf 5033730115) (lf 6493992579054663139336) (lf 5033730115) (lf 5033730115)) (node (lf 130857723248810) (lf 7453340379872779288612) (lf 130857723248810) (lf 130857723248810)) (lf 3309935)) (node (node (lf 55528894308389) (lf 126459138850916) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 1044916486805815308) (lf 1679437) (lf 1679437)) (node (lf 2023607) (lf 127555698294832) (lf 2023607) (lf 2023607)) (lf 12885426187))) (node (node (node (lf 2483134469) (lf 1116987273641361452) (lf 2483134469) (lf 2483134469)) (node (lf 1958065) (lf 909817292534661156) (lf 1958065) (lf 1958065)) (node (lf 1108007568218308758) (lf 8781587009179482718228) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3244321)) (node (node (lf 14161240211) (lf 954875276826345524) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909018) (lf 16443572292) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504007363) (lf 1044946174559731738) (lf 15504007363) (lf 15504007363)) (lf 3342661)) (node (node (lf 14832279693) (lf 8412634137495366893632) (lf 14832279693) (lf 14832279693)) (node (lf 55531042086981) (lf 7305703361494888349704) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906480301) (lf 7305703377987562766374) (lf 15906480301) (lf 15906480301)) (lf 3449251)) (node (node (lf 10846928731713944436742) (lf 1103490769484300296) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1062963875027697804) (lf 7453232280287582666764) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2105589) (lf 909823887658270768) (lf 2105589) (lf 2105589)) (lf 15033171979))) (node (node (node (lf 1122313) (lf 9150449846254446313516) (lf 1122313) (lf 1122313)) (node (lf 3288670225) (lf 936839990213214246) (lf 3288670225) (lf 3288670225)) (node (lf 120410684874907) (lf 747680007421476886) (lf 120410684874907) (lf 120410684874907)) (lf 3195179)) (node (node (lf 10256632915856606773254) (lf 1035953265466703924) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356244535) (lf 134706147213400) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099008067021611172) (lf 909828290536620064) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3244369)) (node (node (lf 6375858207) (lf 9150539933640156676168) (lf 6375858207) (lf 6375858207)) (node (lf 13490512067) (lf 891787497708224520) (lf 13490512067) (lf 13490512067)) (node (lf 1007667) (lf 909818389160558630) (lf 1007667) (lf 1007667)) (lf 116553870016523)) (node (node (lf 1333091880732491784) (lf 1103478675124649996) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 53331750412365) (lf 7453376395475658784780) (lf 53331750412365) (lf 53331750412365)) (node (lf 3187075) (lf 108863999754308) (lf 3187075) (lf 3187075)) (lf 102258474123304))) (node (node (node (lf 9887797121270329483274) (lf 116559775957036) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1387172460461703204) (lf 891809491497566256) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332690034767) (lf 936831191234412566) (lf 53332690034767) (lf 53332690034767)) (lf 3391797)) (node (node (lf 12416458901) (lf 8265096208204882935862) (lf 12416458901) (lf 12416458901)) (node (lf 106115691389089) (lf 6051207670890045292552) (lf 106115691389089) (lf 106115691389089)) (node (lf 9076870068535266394278) (lf 7453232293481722200100) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162463)) (node (node (lf 11208532131) (lf 119860995244116) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614601) (lf 127552476348424) (lf 114912455614601) (lf 114912455614601)) (node (lf 991349) (lf 909828291207708714) (lf 991349) (lf 991349)) (lf 116553870114827)) (node (node (lf 26941055131661) (lf 936830094608564244) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 7453178241490100633620) (lf 6107603027) (lf 6107603027)) (node (lf 3293449) (lf 999913478834339920) (lf 3293449) (lf 3293449)) (lf 1008911876090232872)))) (node (node (node (node (lf 1335429) (lf 1035953265466703912) (lf 1335429) (lf 1335429)) (node (lf 130304007577741) (lf 909815093914058784) (lf 130304007577741) (lf 130304007577741)) (node (lf 134154714497172) (lf 127555698065428) (lf 134154714497172) (lf 134154714497172)) (node (lf 3211543) (lf 127556905418820) (lf 3211543) (lf 3211543))) (node (node (lf 5436219409) (lf 1035930175722176564) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 16443572408) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1013431976714698912) (lf 828759098794573850) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3350935)) (node (node (lf 119859250946194) (lf 112162668904506) (lf 119859250946194) (lf 119859250946194)) (node (lf 13624729795) (lf 1044925282630533128) (lf 13624729795) (lf 13624729795)) (node (lf 1941613) (lf 7674755351953225105444) (lf 1941613) (lf 1941613)) (lf 3482023)) (node (node (lf 88253503491431971867082756) (lf 1103463281693196296) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 6493929530858903093260) (lf 44535388872717) (lf 44535388872717)) (node (lf 1693419988264583256) (lf 7453340386469849055280) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 981896874993221643))) (node (node (node (lf 4630814725) (lf 7822239236948668891180) (lf 4630814725) (lf 4630814725)) (node (lf 1564839) (lf 134705745002532) (lf 1564839) (lf 1564839)) (node (lf 66526963769417) (lf 7453178242589612261398) (lf 66526963769417) (lf 66526963769417)) (lf 3227941)) (node (node (lf 46732801122309) (lf 13690830900) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015911211163) (lf 134705745281094) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 7453223284083444187168) (lf 1876069) (lf 1876069)) (lf 3260743)) (node (node (lf 990895282853200012) (lf 116561118134336) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 97926681115941660810297348) (lf 1044931879700398088) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958119) (lf 1044931881713664038) (lf 1958119) (lf 1958119)) (lf 3187075)) (node (node (lf 10847144912192639614982) (lf 1103496267042521096) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436465227) (lf 765688908372852748) (lf 5436465227) (lf 5436465227)) (node (lf 2007277) (lf 936845485422542896) (lf 2007277) (lf 2007277)) (lf 15301640203))) (node (node (node (lf 9740205152082650513412) (lf 9150485875051465343020) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466419) (lf 1103478677137915946) (lf 1466419) (lf 1466419)) (node (lf 990912328639266970) (lf 792716002353086486) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326251)) (node (node (lf 10256632915856606773254) (lf 16643981364) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1432179870104207390) (lf 5534653800828964536328) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 61029808136231) (lf 7453340377673756033056) (lf 61029808136231) (lf 61029808136231)) (lf 3490133)) (node (node (lf 1297089471455674384) (lf 123158724870216) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1646665) (lf 1071931485487398920) (lf 1646665) (lf 1646665)) (node (lf 111830139851395718072385586) (lf 7674755353052736733222) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 819749693805658123)) (node (node (lf 1342104577746755594) (lf 909804098797781004) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 53331750395977) (lf 127552744783884) (lf 53331750395977) (lf 53331750395977)) (node (lf 3260675) (lf 15570763844) (lf 3260675) (lf 3260675)) (lf 123151745187880))) (node (node (node (lf 13758734477) (lf 9150593961442522431532) (lf 13758734477) (lf 13758734477)) (node (lf 1499191) (lf 1103496269726875696) (lf 1499191) (lf 1499191)) (node (lf 15101321435) (lf 936831191771381782) (lf 15101321435) (lf 15101321435)) (lf 3522869)) (node (node (lf 101165808402580) (lf 116560447045686) (lf 101165808402580) (lf 101165808402580)) (node (lf 106115557171377) (lf 7453160220494521352200) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608659657) (lf 7674611236765148987428) (lf 128108608659657) (lf 128108608659657)) (lf 3342687)) (node (node (lf 12013854883) (lf 125358553464916) (lf 12013854883) (lf 12013854883)) (node (lf 114362699792520) (lf 6051198665889813790732) (lf 114362699792520) (lf 114362699792520)) (node (lf 2040053) (lf 7453340383171314171946) (lf 2040053) (lf 2040053)) (lf 136347495333899)) (node (node (lf 59926403964941) (lf 1103473178237517846) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698586323) (lf 7453223277486374420500) (lf 14698586323) (lf 14698586323)) (node (lf 3244301) (lf 130854232637528) (lf 3244301) (lf 3244301)) (lf 12885426216))))) (node (node (node (node (node (lf 286725) (lf 13422362664) (lf 286725) (lf 286725)) (node (lf 11068532859376786292772) (lf 134702523695130) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1728659) (lf 7453232284685629177876) (lf 1728659) (lf 1728659)) (node (lf 3211535) (lf 7453376422963449479230) (lf 3211535) (lf 3211535))) (node (node (lf 647199) (lf 126455380754476) (lf 647199) (lf 647199)) (node (lf 11437512784544503578646) (lf 127555160989744) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332689952801) (lf 6494001596149522546714) (lf 53332689952801) (lf 53332689952801)) (lf 3359035)) (node (node (lf 32437673615379) (lf 123157516910646) (lf 32437673615379) (lf 32437673615379)) (node (lf 7121298999747529801888) (lf 6493947543058389352456) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 136355080093896) (lf 7674638258362913259556) (lf 136355080093896) (lf 136355080093896)) (lf 3391845)) (node (node (lf 1351717) (lf 126458467762266) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 7010429357724455305228) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147447) (lf 8781559999676346351658) (lf 8121147447) (lf 8121147447)) (lf 918836583665713163))) (node (node (node (lf 106663500726404) (lf 819749693805723692) (lf 106663500726404) (lf 106663500726404)) (node (lf 8707655931444491223180) (lf 1103473179177041956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16577716423) (lf 7674737328758622568468) (lf 16577716423) (lf 16577716423)) (node (lf 3162395) (lf 130849266401348) (lf 3162395) (lf 3162395))) (node (node (lf 5570256915) (lf 1035933474257109044) (lf 5570256915) (lf 5570256915)) (node (lf 16711622839) (lf 134705745215550) (lf 16711622839) (lf 16711622839)) (node (lf 6913040483) (lf 936849887898239002) (lf 6913040483) (lf 6913040483)) (lf 3522881)) (node (node (lf 14832328853) (lf 119859250413626) (lf 14832328853) (lf 14832328853)) (node (lf 1017928978064261315) (lf 7674593206973476683784) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 7315693613) (lf 127554355396644) (lf 7315693613) (lf 7315693613)) (lf 3424627)) (node (node (lf 125355869642914) (lf 1103469878763061256) (lf 125355869642914) (lf 125355869642914)) (node (lf 130306155323595) (lf 828747003226963980) (lf 130306155323595) (lf 130306155323595)) (node (lf 1153058410315284712) (lf 936845484885573680) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 1026937269984591883))) (node (node (node (lf 11074117765) (lf 8412553061706957799468) (lf 11074117765) (lf 11074117765)) (node (lf 35737416605737) (lf 134702523793446) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232909840411) (lf 7453223278585886048278) (lf 52232909840411) (lf 52232909840411)) (lf 3260711)) (node (node (lf 1220755) (lf 1117009263874179124) (lf 1220755) (lf 1220755)) (node (lf 12953559227) (lf 134704133767248) (lf 12953559227) (lf 12953559227)) (node (lf 13134604257418382180388) (lf 7674593220167616217120) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3244363)) (node (node (lf 4228128799) (lf 125357211287616) (lf 4228128799) (lf 4228128799)) (node (lf 56629748359235) (lf 909828288926007304) (lf 56629748359235) (lf 56629748359235)) (node (lf 202317387923504) (lf 936849888703545382) (lf 202317387923504) (lf 202317387923504)) (lf 3441021)) (node (node (lf 26940786663461) (lf 666609718516678668) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989323) (lf 855785093665898508) (lf 6375989323) (lf 6375989323)) (node (lf 1810621) (lf 1071953475720118320) (lf 1810621) (lf 1810621)) (lf 900814488306286632))) (node (node (node (lf 221195) (lf 8486421102795223040044) (lf 221195) (lf 221195)) (node (lf 12550856883) (lf 134705745051690) (lf 12550856883) (lf 12550856883)) (node (lf 15101305045) (lf 1044931880639922198) (lf 15101305045) (lf 15101305045)) (lf 3506477)) (node (node (lf 10805764245) (lf 8265006136212335362102) (lf 10805764245) (lf 10805764245)) (node (lf 105565935583414) (lf 7674476113383164837896) (lf 105565935583414) (lf 105565935583414)) (node (lf 131407277777063) (lf 7453376406470775062560) (lf 131407277777063) (lf 131407277777063)) (lf 3342681)) (node (node (lf 15101075617) (lf 116561923440716) (lf 15101075617) (lf 15101075617)) (node (lf 44535120453641) (lf 909801897425715208) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023651) (lf 8191291208715307974694) (lf 2023651) (lf 2023651)) (lf 1008900880973791243)) (node (node (lf 12550774955) (lf 1103464382010146836) (lf 12550774955) (lf 12550774955)) (node (lf 123709085556937) (lf 675621312529612820) (lf 123709085556937) (lf 123709085556937)) (node (lf 3482023) (lf 127556637884486) (lf 3482023) (lf 3482023)) (lf 837769590141796392)))) (node (node (node (node (lf 286731) (lf 13690830888) (lf 286731) (lf 286731)) (node (lf 97318390292645) (lf 134705744920602) (lf 97318390292645) (lf 97318390292645)) (node (lf 46734814781461) (lf 792714902841458708) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326223) (lf 1044946176975650878) (lf 3326223) (lf 3326223))) (node (node (lf 3288473613) (lf 918834384642424884) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 134703463465030) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585320401054597152) (lf 7674593216869081333786) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3506491)) (node (node (lf 10404369013426501148682) (lf 7379562422871689527354) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 9445602263833815416992) (lf 693629115311538184) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040681643) (lf 936849888569327652) (lf 16040681643) (lf 16040681643)) (lf 3539301)) (node (node (lf 24741763391493) (lf 125359358771296) (lf 24741763391493) (lf 24741763391493)) (node (lf 14698520779) (lf 7674512144379207122956) (lf 14698520779) (lf 14698520779)) (node (lf 16712130743) (lf 909828291610361904) (lf 16712130743) (lf 16712130743)) (lf 1026922976333217803))) (node (node (node (lf 2483101701) (lf 1008900880973856812) (lf 2483101701) (lf 2483101701)) (node (lf 1450155) (lf 134702523777060) (lf 1450155) (lf 1450155)) (node (lf 135254830104726) (lf 936830092259754004) (lf 135254830104726) (lf 135254830104726)) (node (lf 3293467) (lf 127556905533514) (lf 3293467) (lf 3293467))) (node (node (lf 10403111059) (lf 1008916274136809524) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 114357464334404) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 7453376403172240179226) (lf 15369789635) (lf 15369789635)) (lf 3195205)) (node (node (lf 12684894349) (lf 136351925076026) (lf 12684894349) (lf 12684894349)) (node (lf 46734412161093) (lf 828759097586614280) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941677) (lf 828759099599880230) (lf 1941677) (lf 1941677)) (lf 3375481)) (node (node (lf 1368103) (lf 134702523547656) (lf 1368103) (lf 1368103)) (node (lf 130306155323533) (lf 7453223273088327909388) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007675) (lf 7674737344151785357360) (lf 1007675) (lf 1007675)) (lf 1026940568519524363))) (node (node (node (lf 188423) (lf 8265006130714777223212) (lf 188423) (lf 188423)) (node (lf 3288702993) (lf 1103490771497566246) (lf 3288702993) (lf 3288702993)) (node (lf 122610245066955) (lf 828753600967917590) (lf 122610245066955) (lf 122610245066955)) (lf 3457321)) (node (node (lf 1745045) (lf 1026943867054456884) (lf 1745045) (lf 1745045)) (node (lf 1581245) (lf 1103512764549021776) (lf 1581245) (lf 1581245)) (node (lf 9003074085041039229092) (lf 7453277327278972731424) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457357)) (node (node (lf 6375596059) (lf 112163608428616) (lf 6375596059) (lf 6375596059)) (node (lf 12027736542807803314182) (lf 1071957875511640072) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 974899) (lf 1071957877524906022) (lf 974899) (lf 974899)) (lf 3383707)) (node (node (lf 1333091880732508196) (lf 693631316683603980) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7449862223) (lf 127555697999884) (lf 7449862223) (lf 7449862223)) (node (lf 17248821441) (lf 936853188446388286) (lf 17248821441) (lf 17248821441)) (lf 1035922479140667432))) (node (node (node (lf 9887652990688889487364) (lf 8265096202707324796972) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550824083) (lf 134701986119728) (lf 12550824083) (lf 12550824083)) (node (lf 1810645) (lf 127555698081814) (lf 1810645) (lf 1810645)) (lf 3244337)) (node (node (lf 12416458903) (lf 9150485880549023481910) (lf 12416458903) (lf 12416458903)) (node (lf 175926223028256) (lf 7453151213295266594824) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407143297191) (lf 127554086961184) (lf 131407143297191) (lf 131407143297191)) (lf 3473755)) (node (node (lf 2885984291) (lf 125358016593996) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 936823495189987336) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859763) (lf 828759099868315690) (lf 1859763) (lf 1859763)) (lf 100059182432267)) (node (node (lf 12550758563) (lf 134702523645972) (lf 12550758563) (lf 12550758563)) (node (lf 15034097868) (lf 6051225691885624573972) (lf 15034097868) (lf 15034097868)) (node (lf 3211529) (lf 127556906319946) (lf 3211529) (lf 3211529)) (lf 1035930175722176552)))) (node (node (node (node (lf 548899) (lf 14630469672) (lf 548899) (lf 548899)) (node (lf 103915728511141) (lf 134702523744288) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544308436063486509076) (lf 1044931880505704468) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3277077) (lf 127556100227134) (lf 3277077) (lf 3277077))) (node (node (lf 5435957257) (lf 12214255668) (lf 5435957257) (lf 5435957257)) (node (lf 135802102669479) (lf 134704134553680) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890896033) (lf 7453250302382673575962) (lf 123709890896033) (lf 123709890896033)) (lf 3244351)) (node (node (lf 14698111123) (lf 7822338323837052616762) (lf 14698111123) (lf 14698111123)) (node (lf 5570601027) (lf 828752500516749320) (lf 5570601027) (lf 5570601027)) (node (lf 130857723052202) (lf 7674701308757696561188) (lf 130857723052202) (lf 130857723052202)) (lf 3408241)) (node (node (lf 55528088969221) (lf 136354743648356) (lf 55528088969221) (lf 55528088969221)) (node (lf 44535388921925) (lf 8781316788803793485836) (lf 44535388921925) (lf 44535388921925)) (node (lf 2039929) (lf 1071957878195994672) (lf 2039929) (lf 2039929)) (lf 954873077803057159))) (node (node (node (lf 4630618117) (lf 11543150636) (lf 4630618117) (lf 4630618117)) (node (lf 1400999) (lf 909817292937314340) (lf 1400999) (lf 1400999)) (node (lf 53332287332425) (lf 127553281654804) (lf 53332287332425) (lf 53332287332425)) (lf 3277089)) (node (node (lf 7748434236364146507923) (lf 1026932871938015284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 134706147213380) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15504007331) (lf 936833390794637338) (lf 15504007331) (lf 15504007331)) (lf 3162439)) (node (node (lf 846764701211852940) (lf 8486421113790339317824) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 55531042021381) (lf 7453277314084833198088) (lf 55531042021381) (lf 55531042021381)) (node (lf 1957999) (lf 7453277330577507614758) (lf 1957999) (lf 1957999)) (lf 3473785)) (node (node (lf 10847144904496058220550) (lf 909801899371872264) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854109071898132620) (lf 7674593209172499939340) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2105581) (lf 8191264192615101841456) (lf 2105581) (lf 2105581)) (lf 1117018059967332359))) (node (node (node (lf 9740061023700435124228) (lf 105564659515436) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11215908654132547092496) (lf 134701315194918) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 999920078253867210) (lf 7453250300183650320406) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244331)) (node (node (lf 1252017190627065862) (lf 1117018059967332404) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 34638576148511) (lf 134705745477726) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892455) (lf 936849888300892192) (lf 1892455) (lf 1892455)) (lf 3342673)) (node (node (lf 1318945) (lf 116561655005256) (lf 1318945) (lf 1318945)) (node (lf 15503794375) (lf 936823494653018120) (lf 15503794375) (lf 15503794375)) (node (lf 811091) (lf 936839987327434790) (lf 811091) (lf 811091)) (lf 125351036780555)) (node (node (lf 1400875) (lf 134702523580428) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 7674755338759085572108) (lf 53331750412361) (lf 53331750412361)) (node (lf 3195139) (lf 111063023042628) (lf 3195139) (lf 3195139)) (lf 105557411659816))) (node (node (node (lf 11610988677) (lf 8265123224305089069100) (lf 11610988677) (lf 11610988677)) (node (lf 1387172460461703188) (lf 909823889604427824) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12913153249393756454942) (lf 7453376400973216923670) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3424565)) (node (node (lf 12416360585) (lf 8412670160794827784246) (lf 12416360585) (lf 12416360585)) (node (lf 141300197744825) (lf 6124994647185017716744) (lf 141300197744825) (lf 141300197744825)) (node (lf 9076843046387410583718) (lf 7674593222366639472676) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211615)) (node (node (lf 11476967587) (lf 8412724220483030745172) (lf 11476967587) (lf 11476967587)) (node (lf 128106595147913) (lf 5534689831825006821388) (lf 128106595147913) (lf 128106595147913)) (node (lf 958565) (lf 936849888971980842) (lf 958565) (lf 958565)) (lf 119852807651339)) (node (node (lf 59926672416811) (lf 134705744871444) (lf 59926672416811) (lf 59926672416811)) (node (lf 5704933443) (lf 7453205263087864905748) (lf 5704933443) (lf 5704933443)) (node (lf 3326217) (lf 127557308973136) (lf 3326217) (lf 3326217)) (lf 1026926274868150312)))) (node (node (node (node (lf 1597573) (lf 1117018059967332392) (lf 1597573) (lf 1597573)) (node (lf 103915460010125) (lf 1103496268653133856) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098999269653364884) (lf 7453340371076686266388) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3227927) (lf 114355115524164) (lf 3227927) (lf 3227927))) (node (node (lf 1204243) (lf 12482723892) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 134706147819630) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1153045214564941984) (lf 792718201376342042) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3375425)) (node (node (lf 10805797013) (lf 8043735281518988918842) (lf 10805797013) (lf 10805797013)) (node (lf 14161600707) (lf 6494001586253917896712) (lf 14161600707) (lf 14161600707)) (node (lf 893029) (lf 909817290588504100) (lf 893029) (lf 893029)) (lf 3506545)) (node (node (lf 88255274378863047984037892) (lf 675614718748180488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124497688531386436) (lf 7453160222693544607756) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 206716307144792) (lf 855780692129726512) (lf 206716307144792) (lf 206716307144792)) (lf 1026932871938015243))) (node (node (node (lf 9463472261) (lf 100067101294636) (lf 9463472261) (lf 9463472261)) (node (lf 1958055) (lf 1103512761596231716) (lf 1958055) (lf 1958055)) (node (lf 1549291054346960968) (lf 6493974572352735019030) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3309861)) (node (node (lf 1243022085866012676) (lf 981901273039798324) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 855787295844221098) (lf 1103512763877933126) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 59930162274341) (lf 7674584212968361459744) (lf 59930162274341) (lf 59930162274341)) (lf 3293511)) (node (node (lf 990895282450497676) (lf 119859653066816) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 97926681115943859833552900) (lf 8781442887394336833544) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449747505) (lf 855785095410728998) (lf 7449747505) (lf 7449747505)) (lf 3219847)) (node (node (lf 12282290339) (lf 936823497538797576) (lf 12282290339) (lf 12282290339)) (node (lf 5436465223) (lf 1044928581433901068) (lf 5436465223) (lf 5436465223)) (node (lf 2007261) (lf 8191291214212866113584) (lf 2007261) (lf 2007261)) (lf 15435874315))) (node (node (node (lf 9740205152083120300038) (lf 109962706092076) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3691421747) (lf 1103490771766001706) (lf 3691421747) (lf 3691421747)) (node (lf 15101305051) (lf 7305703369191469744150) (lf 15101305051) (lf 15101305051)) (lf 3375405)) (node (node (lf 12282159251) (lf 8412553067204515938358) (lf 12282159251) (lf 12282159251)) (node (lf 1432179320012849182) (lf 5682227753418909384712) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 13208400242012121219110) (lf 7674701306558673305632) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539285)) (node (node (lf 10625756967207516225552) (lf 9150611991234194735176) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 44535120453701) (lf 7453376393276635529224) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023669) (lf 909818390100131878) (lf 2023669) (lf 2023669)) (lf 837764092583575563)) (node (node (lf 1342104577679573002) (lf 1103496267310956556) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 5436448841) (lf 5682272796012252938260) (lf 5436448841) (lf 5436448841)) (node (lf 3293443) (lf 130854232637508) (lf 3293443) (lf 3293443)) (lf 125351036878888))) (node (node (node (lf 112161729912964) (lf 123156845821996) (lf 112161729912964) (lf 112161729912964)) (node (lf 30239992635415) (lf 936845487771353136) (lf 30239992635415) (lf 30239992635415)) (node (lf 15034212570) (lf 127553415872534) (lf 15034212570) (lf 15034212570)) (lf 3359031)) (node (node (lf 101165137297544) (lf 119858981978166) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115557105825) (lf 7674521149379438624776) (lf 106115557105825) (lf 106115557105825)) (node (lf 136904835915977) (lf 1044928583044513828) (lf 136904835915977) (lf 136904835915977)) (lf 3440993)) (node (node (lf 15235080355) (lf 126458065109076) (lf 15235080355) (lf 15235080355)) (node (lf 1044949476249747592) (lf 6124985642184786214924) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2007269) (lf 909820588183814186) (lf 2007269) (lf 2007269)) (lf 425991)) (node (node (lf 26941055082509) (lf 1103478675795738646) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 7674584206371291693076) (lf 14295916739) (lf 14295916739)) (node (lf 3260685) (lf 127558248497246) (lf 3260685) (lf 3260685)) (lf 918844280247222312))))) (node (node (node (node (node (lf 548869) (lf 954875276826345512) (lf 548869) (lf 548869)) (node (lf 11068532859376786292748) (lf 909811794976522266) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698569923) (lf 7674593213570546450452) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 7674755366246876266558) (lf 3244303) (lf 3244303))) (node (node (lf 9961593097067841011718) (lf 136350985551916) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 11437512780695877238806) (lf 1103512762401538096) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287299617) (lf 828753601236353050) (lf 53332287299617) (lf 53332287299617)) (lf 3391803)) (node (node (lf 50031738740763) (lf 125356540198966) (lf 50031738740763) (lf 50031738740763)) (node (lf 9445602264933595545760) (lf 693629113969360904) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136355080077512) (lf 792723700276658212) (lf 136355080077512) (lf 136355080077512)) (lf 3424613)) (node (node (lf 29139809902627) (lf 136354072559706) (lf 29139809902627) (lf 29139809902627)) (node (lf 12175202411205714526218) (lf 666609715228344332) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7986798647) (lf 855785096081817648) (lf 7986798647) (lf 7986798647)) (lf 954865381221548043))) (node (node (node (lf 1089541) (lf 864785690750517292) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486540) (lf 1103475378200330276) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966907031) (lf 7674755343157132083220) (lf 14966907031) (lf 14966907031)) (node (lf 3195163) (lf 1044946177512521798) (lf 3195163) (lf 3195163))) (node (node (lf 10403094675) (lf 1116998268757737524) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 134703462531140) (lf 16711688377) (lf 16711688377)) (node (lf 6913024067) (lf 7453340374375221149722) (lf 6913024067) (lf 6913024067)) (lf 3547567)) (node (node (lf 12684845197) (lf 123157785346106) (lf 12684845197) (lf 12684845197)) (node (lf 42336097181763) (lf 1044926382142177288) (lf 42336097181763) (lf 42336097181763)) (node (lf 7315497005) (lf 828755801064947750) (lf 7315497005) (lf 7315497005)) (lf 3473779)) (node (node (lf 1026915284114751620) (lf 1103472077786349576) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082829) (lf 7453178237092054122508) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153058410315284664) (lf 96762929381424) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 14227767303))) (node (node (node (lf 11074183301) (lf 102266124582956) (lf 11074183301) (lf 11074183301)) (node (lf 3288703017) (lf 101166210834470) (lf 3288703017) (lf 3288703017)) (node (lf 12765696389844703002698) (lf 7674584207470803320854) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3309863)) (node (node (lf 14295408787) (lf 14227767348) (lf 14295408787) (lf 14295408787)) (node (lf 12685107373) (lf 114357464399952) (lf 12685107373) (lf 12685107373)) (node (lf 128108474425509) (lf 7453250305681208459296) (lf 128108474425509) (lf 128108474425509)) (lf 3293515)) (node (node (lf 6375612447) (lf 126456722931776) (lf 6375612447) (lf 6375612447)) (node (lf 56630151012419) (lf 936849886690279432) (lf 56630151012419) (lf 56630151012419)) (node (lf 1007735) (lf 101166210547750) (lf 1007735) (lf 1007735)) (lf 3473789)) (node (node (lf 22542605918217) (lf 1103463281961631756) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731147) (lf 909828289194442764) (lf 7449731147) (lf 7449731147)) (node (lf 1153055660864929980) (lf 104465953226814) (lf 1153055660864929980) (lf 1153055660864929980)) (lf 954857684640038952))) (node (node (node (lf 352267) (lf 9150503889449974857772) (lf 352267) (lf 352267)) (node (lf 12282388643) (lf 101166881873968) (lf 12282388643) (lf 12282388643)) (node (lf 15101305037) (lf 8781442895090918227990) (lf 15101305037) (lf 15101305037)) (lf 3522861)) (node (node (lf 10134659209) (lf 105565330604086) (lf 10134659209) (lf 10134659209)) (node (lf 1581121) (lf 5534689829625983565832) (lf 1581121) (lf 1581121)) (node (lf 135805324288199) (lf 7674755349754201849888) (lf 135805324288199) (lf 135805324288199)) (lf 3359067)) (node (node (lf 15101075617) (lf 119860458373196) (lf 15101075617) (lf 15101075617)) (node (lf 48933166964745) (lf 8191264170624869285896) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023635) (lf 1044949473899970598) (lf 2023635) (lf 2023635)) (lf 1026915279751708679)) (node (node (lf 12550758563) (lf 675621316220600340) (lf 12550758563) (lf 12550758563)) (node (lf 123159329734856) (lf 7453160227091591118868) (lf 123159329734856) (lf 123159329734856)) (node (lf 3547567) (lf 936859785516154954) (lf 3547567) (lf 3547567)) (lf 954863182198259752)))) (node (node (node (node (lf 548875) (lf 1008922871206674472) (lf 548875) (lf 548875)) (node (lf 97318390292621) (lf 1103472079396962336) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 7305703368091958116372) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178773) (lf 8781560010671462629438) (lf 3178773) (lf 3178773))) (node (node (lf 5435957261) (lf 954863182198259764) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 111063023394890) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025212113) (lf 747682206444732442) (lf 123710025212113) (lf 123710025212113)) (lf 3522875)) (node (node (lf 10404369013426299748362) (lf 8486367067296275890234) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1597507) (lf 7453205256490795139080) (lf 1597507) (lf 1597507)) (node (lf 15235375275) (lf 101166076330020) (lf 15235375275) (lf 15235375275)) (lf 3457383)) (node (node (lf 55528357437477) (lf 126458870415456) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698504387) (lf 666609716570521612) (lf 14698504387) (lf 14698504387)) (node (lf 2023655) (lf 936849889374634032) (lf 2023655) (lf 2023655)) (lf 12482723847))) (node (node (node (lf 4630585349) (lf 1026915279751774252) (lf 4630585349) (lf 4630585349)) (node (lf 1450151) (lf 134701180813348) (lf 1450151) (lf 1450151)) (node (lf 135254024700054) (lf 8191291198819703324692) (lf 135254024700054) (lf 135254024700054)) (node (lf 3178785) (lf 1071967769371279434) (lf 3178785) (lf 3178785))) (node (node (lf 12013723795) (lf 1117002666804314164) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 16442392644) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789603) (lf 7674755346455666966554) (lf 15369789603) (lf 15369789603)) (lf 3227973)) (node (node (lf 14832377997) (lf 109964048269376) (lf 14832377997) (lf 14832377997)) (node (lf 55530505183301) (lf 7010555456314998652936) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676941) (lf 7010555472807673069606) (lf 15906676941) (lf 15906676941)) (lf 3408249)) (node (node (lf 56627600613411) (lf 1103486371437723656) (lf 56627600613411) (lf 56627600613411)) (node (lf 1062970472298815690) (lf 1044925282898968588) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1007725) (lf 891809489148756016) (lf 1007725) (lf 1007725)) (lf 14630469643))) (node (node (node (lf 319495) (lf 8412580083304722071596) (lf 319495) (lf 319495)) (node (lf 35737416572945) (lf 1103492970520854566) (lf 35737416572945) (lf 35737416572945)) (node (lf 122610245066907) (lf 7453232285785140805654) (lf 122610245066907) (lf 122610245066907)) (lf 3522857)) (node (node (lf 14295408773) (lf 1117015860944044084) (lf 14295408773) (lf 14295408773)) (node (lf 1548461) (lf 134705073340504) (lf 1548461) (lf 1548461)) (node (lf 1099005867797004452) (lf 7674638256163890004000) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3490125)) (node (node (lf 4228112407) (lf 8265096218100487585864) (lf 4228112407) (lf 4228112407)) (node (lf 12027736546106405347334) (lf 7453340364479616499720) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1007715) (lf 7453340380972290916390) (lf 1007715) (lf 1007715)) (lf 3489988619)) (node (node (lf 1333088032240467976) (lf 1103472078054785036) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1712209) (lf 7453340366678639755276) (lf 1712209) (lf 1712209)) (node (lf 141303889002688) (lf 104465953390654) (lf 141303889002688) (lf 141303889002688)) (lf 1116987273641295912))) (node (node (node (lf 9887797105876965343236) (lf 8412670155297269645356) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 837769598262853778) (lf 96765278191664) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1810637) (lf 7453340372176197894166) (lf 1810637) (lf 1810637)) (lf 3309873)) (node (node (lf 12416376969) (lf 109963377180726) (lf 12416376969) (lf 12416376969)) (node (lf 175926222913568) (lf 7674512142180183867400) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805189808295) (lf 6494001601647080685604) (lf 135805189808295) (lf 135805189808295)) (lf 3490139)) (node (node (lf 2886000675) (lf 126457528238156) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852041) (lf 8191291192222633558024) (lf 48933703852041) (lf 48933703852041)) (node (lf 1728691) (lf 7453277332776530870314) (lf 1728691) (lf 1728691)) (lf 102258474123275)) (node (node (lf 1417261) (lf 134700107071508) (lf 1417261) (lf 1417261)) (node (lf 15034097864) (lf 6125012668180596998164) (lf 15034097864) (lf 15034097864)) (node (lf 3227913) (lf 1071967774337515594) (lf 3227913) (lf 3227913)) (lf 12482723880)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026943867054456872) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 134700912377888) (lf 97318390243469) (lf 97318390243469)) (node (lf 134155184283858) (lf 909828289731313684) (lf 134155184283858) (lf 134155184283858)) (node (lf 3326229) (lf 936857579513495620) (lf 3326229) (lf 3326229))) (node (node (lf 3288604689) (lf 918836583665713204) (lf 3288604689) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 16443179096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 141302345375905) (lf 7674611231267590848538) (lf 141302345375905) (lf 141302345375905)) (lf 3277119)) (node (node (lf 14698373275) (lf 8412634134196832010298) (lf 14698373275) (lf 14698373275)) (node (lf 5033746499) (lf 7453223270889304653832) (lf 5033746499) (lf 5033746499)) (node (lf 129757540335786) (lf 936838887815807012) (lf 129757540335786) (lf 129757540335786)) (lf 3441009)) (node (node (lf 29140078338053) (lf 136354877866086) (lf 29140078338053) (lf 29140078338053)) (node (lf 42336231399437) (lf 6124994649384040972300) (lf 42336231399437) (lf 42336231399437)) (node (lf 1693419988264583256) (lf 855780690787549232) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 13422362635))) (node (node (node (lf 2483200005) (lf 6863008545114027376684) (lf 2483200005) (lf 2483200005)) (node (lf 1564843) (lf 1103496268921569316) (lf 1564843) (lf 1564843)) (node (lf 66526963769429) (lf 6272586621870053474326) (lf 66526963769429) (lf 66526963769429)) (lf 3326241)) (node (node (lf 1220629) (lf 1035940071326974004) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 1103496271203270726) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859779) (lf 1044949473094664218) (lf 1859779) (lf 1859779)) (lf 3211591)) (node (node (lf 990879889287708812) (lf 112163071557696) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 97926090784102505085681668) (lf 7674638242969750470664) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927759) (lf 7674638259462424887334) (lf 7449927759) (lf 7449927759)) (lf 3506553)) (node (node (lf 88859811120682653817520134) (lf 1103492968507588616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062970472097464460) (lf 765688907030675468) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2105565) (lf 1044946176036126768) (lf 2105565) (lf 2105565)) (lf 1117018059967332363))) (node (node (node (lf 9740205138888510980100) (lf 7822320301741961707564) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953460909) (lf 134705745018918) (lf 12953460909) (lf 12953460909)) (node (lf 999920078253867162) (lf 7674611229068567592982) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260715)) (node (node (lf 1252030384766599174) (lf 15301640244) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 11732417495893935570974) (lf 134706148212846) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 61029808365607) (lf 101165807894560) (lf 61029808365607) (lf 61029808365607)) (lf 3391829)) (node (node (lf 53330676293649) (lf 119860189937736) (lf 53330676293649) (lf 53330676293649)) (node (lf 15503777987) (lf 74772696825864) (lf 15503777987) (lf 15503777987)) (node (lf 811059) (lf 91265371242534) (lf 811059) (lf 811059)) (lf 327691)) (node (node (lf 10994520700901422022666) (lf 1103490769752735756) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5436465225) (lf 909804096448970764) (lf 5436465225) (lf 5436465225)) (node (lf 3227907) (lf 114361557975108) (lf 3227907) (lf 3227907)) (lf 112155286732840))) (node (node (node (lf 13758472325) (lf 119858310889516) (lf 13758472325) (lf 13758472325)) (node (lf 11363716796102272647188) (lf 1103492971191943216) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1576312652513787934) (lf 7674755344256643710998) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3473717)) (node (node (lf 12416458889) (lf 8486457137089800208438) (lf 12416458889) (lf 12416458889)) (node (lf 141300197744817) (lf 6272568599774962565128) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870067985174806694) (lf 1044926384021225508) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277151)) (node (node (lf 12013838499) (lf 123159530176596) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035209) (lf 5682263784414951669772) (lf 128107132035209) (lf 128107132035209)) (node (lf 958549) (lf 101166478983210) (lf 958549) (lf 958549)) (lf 125351036878859)) (node (node (lf 24741897609229) (lf 1103469879702585366) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586627) (lf 7674566191972782178324) (lf 6107586627) (lf 6107586627)) (node (lf 3178765) (lf 1071971072872398928) (lf 3178765) (lf 3178765)) (lf 1035933474257109032)))) (node (node (node (node (lf 1335443) (lf 15301640232) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 134700912541728) (lf 130303739076749) (lf 130303739076749)) (node (lf 134155184283796) (lf 7674701299961603538964) (lf 134155184283796) (lf 134155184283796)) (node (lf 3277079) (lf 999913472794427460) (lf 3277079) (lf 3277079))) (node (node (lf 1543675923) (lf 918839882200645684) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 909831586185822270) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564843680) (lf 7453277323980437848090) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3408193)) (node (node (lf 10805797005) (lf 8412670162993851039802) (lf 10805797005) (lf 10805797005)) (node (lf 15235342531) (lf 828753600028393480) (lf 15235342531) (lf 15235342531)) (node (lf 893005) (lf 936838888352776228) (lf 893005) (lf 893005)) (lf 3539313)) (node (node (lf 125905692565667) (lf 1103464381204840456) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124497688531386380) (lf 6125012663782550487052) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 141303956300009) (lf 1044939578966261808) (lf 141303956300009) (lf 141303956300009)) (lf 13690830859))) (node (node (node (lf 10000343173) (lf 7084387488397454164012) (lf 10000343173) (lf 10000343173)) (node (lf 1958079) (lf 1103478676869480486) (lf 1958079) (lf 1958079)) (node (lf 1549304248486494280) (lf 7453205264187376533526) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3162407)) (node (node (lf 1243039678052057092) (lf 1008922871206674484) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 855787295844221082) (lf 936859781019861066) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 13134604257418382426180) (lf 1044925284241145888) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3342663)) (node (node (lf 990895282853150860) (lf 8412724209487914467392) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 97926681115943860034904068) (lf 855785093397463048) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7315529777) (lf 101166210383910) (lf 7315529777) (lf 7315529777)) (lf 3375485)) (node (node (lf 127005875298467) (lf 134699301928968) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 828759097855049740) (lf 6376005711) (lf 6376005711)) (node (lf 2007229) (lf 1044949474571059248) (lf 2007229) (lf 2007229)) (lf 16643981323))) (node (node (node (lf 13490004101) (lf 7822338316140471222316) (lf 13490004101) (lf 13490004101)) (node (lf 3959857203) (lf 909820591069544490) (lf 3959857203) (lf 3959857203)) (node (lf 14832853205) (lf 7453277321781414592534) (lf 14832853205) (lf 14832853205)) (lf 3391789)) (node (node (lf 1237139) (lf 102266795671606) (lf 1237139) (lf 1237139)) (node (lf 106115691405495) (lf 6272523563778688778248) (lf 106115691405495) (lf 106115691405495)) (node (lf 128108608643271) (lf 8781505950983259668512) (lf 128108608643271) (lf 128108608643271)) (lf 3178841)) (node (node (lf 1297089473536073744) (lf 125357748158536) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 48933166964805) (lf 7674737322161552801800) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007267) (lf 1044946175365038118) (lf 2007267) (lf 2007267)) (lf 918828887084204043)) (node (node (lf 1417387) (lf 134705744805900) (lf 1417387) (lf 1417387)) (node (lf 6510223437) (lf 6124994653782087483412) (lf 6510223437) (lf 6510223437)) (node (lf 3318163) (lf 909835988728627270) (lf 3318163) (lf 3318163)) (lf 126450682724392))) (node (node (node (lf 139275) (lf 8486529189186280128556) (lf 139275) (lf 139275)) (node (lf 34638307581975) (lf 134701986283568) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 7453205266386399789082) (lf 1843297) (lf 1843297)) (lf 3408183)) (node (node (lf 101165808402568) (lf 8412724203990356328502) (lf 101165808402568) (lf 101165808402568)) (node (lf 106115288670369) (lf 6051225685288554807304) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835899593) (lf 828759099465662500) (lf 136904835899593) (lf 136904835899593)) (lf 3490145)) (node (node (lf 12013887651) (lf 136353669906516) (lf 12013887651) (lf 12013887651)) (node (lf 127556839325832) (lf 6272559594774731063308) (lf 127556839325832) (lf 127556839325832)) (node (lf 2007253) (lf 7674755355251759988778) (lf 2007253) (lf 2007253)) (lf 425995)) (node (node (lf 59926672416805) (lf 1103486372377247766) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916691) (lf 1044925283435839508) (lf 14295916691) (lf 14295916691)) (node (lf 3293453) (lf 130857454469230) (lf 3293453) (lf 3293453)) (lf 954873077803057192))))) (node (node (node (node (node (lf 155655) (lf 1026932871938015272) (lf 155655) (lf 155655)) (node (lf 11068532857727317475340) (lf 1103492969715548186) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569875) (lf 7453250299084138692628) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 909831584239665214) (lf 3260687) (lf 3260687))) (node (node (lf 1140957193) (lf 837769590141796404) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091763) (lf 16443179076) (lf 105015777091763) (lf 105015777091763)) (node (lf 1585320401457315920) (lf 747682205102555162) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440955)) (node (node (lf 10404224882845061103626) (lf 126456051843126) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9445602264933595480224) (lf 7453178234893030866952) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16040960203) (lf 1044931881579446308) (lf 16040960203) (lf 16040960203)) (lf 3457381)) (node (node (lf 55528894275619) (lf 8486529217773582450784) (lf 55528894275619) (lf 55528894275619)) (node (lf 12175256455500821782538) (lf 7305577262904345001996) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16712130791) (lf 101166881472560) (lf 16712130791) (lf 16712130791)) (lf 981886979388424203))) (node (node (node (lf 872488965) (lf 900814488306352172) (lf 872488965) (lf 872488965)) (node (lf 8707709974640019669132) (lf 1103478676735262756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 135254830104774) (lf 1044946174157078548) (lf 135254830104774) (lf 135254830104774)) (node (lf 3244315) (lf 936857580050448454) (lf 3244315) (lf 3244315))) (node (node (lf 12013707411) (lf 12885426228) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 134703730999364) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504023779) (lf 909811792090791962) (lf 15504023779) (lf 15504023779)) (lf 3457347)) (node (node (lf 14832328845) (lf 125356808634426) (lf 14832328845) (lf 14832328845)) (node (lf 46734412128323) (lf 7453250292487068925960) (lf 46734412128323) (lf 46734412128323)) (node (lf 1941733) (lf 7453250308979743342630) (lf 1941733) (lf 1941733)) (lf 3539315)) (node (node (lf 125355399856260) (lf 1103473177297993736) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793849485) (lf 7674539165976971395084) (lf 121509793849485) (lf 121509793849485)) (node (lf 1121531563521933496) (lf 127555160539184) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 14227767307))) (node (node (node (lf 738671712145571973) (lf 7822284272944942678060) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 35737416605713) (lf 1103486373450989606) (lf 35737416605713) (lf 35737416605713)) (node (lf 12765696389844702937114) (lf 6272640665065582018582) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3326247)) (node (node (lf 14295408787) (lf 1008926169741606964) (lf 14295408787) (lf 14295408787)) (node (lf 1548475) (lf 1103503968455868496) (lf 1548475) (lf 1548475)) (node (lf 130307766132901) (lf 828759099197227040) (lf 130307766132901) (lf 130307766132901)) (lf 3342667)) (node (node (lf 2080595991) (lf 136352327729216) (lf 2080595991) (lf 2080595991)) (node (lf 12027628456416746422278) (lf 101164197281800) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 974947) (lf 999900283486847014) (lf 974947) (lf 974947)) (lf 3506557)) (node (node (lf 26940786663433) (lf 666609718919331852) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989319) (lf 936849886958714892) (lf 6375989319) (lf 6375989319)) (node (lf 17249018081) (lf 891817192172601406) (lf 17249018081) (lf 17249018081)) (lf 1008900880973791272))) (node (node (node (lf 614411) (lf 112161729380396) (lf 614411) (lf 614411)) (node (lf 12282388627) (lf 134702523875376) (lf 12282388627) (lf 12282388627)) (node (lf 1843421) (lf 909828289865531414) (lf 1843421) (lf 1843421)) (lf 3178801)) (node (node (lf 12416376981) (lf 7822320307239519846454) (lf 12416376981) (lf 12416376981)) (node (lf 35738356162593) (lf 5682263782215928414216) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608413863) (lf 1044946174962384928) (lf 128108608413863) (lf 128108608413863)) (lf 3391835)) (node (node (lf 1335331) (lf 8412724216084984234060) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 1044946173351772168) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023603) (lf 8781587019075087368230) (lf 2023603) (lf 2023603)) (lf 1026915279751708683)) (node (node (lf 1400995) (lf 1103473178103300116) (lf 1400995) (lf 1400995)) (node (lf 123159329734856) (lf 7674521155976508391444) (lf 123159329734856) (lf 123159329734856)) (node (lf 3383707) (lf 111063023157322) (lf 3383707) (lf 3383707)) (lf 12214255656)))) (node (node (node (node (lf 286739) (lf 1026937269984591912) (lf 286739) (lf 286739)) (node (lf 95119232770189) (lf 1103473178908606496) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308436063486623812) (lf 7453277320681902964756) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3195157) (lf 936853182003937342) (lf 3195157) (lf 3195157))) (node (node (lf 2214731785) (lf 1026920777309929524) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091735) (lf 134703731900490) (lf 105015777091735) (lf 105015777091735)) (node (lf 141302345490641) (lf 6494019610548032061466) (lf 141302345490641) (lf 141302345490641)) (lf 3162431)) (node (node (lf 85232590957989897410068490) (lf 105565599039546) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 7674566185375712411656) (lf 4765294659) (lf 4765294659)) (node (lf 130857723248842) (lf 127555698196516) (lf 130857723248842) (lf 130857723248842)) (lf 3285391)) (node (node (lf 29139809902597) (lf 136354475212896) (lf 29139809902597) (lf 29139809902597)) (node (lf 119860459299010) (lf 8191020978444014092300) (lf 119860459299010) (lf 119860459299010)) (node (lf 16577781943) (lf 101166881636400) (lf 16577781943) (lf 16577781943)) (lf 12482723851))) (node (node (node (lf 1409392645) (lf 1035922479140732972) (lf 1409392645) (lf 1409392645)) (node (lf 1564849) (lf 1103490771363348516) (lf 1564849) (lf 1564849)) (node (lf 135254830006422) (lf 1044949472692011028) (lf 135254830006422) (lf 135254830006422)) (node (lf 3211553) (lf 127557308186704) (lf 3211553) (lf 3211553))) (node (node (lf 12013756563) (lf 13422362676) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909034) (lf 134705073340484) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892579) (lf 909811793030365210) (lf 1892579) (lf 1892579)) (lf 3260741)) (node (node (lf 12684796045) (lf 8265060184905422045248) (lf 12684796045) (lf 12684796045)) (node (lf 55531042054213) (lf 792708305771692040) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676909) (lf 792724798446108710) (lf 15906676909) (lf 15906676909)) (lf 3424633)) (node (node (lf 56628540153895) (lf 134699301765128) (lf 56628540153895) (lf 56628540153895)) (node (lf 990906280989769868) (lf 828753600296828940) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 208915397509228) (lf 7674755358550294872112) (lf 208915397509228) (lf 208915397509228)) (lf 1026943867054456843))) (node (node (node (lf 581639) (lf 8486367059599694495788) (lf 581639) (lf 581639)) (node (lf 4362477609) (lf 1103496269055787046) (lf 4362477609) (lf 4362477609)) (node (lf 122610245001371) (lf 7674593214670058078230) (lf 122610245001371) (lf 122610245001371)) (lf 3162411)) (node (node (lf 1237015) (lf 15033172020) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 16443572312) (lf 1564735) (lf 1564735)) (node (lf 1099008066820260004) (lf 1044931881311010848) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3539277)) (node (node (lf 6375596055) (lf 8412670170690432434248) (lf 6375596055) (lf 6375596055)) (node (lf 12027736546106338197510) (lf 7674701293364533772296) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1007699) (lf 7674701309857208188966) (lf 1007699) (lf 1007699)) (lf 105557411561483)) (node (node (lf 1333091880732508168) (lf 1103473177566429196) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 44535523156041) (lf 909804095509397516) (lf 44535523156041) (lf 44535523156041)) (node (lf 3162371) (lf 127556101013566) (lf 3162371) (lf 3162371)) (lf 11543085096))) (node (node (node (lf 81000834017446539126980612) (lf 9150539918246993887276) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 29140480991253) (lf 1103490772168654896) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826911) (lf 909809593067536406) (lf 1826911) (lf 1826911)) (lf 3375413)) (node (node (lf 10805747849) (lf 112162400469046) (lf 10805747849) (lf 10805747849)) (node (lf 106115691389105) (lf 5682272789415183171592) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870068535266394310) (lf 828753601907441700) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539291)) (node (node (lf 3422871587) (lf 136353133035596) (lf 3422871587) (lf 3422871587)) (node (lf 128107132035271) (lf 1044949471886704648) (lf 128107132035271) (lf 128107132035271)) (node (lf 1108019663920054450) (lf 1044931881982099498) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 112155286732811)) (node (node (lf 26941055131685) (lf 1103492969312894996) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 6272586620770541846548) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 114361558040656) (lf 3260681) (lf 3260681)) (lf 981890277923356712)))) (node (node (node (node (lf 1204357) (lf 15033172008) (lf 1204357) (lf 1204357)) (node (lf 130304007577765) (lf 909815093511405600) (lf 130304007577765) (lf 130304007577765)) (node (lf 1098999269653364884) (lf 936849887495585812) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3162391) (lf 108857557303364) (lf 3162391) (lf 3162391))) (node (node (lf 5436088337) (lf 981886979388424244) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 12349038680) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564942032) (lf 765696604954247194) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3309887)) (node (node (lf 120409073868947) (lf 8486421110491804434490) (lf 120409073868947) (lf 120409073868947)) (node (lf 97322144410151951708749891) (lf 7674584199774221926408) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 130857051963562) (lf 127554355232804) (lf 130857051963562) (lf 130857051963562)) (lf 3457393)) (node (node (lf 55528894341157) (lf 1103458883646619656) (lf 55528894341157) (lf 55528894341157)) (node (lf 59928820162629) (lf 6272568601973985820684) (lf 59928820162629) (lf 59928820162629)) (node (lf 206716307161204) (lf 7305766433879904206896) (lf 206716307161204) (lf 206716307161204)) (lf 954875276826345483))) (node (node (node (lf 4630683653) (lf 7527091331768779194412) (lf 4630683653) (lf 4630683653)) (node (lf 1958059) (lf 134701180977188) (lf 1958059) (lf 1958059)) (node (lf 66526426865737) (lf 6493947550754970746902) (lf 66526426865737) (lf 66526426865737)) (lf 3195173)) (node (node (lf 46732801122323) (lf 1117004865827602484) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015911276699) (lf 134703462678598) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859747) (lf 6493992592248802672672) (lf 1859747) (lf 1859747)) (lf 3227975)) (node (node (lf 990895282853200020) (lf 8412670166292385923136) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 97926681079912863791333380) (lf 792708307113869320) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 201218077802574) (lf 792724799788285990) (lf 201218077802574) (lf 201218077802574)) (lf 3539321)) (node (node (lf 10847144912192706764806) (lf 909801899774525448) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1062970472298815628) (lf 7453250294686092181516) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 2105533) (lf 8781560002974881234992) (lf 2105533) (lf 2105533)) (lf 15301640199))) (node (node (node (lf 79791760605864921497911300) (lf 8265042159511796252716) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12886352044) (lf 1103512761730449446) (lf 12886352044) (lf 12886352044)) (node (lf 999920078253801626) (lf 8781415873493153955862) (lf 999920078253801626) (lf 999920078253801626)) (lf 3309867)) (node (node (lf 1252030385236402182) (lf 15435874356) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1432179870104240158) (lf 5460866824533992112136) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 56631493189671) (lf 127555698163744) (lf 56631493189671) (lf 56631493189671)) (lf 3424597)) (node (node (lf 1297071879269629968) (lf 8412724213885960978504) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 126457260597442) (lf 127552476184584) (lf 126457260597442) (lf 126457260597442)) (node (lf 679987) (lf 7453376409769309945894) (lf 679987) (lf 679987)) (lf 94561490010123)) (node (node (lf 1342096881098178570) (lf 909804098395127820) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 6510223439) (lf 1044946173620207628) (lf 6510223439) (lf 6510223439)) (node (lf 3252619) (lf 12348751940) (lf 3252619) (lf 3252619)) (lf 116553870114856))) (node (node (node (lf 112711552835717) (lf 8412724198492798189612) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387172460461588500) (lf 909823890007081008) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1576312102422429726) (lf 1044946174291296278) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3506485)) (node (node (lf 87970997764232) (lf 9150539923744552026166) (lf 87970997764232) (lf 87970997764232)) (node (lf 141300197744801) (lf 6493929528659879837704) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835916005) (lf 7453250307880231714852) (lf 136904835916005) (lf 136904835916005)) (lf 3318163)) (node (node (lf 15235063971) (lf 9150611997831264501844) (lf 15235063971) (lf 15235063971)) (node (lf 127557309112518) (lf 5903624713299868942348) (lf 127557309112518) (lf 127557309112518)) (node (lf 958517) (lf 127555698245674) (lf 958517) (lf 958517)) (lf 136347495333895)) (node (node (lf 59926403964965) (lf 1103472078725873686) (lf 59926403964965) (lf 59926403964965)) (node (lf 1745107) (lf 6493992585651732906004) (lf 1745107) (lf 1745107)) (node (lf 3195149) (lf 15570763864) (lf 3195149) (lf 3195149)) (lf 1116998268757737512)))) (node (node (node (node (lf 1597587) (lf 15435874344) (lf 1597587) (lf 1597587)) (node (lf 6936768500368374268044) (lf 1103503965234642976) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14967005383) (lf 909808493555908628) (lf 14967005383) (lf 14967005383)) (node (lf 3293463) (lf 127557308121156) (lf 3293463) (lf 3293463))) (node (node (lf 1812111379) (lf 954868679756480564) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 1103492972131467326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214430625952) (lf 792718202718519322) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3440961)) (node (node (lf 10403094669) (lf 116560715481146) (lf 10403094669) (lf 10403094669)) (node (lf 14161633475) (lf 747672309497905160) (lf 14161633475) (lf 14161633475)) (node (lf 892973) (lf 8191291207615796346916) (lf 892973) (lf 892973)) (lf 3359091)) (node (node (lf 125905692565637) (lf 675614719150833672) (lf 125905692565637) (lf 125905692565637)) (node (lf 12249124496039062568972) (lf 6272586616372495335436) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136905775456441) (lf 891809487940780080) (lf 136905775456441) (lf 136905775456441)) (lf 981901273039798283))) (node (node (node (lf 11074084997) (lf 7527109346167288709164) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176731369638) (lf 792724802137096230) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1549304248956297288) (lf 6125057705276382412822) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3211559)) (node (node (lf 10182981059645083369476) (lf 1026937269984591924) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 855787295844155546) (lf 936859781422514250) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 13134604257418382426148) (lf 828753601639006240) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3162443)) (node (node (lf 2214846491) (lf 123158187999296) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 101164197117960) (lf 1630279) (lf 1630279)) (node (lf 202317522370640) (lf 891813892429758502) (lf 202317522370640) (lf 202317522370640)) (lf 3391869)) (node (node (lf 15503646887) (lf 134705744773128) (lf 15503646887) (lf 15503646887)) (node (lf 7449747535) (lf 7453277316283856453644) (lf 7449747535) (lf 7449747535)) (node (lf 1941725) (lf 8781587024572645507120) (lf 1941725) (lf 1941725)) (lf 94561490010152))) (node (node (node (lf 13422895236) (lf 8265060173910305767468) (lf 13422895236) (lf 13422895236)) (node (lf 3557187603) (lf 1103492970789290026) (lf 3557187603) (lf 3557187603)) (node (lf 14832853197) (lf 7674638250666331865110) (lf 14832853197) (lf 14832853197)) (lf 3440941)) (node (node (lf 1499287) (lf 7379562420672666271798) (lf 1499287) (lf 1499287)) (node (lf 12953575611) (lf 6493884492663606050824) (lf 12953575611) (lf 12953575611)) (node (lf 135805726957799) (lf 909815090625675296) (lf 135805726957799) (lf 135805726957799)) (lf 3227993)) (node (node (lf 1581217) (lf 126457259802696) (lf 1581217) (lf 1581217)) (node (lf 40136939708425) (lf 891787498916200456) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007251) (lf 8781559997477323096102) (lf 2007251) (lf 2007251)) (lf 954857684640038923)) (node (node (lf 102815948431523) (lf 1103512759985618956) (lf 102815948431523) (lf 102815948431523)) (node (lf 6510223433) (lf 6272568606372032331796) (lf 6510223433) (lf 6510223433)) (node (lf 3416479) (lf 936857586492899398) (lf 3416479) (lf 3416479)) (lf 136347495333928))) (node (node (node (lf 253969) (lf 9150611975841031946284) (lf 253969) (lf 253969)) (node (lf 65424633159703) (lf 96765278355504) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332690018385) (lf 6493992588950267789338) (lf 53332690018385) (lf 53332690018385)) (lf 3424567)) (node (node (lf 101165808386184) (lf 8486511180285328752694) (lf 101165808386184) (lf 101165808386184)) (node (lf 141300197695665) (lf 6125012661583527231496) (lf 141300197695665) (lf 141300197695665)) (node (lf 136355080093924) (lf 792723698934480932) (lf 136355080093924) (lf 136355080093924)) (lf 3514795)) (node (node (lf 15235113123) (lf 123159932829786) (lf 15235113123) (lf 15235113123)) (node (lf 127557309112456) (lf 6493920523659648335884) (lf 127557309112456) (lf 127557309112456)) (node (lf 2023543) (lf 909820589123387434) (lf 2023543) (lf 2023543)) (lf 837769590141796363)) (node (node (lf 59926672416781) (lf 134705744887830) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794259) (lf 6494001592850987663380) (lf 1794259) (lf 1794259)) (node (lf 3326221) (lf 909831583300091966) (lf 3326221) (lf 3326221)) (lf 1008916274136809512))))))
set_option maxRecDepth 524288 in
private def p29284 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5240318f93055605b40ed86530e52186c3208ea3038e3cb457c4f938292314c59381c71f250c966a68d99194a35e45a68c6d179a0134031816d038e0244050802703e2075c32986570e521bdc2ea85ed0bfa005402b806f064a37fa341cc89160e32745d28c93009a071c03081f10d053e5678e81da9f2702443224f9188f63e3e1ff84589e3b3c743144f8d80c6013413e8c5d15f2314c5cd81c701220aac0b6802703b6194c39485ed00a51a5e37b86969f17190439486928613362c0e38b4286070c242db83029f13350413e8c669f0f053432246c78d321b1a7c2c7390c453e0e030808b03f600c40354f81813a03427bfc37108593df67b7842c9ef703942164f7982e2069a7bbc0db01653dd61a9842c9ee700fc02f4f6781423d9a7b8c60701093d060268f409edf0dcc02f46138e1e184a7b6c2e702ad3dae0a68f5c9ed3019406c4f6784fa03427b2c6b30bd13d8e1c883e89ec3000c02946c18e761b027afc36907c13d7613e86449eb7076c00781069eb3009c0374f579dee194a302c0850c0a3bdc02b4f55842a3b5a305c60b0109034e02480d29ea70b440ab4f519dee1b42722c1f31c893d3e12282490ff118063008084835306a40d947218e821c842ac4f4d8092071401580529e970aac16a4f4980920154761cec30bd13ac604781c70c8b012476f86f70c8a06c400780031d613b7e02485f10c3e3b7a7a3c04901ad1a5638786949e8b0bf47a1c21504ad3d06050814700ca0aac13e81071e5a3cfe76d86269d7b0c3c1dd8015010a3af42e94f3d8dee195a79cc14900c63ce2356c7290d593cee0b982248d7b1a6435e4f3985aa041c34b86f70c553cde021820f1e6b05cc0d046038c060212799cef902ad3cc6024808700d60154797cef70bf13cb605080d083ab0aac0ea4f2b80ca0752794c64b0e653c9e0688f0903b13c96116829e9e4708a411582269e4308b411046858e821a1278fcedb0c613c7638786549e3701ac78cc6570dee17f278bc72f0d3d3c562cb8f138b5e1cb43a0873e8df719d4325c7190c95122637d84889e2313dc2784f0f83ae3ad675a86528dcf1d043734f0d86de0fa2785c0d11e133b6c3294f07849e0ba2397c7310e5d182630480848dab1d0436a4eeb8aee097413946678c9e199c129468382da3bac75145e785d2179c3414f0584ba09c2781c0a50231183e307873b0bd53bce2bb825d1de53c060eb80851d7a194277fc7390c9d3bf601d805e9df71ca43204ef98c623bde39485ec9d4f01340e38ea69deb012c06940d980960362779c2711d060ac2778c74b0d053bbe2bb82711d2e165a753c02900a517de39d85f69c8b15642d78e450e3d1c062ac8ea70e013bb6032804d02da3b84775c1d71dd318fc76cc73b0ca117760268ee08ba318f432285d10bba17a435d8ed89dcf18140424ed99db2015a35bc7290d6d3b9623d84269dc7191437b86ba9dc305b40d94edf80a600040684edd807e1252334c73b0cd1175e2eb80849db71ca430d45d78c361ca430240d9810a18142eb861b01b119b62ee866c9db300141a44ed7808606820c9c7390c2d063e0c888328317062c0c9818f10593b56025802b011e3b4e0298e9f810a3a7c2f44ed18e1e18a2767c0ed08593b361178ecb846a0882764c27905c53ab6756863c9d8f051c0684ec584720a6a761c5d10c2e034a760c7390c793afe39d86248d671ce43594ebd8e76180a75dc62d02b13ae604a8157010a3a7c316430b845e0c2a75bc0850c0a3ad62eb861b01a53ace30e870f0c853ac606880531d5f185c756c7390bd13aae3178ea98e76183a753c74b0e3d3a962ee86448353191404285dd0c11068e0d1801903513a8e0b681b09d4302ac08c4e9f8e72180238bc5410bc7178c38b4e9d803600840d0473d8e7a16ba340c57d08d210522f2c5e50d013a0e741868282f705e40bd856e9d37037c14d4e9988de0f7c2434e978e5a19c63a086708bc31cbc2f0869f05d13a5612082e88d37398c01145e78bce1a6a0d2c04303493a4e34d867b8e9619ea748c1af1ac1105e2be83f708d6032c20b4e838e9619ba732c2730ce716bc73286728bbf0bac34e85df0e7e3a0a747c25b035e0a02391c7230ab11b5e39886d68dcb1d2c3724e8d8e6219ca726c55d1c993a2e16585c49d1314b41d64e878a52117c1c583ac9d0b165424386fb8e5e1cc437d4e838a3a16ba740c17502e60b0273fc2bd046a0b0273ec319071d39ee2e385048ccf1ce43334e79858a0b0273bc5890b4d1a3e39c868e9ceb0b242e24e738b1a0d5a738c6b91cdf1c3c30e4e6d86ae139626e84e50add39ae28d8e698ae6130c733c5af0e0a399639887429cc705d40bb856e885316341ab84289cc316242d14e5f88ca0eca72ec5630ad210aa72dc5870b4d1bc639c86f09cb311941db449586ea017a249c49107d910be21785650851123e24a84930b891236247848d0b89395e248847a9cab0dc41ab4e5386e20fb2728c5af05d21cfc3a0869c9c9f11b416685c49c9b0b2c725c46d0b8939262228e478b5e1b94722c74b0e79390e2b88597097e390639687038e821c0a71fc2031c7b16bc33087190e8938ee2b884390b3516662b885830b310ff61fd83fd004538e62b885990a9609c271bc51f0492150a71ac5ab04c20b441574e338492147c1014e31835e072a2cac5710b29) (ReplayFast.packedGroup 6 0x1c213ac57704e909ce2bb827284ef15dc13b44138aea104a208c575082109c62bb827083b701940ed45978ae2165a157c5ab055d11262d48448856716ac15942b18b560ac22cdc5710b35103e2ba840e83b301940ec410d80c60432261c573098512f62b984bc897f15cc25f470d8af23982382c7310e4519fe398867e8dff1cc438246df8e821c9a364c7410d9119763a0865c8bab1ca42ea46bf8e521b7a31cc7290c71184639486108c031ce430045cf8e72173a352c7390d7d1a8e35286a28d1b1a9434646798d4a19e2332c6a50cc91936352864c8dfb1bfc37e46ed8dfe1bb236cc6ff0db11b3637f86cc862f1c6418b47078e321c32365c7190d951be638c87068bb71d2c2ed46998d321be2371c6990dc51b4e34c86d28d631a6435846f78dee1c4231dc6f70c751bd638786f48dc31c3c37046338e1e18ca2e9c73b0ba51aae39d86aa8c6f1cec31b45af8e9216ba39fc7470b5d1c9e39f85ae8e4b1d142d7471f8e8616ba2acc7270ab11a9e39285588bb71c7c2ac43178d4e0c5a00ac5db002917662ec80148bab175400a45d38ba600522e7c5cf00293a8e04780491e65396e155814905a93916024813f0122071c0148f329abf013475146678142012c76342d7827e0b5a327c5771e09181e2bc8e5a899715ec26545a38af2168a264c57b099113462bd84d0899b15ec26644cf8af6133a20ec57d083910662be8418882b15f420a441b8afa106a2d3c5790b4d16962bc85a4864b08f46af83bf0792181a09ac325026a35346cc8ee119b232946bc8aa1153a3ec45a686231836039c6e4463d8cce075a311c1c7012a04fc0b68063009a027c0148ea70bd21ce42e786230c7a193c00a8e4505ad3ec60768dc89dc303ac6e44e4582123b8475181d7094a0fd415685851c893cce79980529f533e5c570465783da06822f6c6530e5217b47cf4135864a04d464e8d331ada018c0a482ab02da076c32b86f70c56362c16b80e7181d0b5e031809f020d04d609a832505ae324c6938b2702923e9c66282e71f523ebe60380e71ae13eb625a80229f4f03ac6b84f9b8cea198638c866085af04d41928f9b1f5a0b5c5838c7d1f562fc4328c0e719410b5e0b6806502920aac7d381db0ca21cec3488faf01ce0b5c6684faf8556052416b8bf29f5b2c846448cc10122052415582e71f453eae17381431f5302447998ea69f4f05b47d2c09f1e1d3e8e31281569f37019409a83251f3605b407580e31f461ca432981db055632827d1c5ed16863e8660a8f9f81223a9a7cec3ab091d3e6e1928f8781d6350209ac3250cd23e1c7cc4133826a170c0994f9981da35c27cbc08b03e23e5603282ab03b6195c37b85fd1e1e00040354f879f0e3e4e0768ca09f1314a41d64f8782da3c3c04f8f6781da039460a4f5b812a0b9c1294f0f80ca05241558f95020d19a60768d408c4b0194319862f0e1e1cec32a86251eb5185e3348650864b0c9430b8d4d1b3232946bc8c6d00c605b43208cd9012a3c3c5e681f103ae195c37b85fd00d600bc60d8f6181e63722787cdc9194a1904050814700c63c3c01d8a9f03da07bc03d8d1108da3dcc07981370b820b2c15381a1034612b427e84c89e1f05b40268f0e8c8303d46e446178c2e32746998d6d1e82317230bc0850c2e19046498c53176e022c7b38cc51aaf0b9c0a486831e3e055a320c06502da190461c8b9b02920aac04581f103b6195c37b85fd0c5601ac00081068c8305b4032814d04fa3d045d281f103ae3d84329461b8ca61ca430d86828c3b3d0479646179a4e32246268bb100ca052415580a103e2076432b86f70c56041a303cd5906e2355a042c2470c82324c629814900c6013401d86830c2e187439c870f0c5a181c7b38cc5012a0b9c042815b07ae017c6c083751af93d9e07a8d708c83190461c8f2d1ece025463e4f6784fa05347968c7d05ce3d9c7b0c7291ec232827b3c63102ad3d86026861b1f023d2e0798bf09e5b03d4650464182da019402681490556076c32986510e521cec30d86410c5e1a4479680951ec209f4751824d1e953d8663380f518793cb60a4868318ce03d47b68c3c8d0705240268f66848f349c6448c4d02921a0c79380951982313405082ab00ca07641238f3901ea3e22793c0a11d6b012c75a46839a4e3134050804b02920aac03281070c4e1894394873b0c3618bc7968f8901ea3db46604325864a35346cc8ca5169a31b40e3804d0d063c2e05081470bd21ce430b80d28d0702443414ed781423b0e0a38091009a3b0c753468380a618a60168dfe864b0c943418d271912313403282ab0292028408382ab00ca18a4387865503b607640b3816b03da3b5c67846938292024402482ab00ca3cb430b861d0c361ce438787290bd23c2c32a869303b2090c7a54f0b8092019476f86f70cae3d840ed46838d063e2413e8c3918ba2be4629806302920aac0b681db0ca61944394873b0bda1a447858c3d05af0b9c16b4f0b812203c47854f1b80c604a4083809f17c93c2e7538be48d073c2c5838c9d187202440e38f86864b0c943418f271a66349c5908c89176201941558091004e07c478d81d89f1b03c46014f2784fa3e3461c46838d060c9403181491e1634cc6938b21189a2ec41558049014207c47934f0b8292018c0268f931ada3174155816d01423c2c0ed4f93809a)) (q (ReplayFast.packedGroup 6 0x3b741d64ce980762fcc50c8a17059e357465c8ce900f611b409b85c11f0f06840bb851499d305b4026806503da3bb40eb8f3d19d218240a38c3d01da3342674c535047a33a26aec16d03de00d43348d5d03ad3d6628d86de802b05b40f78eed002a075a380c03b00ca0b9431e81ed00f611b41658136864b04d4042870116862bac04f804d00ca0c940f681ef162a010c03d812d01d6058457c81471eb22d847c0c3ab1ebf08f42894f599d6e0ef47c88b649de739bc77a4d578a521712192c09f02da075c3298edb01d60c9457c401582da194c77d81b10b0a18e43088f3d009a019400a47018e0203d46ab4edf9cce13026abc1ed03de00ec03d812d1a1237ac76e8f888e0304d40b681d70ca63b6c07a8c15013e03a41928c66802b00d400a8199033602f4252826f0a360ca425e83f30e01354660a8c67013e0c960a38ef4826b021409a8325198129360508f58864b0c945908095149931361798d56949b35046a88c0301ce31346ad8edf0bd2293477980549aa3356c5268029013e01542f58ea9017a10346a84f599db6034a79cc06b0006075a799c6e508e21112798cef700a53c1609f80291d453bce0168d509dbf028476ac19301a53b1e17982e29d6305ac0158ea783ae3d5c0294e7785520b8a730c52b0449396e018816b1c8b01ac78c81d6864b350404a813f00ca03b4626804b014239146788f73064a3ada722c1ef02d6382e75a81d68cd301940f7816b0c7904d63348bb103e2022c09a8b21004e35040758c4d028e028403585f91b333b6c77a4d5d8ca618e40cd851b0e9716bc35182ea8cd302143a586691806350413c828f01ea313459080910052199c73785ef00aa356c526c36b1aa11d2e0428a4d026a2c843a581c919e235046ae82f1025604b46cc8043043a14a403d4d998b8a355e2d082a68e97350409a8b2101223e340758c4d0052027c0a382d980a60a762f4824783263bd209ac0f51a81021609a8279048e02146cc8c9d1ada0aac0a4816d03b6195434a82da849b03bc0788308810b0214123824d053a35e46b88bb7198a0b9c649814905b22c9c0e380271d450b665db8cc519260b6430ec0ed18a50b660458d56853b09341238085026a09e40b6829d0caa1a5430e8ca518fa0b9c0a182d88c3b091c09a827902da021414e86531df606c40e386550d2a09343a58e0b01da334430e8dc89c173ea45a6474b848e04d413c816d010a0a7432986550d2a3b6c126874b1f2e199c636474b97522f3430ec2e71cb50a760eb829d03e22e92126c135048e09346498085176e3e9c30e47498d9a1cfa348c3f10656103a30ecd79052a314c07a8b27038e09e4045814901ea191459342d58c8639bc068424d848e021409a827902da0b541268ba503e2075c3298efb0362071c65080f5160d09360b6829d0ca6195477d86950362071c12680e9169909360e3816d1cb6090c12680e91f2a2b8216ac24702da021409a8279052a0b546528ba5187207c430e81d7160e194c0e38efb1abd0b560b6829d0ca63b6c77d81b1038e0b543208b4c85ab071c0a480f505aa2be214ec1db03ae0aac0f88bcc810b091c09a8279010a366464e8d6d055605b40ed86530caa3b6c7688d8b053a332c16b8c0f0cce039c62e429d84f2366464e8d8b01d605246b682ab02da076c3298edb05aa3172042c085048e04d413c829d192635e45938691198a0b9c3918e451f5e314a348c091038e3e9c348474787da3e741f446919af2052413c864518a519462c8829e853b091c042813504f20a743288b4d19b21c8c06f8c6c8ca305b413c8651038e2c3458382e70556396c0ed8ed90d2119460b682791abe18fc76c81db05562c1c63e8fab0e462fc43288c38853b09e414e8b4d038e357c75285f102523e7c60d429d84f20a743a380eb06111d1e0b68d5f0c7e3a9476c85f103b60aac58381291f3e2fc214ec16d053a071c5838af90556052405081db0ca61d1676d80d0853b05b46af863f1d4a3b640ed82ab160e30e4048814d1dbd0216123829d010a36646658c9d1ada0aac0b681db0caa3b4416b8c0f01e6362a042c247010a3e647c9816d01ca03b460a8fa51b910216123829d0076013409a8279010a31b46bc8ca519b2051c0508065012a1d0c0e1805f1a22382c76e837301a238147018e6f07763dc23a1cd5f0c8639bc333429d826a03d40748295852a159c14e46939dc60d22334c0f11a810b5605080d0848f32246a681491a4e0aac699813504f2091c590866919820b9c16a86911db2076c0078f388cd332243498f871899091e6a68d330cd2091a3a0c13f1f4506a602681a88ba3013c2e8473b82823b52214c4290855075603281d48e73024c7af473180c23cc2394c5791ced1c9e0a08f8081a70504069472382823ac238cc0611eb11c462d58ef28e1f01140d040578092015a029c04900a50166024805880ab012402a405b8092016a223c5a9088d11162d48444898315cc260410780c6041a0d8c04d036101be030806e83af01940eb410980c60422087c063021d0d2e027834a8693013c1a4406b80c201aa1c2c06707090d1e0278346869f013c1a7434d809e0d32085c063021506d602681b4837301340dc41b3809a06ca0dbc04d036d035602580d481af012c06b40d1809603421c1c06707050e1e033838680db0184036407180c2) (ReplayFast.packedGroup 6 0x31d250cc13f012a054c0b6804d14323a9c1ea4a19957a2afc3118c248497339c0b68669010a0b3c1258b0718fa28c407880eb17e230e40148f9f013a17a42f58eff1d52286233fc16d00523e7c51885e90bd63b0477f8ea9036217740ed85850e2209841588687017619fc04e828287ab01940eb86531db23bdc30183d500b5001602b8005068d28660ed8711017519a601d8a190cd234cc64e8d6d009a05b403180f3181e36c404f805f1b420dc401b840d0bbe36a2763c6ab07220cda334c669192603d4662813f01e603b46038d7f18a6027c66f4eb5890238ae0ac8e259e3e3bd266fccdf1af519a6673816d0cd203d463e80f301da2fc47638c39013a075c0a08eb48cd3339c0b6804d00ca286401d805f01e60dd41b88c271c5638643348e249b07103401b85de99cf04d46444a19810a28646998c9d1b5e01340318cb101ea332c6d8813f012e339a658c3bf047a36da50cc0851432349c6498d7d009a018c04c8cb101ea33146bf813f19cd32c61df823d1b05286601d8a19191232b4026816d00be03d407980ed18fa30e40a08cb11d8f00ec0f681ef00f63e246404cb1813201940eb8ed90c0632c41dd837319552866032803b010a04d4126804d02da054c04a80f301da286475381d6943304fc32986551db23b6c3198a190c053aee20680bc9d4f07b403d846d026e17041d643d787ae056250bce81034105de0428135049a05dc04a813f009a03cc5b18ce3142e2d82716c48d1f21285e50b80e715f202844da804102da34240f6807b025e04c41d58ec69a1305b47054ce380ca338c673c48519cb180475d4ce3877e08f45b44177812a04fc0a9816d02ee26cc4db8aeb142e027c548801505522c54021830903ae07b403d846d026e0b2c50b816d15d6027c09f8e7715211c060ac86310c223bec2ea85dd094a307a31ccef51e7e0422184c13f0caa18cc184815682ef02540a9816d00761c04076863903ae076c0f681ef055201ec23681370b8205dc6218ec90e85337e01b840d017a091c3064639812a04fc02680650ca6195476c8edb0c723b4431986031432338c04f82d70b56337c77a8c431dba31da671cf9917c9286609f8a19013e056411e8ce3077e12147164ce39dea31d266fc16d03de00d400a85770331286661283bf047a30a250bc279051e1d0c57c4669806e103404f85df861e02f430985d886130b94171424d826a05b412581c7061209345d48b0d19a207c404581d71e7a17f40798fa2849b071c0e1816d049a177c5e28c1503e2022c0178e448bbf19a40eb8f3d0bfa285c04c808b0bbe2b845d58edd17ad285e07a8f8c8cd307c407a8ae08bbf03d45b04309838e070c0b6804d00ca0c245868cb919a2339c01d805f01e603b476e837317e630f46728cdf19c6027c0a386688613177c0e1816d009a01941848d091bd600ec07780e900be3b7460a8c6706e637946e9809f028e3774334c099006e3af22efc0f1038e05b407a80eb15f22bac04f85df0c7b09140eb45df828e3ad2125c13502da019404282cf049602443348ea7142e28645d481f103ae18f479e85fd0bbe1c6276bc0f117893a9e334824b012204d40b68ed701e22f140f880271d4d3b5e334824b026a3e5c0758a3303e22e2476b8b9a946705b40eb86531dee28ca7cbc16d178a30540f88f9f1eae075a546c5c50a5a068a334c66904962a34668809101ce30f4050814719be00b416c4f1d8142051c1b6829d00b53b1e2e28ec705522a460838f1d03b52a36334824b1462286450b813502da01340328f9717e519a61258135025219a45468ea50be23e82546c669146205b40d885dd0b0a05b40268065151a2a4460a809f1f3e00a42f485eb0b9e3bfc75484a503b633a61568c1f817633a405e466981e203ac3348ea50be228ca334ca3102da013403281b10bba161451985e90bd63bfc75481db0b560ab460f809f005202ec2e780bd0aee193c2528668983f064c7ce8be4946702447cf8053005a307a518c09103de3ac22f6c16d009a01942f681ef17f228c45198f97813e3e7c01485e90bd63b0477f85cf1d5206c42ee81db094a02ec05e8585055a33a6327866987e6176c33745ed812205b475881d70bda2fe2192c16d009a01940f78669006a3bb40eb86530c723bec2ea819b033206c4252851b04b61614175869d0e061c8418984bc84970c94045824b175233a45704f81861e0d22674c08b01ea2f12125c325013201fc09a824b161a33946748cb91dba339a674c16d03de075c3298cd11db603cc0768bf31f2e30f2125c099026a02141258b6119d2010c7d481ed1f0201ea7d4c135049601fc0b681d70ca63b6c5a180f115d6027c7d44ce982da3ebc6748aea9f5f2c540f781d70ca63b6c03f809f16863ea60758ef515f1092e077824b1f5204d27d5c3ab00f53ea60b681d70ca63b6c03f80e901ea30546338f97813e3bd26a8c52b04410c9609a816d064a35445d48b0d03e2075c79e85fd1f2e3e8e5d4822317e535460b68d5115c207c40eb86531e7a3b6c2fe8f8d01c62be47cec1471f33028477a4f8d95c2088c5754d5181de03d40748bc503e205b40eb86531db63542111c02f00d5087e11185c1043d0c961928f8d161a3e5e0798cd09f1b03bc674c0f116850c9609a8085064a33a45864f8988da357609b85c102ef06840d181770992))) (q (q (ReplayFast.packedGroup 6 0x21400a824d0e0200cc6e94085802a328400a8bc5049a04d400a808501a62d0c09f81c7012a0194026829d1bca374c01680530bd217bc3008633047a05646f58ded08fa0f241f6836f1bb90a7604a8a4d1bcd034e14e80d30002093409a8015010a0abc01d813f012a01940268de71a1207b403d812f02621872069c01501a600dc6e9429d802a0f5c15783d7002a04d4126829d03da04c4097803b00f604fc0508085012a01940268de70c3b3ad46f48eb7151e08f46f683bf1bca0eac71643d78076093409f8095026a05b4032804d002a034c04f805f1bd60dd41b98de51ba63af46ee42af81ca319a14ec13f02da3c9c0eb40d3982a005604282cf01a600546998c9d1ada29cc53b8bbf02da0abc665813f01120f5c599802703fe07e414e45ed9f0a042214ecdb10bbe0a7402a45df811217bc3198e5102ad0f5e0798bbf193a332c0448309181e00bc699813f02da027c54882ad059e1bb40c98ef501da3172184c1f51cb50abe6b68c9d177e03d459982af01e2303a157c16d013e009c0438063009a36d40758c5d1b62051c6cc85f900da0e441578daf0bda0fa2157c36d1e9107fe01380871c8901c604f8027010e05b4031804d00a617a42f58ec11dfe173c7548d5f0bba075c0ed8585094a07d4674401581a6021409a8309012a00546498ba502da07c40eb86531dee199c6498ba502da3d2c04a802f0cd1005600a8071176e009c52e8a61038e04fc04a82cf1d46014c2f485eb1f0a17dc754806b03fe16bc34682af180e039c62980a10e4638d408342af813e0b5c05d827f84ba0aba038c16d00e2009c3804071838e02544eb89d90c462e240738b9b014201c40168bce80e32af40294015802a2c9c038861c82ef0e640364071802a2c9c0798c071afe028409f8cde802b05b409f8063012a013400a81c304fe00940bb8a750bbe07c401781d70caa3b6479e86330c0617f40ac807107a203cc6128495184d05de0b681c304fe000409f817707ae07c470543d781e60f5a13fc0950e022b845eb8bab0bbe3b745e9813f01422f542428e2a802b05b40268015146629d44da827e94eb2b8457c802f01ce2baa13fc0f304fe00bc2ef4a33802a05b43808ae10bbf03b45cd401582da00540bb85df136b03cc012849507ae00bc61343d787ae2e220bbc0a1027e025457081f103ae2a4415481768bbf03cc0b6804d04fe00bc1ebc037179d09fe09f8063012a2e2461281f103ae195476c863307ae180a00ac0a102da018c026870113ae276457080f304fe2e2400a8bab1ee60dc45e78bd517a210342ef4701812a19a213fc74304fe09ec050816d027e018c04a804d152216ac33489d717a62e2400a8bd5090a1c02334c1f11c890c2609a80d30612324c5d28c7d02da07c404581d70ca63bdc07a8667960e071c0138052861304d4069824d176e331407a8b27038e022c18480eb18a50c260138abe85b317a410ec1931f3904d664481351a4d034e04282cf0cd2034c6998c9d1ada2ccc026816d00c60874665813f011e0b640e28667061231740738c0f013e2a4415686ed0c0208f46db83cb079236cc2128da886130284047813f06123d22123c2470ddb183431680bb02ae1a2e13886710d3a0ba216cc08f027e018c0b6804d059e199c02985e90bd63e147608eff0c023aa46af85dd03b609842c282d918ba0a0c073867d181e1b9c11e809f017a36dc2e7810907e60f2c22242d981420b6233fc48502b1199e0168da0843b32740318d6d02da013453a80eb01e231746078147014200a410e8db5025617b43a3463d9dea3acc0dc45ed86de36a46d0830f07ab3bd473785d8861336c414ec36b1b4108760268daf0126087402a85e91962180210ecdaf06d23682069c669010a034c6938a5f19262c9c048821d180e039c6298147014203c4662872304f204c41258cf71b02313410d81a3098e04bc2e2424b853a3d3210ec0911926018c02682cf013e00a410e8cc5027e3e7c2f485eb0bde3e143008ea90c660b5c08480bb017a056412e82af07e211c434586ed08890876649809f01d63b0c62940d38cd20214673816d01a6070c0e38b15160e2d9c1268095049604c412281d7160e039c57c89b50ca63b6c3338279189a086c387812f1d0205da10dc21d04361712125cb0715d604fc04f8a91055202541258af9051e0c2431e424b827e027c54882a9012a05dc0eb82431c4a055a0bbc65306123b6c13c866681a7339c0b68669010a0b3c125809502ee28145048b070cfe2fc40738c390e4609ec06981f3194e00b402985e91dfe2d8c0ed417787aa092c673808502ee17b40738041027e28cc06981ed00f604bc09883ab154e31bc01682491d452a9e04a872304f22d845538c4d0b89034e04a816d03ae194c77b8edb00a6000401680d318dd28ce0738c77012a2d8470c45ed8bda010c51981ed00f60eac7c34b6385623bc439e4b61805a2afe7858052957b3b542f440058c02182c2f486bd00090f56673804d0cd202141ea81c7160e2d84126813f0132338c5b143d599ce19a404282cf049602541ea8b07195a19fc5f880e7187232bc0a08a4d86da121402d8a198bde18cc0ac43d58496339c0bb83d50082010c2f643d59432039c1ea81ed00f604c45268e890345293651880951886346478e8d1a87ab04fc04a816d009a075c1ea8653149a) (ReplayFast.packedGroup 6 0x1c400a862b05a60d0463e8ba5004e05b41e880550bd217bc77f863303ae07b40fb43d1994e0dac6574341994a32845d2802702da0bf4078834100aa17a477f83d103ad0d066508ba5004e2fc42ac835902da0194026827d013a034430c861f1cde174c7528f71061a0d040dc861d19550b4e65285df028631f416981c519023d1465042d3828631f416985e900a600a42f2c12917e10b4e0b68ec11dfe357c16981da8bbf281c65285df18fa17942fec1c5190207e465045e599423d7461c816d0bca17a42f78ec11dfe18cc6af8f5303b51796029802901ce2fc217cc2f90b89177e65085df038a3d1464045df994a3d742acc0eb18710fd6013836907320d1602a81039e5e01b2038c071029219a477086a680e3042c3158071038a05b400a8103068a37245e6802707ea33640ff81ed1bfe07dc318862f1dee17dc02a806d06b20da41c883e91c090fd617e81ff07a307b412b4345802a18ac0858071038a040c0b68065009a0aac0ed86530caa3b6479e8ef71db63b4431986030bfa1a0c1a283d107ea195c000805506b2039c5e28cd100da05641c883d908fa0f9c6f243f5973630f4013815900aa01b423e83d306b20e441f38c7487a3195c000809f00aa2e245f9835900da05641c883d908fa0f9c61243458c5605b415581db0ca63b6c341832701c603c46334327849603ac380424b9f4a2f92081c103153e34446e481f9842a010c03d846d03f2298454641f985fe095a081c16d00ca013415581db0ca6195476c8ef71db63b4431986030d0607e412586570002027c02a8103064e0b947a183591972056423e83d307da3462193c2ab0e820ab60738cd082072fcc5fc8157042a040a125c2310256195c000809f00aa0d6409489ef18520efc3a38c2483f30aac62182151e3630f40fbc15702070b9412b4071821618ac0b68065009a005403880cf03ee052433481f9179a009c02985e90bd63bfc2fb8ea903b6040c071806d0b9e306c05e83271bfd07e60a48aa1153a19a40b68065009a04a460d809f0052014c2f485eb1d823bfc2e78ea91abe17740ed84a50b0a0ab405e83f30ab2179414141f7802a18ac085807102da019402681f70496076c2d582ab055a2a745e6802700a617a42f585ef1d8218042fb8ea90c66357c2ee858503f2306c0718cd900da05641c8847d07a20fac70241f99f0a07e2125c6531dee014c0168027179d07de00a862b021601c44da8dc9136a092c66c8aa1153a07dc0738c1a862f14a428a424d9d260ba20fbc16d00ca013404f802900a62a442f485eb0bde0ab47c28ec10b9e3aa431981091abe1774252815907ea16140fb8c1e849705b4032804d0252306c04f802900a617a476086010b9e17741a28e030462383421283cb1c1107e604f85cf021201b405e84a5068a0fd4193824c80e318a4353816d0482191413e8a9d154201c466c824b179a009c02981ff03f2177a125c6a70c8a09f4050824b1a220c5c7a140718d4e191413e8dc90142092c6888aa1153a0c5c7a18bcd00e203c460d4317862e18a64da8c6c862f0b94322827d1b920bf466c86291d45042e00a822f02150c2625484c8821718ac00a810b194a2c1c2388309174a3cb463e8143141228140b68065009a09f41238bf1005e1c9c04e86190c3e39bc2ec85f71d523b647528f711e7201b405e81b903f20c9c1f984a5068a0c5c392430988e23cb463e83091902328401d821500f611b40798d5c861309f4184862582da01343938035013a186430f8ea91db23a9405d81d70312357a238cf9318710c265f8824781e63282085c62b02da0194026801508e219043348247136626dc5a68b0d05563c3c7ca862503b6028c0fc81590caa3b6476886030e7a3ccc0854247848229747d883090cd205b463680a115220ab47b08c6d014233643348c1b005e091a320c16d149a19040b68fa51e8203a40778be488e318ac0b68065009a00544ec866914662d3458682ab1e8218940ed8af902b2195476c8ed10c06042c2388b65084a2d6c11883c916d128ce315816d146618ac00a8a5d1f6229747b08a5d18da05b46e4866900763c9c0eb81ed00f611b409b8a6185f2095a52ec16d1e1e3d0404f8f6717ca03cc63349d98c5605b44ec8a4d969a3c3c7a0809f15f2038c57549d98c5605b44ec8a33979a3c3c7a0809f173603945c449d98c5603d409489d79b9205b4380cf0f013e3052353c149028e31b2334c149027e3362315c015045e18ac5908d271a9a19a45d88087004e322437685e900aa17d403689d71ab20d647b14669802a08bc6938c891a9a1c046448d270cd233046a6862b1642023c155874105ca04fc31281590dda17a400a806300aa1a9c7a18cf08d4f0d6423e804902d6076c76c860307a60fb46ac4669802a349c6448129180619a404f86a71e1d275e1b68d5a83ef01243008eb108e207dc72449b58dda17a402987018002000c78746ed85563e1477f8657001e076a353c16702d63d54678465785560524083462b991200546a08d270cd218ac0798c028c57027c15581491f4a041c0b3816b0c5633c479e803f0cae0762334c22f1a99199e1fb86808c4712141f04085861e0d1a00ac015010a362a30ec4d306ad0f5e0ac806d053b17dc3174085802a02146b8424d862e1a9a09ac4a90a29034e30885f8810b0054650813502da)) (q (ReplayFast.packedGroup 6 0x9ac15b82b50552159c2b680eb085603d4167823915b20c9462b8af5186a311c04f899b1f3e11ec2f484411f0a04324cdc4910a763152192c56d0ace10ac21683250cab008c18c816116290c962b3856d085a10ac2b58153004a010c59086530caa3bdc7688b33162a1244593899b133e2bbc5798af1013e070c1924b338a220ea473e844108f20fac5938aef013e0432593cf9f00aa313c1b68c509643076c57c816d187d2c560968f9095b32b645cb8b951f3e05b4586c5e91dfe076a583c04b1d6d041e0a38d990c4e041a30bc2530c2e3caa57cc16b03de075a2ebc1410bae035a575c2cf03a60aea570c2dd04c60aea55fc46d00f204f255ec4a3097d2a9e2318414954313f43864a9f87f2105254ec31906ad2a3e39285e30a852a3612d867904e129de36c873e94eb1b5438184bd0aa6103a539c331073d298603080650409297e28e862a94bb037c2c884308533164414c4a4d87ee1062519c5690991281e1c5831a940b11e422a46878d0e3a3477549ef83c639e24ecc4a90a1d0c160b1830493af117c1c58452936f164406f842a8daf1b5c20849b58e5a16524d9c3dd0a3a0e723a3c4ad0956008a3a1c38900451d0621a8411016a04f41db8153079a122a388c1150e0b0ffc22a4701858a171237acf1705d5081612482048dd71b3c33282068d4f0b3c175468383c6144233bc5af0a8a1652334c1e30575195e36586ea85670974159462b80ce018431546459e261652315c3dd073918a61f884488c4b019c1e286008c3b005c0d045fd88be11622f2c045034d177e1a48f6500ad1566017804b011201ac39381930be912762bd81a6893312bc287447188ce04f2222c02d06be0d247b2805487a714c41da43d1893a16d424c434380d60a740ac434182da3e7c2f48eff03b616ac2f58ea9005209ec04e85750aee02fa193c2e702863a8a13dc1c7146205b4024806500523e7c04e85e90bd6173c7608eff1d52357c2ee81db0b0a09ec13e84a50e220ac405f868707e61c1218dc3ff08b611e422942d5811a00cc1cc806e826b149c09a424b8056015a123c4b71f5907e623585c480e30c7418d856e802b0054315807103f2091c593808f0126021c6628d7d176e324c52f824b19ee010c15782fa849708bc12542d39d5a06ca125c1c502d235e41258fa718a5092e13e86831d6606c2123c1f900e201fc12380f31ae1091e6498c07013e0f446b841f980e201fc3158015048e023c04381f918fa2e942f282d3045e092a169ca070bf9092e65282d304fa027416a8d5e83f301c41238087011e18ac00a81f917523b5c12542ad8dea11d2125c24b045e2f32125c16d0556076c3298edb0d060c9a0fcc015045e07e40388247011e18ac0b6812919b20aac0ed86531db61a0c1568c3c83f300541178071048e023c315816d00fe07e466c834117e507e6123862b02da01c403f8015049607140fc8dc9182a0d06155809f152107e61a0809f06862a7c0fc8d10868705b4787434193de07e45fc424b80e2091c03e862b002a092c60a809f00520d046e442fb825a111418082fb0b890d060b6804d0556076c3298ef71df6175402c85dd061a0d641a184d306ae3772125c0eb0126092c03e8341013e00a41e982fd08e201cc12b4471953e0abc222c12b091e095c03c83ea87a705b402682ab03b6194c77b8edb1df6175402c86830bba0c341ac834309a60d5c639434198360d045f2424b82da381415581db0ca63b6c3418c7501d63792123c0710c5600541258b07048e08bc6524247848e0f4c5d280891e5a31f21e9cbf11e5a31f42ef8c8108e209f4312424b802a08bc12543cf87ee1052157c2191f55092e125862b055e0f3c5a142af81e637247a082ae879f039c1e7424b8c5605b403883d3088a156412589d68bbf00ec10a807b08da04dc16582568ab3156404f8f0f179a022466c455997e602245c4424b82da01f402680ed0076017c1258c1b19b2381c04f80971c0a0dc46ff8d831c05092e0b68f410495111631589d70c5605b407a83d3969a3e9457543cf82da2d3457c82ab0d063c240ed434184fa1d0a038c015045e01c20fbc3f1088901c60388d7100e2324c6bc81490c560f4c0318a5f009a00542ac81c519ee07e45db81f706821a0c0738c528683009c30c8e6f0bee17bc7b8806d00aa0e441ac83cf07d235f20fbca5f19ee07e45db8c9302920134603809f0bbe1a0c6298c9314be33dc0fc8bb7180e018c0758cc50c3a07b40fb809f004e018c318862f0c5a3bdc30885f71d7e180402a80bb017a01b408383410c9e1494195839b0d9a19da30ec0270e6201ac1ac85f50bf61804319834102b235f423e83ec8bbf009c30c8e6f0bee3aa42f7806d017a01541958d7a8ab3324c6bc81491eba314c3148bb7004e014c2f585f700d601b429285df00a617ac75485e91f0a05247ae8c530482027c30e80bb020e0b4432085588c5335e464981491eba314c31485de8c8305a47a68ead036118a60a48f5d18a6027c01480530bd23e1476081070c3a0b440d8816702d23d5467b461d81d63c1466245df81ce301a1e9c015045e0f4a2acc64f1f36080a1e9c0711af22c9c6b88c9301e6301c04f814907a303b46298cdf1afd01c600a822f00e10d061e983cf07ad042e1de860080e301c4652810b0286053463e82d3987203ac650410b8216) (ReplayFast.packedGroup 6 0x14b43ce4dff8f72380c2958dfe9c0714640328061032e081c32f8e8d0cca15dc13885510b5d37fe294875c852f098c14b4ded832212fa6f5c3f9154d37a60c685231579379e38186489bbb007400b81a69ba70a240e04dc982e207026dbc38f026936d628d84bc933f267c2884db38122174214dc56d053531b6187834a8ba331b42e84db182da06e2231c46308351fee198832f0ff51136058844c9b533acc06b4da1807612526ccc4b30045362e270835688a302c422881189b0714a425a83890a1d36062c684ee9aff078c1104d7d8a4212f2390c4a30b2e1cb438187210b5a12f26bdc4d9036535e6236813c9ae30fc42074d6d8a3614fa6aec02f07ad356e2f0859a9a6705046994d598342133a6a6ce71069d34ce04a8b069a4f15942b6829e9a370d6c59f4d198282344604e8ef49a13053c77a4cf784920bb2678c12b0b8933a628d85ae99cf02240364ce3805e02f266fc6110c4d3366017808901a51c8e13e8722943328640294cd183f601ba17fc4a709910be617f82f8999705a40d84cc58cf209da660c56d0ace10c265cccb916820dac6e84cb986ca0d7459f4cb18b2e3a5c13941a982da06a2657cb69098532b61b18e1a8c8307143204cab86c20d745a94ca793620d744d74ca587ee2a9a650c11504c60af264fc1c51a1532761ac85049937152c1394c97892203da649c6b90d6e39bc77380091de9324625384ca987f15a42b1842c964b30fc5924c8f8a0a140c25384ce991b113c23d4c899d8206ca643c67104ed320e1af8dd499030fdc234841a98ff0e2c2874c7d8a6201e41db4c778e5a31d63388270972f2e5c2cd4c73832e148c26140d380da034c05e4c6f98ba2d02636c0130006177a61ec2c71879319e0168055066e1aac2f54ba18a462e8262ec36306d2374262bc5e90d660d1a62ac52f0b891a2e12d868a98a7093c1764445861e1112628ca91189b2da41384c4787fe11ea621c6ab066930fe0e18b38957f0b3455f4c3d88c2045409b4c3988c2171261bc1c7038a33f261ac52f09a130a625384f2984f071c6c44c1f9d5e035a2e8c5d10365306e187835d068d30560b481b2981f1ab43614c07813e0422226c44d0231300e1638e4a86431004190856e97f3113c73e4bf3829a03425f8c045099d2fbe16681391e0611c2570c2c315c12fb616185c497d70fdc5f4c5910add2f962e58e7497c7155413a4bdf8b2210aa36dc5490a961b6a5eecbdd0df212fc2a385550b2e3a5c13a4bdd8cea1ccc13a85538a96165a205c553081613025edc7130a852f5e020807a97ab08dc2874bd387160ed25d4c4a717512f4625481dd0a210e8639286cb07412f3e166853100f208925e6c523031a090c1044b5b8aee2d6a5e2cb1d1a7a0d7c69f47158dfe1c525dfc1af1a912ec6253835309e52eae0c185770e3e3a341384ba989f213225d0c18d09852e761f1849e97371b6420743b388da0eca5ccc51f0dbd2e5e39686711dd52e5613986790e6e16525b4c6f90ce92d9e12d827296cb16347ba4b6384b63bba5b0c46308392d6e339864e969b1cb45a1c6710c9d2cce2c18b278ae23c52590c3f108211b6e20882730cf21b6a58ac7250bc614fa38bc7170e492c3639286f909792c2e253856e960b16ac36f4b038a3a1cfa580c25d1cc92bfe01380551e5e1c6257ec5890b492bd62f187248daf1b5c38f4af394ee103a402c5a90dbd1ff638186df0a9a12fa2e4c5890b9216920bfc80f100a0cb43fe417d82fa05fc2b74af18122024c6814aef88fe11d2573c20d00f52b9617e825695b7375c1b48dee95b30bac34e869f0ce21cbc71c4a918a362af2518c4c313cb39042cb49e1849239424e5c5411393178c399499f8a2e14a41c7499b887e195637185f2856f110c1c1427b83e201ac78c8f2a821f05b40eb410d84f203c42b6856701d610ac08682f1056e01a4087827a8c1f3cbc035427b82c211ea087c60f058e0b8a086c27905e215b42b380eb047a10b411a856b04f604340a380a11dea186475f810f0882195428b410f9cee043a33ec0371d75195673e83418a52144215ac02d00522e1213dc10d05e215b42b380eb085610b407880f504723b2415a8279056e0d04117827a8c1f118409d434184d209ac15a82a9056e08bc33e8655004a266c1a08ae716022c2c57f8b0515fa02740b6840d03de3cac329861101791356206843a868302441a08bed013a13521a0c1c7133e0d043078c90933f2fbc5188bea8c1f02440e380530bd63aa404e83410c1d266e6478b031906327c64d8c7f02da0dac0e28b0d00b1183e05e840d192d13560148c8d190e0c961b5840d0c1e015213dcb9f17422dd456d89cb139209ec5ce42b7856e0b8a086c0eb01e2043419284d5045e2e6226ac0eb01ea09e411c822f18922bdc6308029025a135408e8c37013e31641b5840d00b2183e30780bc8cfb010c2b0856d0ace398c171826b0ca913562b385610ada07146318c411cc6010c0d08c4d04350c961178be0821b09e417880eb047a03c407a8259059e08e411a810d17ba2f7c5728be9038e024417182b717b6135402983250bd513560168be2864b01940b6804d13c2279402985e91d8217742c284d5050619f439080a30ba60c4c5f1410d84f20bc417180eb046a08e411e80f505520adc086807f01222bd45778af3013e05b4548410d84d2)))) (q (q (q (ReplayFast.packedGroup 6 0x313662684be896316342b784b11b313f0e08a82bc9cff0b1c08a8e7e9f8301d46bc4fbf8dfe2a42758c1971d613eb60cb8fac9f7b2da43b14fbb89f61c32758ceb110653ee619789629f6f093c2a04fb5831220627d9c2491c6e3ec67d482e88e2b1c542a14faf81ce03ac09b4fad84b63142424c3dd151d1fbe424818d0fdd3eae23d842a9f53178c3504fa7848a15027d2c4010add3e8e75486b49f43092438b4f9f8312204a2d3c58b0b4d3e6629684c890970f742a147f1849215023e3c7f11096093c3e347f1849209143f845a78546169a7cbc5830b2d1226244859a9f2b1ccc38384da9b0308ec6c04ae184b639922e7c5cf0d520cda266c4a7099903f608d80fc8ca3105c462429785420a5a16ec0df0ca10a5e570823305ba0a5a585c54915e519de2bd8b0a8c8b19dc33c82710aa2152c3224f938aa209c27c6c969065625627c4c5030991154e2a98270973f11b4296890180ea0eda461c8c312ea10e44a94203848a080a466c901086623aa461c435086e2562456c58111ad22ae45588ad119a10cc46148ab91562e7c21c88a8915722ac21b88bc91e323c421b88e89f0f3d8415d4f778b0616044834d598042006c2558d589eeb0f7429f4ba58ae22e927b3c2bd1ec309a413580229ccb15dc73246778e6e19da7aac0bd1d5605627a9c0b514ed3d3627b85a6852f164414b4ed581963b527a5c18904e13d262968ba89e8b15ec2968c029e8704042244f4183123a02761c5a91d8531d636f869d05d92e56299854094ef29dc2a28551172931ce721872d0aaa31d2518c1970a3e28c46398c4d8a9631326f5cdeb0b353cfe16785e09e7b065c0c887c69e73163c259856e9e67065c0c887cc9e5b08cc15d4f1f8ad2159478f4a778ae229da793cd43038e2d1278fc1bd09e93c762b886449e3715ac15d4f198912165278bc2630e4d3c5622e8a9e97a7062440b4a7794ee1c7c2a58bd29e23062440a4f0b816a106a784c26305c20aea546c57715193c161218e509e0715e4131858b0add3bc62bb86de9dc3065c40745e18bc2165a744c2411d112e6e29186de8e132e6c38447c1832e06443e04ed7863e109a76ac15f02793b4633c8eba9d9314841988af29d870fc45794ebd866229d275dc54b04e13ade35a8c1a9d6b10d447e480f8312203a758c1910f9d1a9e0a986a69d5f128c2c08e429d2b0b3c74a4ea783221f1274bcb6904ed2c2e2c88b0a95e715d45794c7798ee166273ac2c7022a39d2744c15305d93a0e2c085969d03096c138449788c20b1c24b4cc5998a16ba73bc19704ed39d622a855f0b892a3654685ae9cb70b0c13182dd05791b6e120822088231b6c2084e4b830609c253bc5770c89104e53b84129c8f399c25f4c7784b631da722c4a70b1a15ba720c5710ae6234a647cc8f09a10ace08082b28e8310d43a0859a9c73096c13a4e2d8af2171c2e24e2b81be10ba3a0c46d0e5a1cd436a86fd0e8138962c684f4960316ac2bb8b009c33391c31444118b2a1cb433886d50821383663b859a9c0f1cb42cd4e058dbe1c7c3968e8d1936165a701c4a30a362c3217fc4f705fd37fe2c484269bdb3a3413b4285835e0a126f5cc870e59374e011826b1aff100c2b74d5d94ea1cb2673c5691eed33461768f170b2d31f600d81a697df161c7884beb85663a0c3274bdd833e133a5e9ce8d04e5175e02585d692b710cc21a895a97a3093c5474a1f86de13d427f4a1d943a11fc2428a1e882310442ab8272974b3c4c2cd4acd8b06224a50eca1d09062b325cfc433086a22b250cc08f14312bbe2338bee868702241a14a618112357213dc08b04f5282628d8bdc9403023c0ac49d9877a2bba3b1c51b1bd91d262958d7e8e7b027c671403180623342398c45f17a51c9e2be8bea82ef02340bb41078142041a1fac08d07e91c66013873088af118422b417982f2374a388c02f19cd1bae2368c7c8dcb14ac5e846cf88c21c42365c04b0e4d196e04387188c57149c4ec45c98b8e2bf2152c2a50b91174626c85d088af045422b4497822a11542b682c087df018c03282b2873f0f74243439d8efa37fc28c806700c201942958527073a16a431587610f56125c0cb8331040e0fbc1cf462b873a28042d58a08892f149c295851900c201943b087ab0f3e065c37586ca87df1994367439d8efa15dc28c87490a3216cc2df877d1bfe125c32d806100ce18ac1f7839d079a059424f46cb80ce018428c8dff073a0f3431583ef0b7e16cc0318065093e1074094811b174a14245cf465b8a561e442378dff0aee1464031806700c2196c53087631c061c9439e86cb0dca18ac1cf844707de0cc43b08deb0ebd380e29385190b5216ac5008761022a380a32dc46f0aee146403180670cb6199433086e50b5e38242238a010f5a282608a878e9403018c03380651412142450044978efa37fc2df85b30a32019c0308e051c0e125c1ce4e058a4e14ac6ff851907de18ac36786651c09382e2d487ac892f0f3424b4e078d9e19947034e098aee16ac3924e078a3214ac2938e0580c201943b487a10f71380e03080650f161e843ad47af82ca126a3d0c197040d1d8e29585270ecd0fbe6ff85bf0a32019c03080650a56149c3b187af032e081c32f865b0cc63a3437286cd073e0cc43d083ef08361ea605a827687df018c03383ef07f211243d44dff9bfe) (ReplayFast.packedGroup 6 0x4220f3c53903ce1442815c27d01ad40a62f786e108750ac6013805484c3098415845ff8d6217fa813c52f0991403e166852b0fd119fe04b867e8997129c27b84ca8c470d84311448787960efc2434c738a4e403a2fec38b0bf931366398547189931ce6398596a04b171c386502388e6042475f86f288a70e342295021874a0faa714c3c3077a0f2c7144cf1825a33c280fc53104ad18160248604a03b05ec0e0414f829e344280dc3c7183540661dd8c1aa02f0f0418a8346a02b027c09f8108868b0dac1ca8344940312040a28a00864b00a41925013861e0d74808c40d0669403e2548510a01b024402b500b83223142804c4af0d05401e08a856d057940161e481690d25400e12e82b09e33054c21a8f18939327242cb4b41963a13645a0428184c20b441404669858a19a2800c68303c63c6a341c52b0d053ffe14f856d08593ff62578e2489bf01e426f4fc588ca3f127e7c4611f9d1d2616287488063022c01847318a521cc2111c08904451c1622d8704915b118445649478a5e251a720c5771c81324e2c585c705461692390c5730e410ec60258c9281a700bc06943af876216fc1d74ffb881a0ce2349c4d90d2635ea7fcc369005a01527fbc6430bde3fd6029800303653fce01f869a973715cc5cd44138aea104a3fec5730ff91bd637a85969fe3144411984f49dcb21bc7724fef8ada0a62473c5650ace02ca279c58f09e5233647388cc928f12b40ce84ca91d723ac4a34f67804604447b34fa58b223e9279fcf3f05b91c1623c87049aef343c5e581f51aed3fb60f782e89aff16346bf40478192011a7f5c86f17d122b608988ac97d30ffc5f44deb816a37aa7f4c22b046214427f3c24303a105de01981768c3b007430e4fe58956133a478c31f071d028e25480a291cf23c421c88e69fc72d1c6c781c71a893f8608e811f01fd36ae14f82a691d724ac168890891d32cd46d1835f1b55239e47388e9086a23aa7efc52510153f6e2c7886f0add16762ce87d29fb300a402a4c378fce1fb416887f8962706245f5491392262c4c61b8cee9fa706240e5428b851610b2772c5911afd21e642b843510a921be1328fd290b3216443c843310dd09d61ff827492273b9448940a3814614427e9c26700450f661ec848a9e1f351468681c5168d3b960e481c316393a6e1538df696932d246c881c71a9135ae2c8840304ce15ba5eec1190275230e4618bdc99ab037c4db842f08020d5a64cc5911d3523de48f864f11890ece03c83b2852b037c14a48cd919a23da5eec96112fa10cc4c74b439b9a363c1738cd4922734ac61b8b2a8fd3119c71647d18a3a244a2cec64f0fd102a605380a90add137e23683d286472dc438c8bd884eb1184229421b88020c8a051c52b095213242958275014614ac166857b04360bfc26f84e10b9a1714230847b050a15ec29582cd0b9a171423684a90a2a11841c7801f033a0c7c2b7826d01be10c210dc19f033a028c254852b0a2a14cc166857b046208ec11e821b08c20e342e280230b9a101c27e859d1b1615bc056842c84370b342958225179e12a428a8285071e11ec00f831f043612a42958515179e39f452e444784ba10d4706421b823206742bd826d0ade15fc2c48bcf0306173410d846b0fa2111c2cb872d0ce2193c74088dc8fa30a9c3e888a7049e1f82456c40708a9097e21b88c4814714ac254851504ea3f4c051819f033a097c4564aa7990e1c4a502c51d151d22b61c78e7d063e19be2c880df0859135e456859684eb0b34118822081470a1429582cd08ce38b4254851503da06740cf84c90146097e1c6825f080e008a12fc38d08ce008c0898a0481470a9c0c182e30a6612a42bd8e7d071e007c18f826d0ade15fc26f8dc90462140c1ac8aa702322d0c6c38a691b1235ac5328d2b1b0a32643e8816d03aa3c3c329825f013e028c35b827518da19bc26b85da8fa335ac6958d8519320aac44c87d1110f06bc4434b4388ce058409b80b5168616a45ee82770cf21cdc2cb8fde97bb3f6c45c851d164d2d0e4c285970e5a248c5a188c8850b0b34254852b03c614447ec8284888f26142d48fde850b0a14254852b03c6144428a8fd7071e0c7c73e84470ace3b92142c4a90a56078c28885151fae0e3c18f828517ba14cc16684671c5a26142d484151fbf25f44b78947104215d428e824f0e2d3f6e452824f0fbd3f5e254852b03c614447e9c231179d0a16254852b03c6144411881e3095214ac2888bdd0a2a13247ed82cd1fa6133c2c982a707020a141124447859a3f5a142c285047a0afc080811d023e14e47bb85970e5a1b9c07f8edd07a211bc2234fdd9dfe18b2142c5391eee08f42cb82bb057e1cac12c811d023e19ec07c80cf11f6204c14289829fb7078c16682631faf08f415d4fd397ba12a429581e30a22164c166857b0b9a1c047eb82cd024e08c41124bdd895214ac0f185111fb62f742bd8fd503c612a429585151fa6159c2b682cd1cfa0b7c15f8c8d084d2f760f184a90a5614547e98bdd07123d827edc2cd1fb304547ebc23d057d3f56295846717c93f4e16682df057528c60cb8a31081a28227e8c58d09e132be65782709f9f045422c427b806609ea753c1971d4d3f3623c86ce9f97119c2e38161093d3f1e2c38fc69f93054c63a4fc78b8e13ec2d14fc58b8e2e726ccc4351189)) (q (ReplayFast.packedGroup 6 0x2ac2069c3631571030605a855b0abe030437180d301f62a64178c3730859034e06080d311960bc24bbc52118990bc617886e3018215ec2ad85790abe41e421647d98126024453c42f181a603d43ec80c10af226fc4ff8a810052027404882f08dc7034c41580f5139a26fc01480d3018215e4371882b0fb227fc04e83ed1592024c178c0550bd2064c83580d5154609e417882a69197156c2b08579045e0bf41168daa8fb31b8c0698359105603d43ec89bf06da0fb456448bd813a03520b7c16902de09c20dac169038a06d2415c57b0af2141454c47c5884a0de2060c0d301d603a44d58a990f8a1f644158a9301260304543482b81a603ac0748a9913561f643e286e30af615742ad8579150e03040488a67046208b450f83ec8183034c07580e9135600a419280550022027c2f585ef14061aac75486e11fc20cd419c80c1087a274c290905d0e311f662bd857919391f1606980eb081a2a1a371c16101a50bbe2c18b62850708cc11d851081a702d42dd85b10af2034c07f80f7050610343e282ef0936037c1538425142a16ec2d8849f06b222f411686e3046228844df8ab914aa2b540478ece85df02d406980f701be0a0c17787c50fb215e40c180b501a603fc2de85b10b720a9c12a8ecb060d1f662bd85790fb210d446987df031a20c23ecc57b0fb2232c0c6882a8f8b0a0c20680b501a603dc2bd80df0f8a25da50ac9cd156122f62d885bd117a0c1a3e2c0b501a603fc1418a15081a15e415380b50b7616f409e80730f8928562bc80b501a603fc15382e50506103407b85bb0b7a26bc014813d00e62852177c283081a02d406980f701fe16ec2de85790172389415382e5027a411468c82ef143601cc3e28a15884a15ec5168aaf142a26bc10a81a7028a29ac0b88ea3038e29223e2c57b0b7a16c45168a15135e2a9410a81a7011e0c1c535817106ca08f452487c51565286e2bd8977834628b2177c0f70b7a15e407f82a70b620bbc183825512ee08b41188ee092ef10944bb42ef830615e4153855b0b7a16e42af82ef1efa109c76589778af63c4421a8a1b20da25da788cf3d1e2221da7bec425047208f4770ca1514922acc4d78aa5011e0d94767c1c50ba134660558579054e16ec2d8849b1a3211e416f81189c4b02d406980df01ed34662d885bd0af20a9c18380dd0b76158424d847904560aec08c8fae9457155413848bd8b6216ec24f8359047a1b8c11c8a21137e2ae452a8ad51502023c3e2c1c70ba10a0e05a80d301ee0a0c06f857d11f10a0e2be88c5050615e42be897c8507096c05a80d301ee09e42bc80ff054e033c2de85b10b06165c396872b0ce219ec14182cf060e3a0412a8a2b0af615f445e87c499c715ec2bc84fe945715ec2be8ee0941b0dbc28249f7860e0a9a4b9d02900a9203604780548dc715ec2ae85bd0b6215e427f86e3060e08b41188e248dc715ec2ae855b0af208f411c8a1e81a7034c2068ab101a610342ad855f139a0dcc7678a8681a715ec2ad85790abe034c5098a2101da10b41b9850481a725cc371880d090a034c0768a9915260dd44e640d3901a12142ad855f085a27dc77e89cd13ba2b244ff808907ce02741c880d293ef0dcc1b88ac8939b15ec2bc85048dc728347be8a39145603b44fb809d1a3218643108ea90dc63dfc77e8ce313993dfe1ac83750876121451a4f7d8ab6157c7b983591efa2a6407689ff1a321884371843b090a3dfc5644f7d9ee600fc76e8f6f06b23df40768a8715262a2c24283bb0876306c83dc6b30db93df62ad855f085928362ad855f1426288450680ed007e3df24b9c5bb0b6211f424f897320f6288476e8a0ca0f741ec7b98efd00be28ac4e6802501da02247aa89f692e716ec2d8849f08fa15ec2bc803512e641ec77e85051532277407680891eaa27fa83dc35906ea10ec54c86dd01da064c68c89fe92e715ec2bc8a2106ea141245ec19110d920362bd857d12e620340c888bca0f30d4c27f5077832241d628d84c30e1619e47c98e6aa0e7146c6264ac7874a0fa2530c52320b91c462fb8710943b05145304a1b943a2b1c50d50718dc618d2837c6b30d512b1e2408485158d41b61b78ab0a0d70534688506981263fe2833c5830de925de2bc857d115615ec42c819712b725dc4ad898892af10dc833494f92ae256c4a75067887225ca1d0c5210741404e01b9012a0cb163c14f50639fa238941a98504a0c312bc28846fb8df63f4a36dc2d11c6a0ba40e986daa0bf0b442d58e5083f315f416681f8a0bb065c6264a7594ea26d282dc1df1cf141660c88c4ca0af16a438f505587b6150a772cee500451c5638a84c299eb0e2c22b4b2587fe23c258cccf5164a2c6267accf5038e07146834cf599ea072469c5053849e1f12666c093011e3332828c02100320b1c7c3504f82e21792826c3f70cdd3d5604e81411ea9412e2df85c30449303e1888385181e0cda824c03b00f5411e15180df01f5134629684d097af0e945eb50458b7a16ec09b45d187921742821c08700ad41062c281af0501179e71a82d10bcd40fe6878d910386352281ec5750dbd40ee00d805ea0730d74187816d07921a4a81bc81b0fbe065c3e650358312063446949c99392150a14ec191031a208a0aec0890e220a740ae5033838e3fda149c29302f540c6013806aa05f398c2f2502d8142) (ReplayFast.packedGroup 6 0x2b5c0ad84d3000603745b9801f138a40cc5bd827d170606a403f814716ea02bc0588235045e2df45bf816d038e06cc76085e900b60d647368b90835303745b9800320662dec13e8b8317e62b5c3a2815b09a608bc11a8b7f16fa42ec0e381a8a06743040ad4bf382b60d4c00b805e8e8b2fcc3a28b8297e7056c00180dd16e609f45bd84eb04663ab23a2c15b046a08f475641b181ba2dcc1178b83045a09f45bd415b803e0d5c0ad8eb31715056e06e8b7302b60534847415b81ba056c56b90b916e6026c77a8e6f0bde42fa0adc01f06ae0dcc5c84003802e000c0ad805f15ad056e0ad8b7f2176007c001835709a62fcc73790332185056e00f800306ae1d14118822b1d59000e5f98e6f0bde056c56b800316f608b45bf8eb3171642ec85f400382b62b5c5f98e6f0bde187c7528359000606c45bf80810e89056e5f98621213e0dc45bb8b8b171a056c5bf8745214b08c485241b197220dbc85f8b8a8007071c6bd800303612fce06e8b73013603523a2c0dd16e6012c04d801f045a08bc1158b7b17062df40a680650e8a3b9c85c8b8b17e63ace1b78b9097e70d5c2698bf31d6636c2853c2790381424e27484ed0add423e5c18f39845e429c5bf4f1f84ca3c7c79c5083877e3b9a815c04d16fa01942f4860117023fe65c1814d16e6050c8414d7b838e4032501cb85170e0c3c1dd804f06b242e41188b931af62ddc116822b045e2dec5be8b8309b2050c50190ae9dc708b45bd4d7b970e0eec5c290b9213e2b5c1168b7b09b211120adc6bd170a056c80c8b8682b72e44845848502a642e41b98ad7170a3fe42f78633212608f4847815a855b427c5bb83750f862e3c0a2823117260f2c02f8b851dba2de4269822d16f605a46bd8b871ca642cc23e81b3055a190a6bdd09f16ee1f0c5c7814520563b8c6bd509b8386426c5bc4ae5861e0f241ae84d306921af42f9802d101a2ddc8638b7b15ca42645bf50c7805a0c3c1e4835d09a60d2435e85f3045a2dfc81cc09100a92b96269909f15ae2dec81c81c517022de41178ae504162e0c5be816d01d62dcc5c2827d03723b8e7719002a0732dec1158b7d20722e12802c23316f51f0e5c68b911b522e1c84f8b771dba2de43e18b7f170a08b4117830f06ba08c45bd8b831726050c802902ba0fe40ac5b947c39dba36a45c38b85061e0d745c0909f16ee02541208b7901da2dcc0a090c507922e4c11d823716f62df410f81c30f8543161d883468f8707bc3e1503b80363dba6d4d03b06ae36a4861cb7b2183139c5c84da9a13e2ddc8608b8b218636a4859805e9b530d5c269842516e605046d48b83217206a411a8b7ca18743045c583bf1726362c5c84da984fa36a40db50c1a13e2ddc2128b7302820d5c2698001172608f45c1827d01ae08dc30f8b7d216b3a946d84001a13e2ddc5b98141216a000285fcff9170942e60498097217142f61ad8084a177025404890b996ee427c56b50b78c421af41a645d78bae01941198b7c933f112c4cf508186220e126a6cd4d01ad18f61b8903b1ca9036632386bd18d9002e0a6804b04fa002c77380d91df6003c0dc400b8012002c31e4ead97260efc1e483cb17162e1c5c7835506a612bc4cf847907d91aee10f81ef03921f0a349c16b038a06ca343cead00ad000634986bb170e000485b84d31caa42045c840018c7e190c76c86371cde035c77a827d000202845c18f73046a2de45be822f0d0e2dfa85bcc151ee62de235dc4d90d763bce8018b848d771ae435d8e6f1d4a3bd400781b28d270d641b88b87170a0c3c1e490030d261ae40078ef2a16b2dcc0a0902b06ea2e42815cb8500be3dcc8598b79170e070c8018b7f0d7208bc737902b170542ce01f8b7903862dfc83f8b73170203d45bb814102d2006c11783571706134c13e8da9037142c61b984e706ad42be0328ee6a15b3ab40db50ab83623ab402d50a9829a2e041488b72a14f14ec84350a5877e2e4a851c53b17150bf617e8b80a143024c02b509f81ea2e0284ec3c9069906a603281a8a1373b745c850998386071c5c88b7915ae14ec76e8b8aa12f02640e383630ba142565b98425171d424e5bb8143212308f45c14f5d9eba2dca6bcc2c71af142168428b80a11f0b9c5c1508d8d6e0d32842d0852105422e29d8b92a10b05140a18b8f1706421411c8b7aa1130aa47955085884a2e1c0768ad7210a421e11e8b92a10b0f2426c9085088a2e12842c08f210703ac5bb50818036125283fc0ed1701400e26c830f07920d3a343c16b03de06647958687200532b683f8cad16a941fe1ad835f16d524f6291852110cd24de49e8435126d41f60c488d49253251449482d1120d41e6482894305a2249a0bdc41f084605ea82ec59912094116442902990f610d44384157811e055a14cc86f05313f8623683ac9f5f3ebc612839517153ebe1cc839317113dfe0728ee19dc22a527bcc57b1ef13df600d83569e7b050406b4aff810e2bfa770c0c113d53b3e0608ace9cf326f4727c0c1133138962bc82a7153136ae58383b11a3300441a34c9d83061d225b1c8f9123e0b4449c47d38fa61f043f942078a4a081a557c5ab1221287e1ee848a943714c472749e18a3e278250ac6711d01280e35b834893a7008400f826c822f007c0f1826b026a39e408b838e81a726fc0698ac8919708f428846e386d2))) (q (q (ReplayFast.packedGroup 6 0x5f45c481a91ec60e12001c17d171200145c382f9063a0bf411a8b7d01a22dec0b681a9001a000456b81c70006177431f8ed90d82076c15483e907220e1c220810501610c7600680d116f642ec0be8b8900ce000456b80490352071c5c2802d1da50bf65c1814d02a2425217cc0051d662e1a0bec005170e0c740028b8709a60d4c0688005170e003412082f9047e2e0c18c81a916f642ec00189c51ce6002c5b9842102fa008c01282f9170600145c381a9001a42ec0688b7b00162dcc2128b8f02a2000456b81c700921d5476942f9800a2e1c0008ad7001a03445bd81c7046a2df45c8836f153a134c2ee8b851d8200b42f48b071af506a60028b8703522e2c17c82fd17260f145c4831d9d662a720d4c00d01a22dec85d800115ae071c0d489c717060efc84342fd85f200340688b7b2176000456b81c70352271c5c182351d590be600680d116f642ec0008ad7038e06a44e39090835300145c38425171e0ef41e581a9171500160008ad70e8a00145c5800d01a22dec0008ad7038e42ec2e881a983622e4a002c00d01a22dec0008ad7212e2e4c0d480d116f6000456b800d212e2e4c84880d116f601941dd800115ae0d8c00681c72176012400281f3829a1252068c00d04762e4c851823316fa08ec5c9800d2176000456b80d106b2056c5bc82f917222e041b78b87171a2e1457281f285f30d6411d8b932176000456b8b9106de2e1c5c283c9061e00b462b805682b700ac0e480570bd23bfc57c40d1972208cc11d80d1170e139c1ab8a9d063a145a068c00115ae2e141af80d104662df4006824102b6372435d8b7882b7000456b8b8506be00b4068823b17260f241198b7d00ca08e45c1800d02b607245bc81f31701056e85d800115ae42a430240d184762e4c1e4800d2176000456b84d3170a00b4187835f0bbe000456b8b8515ca2e32006cb7f1dc6056c5c58b7f214a2dfc068800d16fa056c5c590b900022b5c02482f900ca3b9c77d8db10c161a6417e822f170609f45b98425171a27645c742f997020f4c5bf415b96fe2e4417e822d16f60be41158b7d02da0dbc1f6815b1e1a034412b901f03da0e8c31f8ed903ad0e8e12b800115ae1a4c6d88b7904f2084c5c08e2d054d0be65c882fd06de06c45c9815b1e1a0e4406882f907462e245c283c506220e1436286f70a6d0ec61f4815b07da14c45f242fd9dc62e1c0008ad7170a0d7c5c383b1170a0c3c0d88b93079203440008ad700920d2435b822f0bae2e0c5bb822b011e0bf22ebcb87076206c45c983c901a208bc5c08b8301d62e145b9830f04fa05346a64495a10a2dca1e9c22f1ff10ec65c38b8b0776000456b836321720344024822b16fa2e041178ff9211a42ba17cc9c505f22e02068c22d16f6134c5c880d104622e4c26c8b8707622a7424a8b8b1e1a095c0ad83d2892b2e441188b93045a2dec26c8b8709a60ec454e8b8900022b5c5c283cd078a00b41b48faf181e12e428043b186b22e441188b9306de2e14115800115ae00b45c590b9045a2dec1df822f20560152068c22d16f6134c5c8800115ae08c45c9822f045613645c38b85005a03442808a9d026903465c8800115ae0d641b78b8b21720efc815880d01a10d860e28169005642840cd863b0be10d3e0da802b0d0d00060008b90855b3df402f400d84562dfa000c2ad172600045c383732076362a000d07f16e600045c5909f16ee42e45c683bb02820d841a7800d1b550ab61568b7f0002428a1a7c36116e90ab61188b93170a427c5bb800117160ab402f801b171a12141b3834f170e36a485883d10ffd0d3e0008b8b171a0d9c1df90b9213e2ddc83f8b730282239a156c00117160dcc5014001a0fe0dd43e1800116fe0ab42174001869e06c45c9907f06ea017c00d90b100010d3e85d81b117260dd483f8b73213e2ddc3e18b8f079605045c3849500320ec45c29003061e2dec1a784d3214e175a156c375055a3df47b747ff8ffe42cc5bd4b758282431258ac3bb06b63e02583c36b1719271e5b9814d1eb907ce1e48b8d21760d940f98b7d00ca271c5bd90990ba1271e5c68365047237245c1829116e605346d541f3a17607cc119909916f500060008b7a93870f241ae88e7861e4312391c4a9099d0bf65be8143215d07ce1b285d1200906c65c68b91170208c45bf872311ce2b5c0d88b7721760f3417e805b0be219b429989c3138e08f411b8b8316fa3d6c0f98b1491cf12541ba801b01da362c3e1842e8e4708ec5bd81c721362b5a0d8d09f15ae06c40e388e683632e3485d82370e462df42f481b111cf08ec5bd4723a13e2b5c02d82fd86d62e120d8cec11abe03ac5b9827d2121056e1f4846507d9034617e8b76816304645ba4003803e03745b98003170e02c45ba80d107920f1c1e083bb17262e3c5c48b8b089e0e3c72b8c8d16ee0f8c11d8231047a2dec5bf8b830f861c8c56b40d182b62dec0018b8701ba2dcc06888e7172613640058b83045e08d45bf8b7d2132177432386bd1de503460ad8b7b00062e1c06e8b73013601fc85d8b7f036208c411580d117262df430f84d92169239e0ad8b7b01ba2dcc04d823d046e2e0c5be814d04fa3da20adc23316fa01941168b7f217603745b98239170605340ad474586be2e120d4c23716f9056e04d8b068163037408088e70006100c216400397e6) (ReplayFast.packedGroup 6 0x1a0a10fc5731c0504ce01e805e820b04cc2758f01045a041411c830302ca394c1444105845a3bf47808fbd046604cc082821f00be00f46c88c191bb229346fb840d20a6211a144cdf31bfa14ec6c8413381e603d477e805f002e08e4144856d04660ffc1e9811902650a2602f801700323c048028289046613a2144c4ed0b8216dc2e185a321260a241368bed054d13a6802823901ea13b478084e90b66424c2d18289045a27da802c5b9046613a627484eb0a21400e2d5851d16b52f6663d8ceb17b215646194ffb873200cc1ad830f162a41bc19b4f5d9eba035a7fcc141029a336a478c44b11e13fbe85b8ef49fa7025c8414fd1858a0aea7dec171047608cc01f8c73034d3ec62c8842d187e3e6e2b68ee487430cc41d04ee59f4a3b927beccaf08310ce620680370671318601b830f1ff530ee62f8c3b090a3182203c4071ef93e060b084670bad3df620280229eeb311c2174f698096013c62d4f678f9a09243fb4f5d879242da7a3c6b91cde3cf279cc03f034d3cc62d48e029e53010c0d34c6f8a5612dc0f08510856b015c63782b49e1b0b140f18e609e1713f439440b3880e02ca780c37309ce0ab272ece5d1fa136ce1b18db29df312d425b8cae969b2d342ca42c385860aea42bc437086a215a779c817031e262a758ceb10fc2063e0c6818e9dc704cc09e846102313b5e5b9886a900f06444034ed383c212dc0c04ec59cea3a0244bc5a90b56225a75ec5730a362c12126c2d1049a4102759c51b12f13ab627b870c9d57093c0e84ea38b0632c2702c5711c09231e21a8b209177231c21a88ba9b3336644674c9189f2324274bcd0d1b1e070c6a24e7583061c8a735c2a701f1390e11e82dc99cf15ac673429b8b220a6a713c357187d385e28d8b7a893314e424c4dab9b5618c270ace7d11e210b214dc42d1fde08e414d429990de0a626d5cedb1f390a662c88ec5053136a61ac80569b17037c5b2442b87fe10aa6aec571160a226a037c08900dd098616882609a9b08f411d829e99f7147428d896a999b159c2164caf818a03340114bbb827e2eea3f8c51f0fe132b62908ebc8fff00b43ff4cab82823d1a0abc14102ad326e1dd90bc83cf12cc0f34c7f81223332158c087056131be013904298ab0b1c7b346458aee1912607c3191dad1c862c087208f43148c3d04b9d88ca2e72603c4611ce92fce0d181a702e6412a5f1cc0719be1cf234dc0450d352eee044815896bb119424f85b307592d460f890308537159414d43a3874632b41b28caa87470e8c5a8836b06ce2d725a8ce1506da2d421d1c3a31c2d2eb66378dde972b0dd43754a779e1629da53ac331086a29d25c9cd5d0b352e4625c84fe971f14747ba430b837a0602182c5cb05960c2c18249cb9396165a348c4370d212e3629887009717147c38f4b898af631521d1c3a31c4d080e28f8202970f18fc2fb8f82964b15e42c48b250add02b6056826c970b2f5428a4b8380ca3c024e9c9d300e12dfe0f5818096ef064474b8762855734941558d3a96eb093c6c846d78aea1b5a5b9cb7316ee2dd44388b7f10b613f44404b7f854a095c3e78b7f10652e062948c02940b0f745024b7f897206445bf81a314512dfe0c8851b0aea1c9438f8e6b0df23a342068be30ec51c8e293872296fb1c4c5ca4b7796ee2dd25bdc191160d2dde5bb8b79849e1f3a5bbc2a510a52dd623e904496e710cc43845ff80660cd42ff806c960f15dc39285af0df219e45834b5f8a46065c3818671160f28ac25f4ae585462bf256bc70d054d28660a0815894070504751480784ba32ba3fdc3c5210105fe3fd817f100d20060a08a1882ff05fc3fd832b10011fee3fd817e93b3172c5f646bf88761b7435f86b30c620d1c041808102b1271e1e38481068e41ec21d49c58d6a17ac1a3808100a9239e168892c864f072419344738786120423947ff86d6280477c880c8f8719fc755867c8e8b027c19242b787860ada37bc139008204da362c045008604ea30dc16d0c36075235dc71f0a9a12f2349c52918fd1a1e11b8d82836312dc0d84673965636341b48d868c7714ac0f182c5044d18e62bb8e50839b165c79481cc8bbf153472145d7859a04da2e8c81303223ef4138453788020d542164517808a00fc07d44959192204c24a8517194a25c228bc5811306160c47d854b0afe151c21b895506a6037c61f85370c9215044c084f91852145c0d58875048a3f4a2a0c51b20b114de38186710ec63d2c4c088750a2f13e48134495902616044c1858311f6152c2a3859b0e5a1c0c33887631e96260443a852f193602d406f816101ee0b342388ba91df911d67d8854087a70b1c15d4105820a2f045d681ef17750ece1f18e58860b172c1658304874732b41b48b5e870f3e6c138431d8a6631ca184c6731e810bf6293830885f3028431c41f58322205a0f9c52b03c614520d8c38b062d06a629883b282fb0254773410b85960c1a082c1051ade07d4683410583f607c467d40d1812e042a058c2c700ea3d9a006c20b04ad000e2418474800300045c180031e722e2a000c1f300022df40018b8b001a08dc845400180062e2c0d4800d01a22dec0008ad7038e42ec02480651dce3bdc5c28005805a0da485040038362000456b800d01a22dec0e390bb170a00b40018f310d85000e17c8005170e000c2698357061a)) (q (ReplayFast.packedGroup 6 0x14744b348f5974a23d45934851848a214238bc5710e2d412e28f851b0f913e860c68cdc908316a42d5884098bb09144e548658a3e147443248778a3621da474c51f1f410d8e474836318b93efe7df871e9dbf15cc76f4bef8a22144c25a838e95e7091c5f780229087146c28f884291eb16042c188f490ef147c43b495b8a3e146c43f49578a520e241f18fe08df32ccc75a44138e4a104c57986f908151a1e25a86871fe90b46492893f05a2240a4a7c94f12ae256a822c51f10e1410e0f48ff497ab0c645c248eb91d610dc5b143178a522f5418b4e478b8e169266ec5731c8d336e27185109993332466e853b19b5410637f8555097d3fd61c483169df716ac49348618a3e147428d88609d0b3ddc2cb407180e210b2710c1c51ac1378625485271709367e2578b719afe3a14011436386d20d8c6cf4b5796e22d5c1b5836716dd2d5e5ab836d1c3d2dc67108e2f06d22dc265cc233047631ca1afccb906bd374612385109a370dac1b28dd08cd70244129866b1dee3bec7fa4c838052009c0004c5d965e0d6c5984bad975a31746418b4486bf0d7c6eb4c5d98ba346a1afcb4706be3782819c64903a135f62c880df1af9408e28f8b26a00f0f8c3754eb59d6a23ca35dc5970e5a1cbc38186baa003177c5934eb987ba14745c78a1f073e150c24381451d713fc621b87048acf2c8405a85669fbf3bf458e4d8585a23c1a607c1911d012ec627c8bb0914706bc4514b5b838e36123e0c7c10fa60634412483994c220e25a8c0971ea90d16043834489db10d42764b05810e2d422efc5450bbd000e1de80028c47025c31144bd8a3612f2225c2c5089512ae2558f98933f15dc58246bb8ae61aea1a2c033068921e60a59022864f00ac19345df8b5a177a239c14508e503460a280d080070514001431f863e267a1a7c1c5069d188e1dd862290b316ac5ad40a38a56028a42bc85710b121ae2c48c0e90af21e442b843910d5086e1aa821a9c47386c6d2853b1c453c862d985b704413606072842e97630d4c2538d811761236e3278e8111b523fe4bd8435131923d647f843511e9389e481843511f12ec62c68bb081bb0374713440f8a9e103a76ac2cd17113a2e1198f2098533b5461448638086011409e40db8a3e147443140b381b6030c0594c9788ce172c74545bf8b6616fa4dbc0df192e26da7e4c40301c210b27e1c86f19313ef67ef87ce9ebf15ec2548d6a9e5b16ac48f4e278956389a353c0b50d4d3b567de837c8d4f1a9c65044698a421b7a20ec2631e5a0b7220ac2cb1da90fee234841508d20fec657841c9ea7088479482248b7f16fc24f4f43819221ba353c6a718793c6e0708fb09e33147482b430585420c12059c113016513ce0df84f29e070d4c8264e89858a4002742c401096135f623c842a97e3119424f4bef871a143a557c2cd153f01e4236813895132574457851b20b2200a085c5cb02c6042a182c1630609159e236856691cf119c0b081371d4203e246fca8911ce237a485c02b1001239e54488e712152a2648882d111d929de2b98b0c93af02d455f8e8914e9089e1668226936b060c55e46838e3e3a347408b67030602d453a8abf04823f222a4c2470d0513b619884ed0a8e15243848d7c8e0b32b44da46cf886a19122b3c2cd00f2137c09d83811e8511762578ff088af103473242278a6201e411344538b022c9a144c2c50511112e0f18f1b03e510a628682c088372fc420d431b8b52255478a831b0b52255455786cf085211744ac831b12960f941ee84570e0a12a429385a912aa2abc16384631f86112c264856709ee114a382c46f12b215144b088c31d0910a622e8429155e0c6c2d489550d9f0e2c231c2c7200e3f3a22ec5a912aa11e422b43f988ba0ae42fe431b8b52255478a8457063616a44aa8aaf07f2117c1c58f5308b90fe623184a9063625641fc85a912aa252c1f283dd07fe162411c8453047a2fba231c31b0b522554557842908be0e2c22e82b91f1d1176294838b1ebd115e55785a90d9e2552229c80312be15e45578f03203a23b40d78a50885325744a9895912960f94229431b8b52255423c831a87f316a44aa83f90852115c2d4847912a9115e1fc85a912aa0c6c214cf1511850c6e2d4895508b60c6c54f8952863716a44aa8aaf07fe281c382831b12960ae41c68429047a0fa463983d112ba03ac1988a8887f325842318959115e115c23789d712a616a44aa845d07f225842d68a7693af16a44aa8aaf0a8a104405a8f191879115e23189590b52255422b895307f2275c4a583e507ba2b1222bc8af08c625842d48955155e104405a8457187a0bdc2e64f5385723e42231c9610b5225542d688af2066254c1fc8f5308c540ce2d48955155e104405a81611879301e1638c38892f1c4c3f8445387ba40ca203c40708a6008a22bc457180e142424b4475849e11d281dc45f1aad3ea667b8fa90fe10c760e9831ca0670cc455550318a561712815c52d1cb139262d48e489bf337846a284d91bf133362b68ccca03f070c4d350058a5614427f6c5a9164d32861638ca09f2b3b042f48d7a9d4711041c74e0385a23fb471a4dfd8e0619c4515876297db096c7514a75859a01e4298822893ef0b3429787e893df01fc02a44ed8a4229d2274c4a31f2912f625184bc87a707ac160428983c627bc15f856b047a) (ReplayFast.packedGroup 6 0x14a423685930972103c22582cd00f21d040d483e30a0a38942478abf0272218c05282471fd20a720d4c74103520e2c294884100f20b3423681611bba069c09c8c6f02ea046411e86688897105c207844b07c61fbc24c444b8d0e103c0b08bf10b6e0b0c2fe846d0972068c225813718aa3d8401182390d9d21062368900889721042cb844b0e591fbe25c8b70893302c43f7859309720a9c24c8df68fdf105c058840f0b2612e43f783e30a0a3a6a3f7c40f0a52164c25c87ef0712255c72f8a890a0a21ce77e8b568fdf02c4207816117e216dc16185fd04ae11b42c984b9054e068c6fb8d0d0b3613fc39684af0daa1fbc09b88728fdf058417188e71b9a2d0c05a8b6316421fba439cc55047a348a434c111058117f6294838b170a15a412381130bf91d060ee8226881f105c20780790e6221a455e840f0a361d02434c40f0b2602c415384b909322a642e68a1a893301e40f683910a0a0d645ca8bc915fe2d1a207c40f082e14a428d8abd10d212644f2440f8a36103c4208b7f19e9103e28d840e8e8301e42948b271cce060c31d854f0b5616a403c82cd12361d044904869964e16a44348a61117521a6434843510e533d678e85ab11362984422440f8b361cb4821840e880f11844568406826f044406181368163105c0af80b0957b160c713450d98fa1a6a0b1c2551e1902c60b180b109722afc12a829d979e29d40b985e4831f10d4408410b831e37a2058c29d02c6042c16f80b08217058c085829d19ea146c28689e589723ddc4f28abc99eb058c14e850d19e9348e6c1834103d6008a67ac4b90b2613fc0b1829d19ea08ec11884b903463ae46918d690386370275cc4b91bd1143629c8cf4858703247e0429d8972146c14e8de8816312dc25a856b0a5211b416180b10a1a0ed2726c38b1f9d33d60f4834096ff11b41c58cf5022a3e425b8ca89086e2b364628a6110e1042e0b185cb0a5239345668fe902152b3611a823d0681058e0b18ecb018d058e20b80c70306146c56685970e5a1c0c2618eaf0972426c5b88b7f0a560b2c233816310c6079c0d34c7d804231f25bfc41716fd297e39a86fd0e66178c39686c914be3ae262ad07318a9426e0d180c69c4f199c7134fa18a463e8284cc2c503c61d2431d880700ee08bc7c3444b8a36112a839c1eb1f0d21062c188411599410e5308b9b0b522322804c52909330e2c24c484194c220ea225c5730dbe1ff444b819710810fe61c581f3089615a41fc4f598ae63d627fac53920113d9e1978f669e6316a44094ecb830641ca74ac1af11a138261318e0889b714d426d484b909622e2704c6691d2a1d22702c2cf048217826d9cdb30a42416435d8331102136ce29090990d7530a629083310d752c362208e7c8d7715c435d85470a8a2c325bfc8cf118a13b445c48b38a3622ca581ce050a8a154465848b38a3a22ca367c4b716fd12ce0e386ce861712cc1854a09896a410a18fc569063d201e25a8ff48fc715cc79844f989f230a21d0c5750741037625380dc843f16ac10f46cf877636ca223c51b100d056e048815a87fb1be45d242c984b609743f140c7a1360ff428d884b07fa426c76586cf2002111c164851b0ae228242d59059102e2c0c70486cd0bc6031a504c3fd21363b2c3679001088e1fb40c88a09016a2932223c4472146202c48c819110b1428e851881109da205a223c521101625a448c89630322111a851c52120b1212e82c880a87fb1b3c39183fd131633ec80089270b562ccc5d28b27120a10e421a858112ba25e4781899087fb1c8c84d86cf19f60ff449385ab04ba2e9473280c11fa90ff680086ce818f14ac4258b8f048214cc1148c6f00d201cc4d983fd0702143c20c80c7048d42861c781f29de31484778509f8b0623e284dc72311aa22e476588cf09da194284cc33111893b2e36782551d95400612a87489d9714ac1648ecb02151b3e39186cf2002218453090590f9d399e2ef8e66a0031c8c36787e1031e177c4308e678ae2399c2ef84bf0a8e2c9a5b8c8b506622302367d0010e46218446a881d110206245b888d512f20c14367898aa12f218436f5095848a212a800d0010e4637a2800d001031e1c8c84b85df17361cb484a5097831e177c4308b331075400639188d5120a400444050958b2e2984566495386620cb44a94de98f9e207453087e0957b2af477984351bd12af655e88fe881f15c420786de8f5f172c3d7429f886e0cac14f4fab8a3a219a070c59101c2100c7d5404780e6011a7bec2c7083b0b8420e4b0b9e5a1b7a2cac3f71ef9103e2d48874853f15c414f872d0b2a1514585429f8daa103a0dec1bd053d2dc615080cb02be105482480fe882b11ac20a430b84ca0c2a218cb71004615b41aa8430a1270f6c4b6509181be03e2847c1af12f5423628f851d106d422e28e884aa10f13e426650858a3a147c414507f8a5e08a283dc8af07b622e2837c5ab0fd925664ac83db12d140060c482ee881f103c36f4af389c239f431548eb80e614e457948df91d6237a09ec5c5027a05842e64f67886e35c2774c5210a4620da14ecee90b562c9c2a38583053a3372774c8dd108a160c0c690009bd325ec4bc8de9102120fe28f851d107d37a66f4887090a321447b348778a3e256c43b851b086a21b26afcd5f1dd2043a428c24f10a1414e28f8c5c92cf))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c5d781f11a7a029c6a18129197e047c642813f08fa025c0ac86310c6a1b4c35b862d06ce021466281211cfa0f841c98d40810b34f40538d4301062ebc0948cbf023e321409f800308fa025c0ac86311dee41a458e862f1d7e1104816808483e334f40538d4301062ebc0948cbf023e321409f800308fa025c0ac86350da618b41c88d4506ce0f84090c3bf1a9608f411b8d3b0dda3492053cd3d01062ebc0948cbf023e321409f800308fa029c58e802d011e05643188ef700aa046e1b58d44814f020c5d7811f190a04bc00180a706e2039462583e9014211f452183a5075635042468d4708860f0c43c40a781062ebc09780031486029c1d5848d1b01029e46683e88107020c69e408581ca312a041c083010e02246658b1c810735140538c4b0106348c642800308fa0dac15885ef0c662eec6844083814e312c001847d1486046c0908cbf03e234fc1ae82d907320e546a18d4101ca2c743ff82b11a8e17a42f7848d0d6618cc0ac85070106021216cc0330206348a0f8c11b197e029c6258033000611f40f8839100da17ec3198159028a0d120f8c11b197e00cc001847d03e201b42fa85fb0d4a18cc0ac8083028a351c5fc90811a8107c61cc83951a860b646a040a7800600cc0f886b90bf6029c0bb806d1a7e350c1c883951a8239f422082d9190a051c17c42d997f2046c6a38cbf0ffe33d41f441f1800611f473786331f3a2864642811b197d029e187835d006611f480c901b068e350c6a38083079212446a58cbf068608c40f88d2a8007029c1ac80031a7a0b644808391074a2ebc0198103163a0dc40728d3f1896266c03685f90bea3b6c4a98f9d172e351a4cdc0a700060d64480839105b20e945d78d3d0066040c58e83711a7e35140728c4b0102022460d8cbf0d72046c7378cda82070ac4043810292030fac00148cd86ea35223e2c3c918350d162128d4685b3352416c80e5163a350400180a706b20dbc69f87c51a82029c001836f1a7e0f0469e82d901ca2c74016804900ce0d64094811f197e3214047880d027e3a7a16ccd410006029c6258d4906ea351458e8d3d005a029c1ac8345175e04a408f8cbf190a0b6440647c598ae2eba099c6b303260d1c0088ef4800734f46a28d430266351c3e28cbf0006312c07287ff1639000e23f8003012e1a6431a8a188f8b34346a180e318963e7473785ef20d203bc58e4133826632fc07780a7026632fc3e28c4b1a862c748348d690bd104ce053813318961f1607287c490af0dcc6a441338282350c6a2867f0c5e17dc0bb8baf023e36ac64240a79336029c2828d48814f105c4cd8d45115602d420b899b1a8a291446680a70a3e215a053c1ed0a32266c09984b91a7a351458e836b191e147457f8baf014e08545908d2b061a2402053c99b014e03747c448cd9cca2b8412c8c991199266e4cd85931a8a34f41f68d4306ce04cc58e90690bd217bc35981930dc2326c21f8d3f090a109465f8d191895266e2c9899b02662c724cdcd471a8a266c23f83ed1a85266e6a28d471a7a00b41b5899b197e10fc07186dd189635a60c98d18933712044cd880c814f029c52184a71afd348e0728b1c9a333e74686c11b190934260718cbe988741a41c98311188617aa67ac3711639336e7ce8c8498af0c541e08c570561332e0778cbe998b326c69f4c47988e1aa22ffc3990bfd32be79782d498cf10946254c478d66326a5f8c53b1a550d6e6a18d3f06b634f20f8c1f1046e34925cbcc8d190927ce4f985c4953f0e2c6f042b38276074c15949d7822a0a223a3c25d0b362e5c70689d70e6d10be03a83b48763068c12b8d06814b02940ee80a286070fb437540a582be1d1c55f82cd153e029459084df0af60ec48038c8d04aa0c6455f8bcf046a0c0c073842e87630ec43754747859a14bc0af8abf153e02942608747099d275e0c186a313ad218e2bd8862972b06241014b91811e33925c3cd611b72071c5b54b7f889e0e3a274c58109d23a0a042c085069a376c26c8d3c96e340dc5b890351e6620c25b8c81b206a21fa426c57110992bae2c38f4c9243147c7d3484d8b5e3b4459346fb848a06bc37d8f40892f2d7c24b47f393c22bac71f456592421fca0dec56d0aca06f23f9c7f3048a21325a1c8af0c9e2442590c19f033a008a2b1c5630ad63c92056c17501592bd60e18cca917f0e6419bc35b066d22862c88ffe866f17e435686b7061e2c5419b84d317211f4e0b48b87038606ca1a0c3410fa622840c4884c901f21b440788be957b107c7364a618a363efa18bc38b1c9a15a418b49e5895214b45c249578306216239cc5771989108e211841f1cc50ee61dc83930e71254e0c986b3078e34646844847849e09144234217842e095a190c321071d23a63f988e90f91248612782490f91246e0ef830a9203024463344d1928e008c0cf84d0895b14bc256819d099d239e77e83ae917741341a88cae90c7149c64b48418a3e20c23f7c4fd0b4d1f0628f8af51f4d1c262d489808d9f12bc1198cda8bfb14ac1c68b848a9f095c2828d0688d315cc23444f18b562112209c57308251306165815f0585126613186688827104c2a6854f0e121302247c96f066225f2225c9531f71103e29c84f0868312e43e0429d8a720d0214dc0df06a62d946238e2a8533146c2a141a985320d4414d41398162) (ReplayFast.packedGroup 6 0x34fa042cd3d000e35140018c01081a120404286dd015e0d6421d40af9a8a00bc6a080071a7a0f0c18884730de61b047b18382810b00bc6a080070de211ca01dc09f088619f466f9014800f351c0178d41000e0f0469f84250689001e0038d4b007602146a3804f1a7e012c633403b812a00ea042c0071a96021469d8143005e350403386010c5a050c17c803b846234aa003c0071a79003e0248e9f1019001e0428d3b028635140178d4100ce000c600840d01562c740078007009e34fc0578baf007602f41c98d43149a0dc43c940bd805e35041888003180200dc19a86af0c2602f2057c39519b1003e0178d4100ce35140428d3b028602ac58e80031802003c01d8baf01120e54388860280770d6477e400f805e35040338d45010a34ec0a180ab163a003c04b80891a862ebc6d08d48801f00bc6a08067028602ac58e83110006300420680371dce180c31286110d5a3b64316833507220e545d7803b209207b417c867d1a56003c57381d71a4902ae024836b011e3a7c041408582a6000c07f8085015608d4117802f1a82349469e8d2b1a920dd476e8cef15f219643638f630ff502ae6a1823d1a9608bc5f8408d9dfa2eba017cd3d01a20c6404680ab190a02bc6a3814b0006300404f802f175e351433e860d03263e140a78109189611041c783a51a861f0c09640d1815e351c6a28d3f0006300405581f1190902360578d47015632140178baf1a8a0e040468d4302ee0b6469f40af800630040178baf1a8a02bc1c883a51a8634f40688b1d20d217ac35590131a7e049621280fa81a302bc0178baf1a7a0e946a183911a8a000c600812501a234fa096c0e9197d0496057802f175e049403b8f6f1a9104960018c011a8a00bc5d780af1a7a103401b83a51a860d9c1c880ab190a027c33e86150d620cf425c81a3000600bc5d780af1a7a30040558c85013e0e441d28d43027e32fc6a2867d0c2617bc8348b1d006e0d9c20686150d620cd4189833d0c1a3e142378381148233bc25d8e49021203a40a38c4a815f000c60080ab190a027c0178baf1a8a34f4057807b2092006c58e867d0e8a0e3c306807f088217b2057c003180234f401b80ab190a027c031802f175e07b4057803b00862c74677804903ba34940b581d70ca63bdc2ea9069061e350c0bb8d3e815f34f40578003180202ac642809f005e2ebc6a2867d0c1a04fc65f812d024905660748b1c827f000c6008d450156321404f867d0c2204fa092c52b059a32140018a430bae40c40ee8d250dda34ec11e82f70a22374467382e281a3311c80940af800630046a2802f175e34f42068037055202ac642809f03d2349405e860d1dfe1bb406881d91a76059c0b581ed047a33bc63981a4815702bc6a18d45005e2ebc69e80031802103401b80ab1896047465f848516a1034615481e903b63492055c02f175e000c08e80ff005e2ebc0688d47023a32fc092844f1d4202ac69e80af1a86351401d815907220ea410e81e918aa08f46e8421d86ce000c600840d006e0c3418c83351a7e1ab4368862282b300bc5d78d45015e350c0688d47023a32fc242844f1a7a0d9c0018c01081a0e3c5fc830d0d7e34fa068c0af1a8600bc5d78d45023a32fc69e809708fe05140ac86310c2218b40018c010cfa001c00480d0811b2c74049808c815f0874521802f175e02bc6a383a51a8a0e0408e88ad197e051415582d7163a023c04642d78076412401181ed03ba059c6378d2503ae3f741dc42ab8902000c600830d063234f469f840d06ba1afa10eca43005e2ebc0578d47074a35140018c011cfa0e3c08e8d3d1a7e0c3465f840d06ba271a057c3a5089e2dfc00d812500f614ac246847a805f35140018c0100d200bc0578cbf01120f5c0088d47043a321469e840d0556312c7aa847d19190aae22782d71d420b1c23883ea843b02bc65f813f0c220aaa09fc631027d02be1c080af0a0e351c58e8d45043a3214008849119190876043800307563002057cd45000630045218627063234f4206801106e239541f484d501d2312c0578c85043a1cf2057c4af015e0a740f48118815f2a7400e8017015e367a313cd3d1a7e351431380e91896000c60085fb002218be2498d468c4f233400845ff81d2312a2fdc14f1ce2406a1ebc3810a0e000c600802f1a8a02240a2848107ae00440ac83910c6234f435b901b1a7e0dc41f444d5800630046a283e91a7a10341c883191ce60e0426a8d4708560fb423e850701d2287465f4507963a021c04644d58882000c6008425089e312c642814717c505de0538ac6811b35146a0800318022c74014808d1a860db423f80550bde1b8426a8d3c811b351458e808d07d6000c600802907220e945d78d3d06d6040a046cb1d08fa35140018c01005234f41b5840d12e500466a18d3d00220d9c6a240119a8634f40018c011a8a05dc2fc8611011a103433e80110bfd0b5e6bc8ea08557000c600809f1a8a19f469e413f8006300431382d7027e34ac115822f055504fe09f83b91a9602540ac8d451a7a000c600809f068a19f4240860d1a8e1acc21287c51a7d0ee6118823d1a560be469d43ab8e8a34f21a2c153000603e210ec21d0c190be604a8f6c85b3000c60081f1813e34f480d8fa30cf904868348f510771029e1b78d48810b08f46a54083805a2032001cd450006)) (q (ReplayFast.packedGroup 6 0x134c05d8af702823d741a98b308177039c1ac84d3101a0d3c2f48193017a02ec2738cab189102f61e48f3d088a316205dc80d0bd2064c6558c5a816f134c0d18cfd165600ac047880d069e17a400186b309c6139c6c9909d1b1100d60a981a304f2160c153859719fa03fc59587330e6e0d0405a80490056023c40685e30d462fb477b82e90fb620b43ba81430a3e31748418e368017003c282835909fe134c2b281a304ae0dd41b98035054e09e4005403599fa361c6c68d8900723fec58a830f177a1ad476390488017003c282837502a6029c2b281a304ae03cc076800b18822f8462c8c3b081a3bcc5b0880e8017095c007850506e615940768f6901e60dd427f84d3034600d436586210d7a02dc05d800b068102ee67f8d03162a3402005c6cb1db6050400784ff0aca0214720800b0ea6412c4748fd3151d02de5368a7b162a29c201acc0b181a30447a38b14801f029c2b280851c82068c12b8d071b222a0c1a082a7001e00d440e80b718c602ec079800a8177068c6c880b718c6341c0c58b39011e09e405d80ab00a902ee0d18d07087210dc7798ca5101d02de14880ed1631002e0a98e41019e03dc02884d3001602be28f8880801716bc7288a8f0e2e19341df80970016073a055c5e9032632aa01ac2570aca364415382790346341c1a082ed199e1a8407880eb01ea178c6098c63167200d404e80d51cde17bc05587c900a6024c71b40ab84ae15946c88ccf01d6318c1538e41010a029c0d18d070682003c269827901ea2ce417680f11826027406a861f1d4a06d469c828d1b3a053476d804b0d42178c44081891f5238dc3ba80932105003e0d18d07001e0bb434f872f0b2e160443e8fb511a1003e13c8a83001e02ac40c904b08a502ae0d18d07015621f40c488d08157364459c80f3182603b463186cb1cde027402581a31a0e00d454185811d061ccc395864b039e06b4811882d0ece156413785d91782129482485db19020fcc407400f82a636440d18d0700a20124015808f015603dc63180b5028202bc0d582331ade019405b80bb105a234428f85811396272429a836d001d02ee0b5818910fa16047418cb10e662e0c2aa870709b502de40c904b0e76160429a89ca815f014458c8d3910323dac2c085e0815709e414886411a71029e2b28257014e13fc6e040a78aca095c6c78565010a029c1a08257054e02ac2828dc0815729fc6ad82cf174a2184825851d0a3e062c4168185015621b464083fb0d02039c0de40ab882202dc6d287670eca0d642e7830f06a636b2053c5650346023612b8d04810b068c5b8895b1c820214053885104ae28a4055808d160e1f7a046c47d14522c1c45287770ef20232055c83116f61f32053c85103462dc412b808508fa256c720887f10361ed43d98941011b28a42d78f050f822a3c351864d077e33dc0e881431721021612b81a310a22dc42a783591452256c72085af0e4a023432686650cf2178c43f88d3103626240e8820904ee4254042408d84ae068c4288b711452256c72085af0e4a39a4583808d0c9a19942f187df1062074410483f51c6d02363fb88a51c2e2502042c029020500ee1648272805f0b3483f4011803a3c6a003c811211e23e2001cd3d1a8a001c1ac8003180200ec58e8029002200bc6a0840d1886029c6a1400780762c7469e811b1a7a001c65f802f1a8202141c8816107260f9c6a140858006300469e8d45081a00ec0178d41010a351c1888b1d0052001c65f83350d521ac435285f3056e0ac4642811d175d021601d80110006049201dc01110ae000c6008d3d005e350401d8d43072635142068367010a239c4a440858006293201dc007197e17fc6a28d3d00220dc47b98cef011a000c600809d009600bc6a08311006e001c65f8067010a174c30c803a810b00bc6a08311072a000c600840d006e02ac19d809d000e32fc0c380bf010a1832055c0031802001c65f86a9010b064c01dc14f0c5d00460038cbf002203a469f8b1d00760d946a2403b80063004014803b005e350469f8315009e001c65f80671486315c80b89c5175e1af4754811d0be6321402c8fd9013e02442e980bb1a56061417d8cef00860aba01dc35b000e32fc6a180110076024c0ac403b805e350469f90170d7a17cc0038cbf0022000c6008fd902b1004669f802f1a820c541e080110076021430c403b805e350469f8c4b002202ac80b8359062a0f0401d800318020274027806720d634ec7b98cef006a0e1436185d502d608d469240ab805e350418a83c10d6a021636083848077312c69f802f1a82000c6008b1d00522f1401d90168023312c0178d411a7e34f41ca8011175d00ee35c86bd1cde17cc4f78d108023000c600809d005e35041e08007197e04746428d45028e0d7433e81330c19001e69e8085007600445d780071a86120c0178d4102423f7a042c0070076350c2418097005e35041e1800318020d6469e803706220e4c1f086d10d5a40446a2403b805e350469e80070786051403380031802351420680ab163a02bc52680bd06ba34fc7298d451a7a00bc6a080031802001c01d8c8500ce0f0c0a280ab163a0d1404284411d42352416381531b4211c205ec0071a8a1204017894d0b9225446f08a88815f00bc6a080671a7a001c1e1814501562c740018c01081a0c441ac8371138e) (ReplayFast.packedGroup 6 0x2415c85970efa00242c1878108c609d43c8446380c601941f7868d17d6060c2a28723003e1ee2229cbeb0f1d110e1f787708863019c030852114e50fee3ba83ef0f150c86373868500c6019c190843107de0fea218c6e70d0a1e141f7832087f718a43c3432180c6019c19042b98f220ae400480b10f721df41fd872d050a1a141f786711d8a1dfa1fdc72d0ce21da43be87551e821e021f9c72d0ae22012190c7710c521dca15cc7910efa1cb434283ef04eb0a5c3c7413b9926233a03ec78301561e6a00fc57319d100263de83f300fa00243c8801f1c16018403287690efa15dc1fd401f803e002418b87910f621da4033806100ca079433186cd0861049e032865d03c9007e00487690f1e018c032877d16261d52004c01f0012018c03384170641007e00f8127059a11b413a8aaf0276018c03080f1174509d60938275057208bc5e74275824e07a45e782311d11049e09380098012007c3984009803e1ec4004879d00c601841ee83eb174d0026004844f00c2019c032801f03ba2eda004c3ff0b12044c00f82cd0af2018413a838d044e07747f9869b001200021cec113048e17f2190c78f0f5a1e9c31486ef0d1a0fbc3be401f80f2007c093c06300ce0c843d8401f803e11843d8812700f20e741ee879c873b0b342bc806300ca32541088c391946168465a4127a0423e3a00fc1270b66007c1ce8113087701cc1238b84886326cc3ce41f3848e07ca1cec7b100f2018c033832180c21e7420b87ad0f4e26cc32b8628803f007c646807300f20c844568407048e05d45924321991a01e41ce8c8d1d4239f42bc858919820c821cec079075601cc088886b0045007e09385b3003e0c9603981110e92091c7f4401f864a007c1c68118864b049c646807300f207747908325080e0e3a192c23118dd049e0938579059101f680783f30739002603e800900c2019456e8bb9064a2ed21cec39d0ef91006130876a873b10041ce442f80c201940f24401858e1da4031806100ca1e3c1f78beb0d12062433081e50e9d0fee0f2851f1c790fd60c48750873b0e743f443f3854a1ef2140ce350502361477642b787e6105c15b890309da23e215bc3f50a420f9c614897510e20adc59982ef0482327479643f5919e13b446243f38a3604e4425407588da14a47f083b700ea1d0a1f8c59300150f9e25c83e703da02da1f3c5231ccd0f8628f882c861b0c3446743d78756069a1e1c3550a050ee679d82288757008429584b703c20e921d4c0231ec2416a1cac39504ca099c06683a900460c6482643a9872a14ac2b58b84819b033452643a5871e14521caca4d1df21c9a1c9c1c51a290e162c881b586a606d21c1c03f06f10d6e2518fa0869f27ac2e24345917e0b5219ec1711e510cee44388988673131c2804313845200fc5f9430d9dd62492184cc9f16890bee2d78edf0cf228aa17cc33120e90bde327892485b3385c40142d78222201c123852911963e1a164c2cd20610ade2b883dd109215144e442b5849e422a159c18910b10ac628f807a855f0c6c70b42ab886e2e4a146c4a91f3109ce2d98f22802f050c17c4011802e0042042c2cd010909be236842e844f14ac7914137858e04da041c36b010508962c68430843b14ac47542058ae21d2a038c40100e107c61658ee283cb147c10241db896a2f520ecc1c70cd506d627c9086834b1474426419580563e5457a418b8a3e216a0c3c577171606246f6418585c21262053c6d50dce029a0bbc5970e5a1ccc0acc65d0bc60556719831d0fe1052e1638c0708c6045428482be828f146c4b3413f8aee1a0a055c0ab0e4504ce25584d0825b2ddc2a68e16824b093c82a4121865a1aea08ec671181d046e043860f0569045e27e82fc8213146c2b9880482070a5c05840d58a4a1c7a068ce9d1e6a36da05fcb5b167902f60f28f08817715ec72240b79d62207483e8880815f0f7447740ab895207cc0ce819f022e0e3401140a787e2159a04bc46d059a01e41598226810b01cc11240819696071c6c9407f96822d2a03dc577061100d628f857703121f0418e8e3e8027146c0c88b7b0aa23142007c191049e146c3fe90328017003c00580850a36399a007ceb10017021472081a304ae1594053800f09fe1414269800b00260a9c13c8035196e03c407580f517ee3104588809d00520d6445e8e6f0bde015403f808115e23fbc1b78d00806b3904042800b0aca0d04176869f0e5e165c2a280af18e9004e2b281a304ae33f4663834105da1a7434f86710e5e165c2a58035016a004a01aca69034633f40b08ef3086a203c6409096802709cc46a400b801e14141ac84ff09a6029c2b280850346095c0058035016e0a9c03d8b11012e20342f485eb1d821aac0558c410522039c6768bf70372004c19c8cfe81570d64055880c812f00b467f407b868201ec0c587c9032a1f6a03dc359016e054c269807b01ee0a441478097011e20341a785eb0bde2ffc69686ab0c66050c33f8d3506de34bc6308d30812f2ba458d8b2d02d2050c0dc863f0c861aac31980970cfe2cd204bc35906de2cbc6308b3080f702ec04b8089011e055459a8adf1de601041f1807a81770d6405b80e709a602ec05e8af71676138c79e8b1b0c3e05a475281b8817b134c406834f0bd2064c05e84e31e7a319205ecf3d189102ee1ac80b701ce))) (q (q (ReplayFast.packedGroup 6 0x14dc18583cf044a15ec25383fb1fb5089606f855f0ad2100c20f83fb095a08921e7c59b07ea01842cb854508023acc1e74401886e1002185c5970afe0fd406f8537036a164c7e4866f187e0c2c1fd850509e5100616c895c87f7067c391430b8abe13cc2828fb116420c2c11a81bc87eb0fd42c9835301be30fc66681bf1c86418a1fac1b50a5e2ea21e7c97910224164462429b9c2e23120dac5970b02166c0da829b12f6220c5188991079e1c8a14dc1b50536166c2c983f50a32411421b818b1752002a0dac29b0b36165c2bf859309ae01840da800a87eb0a6c1c381830b261c8c005430588ae29da14dc3050b36165c2c0859311860a6c47f438984c60b840df82dc81ab0e2406a43ef92ba0f9c42d43d593160f9c43d43cf8306147c1c343899d1a1cbc2a94387909a15142a88eee801300241ea4343801233920bec00902f90c860048604862f002469942f98012174a13ac0090c15097e0048f70840f00243004201801218220f2c0090ba906e6004873a834b3d3c5bc885282df385c0c88f92824f3724745411d87122792082c523160d02760c882f880fb0e1c719406780fa261404e895500ce041207cc8c901f2260c08e89810026204a08ec07d130a02743f78954820b045c4c040f9813a255403e898509f6169a03ec8c900fa03e47cf887480fb03e443a807d092a165c39686710e5e147c2b882710aa21c7a03ec0f910ea147c03e898112fe041420b8970820b10d473a864481f3019c4c080a500ce2604391818312ca03e4801892281f3019c1428980813b027440980f9130a166c3968671023a260408288fb11920644643864f16be02d449188750206126449d82cf12ee2b640938964820b04744c0881301f2261404e859b020a1cb208ec0f9130a02742cd872d0ce2047439181831d02232208ec723102603e44c2809d0b361cb433888c90306193c491811d130623ec14b893b049e204c07c8985013a166c399864b039606ac47d872d0ce2193c49182630b023cfa08ec8fb09a605bc08e872282df24ec4648813049e03e44c2809d0b361cdc35187330c961cb43388c531e0e050c73a81cb0c9e05bc16d8f8b037104760c180f9130a02742cd872d0ce223243278297124503e607c81a50b8e3ab408e41a5919203e44bf83df102602741ac83ed158a38bc70b84f7130103e608e88131306027407c897f19260a9447d893b035e093c29384a919723fa469b40f987be11f44c18813013a0d64152893b049e03e46dc847b19aa23ec1168e9081f311f41ac83ec813b02744c28437087203e44b8409d813a04760338980820b0474464409d9026027447d841712e210cc4bf85c71d5a260c46486fb13ee21d207ccca512fd0276649858b054625fc2d284330b6a0f3c4b8407d8a36416440940679192204c70b854d0aa2174201ec05f007a376460c80671bf601f46f18df7061e10341ae85fb138e31ac0748cd680fb019c02f8f73004a006c77e8357020a37dc6878bcb09a6000c3e98d911bf601f466b814509020d0c1158d7680fb03a41188e5c80cf017c01e8c191bb23dcc687801b0032019c6f1842506ae1ca42ca8c6b01f237dc26984cd020a02740b080030cfa22ac4a781690c1a064464440679ee6017c01e8c191bb2343c6fb840d06ba293440188a90312064442a8c3512b901964c38815035e23f2031c0b5012d018612f88ae80130194031800900c21cb42cb85810f76152c2cd84630e461e740c18207070e1df2031c06300cb00243dc87550a821df2031c06300ca1da43be872303060a142294061834a060c03080670e924264118847e80cf1a1413a806300ce01f4200876c80fb019c03e868500120fbc7cb877e80cf06940c1806700c21a140f283ef0f1d07961ca8770834b01f433880090b2e3aec3be406780c21d0403380630dce18a403086c90d0a0fec218831680c3197413a806100ca06940f282010ebe0fd43b8420183061c8c0f286c90cba120c218847283cb01f4342865d001210bc3ab83ef1d061d6c2cb87bb0b0612bc78b8758834b079403e86710012154c3ab412782a62afa03ec4170d0a0694093807d0f2e110c3c283f904023f5c3d1420180fa06943cb81270e6e1a8c3cf87710dce19c403180670402060c1388557089101f60d281270dce002403180670c5201f425284ab0f560c840f182c51e1204e2255c38b09bd129603380630dce18a434283178f32275c3c183ef0edd080600482750642382409c407d80ce018c3738629024e1a1405284b90ede1e641f7807c824f120c39181830402049c18b442f885e09d2100c65d04ea0184032875f0402090c3a844838cba09d40308483094a1d7c5e68750894b120c32e827500c2019418b87a1179a1d3218bc75d0eae019c03186e70c521d8434283ef062e1d6a093c061024e09d2241c65d08e709d403080650955069639b86a30cba09d4030806508e6120c0d284a50e4612ae0f28766894b019c03186e70c521a14338865d04ea060c10387610eae3a041f782770eb21a9c3ad41a580ce018c37384830c521a141fd818303490fee39187ab13ae0fea0d2c77d001219c413885510349120e342865d0f461c8c0c182070ebe1dc41f782850f09081e0308065040d11fe29581e313ae2fba239c6c908621e9a231c0091e92199c3ca84370f4d0ae6008811884eb) (ReplayFast.packedGroup 6 0x292a027c28f09a6033c19a836506b2013c4d28a2f032628b4268835b2072289a027c36506b20cd414784d306b6156c2af815b135226fc4d689b1009e26bc18780d90386038c4d340d982b60d944df89af051e0cd44d8835909a604a44d380d9182904a64d889af061e013c4d6835909a6156c2af80e389c627041e483490d6e109c1ad89a90abe04a40be89a31cf2038c5b241298b7616e40a181491346268472b8491089e0fac73c81290769056e1b28359066a0a3c269835b00560c8453781c90122015c2f48ec1182a292c0ad823314b50c86015828f066a0d941dc835909a60d6c1be832114d6072404880570bd21acc7608c151492138c84e8ab2864300ac1ac84d306b60c3c1a58493038a299c51e84e3150a0f241a486bd0be6203450880f10641124e015835909a60d6c02c85e90d663b041a48c15079228f42718a8480b30d6402c434b861e00ac1ac84d30392024402b85e90d660d2a1dcc35909a60d6c56789bd14fa2adc01581c901222ab402b830f0bd21acc760834907922b442718c1514a50d9619a857b0af20d942828ace86cb062c653818b06d60d945524335851e0cd42bd857914190cd64df8acf06a612ec0c542e7818227ca147c28f019e338c4df8a3906b62a0456784bb05ce08dc0ad8a62864303044f442e786b626fc5408a3915462b4c56a8091039200ac0a883cb06410a3e067835b0326338c55889bf150228e404881c9051e124c24883eb06b20e4402b85eb0bee1aac01889dd20422b0418883350b7616f42d885b9159e103409489f2851f0d6c6718a81137e033c51c81c915462ac42bd85bd0b6215e45108307051e17c43368f5b03da002a147c083159d064e25a89af00722692067c4d506b213341ad85bb0af616f42d885b9019e0dbc83689bf150200b414789f3209e29546bd85e90bd617dc0c9835b1502039c4ff857b209e29540e380911ed62a8c7ce8a0b023e08d44ee8b0514c50a3e26a80cf06de3b3a067c4d50772033c1be41d99ea6068a067c4d50af615e42af84ff03b2033c5b241d98af215ec26684ff09a6068c0f6835b0aba156c147904f01ce03c427a89f913f627d40ec82e7047a27f2147c5790af6133427f84d3034607b426a835906b616f42d8828f13da278c4f4802d098e0a9c07582e5060e076411c89e6898f0d6c4f482790522131c4f3428f8af215ec26684ff09a613541ac855f16ca00a42bd81a306b603ac26b827905220a3c52484c714d5135e0f6835b0b7a16c42bc82a705ca0c1c11c80c114a6076453e428f80520d6c13c8291051e294c2638a7c851f0a4413c80eb005215ec0d181ed06b610341478a11147a020c2f485eb1d8217dc6d8822314b23cdc4e8428f81d615f413c82a105220a3c2638939148e0b9c50743b989aa0d64266857b0af226c44d789bf061e13fc4de84d3077226740738e4e877315ec0d1835b0b7a16e4060834b13321ae42f28e6f07723e7408f89a089ab27340c589bf09762b3a266ca8706b615ec2bc8a67135600b454c850509fe0dbc1ac84d3151613340018d7b09a317a43598c6c899b0d6c533809104762a6c265c3c90889131e0e390ad1af512ee1b58ab0896b00b40158a2c895b03bc77044138662104a255c0b1120a02dc24ac2ef11a90f86117822d05b90d6e2ae85b91fd10c7656489bf0dc6062a18dc57b11a90b660ee8fe91cc10abe23383e083170c740c582a3063a0abc575835a855f257440182af115d062e457818b092a23b412d835b05b20c7418d8bab0995062e28d851d03162574052894a86b7257c40188af06b60abc4ae435b86b60a1448888af014a120c4a5435b86b612ac42d82490636200c01a88ae86b70c6c4ae880306b6209c4ae8013100512ae49682a506390b6616c88ae894b045403342d985b2149c4ae44999cea0bba18ec9611512258424c84a5008e12ac396420392420c7410144ab8ae20c6c5cc44a590b6258424c80470e5a19c473a82851685126647689610a4e22bc1778183191d125616c895c890714744ab872285b30c6c16c447fa126257a045c08b03f6094a239c25719f9118e2c28f071d263a3a182c0470e5a19c4182864f10850f4e29384a90b263e22134c26907a5051e4678925028e267a1fec2b707f906d621b81b4885f146c2174387808e1cb4338872303060e1a22bc8970dbd0e1e201838688a715c436f8387112d112663b908d0c8910be2b8842e88873cd41d244319de60bda217cf13008d100e842864f107d10060238e8485ef0bdc46743f58fba193c3f54225844a129c131857b07f63b921f9c3f3008d0fbe2b8905687c30b1c716420181320ef410043d5858e3152082c19702090ace28f82b2879f1d8c5b4816e870b39942ab86d68617228c444403b8cf200ea182c51b07c108960ce891a81f3147c7d540d5808e1cb42b886df0b5203e2023c047194a011c1ca80d507aa21ec391851f03060e1c46740d5844a011c1ca859b0872035478183ee81ab089402383950b2e15142b886670e460e144a5818310b603544574225808e0e541fb857d0b36165c2c0857f110626341f384391322257c3918a4d1cc622ea0dac43912e9011e0da85970b02152c2a285470b3608944bd84d7086e257c1828991061601740cf8046860b146c182430b81be1c8c2bd819d1f620d447af8b20844b06d42cb857f01be)) (q (ReplayFast.packedGroup 6 0x56e0028fd4829302c446a4129886e25e2055c3f90155013e293823b009d046e04d824f17b503a60c482430aee1fca068c1830e92381402c401b8952149c1d2801b01a21c8a071c3db03150366197818a81a7146c06a40cf89720fc2060c51f01a9026e0c88dfc811706347f3405983c614ac16282bf00af0c9431d404f84664182002c057011600142ad855f05e2001402c804e80af022c00285bb0b62026c1ba80ed01d2127c02b409b800a03b454c408b939a20ac002805981e601642dd85bd0b6216e41734059959e273402c8ad106b629f40028acf06ea14ec5614059809e001407a8059016a022c027800501da156c2b08d4c8117001402780ed06b616f42d885790115016602780050b7615ec2de85b10af216e402c80f30a0a27ca02cc04f000a03b402c408b847a0c1c7354059809e016400285bb0ab616f42d885b90abe0bc44f9405981e6001202bc005150e2a541b98375152616ec2ad85bd0b6215f42dc855f095a284c2428975081a3dec1a7404f9056001454c8373000a156c2af8f7f085900c61b3818a800b013c018835b0af615e402b84d3000a016404589a914b228f43ec85dd1d8217a402d83590a0a2a02045c57900b2001402b84d3009e00c41ad857b0b7a16e404581a31ea6059c06087d90136293c0d98ec10bd2016c1ac85051591026e1ad87d9019e062c2dc835b0b7a15ec0d18f5302ce134c02d85e91d8206cc04d40cf8af615e41ac85050dc5030600285b906b616f42bd808b03463d4c0b3805900ae134c02780311372269c29d80c10365016602b804f006215ec2bc8059019e26fc28280d306a626c2069c33f06f1033e2bd8579038e293c52a85050137134c52490690bd21acc58a8353149501661ad857b00ae00c42bc8a7913521f64540850514d6134c1ad835314de0eec222400580620d6c2bd805903463cdc0f6800514f226a44e880cf14d5001600280590af6068c0f68f37009e00c404d81c7149e273c52480cf87320da457f409b8062016479b8173093a00942bd81a303da015c2bc80ce800b016479b803102e6127402280250af6068c0f68057009e15e404d8005019f26e44cb89af0a760b541cc89bf13820cdc27089b0800b16e42dd83b70af615f400289db155205fc1ac811a800b134c29d80051562292455984b309c22a92002c4d3000a17a42f586b30bee2c5416a89dd13be13844ea409b86b629e44d489d114d632bc002405986b6022c540835b0116289c0278a3d02d226a401887d90af2016402b84d30af614141ac82d30495022e027805900ae134c018808b013626e44d3853b182a03064df89c10c8e138435e89b1162a26ba04dc0570af2013c02c808b09a600c41ad857b0fb2026c527853b14aa295c28284e106b2292c12585e90d662c54524409b80ae15e40278059011600ac26980310af6305476085e91af60d642828ac9000a2ac2045c4d3009e00c44d28a23146a12cc29d8a2f1472138451d405980b2022c4d281c71445022e0e4901e80b30d6c4d48a27038a28f202bc04f00620d6c2bd857909fe26fc5408ac914aa14ec56a831d06b208dc2bc857b09fe2b241ad8a81038e14f43ec8a6300ae05b402c81830116265440d8a910e1619e404d82792155026e2bc87df06b62a0471282e50c9e185a045c5790af613fc53180571dda357c75782ef0635016602b835b150215ec2de85790b7228e4110836116e2065400582790161013e018835b0af616f42bc85b90356013c27f8233137e2a04564805700b228e411081c916e21f2c3e4853b09d101661ad857b0b7a16e40b881d880af15ec0f681a306b62a0451c81ef14c5013e02c8031018215ec067809b034601642698031009e138c02b808b1569015e0c984d30af615742ad857909de14141ac853b15762acc51d8b151eca015a067c0590062139c2758ac90a762b5204dc0590062026c060c9bf09c6270429d89b881370164018809b156a2ae4271853b1575026e018809b09c6013e069804e813707b402c84d3006215ec2ae855b0af213bc28283590116026c559802d162a1ad435e85f70be60b5402b89df067a28ea04dc53b00b1022e1ad87d91596132c554405980620d6c2de85b9150229e42738a6f00b2022c119822081170d6c0188a8109ce29bc53c8059144e15ec05b405986b615ec2bc8f79067a068c535802513a207b41a2404f86f6062a020c40d160100c626a80cf0af615e40188acf146e0dbc1dc84fe806304a426a8359009e033c1ad80310082064c0458235013617a402c8a271af6288a02cc35906b6015c51e81c500b1026e1ad86b31d82036404d80c081b30d6c5138a23144a071c2ee40c1947a071460a409b8392305406c8c6d1491022e11c804e80af07248064041806204a426a8359009e033c1ad836f150228e40c981c90122038c02b403189aa0d640678149032604a41b78a3906b62a040e4809100ae17c433685eb0bee41b4024804f0b7615742b085bd0b6216e41a880c113e600c4020808b04722b0452a831102d20be404d8023046a0602018ca3906b62a042bd85bd0af216e411489dd00162dc484d83910061022e1ad8a810122072411c8a55032a09e471282e504a6022c0f68bd713b9052626a837d09a6338a094c5790af626fc27f84d50abe39e45b280e71355038e2f48ec1182a08e452a40d9982a) (ReplayFast.packedGroup 6 0x17347bb8b2703fa21820c0c15f0b2607a40c041fd8a56092c16c41818016275c29583ab1fd23d4a04cc15f0b26025c0b084170016054c15b856d013204ae4a182b701a70bac34f872f20ba419c75a4099859e19a483c4097882e011c396812b0132025c21a841d1e5a3d644bc409981be105c0b080d303020e2404c4181836a062c0a8cb6506a63dd2069c161082e25d4467812b008e1cb43428671083a249417b830d0b56097404c832f081a102419b81911de21c840318808813305844678925082e25d4023872d0d0a19c404c83e7195a21ec0318968813305844c5809782a6058420b815f0302011c39b86a30e6a1bf439686d50d0a19c439782790ae2122c24483bd01a623543db894308220bb417580b50132054413a825f0d321a5423b82db20ae35c43278397030607f44b580971101034e0a9848908de037c2c8842b01a5060649c8975030225e424480470e6a1bf424587370d461cb413c82eb05da054446287a504021a5c16d85ab0e8e11a44b14181959a25e2095c0470e5e058420b81530ae217042e182c7059a04ac0c083e709e21c7c19b887b008e1cd437e8334866f0f9c8144181808e1cb4338872f0ae23bec38f89790302011c39a86fd13160cd624583cd076e2182197c979086a262a0a5c1530b2615c406f832f066a058420b815f056e3ad42e689370b06165c39686f5059e41e43a4814b0e12425a19ac0df065e164c3338a7502c2057c43b82b70b9a0a7c77d86f8865f090406f815302c2105c0af82b71d6a24dc2c18cd0865708bc2b18fe8864b0cac0c54321892a241218ec1b3034d07ce08881e303e6144c1188084863714c423281ba86230e8c1bc818a80c7193c775818300c5001600289d2829700140a542c9800a0b22008c00500210c1e0028abc85f3001421142f1800a1432177c005206104f6002813c80e3001403842e9800a1392173c0051aad0b560028d9e85a7001464b42b9800a40ea155c0051dc90a7e0028b80852700145c6428f800a27620bdc00502f50a2e0028f1e84ff00146e94261800a40ba129c0051435092e0028cf0848f001480e4229800a35aa0fbc0051f4907be0028be883b700147f540a9800a02a20ecc0051805073e0028700837700145f241b3800a398a0d5c0050919063600285c482fb00142b741778ad621bc1a8817682df00142b48f9a8227044c15080f301da05bc7be8a4d00a2011c396817d035616ac7ac818c8357249421a891e831b011c39686710c9e060c3918937036620720bec0470e5a19c40c6817d0fda193c0c18723103905f602e8051008e1cdc35187330c9605f40d5890e82fb0014023872d0ce2193c0c187230cde05f47d841b3808e1cdc35187330c9606ae1278f07039e0b3c0d588a0831b011c396818d032b41bc7ac418d808e026c396416f82260a8407a80f3149a03b402e80470e5a19c42c9837306e20bf40c683d10b7e002c0c2819502de00140ed886f05fa011c39b86a30e5a19c44bc89271286164420f8eeb0ade10341278f071b4e0b3c2b1419585fa41bc217881c831b0bf40c681a3032a3c4421a8ea7101d065668b8bfd197a3484206848512e906361a880b30dd603861d580e1004502ce00283511fd621bc0598246830310d4218417d800a0ffc6668c3f0376349c11a82e103020ae47c081a28227063408980f5054203cc5b081831afa035402387330c9601440be8d7d0a3a06543ea8eab113905f60be87d6832b019c1f183d108de011c39686e703ee0e045ae41138e460634150805d01ea03cc0898b9d0b26002c0ee88071e4221bc1f04113800a1c8c2c982a1001614ac45982cd1f0211c41928193073a044c21d886f004611441498ed28327011c396857108ad063620b8d9882fb3aac44f4177800a1644145856e819b056c7b980cc82db3dcc0ad40cd82b6060c0668deb01ff058407f40cd83162d1c1f68ada818b056c7b98667194a03142c983e503162d5c1e183a2818b0f94066815b00c2164c0c583f7149a03145ab8b21000a06842818175096105a684f859682b71c8c030414988be019a090cf1d0b0623e414f88ee81a305dc3e740cb8896062a030c0cb0252062c0a480d1016a04a409c80cb0316056c2c185970e5a19c45b388b9118a018438240d1856e05842338121157e175c080815b0b06165c39686850daa09840688ff11ece019c4eb891881a3160c28d88c5123e0344626415b91f2146c19782aa824304840b48139086e3ba414f815b1c0d05a641c888c82430adc0b08139127a04842c185970e6e1a8c39686d50d0a1c0c0b4832f1ece130c0338c3d02da20a4701889482db2d7c433416991622d7c42e415b91162d7c41b414982b63c540c58129029224e421b816902721c1449a41698b0623920adc18b0252052403380cb127210dc7b386d90e6a166447240cb819604a45b082b68253105c0a4818b128623541f8852b059a056c83c812920ba1cb439b86710d0a1a8c46d82e90306090411081d304fe249a0adc15b086e23cc2c180d105dd056e82e872d12f21b544eb80670d22029c4b541498956056c0a480b1031624144c584391c761cb4338816900f210540af8979157e2abc05380b500ce3bac08a892682d3062c4c58e3b0e6a1bf439686d50ce210e42c180c712d6060c1ec8b4d1c72054c49380b5082e30f44bc869100cd)))) (q (q (q (ReplayFast.packedGroup 6 0x11c39686710b1e0034038814700220b94063818305e21064060864f122a1e2448e80d1886a297a060c07111a901ce03980c1019b12bc0ee829c818312bc0f7800d00e203044404073809e12bc0f781f707560aac25790a1045201cc00880c7008a057c0f84011801a0042027c00d007b164c84d800a801b12bc293800d0b1e3d7c5d4804f0e4600f40fb817d03de2c8451983a515e63cd401f807587d20c4201ec04f001a00f42938ba90ada01d443783550cdd01d613182590316011c39985e30e5a19c432e83fb10c61c8c0c18403016209c410188b9024a2092027c00d007a149c257804f099e010c01f8045205601d42b689b680eb163c29384af02fa01d42c78421018b14e422e407580ea06fc8324075846a08f4639404f801a3d7c257804f04ca21bc3a1821a809f149c0f382d4807b0bf400684af009e1c8c01e819f00ea07bc13180bb808e1cb433887230306100c1c38d5c80eb013c391803d007e067c293800d17522bcc1f2818b175a0a8412b81a506c500f602787230a4e00342578075007a034422140758e46060c2938ba90316011c39a86fd0e5a19c47af8225072a067459082f7036a05bc1aa8e9914b9013e027800d1ebe02ec13280748177003429384af0d9e0b7411a829c809f149c5d483ec807b3a74391400d8a4e02c42c9804f01be2ec40c580c5007a06d405d82a7019a233c1ef82fd1ee60fb45d68f2709c219cc0068c72817703fc29380df017613040f381a0817703dc29380df02e6038430e83ff017607a413640e18a4e037c0c18bb1018a00f40c581b501c2019c2d48120807b00f407fc5390dc900f629380df009e2ec401e82fd0c3a3a7407b81731e6e03fc23283b5051e142c1368ffd060e1eba07fc1650b9608dc31580ff093611e41c740ff88b60e3a07bc53918e500f60588bb1009e149c2578593054e03dc01e8fe9169103de5d880c50316149c05880f7086e05a439b86a30e66192c2c982a701be060c257810301fe31cc2708d1b06be074477e8109108d03fe062818b086e05a439b86a30b260a9c0b98f3702123cd4387803f01fd0426062818b086e24e405885931e1a237c78341038a4e3fa207bc593054e02c45d88527009e12bc0b68fe91fc50386224908481bf32440ad40d1898a3a740ed40cf818e060c19040bd808e1cdc351872d0d0a19c4038894311aa3c1c03182cf1942249a058c0d1017a1f3c0678723030602c402382970e5a1ccc0ac87f8817b033c14280b08167118408a80d2816301c440e80b3082e063c05840b38e46060c3f0859b0e5a19c432787ec816301c440e881710c602c405280d1008e1cbc2b880b300ce3c6440540b3902e35f406840b1902e0344023872d0ce202f43918fbd030602c425380b301be07bc12c82710fc102ce7de8fcd01a902c640b80bd1f7a1c8c23380d1008e1cbc2b880b101a6045405940b18e46060c06880470e5a19c41fa80b10b39037e068804708a61cb2069c2c70d8a285a05ec81701a2034c16380df07c62e7c39180bd0341037e068881701a6098c16380e1094e19dc11481f702c2037c161802305c206f2070c5930a060a32069d06f0ae20344023872f0e3e147c3e740d181a2033a055cf31015641ba068c7e109321f9a067c071103902c62c080d0812f14ac7f4822080e3105c6d980cf0162025c49a851b1b66033c038852b059a025c0f688ef0b06165c396872b0e6e1c0c342867b0d46034c48c8281136a1b6a069c8ef0b06275c7f68066819f038406980cf012e040c48c810300e214ac276892508ce06ea070c09709720042069c5ab085d033e069851b008e1cb42b88b0a815b245c32788b480ef033c3988077034d025e04b8139008e1cb40568191032a034e0c28070815b04e4023872d0bbe3d6204bc139008e1cbc0388593012e02b428d83ef00ce0b342e682b8815b146c09c80ad140e064a067c1e10361029e21a80a6812f04e40818047012e1cb2059d05700cd02b6023872d00e20fe40848066812f3af444d40718a36033c05880470e5a1c0c03884bf094212e484d87330bc6025c03386931d0e14cc1e68d6c812f033c058851b07e501c625c810a802f25ec0d788108023005c008818b012e02b406f82790b26002c2828efd03da105c01e81b501e62f6200bc011015a0f940c585930a0a2d5a008c0ad01be054404b85930016037c0568417002203dc05a85cd059a07b41ac84ff030a005c17781310645005e023872d0ce20c346cc843516063bac3e84011802e017406f85910a6e0d4c5b2801100460a2c11e81bc802f164c04b800b01a6044c07980df04f213fc6758c3318f622f476d863100e2384c00b852b06563702038c593012e002c06984ff00ba02b406f8591050e01c41f5837701660382069c0df212203240d440ad8b26002c166841d012e164406f8d7d059a119c16485b31c2a2bbc039809917be06ac18e8ecd1d160a5416e8177031639ec43940998ad22e1204bc09902be025c0b082b71286025c0b082b7082e0b1c0af907902a6034a04cc15f0b26058404c846d0b9a0b9a04cc0990ad602b404b8161056e105c0af907902a604aa056c15f012e058415b8e7f0e12250c0a981e905760b3c11e82050a322fba04cc09700c2058415b81811df6057c83c82e3013207f42c68b6502fa03ac056814b1b9907f60af859302c2) (ReplayFast.packedGroup 6 0x98c2d4851f01d202b2068c4a50109031e2b4856b08520482042c2c703d20b0415f856b119501e637b8137004501de08581150241002e025800a80af0494761404b8512044402582350a5608bc11e80848097012c65286690512129408080570dd214ac0f983810c5201ca02bce8d007a09641448e4b0a56015a025cff5050a003403c80a70a4214ac06884a300ee05a402587130e0636d454880c7030607e480085cc8097078c025852b0a7e422c2998241010b02142a4407980f20a7c0b185cc82d30f7403b41658a3e011a0adcbc71b1a07ec68541598ae60bea0a9c00d032200f205dc481140241c405d405586b2015202dc35900b502fe1ac80be81770d6405d415186b20d1a0a5c3590699051e1b4818a827b0dac0c5413987be062a095c35d031504a61b6818a824b10cc0c5411988820462033c45500cd048622c8066823b0e2c0334115871a019a089c47900cd042e202806682131184033410388b6019a07cc3ff00cd03de28d8fb681a714b4137404b858e034a004c04b001103862b98a60819f146c38a40b3819e147428d80b3014a003203ec197092e14cc83081d31c6601f4820865e81bf022c5cd864881ab0cb40c54005800a0d5a069c26b10d10036006899281a300344ca40cf801a2102063c00d091d031600688648183003442840bf801a10f205dc00d087d02ce00688b68163003445240ad801a2082053c00d12dd028e006892a80ef00344c74073801a25f2030c00d0fed013e0068908808f0034442403d801a236200dc52d1fc9003601e804f0e46060c00d800d08021cb4338841711ed00f6027803d014a1c8c0c1801b01620184023872d0e6619c42f1807705ee10d4051864f12321e3403940a3807a013c03080470e5a19c400d80a50e46060c03b82f7086a1cd437e87330bc61b54364819d07f607b4058877b11722e3c845839f143e14cc243825108de05143158407040e0e0403385f51366088c463407780c2011c396804f007a029400d8077117214746ae407780c2011c3968671009e00f4391818310c6028c1078467059a14ac2c987a90279018601e804f00c2218c172800d1eee029439181830162165c03b81cd0092029c467843514be22e2053c061001a3ddc0588597009e00f40528723030601dc0e680490e5a19c443182e50036193c492843514be246203bc00d1eee02c42cb872d0ce200f4027806110c60b9405287230306006c0268077015a1474053899f01a22492053c00d11ad01de0d788dd0c9e224a030c03d009e003439180b10b26028c153820b00c201dc2818b7480ef0d6403080b1001a00f402787230b260a9c20087330c96028c107820b030607b412781d10e322ef2030c03d0a56013c25482830b260a9c00180b100c206bc4724071849e2392030c03d0a56013c254800d0e460a0c2c982a70006028c107820b00360b8c0588071125202fc5e18dcf0a060dd41b98dc51b963fec6e3404f803601c477d803d001a15c4200872d009e33ec36f404f859a11b403c8741009e37740d3804500ee2f72027c52b096e0b6201ec01b00e2164c030804f1df6029c28f800b007a14a433382d307f9029e02780711101013e027800d014e100439686e70ce21c8c00d8a9f00ce11b46f0838103060b2c0308f77016202cc31481010d8a3cd4639853320a6211432788328167003405384010e5a19c4391801b0cce060c47b40a7882e013c431800d08021ccc2f1872d0cba1c8c0c18061003602c410184f101f223d2027c59300c2003420087330bc61cb4338865d0e46060c65c801b01620a9c0018203009e20bc0d7882280c3006c03880611df6011c39685710dbe02dc1824061801a018454f84a90a4e164c05384c9173e140c1b783e308f638aa053c72300c21a1c29384a9050621bc79a8e4318e5018605d801b80c2029c39180c1050a02cc00d8467050a034c29382c707c60ecc5cf8f3705ad0306053859301820a7c08e85cd05be13041ea40c18182029c142801a8183029c39182850165006e0f4801a814f030405382570462068c16380c7053e360c17a830105860f52053c00d014e03342c984ff0182018405880c5034600f414f903f16320bcc02e8a0907a9033611981c104724142062c593001603060f1852b13ae03048008255179e02141eb40c18b26003403884ff0a56029c163812701620a9c4c88bbf1209029e0c280a6812f078c7844061812e01840c2809700c2029e14b83f0812f00341e94073856a297a027ce810c9e20d2008c245049e213a006c00d00e6013a006c00d00e2004409485290b1a0d4c06240739fea0034038801100e6025c333831b120a262c4bc8f970e5a40240538066812f00340388011019e01ce066809700e502f629584af03ba3fa429c823e812f12bc1198539200901ce0068071002241e4257859320c614cc0588071128633ec23a4011801a02f401e800d00e602f412c80470e5a19c4257801101aa22cc1388183059a077404b4011801a0044039826704ca0964023872d0ce2116c06082c9043a0b34138818304e502f6008800d0162037c18d80bd00e6004406f826308ca099c2b6858f001a01e4166874105e22f7206fc00d002214a42c982d3001500460398259008e1cb4338800d0162037c0088073060615b46c540df80e222047a588d4802301cc13382630ada)) (q (ReplayFast.packedGroup 6 0x68c5fd8063015b0224127834080bf30ac610813d15da017c0568c11185e30ac610813d15da04ac6118f01180a00fc5fd81c300c502b60448c21185604f45768efd1ee6095c16682268157045c00540a79f96002a04fc1090591025e00582a3006501e616384a5057d01de28d854300d340f43894039a04a002a019c00b011201dc01b84fd09f600cc6858063007237d403c8191132201a44a140798016022401c8df500ee00dc019806309f6235c4538069849e36341168003061213641b98dde8073018c0198d0b046236340e1823b000500de394800a8067002c01980771be613f46ee81a303da00dc6f880391bbe0e0c6ff83c7034e03e40b3817302e204646b98003055201a479586530d6e052c26c80a68073002c03b85891be613f401983731baa2d1401c81a70366108407e80fa807300b403b8def008601145e38c17010e103402a8655017d00de00580770b92162427e8033191a379401b842505f2145c0d34037834607b401980771bbe0e0c1e08315034e05440b3817303661ad46b9844d1db24222019c00b0e52002c03b84fd0066342c05b8033006e35cc119800300c6342c0e1822b1b1900de0f680331a1601dc651816b00c600dc001804d03860c246c68373013e37546ef822f00720c3c6e581e50ca6075201bc0330a560b347454033801601dc27e8c7d1bba068c03c802302ce05cc0b88d730066025c03140338112002c03b84fd1bba31f403c802302e2000c02681731ae605d40b381a3075207b465183731baa377c187809f0066079432981d51b96326417140339946027c0f68033006e2f1c60b821501ca03bc6c68c6919a6186c18b8dcb0792029e11e8df4813f028404f8c6901ca305a04bc1ed00ee328c5a28f271b1a08541178bc71b96021c01381d51eae015203cc0771bde328c02e8043008a2d146ea8bc7182e021c3a24077801601dc2c385a50b6616dc03c8efd1ee63c8c005808900ee2bac03c85871ee6342c77e8e470c0e37bc12b8ef302b6049420b8ed680f301e46f740779bde01dc03ccb45027a375203bc2ad1bbe37bc0958dd480d300847b081df1fa1019e04481a508e5013e04481a3016e069412b804f00f9018e0538089001601e43f085770ff201dc03185b7059a0b1c3e789e115ca30da031c07900ee1f8404b8063050a02943f684831015018e3f08577103a146c38f86ff00ce060c39c840b026e018a033c07905de019c40b874110160f741d0806904e5025e3f085770f9e147c38f8e8d012e207405b807d022a39da04bc08900161fe43f0857700ce205c28f86df0e26045c09c8e3680ef002c2c485a920de0b1c25280c700ee09a413f82890d8a1c8c046c089034602dc0d282571451018e40e851b1d92202c03e80890ff21f842bb85af0d1a1c7c746813f00c60b343f380970fd901f604481a3016e0694046407980ce205c2368109101601e428e805680f3002c236880b021216d47dd8aa1103e01e440e406780fa16a4081806720dd01f6005807d101602ac40e85210b8e1f8423382c9016e02b406a8158815b002c05585c7103a119c16480b71f8e038440f40ab8016045c053808900fa202c192857501c614743fc8de107020e6c366871b1c6e1f3c055873e80fb022400580ad0b8e14a403e8ead01660f3464987e70fc21fe439181831d0219d42f18e3713ee1f3a059c4651cb20eb477e8a9d062101f6044800b0fc2207464987e70a521fe428d80b10f9e3eb403e881e8163403c00540ad801605847e240a7882e2042051c417010b233c4ba80a3014e02b47c68325014a11b443d80b10b5216ac49284a5010902c6044893f049215dc2d789e10d4633dc73a806c815b02240518975127e233c2bb80ad07ca25644b48aab007a205a056c52d015a16a42d580d1124902b6044893f014a21ec1248391014e15dc2d789e10d4633dc5e9806c814f147c28e887b014a25a2051c975119e262c06c81f520e900f628e803c813317240054089854a002a025c00b055e07641f24047965604f46c3403d81c62f42006c6b7215d002e01e800b0096028c056800b001a21640a980a50906029a005c00b008e02b415980a280db15dc2d786790c9e2a340a187250cc21ce410480b9011201b416d868f0be9021608e852901320482006c1650a36003428e80a5014d01ee7a981711e41019e07c8113094a019a027cd0302522c42005c00b0a4e013a02bc32500ad01ce20f831080c3038c2a1404f815a042c030804f0096059406885a900f600f2030c10b0a3e0214039857501a216a413182c700c20af4167810b0096396c16081d30162030472840b18b52147c392866102090186058826303ee0182058c4a900150186005804b052e030406885a9021602cc058803500c102ce025800b018a0a5c060810101a20214039810b01a603a405940d38aea16a470c8e5107020b3c06983d4818b0404068808500e615d42d4800b021603143928e190bc60e0431585330fe2002c1c0813503a603442d4808500e615d414b80c50e4a1984085810581622e5403040858cce002c025808501a212a4088846b07ee106c6ac816280f30cc43f1400b80160b1c0af8105094a042403b826900f10416085800d0b52041401e4163804607ac7518514826f1ce408ac40d02b1006e74e801a8217012c02340c580960312074c2c701a2) (ReplayFast.packedGroup 6 0xc4420b80cb011201940038b2281af14b428040cb846608e40bc82bb0009019619280d901122dac5918b17024a0624032852f10bd005601980bf082e0052050c18d020e048c5844015801200cc00080f30622003400a810501d202b40738005006603cc15482c7031a048c05080c9020e32cc09e8b0881932bec09e8c78814331c415482c7020e06340918ca8802b00cc000800901e6005403580a11c363804064812501f1028603580a11c1e04f45a740a1819203640694089827a388468e4015800200cc00480f3001a03a4188850109ba138400a4077819625e2022c045011d01be5a983931aa5011606c832500ed005600681d9058e06340848b0d0a1d00360048001006602e401980f316de38bc09e8e1e8013018c20b8001006603cc0048015000200340378b23055202ac59a81c3162e01142f28c7d1bba068c1d4816702e62d4c08f8b2904f62b8a037c231009a00241178e8880130054000800d0066022459180bf01ce03c457d8b0f00d62d3c064827d02222dbc0358b4f04fa02ac069814100aa013406881ed035a2d4c19983310652035c0048619014217dc584806f023e2b8a088c0711669022600080f300650056000803301e60004006822d002901c60448070821f02243e3401181120042005c2af0015042e09d800a820b3ab4005410381120692080c089076103f6044821681f72bac00540f981120b42077c9f7001503b6785800a81d3022456b40e58e1a002a069c08920f103460448928819302245b140c7a08e002a062c2ff0015030e57e800a8183181c00540bf8546002a05dc5a3001502e62d0800a8167171c00540ad8b3e002a054c58b0015025e2c3800a812b0224470408f811224e2043c089125d020e044893280ef0224498406b81120b8a02fc089114d016e27b800a80ab13ec005404d8112095a021c0890fe900fe27e800a80771694005402d8112214a015c08911c5009e04488e4804b02244a140238112251200fc08910790076044890c802b02ac8278b17166a02b411982cd1aa10036006805106fd0036005800d000200cc00a82a30016022427e80330b3e039c078801f1a6a313c6618257011e05040118261003a00ac02a85eb0bee002c04780330b420094097813104320632012c1ed0049008e0448d3504ae07b40478023042a2ecc013860f00a9008e0448d3504ae023c024801d005601542f485eb1dee3bfc2fb802d045e008a016c1ed041a00960358bb28047353c2b681ed1a523f440b590af03aa322c2268451046238a46b1401f801613ec27e80330b3e0124116904f046608ec12382391a06317c63f8dbf00563fe402a85e9040e18941e58daf063e36ea00eccf3045a340a00ac00d0002018c00a800b0112071427d84fd006616842cf801d012e0c2c078801f0a36033c2a187130e3a1c0c3518a91097e2244250852b0152008c6c2804518fa0cec1d48123039d008e044830b03da071468e8cbb010617a477f810f0bce33e40f1833a803f3a54447401d8112095c0d18d02802b018c0e28033001a2a9c14c800b09f613f44c8800b09fa06bc1518904801b02e420b805106fe002c006801d003e0244028800109f60c440128d5319e600b46d485eb0bee002c01980f11986039c627802d1ac2168406180c91f0620041938a031766353c124812f023e04c411e81b916e6008c0c68d67078a0c641088014804b002c01982a30381007e0058091006607246908cf31a2a13ec11c802d0382344c13c8291188a053460f8054803b00340288001006603c4188801d039234746798d1519761ffc0bd8d1e803b002c044805100020dfc27d8311006603c407382a3001a0244120805b0bd617bc2fb86370c66007411d8239019a30dc0bd8e0f1c2202ec664401d82ce008400e80190002354c6798a51189e330c6b0802d12163e0c193815717663ecc08f819903362dcc00f83a9007500360288001006602ac2f2904f01e2354c66183111ac21ffc17c8d628003002c02f8c2f09fa02cc03b8087182200040068aed034e010c1668063038e30141198e60801b002c000807700be30bc27e8f388003002c0008c25010e304403b80b300be30bc27e8033185616842cf81b302e205cc6028c09009a0094576837301ea02fc6118c2117ea30b480d8095028a0f1c006402580ee05cc6048171180a021c60880b303da017c0128c208003021c6088077007e2bb40008171180a02e60e38062804b071c048802d017236a2000c00b00be30bc27e8077007e2bb40438c1101220e0405981ed034e00940218c2100023ebc32d85f91dee015201fc00b00ee017c61784fd007e069c02f8c2f06e6308c1e080c11db201dc05981ed02ce05cc0eb8c088183017c61783731846308475b8c2a817f23c429582c9059a0e9c18940878016022403b805f185e13ec1168c050166084c10584fd006608c46188c7d010e2bb41b9803f184608bc7c382a309b224a460e408780ee02cc10a800100be320c043805500ee08b460280b3041630240f680b98bd23bfc087407797f602e40318c11082e27c405f819100ee231205fc00b00be30bc27d8231186213f44c8822d180a071426c8aed06e6308a05cc06317f6017c6178033185607240e18aed180a0dcc6118c2101ea03b45fa8be7012a08ec0a089c3186102ce044800b00be30bc27e82571822))) (q (q (ReplayFast.packedGroup 6 0x60c3a040298b5216ac0a482931135009e20b802701b22312013c417118a009c09280b1119d009e003800304a641ec1f48e1a80432e846f3808a802f01540034011849e017a003c2fd082e018c003805f049e23142ba80191126235428d801120be226a008c417000e018c46a80270a36004402f88c5005214cc03480f68023018c003805f049e16ac44d82fd011a00a41188a82800f0bf4003808d0b5615342d48063079e249c0f18029047a01e2003c0631c2e00e40318017006e00840068011056200640128881049e1a2c54682cf01a633ec0038abf0bca1d0201cc063002e00640c180b703220094127874119f600cc31c4037802e00440318019004e00c40c18191004a118c019c2cf00b2034a018c063035e096c50a86490396093c8058024804f040c0184017807202ac013801101fe251c00c81c1002e04cc06e8032802f105c042800507ca38bc6b28125002d00ce8138027807201340818dc10156105c0088063010a105c09282b110e10046008801900c601c42d685ab11ba0bf404689050052026c5be40118032018c70b89050022147c28e883b014a23ba008c01900c600e470b8905120601c42bb84a90032018c0138a0517a223bc0088138806302dc080402f8272038c043402998de14ac16281e31d1208bc7a940038172000a006c417000600dc006805501ea0c442738031006600bc0148045165e04a46d1402f9aa604a458f4029800600c400680f5006e010c017802916a614ec5ac4029800600cc018800d00aa03d401b831109a6024409481c7000200a40298ff70bd203ac7378ec118e2053c0db8f6b1c3a3804039810d05d100ce0018031001a015407a803700b6010c18884e7005e2d546aa803b0066071c6d2403b8006003407a80370622139c02240318006003402a80f5006e016c021831109ce00ec0188047028e011459b4047800600c4006805b00aa010c01d80f5006e0c442738db9008b013411780bc8063003402d8055008600dc0188001081a01da021c003001a02e41298003006e003402a80f500b6013a01dc17f049e011201bc00d00aa05841f6400d812e02ec01b85b300760314006403b812e12bc2074037800603d401b835306f900de04b80bb01660fb400180f5009a040c6e08dbd02522ce2019c17f1c4500be02a84e100e9006605f8002802b092412787be802300fc7cc400d8b6e16cc1198014801300443e582490085000e031800d0012019400c841701da08b4001802f11ae25ec4c88191025a103483a402f835e00bc1178294805f224c009890480330024006806504622a5c02681ed00c637dc01f80c30b66006400180211bf206b41b98f0f168e082c10a8d7503fe2f22010c8d71c2e2642004c09901460fb4004400d80c6003404b80fb0182015401d80b30146105c010824f004a023c06c81251bad008600680c100aa025c01d80b3082e028c07d80631b1e29a40928088801b018c00680230042093c6c7802f1b122a740238efd0c7a0ebc23f8032805f04ac6c34021806e003446b802300c600fc4c8824f0a3629a45bd400d806e003401f806700c601ec00181af0042014403780a9007601740178f21046a0a52017c063000606bc028806f18fa3f0a010c021001a00fc033806300f601fc11b802f01622f3c050402f879a0c42010c00d007e019c031807b000606bc1b9836f122600cc63e809901021bac0578c991e86031a006c07b00c600bc010800d006602641f6407b847608cc0568233018616dc2d9803f00f6019a056cc730a0101be4498905001e009a017c0630a023bf40568e97082e0264017808500de040c09c8b730a3e299454740ad9dba00cc04c80048103233c009898a80ff000c03f808081430fac019407f80fe13646134067834602dc033406f809a040c534406580aa0302010cfe31ee63a5a00cc5b7046601f400ac22d00f500360188129167d002609c8032800f008400c83d4800b04e40514001814e0054000803301e60c4400680e500c6001c2738065082e146400288cf12ea0024562838480cb2d4c6a9806f038e03f46d14009800a25d40048033000203cc00680e5000e016c28c88cf017e036409e88fd13762b82002c03300120004079800d01ca02b403180f100ca032c20b808f01ae04f44dd8b0f09022db40398005000e016c4bc826101aa037c58b8ed7032214c44584005801200cc00080f3001a039405683110196035c09e80f1161e12045b6807300ca105c04789bb01ce0324031800500b625e413080d501be2c5c76b81910dd622c2002c03301ca02b405f800505520b1c05040d7819600cc00080f3001a0394056806301e20c4467084811c3a01cc00a800700b6139c130806e8197105c032800d01ca018c06580070029032e562805b01130a6c4bc4065801200cc00080f3001a0394031812516d60c4470d8015000e139c5c380fd0111001e00485b301ca001c03280cb082e035c3eb40cb882e01940038009006616cc07280bf0196035e280852f1c360134092810f1b45032e28c87e515562b82032c007001216cc07280d7082e149c0bf40078066000400480f30b8202fc2d980e5015a032c19c8065000e02244678b6b1646105c09288c1035e2232065c0f301960c42032c03301e616cc072833900dd001e0048033000203cc2d980e501ae0ce405680bf0b82) (ReplayFast.packedGroup 5 0x4e4004801512da0f94562803c8013000c003805b0002028c09c8013024a034403583ed1c1d000e00485a900060232004c027004a00840318009001a00440028577049e00f401481a3009a02dc4408cb70a3e01b44f04029816a2afc4b54027804a018c00880050aee00f40c38881003a25aa012c0111c2e018a004c011000a018c004851b02360f3409c80a70049000e001809e804b105c4ba401f80062e2200ec00304a500560018f448027105c4bd4009882e25e2002c063082e000c00380250a36001404780010022064400980d900aa11b414f801d059201340d1800900823412009c0030022009400380050002111c0098055053e0072009c011004a001428d819109861c2c33c8021001a004c0c88277016a2afa009c00300420034012851b00220644261870b0cf219942238005072201340d1827700260a7c00f4013882e023c12282091a0a32dc092815c800b105c012808f000a0364008907700c5001620b8007011e0004008805500c602740414001800a004c01280190006005476a841700c602ac0028015014a000404a808f0a3a119c08480570055000620b80a50a5e02ac166808f09a609e40d7812701de00bc1f280011ac210346a940058006004400a80630032009c29784d3059a0294093802901de2e2408485a9015606bc2bb803d082e0f94051800512c604946b040298022005403180270aee000c05280ab003223bc01e85a9013d009e00c801100c6005400989050062118c0c18032802b0064001804d00c6004c26980110aee040c00a80ab004e20ec01681af049a21147a280cd10ce28fc01e40278006018c0088013002a02ac081804d03121bec28f885911ba3d14293803511de012c0718a7a802b220437d89048007000c00340138022004c031401180c60044003802700b6235a008c01100be093c0038015004e00fc014822d0476370a014c00700be093c26980110a0200a469b81af0032224a014c231045631ca00ac00700be093c2698011002a14cc46a803f0a4e12a46f08c73153a08cc7f48d3709b236b2010c501000d0046008802103061c8c013c01511a90046003801511aa017c02d801111ae0064449824d050a226a010c833000e005401088cf082e231446a803f02490086010801500b62352010c47d00be090c00a88d511ae042c4498e310c92193432e871d02a9005625c8007004e005402a808d016e038446b40158ca2036402f8027002a12e403e80b71066033c0948020804f00a4003802700aa017c46b84bd0e161c0c351871301ee14cc78382cf1d12087c44d4029882e001c00188c5066222e4014802700aa235c251851b19ba)) (q (ReplayFast.packedGroup 3 0x4400280090026146c031807d03220074209896c8013001c4c84005800e26440048063000e004400280490a36026c08d869d0e26024c7838c5301ee050c24283bf0685002600380050006001c0318017002200040078990800f02ac001c003000e016c00080230006002407780150016000c003805b0002036c0068882802b0064001800700b60004483400d80060044031800b049e001c02d80011e8225b433a85e300c1002e0018063049e0064004800700b60004296800d009a006c1ab800b01a201ac6cd8d9702563652006c00908ca000c166801e80130064001800700b6004403185770002008c00980a3024a) (ReplayFast.packedGroup 0 0xc00b8001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29284 : (runProg 6 (evenMask 217) (s29284,get4 s29284 0) p29284).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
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
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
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
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [57] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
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
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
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
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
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
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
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
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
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
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h63 h64 h76 h78 h84 h87 h90 h98 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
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
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29284 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5132 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1097 u30 30),Z6247,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7097 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3382,(R Z7771 u98 98),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z5302 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1363 u28 28),(R Z6526 u52 52),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2461,Z7314,Z2461,Z2461⟩,Z3579⟩,⟨⟨Z599,Z5492,Z599,Z599⟩,⟨Z1652,Z6767,Z1652,Z1652⟩,⟨(R (R Z2715 u84 84) u120 120),Z7515,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3775⟩,⟨⟨Z859,(R (R Z5827 u63 63) u127 127),Z859,Z859⟩,⟨Z1871,(R Z6891 u28 28),Z1871,Z1871⟩,⟨(R u57 Z3020 57),(R Z7676 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1124,(R Z6342 u52 52),Z1124,Z1124⟩,⟨(R u107 Z2230 107),(R Z7147 u98 98),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3430,(R (R (R Z7813 u52 52) u98 98) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z398 1),(R Z5346 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u76 Z1426 76),Z6579,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2507,(R Z7356 u28 28),Z2507,Z2507⟩,Z3617⟩,⟨⟨(R u78 Z684 78),Z5559,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1704 65),Z6812,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2789 62),(R Z7559 u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3835⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5966,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1950 u46 46),Z6921,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z3115,(R Z7706 u98 98),Z3115,Z3115⟩,Z4563⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5227,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1182,(R Z6409 u28 28),Z1182,Z1182⟩,⟨Z2295,Z7204,Z2295,Z2295⟩,Z3501⟩,⟨⟨(R (R Z466 u12 12) u14 14),(R Z5377 u90 90),(R (R Z466 u12 12) u14 14),(R (R Z466 u12 12) u14 14)⟩,⟨(R Z1498 u125 125),(R Z6666 u52 52),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2585,Z7417,Z2585,Z2585⟩,Z3663⟩,⟨⟨(R u7 Z710 7),Z5641,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1766,(R Z6841 u28 28),Z1766,Z1766⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z7591 u28 28),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,Z3875⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6026,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1990 7),(R Z6990 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3208 126),(R (R Z7728 u52 52) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5262,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),Z6471,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z7244 u108 108),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3531⟩,⟨⟨(R u107 Z535 107),Z5432,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u87 Z1590 87),Z6725,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2645,(R Z7463 u98 98),Z2645,Z2645⟩,Z3729⟩,⟨⟨(R u78 (R u76 Z797 76) 78),(R (R Z5707 u63 63) u127 127),(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨Z1823,Z6869,Z1823,Z1823⟩,⟨(R u121 Z2953 121),(R Z7623 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4223⟩,⟨⟨(R u117 Z1056 117),Z6101,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2052,Z7042,Z2052,Z2052⟩,⟨Z3333,(R (R Z7750 u28 28) u108 108),Z3333,Z3333⟩,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5143 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1102 u30 30),Z6271,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2140,Z7113,Z2140,Z2140⟩,⟨Z3388,Z7784,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z336 7),(R Z5314 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1369,(R (R Z6539 u28 28) u98 98),Z1369,Z1369⟩,⟨(R (R Z2477 u46 46) u64 64),Z7326,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3594⟩,⟨⟨(R Z621 u14 14),(R (R Z5508 u63 63) u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1657,Z6774,Z1657,Z1657⟩,⟨(R u117 Z2755 117),(R Z7525 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3782⟩,⟨⟨Z875,Z5841,Z875,Z875⟩,⟨(R u117 Z1903 117),Z6895,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7690 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4397⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5197 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,Z6359,Z1128,Z1128⟩,⟨(R (R u107 Z2237 107) u108 108),Z7162,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3446,Z7836,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z422 65),(R Z5353 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R Z6610 u98 98),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7372 u98 98),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3632⟩,⟨⟨(R u78 Z689 78),(R (R Z5580 u63 63) u127 127),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1720,Z6824,Z1720,Z1720⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7573,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3854⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5986,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1960,Z6940,Z1960,Z1960⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7712,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4623⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5239,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u56 Z1197 56),(R Z6418 u98 98),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2320 u46 46),Z7216,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3509⟩,⟨⟨(R u78 (R u76 Z477 76) 78),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨(R u126 Z1541 126),(R Z6682 u52 52),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2607 u98 98),Z7435,(R Z2607 u98 98),(R Z2607 u98 98)⟩,Z3672⟩,⟨⟨(R u7 Z719 7),Z5653,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1788,(R (R Z6846 u28 28) u52 52),Z1788,Z1788⟩,⟨(R u57 Z2940 57),(R (R Z7595 u28 28) u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3879⟩,⟨⟨Z982,Z6037,Z982,Z982⟩,⟨(R u7 Z1996 7),(R (R Z6997 u28 28) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3303 126),(R Z7735 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z5067 u84 84)⟩⟩,⟨⟨⟨Z247,Z5269,Z247,Z247⟩,⟨(R u121 Z1279 121),(R Z6495 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2391 126),(R Z7252 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3546⟩,⟨⟨(R u76 Z577 76),Z5447,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6737,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2655,Z7478,Z2655,Z2655⟩,Z3737⟩,⟨⟨(R u1 Z814 1),(R (R Z5737 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,Z6873,Z1831,Z1831⟩,⟨(R u121 Z2961 121),(R (R Z7628 u52 52) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),Z6126,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z7052,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3351,(R Z7756 u28 28),Z3351,Z3351⟩,(R Z5102 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1112,Z6306,Z1112,Z1112⟩,⟨(R Z2159 u46 46),Z7123,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3415,Z7788,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z340 7),(R Z5322 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1375,(R Z6547 u28 28),Z1375,Z1375⟩,⟨Z2489,(R Z7335 u98 98),Z2489,Z2489⟩,Z3608⟩,⟨⟨(R u78 Z631 78),(R (R Z5531 u63 63) u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u1 Z1666 1),Z6795,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7533,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3824⟩,⟨⟨Z879,(R (R Z5856 u63 63) u127 127),Z879,Z879⟩,⟨Z1924,(R Z6899 u52 52),Z1924,Z1924⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7695 u28 28) u52 52),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5206 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z6377,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u107 Z2241 107),Z7166,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3471⟩,⟨⟨(R u65 Z431 65),(R Z5363 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1470 u30 30),(R (R Z6622 u52 52) u98 98),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2547 121),(R Z7386 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3641⟩,⟨⟨(R u78 Z696 78),Z5602,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1729,Z6832,Z1729,Z1729⟩,⟨(R u126 Z2818 126),Z7581,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3861⟩,⟨⟨(R Z938 u23 23),Z6002,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1973 u98 98),Z6965,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u126 Z3200 126),(R Z7719 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,Z5245,Z141,Z141⟩,⟨(R u56 Z1201 56),Z6431,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2339,(R Z7223 u108 108),Z2339,Z2339⟩,Z3519⟩,⟨⟨(R Z514 u12 12),(R Z5403 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1554,(R Z6698 u108 108),Z1554,Z1554⟩,⟨(R Z2612 u98 98),(R Z7447 u28 28),(R Z2612 u98 98),(R Z2612 u98 98)⟩,Z3691⟩,⟨⟨(R u7 Z725 7),Z5670,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1793 107),(R Z6856 u98 98),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u57 Z2944 57),(R Z7606 u98 98),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4151 u84 84)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z6058,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2032,Z7016,Z2032,Z2032⟩,⟨Z3318,(R (R Z7741 u28 28) u98 98),Z3318,Z3318⟩,(R (R Z5074 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z271 u14 14),(R (R Z5276 u63 63) u127 127),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6507,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2403,(R Z7267 u98 98),Z2403,Z2403⟩,Z3564⟩,⟨⟨(R u76 Z584 76),Z5466,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1638,Z6750,Z1638,Z1638⟩,⟨Z2661,Z7495,Z2661,Z2661⟩,Z3750⟩,⟨⟨(R u65 Z840 65),(R (R Z5767 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1851,(R (R Z6879 u52 52) u108 108),Z1851,Z1851⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7646 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4275 u90 90)⟩,⟨⟨Z1079,Z6151,Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z7062,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3357,(R Z7760 u28 28),Z3357,Z3357⟩,(R Z5120 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5178 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1118,Z6327,Z1118,Z1118⟩,⟨(R (R Z2186 u98 98) u108 108),(R (R Z7135 u28 28) u52 52),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3424,(R (R Z7806 u52 52) u98 98),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z344 7),(R Z5335 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,(R (R Z6562 u28 28) u52 52),Z1390,Z1390⟩,⟨(R Z2502 u108 108),(R Z7343 u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3613⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5541 u63 63) u127 127),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u65 Z1698 65),(R Z6804 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2772,Z7552,Z2772,Z2772⟩,Z3830⟩,⟨⟨Z885,Z5958,Z885,Z885⟩,⟨Z1937,Z6906,Z1937,Z1937⟩,⟨(R (R Z3094 u28 28) u64 64),Z7699,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4523⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5212,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z6394 u52 52),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2259,Z7182,Z2259,Z2259⟩,Z3491⟩,⟨⟨Z460,(R (R (R Z5372 u63 63) u90 90) u127 127),Z460,Z460⟩,⟨Z1487,(R Z6646 u52 52),Z1487,Z1487⟩,⟨Z2560,Z7405,Z2560,Z2560⟩,Z3647⟩,⟨⟨(R u78 Z702 78),(R (R Z5616 u63 63) u127 127),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1736,(R Z6837 u52 52),Z1736,Z1736⟩,⟨(R u117 (R u87 Z2864 87) 117),(R Z7586 u52 52),(R u117 (R u87 Z2864 87) 117),(R u117 (R u87 Z2864 87) 117)⟩,Z3866⟩,⟨⟨(R Z943 u23 23),Z6010,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u7 Z1981 7),(R Z6978 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3204 126),(R Z7723 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5256,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1235,Z6450,Z1235,Z1235⟩,⟨(R Z2346 u125 125),(R Z7240 u98 98),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3525⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5417 u63 63) u90 90) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1578 u23 23) u63 63),Z6714,(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨Z2632,Z7455,Z2632,Z2632⟩,Z3713⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R (R Z5692 u63 63) u127 127),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1818,(R Z6862 u98 98),Z1818,Z1818⟩,⟨(R u57 Z2948 57),Z7618,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4195⟩,⟨⟨(R (R Z1047 u23 23) u53 53),Z6079,(R (R Z1047 u23 23) u53 53),(R (R Z1047 u23 23) u53 53)⟩,⟨Z2041,(R (R Z7032 u52 52) u108 108),Z2041,Z2041⟩,⟨Z3323,(R (R (R Z7746 u28 28) u52 52) u98 98),Z3323,Z3323⟩,(R (R Z5081 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u78 Z293 78),Z5296,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1341,Z6514,Z1341,Z1341⟩,⟨(R u107 Z2428 107),(R Z7283 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3570⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R Z5472 u63 63) u127 127),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1643,Z6758,Z1643,Z1643⟩,⟨Z2695,Z7507,Z2695,Z2695⟩,Z3757⟩,⟨⟨(R u65 Z851 65),(R (R Z5778 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1866 u98 98) u108 108),Z6887,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7654,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4307 u90 90)⟩,⟨⟨Z1086,Z6182,Z1086,Z1086⟩,⟨(R u121 Z2115 121),Z7089,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3375,(R (R Z7765 u28 28) u108 108),Z3375,Z3375⟩,(R (R (R Z5126 u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1098 u30 30),(R Z6254 u28 28),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7101,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3384,Z7776,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5306 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1364 u28 28),(R Z6527 u52 52),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2463,Z7321,Z2463,Z2463⟩,Z3589⟩,⟨⟨Z611,(R (R Z5493 u63 63) u127 127),Z611,Z611⟩,⟨Z1653,Z6768,Z1653,Z1653⟩,⟨(R (R Z2717 u84 84) u120 120),Z7517,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3776⟩,⟨⟨Z864,(R (R Z5831 u63 63) u127 127),Z864,Z864⟩,⟨Z1893,Z6892,Z1893,Z1893⟩,⟨(R u57 Z3022 57),Z7677,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4379⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5193 u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1125,Z6350,Z1125,Z1125⟩,⟨(R u107 Z2232 107),Z7153,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3441,(R (R Z7814 u98 98) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z405 1),(R Z5347 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u76 Z1430 76),(R Z6594 u52 52),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2509 57),(R Z7357 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3619⟩,⟨⟨(R u78 Z685 78),(R (R Z5565 u63 63) u127 127),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1706 u98 98),Z6813,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u62 Z2790 62),(R (R Z7562 u52 52) u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3837⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5970,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1953,(R Z6922 u28 28),Z1953,Z1953⟩,⟨(R Z3118 u108 108),(R Z7707 u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩,Z4567⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5229,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,(R Z6410 u28 28),Z1193,Z1193⟩,⟨Z2310,Z7209,Z2310,Z2310⟩,Z3503⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R Z5380 u90 90),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨(R u126 Z1530 126),(R Z6674 u108 108),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2586 u52 52),Z7418,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3665⟩,⟨⟨(R u7 Z713 7),(R (R Z5642 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1768,(R Z6842 u28 28),Z1768,Z1768⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z7592 u28 28),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,Z3876⟩,⟨⟨Z971,Z6029,Z971,Z971⟩,⟨(R u7 Z1992 7),(R Z6992 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3209 126),(R Z7729 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z5061 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5263,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1274 121),(R Z6486 u52 52),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2386 126),(R Z7246 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3533⟩,⟨⟨(R u76 Z573 76),Z5436,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1602 u79 79) u127 127),Z6726,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2646,Z7468,Z2646,Z2646⟩,Z3732⟩,⟨⟨(R u78 Z800 78),(R (R Z5716 u63 63) u127 127),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1825,(R Z6870 u108 108),Z1825,Z1825⟩,⟨(R u121 Z2955 121),Z7624,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4227⟩,⟨⟨(R u117 Z1058 117),Z6102,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2067,(R Z7045 u98 98),Z2067,Z2067⟩,⟨Z3335,(R (R Z7752 u28 28) u52 52),Z3335,Z3335⟩,(R Z5088 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1103,(R Z6286 u52 52),Z1103,Z1103⟩,⟨Z2145,(R Z7120 u98 98),Z2145,Z2145⟩,⟨Z3390,(R Z7785 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z337 7),(R Z5316 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1370,(R Z6542 u28 28),Z1370,Z1370⟩,⟨(R (R Z2480 u46 46) u64 64),Z7327,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3595⟩,⟨⟨(R Z623 u14 14),Z5509,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1658,(R Z6775 u108 108),Z1658,Z1658⟩,⟨(R u117 Z2761 117),(R Z7526 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3783⟩,⟨⟨Z876,(R (R Z5842 u63 63) u127 127),Z876,Z876⟩,⟨(R u117 Z1905 117),Z6896,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z3048 121),(R Z7691 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4399⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5201 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z6362 u28 28),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z7163 u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3447,(R (R Z7838 u52 52) u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z424 65),(R Z5356 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R Z6611 u98 98),Z1461,Z1461⟩,⟨(R u121 Z2541 121),Z7377,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3633⟩,⟨⟨(R u78 Z692 78),(R (R Z5586 u63 63) u127 127),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1723,(R Z6829 u28 28),Z1723,Z1723⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7578 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3858⟩,⟨⟨Z917,(R Z5990 u28 28),Z917,Z917⟩,⟨Z1966,Z6953,Z1966,Z1966⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7713,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4627⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5240,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u56 Z1198 56),Z6422,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2332,(R Z7217 u28 28),Z2332,Z2332⟩,Z3512⟩,⟨⟨(R u78 (R u76 Z479 76) 78),(R Z5397 u90 90),(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6686,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2608,Z7438,Z2608,Z2608⟩,Z3675⟩,⟨⟨(R u7 Z720 7),(R (R Z5662 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1789 u43 43),(R Z6847 u28 28),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2941 57),(R Z7596 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3881⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z6039,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1997 7),(R (R Z6999 u28 28) u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3306 126),(R Z7736 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R Z268 u14 14),Z5270,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u121 Z1280 121),(R Z6502 u98 98),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R Z7255 u28 28) u52 52),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3547⟩,⟨⟨(R u76 Z578 76),Z5452,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6742,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2658,(R (R Z7484 u52 52) u108 108),Z2658,Z2658⟩,Z3738⟩,⟨⟨(R u1 Z817 1),(R (R Z5742 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,(R Z6874 u108 108),Z1833,Z1833⟩,⟨(R u121 Z2962 121),(R Z7633 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4255 u90 90)⟩,⟨⟨(R u117 Z1067 117),(R Z6130 u28 28),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z7054,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z3352,(R (R Z7757 u28 28) u52 52),Z3352,Z3352⟩,(R Z5110 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1113,(R Z6310 u28 28),Z1113,Z1113⟩,⟨(R Z2162 u46 46),(R Z7126 u52 52),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3417,(R (R Z7792 u52 52) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1376,(R Z6550 u28 28),Z1376,Z1376⟩,⟨Z2495,Z7337,Z2495,Z2495⟩,Z3609⟩,⟨⟨(R u78 Z632 78),Z5532,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u1 Z1668 1),(R Z6796 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7534,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3827⟩,⟨⟨Z880,(R (R Z5862 u63 63) u127 127),Z880,Z880⟩,⟨Z1925,Z6900,Z1925,Z1925⟩,⟨Z3071,(R Z7696 u28 28),Z3071,Z3071⟩,Z4473⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z6379,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2253,(R (R Z7168 u52 52) u108 108),Z2253,Z2253⟩,Z3472⟩,⟨⟨Z436,(R Z5367 u90 90),Z436,Z436⟩,⟨(R Z1472 u30 30),(R Z6626 u98 98),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2548 121),(R Z7388 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3642⟩,⟨⟨(R u78 Z699 78),Z5603,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1732,Z6833,Z1732,Z1732⟩,⟨Z2825,Z7582,Z2825,Z2825⟩,Z3862⟩,⟨⟨(R Z940 u23 23),Z6005,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1974,Z6966,Z1974,Z1974⟩,⟨(R u126 Z3201 126),Z7720,(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4685⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5246 u63 63) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1203 u23 23),(R Z6434 u108 108),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R Z2342 u125 125),Z7232,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3521⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5406 u90 90),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1565,(R Z6702 u52 52),Z1565,Z1565⟩,⟨Z2613,(R Z7448 u28 28),Z2613,Z2613⟩,Z3696⟩,⟨⟨Z758,(R (R Z5671 u63 63) u127 127),Z758,Z758⟩,⟨(R u107 Z1799 107),(R Z6858 u98 98),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u57 Z2945 57),(R Z7607 u98 98),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4167 u84 84)⟩,⟨⟨Z1023,(R Z6062 u28 28),Z1023,Z1023⟩,⟨Z2035,Z7022,Z2035,Z2035⟩,⟨Z3319,(R (R Z7742 u28 28) u98 98),Z3319,Z3319⟩,(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u78 Z290 78),Z5285,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6509,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2423 u43 43),Z7272,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3566⟩,⟨⟨(R u76 Z586 76),Z5467,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1639,Z6751,Z1639,Z1639⟩,⟨Z2663,Z7496,Z2663,Z2663⟩,Z3752⟩,⟨⟨(R u65 Z843 65),Z5768,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1854,Z6884,Z1854,Z1854⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7647 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4283 u90 90)⟩,⟨⟨Z1080,(R Z6162 u52 52),Z1080,Z1080⟩,⟨(R u57 Z2091 57),Z7076,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3359,(R (R Z7761 u28 28) u52 52),Z3359,Z3359⟩,(R Z5121 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5181 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1119,Z6330,Z1119,Z1119⟩,⟨(R Z2187 u98 98),Z7139,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3425,(R (R Z7808 u98 98) u108 108),Z3425,Z3425⟩⟩,⟨⟨Z387,(R (R (R Z5339 u63 63) u90 90) u127 127),Z387,Z387⟩,⟨Z1391,(R Z6566 u28 28),Z1391,Z1391⟩,⟨(R Z2503 u108 108),(R Z7345 u98 98),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3614⟩,⟨⟨(R u78 Z679 78),Z5543,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1700 65),Z6807,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7553 u108 108),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3831⟩,⟨⟨Z887,Z5961,Z887,Z887⟩,⟨(R Z1945 u46 46),Z6911,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7701 u108 108),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,Z4531⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5221 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z6398,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R (R Z2264 u12 12) u43 43),Z7191,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3495⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z5374 u90 90),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R Z1495 u125 125),Z6650,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2579,Z7406,Z2579,Z2579⟩,Z3649⟩,⟨⟨(R u78 Z703 78),(R (R Z5631 u63 63) u127 127),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1737,Z6838,Z1737,Z1737⟩,⟨(R u56 Z2888 56),(R Z7588 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z3868⟩,⟨⟨(R u87 Z954 87),Z6011,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u7 Z1984 7),(R Z6980 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3205 126),Z7724,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5257 u63 63) u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u57 Z1239 57),Z6466,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2377 126),Z7241,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3527⟩,⟨⟨(R u76 Z522 76),Z5425,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1579 u23 23) u63 63),Z6715,(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨(R Z2635 u52 52),Z7456,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3715⟩,⟨⟨(R Z783 u12 12),Z5696,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1819,Z6863,Z1819,Z1819⟩,⟨(R u121 Z2949 121),(R Z7619 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4199⟩,⟨⟨(R (R Z1049 u23 23) u53 53),Z6082,(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨(R u56 Z2042 56),Z7037,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3325,(R (R Z7747 u28 28) u98 98),Z3325,Z3325⟩,(R (R Z5082 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5297 u63 63) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1355,Z6515,Z1355,Z1355⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R Z7288 u52 52) u108 108),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3572⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R Z5487 u63 63) u127 127),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1646,Z6759,Z1646,Z1646⟩,⟨Z2700,(R Z7510 u52 52),Z2700,Z2700⟩,Z3760⟩,⟨⟨(R u65 Z853 65),(R (R Z5782 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1867 u98 98),Z6888,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7661 u98 98),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4309 u63 63) u90 90) u127 127)⟩,⟨⟨Z1088,Z6190,Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z7090,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3376,(R (R Z7766 u28 28) u52 52),Z3376,Z3376⟩,(R Z5127 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5138 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1100 u30 30),Z6269,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2126 121),Z7102,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,Z7782,Z3385,Z3385⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5312 u63 63) u127 127),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R Z1365 u28 28),Z6530,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2472,(R Z7322 u28 28),Z2472,Z2472⟩,Z3591⟩,⟨⟨Z615,(R (R Z5498 u63 63) u127 127),Z615,Z615⟩,⟨Z1655,(R Z6771 u98 98),Z1655,Z1655⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7518 u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3778⟩,⟨⟨Z866,(R (R Z5837 u63 63) u127 127),Z866,Z866⟩,⟨(R Z1894 u53 53),(R Z6893 u98 98),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z3033 57),(R Z7688 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4383⟩⟩,⟨⟨⟨Z35,(R Z5195 u90 90),Z35,Z35⟩,⟨Z1126,Z6354,Z1126,Z1126⟩,⟨(R u107 Z2233 107),Z7158,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3443,(R Z7821 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z418 65),(R Z5350 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u76 Z1439 76),(R Z6602 u98 98),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2521 57),Z7364,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3620⟩,⟨⟨(R u78 Z686 78),(R (R Z5571 u63 63) u127 127),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1713,(R Z6816 u52 52),Z1713,Z1713⟩,⟨(R u62 Z2792 62),(R Z7568 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3839⟩,⟨⟨(R Z913 u84 84),Z5974,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1954,Z6926,Z1954,Z1954⟩,⟨(R Z3120 u108 108),(R (R Z7708 u98 98) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R Z4585 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5234 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 Z1195 56),(R Z6411 u28 28),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2316 u46 46),Z7210,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3505⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1535 126),(R Z6675 u108 108),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2590,Z7428,Z2590,Z2590⟩,Z3668⟩,⟨⟨(R u7 Z714 7),(R (R Z5646 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1777,(R Z6843 u28 28),Z1777,Z1777⟩,⟨(R u57 Z2938 57),(R (R Z7593 u28 28) u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3877⟩,⟨⟨Z973,Z6030,Z973,Z973⟩,⟨(R u7 Z1993 7),(R Z6995 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R (R Z7733 u28 28) u98 98),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5266,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1276 121),(R Z6493 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2388 126),Z7247,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3534⟩,⟨⟨(R u76 Z574 76),(R (R Z5442 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1606,Z6731,Z1606,Z1606⟩,⟨Z2647,Z7474,Z2647,Z2647⟩,Z3733⟩,⟨⟨(R u76 Z803 76),(R (R Z5731 u63 63) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1827,Z6871,Z1827,Z1827⟩,⟨(R u121 Z2956 121),(R Z7625 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4229⟩,⟨⟨(R u87 Z1060 87),Z6103,(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R (R Z2077 u103 103) u120 120),Z7047,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3339,(R Z7754 u28 28),Z3339,Z3339⟩,(R Z5092 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5150 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1105,Z6294,Z1105,Z1105⟩,⟨Z2151,Z7121,Z2151,Z2151⟩,⟨Z3412,Z7786,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z338 7),(R Z5317 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,(R Z6545 u28 28),Z1372,Z1372⟩,⟨Z2482,(R Z7328 u108 108),Z2482,Z2482⟩,Z3596⟩,⟨⟨(R Z624 u14 14),Z5516,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1659,Z6787,Z1659,Z1659⟩,⟨(R u117 Z2764 117),(R (R Z7527 u28 28) u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3789⟩,⟨⟨Z877,(R (R Z5846 u63 63) u127 127),Z877,Z877⟩,⟨(R u117 Z1914 117),(R Z6897 u108 108),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7692 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R (R Z4417 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5202 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z6370 u98 98),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R (R u107 Z2239 107) u108 108),Z7164,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3469,(R Z7839 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z427 65),(R Z5361 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1464,(R (R Z6614 u98 98) u108 108),Z1464,Z1464⟩,⟨(R u121 Z2542 121),Z7383,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3635⟩,⟨⟨(R u78 Z693 78),(R (R Z5597 u63 63) u127 127),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1724,Z6830,Z1724,Z1724⟩,⟨(R u126 Z2815 126),Z7579,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3859⟩,⟨⟨Z921,Z5994,Z921,Z921⟩,⟨(R Z1971 u98 98),(R Z6957 u52 52),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u62 Z3181 62),(R Z7714 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4647 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5241,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1199,Z6426,Z1199,Z1199⟩,⟨Z2334,Z7221,Z2334,Z2334⟩,Z3515⟩,⟨⟨(R u76 Z481 76),(R Z5401 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z6690 u108 108),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2610 u98 98),Z7439,(R Z2610 u98 98),(R Z2610 u98 98)⟩,Z3677⟩,⟨⟨(R u7 Z722 7),Z5665,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1790 u43 43),Z6850,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2942 57),Z7599,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z6046,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2030,Z7003,Z2030,Z2030⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7737 u28 28) u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R Z269 u14 14),Z5271,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1282 u90 90),(R Z6503 u98 98),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z7259,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3550⟩,⟨⟨(R u76 Z580 76),(R (R Z5453 u63 63) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6743,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2659,Z7490,Z2659,Z2659⟩,Z3739⟩,⟨⟨(R u1 Z823 1),(R (R Z5746 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1836,Z6875,Z1836,Z1836⟩,⟨(R u121 Z2963 121),Z7637,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4259 u90 90)⟩,⟨⟨Z1076,(R Z6138 u98 98),Z1076,Z1076⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z7055,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3353,(R Z7758 u28 28),Z3353,Z3353⟩,(R (R (R Z5114 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5172 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R Z6318 u98 98),Z1114,Z1114⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z7131 u28 28),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3420,(R Z7798 u98 98),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z342 7),(R Z5329 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1388,(R (R Z6554 u28 28) u108 108),Z1388,Z1388⟩,⟨Z2500,Z7338,Z2500,Z2500⟩,Z3610⟩,⟨⟨(R u78 Z635 78),Z5536,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u1 Z1672 1),Z6800,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7541 u98 98),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3828⟩,⟨⟨Z881,(R (R Z5868 u63 63) u127 127),Z881,Z881⟩,⟨Z1931,Z6904,Z1931,Z1931⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7697 u98 98),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R (R Z4511 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5208,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z6382,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2254,Z7176,Z2254,Z2254⟩,Z3475⟩,⟨⟨Z440,(R Z5368 u90 90),Z440,Z440⟩,⟨Z1484,Z6634,Z1484,Z1484⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7390 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3644⟩,⟨⟨(R u78 Z700 78),(R (R Z5607 u63 63) u127 127),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1734,Z6834,Z1734,Z1734⟩,⟨(R u56 Z2831 56),Z7583,(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z3863⟩,⟨⟨Z941,Z6006,Z941,Z941⟩,⟨(R Z1975 u98 98),(R Z6974 u98 98),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u126 Z3202 126),(R Z7721 u52 52),(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4687⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5248,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u87 Z1210 87),(R Z6442 u52 52),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R Z2344 u125 125),Z7233,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3522⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R (R Z5407 u63 63) u90 90) u127 127),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R Z1574 u23 23),(R Z6710 u52 52),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2626,(R (R Z7449 u28 28) u108 108),Z2626,Z2626⟩,Z3708⟩,⟨⟨Z778,(R (R Z5686 u63 63) u127 127),Z778,Z778⟩,⟨(R u107 Z1805 107),(R (R Z6859 u98 98) u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z2946 57),(R (R Z7608 u98 98) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z1044 u23 23),Z6074,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u56 Z2036 56),(R Z7023 u108 108),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3321,(R (R Z7743 u28 28) u98 98),Z3321,Z3321⟩,(R (R Z5077 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u78 Z291 78),(R (R Z5291 u63 63) u127 127),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1312 u28 28),Z6510,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2426 u43 43) u63 63),Z7278,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3568⟩,⟨⟨(R u76 Z589 76),Z5468,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1641,Z6752,Z1641,Z1641⟩,⟨Z2665,(R Z7499 u52 52),Z2665,Z2665⟩,Z3754⟩,⟨⟨(R u65 Z845 65),(R (R Z5773 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1863,Z6885,Z1863,Z1863⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7648 u28 28) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4291 u90 90)⟩,⟨⟨Z1082,Z6174,Z1082,Z1082⟩,⟨(R u57 Z2100 57),Z7077,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3372,(R Z7762 u28 28),Z3372,Z3372⟩,(R Z5122 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1121,(R Z6334 u108 108),Z1121,Z1121⟩,⟨(R (R Z2188 u98 98) u108 108),Z7140,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3427,(R Z7809 u98 98),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z389 1),(R Z5341 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,Z6577,Z1392,Z1392⟩,⟨(R Z2505 u108 108),Z7347,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3615⟩,⟨⟨(R u78 Z680 78),Z5545,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1701 65),(R Z6808 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7557 u108 108),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3832⟩,⟨⟨Z897,Z5962,Z897,Z897⟩,⟨(R Z1948 u46 46),Z6919,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z3102,(R Z7703 u52 52),Z3102,Z3102⟩,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5222,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z6406,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R (R Z2266 u12 12) u43 43),Z7196,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,Z3498⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z5375 u90 90),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R Z1496 u125 125),Z6653,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2581 u52 52),(R Z7409 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3651⟩,⟨⟨(R u78 Z704 78),Z5632,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1738,(R Z6839 u28 28),Z1738,Z1738⟩,⟨(R u56 Z2894 56),(R (R Z7589 u28 28) u98 98),(R u56 Z2894 56),(R u56 Z2894 56)⟩,Z3873⟩,⟨⟨Z958,(R Z6014 u108 108),Z958,Z958⟩,⟨(R u7 Z1986 7),(R Z6982 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3206 126),(R Z7725 u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5258,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u57 Z1242 57),Z6469,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2380 126),Z7242,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3528⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R Z5430 u63 63) u127 127),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1580,Z6719,Z1580,Z1580⟩,⟨Z2642,Z7460,Z2642,Z2642⟩,Z3725⟩,⟨⟨(R (R Z784 u12 12) u14 14),(R (R Z5697 u63 63) u127 127),(R (R Z784 u12 12) u14 14),(R (R Z784 u12 12) u14 14)⟩,⟨Z1820,Z6864,Z1820,Z1820⟩,⟨(R u121 Z2951 121),(R Z7621 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4211⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),(R Z6094 u52 52),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u56 Z2044 56),Z7040,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3326,(R Z7748 u28 28),Z3326,Z3326⟩,(R (R Z5083 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5298,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1358,(R Z6518 u108 108),Z1358,Z1358⟩,⟨Z2454,Z7301,Z2454,Z2454⟩,Z3574⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z5488,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1649,Z6765,Z1649,Z1649⟩,⟨Z2706,(R Z7512 u28 28),Z2706,Z2706⟩,Z3762⟩,⟨⟨(R u65 Z854 65),(R (R Z5788 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6889,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7673,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩,⟨⟨Z1089,Z6198,Z1089,Z1089⟩,⟨(R u121 Z2119 121),(R Z7093 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3378,(R (R Z7768 u28 28) u52 52),Z3378,Z3378⟩,(R Z5128 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5142 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1101 u30 30),Z6270,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2128 121),Z7112,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,(R Z7783 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z335 7),(R Z5313 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1368,(R (R Z6538 u28 28) u98 98),Z1368,Z1368⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7324 u98 98),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3593⟩,⟨⟨(R Z620 u14 14),(R (R Z5502 u63 63) u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1656,Z6773,Z1656,Z1656⟩,⟨(R u117 Z2748 117),(R Z7520 u52 52),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3780⟩,⟨⟨Z873,Z5838,Z873,Z873⟩,⟨(R Z1895 u53 53),Z6894,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 Z3046 121),(R (R Z7689 u28 28) u98 98),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4391⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5196 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,Z6358,Z1127,Z1127⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z7161 u52 52),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3445,(R Z7823 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6606 u98 98),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2535 121),(R Z7371 u98 98),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3627⟩,⟨⟨(R u78 Z687 78),(R (R Z5576 u63 63) u127 127),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1717,Z6823,Z1717,Z1717⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7572,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3841⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5978,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1959,Z6927,Z1959,Z1959⟩,⟨(R Z3121 u108 108),(R (R Z7710 u52 52) u98 98),(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R (R Z4587 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z87 u98 98),Z5237,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1196,Z6414,Z1196,Z1196⟩,⟨(R Z2319 u46 46),Z7215,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3506⟩,⟨⟨(R u78 Z473 78),(R Z5390 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z6678,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2599,(R Z7434 u28 28),Z2599,Z2599⟩,Z3670⟩,⟨⟨(R u7 Z716 7),(R (R Z5652 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1787 u43 43),(R (R Z6844 u28 28) u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2939 57),(R Z7594 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3878⟩,⟨⟨Z976,Z6031,Z976,Z976⟩,⟨(R u7 Z1995 7),(R Z6996 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3302 126),(R Z7734 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5267 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),(R Z6494 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7251 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3545⟩,⟨⟨(R u76 Z575 76),Z5444,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1614,Z6732,Z1614,Z1614⟩,⟨Z2649,(R Z7477 u52 52),Z2649,Z2649⟩,Z3735⟩,⟨⟨Z811,Z5732,Z811,Z811⟩,⟨Z1829,(R Z6872 u52 52),Z1829,Z1829⟩,⟨(R u121 Z2957 121),Z7626,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4231⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),Z6118,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R (R Z2078 u72 72) u103 103),Z7048,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z3341,(R (R Z7755 u28 28) u108 108),Z3341,Z3341⟩,(R (R (R Z5101 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5151 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1108,Z6298,Z1108,Z1108⟩,⟨(R Z2157 u46 46),Z7122,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3413,(R Z7787 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z339 7),(R Z5321 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1373,(R Z6546 u28 28),Z1373,Z1373⟩,⟨Z2488,Z7332,Z2488,Z2488⟩,Z3606⟩,⟨⟨Z625,(R (R Z5520 u63 63) u127 127),Z625,Z625⟩,⟨(R u1 Z1663 1),Z6788,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z7529 u28 28) u52 52),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3823⟩,⟨⟨Z878,(R (R Z5852 u63 63) u127 127),Z878,Z878⟩,⟨(R (R Z1919 u69 69) u103 103),Z6898,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z3059 121),(R (R Z7693 u28 28) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5203 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z6374,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z7165 u52 52),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3470,(R (R Z7844 u52 52) u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u30 30),(R Z6618 u98 98),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7384 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3637⟩,⟨⟨(R u78 Z695 78),Z5601,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1726,(R Z6831 u98 98),Z1726,Z1726⟩,⟨(R u126 Z2816 126),(R Z7580 u98 98),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3860⟩,⟨⟨Z926,(R Z5998 u98 98),Z926,Z926⟩,⟨(R Z1972 u98 98),(R Z6961 u28 28),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7718,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,Z4651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5242,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u56 Z1200 56),Z6430,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2336,Z7222,Z2336,Z2336⟩,Z3517⟩,⟨⟨Z493,(R (R (R Z5402 u63 63) u90 90) u127 127),Z493,Z493⟩,⟨Z1553,(R (R Z6694 u52 52) u108 108),Z1553,Z1553⟩,⟨(R Z2611 u98 98),(R Z7442 u52 52),(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3679⟩,⟨⟨(R u7 Z723 7),Z5666,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1791 u43 43),Z6851,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2943 57),Z7600,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4139 u84 84)⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z6050,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2031,(R Z7010 u98 98),Z2031,Z2031⟩,⟨Z3317,(R (R Z7739 u28 28) u52 52),Z3317,Z3317⟩,(R (R (R Z5072 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z270,Z5275,Z270,Z270⟩,⟨Z1296,Z6506,Z1296,Z1296⟩,⟨Z2401,(R Z7266 u98 98),Z2401,Z2401⟩,Z3563⟩,⟨⟨(R u76 Z583 76),(R (R Z5463 u63 63) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1637,Z6748,Z1637,Z1637⟩,⟨Z2660,(R Z7491 u28 28),Z2660,Z2660⟩,Z3741⟩,⟨⟨(R u1 Z825 1),(R (R Z5752 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1850,(R Z6876 u52 52),Z1850,Z1850⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7641 u52 52),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4271 u90 90)⟩,⟨⟨Z1077,Z6146,Z1077,Z1077⟩,⟨Z2083,Z7056,Z2083,Z2083⟩,⟨Z3355,(R (R Z7759 u28 28) u108 108),Z3355,Z3355⟩,(R Z5119 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1115,Z6325,Z1115,Z1115⟩,⟨(R Z2185 u108 108),(R Z7132 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3422,(R (R Z7799 u98 98) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z343 7),(R Z5332 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1389,(R (R Z6555 u28 28) u108 108),Z1389,Z1389⟩,⟨(R Z2501 u108 108),(R Z7339 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3611⟩,⟨⟨Z644,Z5537,Z644,Z644⟩,⟨Z1680,Z6801,Z1680,Z1680⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z7544 u52 52) u98 98),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3829⟩,⟨⟨Z882,Z5954,Z882,Z882⟩,⟨Z1936,Z6905,Z1936,Z1936⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7698,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4515⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5211,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z6386 u108 108),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2256,Z7177,Z2256,Z2256⟩,Z3489⟩,⟨⟨Z450,(R Z5371 u90 90),Z450,Z450⟩,⟨Z1485,(R Z6638 u108 108),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7400,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3645⟩,⟨⟨(R u78 Z701 78),Z5611,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1735,(R Z6835 u108 108),Z1735,Z1735⟩,⟨(R (R (R Z2851 u23 23) u53 53) u63 63),(R Z7584 u108 108),(R (R (R Z2851 u23 23) u53 53) u63 63),(R (R (R Z2851 u23 23) u53 53) u63 63)⟩,Z3864⟩,⟨⟨(R Z942 u23 23),Z6007,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z1976 u98 98),Z6976,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u126 Z3203 126),Z7722,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4689 u63 63) u127 127)⟩⟩,⟨⟨⟨Z164,Z5251,Z164,Z164⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z6446,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R Z2345 u125 125),Z7237,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3524⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R Z1577 u23 23) u63 63),Z6713,(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨Z2629,(R (R Z7451 u28 28) u52 52),Z2629,Z2629⟩,Z3710⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z5687,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z6861 u52 52) u98 98),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u57 Z2947 57),Z7612,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4191 u90 90)⟩,⟨⟨(R (R Z1046 u23 23) u53 53),Z6077,(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨(R u56 Z2038 56),(R Z7025 u52 52),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3322,(R (R (R Z7744 u28 28) u98 98) u108 108),Z3322,Z3322⟩,(R (R Z5078 u84 84) u90 90)⟩⟩,⟨⟨⟨Z292,Z5292,Z292,Z292⟩,⟨(R (R Z1314 u28 28) u30 30),Z6511,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z7281 u52 52),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3569⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z5471,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1642,Z6753,Z1642,Z1642⟩,⟨Z2694,Z7506,Z2694,Z2694⟩,Z3756⟩,⟨⟨(R u65 Z847 65),Z5777,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1865 u98 98) u108 108),Z6886,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7650 u28 28) u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4305 u90 90)⟩,⟨⟨Z1083,Z6178,Z1083,Z1083⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7084,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3373,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3373,Z3373⟩,(R Z5125 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1123,Z6338,Z1123,Z1123⟩,⟨(R u107 Z2226 107),(R Z7146 u98 98),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3428,(R (R Z7810 u52 52) u98 98),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z392 1),(R Z5342 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,Z6578,Z1393,Z1393⟩,⟨(R Z2506 u108 108),(R Z7349 u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3616⟩,⟨⟨(R u78 Z683 78),(R (R Z5550 u63 63) u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1703 65),(R Z6810 u98 98),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7558,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3833⟩,⟨⟨Z909,Z5963,Z909,Z909⟩,⟨(R Z1949 u46 46),Z6920,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z3106,(R Z7705 u98 98),Z3106,Z3106⟩,Z4559⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5224,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1177 87),Z6407,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R (R Z2267 u12 12) u43 43),Z7202,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,Z3500⟩,⟨⟨(R Z464 u12 12),(R Z5376 u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1497 u125 125),Z6655,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2582 u52 52),(R Z7413 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3661⟩,⟨⟨(R u7 Z707 7),(R (R Z5637 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,(R (R Z6840 u28 28) u98 98),Z1765,Z1765⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z7590 u28 28),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,Z3874⟩,⟨⟨(R u87 Z961 87),(R Z6022 u52 52),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u7 Z1987 7),Z6986,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3207 126),Z7726,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z5261,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u57 Z1245 57),Z6470,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2382 126),Z7243,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3530⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z5431,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u87 Z1581 87),Z6720,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2644,(R Z7462 u98 98),Z2644,Z2644⟩,Z3727⟩,⟨⟨(R u78 (R u76 Z796 76) 78),(R (R Z5701 u63 63) u127 127),(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,⟨Z1822,(R Z6865 u108 108),Z1822,Z1822⟩,⟨(R u121 Z2952 121),Z7622,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4215⟩,⟨⟨Z1054,Z6098,Z1054,Z1054⟩,⟨(R u56 Z2047 56),Z7041,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3331,(R Z7749 u28 28),Z3331,Z3331⟩,(R (R Z5086 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5301,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1361,(R Z6519 u108 108),Z1361,Z1361⟩,⟨Z2459,Z7309,Z2459,Z2459⟩,Z3575⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z5489,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1650,Z6766,Z1650,Z1650⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7514 u98 98),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3763⟩,⟨⟨(R u65 Z856 65),(R (R Z5822 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1870 u98 98) u108 108),Z6890,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z3018,(R Z7674 u108 108),Z3018,Z3018⟩,Z4315⟩,⟨⟨Z1092,(R Z6226 u52 52),Z1092,Z1092⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7096,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3380,(R Z7770 u98 98),Z3380,Z3380⟩,(R Z5131 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29284 ok29284)
