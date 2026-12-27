import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s28041 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7379535384781250838556) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 864791191127326774) (lf 26941055131661) (lf 26941055131661)) (node (lf 14497235092) (lf 1130494776672829472) (lf 14497235092) (lf 14497235092)) (lf 3326217)) (node (node (lf 9961593097067841011718) (lf 1008906378532012072) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 105015777091735) (lf 1116994970223198266) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690018337) (lf 1130534361507938372) (lf 53332690018337) (lf 53332690018337)) (lf 3408193)) (node (node (lf 972878684649324680) (lf 7379517379178834346028) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 5033730115) (lf 1008918473160179788) (lf 5033730115) (lf 5033730115)) (node (lf 991305) (lf 7305658333195195957270) (lf 991305) (lf 991305)) (lf 3187075)) (node (node (lf 15100813469) (lf 100062672109620) (lf 15100813469) (lf 15100813469)) (node (lf 114912455614601) (lf 1130485978969063432) (lf 114912455614601) (lf 114912455614601)) (node (lf 958565) (lf 855780692532379696) (lf 958565) (lf 958565)) (lf 1008911876090232843))) (node (node (node (lf 872488965) (lf 8265060165114212745244) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 1008906378532274230) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426882121) (lf 138001058660388) (lf 66526426882121) (lf 66526426882121)) (lf 3211543)) (node (node (lf 82814444134824463330082835) (lf 1008911876090232872) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 32439015923739) (lf 105559156768832) (lf 32439015923739) (lf 32439015923739)) (node (lf 6913040483) (lf 7010429355525432049672) (lf 6913040483) (lf 6913040483)) (lf 3342667)) (node (node (lf 12483518610) (lf 864785692227010604) (lf 12483518610) (lf 12483518610)) (node (lf 55530505183301) (lf 9150611993433217990732) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315742797) (lf 7453250302382673575962) (lf 7315742797) (lf 7315742797)) (lf 85767678558219)) (node (node (lf 8338730055520019054755) (lf 918844280247222324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 1130493675819008012) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1693419988264583256) (lf 13960151134) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 123151745499147))) (node (node (node (lf 73735) (lf 9150611967044938924060) (lf 73735) (lf 73735)) (node (lf 35737416605737) (lf 9150620988537844842550) (lf 35737416605737) (lf 35737416605737)) (node (lf 52233044189267) (lf 1130507971483648042) (lf 52233044189267) (lf 52233044189267)) (lf 3211559)) (node (node (lf 1286293) (lf 1026932871938015272) (lf 1286293) (lf 1286293)) (node (lf 12684992669) (lf 1026926275271098432) (lf 12684992669) (lf 12684992669)) (node (lf 129757741859012) (lf 7010555456314998652936) (lf 129757741859012) (lf 129757741859012)) (lf 3277149)) (node (node (lf 88521223397517) (lf 8412634126500250615852) (lf 88521223397517) (lf 88521223397517)) (node (lf 13758931077) (lf 126450951569494) (lf 13758931077) (lf 13758931077)) (node (lf 909415) (lf 936845490522554404) (lf 909415) (lf 909415)) (lf 837764092583575563)) (node (node (lf 30239321546787) (lf 126450683002932) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912724082829) (lf 1130500273425743892) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941693) (lf 114362766049354) (lf 1941693) (lf 1941693)) (lf 136347495776267))) (node (node (node (lf 1155085) (lf 100059182432296) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 918836584605384762) (lf 12282388643) (lf 12282388643)) (node (lf 6510321693) (lf 1130534360165761072) (lf 6510321693) (lf 6510321693)) (lf 3375413)) (node (node (lf 12416376969) (lf 123152416636968) (lf 12416376969) (lf 12416376969)) (node (lf 175926223028256) (lf 109958277021768) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108012517094375590) (lf 8781343810401557757964) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539307)) (node (node (lf 6375596059) (lf 1008900881645305900) (lf 6375596059) (lf 6375596059)) (node (lf 15436677319) (lf 1035951066711900256) (lf 15436677319) (lf 15436677319)) (node (lf 811091) (lf 1071957877524906022) (lf 811091) (lf 811091)) (lf 100061329932299)) (node (node (lf 26940786647049) (lf 7379535399074901999670) (lf 26940786647049) (lf 26940786647049)) (node (lf 123159329734856) (lf 137998776385558) (lf 123159329734856) (lf 123159329734856)) (lf 3187075) (lf 900805692213329948)))) (node (node (node (node (lf 286739) (lf 9150422815860589019164) (lf 286739) (lf 286739)) (node (lf 11068262641749675245580) (lf 8265042165009354391606) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 48934106587207) (lf 1130511269347491872) (lf 48934106587207) (lf 48934106587207)) (lf 3162383)) (node (node (lf 2214731785) (lf 1116992771199516712) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925142) (lf 8265042170506912530496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457348640) (lf 1130534361642156102) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3522881)) (node (node (lf 32437539397651) (lf 8412535047308448284716) (lf 32437539397651) (lf 32437539397651)) (node (lf 6644392003) (lf 1117004865827684428) (lf 6644392003) (lf 6644392003)) (node (lf 61030211084363) (lf 792716004097916950) (lf 61030211084363) (lf 61030211084363)) (lf 3416479)) (node (node (lf 1335331) (lf 1008908577555300404) (lf 1335331) (lf 1335331)) (node (lf 119310502109321) (lf 1130496974085505032) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121147479) (lf 972874282844225584) (lf 8121147479) (lf 8121147479)) (lf 1035937872303685643))) (node (node (node (lf 1409392645) (lf 85767947468828) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488437388) (lf 1116992771199778870) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1549304248486510664) (lf 1130496976098770982) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3326231)) (node (node (lf 14161191059) (lf 1116998268757737512) (lf 14161191059) (lf 14161191059)) (node (lf 1414162721943142426) (lf 105560230510656) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181459491) (lf 936831194992132104) (lf 7181459491) (lf 7181459491)) (lf 3359063)) (node (node (lf 51129505521691) (lf 864785693569187884) (lf 51129505521691) (lf 51129505521691)) (node (lf 13490495683) (lf 123151745499222) (lf 13490495683) (lf 13490495683)) (node (lf 892973) (lf 7969849208440028119066) (lf 892973) (lf 892973)) (lf 1116978477548142603)) (node (node (lf 55528357437477) (lf 1026930672914726964) (lf 55528357437477) (lf 55528357437477)) (node (lf 13691871426) (lf 138001058463756) (lf 13691871426) (lf 13691871426)) (node (lf 140754200477880) (lf 936857586895470654) (lf 140754200477880) (lf 140754200477880)) (lf 136347495645191))) (node (node (node (lf 1122313) (lf 819749693805658152) (lf 1122313) (lf 1122313)) (node (lf 4362477585) (lf 864793388808405050) (lf 4362477585) (lf 4362477585)) (node (lf 52232909905995) (lf 138002669322282) (lf 52232909905995) (lf 52232909905995)) (lf 3162411)) (node (node (lf 10256632915856606773254) (lf 123151745466408) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362592311) (lf 1116998268758081600) (lf 4362592311) (lf 4362592311)) (node (lf 129757741613220) (lf 101164197330952) (lf 129757741613220) (lf 129757741613220)) (lf 3408225)) (node (node (lf 103914654638221) (lf 94564040491052) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630279) (lf 1035951066443415642) (lf 1630279) (lf 1630279)) (node (lf 7449927759) (lf 101166076379172) (lf 7449927759) (lf 7449927759)) (lf 1035922479140667403)) (node (node (lf 10847144912192706764806) (lf 125351037190196) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1062963875027697860) (lf 1130534358286712852) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 7986733119) (lf 918820090991149084))) (node (node (node (lf 81000833945388945089052676) (lf 6040223784) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1387172460461703204) (lf 1116994970223034426) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510338139) (lf 16845832286) (lf 6510338139) (lf 6510338139)) (lf 3522869)) (node (node (lf 12416458901) (lf 1117018059967332392) (lf 12416458901) (lf 12416458901)) (node (lf 106115691389089) (lf 109958277054536) (lf 106115691389089) (lf 106115691389089)) (node (lf 8121016421) (lf 909828289194442764) (lf 8121016421) (lf 8121016421)) (lf 3457393)) (node (node (lf 1318945) (lf 9150611975841031946284) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 1117018059967381604) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056439) (lf 891803991993270310) (lf 2056439) (lf 2056439)) (lf 100062672109575)) (node (node (lf 1400875) (lf 8264979114614571089974) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 1130494776270176282) (lf 1728595) (lf 1728595)) (lf 3260675) (lf 1026906483658752028)))) (node (node (node (node (lf 1204357) (lf 864776897476165660) (lf 1204357) (lf 1204357)) (node (lf 11068532859376786243596) (lf 9150485880549023481910) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232641470487) (lf 1130522264463933472) (lf 52232641470487) (lf 52232641470487)) (lf 3293455)) (node (node (lf 1204243) (lf 1008908577555300392) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 9150485886046581620800) (lf 12953526455) (lf 12953526455)) (node (lf 123709622460577) (lf 1130534361910591562) (lf 123709622460577) (lf 123709622460577)) (lf 3162439)) (node (node (lf 85232590831888008332066826) (lf 7084387488397454164012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 112157300310092) (lf 15235326147) (lf 15235326147)) (node (lf 58830516477995) (lf 7969849206241004863510) (lf 58830516477995) (lf 58830516477995)) (lf 3539325)) (node (node (lf 3422904355) (lf 900825483422728244) (lf 3422904355) (lf 3422904355)) (node (lf 972888033719779464) (lf 1130514566271811592) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 974903) (lf 114362364133444) (lf 974903) (lf 974903)) (lf 112157300195339))) (node (node (node (lf 11074084997) (lf 1116978477548617756) (lf 11074084997) (lf 11074084997)) (node (lf 1958065) (lf 100062672404534) (lf 1958065) (lf 1958065)) (node (lf 1843417) (lf 1130511269750145062) (lf 1843417) (lf 1843417)) (lf 3391773)) (node (node (lf 14161240211) (lf 1008916274136809512) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150619963546) (lf 1035933474257322048) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15504007363) (lf 6493992579054663139336) (lf 15504007363) (lf 15504007363)) (lf 3277145)) (node (node (lf 51129505521685) (lf 900814489514475564) (lf 51129505521685) (lf 51129505521685)) (node (lf 15369543875) (lf 136347495645270) (lf 15369543875) (lf 15369543875)) (node (lf 15906676941) (lf 936845490254118944) (lf 15906676941) (lf 15906676941)) (lf 102258474024971)) (node (node (lf 125905692565667) (lf 112156226453556) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 137998105296908) (lf 1679437) (lf 1679437)) (node (lf 2056379) (lf 7969903271426765963326) (lf 2056379) (lf 2056379)) (lf 123152416636939))) (node (node (node (lf 9740205152082650513412) (lf 918828887084204072) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466419) (lf 8486367067296275890234) (lf 1466419) (lf 1466419)) (node (lf 12765570287955625000986) (lf 1130507971886301232) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3309867)) (node (node (lf 12215050386) (lf 136347495612456) (lf 12215050386) (lf 12215050386)) (node (lf 11732417495893935570974) (lf 8412634141893413404744) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 6912794663) (lf 936857583271591944) (lf 6912794663) (lf 6912794663)) (lf 3424613)) (node (node (lf 846763051944411276) (lf 94565114232876) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630687899719) (lf 125351439925338) (lf 56630687899719) (lf 56630687899719)) (node (lf 909361) (lf 936845490656772134) (lf 909361) (lf 909361)) (lf 105557411659787)) (node (node (lf 15503646887) (lf 123152416636980) (lf 15503646887) (lf 15503646887)) (node (lf 1062963875027648652) (lf 1130494776001740822) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 210014640521278) (lf 1035913683047612444))) (node (node (node (lf 112711552835717) (lf 7113965608) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 8412724206189379584058) (lf 1499191) (lf 1499191)) (node (lf 6376087639) (lf 1130514569895690302) (lf 6376087639) (lf 6376087639)) (lf 3359035)) (node (node (lf 14564139157) (lf 864785690750517292) (lf 14564139157) (lf 14564139157)) (node (lf 7121298999747529801888) (lf 1008916274808094792) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 843817) (lf 114358605299724) (lf 843817) (lf 843817)) (lf 3424627)) (node (node (lf 35736342732817) (lf 837769590141796404) (lf 35736342732817) (lf 35736342732817)) (node (lf 5973286981) (lf 137999447662624) (lf 5973286981) (lf 5973286981)) (node (lf 2056419) (lf 7453277332776530870314) (lf 2056419) (lf 2056419)) (lf 102260621656075)) (node (node (lf 10994736873683535806474) (lf 9150422830154240180278) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6107586627) (lf 1130507970409906202) (lf 6107586627) (lf 6107586627)) (lf 3449251) (lf 7084369465202851627036)))) (node (node (node (node (lf 1597587) (lf 900805693421453340) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 8486421108292781178934) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038389123694614) (lf 1130494776941264932) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3178773)) (node (node (lf 1812127763) (lf 1116994970222805032) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 8412634137495366893632) (lf 136352328261814) (lf 136352328261814)) (node (lf 140752589619360) (lf 138004682899566) (lf 140752589619360) (lf 140752589619360)) (lf 3342663)) (node (node (lf 102265051635858) (lf 8412553061706957799468) (lf 102265051635858) (lf 102265051635858)) (node (lf 14161633475) (lf 1008918473831350348) (lf 14161633475) (lf 14161633475)) (node (lf 13355929156955920744490) (lf 114359276388374) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3441023)) (node (node (lf 12013838499) (lf 1026926274868150324) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 1130484879725854732) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712130791) (lf 108863999950918) (lf 16712130791) (lf 16712130791)) (lf 7114244107))) (node (node (node (lf 13221601413) (lf 1116978477548650524) (lf 13221601413) (lf 13221601413)) (node (lf 1564839) (lf 9150593966940080570422) (lf 1564839) (lf 1564839)) (node (lf 136904298930377) (lf 137999850127398) (lf 136904298930377) (lf 136904298930377)) (lf 3211553)) (node (node (lf 29139004465157) (lf 1117002666804314152) (lf 29139004465157) (lf 29139004465157)) (node (lf 12685107373) (lf 8486511185782886891584) (lf 12685107373) (lf 12685107373)) (node (lf 7315693605) (lf 7010510420318724866056) (lf 7315693605) (lf 7315693605)) (lf 3440987)) (node (node (lf 10478164982626875817996) (lf 900814490588217388) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15369576645) (lf 1117015860944044118) (lf 15369576645) (lf 15369576645)) (node (lf 1957999) (lf 828753601907441700) (lf 1957999) (lf 1957999)) (lf 126450682626059)) (node (node (lf 1026915284114751620) (lf 1117004865827602484) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124504285601153036) (lf 1130491477332590612) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2056429) (lf 972891881875374148) (lf 2056429) (lf 2056429)) (lf 1117018059967332363))) (node (node (node (lf 106507) (lf 1026915279751708712) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 8265042167208377647162) (lf 3959873587) (lf 3959873587)) (node (lf 6510321755) (lf 138002669371440) (lf 6510321755) (lf 6510321755)) (lf 3457325)) (node (node (lf 14563860629) (lf 7114276904) (lf 14563860629) (lf 14563860629)) (node (lf 105565935583414) (lf 109957203279944) (lf 105565935583414) (lf 105565935583414)) (node (lf 135805189808295) (lf 828747003226963980) (lf 135805189808295) (lf 135805189808295)) (lf 3391851)) (node (node (lf 4228128799) (lf 1035922479141044268) (lf 4228128799) (lf 4228128799)) (node (lf 127007083520195) (lf 136347495776346) (lf 127007083520195) (lf 127007083520195)) (node (lf 958547) (lf 909828290939273254) (lf 958547) (lf 958547)) (lf 7113965579)) (node (node (lf 2751782949) (lf 1117018059967332404) (lf 2751782949) (lf 2751782949)) (node (lf 6375989319) (lf 1130507970141470742) (lf 6375989319) (lf 6375989319)) (lf 17249018049) (lf 9150359765465805717532))) (node (node (node (lf 112161729912964) (lf 900819985864507432) (lf 112161729912964) (lf 112161729912964)) (node (lf 11437512784544503578646) (lf 1026922976736215098) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 105784551419033653416149022) (lf 138001460740158) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522875)) (node (node (lf 14564139145) (lf 94565113954348) (lf 14564139145) (lf 14564139145)) (node (lf 9445602264933327044768) (lf 9150611991234194735176) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 827465) (lf 936857584076898324) (lf 827465) (lf 827465)) (lf 3408249)) (node (node (lf 10625612834976808796176) (lf 100061329932340) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 114912455614661) (lf 16845283422) (lf 114912455614661) (lf 114912455614661)) (node (lf 1859763) (lf 114361558761520) (lf 1859763) (lf 1859763)) (lf 1116994970222805003)) (node (node (lf 102815948431523) (lf 864791190053584950) (lf 102815948431523) (lf 102815948431523)) (node (lf 14564352197) (lf 138002669191194) (lf 14564352197) (lf 14564352197)) (lf 3211529) (lf 8264961085922410414108))))) (node (node (node (node (node (lf 286725) (lf 7527109337371195686940) (lf 286725) (lf 286725)) (node (lf 24741897609229) (lf 9150449851752004452406) (lf 24741897609229) (lf 24741897609229)) (node (lf 118761350267028) (lf 1130496975696117792) (lf 118761350267028) (lf 118761350267028)) (lf 3178765)) (node (node (lf 1140957193) (lf 1026920777309929512) (lf 1140957193) (lf 1140957193)) (node (lf 105015642742935) (lf 7527172407557188288576) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332555800609) (lf 1130514570432561222) (lf 53332555800609) (lf 53332555800609)) (lf 3440961)) (node (node (lf 972878685320429704) (lf 819749695953223724) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 5033746499) (lf 1026932871938097228) (lf 5033746499) (lf 5033746499)) (node (lf 991273) (lf 7305703369191469744150) (lf 991273) (lf 991273)) (lf 3219847)) (node (node (lf 123708011454621) (lf 1116992771199516724) (lf 123708011454621) (lf 123708011454621)) (node (lf 119310502125705) (lf 1130488177992351752) (lf 119310502125705) (lf 119310502125705)) (node (lf 958517) (lf 7969885249331675054128) (lf 958517) (lf 958517)) (lf 1035933474257109003))) (node (node (node (lf 1409359877) (lf 8412634117704157593628) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486564) (lf 1026920777310191670) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526963769417) (lf 1130507971080994852) (lf 66526963769417) (lf 66526963769417)) (lf 3227927)) (node (node (lf 10134659219) (lf 1026926274868150312) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371814629418) (lf 1008911876090413120) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181475939) (lf 936830095480487944) (lf 7181475939) (lf 7181475939)) (lf 3375437)) (node (node (lf 1286173) (lf 864785692495446060) (lf 1286173) (lf 1286173)) (node (lf 11953832472922519257092) (lf 1035940071595622476) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315742765) (lf 936842191316533274) (lf 7315742765) (lf 7315742765)) (lf 85767946993675)) (node (node (lf 1351717) (lf 109956934729780) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 1130494775330652172) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 141303956299961) (lf 130855843856494) (lf 141303956299961) (lf 141303956299961)) (lf 125351037190155))) (node (node (node (lf 188423) (lf 1035913683316555804) (lf 188423) (lf 188423)) (node (lf 3288703017) (lf 1116992771199942710) (lf 3288703017) (lf 3288703017)) (node (lf 52233044189259) (lf 1130511270018580522) (lf 52233044189259) (lf 52233044189259)) (lf 3227943)) (node (node (lf 1220741) (lf 1035940071326973992) (lf 1220741) (lf 1220741)) (node (lf 1564735) (lf 9150611986836148224064) (lf 1564735) (lf 1564735)) (node (lf 129757741858980) (lf 936845488643506184) (lf 129757741858980) (lf 129757741858980)) (lf 3277151)) (node (node (lf 86322065875085) (lf 8486421102795223040044) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311429) (lf 1117019159478976598) (lf 125907840311429) (lf 125907840311429)) (node (lf 909391) (lf 7969786163542802956324) (lf 909391) (lf 909391)) (lf 864785690750451723)) (node (node (lf 56628540153895) (lf 7114244148) (lf 56628540153895) (lf 56628540153895)) (node (lf 130306155323589) (lf 1130507970007253012) (lf 130306155323589) (lf 130306155323589)) (node (lf 140754267504828) (lf 118761215213656) (lf 140754267504828) (lf 140754267504828)) (lf 774704900767809564))) (node (node (node (lf 42333143932933) (lf 105557411659816) (lf 42333143932933) (lf 42333143932933)) (node (lf 12282388627) (lf 8412634134196832010298) (lf 12282388627) (lf 12282388627)) (node (lf 6241755165) (lf 138001461477438) (lf 6241755165) (lf 6241755165)) (lf 3391797)) (node (node (lf 14563860617) (lf 1117015860944044072) (lf 14563860617) (lf 14563860617)) (node (lf 1441187619047604256) (lf 1117002666804428872) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1108016365720617126) (lf 6493992581253686394892) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3285391)) (node (node (lf 4228112407) (lf 9150593961442522431532) (lf 4228112407) (lf 4228112407)) (node (lf 15436669122) (lf 9150621011627589025888) (lf 15436669122) (lf 15436669122)) (node (lf 811059) (lf 7305766428382346068006) (lf 811059) (lf 811059)) (lf 100061598367751)) (node (node (lf 3288670245) (lf 7527109351664846848054) (lf 3288670245) (lf 3288670245)) (node (lf 14027423944) (lf 1130534358420930582) (lf 14027423944) (lf 14027423944)) (lf 3195139) (lf 918820090991247388)))) (node (node (node (node (lf 548883) (lf 7379562406379015110684) (lf 548883) (lf 548883)) (node (lf 11068532859376786292772) (lf 8412616117599299239990) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232775721031) (lf 1130512368859136032) (lf 52232775721031) (lf 52232775721031)) (lf 3211535)) (node (node (lf 3288473609) (lf 864793387331960872) (lf 3288473609) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 8412616123096857378880) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457315872) (lf 138002669584458) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3547567)) (node (node (lf 50031738724379) (lf 8486322023603420708908) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 1008918473160212556) (lf 13356277955) (lf 13356277955)) (node (lf 59930564976683) (lf 114361558548502) (lf 59930564976683) (lf 59930564976683)) (lf 3441021)) (node (node (lf 2617548835) (lf 1035930175722176564) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013001) (lf 1130500272620437512) (lf 119311039013001) (lf 119311039013001)) (node (lf 8121147447) (lf 909831590682116158) (lf 8121147447) (lf 8121147447)) (lf 112156226453515))) (node (node (node (lf 4630683653) (lf 1008892084881113116) (lf 4630683653) (lf 4630683653)) (node (lf 1450155) (lf 1008906378532306998) (lf 1450155) (lf 1450155)) (node (lf 1549304248956297288) (lf 1130500274633703462) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3195163)) (node (node (lf 10403111059) (lf 918844280247222312) (lf 10403111059) (lf 10403111059)) (node (lf 105015911211163) (lf 1116998268757917760) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504023779) (lf 675614717204676616) (lf 15504023779) (lf 15504023779)) (lf 3408215)) (node (node (lf 15944730714125) (lf 9150449846254446313516) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571876035) (lf 125351037190230) (lf 125907571876035) (lf 125907571876035)) (node (lf 7315693645) (lf 891797394923503642) (lf 7315693645) (lf 7315693645)) (lf 94560953106439)) (node (node (lf 55528894308389) (lf 1035937872303685684) (lf 55528894308389) (lf 55528894308389)) (node (lf 1671371) (lf 1130507969470382092) (lf 1671371) (lf 1671371)) (node (lf 1153058410315055288) (lf 7969885257028256448574) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 136347495645195))) (node (node (node (lf 9740061023700435124228) (lf 837764092583575592) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11215908654132547092496) (lf 864793389076840506) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 52232909840411) (lf 138000118562858) (lf 52232909840411) (lf 52232909840411)) (lf 3195179)) (node (node (lf 10256777031044682629126) (lf 125351037157416) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592287) (lf 918844280918343752) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 936853185225015304) (lf 1892455) (lf 1892455)) (lf 3490145)) (node (node (lf 720662262378037388) (lf 1008900880974135340) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 47833655337027) (lf 123152416637018) (lf 47833655337027) (lf 47833655337027)) (node (lf 1958118) (lf 855774095462613028) (lf 1958118) (lf 1958118)) (lf 1116987273641295883)) (node (node (lf 10847144912192639614982) (lf 7114276916) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 936861435992506508) (lf 1130488178931875862) (lf 936861435992506508) (lf 936861435992506508)) (lf 7449862207) (lf 85767947091996))) (node (node (node (lf 81000834017446539126980612) (lf 123151745187880) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387172460461703188) (lf 1035930175722438714) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510338135) (lf 138004682702958) (lf 6510338135) (lf 6510338135)) (lf 3359031)) (node (node (lf 14563942549) (lf 1117019159478976552) (lf 14563942549) (lf 14563942549)) (node (lf 106115557105825) (lf 1117002666804461640) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913040425) (lf 7453340366678639755276) (lf 6913040425) (lf 6913040425)) (lf 3482023)) (node (node (lf 35736342749213) (lf 1035922479409578028) (lf 35736342749213) (lf 35736342749213)) (node (lf 5973286983) (lf 1117019159479009382) (lf 5973286983) (lf 5973286983)) (node (lf 2023651) (lf 972891879862108198) (lf 2023651) (lf 2023651)) (lf 100062672109579)) (node (node (lf 58827831877675) (lf 8412553067204515938358) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 1130496975293464602) (lf 6107619411) (lf 6107619411)) (lf 3285391) (lf 85769020932124)))) (node (node (node (node (lf 1335429) (lf 9150449837458353291292) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 918834385582129206) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641372183) (lf 87968782729248) (lf 52232641372183) (lf 52232641372183)) (lf 3326223)) (node (node (lf 1543675923) (lf 1026922976333217832) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184567) (lf 918839882871832640) (lf 136902151184567) (lf 136902151184567)) (node (lf 141302345375905) (lf 118761215402072) (lf 141302345375905) (lf 141302345375905)) (lf 3227975)) (node (node (lf 85232590957989897477251082) (lf 7379535393577343860780) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624729795) (lf 1117004865827717196) (lf 13624729795) (lf 13624729795)) (node (lf 13355938164705535475786) (lf 855766398881218582) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3359103)) (node (node (lf 6644129827) (lf 918839882200645684) (lf 6644129827) (lf 6644129827)) (node (lf 972891882211819656) (lf 138002669043720) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7986798679) (lf 107764488323140) (lf 7986798679) (lf 7986798679)) (lf 1117004865827602443))) (node (node (node (lf 13221568645) (lf 1008892084881145884) (lf 13221568645) (lf 13221568645)) (node (lf 1400999) (lf 1116992771199811638) (lf 1400999) (lf 1400999)) (node (lf 16711885001) (lf 1130512369261789222) (lf 16711885001) (lf 16711885001)) (lf 3490077)) (node (node (lf 7748434236364146507923) (lf 1026930672914726952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224218816401005428890) (lf 105560230543424) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15504007331) (lf 828752500516749320) (lf 15504007331) (lf 15504007331)) (lf 3342681)) (node (node (lf 51129505521677) (lf 8265042159511796252716) (lf 51129505521677) (lf 51129505521677)) (node (lf 13758963909) (lf 1026943867054456918) (lf 13758963909) (lf 13758963909)) (node (lf 15906676909) (lf 909828290536620064) (lf 15906676909) (lf 15906676909)) (lf 105557411561483)) (node (node (lf 125905692565637) (lf 1008918473160097844) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 1130534357749841932) (lf 42336231399437) (lf 42336231399437)) (node (lf 893021) (lf 972891881472720958) (lf 893021) (lf 893021)) (lf 1117015860944044043))) (node (node (node (lf 9740205152083120300038) (lf 94563771711528) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3691421747) (lf 864793390150582330) (lf 3691421747) (lf 3691421747)) (node (lf 12765570287955624935450) (lf 1130511270421233712) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3375405)) (node (node (lf 10805764245) (lf 123151745499176) (lf 10805764245) (lf 10805764245)) (node (lf 106115691405495) (lf 8486421118188385828936) (lf 106115691405495) (lf 106115691405495)) (node (lf 56631493189671) (lf 972891877848842248) (lf 56631493189671) (lf 56631493189671)) (lf 3457381)) (node (node (lf 846764701413179532) (lf 1116987273641639980) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 98530627489893313900199942) (lf 1117018059967332442) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 202317522370608) (lf 792724800190939174) (lf 202317522370608) (lf 202317522370608)) (lf 6040223755)) (node (node (lf 126456052375714) (lf 1117015860944044084) (lf 126456052375714) (lf 126456052375714)) (node (lf 5302214727) (lf 1130496975025029142) (lf 5302214727) (lf 5302214727)) (lf 210014103650366) (lf 1116978477548240924))) (node (node (node (lf 112711552966797) (lf 136347495333928) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307680279) (lf 8486511182484352008250) (lf 34638307680279) (lf 34638307680279)) (node (lf 6376087631) (lf 138002669486142) (lf 6376087631) (lf 6376087631)) (lf 3391803)) (node (node (lf 12416458889) (lf 900814488306352172) (lf 12416458889) (lf 12416458889)) (node (lf 9445602264933595545776) (lf 9150593976835685220424) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121016361) (lf 828753600833699860) (lf 8121016361) (lf 8121016361)) (lf 3539315)) (node (node (lf 53328528777233) (lf 864791188308672564) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933166948361) (lf 137999716098084) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056403) (lf 909828291207708714) (lf 2056403) (lf 2056403)) (lf 1035930175722176523)) (node (node (lf 10994736881380184383498) (lf 7379562420672666271798) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 6107586579) (lf 1130511268944838682) (lf 6107586579) (lf 6107586579)) (lf 3482023) (lf 7379517370382741323804)))) (node (node (node (node (lf 1597603) (lf 8412616103305648078876) (lf 1597603) (lf 1597603)) (node (lf 103915728511117) (lf 918834386655871030) (lf 103915728511117) (lf 103915728511117)) (node (lf 1777753) (lf 1130496975964553252) (lf 1777753) (lf 1777753)) (lf 3195157)) (node (node (lf 3422740499) (lf 900825483422728232) (lf 3422740499) (lf 3422740499)) (node (lf 1531963) (lf 8486421113790339317824) (lf 1531963) (lf 1531963)) (node (lf 140752589553824) (lf 1130534362850115672) (lf 140752589553824) (lf 140752589553824)) (lf 3162443)) (node (node (lf 10470252690) (lf 837764095804915756) (lf 10470252690) (lf 10470252690)) (node (lf 15235375299) (lf 9150593979034708475980) (lf 15235375299) (lf 15235375299)) (node (lf 1941613) (lf 8781623039076013375510) (lf 1941613) (lf 1941613)) (lf 3473791)) (node (node (lf 15235063971) (lf 1035933474257109044) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 1130485979237498892) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712130743) (lf 972888582535184458) (lf 16712130743) (lf 16712130743)) (lf 136347495612423))) (node (node (node (lf 11074183301) (lf 8412724189696705167388) (lf 11074183301) (lf 11074183301)) (node (lf 1958055) (lf 8486529194683838267446) (lf 1958055) (lf 1958055)) (node (lf 15101272265) (lf 1130534359494672422) (lf 15101272265) (lf 15101272265)) (lf 3244321)) (node (node (lf 1243008891726479364) (lf 112155958018088) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12685107357) (lf 1008911876761583680) (lf 12685107357) (lf 12685107357)) (node (lf 6778560549) (lf 936839991085285384) (lf 6778560549) (lf 6778560549)) (lf 3473755)) (node (node (lf 10478164980977407000588) (lf 9150485875051465343020) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13490495621) (lf 1035953265466703958) (lf 13490495621) (lf 13490495621)) (node (lf 7449960551) (lf 936839992964333604) (lf 7449960551) (lf 7449960551)) (lf 136347495235595)) (node (node (lf 125355399856260) (lf 6040502324) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344827939107644646129676) (lf 1130493676355878932) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056381) (lf 972891882009591878) (lf 2056381) (lf 2056381)) (lf 126450951569419))) (node (node (node (lf 221195) (lf 1035922479140667432) (lf 221195) (lf 221195)) (node (lf 3959840803) (lf 8412616119798322495546) (lf 3959840803) (lf 3959840803)) (node (lf 6241869901) (lf 1130522265537675312) (lf 6241869901) (lf 6241869901)) (lf 3506477)) (node (node (lf 10805764233) (lf 136347495645224) (lf 10805764233) (lf 10805764233)) (node (lf 1581121) (lf 1008916274136924232) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846534) (lf 7010456379322219577356) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3441003)) (node (node (lf 6375612447) (lf 94565114265644) (lf 6375612447) (lf 6375612447)) (node (lf 13423403202) (lf 8486529217773582450784) (lf 13423403202) (lf 13423403202)) (node (lf 974947) (lf 114361558679590) (lf 974947) (lf 974947)) (lf 136347495333899)) (node (node (lf 26940786663433) (lf 126450951569460) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 1130512368188047382) (lf 7449731143) (lf 7449731143)) (lf 17248821441) (lf 819740897712701468))) (node (node (node (lf 112161730035853) (lf 918834384642424872) (lf 112161730035853) (lf 112161730035853)) (node (lf 11437512780695877238806) (lf 9150611983537613340730) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843297) (lf 1130534361105285182) (lf 1843297) (lf 1843297)) (lf 3277119)) (node (node (lf 828750302433935496) (lf 1116987273641361452) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9445602263833815416992) (lf 9150620998433449492552) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 827433) (lf 972891878654148628) (lf 827433) (lf 827433)) (lf 3424633)) (node (node (lf 10625756950164884652048) (lf 100061598367796) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 119310502125765) (lf 138004682154094) (lf 119310502125765) (lf 119310502125765)) (node (lf 1728691) (lf 101166881685552) (lf 1728691) (lf 1728691)) (lf 105558888153099)) (node (node (lf 102266125508770) (lf 8265006136212335362102) (lf 102266125508770) (lf 102266125508770)) (node (lf 14161584277) (lf 137999044821018) (lf 14161584277) (lf 14161584277)) (lf 3227913) (lf 8412535038512355262492))))) (node (node (node (node (node (lf 548869) (lf 837755298638151708) (lf 548869) (lf 548869)) (node (lf 59926403964965) (lf 7527172402059630149686) (lf 59926403964965) (lf 59926403964965)) (node (lf 14094467220) (lf 1130500274231050272) (lf 14094467220) (lf 14094467220)) (lf 3195149)) (node (node (lf 2214731789) (lf 1035927976698888232) (lf 2214731789) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 900825484362317888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457348696) (lf 138002669551686) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473729)) (node (node (lf 972878685320413320) (lf 819749696221659180) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 6644359235) (lf 1035940071327055948) (lf 6644359235) (lf 6644359235)) (node (lf 598057) (lf 936845489583030294) (lf 598057) (lf 598057)) (lf 3375485)) (node (node (lf 15101075617) (lf 864793387331960884) (lf 15101075617) (lf 15101075617)) (node (lf 119311039013061) (lf 1130491476527284232) (lf 119311039013061) (lf 119311039013061)) (node (lf 2023543) (lf 891809489551409200) (lf 2023543) (lf 2023543)) (lf 105560230330375))) (node (node (node (lf 2483101701) (lf 918820093004709916) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486540) (lf 1035927976699150390) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1549291054346977352) (lf 1130514568150859812) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3277079)) (node (node (lf 10403094675) (lf 1035933474257109032) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629402) (lf 1026926274868330560) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181492323) (lf 7010438362724686807048) (lf 7181492323) (lf 7181492323)) (lf 3457357)) (node (node (lf 18143888236565) (lf 8265006130714777223212) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681079912863791333380) (lf 9150621000632472748108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 893029) (lf 7010555466210603302938) (lf 893029) (lf 893029)) (lf 1035913683047514123)) (node (node (lf 29139809902627) (lf 109957203165236) (lf 29139809902627) (lf 29139809902627)) (node (lf 99740291233317385788735498) (lf 1130496974353940492) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 141303956054201) (lf 118759604600920) (lf 141303956054201) (lf 141303956054201)) (lf 126450683035659))) (node (node (node (lf 319495) (lf 9150620974244193681436) (lf 319495) (lf 319495)) (node (lf 4362477613) (lf 7379562422871689527354) (lf 4362477613) (lf 4362477613)) (node (lf 51133398278219) (lf 1130512369530224682) (lf 51133398278219) (lf 51133398278219)) (lf 3260711)) (node (node (lf 10537312389) (lf 1117004865827602472) (lf 10537312389) (lf 10537312389)) (node (lf 35738356244535) (lf 1035933474525855808) (lf 35738356244535) (lf 35738356244535)) (node (lf 125909249589412) (lf 792708307516522504) (lf 125909249589412) (lf 125909249589412)) (lf 3318163)) (node (node (lf 103914386186381) (lf 918828889097732140) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369543813) (lf 136347495776342) (lf 15369543813) (lf 15369543813)) (node (lf 7449960551) (lf 792723700679311396) (lf 7449960551) (lf 7449960551)) (lf 94563771711499)) (node (node (lf 10846928731713944436742) (lf 136347495612468) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 114912724033677) (lf 1130514567077117972) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986864223) (lf 1071975472529522776) (lf 7986864223) (lf 7986864223)) (lf 85765396955164))) (node (node (node (lf 42334217805837) (lf 109955995041832) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824099) (lf 9150503897146556252218) (lf 12550824099) (lf 12550824099)) (node (lf 12839366271999406604316) (lf 138002266783818) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3424565)) (node (node (lf 14564139159) (lf 1035953265466703912) (lf 14564139159) (lf 14564139159)) (node (lf 175926222913568) (lf 1008916274136957000) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870067985174806694) (lf 828753600296828940) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375473)) (node (node (lf 6375596055) (lf 8486529189186280128556) (lf 6375596055) (lf 6375596055)) (node (lf 1646665) (lf 1117015860944126048) (lf 1646665) (lf 1646665)) (node (lf 679987) (lf 8781505954281794551846) (lf 679987) (lf 679987)) (lf 1008906378532012043)) (node (node (lf 2751766537) (lf 837769592020877366) (lf 2751766537) (lf 2751766537)) (node (lf 15034097868) (lf 1130491477735243802) (lf 15034097868) (lf 15034097868)) (lf 3227907) (lf 85767947190300)))) (node (node (node (node (lf 548899) (lf 864776896402423836) (lf 548899) (lf 548899)) (node (lf 11068532859376786292748) (lf 8486403093894271664182) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232775720983) (lf 1130514567882424352) (lf 52232775720983) (lf 52232775720983)) (lf 3244303)) (node (node (lf 3288604689) (lf 900822184887795752) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651826838) (lf 8486403099391829803072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401323098144) (lf 1130522267282505802) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3178821)) (node (node (lf 50031738740763) (lf 819749697295401004) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 1026932871938129996) (lf 13624713411) (lf 13624713411)) (node (lf 61030076801099) (lf 972878684648833046) (lf 61030076801099) (lf 61030076801099)) (lf 3473789)) (node (node (lf 2885984291) (lf 102261695397940) (lf 2885984291) (lf 2885984291)) (node (lf 972891882211819716) (lf 138001058430984) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 974951) (lf 114361961480254) (lf 974951) (lf 974951)) (lf 1008918473160097803))) (node (node (node (lf 9463472261) (lf 1026906483659030556) (lf 9463472261) (lf 9463472261)) (node (lf 1450151) (lf 1026920777310224438) (lf 1450151) (lf 1450151)) (node (lf 15101272265) (lf 138001058676774) (lf 15101272265) (lf 15101272265)) (lf 3244315)) (node (node (lf 14161207443) (lf 109956934729768) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029098) (lf 1008911876090445888) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369789635) (lf 693629115714191368) (lf 15369789635) (lf 15369789635)) (lf 3490135)) (node (node (lf 51129237069837) (lf 7527172396562072010796) (lf 51129237069837) (lf 51129237069837)) (node (lf 13758931139) (lf 126450683035734) (lf 13758931139) (lf 13758931139)) (node (lf 7315693613) (lf 114359544823834) (lf 7315693613) (lf 7315693613)) (lf 94560953106443)) (node (node (lf 55528894341157) (lf 109958276907060) (lf 55528894341157) (lf 55528894341157)) (node (lf 13691871426) (lf 1130512367516958732) (lf 13691871426) (lf 13691871426)) (node (lf 136905708208312) (lf 891817186132803646) (lf 136905708208312) (lf 136905708208312)) (lf 1026943867054456843))) (node (node (node (lf 9740205138888510980100) (lf 864785690750451752) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953460909) (lf 8265006138411358617658) (lf 12953460909) (lf 12953460909)) (node (lf 50033349713947) (lf 1130534359763107882) (lf 50033349713947) (lf 50033349713947)) (lf 3244331)) (node (node (lf 84023517546408279781031942) (lf 126450683002920) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228341815) (lf 918844281186779208) (lf 4228341815) (lf 4228341815)) (node (lf 7449927751) (lf 855758702299824136) (lf 7449927751) (lf 7449927751)) (lf 3514795)) (node (node (lf 846764701413228692) (lf 1026915279752052780) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 47834058006599) (lf 1117015860944044122) (lf 47834058006599) (lf 47834058006599)) (node (lf 909421) (lf 828759099599880230) (lf 909421) (lf 909421)) (lf 100059182432267)) (node (node (lf 15503515811) (lf 136347495645236) (lf 15503515811) (lf 15503515811)) (node (lf 1062963875027697804) (lf 1130491477466808342) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 210014640652382) (lf 1008892084880736284))) (node (node (node (lf 95118293049477) (lf 125351036878888) (lf 95118293049477) (lf 95118293049477)) (node (lf 11363716796102272647188) (lf 102261695660090) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510338127) (lf 1130511271360757822) (lf 6510338127) (lf 6510338127)) (lf 3408183)) (node (node (lf 12416360585) (lf 136347495776296) (lf 12416360585) (lf 12416360585)) (node (lf 106115288670369) (lf 8412724213885960978504) (lf 106115288670369) (lf 106115288670369)) (node (lf 991335) (lf 909804096851623948) (lf 991335) (lf 991335)) (lf 3359091)) (node (node (lf 53328528793629) (lf 9150620983040286703660) (lf 53328528793629) (lf 53328528793629)) (node (lf 48933166964745) (lf 137998105485324) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023635) (lf 114360350130214) (lf 2023635) (lf 2023635)) (lf 1116992771199516683)) (node (node (lf 58827831861283) (lf 8486340043499488362550) (lf 58827831861283) (lf 58827831861283)) (node (lf 5839151171) (lf 1130500273828397082) (lf 5839151171) (lf 5839151171)) (lf 3318163) (lf 1116978477548339228)))) (node (node (node (node (lf 1597573) (lf 7527172387765978988572) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 8265060179407863906358) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151174) (lf 137999447474208) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3457297)) (node (node (lf 1812111379) (lf 1035930175722176552) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 918839883140268096) (lf 16711622839) (lf 16711622839)) (node (lf 140752589619408) (lf 13959602270) (lf 140752589619408) (lf 140752589619408)) (lf 3260743)) (node (node (lf 85232590957989897410068490) (lf 837764094731173932) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 8412724216084984234060) (lf 14161600707) (lf 14161600707)) (node (lf 13355938164705535475754) (lf 891795195900248086) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3383707)) (node (node (lf 11208532131) (lf 105559156588596) (lf 11208532131) (lf 11208532131)) (node (lf 972891882211803272) (lf 137997836861448) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7986798647) (lf 114362498351174) (lf 7986798647) (lf 7986798647)) (lf 123151745466379))) (node (node (node (lf 10000375941) (lf 1026906483659063324) (lf 10000375941) (lf 10000375941)) (node (lf 1564843) (lf 8412724203990356328502) (lf 1564843) (lf 1564843)) (node (lf 1777865) (lf 1130514568285077542) (lf 1777865) (lf 1777865)) (lf 3522845)) (node (node (lf 1220629) (lf 1035937872303685672) (lf 1220629) (lf 1220629)) (node (lf 9224227823600260169882) (lf 1116998268757950528) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 936838891573641224) (lf 1876069) (lf 1876069)) (lf 3359067)) (node (node (lf 51129237020685) (lf 8412616112101741101100) (lf 51129237020685) (lf 51129237020685)) (node (lf 125907840344261) (lf 1035951066443415638) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906480301) (lf 936853186835628064) (lf 15906480301) (lf 15906480301)) (lf 109955994943499)) (node (node (lf 94569074278532) (lf 1026932871938015284) (lf 94569074278532) (lf 94569074278532)) (node (lf 12249124504285601153092) (lf 1130485979774369812) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 208914994790492) (lf 114361960742974) (lf 208914994790492) (lf 208914994790492)) (lf 1035953265466703883))) (node (node (node (lf 13490004101) (lf 94564040146984) (lf 13490004101) (lf 13490004101)) (node (lf 3959857203) (lf 9150449853951027707962) (lf 3959857203) (lf 3959857203)) (node (lf 12765561280206010400794) (lf 1130512369932877872) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3391789)) (node (node (lf 10134659209) (lf 125351037190184) (lf 10134659209) (lf 10134659209)) (node (lf 12953575611) (lf 918844282260521032) (lf 12953575611) (lf 12953575611)) (node (lf 61029808136231) (lf 114358336864264) (lf 61029808136231) (lf 61029808136231)) (lf 3506533)) (node (node (lf 2214846491) (lf 1008900880974168108) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 126450951569498) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974965) (lf 882806693175001126) (lf 974965) (lf 974965)) (lf 125351036878859)) (node (node (lf 26940786663461) (lf 1035953265466703924) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989323) (lf 1130500273559961622) (lf 6375989323) (lf 6375989323)) (lf 1720439936224313406) (lf 774704901304713244))) (node (node (node (lf 94568470126724) (lf 837769590141796392) (lf 94568470126724) (lf 94568470126724)) (node (lf 34638307581975) (lf 1008908578226700346) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087583) (lf 1130522266477199422) (lf 6376087583) (lf 6376087583)) (lf 3440955)) (node (node (lf 14563942537) (lf 1008900880973856812) (lf 14563942537) (lf 14563942537)) (node (lf 9445602264933595545760) (lf 8486529204579442917448) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6912811049) (lf 7305766418486741418004) (lf 6912811049) (lf 6912811049)) (lf 3252619)) (node (node (lf 53330676293661) (lf 900819985864507444) (lf 53330676293661) (lf 53330676293661)) (node (lf 4899512329) (lf 138000521404464) (lf 4899512329) (lf 4899512329)) (node (lf 2056371) (lf 7453340383171314171946) (lf 2056371) (lf 2056371)) (lf 102261695397895)) (node (node (lf 10994736881380117200906) (lf 7527136373262611120182) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728707) (lf 1130512368456482842) (lf 1728707) (lf 1728707)) (lf 3383707) (lf 7527091322972686172188)))) (node (node (node (node (lf 106663500726404) (lf 9150485866255372320796) (lf 106663500726404) (lf 106663500726404)) (node (lf 130304007577741) (lf 9150503894947532996662) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287348809) (lf 792723702222815268) (lf 53332287348809) (lf 53332287348809)) (lf 3227925)) (node (node (lf 3422773267) (lf 105558888153128) (lf 3422773267) (lf 3422773267)) (node (lf 34638576115739) (lf 918839884214009920) (lf 34638576115739) (lf 34638576115739)) (node (lf 1153045214162190496) (lf 130849736343646) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3195211)) (node (node (lf 12483526811) (lf 9150422824656682041388) (lf 12483526811) (lf 12483526811)) (node (lf 8338874188302428700867) (lf 8486529206778466173004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893035) (lf 7453223280784909303834) (lf 893035) (lf 893035)) (lf 3506559)) (node (node (lf 12013887651) (lf 105560230330420) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 1130488178260787212) (lf 58829979607107) (lf 58829979607107)) (node (lf 16577781943) (lf 111063023206474) (lf 16577781943) (lf 16577781943)) (lf 136347495612427))) (node (node (node (lf 13221666949) (lf 8486511165991677591580) (lf 13221666949) (lf 13221666949)) (node (lf 1958079) (lf 1026920777712959542) (lf 1958079) (lf 1958079)) (node (lf 16711950553) (lf 1130500274902138922) (lf 16711950553) (lf 16711950553)) (lf 3277089)) (node (node (lf 1220755) (lf 112156226453544) (lf 1220755) (lf 1220755)) (node (lf 12953559213) (lf 9150593972437638709312) (lf 12953559213) (lf 12953559213)) (node (lf 107598678076771388835266596) (lf 747672311242735624) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490139)) (node (node (lf 10478164982626875768844) (lf 918828888023990316) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 125907571875973) (lf 125351439925334) (lf 125907571875973) (lf 125907571875973)) (node (lf 909419) (lf 828759099465662500) (lf 909419) (lf 909419)) (lf 94561490010123)) (node (node (lf 125355869642884) (lf 123151745466420) (lf 125355869642884) (lf 125355869642884)) (node (lf 12249124504285601103884) (lf 1130494775867523092) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2105581) (lf 8781623065464292442182) (lf 2105581) (lf 2105581)) (lf 1117019159478976523))) (node (node (node (lf 352267) (lf 94565113888808) (lf 352267) (lf 352267)) (node (lf 3959840787) (lf 900822187169611834) (lf 3959840787) (lf 3959840787)) (node (lf 6241869853) (lf 96764875751472) (lf 6241869853) (lf 6241869853)) (lf 3522861)) (node (node (lf 12416458903) (lf 1026943867054456872) (lf 12416458903) (lf 12416458903)) (node (lf 35738356162593) (lf 1026930672914841672) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846502) (lf 7453178237092054122508) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457387)) (node (node (lf 2080595991) (lf 1116987273641672748) (lf 2080595991) (lf 2080595991)) (node (lf 126457260597442) (lf 1026943867457142880) (lf 126457260597442) (lf 126457260597442)) (node (lf 974931) (lf 972878685722574886) (lf 974931) (lf 974931)) (lf 837769590141796363)) (node (node (lf 3288670247) (lf 1117019159478976564) (lf 3288670247) (lf 3288670247)) (node (lf 7449862223) (lf 1130514567211335702) (lf 7449862223) (lf 7449862223)) (lf 141303889002688) (lf 837755296490618908))) (node (node (node (lf 918828892453707908) (lf 100061329932328) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101717107957927) (lf 1035930175990972474) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690051161) (lf 138002669535300) (lf 53332690051161) (lf 53332690051161)) (lf 3350935)) (node (node (lf 972865490509791368) (lf 6863008545114027376684) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1597507) (lf 1117002666804592712) (lf 1597507) (lf 1597507)) (node (lf 8121000009) (lf 114359142170644) (lf 8121000009) (lf 8121000009)) (lf 3449251)) (node (node (lf 10625756967207516225552) (lf 1026920777309929524) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 110514274869385) (lf 1130480481410842632) (lf 110514274869385) (lf 110514274869385)) (node (lf 1126035161941164210) (lf 7453340386469849055280) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 105559156588551)) (node (node (lf 1417261) (lf 8412580088802280210486) (lf 1417261) (lf 1417261)) (node (lf 14564237461) (lf 1130534358689366042) (lf 14564237461) (lf 14564237461)) (lf 3260681) (lf 9150404801462079504412))))) (node (node (node (node (node (lf 286731) (lf 837755299711893532) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 900819986804178998) (lf 26941055082509) (lf 26941055082509)) (node (lf 14497120404) (lf 1130507970812559392) (lf 14497120404) (lf 14497120404)) (lf 3244301)) (node (node (lf 3288473613) (lf 100062672109608) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 900825484630753344) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12986944728738600517664) (lf 138001997611078) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3506497)) (node (node (lf 1269787) (lf 8264961094718503436332) (lf 1269787) (lf 1269787)) (node (lf 5570650179) (lf 112157300277324) (lf 5570650179) (lf 5570650179)) (node (lf 8120770601) (lf 7969786155846221561878) (lf 8120770601) (lf 8120770601)) (lf 3391869)) (node (node (lf 123158188531868) (lf 102260621656116) (lf 123158188531868) (lf 123158188531868)) (node (lf 114912455598217) (lf 1130494775062216712) (lf 114912455598217) (lf 114912455598217)) (node (lf 991351) (lf 1071971072335527984) (lf 991351) (lf 991351)) (lf 105560230330379))) (node (node (node (lf 4630585349) (lf 9150503880653881835548) (lf 4630585349) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 100062672371766) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1549304248956297302) (lf 1130534359360454692) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3293463)) (node (node (lf 12013707411) (lf 105560230330408) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814563866) (lf 1035933474257289280) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 7181459523) (lf 7305586267904576503816) (lf 7181459523) (lf 7181459523)) (lf 3490125)) (node (node (lf 18143888236557) (lf 8412580083304722071596) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953940559313576148996) (lf 1117004865827848268) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 893005) (lf 101165405290522) (lf 893005) (lf 893005)) (lf 85769020735499)) (node (node (lf 29140078370853) (lf 1008916274136809524) (lf 29140078370853) (lf 29140078370853)) (node (lf 13691871426) (lf 1130500272888872972) (lf 13691871426) (lf 13691871426)) (node (lf 140754200477912) (lf 130854232637534) (lf 140754200477912) (lf 140754200477912)) (lf 7114276875))) (node (node (node (lf 581639) (lf 1116978477548781596) (lf 581639) (lf 581639)) (node (lf 4362477609) (lf 7527136375461634375738) (lf 4362477609) (lf 4362477609)) (node (lf 51133398212635) (lf 1130514568553513002) (lf 51133398212635) (lf 51133398212635)) (lf 3309863)) (node (node (lf 1237015) (lf 6040502312) (lf 1237015) (lf 1237015)) (node (lf 4362592315) (lf 9150620994035402981440) (lf 4362592315) (lf 4362592315)) (node (lf 1062975421309026468) (lf 114361558433800) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375457)) (node (node (lf 88521223348365) (lf 9150503889449974857772) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412634141899923931268) (lf 1026943867054456922) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960527) (lf 114361558663204) (lf 7449960527) (lf 7449960527)) (lf 1008900880973791243)) (node (node (lf 10847144904496058220550) (lf 123151745499188) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306155323533) (lf 137998642167828) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986864191) (lf 130855843250270) (lf 7986864191) (lf 7986864191)) (lf 900805692213231644))) (node (node (node (lf 80999653353768227677749252) (lf 5771788328) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824083) (lf 102261695627322) (lf 12550824083) (lf 12550824083)) (node (lf 53332690034775) (lf 13960151157) (lf 53332690034775) (lf 53332690034775)) (lf 3473717)) (node (node (lf 10805747849) (lf 125351439925288) (lf 10805747849) (lf 10805747849)) (node (lf 106115691389105) (lf 1026930672914874440) (lf 106115691389105) (lf 106115691389105)) (node (lf 843877) (lf 7453250294686092181516) (lf 843877) (lf 843877)) (lf 3408241)) (node (node (lf 6375858207) (lf 1026915280154820652) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964805) (lf 9150621013826612281444) (lf 48933166964805) (lf 48933166964805)) (node (lf 13651122103079349665842) (lf 7969885243834116915238) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1035927976698888203)) (node (node (lf 3288670217) (lf 837769592289312822) (lf 3288670217) (lf 3288670217)) (node (lf 15034097864) (lf 1130493676758532122) (lf 15034097864) (lf 15034097864)) (lf 3252619) (lf 1008892084880834588)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265006121918684200988) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532857727317475340) (lf 900819988146356278) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48934106488855) (lf 138002669240352) (lf 48934106488855) (lf 48934106488855)) (lf 3260687)) (node (node (lf 10035244966473436856328) (lf 102260621656104) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 9076653868811560468630) (lf 900825485704495168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345441489) (lf 138002266046538) (lf 141302345441489) (lf 141302345441489)) (lf 3195205)) (node (node (lf 85231410240267290920763402) (lf 9150404810258172526636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 1035940071327088716) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 7305766419586253045782) (lf 61030076604459) (lf 61030076604459)) (lf 3506557)) (node (node (lf 2886000675) (lf 1116994970222805044) (lf 2886000675) (lf 2886000675)) (node (lf 7969930299079227113608) (lf 1130507969201946632) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 974935) (lf 104465953439806) (lf 974935) (lf 974935)) (lf 1035940071326973963))) (node (node (node (lf 10000343173) (lf 1035913683047989276) (lf 10000343173) (lf 10000343173)) (node (lf 1564849) (lf 1035927976699183158) (lf 1564849) (lf 1564849)) (node (lf 16711950553) (lf 1130507971215212582) (lf 16711950553) (lf 16711950553)) (lf 3375389)) (node (node (lf 12013756563) (lf 109957203165224) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 1026926274868363328) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369789603) (lf 936836692550352904) (lf 15369789603) (lf 15369789603)) (lf 3178841)) (node (node (lf 18143888187405) (lf 900814489246040108) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311491) (lf 7114276950) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315497005) (lf 828753601639006240) (lf 7315497005) (lf 7315497005)) (lf 3489988619)) (node (node (lf 55528894275589) (lf 1117002666804314164) (lf 55528894275589) (lf 55528894275589)) (node (lf 1663170) (lf 1130514566540247052) (lf 1663170) (lf 1663170)) (node (lf 140754200232120) (lf 8781541996272953114686) (lf 140754200232120) (lf 140754200232120)) (lf 1035951066443415563))) (node (node (node (lf 79791760605864921497911300) (lf 900814488306286632) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12886352044) (lf 8412580091001303466042) (lf 12886352044) (lf 12886352044)) (node (lf 12765570287955625001034) (lf 138001058758704) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3260715)) (node (node (lf 12282159251) (lf 7114244136) (lf 12282159251) (lf 12282159251)) (node (lf 4228341791) (lf 8265060189303468556360) (lf 4228341791) (lf 4228341791)) (node (lf 7449927719) (lf 936856483759947784) (lf 7449927719) (lf 7449927719)) (lf 3391845)) (node (node (lf 846764701413228684) (lf 1035922479141011500) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 56630151028807) (lf 1035953265466703962) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449976881) (lf 7010555472807673069606) (lf 7449976881) (lf 7449976881)) (lf 102258474123275)) (node (node (lf 127005875298467) (lf 1026943867054456884) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062962225558880396) (lf 1130493676490096662) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 210014640652350) (lf 1026906483658653724))) (node (node (node (lf 112710479093893) (lf 126450682724392) (lf 112710479093893) (lf 112710479093893)) (node (lf 1387172460461588500) (lf 1116994970223067194) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510338079) (lf 1130512370872401982) (lf 6510338079) (lf 6510338079)) (lf 3424567)) (node (node (lf 14563844233) (lf 819749693805723692) (lf 14563844233) (lf 14563844233)) (node (lf 141300197630113) (lf 8486511190180933402696) (lf 141300197630113) (lf 141300197630113)) (node (lf 843849) (lf 8781559983183671934988) (lf 843849) (lf 843849)) (lf 3391859)) (node (node (lf 53330676293663) (lf 1116987273641803820) (lf 53330676293663) (lf 53330676293663)) (node (lf 4899528713) (lf 137999045009434) (lf 4899528713) (lf 4899528713)) (node (lf 2023603) (lf 1071947978162028582) (lf 2023603) (lf 2023603)) (lf 864793387331960843)) (node (node (lf 10994520700901422022666) (lf 837769593363054646) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5839151123) (lf 138001058578458) (lf 5839151123) (lf 5839151123)) (lf 3416479) (lf 6863008536317934354460)))) (node (node (node (node (lf 1335443) (lf 900805693153017884) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 8412634131997808754742) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151126) (lf 1130534359092019232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3424531)) (node (node (lf 5570207763) (lf 102261695397928) (lf 5570207763) (lf 5570207763)) (node (lf 16711688377) (lf 8265060184905422045248) (lf 16711688377) (lf 16711688377)) (node (lf 123709555343520) (lf 16846028894) (lf 123709555343520) (lf 123709555343520)) (lf 3293511)) (node (node (lf 102814874558611) (lf 8264979109117012951084) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235342531) (lf 8486511192379956658252) (lf 15235342531) (lf 15235342531)) (node (lf 13355938164705535279146) (lf 8781541974282720559126) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3408255)) (node (node (lf 11476967587) (lf 1008911876090232884) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 1130534357481406472) (lf 1663051) (lf 1663051)) (node (lf 7986667575) (lf 972886383511928902) (lf 7986667575) (lf 7986667575)) (lf 126450683002891))) (node (node (node (lf 11074117765) (lf 85769021243420) (lf 11074117765) (lf 11074117765)) (node (lf 1958059) (lf 1008906379203444790) (lf 1958059) (lf 1958059)) (node (lf 2040025) (lf 138002669289510) (lf 2040025) (lf 2040025)) (lf 3178785)) (node (node (lf 29139004465171) (lf 109958276907048) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953559227) (lf 8412724209487914467392) (lf 12953559227) (lf 12953559227)) (node (lf 6778806309) (lf 828753600028393480) (lf 6778806309) (lf 6778806309)) (lf 3391835)) (node (node (lf 10478164982626875818004) (lf 8486403088396713525292) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 112713432342661) (lf 123152416637014) (lf 112713432342661) (lf 112713432342661)) (node (lf 130307430383788) (lf 1071971071261786144) (lf 130307430383788) (lf 130307430383788)) (lf 123151745089547)) (node (node (lf 125355869642914) (lf 112157300195380) (lf 125355869642914) (lf 125355869642914)) (node (lf 12249124496039062568972) (lf 1130488178797658132) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2105595) (lf 972881979425620030) (lf 2105595) (lf 2105595)) (lf 125351439925259))) (node (node (node (lf 13422895236) (lf 1008900880973791272) (lf 13422895236) (lf 13422895236)) (node (lf 3557187619) (lf 900822185827434554) (lf 3557187619) (lf 3557187619)) (node (lf 12765570287405265141786) (lf 1130514568956166192) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3440941)) (node (node (lf 12416376981) (lf 126450683035688) (lf 12416376981) (lf 12416376981)) (node (lf 12953575607) (lf 9150503904843137646664) (lf 12953575607) (lf 12953575607)) (node (lf 127008828350631) (lf 6272586616372495335436) (lf 127008828350631) (lf 127008828350631)) (lf 3359083)) (node (node (lf 2214846487) (lf 1026915279752085548) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768159698950) (lf 1117019159478976602) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 958563) (lf 891813892429758502) (lf 958563) (lf 958563)) (lf 126450682724363)) (node (node (lf 22542605918217) (lf 125351439925300) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731147) (lf 138001058545686) (lf 7449731147) (lf 7449731147)) (lf 17249018081) (lf 8412490002516081475612))) (node (node (node (lf 112160656171140) (lf 864791188308672552) (lf 112160656171140) (lf 112160656171140)) (node (lf 11437512784544503578662) (lf 9150593969139103825978) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376054863) (lf 104461457145918) (lf 6376054863) (lf 6376054863)) (lf 3473723)) (node (node (lf 14564139169) (lf 1026915279751774252) (lf 14564139169) (lf 14564139169)) (node (lf 9445602264933595480224) (lf 1026930673317609544) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 991333) (lf 936856484565254164) (lf 991333) (lf 991333)) (lf 3375481)) (node (node (lf 53330676293649) (lf 918834384642424884) (lf 53330676293649) (lf 53330676293649)) (node (lf 5973286921) (lf 138001460928574) (lf 5973286921) (lf 5973286921)) (node (lf 1859795) (lf 909828291610361904) (lf 1859795) (lf 1859795)) (lf 102261695397899)) (node (node (lf 12550774955) (lf 864791189785149494) (lf 12550774955) (lf 12550774955)) (node (lf 1728659) (lf 1130514567479771162) (lf 1728659) (lf 1728659)) (lf 3178761) (lf 819740900128636956)))) (node (node (node (node (lf 1089541) (lf 918820091930968092) (lf 1089541) (lf 1089541)) (node (lf 103915460010125) (lf 100061598629942) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526963769431) (lf 1130500274499485732) (lf 66526963769431) (lf 66526963769431)) (lf 3162391)) (node (node (lf 5570256915) (lf 105559156588584) (lf 5570256915) (lf 5570256915)) (node (lf 34638576050203) (lf 9150503900445091135552) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 138004682096734) (lf 1859683) (lf 1859683)) (lf 3260747)) (node (node (lf 102265051635858) (lf 7379562415175108132908) (lf 102265051635858) (lf 102265051635858)) (node (lf 1613893) (lf 1026932872340865100) (lf 1613893) (lf 1613893)) (node (lf 7315742821) (lf 828753601236353050) (lf 7315742821) (lf 7315742821)) (lf 3539327)) (node (node (lf 15235113123) (lf 1116998268757737524) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 1130491476795719692) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2039929) (lf 118761215950936) (lf 2039929) (lf 2039929)) (lf 123151745499143))) (node (node (node (lf 13221798021) (lf 9150593952646429409308) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 9150611981338590085174) (lf 1450033) (lf 1450033)) (node (lf 16711885001) (lf 138001058709546) (lf 16711885001) (lf 16711885001)) (lf 3162407)) (node (node (lf 10537312403) (lf 1008918473160097832) (lf 10537312403) (lf 10537312403)) (node (lf 12953559197) (lf 8486529200181396406336) (lf 12953559197) (lf 12953559197)) (node (lf 130307497435301) (lf 828759097586614280) (lf 130307497435301) (lf 130307497435301)) (lf 3539291)) (node (node (lf 88521223397525) (lf 8265060173910305767468) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369609413) (lf 1117018059967332438) (lf 15369609413) (lf 15369609413)) (node (lf 7449960527) (lf 7231916400593078714404) (lf 7449960527) (lf 7449960527)) (lf 819749693805658123)) (node (node (lf 1368103) (lf 125351037157428) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 1130496974890811412) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105533) (lf 1071965570348073030) (lf 2105533) (lf 2105533)) (lf 136347495776263))) (node (node (node (lf 614411) (lf 1116987273641295912) (lf 614411) (lf 614411)) (node (lf 12550856883) (lf 9150485882748046737466) (lf 12550856883) (lf 12550856883)) (node (lf 6510321741) (lf 138000521216048) (lf 6510321741) (lf 6510321741)) (lf 3178801)) (node (node (lf 14563942551) (lf 1035951066443415592) (lf 14563942551) (lf 14563942551)) (node (lf 175926223028272) (lf 1035937872303800392) (lf 175926223028272) (lf 175926223028272)) (node (lf 1071983720075411622) (lf 693631314737446924) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3506539)) (node (node (lf 4228112411) (lf 8412724198492798189612) (lf 4228112411) (lf 4228112411)) (node (lf 126457260597442) (lf 9150612004428334268512) (lf 126457260597442) (lf 126457260597442)) (node (lf 974899) (lf 101166210596902) (lf 974899) (lf 974899)) (lf 864791188308672523)) (node (node (lf 2751782921) (lf 136347495776308) (lf 2751782921) (lf 2751782921)) (node (lf 123709085556937) (lf 1130522263792844822) (lf 123709085556937) (lf 123709085556937)) (lf 3162371) (lf 864776894657495068))) (node (node (node (lf 253969) (lf 100061598367784) (lf 253969) (lf 253969)) (node (lf 105015777091751) (lf 9150620990736868098106) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690051105) (lf 138001863393348) (lf 53332690051105) (lf 53332690051105)) (lf 3375425)) (node (node (lf 972878685320429716) (lf 7084369473998944649260) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4765294659) (lf 112156226535500) (lf 4765294659) (lf 4765294659)) (node (lf 8120999977) (lf 828753600967917590) (lf 8120999977) (lf 8120999977)) (lf 3539321)) (node (node (lf 12953329821) (lf 1035927976698888244) (lf 12953329821) (lf 12953329821)) (node (lf 119311039013063) (lf 1130484879457419272) (lf 119311039013063) (lf 119311039013063)) (node (lf 991349) (lf 936853187909369904) (lf 991349) (lf 991349)) (lf 105559156588555)) (node (node (lf 26941055131685) (lf 8486367065097252634678) (lf 26941055131685) (lf 26941055131685)) (node (lf 14497235140) (lf 1130493677161185312) (lf 14497235140) (lf 14497235140)) (lf 3293449) (lf 7084387479601361141788))))))
set_option maxRecDepth 524288 in
private def p28041 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa0e63580f301da305c0928bc880a73a0c0f6821918c225ac5cb8e5100a6076c7298c3a80a73a0c0298c171cea2ff4728827112d62e5c02081ed042e313473285e10c3e18fc7358c3b05062f8c395815d019139967288e8303da0864630896b172e022c0208053182e15d42b485f7009639940118bc901d208e41454e75828239da728c053182e16c472882d89ccb0104069804b00462f224b5c053182e03cc63540539d0607b410c8c611cca023411c8c3b008a014c5cb896b04e231ac14080f917c6326c39580c90c3e178431b817b0902327a4b5c2391876011474181ed043231840468e65042e313402e85b105b20b6c0bc896b0c6d014e74181ed042e313411c8c3b031e0864630805d0b6239a416c82db00a539a674181ed043231840ed8217189a063c1388e751cd13a0e0f68e81845e39fe2dd85b9046a0892348c7010d2139f6381860a83db07b46354e7b8c6e05ea73cc1790102396431b4e778b620472733c5bb0b6e16c416c822f05f50d3e2f085f7009507b60f68235189a01742dd85b1047208bc61d8c61031e07fc1008c27176600dc03a81231cce0b6416d82e9182e014c5cb81b501da005c727814c80a7076c0468e65008a05e431b863b0bc2179c304863f0bf602040e380530096132c1a78027191232647048c809ccf08d462681ed045e31840ff8c2704022ecc01b8075047230ec0c782710502399c5f14e75808a071431f85e10bee022c7328e750002012a733c037036a005c7278bfd02ba02647338e7501da2e5a73ac04503b603240e28e738c4a1b8c3224e6797fa02640ae80450b762f240a680f3172e008c0ed808b0c370324025861f0e0217da279c7030c3507b60f684f3047208bc61d8c6103aa06dc6134e5d87620e7a728c2e918d5389e1e083aa8bdf17bc395c091013239722f7c0430b620b641388239019a30ec313818f038a17b432341ed9ca221742d8884b046a31340f684f30bde147c251872b0e5a215473385750ad20b0c71382d904e208e41178c3b051631840e286430bce18347398081011a022c60b80f3172d39ce48c839b0ba6144c38b8e6f8e121b62713cc6b05b61cac3968e6705d20b9c60b8e2718c139462d8884b10aa16ec2db8e6317fa042c73787c3029a394411780d705f539c632380810bda1842728c5b11ca20b62731c5b11cc539be7368c6a836f06dc00981bc9cdb16c414082e905b139962d8815502ae3992735c18f0389399e7338c9e9cd339445f14e678b6205940b08e6597c62ff4731c0ab0241396e12580810cbe396638086089c4f0234125865f12d7178430480811232327a4a1c123024a049c5e48bb3126f00d403a491987b20f5427acc891c463242279c4f30ae215a411c822f1876318427a885f09ba13b442d44f583b62e5c63584f500ae03e472b44f3923213cc2db85690dd30a542d445f38be61ba227ac5b90ae200c401984c689e713cc27a85010b7215c4260856909da24dc26d837b1c4d24de49b896b12b20cd41958e59128513d62b885b9098215a472d893b10be13d44b68e5309b9396e4ae896f066a0cac72d44f38b7216dc2b88569193613cc72b84c30982169c01f893b06ee32647038b969cc3005400d81b49cbf00cc7034e5d9c9e2ff2389c5cf0beb1c4c2fa87058e0a16d272dc9471cb30eb41cc8c9089e739442794e578ae6395619c83fe9c9f16c409044f39ca6326c2b8856917c613742798965881a327a279c94f09e6214a2f7c5ef1c9e25a44b28e5384fe31aa728c28118d525962b8856909ba13b44b24e4f9c9e10bc2f785b70ad20a542d54e4f92ae257c2348c9e923316c416c829718d517be11c85710ad217bc26e89648bdf0b0c48485910b9e1c5c2f786ef0b62246412c895712ce2dec252856707d6253271cce390ce1393621985a69c97161c2e84e498e12198a723c33307fd10562c98351082938f62da84891c7a1c1a722c59b0bb20a4c2d54e439c2a0072720c5f50cfd38fe2c885d08cd719fc38a866a9c7b1c243644665818205322f8c66505c217c43414e3b8e2638e638a86609c6f09ac70bc5b51c2e199271ac57f0b4138ce12981c304ed1bc637885668d6b1c5435a46a98e2a1aa2718c6fd0cc938be298833f079138b62b58e2b885e175c2d34e298b220b2413b4e278a02140c42741998332065c70f4e25855e08d470f43a786260e9a711c313075d33466688cd29c43175c2d74cd186d63342159c5b105720aca70fc5b10565387615e85c29c371b8c3124e198b6a1b4470bc6fd0e1538560cc819b0af9384e2d3859906c538462ec85ae9c1f16642d64e0d88d21222249c4930b85382e5c8844b172938161868e049c130de41aec30b06b9381e1c380569c0b0efc1d34e0387020d6a700c38107cd37fe2da82df0e0e1c243404dfd8a6a15cc6fdc2c10b8537e615f85c29bef116c1cc85211beb113c6f9c5b50d6a37c638a87049bdf14841cc85168d9f1c243674ded88b614bc6f5c20b1bd316d432c86eb0e19379e29a85c29bcb116c1cc84549bc711642284de18e2a1c4a6efc56d1bbb175c14a843d0b55376e058811a9bb315fc2c585a09baf0fd41fb801c9bab11642338dd387d6113a6e8c52708be0ed26e7cdcf083e10845444dcf950a108c5514dcd9b9a281c2118a209b9b107c2108a089b972aac55e841d1521372612285290415) (q (ReplayFast.packedGroup 6 0x26045bb81c1040e15c42dc8255054a19c438a866104d2068c0d582ed898628f20e0ca790b62096476781a303820b645bb8ebf1339070676781c118c60ba67338bef045e393c73a8017002239fc0da41c19d9e081c17682e905ce08d411c823d0502014c0e08b9d1cc6393c00b8011012206d40fe8c1b0aa2301260dc281008a014c76e8c1b1d72076c5c48b8102ae3b3260dce8f1d1230f47438b8b03e2022460d4edd8502011407c81dd17aa3a3c7448c3d18b607c432686f50c46032c2068c5e973b014c2dd8be517da2fac04681db17063b740188ecd01da07f4100814d00ea2e72176cecf17e23c5462882ed1e2316c4090811d0b76005c00880a51e2206d278ac5bb0b6e16c411f8bd905ed3c4e240840d09322cda788c21902a50a061408c2a9e1f1c5c35bc7090d6d3b3e12c82071d9e160c15286710cf21c5434586610e3e09a40d58e3f0ae216e42618b5108e22cf2767cf0f1c7e3b3c38b4f0f939611c44e14ecf8e1219cc7754a79840e3b3c12c8a789d9f081c4c0825514f30a9433887150cfe229e12382de840f16c47678897040e229c163816905c229e434042079d9e081c7878bf105d22fba787cecf0b622f660bf811c840f081c06385b1112e15d42b482c3059a221c467c2910511217637e86fa8c2318440404207840e21c2356cbf11cc62f62103cecf1e1e03742d8889704aa160c7888f0f04d602d413481a31d9e16ec2dc8573179639d45cd84010d5a0bb45ea8229040e2172356c41b0b62225c46c88a7058e1ab44674f119e1e16c444b82550cc21c5433882a5058e229c7758291110d3b3e2d888970b7616dc76782c3058e0b34453888705220bd2787cbd71cc62fba356c58f07d611c420b85d10d5a1b3438e4ecf8b62225c46c88cf0b1e11c42e887170e1219cc7674a798e1219cc53c4f078b0609541354a798b623b3c44b44e98b622a0453c84e914f93c0e16d85b11e0e3c0a786c5b11e19246e2d8891b058e24a2786cf0714a53c2e5f48bf10aea15a42d88bcb051e09d478389ee9e130b9c5f74f07859a0b1c5004f05854a390616f8e410ce13c0e16489ee9e0307d432686f50c863bfe7488efd8996152a77dc58f08d6174277cc25504d13bde63883d718f53bd62d881fb1de7005c7274ef1814a0482777c46917f53bb62d880a50286047a775c259059a0a92767c2a504aa21c2759c23d00a63b3c7594ee997d6143c5fb4ecf84723b3c0ee8c2c9c17382c5c14475821a11d45fd4ec587b20f547624ee788e22f82772c1e118313b8e0528e4e9d9f3b3c11e82809dc306540da4b999dc23b8c5cc812517393b8e0978127176d3b865dc8be502562e7a769c0f91da53b6e2c18eda9d9f08f47674edf981a055c5ee4edd81e6038475a4edb84aa3afa75aceb5179605545e64ed9980605540ab8beb1cc62f4a76bc53d00a53b3e0ee8ece9dab03e42b98ed381da1002768c0c90132024c5db4ecf9d66014a766c04500ba14f42a181f11837020473e864a9743306c5d08ba49d87311c7118c448bcf0114040860d0bce190c2a08e909d77022c0438b7c9d6714f442e4c1b840e080460d4e6d8c7617ee37a85fa8bc301140ed8eb28503014c11c85b11d8e3aec76185e11cc60a047368be905b2300416d815501c2035c5c38bbd0082049473c45e184723b0c75d8bd10bc2059461c4ec380ba08d46144ebb811a3b0c60045e184722f4475d804300a63b1c2d880810c1218342f085e70c6e188c7668c0105d20b6413880c89d9b3aec02185b10192032c13882d905b605f42358c389d97143c61a4ec9824605e2763c3d707b63b1661a8e231865033602180811ca60332761c08b01e62e1a75dc09101323aea760c41318713afe1348e3905493af638a86709d77393c5f44bad9c460eac5d683c119093ae6046808b17093ade0798b889d6b055c0ae8be4974307fc5d04eb38046012a758cc3509aa320a757c7030c093ab65f48bf709aa388c5fa4df18ace16d46f886ec9d5717d42e84ea98afe17d47254ea7806e01d2728ce510c853a9604080690c121c043014ea3805a01d2750c5b10a7a29f274fc5bb01b63a7606a814c92d716ec016802f02a11a5e1eb83db190517b631f86470bc217b42fb869712d53a6e2f38e998c1a020274bc0810c1218342f085e70bee1a4c4b5c96b009d3a5604083550c1a1bd43494e93982a39b46344e91831e071a747c05d1d1b08d461e4e8b9cea3012744c15502ae2fb47318bd49d0f0f5c1ed8e8598ae388c62a4e839c46321a734cbf51c462fda732c09903d939660258001019107b60f680809ca7188c728c6f50c1907b60f6860e993705740b08be092d700141aa496580b601745f54895828e24da395c7010c3d19260218025011217be02585eb810239642fb45df8b6207ac2a2889485070de41a34109845e0422029c053045e31820f6c5eb0c4a0322029c05303da16ec2dc823f021308d4111405384721cac02981231cee2ff474181ed042e31346358109182e0ba47368be301ee05742f789651935042674181ed043231841418b970116085c6268c3b031e01143958053024639dc5fe803700ee01740fe85b11cd20b6416d824b0cbe32642f083c50782177c3248c81192207bc01383010212003a141c053024639dc1418bfc8e57014c0918e7717fa3a0c0f6821918c208e461d81db172e) (ReplayFast.packedGroup 6 0x2f7278dcc9f089613d278ccc890b96321a78bcbe307ae2f7278acc6f18f2388c2258c709e273b0c2258c4a9e1b3b8c6264f0b87620eaa784c1091dd33ba45fe4f058a1e0e92781cbf3004e0da40264ef3832606442978df0873b0a7c005800d022a0e740fa4eef8b96317a773c1e706de3a5e0208e96865f0cbc2634ee38b96312a770ce23191d1a5e34b8c8907a6324276ec60901013b467138c709d9f0b7414f89109d9b25945f5818f1ce139a61ea83d91cd13afe1ea83d918e23ad67118c6e9d132ecc7138c989d073a0c647462789aa189a740c50f14d939c673881c68ddf1c2437785669cfb0b1c43a49e58592279260fc2c9183d399e2d889f9059a292a72cc4711491394602081d7004a012a168c29f05a1187e626861f184d39062878c8e977b00840118ba31dda2ef2611c041004e0dd4026462786d20d5230dc0410bfe1b1432381c50012000c30d45ff808217fc3138e5892330f7448c4c219ca2072260fc5b1058e279a5ffc5cb18992eee628827517a92ee67818a5294cf003c0408e7d0bc5194636286508c3f065c30f4a5d832e089234cc67d0d31263601b8217032e06d237dc60b0101198e61e829f18a1187e2d8821303f5168601d8ee08a0f17ec303420788b20fac2338450823b01740f74109840e069472080e5023a0424779861f177201244c6829103ce3a240dd85b90ae213042c3857f1cc616c428386630b42106c07e80a5003a0cac52e8a8f14ce26b2331c6f90df61c2437e86630d062eec16f85b1058e0ce452e4bbb8b62294c77c899c8c3f398c2dd85750ad216e473a8e811ccd042608e80e5021239d460d41099c8203947318bcf023a06941388207008216ec2ba85690b722ee45ff808902ae04241478233044e3bb45dd80230126032430f87010bee141c02641098b7616e4084491b845e088a08ece4101ca069410380491d6a04744c68ebf1cc615d42b4828f045a079c60f411d81ca398c7208eb51dea081c0d285750ad216c408e8e75184205fc75f828f1846246c5d0822d183d3afe117827f183e076c60c4eb581ca3a2477981b49d1f09041724e898b6200440904e67851e08cc11682249c8307941034c4f858e0b7a60dc5bb17b316e41148bc78456089a5dcc0e5034a01245dc898d052a277a5dcc1a501ca01244c682950522081c2d88ac91502299e1638a6696df0ce42604a6784aa3b6c15281e11c8126367318ee301f5233e38b86738e1219ca0e0c57307fd03960728bb70382233c5c141c1840e07040f38bec919f03b45f747698b6e3c4a0e0c1c11e1207040d285750ad2233c0e080e514ce2eda0e0c22f038119c6185835a838303945db81a50aea15a4116828701ae3c2a072c1a5040e2fbc14880e501ba03cc5c181c11e16079c1168bec838309fc11781c081cb03945f685bb016a05345f781a5052219c45cc864f17ce1da411681a517de0a441038be91e16075c0708b828ed3039417446718b621fac408880704aa0b1c78240e5816a15cc20080b517ca02340d28bef052a0a44138820701ca03e45e58eb51706010c768802303b6187c5f4870104fe17dc5f8804d05ba1404564464f84323a9a174c22f17d90b9e0c2849c83832fa40ed8bec834b0b9c0e082cd0b761da40b482e90c9e2edc5b781c11e063c342db82c305ea15cc20080e501f22f2c0d28b828c9f081c0e082e705d21da45dc82cd1cc616ec7818f0d0b6e0b0c0b482f50ae619c45e38b79034a193c4c64671946211c43384bb9859a05a45dc85b70b763c0c78682c302d23c4417b4bb99cc616dc2dd8f031e1a0b0c17b8bcf1302069c126890c973b16d437c87090e0d2dc619f84c68ed3070417382cd03823c0c78685b114621da40bf8185023a3bbc51b476985d207047818f0d058616ec2db82f517ca2dc45dc8e63179a06943b48b8494f30044016876b82a6047a3b4c5730c9f03e420041a5812616ec0e08f031e1a16dc16182f505ce0b3c3b5876905d2081c02480c9052e03f431289811486106c37182550b0e168432786f90e12198c3398269055206940d381f085d316c477882e8931b2e547818f0d0586172c4c68b968ce30b3451342e983823c0c78682c30b7616dc17482f301d20bda174c1c105863c0c78682e91706081c0ef822d17d10ba62dd85b701ce03b417a42e783823c0c78682c305d219c45e582e714cf16ec2db80d701a60bd2173c67105cd28062188400931b16ec2db823105ed19c61748e630b6229b47738a6685d316c44f7859103823c0c78682c305d219c414b898d1502160c2d88a6d0ae6100420d843114ce168453a83eb08e21be435b8de28ce316ec2db85b117de2f6417a42e9838216c44f782751e063c3416185bb0b6e030405e811f17de2fa4074822d05ed070610381c105d22fc47718573080216c4536867114ea11a463c46718b6210f421d8a810a0e2972174c207047208bc33882e9185a313c0ea8c208ce316c40e089ef040e08bc11e82390ae215a414081c305db137453e42e78b6229b42b9840108623bbc53a41c183820b9c0d18edb13010b9e5ce8a7903820bb411a8a0105ce081c2dd85b904462604486858304aa069c75f42ed838226040e0820704aa0a9433886790e2a1a2c330871f05da306c52142ed8b0615c42dc826909fe068c1764c1b8ad216dc2d5843d144e3bec51b4b9d8382))) (q (q (ReplayFast.packedGroup 6 0xd245b6409d813a08c448c8c9f07b60f5c7708f18813b08c45ff815f00b601041188081021a16c404e83491c46027c096829f1c8229b2096c5cb0456312a04fc15f00b60104040860b0e061a74325862b021a11cc27a829f031e0e741cf811303de0ec4032812303fa01ec5d9409d821a15c42b484e51e32225c30587030c9618ac0af810d00b616c464f8b7b08e60a7c0c78a6d022604540f78a6b0b92250c04a809f013a07f429184d31be22f240968895176531fe2e58c988a170e745368113022a0e7c28585110b92118c04f809d1be131f6381869c98f73a9408a4c318082020430487010bee013c0018e7097ff30e42e58c3a96e730bc44b868c96db139444bc4d50a7a2d5236cc22b1881187e0af810d00b6002c1818115053e06e20fac23d0d1907ce0408e530195064e1158c4c821f18ac325869d021d064602084cb03be39c2087c29f02be016c2268447073a143c1d081f503e60ec42978009031a064c0c881fd0b8e043c09180651be22db45b9803700f9186e36c87090bcf1c5c2e644738c121c042fb8c4d046630ec728861e85db09d430d41b9846e311a086c10d03720bb47118c8717fe11cc1aa8c790bce326c0aa8e928bcf327c2f383db00b601040c7822f09aa225c738435588e6016c0af835488e7020c7934355993e388c64383db0082020430487010c060d5462f8c971c4e189c5d843559c4611cc64f8c8707b6010404086090e0217dc30686f50d2608b464f8c8707b6010461c84d51e460d525ffc10d0372327c1768e23190e0f6c02d8c4b046630e426a8c31046a31e40af8bfe986306e4625808b0456317a5ffc233187211cc7118c8704563a5c44bc1db18bd11ce7118c8706d231fc7028c9685db04340dc8c9f191e11cc0458c5f045e31e41158c4b0a1e0a7c1168c9f0a8215c42b485b105d911d661c8c9f0ae215a42d88c8709ca135453e4473821a06e464f8c8f07ae11cc63c82351896143c23a85e7847230e223ac10d0372327c11a8c4b00b6041c2d8822f18be076c2f38475112d11ce08681b9193e0f5c02d804102be020430587030c56192c34e84730466312c287829f1de607d4004810e88e704340dc8c9f07ae016c0af80410102182c381864b187211cc625850f053e063c0fa44738372043464f822b0aa2317a192c50d1be106e6086847303720c945ff8c31010608e47684c3183720434239832517fe24640b0805b0082020430487010c0630c411c8c510c4e3b42618c22d06492ffe0b0805b045a3ce411685cb1232010404086090e02180c6308e890c4f08047858e9a864b11cc0868bff064a022c0418ed1045e3cc2192c10d08e606e45ff868d075e0c3417e8e231232058402d80410102183437a86930c4e08bc1928c3109aa0a02313c10d0d1a010478a8c2f0c4e31b25ffc3af061a0bf4711891902c2016c0208bff0102020c2e58e8897ff172c30686f50d2624640208c8919020da4238835285030a0461643258d1a30cc61b8c54837306e4192823304723102192c10d03721a34239891902c2016c192823504560ebc78a8c2f18a20c3426a808b03b63cdc636468d80a631ea192c1b9188211cc11783af061a31f20dcc473021a24640b0805b008216ec2dc83ab075e0ec400d801505fa0c345ff8233045a3c4c6218c3d004e0da40458f250102018430482250e02180c346806b064a2e8425a81b897ff11cc5ff822b1e023ce60458f319e5a389c62c4f01821a11cc71183af061a24640b0805b0082020430487010bee172c0208c3b1912318464081db004e0da40274bff821a2ffa74dc02100d511ce225810d1232058402d8c911e02311c2398c71047208bc7738e9a88e7112c08684729e0304342258c91046a172c6384ee781163cc274dcc3518ae30de0ed85e688e7172c648410d80b601040868473186e388c11b83af190e312c1868c7f004e0da464b8e271762020c118823b18be30e4100818f03b607bc02785fb0c9930de239810d00b601046478231047608f411b8c5f187231e4625808b031e076c0af8c3707363c0261bc0411e6511ce61b8237047608c4225816100b63b9c71183ab1c4e0efc1d782fd18fa3cb4020854b099630c4619847318a930c602083d91d3630c2796c08b01062e9a618c0410d26190c1aa83691862314c0c781db038d31f6225816100b601047928c3d1d8630a4621808300420f640ed8c7c9dcf08dc11d82310082311c62b8c35011611ce0ed8472990b022c1ec84d11dcd11ce0c7854b099611cc7384c37847608c42258c8b1c460ebc1868efd186d31f61b48f2d010130de0b0805b186e31646428c7d03b6022c1ec8f3786d23a5a79ac1db1ce13cce77e8e709e6308bc62b4ecf84023b3a752c001009904360868ea5047a31e2752c29f046e312a086cf31021a08f478a410d9e62112c085810d00b601041ec823d1da23a946384f31853e3cc411b8f129e630a7c225810b021a016c02083d9046e311c7928ea58756020c01083b11d493cbe11b8c489e5b18342fd804e9e5712441f34f29993e104c5f14f279762389c64b4ed198f231cc5d5844b1da13c966258ba51892112c7138c469e4700140264e418b9639024a1cc1718f6250c14f81fd022a00240f74f219e1a310278fc61301013bce22e829f0a1e112c226839d03e607d41d08b790b8e3bca78ecbe10896) (ReplayFast.packedGroup 6 0xebc5fa80190241072e04e8231074608ac2d881210122398c00081090082001408984731d8630d45ee818f04ea032431286e30c8a14ec0e544738b6204840488e6300020424020805f07ae143c6148bd304ea032431286e30c1e02040448083180639d45d24113800200142d881210122398c0208c4d193e09c402e89190c4a1b8c307811301010e8e1158354813b08c400083a3075e0064727809c874708c41a4800102121a5c086822b1e1a0174720839d8b6204840488e63000200145f18f29187609d406681138112020c089435580023c22138c04117c6059c61d41f582c62f8c5ee81ef8a1e2f4a0b3c2750191044e60b8e7517650436000809d97fa172c5fd407d8d2217da002c16302ce2f847318bfa80030434000808b000a01f47968c591c4e3b9c11e805304722254615407d845e0016000808b000a250c1168113021a00040418005013a01f45d5868d185e389c3318c70832730bc34685710ad2139463784d516a901f608981e9021a00140c9834908e616c40868113053e001403e8c3a832716c40868113053e00142b8856909ca29ac4478005021a16c45368545187600040448c170aea15a40e18c6b13ce04b606e828e82270004045800512861b64002812d032502766398c990b96325a002c001011604342d88231000a314414f823b185601f60ef888e80f710ec24a4001821a0274000807d03de014c11c81131d8e076c03d41ef847a01f20c4c1ef18ad01f6000810d0b6201f40c4891903ea0a7c5368547193d092e16e8a4a83eb00040c4891918f1062611d800103123afc63c418983ea16c4086807d053e062461c81db111d07d600081891d8a076c03e829f0b6204344474189813a00040c48e8503df0f5462f41b9983e399a0c4c001013a0f6462f407d800201f448c8c9f07b60f5c741411585ba399a089ce8718c101f6000823700fa3b0c1ea8c4a80fb0f646254005846e30f2000c09d021a07d4000800500a608e403e807b8a7a2362002c23d000307d4086805b0082058400082330102182c381862b0c961a7400281890496044c3468c6f1c4631c42878f050746002c00683b1022207c409181fd040201ec5d5411382c2016c14f81150226002404a812303de07f410081ff08e606e2125c189000a058402d804103ea020430587030d3a18243808603021a092c639868d073a31c471386271755092e0c4800502c2016c02081f5000208cc040860b0e061a74325862b021a0a7c08a81130012025409181ef03fa08040ff81b90b960d520dccbc91766309c01d8074831300140fa8001046615446264005847600060b081f5021a016c02081b901021824305860d0e021c0c37a85f70c56192c34e86430a1600140008c7318de30bc3468e2303b631c47488f0509960c047048c6c800304340b0805b0b620a7c5368115001207bc1008bad00023b2c61d400182c2016c086829f022a000402081db00950016285816100b601040dc80810c121c042fb81f5000a31cc6378c2f03b606247048c6d004e09c20c4c5710ad21372002c1b917fe142c0b0805b008206e40fa810d03b6092c0c484cb0a8207d40ed805b0082020430487010bee13d4644800504e3013c1b283608497142c0dc810d08e631320c4c0810c121c0432f85b1054239c41388189183e07ec0fe824a8a1715a40dc8571069213940868b7303722ffc0dc81610ad215c41a484e5021a225c02d81f5190a327a0dcc16100b606e42858b77185d142e02d80410102182c381864b0c5607d4086829f022a044c004812303de07f410081ff16da187a0dccf2f02c206e40fa82371d8630a42e4836500b60104040860b0e061a74086854b03220f8c0068e5c837306e40fa810d00b60104040860b0e0618ac325850b185e0a7c08a81130012048c0f781fd040207fc30fcba31d4e3062285c60d0dea190c02081db1dfd06e60fa810d00b6010479782371882057c04085c90c160d941b48703188618ac34e8e050c3e06e41cf828187620f8a0fac09d021a316414081f518c208e4615850b1d0a225611a8c3d0cc7143c0ef88d88a1708e46158c610b7615c42b485b90b620d2426a84e516aa29ac74681e90a1e07ac62b89591c4e08920fac281058614e40fa4281813a250c04e8c5102be2dd4086805b008216c4040860b0e0618ac325869d05023a1411b8c3d0cc6142c62f4281813a31440af810d00b608dc61e8663112a04541b68369012a316c62983fd1781071614f827513cd01f60ed8280800b016c02080810c161c0c34e862b021a007c0028001000600841cf8111038a2ecc1d8812303fa01f20e2c05b0082020430686f50c8604340ed8e5b038a09c460f4b77831e2db60c8854a928731447778c60912b016c020809d0102182c381862b0c121c042fb81e9021a198c63d45c980b630a40ed8efd1861171662f841317a9134e34c8352813b08b404e44738b9616c46438c4b193e388c14f8e81191d0d56086805b193e312c1aa8c8f073b0c0c78243098826032a0b0c15f02c231e204ec22f01390a866108080813b043404e82a104623bdc04f8eb48543027463c809d16ee30bc086805b008216c40b082310d1a020430587030c56192c34e809f18de388c638822b1882063c2878f0514da07c41d1800b060e0c2415085c50a5e04442318df0813f1a3461785710ad2)) (q (ReplayFast.packedGroup 6 0x1ffa084c29d089a111c2e380e58a1a14246f8409f8aea15a414780010b622e1c5c08b8f1c160712027c0070462027402780db000e08c404e809f0692013c0728c71180e3c54346850f18e60e0474f8003106e049c5d540e5869202744b280e50212172c7414109853e16c41eb850f0eea29b4225810f182a1c0c3058081010a2ec464b83810005039614f83490b62305c78d8c9907023a7c0018805024e2eca04fc04f01b615a42b884e5009e16ec2d880e518e230bc637868d013e13542878a7d02163a7442140e580d6033664885cb191d01ae14f806b0a1e172c23a406b8ad215c42728c89193e112c035409d9dd20392035c5b1053e172c53584d11875013e00085b1171e2e445cb829f0a1e382c536401f80022e4a003c2311e41000e01680568003000c11c85b1003e012c0018001000e08d45f54007800e00045f68be903b6007c7118397000604242b88569013a014c2728ead0bbe216c73f8e2717f1007e00182350b62013c0908011002e398c00380030002042404e8053021a007c73a8e7f1d6606d45d0401f803e00040848ed90a1e3b7a00fc00300d608e400f406b819a000a00fc06b0b62012c03580071c46000c000804117d22fd45f681db003e014c1ed84d5046a3b32035c003047201aa089c17f05f501ae001806b019b0334117861e819b022c001800105d101ae03580030002042404e853f00a5027611e800280d7000c11a806b00ba017c623406b800204240038003009e08d411e810d00a6010404086090e0217dc285850f186e30d2027c003046a08f41aa4007845e000e00085b100062fc4090801909ea00040018109000e30bc1198c410a1e08ec34640078002000c356800702ca31e2003c09d000631440008bf10b6204840528bc30c3e17842fb87010c12017c020808107aa31e2001c09d0002000c00382330476001471180010b620e8c2d8804f009600040208bed179625945fe808b07b6020430686f50d260ebc17e830d17e60da41a9841317f5013e00080411cc62fb44b28bfd01160f6c04086090e0217dc1d7830d1e05001e0008005013a000c71183970002001c7428bf51866022c73181db0bfd001e04e80030b62001c025c12100320eba003c01f072e00040208bfd17da2fa475683db0116076c1d7830d17e60da461885ed000e071a00fce230002010411b83af00320c347278bf317da2fd45f48beb004e0da404581db009e17dc380863f1dfd000e00081090312000c11983551cc607d40c4800304660d542d88121014a006404e861f019a010400f8c83178a311c011805d0096020448c8c8e8097010430487010bee012a00fc189000608cc1aa85b10242029400c809d0c3e0004084810d019a010402f801f00d6020200fc001021208cc02086090e0217dc00f850f188a2efc011804b809a0d941ad401f8c121c042fb80411792008c0f3804a80070004002809d0312033400f861f1cc6000c3158e848007062404e80cd003e398c2ba8569051e044c001806b87aa0f5c64f40039dea07f402f85b10242024473b81230c3e398c02080810c12183438086f50c0617dc311827102ce000c5de80671746012c10b8ee48007017c02080810c1a1bd432186090e02180c0fe80010212076c72d853b183e39c40e483990006062c13a806b179e085c5cd416780822f540b38c2a822711cc089401f80022ff41aa8bed17ee2fd45f4805f07ae00140ed808b0002042402080810c121c042fb801f179609d429d82a0803f076c0458001003e028c2f08bb6803f00040208e5100962f9c00f8027032e00741858bf2819b062404e80010212033411983551cc6187c0fa83550b6204840488e6306921a5c00081090082064402f80810c1a1bd431181cb03de143c79480ca83df01041848c4a839707bc5f141918082311c5ee8c8f00ba104c0f9410d98ae30f42878c60819b00040028189013a0434731861f0b62048404883490d2e01041a780810c1a1bd431185c9031202740868e63069e16c409080910c3e0d2434b8191019a3bd40fe81ca869f15a41a4857109ca017c6488bdd191e3ac420987968397076c1a485690ae21394020839d1cb6135475082c50541033662b8bbb17aa171402f80cc8323043430f83490d2e01042a38f0d0226315c02e818f1d623cd20c4c23b0c4e0274325861f046e01040c48c2b18522ef461c805d1d8a020430481e7069d062604e81cb0c96398c30f85b1024208dc00c818903b6197c2ff836303220bb45ee45ff85da2f6a0c8c18f00ba010426581911d220f543238be10d8a09d42ff4189813a315c62a805f03120d8a32fc2ed17a5062661e8189031e0642325c00117ee2fa4000823717d6063c02f8bed011600145fd8e6916d9072e11d81cb1cc6189c04e861f046e151c62b862b986a2f740ed82ec8c4f0004002461f8112022c7458f2c8a8f0c0c1e9805f0b6204840488e6300820204304860b0c1a1c0438186f50bee178c31186430a16151c2e4cbd11d82032a2a3c5b1024202940488e630082063c007802317822ed40ed82751cd5142e2d88121014a30f45df85e11851072e0008bf7047602740008bed00022fa40ed823717d6063c1e9805f011601040028f32813b000408485b1046202745f8868d024200640e5850f09eb0ebc63841cb8db2027611680010b6202740e58e230747) (ReplayFast.packedGroup 6 0x6e408381a50736017c731809d000216c45c38b8b1d722e045c2827502c60b7404086090c1a1c0437a86370c46027c5bf80a51d92047a04fc0930191013e116822b000e013c73185750ad20a3c000809f0b62048400880171cee39d408381a51cc615c42b485b9032e06f402b817f01ca08c40e28e07070213041e784dd1e1a06ec0708c1b184a32445d78eb10406242a0e2c5b9079a076a08ac115037103960728bd6837b00045c6419781e600045c88b890a1e08c45cb404f800e013c638822b020e398c2ba8569051e0694620850f04621a32096c12d0371059e61f850f18d5013e11580071cc615d42b4828f009e064c02b8231020e06942dd85710b6e15cc0b382f5032e06840e28e0707020e2c07f831d014a00720c9c02f0325065e2d88ef1032d064e2dd85b114f1059e02785710aea07bc0de81a101da398c04e8107034a15cc0c9802d00ae381c1c0831d003a02440b38c3517ba09d40fa4167813a072c0b381f582c6032431286e30c8a14f461d8c4d184e076473541938b76064a0dec04f01da15c42dc80311c0e13040de40e18372072c1cc816701c106f62dd85b1037606f400b82190ed507be08381c50349076e64581b903960e6464c80e10a1e09d461441c5991631242878c98832f16ec12782190327054c73b416784ea30a42878c3a825b0e645eb80e501c104561cc80e081cb09d461640e1825a27d204ec043008a2f42027c107034a00045c88231172e143c1158b88800f001c119804f04760272027c04f18c6013c0c980e0813f065c5c7404f81ca038400385750ad2013c04f80f301b60a2411d811518d5027e070804f013e07d20afc38309b5013e003823b009d045608a8c6481cb001c070800104662e240798c3e81c3001c04f80e10476059a070c5b70b76027c17b80070466039462b8c0d188e0b7414f80e081cb16dc2dd809f05ee001c0af81db03de09c414f81c50392001c04f85b70b760bdc0ed81ef04e2057c14f81c5046615c42b485b91c0e015c1c584db098215a42db85a7053e0394274810d0a1e0b7460b4271846631341198ee284970f5c64c41ef800e027c2db85bb05ee08cc0ed8c4918fe0a7c62f8c1505ba03920edc23b000d07162dc85b1005e00b44b5803317320f3c40288070732200a0afc23303dd027e1168007800e027c5f7800101e62e0a003c007013e2fc45f48bed17ca02340ac8bfb1cd207740af855117f9057e022854b046e132c766409f813e057c6318193800203cc5c7415f813e001c638815f02cf1a342a88c5082bf057c61741618062015a0afcc0702aa16dc2dd82f700b631e41ea844b046e314404680450102183437a86431882057c02282471dfd057e6208c51008a16c45258ab303d6077472d412d858e058208ac5b1053e064a066c44d088e37c204fc0cd013e00040ed409f813e03340038001022a092c5ca41158aea15a422581c5025a06e204fc5b7000e16ec179809f019a03cc02740e58b62292c0b38a52819b027c07280cc821318dc0bc40e5800e0b442db85bb000e0bdc04f8109009e04540728271187104562db85bb05ee15d42b482a11829039601685b70b760bdc16e811501ca14f455940e582be016c046804507ae020430686f50d2616dc2dd82f704e20b7407281c905d10396223844d16f20f5c02285710ad216c42728c87060613541ab8a51158a163c14e80e4822b15d42b48c9f08960452084c5b70b760bdc0a7804f0212305c2e58c14821316c416e830904e22de45d88127101a1ffc08488108613327c5d9844b024e2032174c5b70b760bdc1388c9685a316dc2dd82f700020ba45c542718aea15a415041db83b62e4204fc237013d07261c08056813f001c000809f172207240edc0f318c90726623829f18ae16ec2db82f7181a0b74070c5b114963964647409f800e03840ed809f0392112c125c0f318d107d62dd85b701e60bca04fc0070002027c70580dd0389076e625844b038a000475b40e1800e16ec2db85b105ee03846148c2b18020a7c0ed41918c1e0202070c0450b6e16ec00382f702be016c2d881ef03ea092c14f82e904e2112c60a82dd011a294c1cd80810c1e1b8c33d82d10322038463442718b6e16ec17b85750ad209c2174c5750ad2317c150c44b04e3071410b81b8849701842db85bb05ee15d42b48c3d18063c9408ac115038a085e070828e83eb16ec2dc85b1044a053c0fa829f042e092c2258c151d9e2ec2125c5b11496245416e8201173d085e2d88c05174e317c093844b100907d661e8ba51806312c09382dd089620320f7c0010b622e245c58b851c160a7c12541db85ba292c2258c38839303cc0e2c5bb0aea15a42db828705e606e20cbc0f318c5064e2878bb8831310ec24e41618b6227bc4f3839913c501ae1f58df6809f00045cb85cb1729001e115800702c200145f840078002013c118809d000e01ac0c48b8f18e21a342878c6301e600045c783491e2a31cc1c08057005e00b44b58b99106d0626066829f0aea15a414785b10312064c53681cb0a1e09d461d4193831206462258f1d04ea30e20c4c29f0b62279c4f781678896143c64f406b800e08c404e806b18e21a342878193089631e2035c569046215c42728007013a15d4027828f0b620a7c0358c3517ba3244758827513d901ae003823100d60272087c7ef0592)))) (q (q (q (ReplayFast.packedGroup 6 0x18f631e833f0f6a13e43c4463d8f1e1b0c22d87a4876f18f434583b68d870c7c02c805f0f1e149c1dd839b0eae1b062c182e88d271a4c3c446bd8dc211d46e446b38b4e15ac26146b184a6134c13446938f4a100434d8797089a1adc2c784710e3a1b2435885d10d261ebc22c84848d2715b432c87bd0bae16ac32c87bd1bbe0a5c34987668d63163c2b686590f7a10743d785d71bbe16ac3b382970f060b242e846ad8a3e18f234dc05b00be0fa434d87a48d4f11c422b45178a3a145a352c2c7054d1a5e02f805d0a361a5a350c339080d09e612982c904f11a76174839d0a311a6e22b84710f2d1a5e3dd85178a7a145a349c2c90f051a3e161824a8d170e1c35146898d92121233ec46908a519ee29383b88cf30314202466f895e12b400e463988c218e2322c05b00ba0ae4322466985721d22323c2bf0576191c3c182c50ee5198e06084008cbf0914106465d8572170a32cc5030e7119562168e548c970e741744649856e170a323c05b00ba0aec15387728c8b1dcc3ab864384aa0aa231fc05f00b20ee231ec05f00ba188a31dcb9d1c6918e602d805902ea04e2311c4a30a310dee00881b482f30c2c1bd835a80cf05e431180668c6f00e403b4635807606ea319c02d00ed18360558118862f0c5c18a857c892712441f042eb89260bbc17585c289270524249824f00e60f9210ec21d0c19141e28380688c6319ac16f462b88b20b42146c21b0519189e17f83528147028c068462582f601a4311ceaf0c71187e12a82a28c3b09a4724868105bd185e0658e1b001d0886110821f0b8518562858e7a8bff17fc0bd461386160d8a307c2b10cc118361e380788c17149417846099c3212f22ffc5ff0c75181e1e280788c0b181c2ffc50f017517b617c831189ea0b82187c311061e15f22f4c2f30bcb119424245e3888e0bca146c3e7013e0f8a142c2850ade0a322f0c0451ce1177e0ab86488b9316c471245c79b9e372a2e2c03b036901460208050809b010402644bd8b0212f20f8c05d03e1044602d811080cf016403343a180be0e821a9c04706a50d5e0238356838f01140e340cb8086032a064c04301910e7e02f839e80d30164034426d8b0609b2135c58304d509be2c1826e84d3160c13443a580be0e922dac6fd0de1028637e80a08aeb1bf433745678dfa1b42178c70905e1151e38486548a7f1c2431842ad8dea0ab2287c6f50c39142e3808edc8a131c0434d44f58d161a22274c68b0cf1134e345866888eb1a2c32e44738d1618d2232c6cd0d95113636686bc888f1b3435343a38d9a18ca047c6eb011d0e7637586dc87371bac35243898dd61b4a158c71505610e1e38a86d6870719f435942af8dc60aba1aac6e30d850d3e37186b0863b1b8c31e42a18e060a82184c7030d1d0be638885b485e71c3c2da42f18e0e16d2174c70d0b690b4638585b4856b1bcc2b342b18dda159a157c6c108c9028630b80a0811f1854047400f8bd2003a156c5e5001d0a862f1800e84eb160c77c42718b323932125c5b1055d07d62d882b483df16c415841db8b620ab2040c3970101072e189835a838b00045ca41b980022e420cbc0011715064e0008b8882fb00045c3416780022e120afc001170105660008b7c825b00045c141158a62170a086c4ad0639039633380e18dd6196204fc3c7092502762ed82bd1bcd024629a83c8810f0be42df82f0810308bc002404f88d62522003c67d0d41001604f8c65000a027c6314005800e398c04f81070aea15a414481a5000a08cc11d8166800b001c08385750ad2398c04f8289034a16dc02785bb05e606e41cd810d01c216c409080911cee39d402f85b9013a039408a83cd079e03d41c380050b5606045eb80c90c4a1b8c3078081025a021c5d4412d98be316c2068dcd1451043604f8c63000e013c04f81bd021a041c2ba85691cc60a240d285b70b760bcc0968e4f0326398c2b88569002e02940e980ff0476057c02b410d800e064c04f8e630b7216c409080a501fe015c1c583890791027e02780070002027c0798b91171e038602f8e77027e048c73a8e6300022e2c5c08ebb16fa2dfc02181630052038403386050e06182c0be40e1800207f41008ef51711027e000809f01c22e3c07c8c75000e041c3568c07009e31440468c7100be00045c7819302ae010c63980571c0e0e041b281c518da31bc0408301081e134c30940e1809e001c00080e11722315c60680ed011a0b7407c8c8d1cc62f745e280930086303476f8e77024605e431d86f50c46032c2068c8e81c3013c04f8007032e03e4003804f032e03840b18043032616c4090809100ae0d940e2810d0396032c31286e30c1e1a540ac8e0707023024605830106a5072e608840d1829071611d824b07021a5a086c0071cee048c07081630086017c086808d05ba39e2086c04f0466316c11d810d0ed2317a070c05f009e16dc2dd82f7000e398c5e68bd505ba0714070823b1e2d071611987850476072a0cbce6300022e2c75c8b81170a058c16e80011cc62e04021805f1cee048c0bc863d0dc6183c0bec08107aa2e5204fc001013e3b545c7409f800215cc04f8ed31721027e003804f1cc615d42b4828f0b6e16ec17b809f01f2169c14c415980be020462c808d181d03867318bcd17aa056404682dd01021824380863702fa2f7c2408be0813f) (ReplayFast.packedGroup 6 0x2ac08d4c2785922602612c5f10f5d308630d89cc89b712ac26d413d82ea04f25c2c58d1709307e20d8e4489b7166426d4c1b9c6209ba60cc991059225d260bc66104d130562388b3498232d942348b58981f09bc71886b8981b00540dd4c0b8c8638e413a4c09858e29ea603c3df087212525d0cba11bb1301628b853d18070e7438d85ce98030d0c5ffc1b3098d2ff62a0871097f7068c1374bf9858e3b6a5fbc52505f1192e28b851d0c952fce2c08bf2919f233c2e74bf38a3e2fca5fac56504d52fce251869c97e3161c31d4bef8a4a2da25f6c41f0c752fae292851d13ad12360ba848c9233118c48c4625810a18925f4c08902f50a8602282a08c3714f430d46d98a3a1b6231ec1810c791a9e1f586a68cfb116433e463f8a4e18fa316c4591c1900a6014862c8e1f147c3874807852e201a2b4c2c91c7d139602d805f17ee388c5fa805d17d608cc5f4823717fa15c42b484e497cf158422a4be580b6017432144e589aa13940e04be3816a10125f0c05f0f3237543d34bdf8b06192a5eecde904192f5602f805d0a2d1d6612f82868e7b16f41ff856d0b551cbe397875904862f5439e4bdb8b1e17323acc7590e5e2f5439e851b00be016402e820d0ca62f5e1c3851697ab14cc27d875483a706540e94bd38af60a2a5e8c51d0a4e149458f4bc989f22f22035c47100d52f3e27c84ef0a022d9a5e6c4ed0a0622d25cfccd106de2e7a5e5cbc915f2140c4594bc98a0a14044744bc589ce13e427b8afa97872be42768af4978302c40904bbf8afa0c3c3ebc4b300391f0e3e18bbf0faa06ac3eb4bbf834e06a43f447c38f861f3c0d687c4977b094c6f84701828201da312c0290c4917860c585e08c8319040e3448d8e0212325ddc157011a07ca5dcc48f0b851c9608e86510e49019e097808500cd2ede172848d08ca1a1a5dac1650826032a5d9c24505c90bb60b182ec976310c424e462d825e18b2150c05d031e0a82316c08500d1143e287862c8c4b04bc3124baf8ada1002302c029010a18125d6c4c1175715dc2024ba98a820b243884ba789a609ba5d2c0e9092d17860ea85e0810302040dc4ba38abe09aa5d0c6f91c921eba5cfc3771b75138e25584c289bf138c2b584de8c0b04bc3024b9d8b0e17325cdc53500e60f425ccc6f9172f392413446058c0a01a25cac3090bf12e4e22c8eaa9723166c14988068c3b094c30e4b8f848e0b925c6c60f04d12e2e17f8322970f0bfc5c34b8985860a3a5c3c5f906120c8a363c6c71ad213346b746c789a2133c6df46978d2e1b1a32ec5b10cb92e162a085cc97070b2471f8b8185be2dfe27a871e8d970b043654b7d9c9209aa5bdc53309912dde25584e0882b105424286a90d8d2dd615c824a905b20b420f883a96e7005400d8dd708052dbe15d85c296db0c6c2be40ad815a034253ec2e9073a144a53cc39d0d7529ae1c386608da30adc36846498b621922529c5db1c3927be1b1839093cf101c1fa834692d7166c2d349658866391a30dc51d08d225942b0855d0c36144a4b2c4690a3a1b6446c49438956130236ac4470da924662978065122b0ba41cd83bc921716f41e8848f07fd236622c8469089d178e22f85e31ba10cf6160853500e60892195c32b067a007244bc2c905c11e962c187a4912b32dc6aa83691aad14ee29d8d6090b714cc421c4ab16dd20462cc88078bb210dc2d54803894216046f847ff8606299a3f7c701090d1ef629482f08dff09ac26986ff1c691eee29985c28f6b10b41ff47af84a609aa3d2ce1704e91e5e1cc85128f1f0e642274789816a05423c2c39d0ced1e0e1ce85148eeb192c28a477385d21dae2f985528ed3149c179476784aa38da3abc17f05e91d262da87188e7300e403c419f8a4607ac3828ebd054506760ce819f0af91c9602e86108e2b01e416080768a17017c1ea850a8e2316342e7470f894612f2386cb9d1bb11c2e1228dfe8e133c3c22847079a2e133c680470388960e7a380c46505e51bf601580ba8deb0f1c1f241f3808607ca379c03f00391bc625886ed8b3a15f2375c0ab01a11b8e28a86dd858607a40ed46d9889a1c7435d839d0a7a144c36bc55b0b991b4e71886828da30b4c366c25f03b51b2e03981528937126424d843b07c51b16362887309f62762362c50309ee21b234bcde10b9919a621e8e208c8f061424c464588ca1c7231ec43d09310466052811888af14f42e741c18c7a115c36f86e108e6016c02c81c10e4a191c09d80b5088e191232cc333080d191e0e0872508ba1e9222bc05f00ba19a20e0c1c10f5e19643de85d70c7a1e9402d805f0b4e1e5c2b4859b07d611c43b384570d761afc1ce84e90d2e191c2e141c180be016c3d284590cfa1aec1ce86b50c7a1d5c2c181c10f6a1b0e29287048383070434b83390d370ffc349c577098119160e0805f00b2101c350831f06661ed43c7852b077518f632c84370f790ede14b85aa83831e2432c87bd0382175c3d7863d07fe1a6c3d287970d6e1164234841d0d1107060e086930e910706322863d076e1ed429981c10b850ede3c4864500be016436185c30a3614d43c787bb06420eda361c63d03811a4e02f805900ba1ce42948243041a194c1c386698a2e1eea322c693016a016402e87390eae19a4333866101c23af432287490a52069c10746699e0e09bc3b981a70cd1)) (q (ReplayFast.packedGroup 6 0x2f6e1e7806f04051b361f485651875192e2358aa08737041c12541438d9a14740a189550a7a192c19c8ae50a022d3462a8aad18f228ac129839b17b61b9a1cdc39b0aa531be2b683f90b4d192e3258ea1169931564aa824518aa3b045154c5592aa0914594858f1cba0b0c625cb810b9d2f6e7248269034e234a499c2d3191d192e28188d28407080c260439b8486234a101c577095e12b462584048287050c19f86cd040614742c182bb0a7a192c29e833f08b6394c49f8b01073611c42c78ddf0b9a31e438b8eb71c92094c45f83bb834e09a21cdcb0108e20e6a0a1c6cd04060c6c0a1851d0b060aec29e83bb0c970ba4382839d1bc21ad43258b0111c311c45ed464b8a7a0e646f78e9f0a2607a4161856103de041c6f243bb8a7a160c22d8e53160211c42c783eb0b9a1c5c38c8e490736377c63c8a1504a616d424f8c5509890e6e580858f0b9a1c7c27a893f048a0b7c5c182c31cba28520a1c531079e0aec1dd814307350eee63784c0873714c45d642038a3a238418f833f06720aec28e85831d920e6422d8eb10c960ba417c82510736134c28082690776080c4994ec98a022b3a758c39908b6192c174870503d20e746f08eb103b5238647085870a623b2429885830df21bdc73782f11bc214f45ce84430982127c2894ecb88e22e72470c5831d9a116c28188be8d9b0c6c5a58ecb16ca1b3419c8af10a0a23825b0c2670af91b364b085290b060aec59b84710b1e0fac3668abb18f2176451b8ec304a62c6422d87051d5637c46f086b50586127c5c285cd08a22d8429c81070b32137411981ee8d9b2cdc2c7847112c214a415d86cd1632116c3828de10ad23aac6e58a368d9b09142948531079e250c0308b610a82154c37386e50a8e37841068bfd186a07a416186cd146d3b2e76583390a022bc2765c9610a52160c7658b1908b63b3617c8bf11746134c20d8577080e13145fdc0b517f53b2e2768b611cf712ac73d4ec99c6a106c34d4ec7839e3b161ad84e0985714c46154ec38a622dba760cc3505922e026e5c2c31cb9236622c87050d6a0ba41ce84690cfa236408385610aba146475581e91b953afe1f584710db2113a75dc4710b9930ee61d84049d6f28ac22d8a149d6b38540da4b97972e1c5a624c3eb18913ac61618e9e9cbb166c12f82bb1cb93ab629e858f0b9d3a9e15d86570d060b7c17282c302d2076c0a981e900c20832752c33f12853a8621b8e709d3f14f4289855b0b9d0b8e12282bb0cae1a0c6e4821103d201840ed8153058605a417147898b060b441748e3101c209b410780610f113a7621f8e0e9d37069c5b64e978b16314a749c2f11d231a041724e8d8a5225ba72ec1db04663972745c5b1003a09945df4e89867e14c425784c09d0f13e4574431b86360cfc18683ac86370c6c1d549458a4e14a44a249678a5214944b34e858b12314a741c2450c3b06b430e4e8189ee2d7273dc33f1cf314c4260431b8a620ebc18d84c09ceb113429582f29623117c22c8b109ce303042034e6b9df62cba734c41f08462b82621c4691885399e22f84591619397614a87589cb70b2477d4e59835a06ac42b4e539ca6116c22c8b1a9ca72d3422f8b129ca303042024e4f94660b2455a4e4796a611645af4e41835a06ac42f4e2787d62d0a712c47108d22ce270ece1d169a117441f4e1d88b2118441c4e199366116c4e34e0d8466076a705c9c908b2273a3f3ce0b0fce11744e34e0b88b211843f24e09946a11645164e078afe18ea6efca95152e116c5564a9588b2117c54a4dd98aca2f8a6e7c4590f95203e4068459101d2df671a84050df202d45be4dcd820e372e16181ee974715fc1688e3107fe101420d80b51746314a5f1ce310ace09b45f184bc9adf069c46e4be3863e2f8a6b4c9b500ca23da6b0cd61104e117c41f4d6188c6118458d4d17886a100264fcc9f08be11844114cd188c61f3264fcb1508c620ea64dc175112d1f8e3f189b308c61f9a3f1c45f08c21f8a64cce4b0d1f041c34746b18b061ac264bc2c91bfd32461208dfe991f0a443ac4c8d8b060bc2628c45918a1322e164861c98cb08fc6324c8783561872426c1ad03562132642c17f02a5320e29182f2990311c45994c7f82ea3092095c12b077531ee08381ee94d729ac1344c7984be1b44169859b052608cc1434c7588d61732639c2530b2a0ac2638cb81186931be2bc85c898db0b0c7554c6b835a2e665cc8dd896df16c45b74c6582d20b9236ac3bb0daa12f2631c1ad16db094c134431986322db25d3cba705f131860d6826e9283147c4a046b18d620be262fc2b704be0b4c1254b1f963e14b42958944963f259c2978b1e9283148c290894098b700dc03b4c5982ea17b2612c2c91849315e290851f164131560d1826898a7160c31d431186221c7a628c25307d637c25ccc253173129f6251851f14f931361df83ff07ea0eba625c0bf00393126238844e988f163c2388eaa988b19142424c4388d62caa620c4f709f22bf233cc3410cf130fe2bf858113b12fb62c48bec987b1adc3444643820e190a61dc0b504d530e616185d0986f175c2e146238a3e188a61ac5910592173a619c0b5020e0542618c44d0e3a17325f3ce390c3d1d9e2c1876694f32f9c2ab85590a3229e422a4be78e0a1a7435a8be6985f006c1d74c2b866a250a614c2890157) (ReplayFast.packedGroup 6 0x2e0234bc1430d9e2c7c549869712792526234845903b6387c16181071d5615746f1469788b2160415d846912922cbc4a8858f1d560b0c1648696929311a422c85810576091459782f10e0a1b2438b86b50ad22e144a48485083626040d68ded03d22aa45138a9516812aa61038dcd1df526064ed8981152b0a547074949960e286c6e58efa927b050c3678a93163e252422f8b1115fe24f429e858f08d6091478449498b022d8402789491dd2256a549cb1f05762a542c0864b1e2616045978aa90b1e0fac1788a931d561c5c08382c3170a173412581ef158a14e42b7857904661372367c14312ce1b3a597c4590b020bc438287170d6a0e1c23484a30a7a174c5ed85cc92530bc4371c68117651b3e36781431e02041c62189290dc62cbc786894c965f1b8c22c814318862cbc59e89bf0a7a160c76182f11cba1c5c78b4b2f88b2163c103844d0e3a0bcc2e685830a7a275a371c14318860aec4ab8b511392091429e8ec304be1b8c2a949299332160c78149038586397451e46cf9e02041c3678928897b0c7c25e46cf8b021b3c0278b2f08b23c344a8853d0bea240a597cee509f224c2367c5810d9e11642348f148d9f09146188e871e16163c2c889bb0d9e2cba743cee51d0d30c62358ee509f22b625b0c58105e21c5c5b08569165f30c45978a1f0a7a397478bc2c30ba530c62c78efb0b9a0b0c29e8e5d14612d862c0846b165e14f43b949298c962d844908923186224a25b0c64b0b023c5c22c8ab316c22654367cea10e2e06b418f86cf0e1d3c5e3258f131e2b1c1435a8de307d23bd2618c58f040e14f46184f138bea2d82481c5690ba6372c4814f0d8b1e081c226871d0ad23bec2e682c30a7a1a5e72e890c890f1a5c2434f0b8a7a3c262e68f058ed61c6a5b0caa116c22aca774c53d0b1e179a761c58318863c147618ee91c113c162c7859114453c0e6218ac1154a2abc2c7853d08b2179a3c4c1ad0f113c0677b8c8e809f11a40274eff8ad238ee71d8b6c9df3166c14a84370b593bde2bd8ef5818210dc200464b88d2192a601cc031de7128c28a4eef8a7a1452774c2451705259e28e896697bb09145ee4ee78cf20cb46e3478385d2128c3c14ee586663212771c319075d2c7e4a08b1e9dc3140c43c4edf848e247a76ec2450486227a61ec459187a113a3b9c2450ee53b6635a84509dab10fc708c2971c213b4e2358b8490ab091c42a4ed180720542767c53d1869249613f81da8dcb1b94492824710ad1b96122824311411b8e37386e51cde37842e685d30ab61b8a766c53d0b221732764c5911d8714f42f3c2f10bcd193617887170ba50ab61298dc2823b0634156864d02393afe25584c495d3161c2348ae8876b0e641da46ed89561bb231dc2f909a609a42af863a86870d0c2908523127d0d0e58c852f12c101be298801500de0d0c6364ea98486082a70cc24105bd30866e381da93631774761448988b23aa20a1cc21067e0ce415d83e1128a050c70c8e69192a26c406082f10d9212240b48eb78e72054a754c20708ce30f2610cea118413a361ff85bd0d2539a62358469137538664e389bd1366274470c83991d7d308661d8c85028639a473889df139a26e41cc8c209ce3140428188649cd3274c28089a69363117c22c89b09ccb371c1254e3792ba081c4a94d359b6a120469a4dc784ca099c00e4dc38b0638da549c7050d6a081c22a8a9307322aa2647c2bb0b9131b61d783ce95ab258455d824505bd236638286b51bc91b3622f85e888470e6446c43f98732186a101c437052e16ba0a1c203067e25140a1431b808639920a1c20306720cfc0a185830636108c1f086cd07f2117c3828de115aa2fd62358b618b1e2ba629e85cc95ab0ce456c8505118d0fe61a2833906620cfc2d88b13159a14f457f846b083a371c6e1854b07f212ac2cc8b611d151b362c1846908b20aec1748705073a378435a8c6c8847080c19c833f0286160c588842315d22cbc2f2c2f308d610742f24423863e160c15d846905f21c1417984d30d6a119421189151c7a01840b4814f02a6041c05a8bf508a1108e19c833f15aa121420e8b068637080c19c833f02860c6c3668b5508be160c3828de1084631ee29e8b9c884711ac211858308be2fc25aac5011599108e2118ad88a8b12942a286e30e211b3622c8583057623641cc8bf1083e108c565431b8b0e160c58882d110ba39a471a42038636146c5d680c5040517ce28e8e8c86371b3418d81430b0630ec5aa853d18f611ac2c785cd0e2e1c6c17885f30aa6117c49e8243117931ee2c18b550a7a2bfc4a4845f05d217cc2a98243118d2d565ac8b110e0a0bcc5978de108ca11ac5c2848516aa106c2cc89430b7a169a366c6cd028531b629e85cd0ba6156c5edc55d058614546f181e918f52e8e2ec82708d9b11642c187050d6a11a417c84d30d9a378c08382f308ca0aec71e848502d2106c0a683ff016a15ec135824b0abe31b218dc31b17462f6c4a2c51d12892f6e28d8bda9747050c61d8ba3191d377e235841f188a2e72647c5870b06323c29e8ddf173a1c5c38c82f110ba117c71a841f15fd377e235858315fe117c5f8841b1ce1323e2808ae9190b030421a8406974711a422c858305760be43828ea909a61ad41618ba298ab03046424ba388b22e8c366857b0736378a61dc31b0a62))) (q (q (ReplayFast.packedGroup 6 0x11de0a180cd009e2cf40a182af019a013c5b4858913ae259c629404f89fa1164027825f04a215ec23b80cd02862cac7338e0b10ae107c33c88f71b8d13f60a1804f12ce097c128857b08ee03342ea857f10ba18742c38c431c6a0fac37c86f70d6e39bc3778de11baa14442868696809f13f40668143009e11644868a2d0da208cc23b89330b3a13b45a7490d88ee013c06681430b161164595841f1c6a1bdc6f08c4318f5187630e8a2290bb255c2918a2d1d2e272227ec477019a050c42e857b09fa250433c80c1142a371a42ec477019a050c02785b308b22abc4ab8b2b0b0e107c71a885d01823a9c12088d4809f11dc066814305762434291894d12ae013c2c3841f1291243623b857f019a050c17887170c1e2ba459544fd84be09442bd84fd1c16399c70484590cf2162c5958dc7083e23de1968b7c89fb13f430788f9144513f647b84fd137d23e61298abb1d2d1d6605a84008c1f15fc5f644fd883e183a25ec06102a511de0a180cd055e25a44ec85830a4611dc12f8a3f16a6391c2348ec888ef0334157814312d227642c1852305762d4c723846913662cfa133c6dd05bd033615780cd0af60994133825f097a11dc4e88b6512c228dc0d68b99083613f420083ff12962bc223bc4f7055e12f406689d30af6147c4b1825f1472164423b44bd819a15ec25e85d58836198a25ec5d5019a097c3ac84bd11f211645188c6b12b523e606685d50eb212f412f82510286259c2c082f909a609a40d6890c897b1d642ea80cd0af60abc34f896f16b2116425e47598baa160415789df11f214b43ac89ca9577106c54aca950801252e06283290039175627b82af0baa128c28f80cd04be16044a5890f12a6165c628895c92970abc2ea84a30a3e0334133826504a215ec2c081ad17c60b447298679003a0cb472845d5855e252c4e640cd819a175455d4a2788b62c622eac4f70ba911de0d68b4d0946094c23b8907097a110476645d58baa03341578963035a2d3459c83eb144e28e42cb8476944f03341578a270da208cc499859d09ce2d8a23bc4a30b0211da513c0cd144e2aee1578b6502863a0246cc45b11b12a8e22d8a95816a370a513c4f7144d29ae2bb83f51d891f5e25887d6944f03341578b4d12c62af459c8e250b1e14f412289970b9926ce1f582f3188e11341cdc2c307361142063c59d0d5237841f58471082e17440638b888bab26cc06685d4942b0cb420249b3819a0abc4e949818aca11424a4c3eb1291243674b890c929338d437c86f70d6e378464c84508f13240c103475988b22fc2066c4f7019912f62c081ad05a2159c718826f04d202d42b184bd080903363ac8459055e1a7c2c082bb019a0b4438286b508d225240f48789020e38dc6f181ad07d215846ec47898b020bc438b82bb04960b0c62385d112a6157c3c440cd88b21a7c2c089df11f627142518c83089a03346ea494b855e16044ef89c508ce0fac6fb89b91dca24fe27c89ae920f160438b871913021bba42bc5890b16287a3acc2af0e1b13ec46d46db84a616442da469f8a5a147c4b7461d9d2e26fa307c57f0a461c344be8e851445180e28486028bab13fc43544238c1e09b2157c2af0846050c2ea89cf168e31e451a825312be2d7459985970a7a11c42e687171c920eec46e45d58846050c1578ab7168e187451a82af0846050c5ae853d12be09145998e5d08e2163c1618b810ba91876157842302862adc4af824516ba11e6164853d18e10abe3678423055e25844e88abb169606b459b858f08e23bfc51b8e5d0586174438f84f515a90d561f5847108a106460c8835508f10c1e12f8e0d0eb10abe251851f0b02108c30e8c79055e0c1c34f894b144226f458081ad0b22094c22d82d1130237c234fc4a30b02163c1f584711bee26cc49f8a15035a11de1298b8c860f128c2c089c712aa2ca451581ad0b1e094c13486670cc20e24158870f07d20c7c54a843307fd0abe21182af09f62322157c4230c3a31e41d884a3055e16042c783eb08e20c1c29e85cd0e32254427d8880860f108c42b42af8946147c2c08123138e25545948a2b035a163c129853d120e0abc513869f0db61c642898ecd04d211dc330839f060e0ac2483c581144e0b4242bc4fb10d51b5e2c783eb08e21c242e8461d8846187472e82c30dae2b144838aa314d613ec42b4a6b835a147c122853d132e174c2e784430abe29ac74f4aa391ea2a8c1228b80958b13ec45046d78a3e160436b8907188e252c28f85810e152a8e75689bc920f255456282450a7a265a36bcaad188e2a8a30ec4a30b021b5c30e88f512aa252c483853d07d630d44a887188c3b091430e853d132e30d44708a20932f147c782461d938e28ac554861c8daf2ab4551899713f6163c1f584710dad2b167568b2895530b245154a9596160c845724a93917e116c4694a2784a616044a8898187d22f8a211c6cf0845254612985970b69240e083814c8daf094c3a48ecc8d9f201c2b68ef48d2f1b5c28a442382861b3c34b8e67163e25444c08c43144e108c2c183f913ad108e15d82f108461c5c59e856912063bea513cb1f160626d42c785831d560b0c1648e5d142d26065958c430b1e27242c18eab05860b2472e8a2c92a32b0454c83f9155d033622c87050d6a0bc438b858f1df6081c06682c3020e0944125493d8482) (ReplayFast.packedGroup 6 0x27fa2abc51d16b60e742898e9f0aae17d25adc71b05d215542e741c38b2a070c5ad489796fe225a484c909191e23a427388ea997f23a443981ad10bd32f60d381a913b1242628184f709da2392477c8ef12fa069c48448ef835606a44774c9980623ad2647c4fb09e22d9a04cc0990195322615f814e9907103c2124c7186f219c2635c0210099315e12c82a498a7017402d8cd698a300c40dd81b50a661302620c5d7093930fe69a8db2842b193c10a81a097030c4c1b1464197fa091c5c042a1854219022e6c54308da1732428c9470a06214261bc3390b7a250a3a4c7490ba130c629e8b9d1d9a28e2600c29102fe021a186c03f06192fc61e083e48f0716043c14bed98ae2da42958b2697cf07dc0274be382ca10344a44bdb87a60c0c1a94111812a055408843a980ee00541d44b8997121a022f1c5270bc52ef65bf8932971b0aec1254b898ce62dc25c2c10b040d2df60608d1696e309541524b619aae104c6af4b5b84b20b1413b461d8a3e187259bc51f1de5080e2ec8202965f14d46004b198a622dc231ec5d70c7918fe22f863e932f14cc4cb4b078b0630fa580c59b1bb9014e64480531c46001257fc583177907b602181ec8c8f176c3234af1890a19142e84ae98b020bc256ac45b05a12b162168498957714742938b26952b11a471f4a37858e312a501c4ad066213024f2c2c71d551bde2bc856b0511161e2c386f69367167427049079b8e375c483801c932f12bc0d884c284c7098c0904971803a045c732496b830225862188498841707ac105419380ae03f20acc197032605624a5c25512950a9e0f48107054d24360d3890c929b0cc41fa840491fb0b2416388fc92970b1c1524201807e13020c9c2351d6608040c9437b802e0dea186c30d0039252604980ca928310c4203493f9c4a2cc42358b4c8be317c413446f78b1e1bda13cc59104f124ce16382e0921b38643698274920f162405f82bb1117045c05980df029921762b68ec48bab167435e857c88ef11dc2ea4857858e27823acc02300991c3e29782108ccb199473e88768e13069c13a46bd84c21af2303c0390c0d1af6131801c8d1f1a3c6a981e719791a3e0ee81df1989199616482cd1115175652a82cd140516266eb801d017e10022b3c12102a114de2bd828689fb0b1c4f244958302125a23bc2c9058e27c2054c5750e31029e05380a90af90abe2c382ae856b0ad46a681df197d112613a82c717cd110e71d8c34882f091c5c143c3858e2ff2171c45b188d0ad60ee81e7196d09ae0e18970828f0b8c20d844305c6106c13582b5009e051c3848c40856b13dc171841b04d6013c0a382b50e1213e449d42b58786013c171841b028e09ac12f8245056a105c27c853d15c6265c47043c385c609ac027841b028e0ad427c8a90856b0b8c20d870884d713dc4b382e3083616041e1868f09460ad449588fb121e0b24129859108ae1c5c72486ef04d60fa43ac42b58d1e106c0278147127e13f422485910569112627c8a10856b06b42518253056a241c55584711d990f0e02785d7057616c461b82e3083611242bd83c307fd112602782bb0b6230dc2eb858885c7013c17184310887013c220c5db03061262171c4f705c5051e19983df080e12542de83d1028e125a1c4c47118f50b8e221825f0a6e259c2c082bb0cca11dc221825f0cca14dc4b386bd0b020aec22484410182101c18f870f0712159c17485d508b6251c1718a9e8ccb0aec35e804f018206042038153078a125a224c9cd1d6226e2221c04f0d7a259c29b844303020aec0608eb7080d110e347804f10ae105c14c885d0946160424b8c4d07be24fc33286eb1b4a366c224844306b623de1fa86db865a0ffa221cd0d1b4a366c6cb844308260b4436d8a288ccb0aec332485d8302013a42bc57b1dce0ffa29bcef70a6d1c2602785d712d514de02785d7057616c461b86bd0a6e16262c48c8e8dff2c9437cc39916ad1bde2c68b428d7b10c4027468f94862b24164868e8d2f25b40d689dc88ef2d645a28477164d11062c08441035a254c23b895c8d1f25bc4ef8a431d062b2233cc181093916262c4813f0931110622089468c3b128c28945d5956a0b8c4ae4589880e0f0e1e184948a23116c74b450d8b3a137227ecab512ba28cc7278e82888306a446242b5835a16042c886b118c63bfc12984d308820ad223bc45b0a21108676c8704882f1a7c15d8ab512ba2cc4122858f0a7a27340d689970b9e0b0c0ed81e90d7a3bca157c58f0b2228a2139c5990313175c21c85a68287163c23883eb0e121732066c2c90bea2ff2063c3df0311013e0a182af019a013c5af8477018e105c599842109f9031e066804f028611dc063857b055e2d7c12f8a350b1609444e786ff016a10141398417962a116c5a342738af63b9a063c143019a0abc0278b5f0b0e2d1c15d8b331c6a11c42c386f90dee3784063868f0ba1031e6f08b5d12be148c737854516b61aa435b85870afe0fac23886a7082e17445ce850d05861bbc0ed82730466031c51a447788ee106c0668143009e2d744af85230b1215ec1288a95139d16260668143009e2d744af8523055e2d7c2bf82bb168e2ccc288c471136513f67728aec88ef03340a1804f16ba257c29182af16be273c7428b32809f03341578143009e2da427e847708b22d4227ec41f1679)) (q (ReplayFast.packedGroup 6 0x18c629288028c17160430541c3858a18c40e14e398ce61adc15285651bc5315e3d78e3918ad321e1238c869cff0c2c1ff47d7858e1f5a24fc49f1cfd2e265c482e09cff0c7c7894e43863e068c7894c25853203fa4c0cc2502d212623f8c51d1b851f5e085845d1301043e08782c7059a1fc2094c12905c102ce05987d698af0b1462b4d3782ea24ca698cd310aa234da686c52511812fe60d18bf8992704944994c7588d61212635c2cd1df5314e1668e3e986f234c23588c6984f02f4061801c938705544e14c078b1e31d2601c51d1ddd082e291820a8f1f116c3c74147896a051a1dbc5d9076d2fae14a8f2882b339fc0ac4bd381163432588c08318d50446092811095e3175c603413f827e0292574c05918a525c615d897095b3147c601463b8b0618ea3b9c5290ee51b5629586d493bf166426e46478862191a4a8c58312a1276e22f867a93af2b642358ae493a315fc2c189cc807700ec72149c3810a3a0a04cc15d0131184624e85bd0791058e02181630c2126de2b68bd2935b15ac2bc85711e61267606280bf0fad0a0e18582828d4310d4350462d8c5a3d123f5c169162118b67ac87eb0c5a149c5f589b7133a26b47aa8f40933b267427789da933b16f4752462d93861fac2de862d13be2744235899d13ae250c61b84850d920cfc17883e11929275e4ef89d108d6276c2a5854113973b4c64e85f4933b277c4e8846b0c5a2ba4344487188d62bc23f5c9df0fd621c41f089ad138627444db85270c5a10dc6498b37139521c67a1899d08663cfc2d347eb8fd626b443884f913ad1fae77287ea976f309c02748718fd60cfc75047eb8fd63d0c4ce89df13a205d43168871048e2eda7a7c46b1e7118b631689c2984f14d45b7462d93be27447ac841d135a272c4ef89d11e86267461387170e3a119431681750fd63d3c6424f5993be274422c89ca9e873d144e189df13a211ac7a18ed513593d5e05e866e9d0b11ac7424f5597d6149c61589b69ea70e543098392984f277c4e88ed31df6276c6138f51852a3a727a7c33915d13d0e4ef89d10bb23d0c38e8ed313b610dc1db4f4393be274420e8465090a118436787ea9e7305d444b4f37839e0682574c9d717d62ba24efcf3713be3d0c79b89df03123ce279fc59b0b32309c79f89da96ff0914056c58f058e313c5bf85d0814702b405184009e9b0ca41ff4f4b8862198a701c287051202ac7014f4988ba042c2104903816a240a7a3c4ab16313d1679b89de9e8716647a0c87109e2276a79fc64110e13ce679c89ac876f16641db4f3d8a6a197279dc52905a13ce628288709e6f140c4384ea98a523aa279ac53d0a822daa6f4c06508c637a4108445388b6114a793c23903b50a8614a8f26831f063c1504eb18cd609da725c2cd123938261638efa972b054c0a582bb17812cde22c841d1d61294619a8a509303392c38b86730d6e26041524317862e0d6a324c5db0c911ffe29e8b3689770f64240840b06a63824212432783ca12ec0288b95064d1c0e1ea87028f0b017c3ff45158a2a1e1415140a5814a046a799c03500ed3cc618b835e93ef13f44fb448788d2121a5e7cbcf09ce13bc4594bcf916a13e447244d9979e1362797c66f09891e0e28f87829e5b160c6ff4f29887e3c9e2cd85ac9e4b118c17c4f23858205326eec2331bb93c861ef83d09e3b2cb42358b489e370adc17a426384be098a78cc56d0af60a2278bc53507c5114e1cc86d908a53c5610480e504d13c4e29984c69e1b15b472a4e179c2e3a6a785c1eb16b538661648e189e1314d40274f058b7a39ce03a83ce97870afc17b44d9978a2f0a187c195061d02c60ad850a815f02bc05884d709b215f2701c23303e93026044804c949f18a41c18424838f0dfc0e5400d801600340658e73038d1bce18b8e0286270c4c701430f861e1bca4ffc37d1d911b4e70c86d3077527f62008663023127b66048ac2922324444fe82cd149d244616482c713d523fe4ff82c9058e27b247ec8fd11fe0b344884f0393f60b345264f01812607b25dbc461176d3bde005835299673bdc0ef81d919653bde69c81e5196d3bce16382c913d13b9e1668af090af0b2442b4ed990c621344514ec98066015a761c2c71bfd236629088d88c8b1914316413785e60e8c09b469386721a4c3da4eb5885a1a82759c57f1d25225e44b85689d63119c2f44a7d8b0229f2756c5351bf51c2e294870a98b3118462c47ff87a61ffa753c53314a50a7e13a8e490d02112414f8bf89d3f0fac228429f853e0b7a743c1751d251236230848c9d0b0b347554e83824e05ea740c2b703dd39f6219865897570cfc5d58b189cbb148423182f0901f203c230845d155939664b2833307ea31b2728c17f162303043654a279622289c5a54bff8a660d145ff4e4f80ee089a71dc4af03622c6271bc533067e01cc63680c1129938d623082f09adf08b426e48f590d6273c0d488f492bf39646b7895e9c1b06ac3e94e0b8ac609a2704c6910d5d01f603e8bda9bdb0f1431b4ddd8b3a0a3a6e6c2551b9707ac1544d9b89462bfa6cbc1f90565354e29984c29a6b068c58c4d17867e0ffa653c0410086011c6534d0d811234c266bc01b00260aec6104cc5832a18d22ffc09302ae17fa647c03d07fd2d6e166825905451e3e1f5878e94a314c426445378ada14da4ffca51059a) (ReplayFast.packedGroup 6 0x31c01f8055067213142bb843507fd085e29981b31e3613020dec019002a3984299832a80ab14045e6403f818e3e6c01f833900aa10d41ca4055895613142ce805500622ddc26e8359047a1af410b403f818e12ac2ce803f0a66265c6a984c114060cfc7628f9900620eb40de4ec7895616742618ebf0b720d141988ec7066d00fe01f80c71cc2074201fc0c71d7e0cc4063803f1d7e16e4255859d1d8a073c7ccc4ab068a0cda0e8c4ab0b3a0744762403f818e138c25584c1007e16740da8e611f313e7619f83e09f37031c1f38c2b07c913266138a00802300441a2803b807613227ccc9c71d891f8647989a112321f8201dca03098215dc2b8856b00750cae195866f09813e0619c8c849ecb0ce421a869a9e8b03c407689ee9e373c6c067866e9e6322b420f88b09e3715e478d44c98992130c1a2866e9e3715ac145823905112eb6501833f175a13042578c269ad335a43f44eb3858e311a73fc52b0a3e2c8a62ac2bf18a937a66408b469bbb117c4614c8f81a60a120acc25f05a6013c0ac45d584be0b4c0accc5f0da202ac6ee40818102056219bcdd70ba909fe19d8395005e101a10bc217050d01c61d6833700e231b20dec00504fe06f2614cb9d08020ffc1968c26973b0fd46eb8c270682101a258c4b3096126762bb899d080112c62bb84b1184e10024d9c59d1d8a26cc5cac3f51cfd224e1118f31044910166478400807700ec20240c789ee031a40cc25f05a630a462f41f581822e520c2c52f1bd1031e28188cb03ea140c5ce8f810b3e15fc37b88190bb60a440c280c71182149c46a83eb08e23d2444982d31e351f5e22e8f4483eb140c4658b9d0a06228c40c857f11aa117423887d71126097c7b28eb3058607d2759c57f1f1a311a0fac1070a0615fc5ba81f510b207a47c6824505f23e647594f6588e20fac22e81430a9a3d927ccc475024e08325cec59f173a24227cac52715a92e7628188cb0b3e1bdc2818f810afe3d2c7728c850aee0fdc1fa88d511820cec00e84710a4e116c28682f10a721c5c5ce4f819f2a3e027cbc1cf13653e567c985030b3e1bdc7c78f950d12232a7cac45f1dca2302344c46b0afe1a227c7c41f11951a263448f8f05e13e4e7c0881908c2140c7c68f918c1e232a7c7c54d1bbd3e36281851d11cd3e0628188dc9033140c3e748159f02205440c4f8b8a7a283a54ac2cd152a11a40858e390e2d275e4eb846908e22b6a7c4c2c11f0f01cc0a74b9388d22e4a7c2c10b08ba3e12090c12100e6159a5e1c5db03062f0a7c2c7051d7a3baa42bc85713e6215c1668a44851f02ac1474acf88b62b3a7c1cdd708013e0622e84631599205622d88149eff07ac3114ed18a3a2bda2b3c40107ee159a17ac22f05e90d1e76888648243100420383f707ea04841a34df38b0637ca7bec4671c7931965b687af034602d46324ed1835a213a1a3ced1068d31963658c651ec13db61608f6c9ef73c8c30347f184a61fc27bcc2c31e593dde0ba8b8e9eeb0e6453e4f7385be07a411f833c982f06ac250825318e6305a7b8c2c51bfd3dbe1628c589edb14d403982269ed7091c4594f698aa20b7a7b3c245109d3d9622e84208db700746eb86da9ec7005c0fc81208a1b073c2864daf8bb6061417a47978a421e5a5d7ce2b085e2eba6b2c5331bf5344e6b284d11b5d1c560a68715029531466288d12972b10d45ca86629ec30b0403985350451341e2098d0680ff01fc0264d1b8826346a688cc511a213d7e06080fc9da300f47684f5d89f22bca5d6c531067e2eb2746c33908663a342d346e98b361ba27adc0f51d92101a72ac56d086639527acc0a707f600ea4e3c4af032a130a4afc02f00ad23d64af88f4905720cc238882a937b39a44de89c69eaf24bc4968bcb88e21e3a37bc6f709ee2f2a37bcbc9179613ec45c403180621bdc02b4cdd80b2017c66e431b80b60c6a7a2c10b0dad155e29e85569e870ae40ed4f3f885a101a74acdd7080936ae17f83da9b0b103c2068d8498a33144209840d1b5531466d6840f1b6d1bde79f81950dee3d0c0ca803103a6033c0dd866f18a11bde79f81951e8a074c11c8e9501da1bda74acf4503a6065411c8f3f0dee03e4628857708051bde37b8c5087b7011c1ed8e949eab06047914f459e7e06547a1c031037612ac62840b38aee02ca790c5351e413d0642f824511513cfe0188195067206ea798c0370375334622f8cd09ddf103404c49bd88e226f2752c2b703b52ff665e88988cf316f433c431186222ff2551c40b081a343a34fc69f12d2148c5b442219dde0b04752882704421fb415c880904aa149c798881d085a101c55188389e630b0479884f910813cc616082210b821f4c282869310393bbe16087d309f6210419c850510393ac629387049d4b0b042dd8221187b38ec61e81b31bae10c468b4c3d867e2c642bb8ea49713345c2bb8b18882b041c5c44221882a088416085bb908213ec3e943cf886a1962110c2c1107e20e416088310b82210c40e87ed0b0608844138527166d0886160883108ce0fac2e08843103a107425585bb0b7e0cfc58c8221079e0e5c61e4ea5880a3c4c318c0c31ead105616082b90fda20c44228593107e202412a8ea5016a20e470e83eb08ce18c442086a1103a107420a4ea59012095470e8dc30a3a211a741c58d08d21742401ceb105c1))))) (q (q (q (ReplayFast.packedGroup 6 0x126c5878459162d251622f845b08c620ca41ec33f0a62253463680371d2a38ec03a46a181821a82410c45d08b620823e6c83d08ba2d222cfc7cd08ba234a0f0c1e10b3d24c64a58c931e0d1fe63fc845d145518c65d586311631248618f89148c472eac19f8e3b03663a5202ac25100a904761f986ad023a188a41dcb4708ba20ea48cc5330bba37ea132c0c10572099461348f99c762e7468b48f187d62a1a1c7cb81071d222e15c8264910f1474178426584ca07e443dc0a51c3d064e0c9884d8b7e25aa350c1810582054c03686cb1e9610c44f341938302030421886a1029a101c3758345032520d629288e68ff7068c7a347c9834602d45d547858486248205fcbab1632031405f866e8d27213476c81a911e119e6445881e8c770d7c308c31507fd183e2c18e5c8beb016c66e45ef87ea28522cfc0410bdd162e28f8d9a864f0094193457f808e1e12243c459090d15365e089fc8a23160c63944f78a4a147451e44ed9bb61722262c45908c220d224ec663190a26742b6837d09c110ee0608f22877302a422b432b9bae2df202ac1e9056500461dc80110a0613dc018888280230ee42c584f700aa0cac0088ee517a210ec24e8e671c0d12764e78b150a222d1a21dc3b90656140c27b85f486570154018859f085a0044060818106550ee60088f8100a90e262de85bf04450cae32380a3184904ae10c8078807f0fac2388f48802304ac01f801100aa167c19586c485cf10ec173412b825600fc02a80110712140c27b832b0cf10e2621683330cb20e541c68e2301ce1842095c03f0a06015427b8011006215fc19588831f1a239c3e782ad11f2268438282f3016a0fa446086b5088e3cfc46a831f073204ac6f2432b885a1a4c75a83390b7a0e54073849c85cf176c173403f807e18b428e89b7105a1f8c281886b0c1e219a01fc50309da0154018832b0a9a20b41c4803f07710cae2a68055067212ac26281a31856216c4a285030f92015419c8503006218ec19588808c77015428186a1016a15fc31d826f083e38c445d8f95118d1536018805509ee1fec281887b0a9a2684441454d89ee14742a6487b8062015427b87fb0a062f447c888dc905b14c45d647c998561f223fdc7fb193d0ee619c832b110900461dc8055105a0cd473c84af14a214c44df8010905b20b428187c990f6221c3e4488b88b22082443c45b0f9521ee231845d117920b64df89450772015419c857f0e0a378435a882d065618b42818c7b10ce11c4434482d8a0600c443e887f10f62f2c443432b8afe0be474b825309a6106c1958268877326fc02a803112ce13dc1dc83df12321fee3fd87e908c2273a3fdc7fb086a196405a8ba1111620b23fdca3508c21fea48cc9191262268674b841b13420ab248cca35147a246451143b989ee140c1dc86798f9e118c46043b9937e13dc4b3857f05e6111c33c862d136a35a41dc8399139119e64d980550afe26fc27b89670e0a3784281803113d60ab405a86791e7d27ae51e8a230a7a3b2c51649b3937e13dc4b38031136519e618f8678936715fc3828de113d63a5c4d98b5d168e320476649eb946a285c51e83f9145926fe02a89eb118626fa4f5c9bf00aa0f7c2bf850309ee239c3e788c11196397429e87171d9623524dfc055136e14cc7b249b789ee3e4a4d9c41f167a2c0c1fc8b2a8a9b15345ae8ddf1679268605a8658926318b44e789bf123314f46ef48c38a661a4a445c46108ba2d1a42ecdd7102b10d420084351e9a309a3f0cc431bd11f4613a8b6d13d506d678e84691829004600881b48c0f334445f84610f9117d67c788dc87131f4423188c280ab0e2402a450d8582222a264c33f1875126e22d845f16910e262808389090614cc4cb84ab1aa6280c5ff8dd70992068c73885f51732140c79843898b3e1bdc1c485010b3e1bdc73d849b0a190e2630383888937126c5678ae48a1b26842c585010a1a140c7988e06871314042cf86f71cf620541c445a1816a28021c4c57f0a02143438286b51342162c2cf86f71cf6381c20d85a10712246449845a189563afc20383ff0b42398442e43898afe14042cf86f71cf60c7c3f085010afe143417c84d30e0a378474d88af116e0e2445649a18a0217d2496c92d08b624c249cc9a108b6269248ccf5712711af63828de10ad20b2424085ec8c0f12ac21886071e96280c27180110ada16240ca8ec48c0f10c40608607080d1a6e0858dcc8cf321643e789191181181e2e081810cf2181c0a94689820e018464445f580623b82286c51d0a5224e2241c59f0ded11f623e8483112d12fe2558b7706163b1224dc45f08b22d521acc3311f310cae0d1869a85171184344421788be17d460341d18bb637e2063c25f0a8900fe28e8527164500c6063803f03a2015475a8339085a1ed434d8f0d0af60fd44f7803101aa03b414541d1818e00fc21884ab03a216f4298832b0d420ce43da80c30af6375c10b80e909350cae29984ab1d8e26cc25f85a1080d07464218a0303a10a1e6eb84c8842f16740e7850d047a0a1a01fc359007e0154063821701da1a8210bc359065600fc02a80c700620ce421a82171e1a395c64c86a101aa26da0dec01b03791a6e262857707fd0d6601f8055018e0cac1ac8339086a1a6c29986a11cc23d121acc32b018e00fc02a8339086a085c73089ee8657) (q (ReplayFast.packedGroup 6 0xd262d88358852700c4029420b915a014c29489a30b06167412181a70a062b8c5c88a85053e295c12f8e7b15962cf440b82bb04161c2c36e8dea8417117c7158ada80a7014c29c8a07041624bc29488ad0486268c74d876b0ccd082e45685330956014c260850315c6166411d84be82f33c2c16688ce815f091c6454053915a082c5428ae11346004427d8ae315ba176440882930b3212ac26d85a7140e13741a48253037e08cc29e8053068e0b0c1668a57056e3a04057835b02f21eec00a8e611e5d0d1e2c883b904ed082e570851d1346091c0088ae30b3213ec56e84ab09ba06fc1a3820b14ae345c07281a31aa624ba1a3c9a30b06281c71582530b220b245c18adb1bfe11fc401420b95c214f40088ae309f62b7426d834900a6166412f831681cb069c10580e50e11039e164893d1d9d034621b83cd1b0a034413885bf0ace061a068cd85079a10dc6b480d10242061a068cd85079a35a40db80e705b213b4068834710ae275c6a540d19b0a0f9c06844ed85b2093c3f0891109da3602068c0e701a203cc21b857b0ae615b418b8b9e81cf35a40db8d85086e15ec2bb85730ada0a5429b88591852039c1f0831712950f3677c83cc90b306dc12789d71af635241a384ec879b36141fb857b0aee0f3442c82b90b92249c08d48c19182239c46e83f911a9249e4ef8be71e4d21666c2804f030d13b642c8926879b35a46c284370af615cc2b685391b3613b41e68dca89db0fd42bd82710b7e101c19d8dd7047a13b42e48c211ec6013a6e5c16913ae36e46e589d71b9a373c45584171409373e4eb852b112e282410b8a069b9b2a0c5428a890a56085a6e5ca0b112e2a2a6dcc5810b0626a26cdcd851b360d942bd85730ada0f3677183e7079a3c240c34d9b86ca034421b83f506b636141f080f3173d034621b83f701ce03426c2c56d1c55360e2928910924f228c12189269ad310dc187c3f50ada15dc5bb8ec507ee15ec2b985a7080e16f418784e2926313d426984e91261359e23580ac9a9f392c4874d019546360a660cd67081a340265cccb903ce077c6a74cb99982077465c4d63859a21c25e3c04700be0f4c74c43d18b7a0f42349c6931db226640d389268d1316fc2de8bc7049d0d1e34483469a2f091c14f4d0d83522222684c5db0229340e0d187a4974f160c5d3484d818221340c08152928303044a04659885a196266ec4371dea15b42d643d98e561a4420983d91dee2ed2628cd8915473614684840b1a05214e5518c508f0b1e14429824511391e16123878482bf152c49f815e99a3355c1ec8d5e90b3091c122885884c307e41304ccf8866391264cc3ff0662309a5d0c469174112be29984af0362131a5ffc57717fe375a0cece150339324e21882871bae0cc41ff4c8f81820cfc4a04c7b8dce3cd42a94c7388ba2d4a4d6c9ad06ba1302621c58310d92c0e772884d160516861f485a0871f3a8c1c74c3b9dca394a344c1ab035223ca1d6c6670cc2038475e82110d122dc218cc319075930962de85c105f5305e2c385d0982b2d8c22f8b24933b16042928820928b23dc2c48341018a101a410c5930a8211ac2f3419d833a393a33cc9450cf220844ce4693896a1a4a606c53d0c590e360fc8cd681230e340484b03990a03045814bef9dca1a825e6c01b1819240e783890316e12f2e5b6862c973b10d45ce8814975b0f7c03d47f98ff211845d6459f8b3e11846e74bad88b21fda5d0c46b10512e6623886d7024a225a5c0c33b080d19e64a2867884c312cc130482188b220825bbce551d19127621a849c8d9b149c36646db8b1e3a12038c01500e104861608120806b00d436d4b5d8b06305a18dc15d0635039e0738f5a90e3163c438432786ea0c9a5aacef102a52cf612181848fff07a43ff444188621102591c24304212c6672f8b1781da101a58ac2c317192c2e11e82f695cb12ac6a9433789563c4c1988bff0b620cdc5724b0383023ada425c2471095044e15f829102252b961308358866f16c40fc833684c3098479b4acf898615c42e1450d9b8e16246eb801d07fa1432080c51d0a4e2092068c0d102010a3e1478b748a6f073c79b82350a6d24961198924955320c45348a95145129465288f40906b2cfc5a98b690f1e2c822bec51d106906862be81a11bad29461238a50952713ec4b443db84b2372a182c30507b529ae27d88c4825713ec4764037806e04aa500ca0115252946121892a9493149c2928a98948f149c6864a3d913213ec53d4827947a20e422d8826947b118c22e8b12816715e40594a358a52149442c4a23816a20f250aca151452164c5204a158b2a165c5a1438d97020e32500c45908be22f2425c245109520ee2948527128d1316262883a93fb211c2308b6493ef14745f749f5908a118c59246098b0218221c7c38f079127ae7798f0293cf14b45c949e395522ab24dfcafd15ae0e6457549b7880215b453549b5936a0b341648a46936b278c16389f49343133c2668d6289fb27dc16684fd149126762308b0a82bf3cd46d3415792a6258c487859710e1021e647808682ab2674521412d82aa055c0968e6302bd1c3e032870e86ef26841bb8371199d26ce23588b0934336e41ba8cd29297252c6cf499d96d2211c5408b590b023e124b3c01506bd253659f847116a5252e663836d1b2920f641e8baa8937) (ReplayFast.packedGroup 6 0x51e1df801e825b04b40b340e59212074453f85b1028e0ae40bc8de701ca17740bc8c3d028d05e61bd8b6b164a2d0c0358b56828f051c422881111d603945638147108a25b412081791d1e05d45b1843113ba069c2c18185164a30a4744881882f325b44ee85830f7a1a020a3c1d114fe051c02780e5028e074453f85b102f21774756417996d6051c5b18b2504b20c7c0bc8b670b020f6a12cc17916ce16040a38b6306422c9412c8b6b07b71be42f1432182f23b9426c425982f22d9c5928321190a2bea0bcc14702f22c9422483db03a229fc027825903d20dec5b5851d16ae0bcc2238399076a127c34e444983a229fc0a3804f1c6e30521edc0e5158e074453f8147009e23ac12389dd034609640f4837b16d6147417882f90e0a1a04269838705ca09bc1348169016a158c36586ff0a3109660e88a7f028e013c71b80e5028e27741ed8b6b0a3a2b1c60a8f7904b10f6e0728587158d09660a38c15164a074453f804f06f62dac28e8b630576076c4ee857904be1da417c8a4116ae111c2698b6d0732390c6e8417983a229fc0a380e51361051e4ee81d114fe0aec0728ac704b20b0c5ab82c91482097c0ed817908b62c946478b67028e0f6c4a2414783f2051a1edcb67085a2f120bcc1d114fe0aec12c82c301ca2b1c1648a4104be076c0bc852903ee25b20bcc1d114fe096416182bb01ca2b1c1648a4104be092c0838b570b061c1435a8e2702f2114212ccb5707b609642248b248b0f091c475444996d611161cc855684b30f6c2c180e5158e1c2c4b682590883160c2f68f2d05f205a411f84d308471b2c5fd8f6087b7108c4b680e5158e091416f867f1bc20f6a211c587164a01cc4264415882a02d478386611c923af43408f730c3d105603982c10d9605440b48414840b3c1c3e4827483a307444ee41ff88d2042c71c41d181ca2b1c102823f03a209d42248e3103d211045928423067a07fa0e8c20501ca2b1c21181d103ff09144b641d181ca2b1c16381d10c3e081475e81a3047e160c7b08b250b0e3ac20e8c1a3040a07a40ff896d08463db40e8420581ca2b1c16382df09ea08120e8c0e5158e0b1c21182c1088a074427a84e912660a7e0b4890283a3039456382c70e3e3cd40e842058b06039456382c705be0a7c34081a31c9219cc783861f016a07a430782f9040a25b430e8b250a422daa30ecf6d0845183e0f481a30846183c7b6869717562d9a307cb250b0f116c5ab4445964a38c4220c9dd0b06149c56a8b568847039456382c713ba2114498871f07b72d0c60b847116ad09361638073049a1a0472486731e0e30cc5b8424d9266313c0b4823f1f0e3d840838bf883a3161c2e7417988e22d0a072c9dd03a205e45b58b25108a183c37385271e6a154c0728a410b0627d417c84d3049a23aa0bcc17903a209644ee884501ca290412988111b8602d431183cf09b109360f18b6c83a30f6c0bc824d17862d8c0e88a7f03ee0cf45928b5707f22daa1edc1d105aa29fa0e8c37b03a2211440880e51482110412cc51d16d507464ee8b6b01ca2904166858302f209642998f350a961474346844103a22d8c22c8b5684b32d9c5b5851f094616040728a4104b23cd42c882cd0b9e1c5c73786ef0c3a2d5c22282f084db16441668b9282f305e4422896d01ca29041368b2500ca277447582a58a521daa136c2a502f221145b180e5148200ec5b389dd04a61a5c2c0896d0a5211841688e3104da02d41e78b4316ae2cdc57d437b8b06277201dc33f0a6200ec1bd8630854b0a942ed83db175a13621edc2a516ce2dac251869701ca29044ee82530b0625b40bc8845164a27d40328b5707321b5418f832115f62d0c50a8f3f07d602d421142a596d62d5c0728a4113ba05e4422896d0fd629fc08583db054a19d23f5c96d0a4605e442289dd0bb6039452085b1056e0454592806511d61dae74d81a70cce038459144418b220b3479a871282f311040bc42a59c623a6c475417992da03945208b6b009e29fc79a859102f103963f785db0ed629fc3f589dd04aa160c0bf88eb01ca3004161885312da10ec0838edb054a068c2748f61164a305429382f890a709540d383bb048614a41d640e591d627743b58a7f047e09344b680e516d51fbe3f5829102fe0afc17d89dd0fde08fc4298ee5164a30542938c8d18f5214e475850515f51fbe4b587ea8f13119c22c82f30fde11340b4878890332d9c27d88ea902f069c754481188ba2d5a3f5c9dd16d614743b58a7f108a160c5a1803f16ad1dae14882b705a636bc0af448b91ba232c3b588dd09161f3c23087170afa3234436448b91822374465846b1dca22cc20e876b0e3a11943f5848a8ed72fd4473466f8b1e14f475d46158112185223bc01108ed180e16488788b53214c6884567918a26e40d389468a6f11ac6228c0680d30c041d987030c0601a226dc4e712f90cbe26d8cbe80df01bc19744ed903208ac60040c5818a375a23fce4108fd136e23f8cbd1c8223ea23fc8e9197a25a2197c5310cde0cbc4b843cd88e2014a13bc5990b5102a62c88277015238fa1dcc4ab0b323b1411d835b09b50d660298349977a3822029c05315be13c4456405380a62b7427d88ac852706ac68b420b84860392029c9a30956082c49785331aa6265c26088ad0346014c1498ae317222a141a48d1714ad))) (q (q (ReplayFast.packedGroup 6 0xd5c77e8d57004e356418183d319fe002c02083570072188463e853b074100e66ab8cff004233cc04980388083008467980930d2a386c01ccbb51abd00b667f8d57004e35640108cf3196e008c01c8041005a2f6a020ccb706de355a01ccb6119fd002e0108cf319fe024c0138d591aae0f4c1d880391aaa0ecc672800b112a04fc6af402d8d2a1a6470d860100fe2522005c02119e6024c0138d5907a600bc697802d0c661c0407a81231a3e35740ae8367081e1bf40058618807333fc6ad83b11aae00e46728d5f02ca00bc6978041196e03d46ae840f004233cc0138d59129218a434c836b17b501060138d59008201f46ae4041805e0134697403999fe356c1d880271ab2355c1e9802f1a5e00846798c2d1bda050468f815d0072353472f8cb70046022c0208d5d009b0e14249404186da103c026800b0bed00e66f68039043a0baa017cd5b1abe056c0138d59004233cc0178d5500560294020836507160dfc65b8d57011201342fd8bc6810b0f1c78b807880830084679802f1aaa00ac6af80271ab2010468f8095024a112c05880ba808302940178d551abe056c0138d59004233cc61683e708f6044467280410112023465b8d4d005a08745dc821b01a901061f380a5010a33fc071804082230ecc312404188f6009c6ac8d5f07aa056c02f8cb70082185409180aa810b02941f3848f08f60084679802f1aaa00ac0138d591abe0f540ad805f012617fc04281f3024633942098d5706b6006400a811f00ee3cf403a40d5828a3a8a052cd5d005e35540138d59004233cc6af80d51a3e05ec052811106e2014a0bdc0271ab2017c0178d551abe0f540ad8069196e0c041b283810976355a088cc2d08161bac6ab835b06c20c5413186f081ab0254092844b0dfa02c62878110805f00bc72f8cb706de127a017c0d51aba00bc05880e3196d02c60138d591abe008467980410046022402680b10bed00be06a8d5d070a00bc02940d581aa357c0ad802119e612041fe8023181239b45f440d5804233cc091812f1bda3392052c02102d203fa04cc0410bd63022042c3b30c0901a60208373011217ac06a4029812a347a013c0991ab6071c0528ce500d234bc0108cf3025e356c0428d550056026401483b1004e32dc44a8352814b02946ad80691a5e00a404c4069813205ec6728d5b078201a20bdc0590132008467980df19fe024c6af81651ab605ec6ab8cd1082607cc04180f5196d05ee0e38098827f2ed420986290d32189a042cd5b01320e1404240a58782356a04cc0211ab638142034085877e00a42498d2e80d312441f2402f99fe31c45b040278782009c6728eaf00b202141898d57008e357c668815b0df500a60148cb707160f8a014c02119e6022401485fd063a00bc091812f07523392017c3e508f605ec0ad8d5e805302240108cf3004601341b283e2804f008467983b1078200a46724021813200840178cff004e034c24b4027814a355c0348d5500420304616813f07fe15b42bd86f3062e32dc1b28027019504fe0528d57027e0d6c0528d5700d20084308413f818202641ef8f3319ca17f418e802f19fe11ec0698d2f138602ac68f402f80d235540108d5d005e0d941b982fe805f357c0178d1f0042357404c847b081a293c777402f827e357c0108d5d081a02946ab80691aaa026423d8d2f092e00bc65b80d50bfa0d3c212402f805e072206ac027181102960348d550042357404c847b06ce029467f8c830d5e0f646af40a5813201a40108d551aba0d9c060847b01a602ac6978d1f01aa32dc0138089009a17e42fe8309063a2e2c4e183b1070501a66ad80251aae00846ae8e5f196e0db46ad8e5f196e03046f68ce5004a355c58885fd069e00846ae809908f61304212402598e2356a010c449013203bc65b802519ca00840418d5b092234bc6af81e11ab201a468f80c1014901a6093806883c30f6c21581ca804b026406080ef196e30b449b8f330a6a087c69c80251ab612441e08bb91a5e357c6ac821b0112056c1ea805f03c2353210fc09901823ccc49b8535185a087c5dc8d5a87b7356c2248099092234bc6af80ef196e02246ab8369004e01341ed85f6885710b404c43fd9cbe32da1a9cb110106141a065ccb700a22c4415a8cb30c9e3392005c6910e560d4c00580ca87073ccc67242ff92be32da04ccd5b01320f92075c011127d01f61b6840f00fa2c4204cc3b1013203ac1fe8d2e8133357447b84d91aaa14541b282ff070232dc013809901a634bc6af8481181217f41a78103802210aa04ccd5d19fe040c09f8d5f1a3e103404c8629070610a217fcd5d11ee13646aa851506ca355c17f851919fe103c6af83d90d5e10a600884288a33034c69784bb1abd14561ad8d5706ce130402944d991ee35741e28333077e356426c80d506b635746ab836b19fe35746ab840f00a513666728cb706b6355c1b6830307a62c442fb869106a613062058d5e87fb03bc1fe8cb71aaa02241f3802706ca0dfc0268b871aad127e6388d5688930ff46aa43db87b2036467f437b8b021b0a19ac5950592150462542a38a7a16cc151851509d2156c38f8456864305440f48642815f06ac0574259846e13720e8c245191505e62cc85a6828f14743ba40819bc219ba002c571165e14cc2608335000a0f14001801e800b015c0a380810009) (ReplayFast.packedGroup 6 0x31c54e410185362e44080428b96ee050e230812305360a2c08581430a7a0874593428b851600c4589428d9da61c5c35b8b85043a2c4c230899d1da61c5c35b8b8516ee2c32080c46b08f619e414687f5059a314c38b8101104a0bc429e8c9d047a31da146c28b08f619e40858a95028614f450d428b88d611ec33c8a1314c2207c62987170e3a182c232828b051a08745bb8b12851b2b3420e84848517208c5868a17152a298a140cddb080106060c084e284fb1164234864c827f0bc438b868105a215d41648c9705c2092409f426386a236ea100c45b040106f60de8bcc843f12cc7cb415593ee055210ec41f0515086e07c8b18840314841da41eb84fa24920e3c5290cbd05de0128941109a323c39c40f585a61b441158bc28103014c0f581c9086e198c06080f5061e22d42c98ea1067e22ac43280db116222bc22c86cf113602044468583058e2e4c1ac86d70a5e05a40838f23109d03d60e4843703d6030445786cf1136036c4588865010222340298583026a0484427858f058e279a06dc081111a014c0f5858f01b605a40c1889b058e24cc33f8de10ba211c445740db8392036c2eb849881b710bc0e4408183d6072431e88b10102036c43c81e1113622bc22c817681b707ac15d81c90586180c44d829701e9020602989b3039231e414a808101b6093c6bd4081916207ac02981c7115622bc22c8e37026a0dec04088b6838f072414a805313660ec41f08da082ef219439a81c70b060bc42f68f2d019a19b438b8177027d07ae0f5858310c907ae0f588b103c2226c3e3817500a626cc23081c71c7907ae43281e1113607245808879087a175c4c081c9160221e40f0889b0c061f1c457805308ba2e620f0c1e11c2207220f0c4370393004445c419f833e04d20e3c51d116d067e25a86f683030ee47308533140505ee5488245127505762948527127638dc56b414982ea0d220a2c135105a281443c81450fe60524293858305e21b9c2818a1109e228342cc815d100e27ca0aeca050a4e091c7c585528293117c0c98a08828b2814293858308c60bc43408145016a05242818a108293080c5d789f31eee28220a2ca050a4e160c23182e9073a0b4471882f10e2e3c1c1378dc3029227840d18251120214cc15c8145141d05262c18f3b034e306a0a2c54509c6283209ac145026a2a2c2418af91b7210dc1db80530c8e2bd42628aed1da220820a2c1351516120c3678af8826b04d450588b3048e11e457b4135828a2c0409a414580622be2014c247005104d67688aed1b7204d412f814905e60514226815d02ea206c5c68ae7020e081c029415d9b720bc43408b8f11650526576845915cd04d657689a91b72296c1638c59103604d422f8ad1082a24d41228d6700a504d66dc8134828b0b0c4d48f6b1e5904fe1298c350ad21ac471483dd02b6178209ac0b1116504ce2528796825f1b643c7411f88f218b2062c0c502a1044643584fb139e047c4e985050221047e281886a82232ddc4d340f58bb21d5a073c5830a520bca071c0e30a5a06b412282110b06039c137812f026a24a2073c4d31c920be434081331765038e0d6852d0b06195c23a80e11c621a141378bb302620be206fc33307be2eb449b83d081b73d9c44d40cb9122038c06f8891149a091c07189e901960cd453940d59122036c06a8a7081b703d40738b7714ed035607180f509fe29dc06a8ba301b5038e0188a7701ea038c5bb8a7081eb22442828a5881cf140c44840e389f6224206fca7101b727a452689eb190e2622065c9e9149a12ac53a8ecf01ce1c5c48b8e490196354a06ac4e714e5032e0d18b6d1311031e29e853680a3014448740bb89461822058c2471d85029615c80c6813f0f3457540938402130a045c25f051d022625684c6810b2474163892a80ff23bc4308849035a220a03ec8f502ea1a4a028cd0d147d01360f582a3033d010615b81f705aa07ba01cc83d067e14c421880c311ee23e401bc07518d900be160807306423db2016c5831c2d00a6163853d0b1e312a013c2450486218a012c0110047008c549885e8047093c52881b7065e1bdc69e82990d3e009c0128022804f1b1458382f91bd61e9401084f508ea134c0f48a3d0e162ecc108826f04be0b0c09781db057616ea012c02509f6009c58187d2804f117446d402598e62c0c420402398763872010c8a909f62b0a00cc5c10b7a0bd46124015846235ba005c00b004a3552005c00b06ca0084679802d196e008c0178d2f004e356461683011ab60c9c69c80150bf22c4402880cb19ca0ad40a482eb006e027c37a4015804233cc0168cb7004e3564180800b00460d941938d39005e34bc18484f306460ec41d98ce518b6048c0a080290df9002e00a800b1abd00566ad80251aaa00b465b802f1a5e0dcc7958d5c8017356c005835b002a0084679802d196e00bc6978c2d00321d64588808b19ca353404282eb051a01d200cc0271ab200e4005835b003200946aa8301005e34bc2fb85090e06347c08d818113ad00e61408d5a804b0094005402d801627fc0168021080d00b601780f51a5d002e016802f1a5e002c0138d591aae036c65b80df1aba0db45ed8695069e10a2016cd57005a13046ae402d805e34bc06f800b9aae00bc6978cff005a002c20780f51ab9002e6ab80271ab20c0c1e98cff0082)) (q (ReplayFast.packedGroup 6 0x12a038c52917b9012e038804f02a206ec02581fb052a017c02e8d73046a0b1c6c541fb8376012c038805f00b201743a081fb046e0a546748d73028234cc16e822b1aed08de02d805f00ba17d4690898d0e9e1cc40d38d1c83f7017c02e81fb045e08d46b882410e6107ee02f82951b1506ee025807100be017416c81bb03f61d043ae82c91aea09141158d7c83f701c40dd805b00ba1a94274871f03f61d94704876083f7016c02e86a509d21c7c33b80e105521d1c72d87448377016c3b787810ebe3bac274871f18d61dea0a8c0710e861dbc02d805d0ea2302c0d387328097012c0388151185e07ea0a8c05b00ba2ba45f88d2280e30c0c038805900be01746738151046a33aa0a8c05f00e20164181815105fe33ba0a8c30300e2016402f805d046e339a038c071060605440258ae882a301c411b823500960c0c02d805905ea337a038c30305460b040388f8902a2016c02c80e919b101c61518071055608bc19e4071871a045c18182a3060a38dc7848be71eda0c340dd807105150c1602f805900ba07dc67342ff8b9633b2151c30300be016417f82a3052a33a2151c2ff00be0164181805d19ce08d467582a30f020b243b242ff8b620bfa181c07305461e8418184710f290c0e02d878d0f62114c3d042ff86060a8e17f805f00b2276c15186a30d6a2f82181c05b00be01743c087b10a2e1b841ce84e90e361a9476780d50eca166c12f831885ff017c3c8861b0f150bd666d85cb19c10aa602c805d038d07060bc81c0841f0aa410782eb885e384216ace7709c9083e10782b18e52016c02f87ab08ba0b5422682b108a90b563e0805f00ba1b7c28b42cf8b62294a107c7c10eb60b3c161805f00ba083c3dc86ad0dc213a45f2877905a61db42c88c04841f083c02d805f00ba38dc11187ab0f26116c53c420f8e961f0439d875b0a46016402e81a705aa194c10742d580be01745eb42cf8eb60aa416787790b620b54753873b09f61ee216ac2cf0ef20aa45e1823f00b201743a5873b034e3c54128822b1d490b3e5f28677056b0e7402e805f0a2e1f02158c3eb0f390aa615482030f56016c02f867d08d21f0402f86d88553080c3d942a380be016402e89db0d16145a04dc09b02210a3e52f8ad715d6207457e810b08a50a2e1f38b9a84532974114426b947e2d7c5a9826d14f5097600e8dc71b2d096e1c6804e844727dc55d8e370be500ce20380331f0508761f58b5c83ff08cc116822283e309ac4c541ed86be0d745b941d5973e0d741bb41639b76371426a8d6a829314a4016414384861c3a093c581188502a647c8c8f006f23dc41e833f0a62030c01b40a1928221341e2849481373c1c06a40999c7a17a40b4841b02a6101c030892080d302041218ede80cf094c77f82c917060754054406385f218242698e0a80131184235858f08f6087408083b10a4e07fc0a485410a86050c366803f1d560bc438282f30db638f420e82cf058e1aac75e844702e618fc03483e100120a74093831b02c6276c1f683a5000e3c7c3be87a9199e1d8a004c46b08c20404293858f076205242a181430d9a3aac36d8e3d059e0bcc22381730c7e150420e83a305e21aac20d8009077a04ec18f8dab016a3c0420c83e90805002623584610202149c23d858f076207fc0a4854302861b3475586db1c7a0b3c3828ebd05e6111c0b9863f0a82107403482f10d560b1c16881230536018c03280670132002404d80a102c610240f6860d195a380469541ed9a2a3804655416388320c1415840a188d61b3420e85410b1e159412d84191b5615fc2f1409b87de0974050406982460a6c0348065024e34b43068d190013058c0f686510012026c0f882a880d30ec41de8cf100d218cc66a414382020ec423d846b02850526230846b0b1e11ec0a441ff8a7a05262f3814387ca3252080c143020208744fb81ff0e2e2fd45b4820516b1050e080846108d6163c0a1851d0a7a2fd42f387170b02160c35b8b851391050e0a1810108c211ac0a4852516a2042c5c28a950dae1adc27b82c70d922b0460f848482931664403814915822acc102c581007d050e0a18e09040a1c5a0a1c143043a0394080846b040a1c5c629828a851b13ec040428b85161604292803f15622e44517428b957e2e4451d42058286040423086b70c162e145a741ff843a118435b860b170a2d4a0a1ced30e2e11844ce85410d6e2e1408084cb08d6152c5a8851d139504060a18b770202050c615854b185608740728ed30e2e1adc5c2854108c211ac2c781ff14660b345ac8c9d0a3a3aaa0ffcc2b043a039476987170d6e2e1438f84f50a8211ac69b8ab50522369a0a1c10108c211ac0a1841d018e12143648e49024618b45118f0683c302d431141438202050c16382cd043a078438b8bf5151e283c5c88afc83c3040472482050d6e2e144d2414388c2050c438412596e2049478341439df61c5c0ff8e49083a18c40d18275134904060a181490201050e0a1846108d60784146828b051e314c38b860b17462c72147cba3199e2862145c1e1051a050c14d846b0b1e0a2c2e88e09136a3d4454d428b88c21c5c38f860b09ea34dc54c41e188c207840a4828a83c30a3c0f084fb02690a3e230846b083a121436486b70c162e14586428b95322a0c52485810bc904060a1846102460a2c0808a83083a) (ReplayFast.packedGroup 6 0x2a4401d881d02ba008c17c847509ea017c52f82bb026a01c449d817b035a2ecc5d3821102d202d425e4071826a160c01d881d02ba016c548802305d20e7417c84d309ea017c52f844118ca0b0c508825f15fa1ffc7a14023804601c401d881d15d611645f78af2804701c402d802280e3016c01d881d00be297c2988e3702ed017e01d881d00b62a44163841505fe24ea01dc05b1522160c01d893100e2017c56b40718a4e3c9202fc3030076016c54889310e3e0f0c072822b026a12ac0408d351a2d00ee52f819f05ea160c02d8a91010200ec0388af31c6a1a047bb403b810200ec49d805f142213c419b80e480e300ec49d81b3027d00ee2c1805b152207f4122805d01c62bcc09a80db030a00ec56b405f80b6160c548805f1276017457982f502f610c4071813500e2068c5c48ad708c6325a038c05b03a22a4202fc05b1522017c09a82c9190e072202fc2b9024614cc02f8af3086223e40a1801303f206c4727405f85ea016c54885831c6a1a047bb81c880b7017c52f805b127626bc1828afc80bf01c440e805f06071174575405f80b624ec29489af0d82038402f83031421017e02d893b135e1b440f488170101016e038881d057a0c3457985db00b6297c2d8805f026a379c57e8ad70a7a118c4df8a7c80bf0c34579805b00be297a02dc6f7061a2bcc038829b000a016a186cafd00e2207423089af0b06221c38b8bf500a501c603886f68613160c6318e310c5501c657e807114be191c0278e370c8e2bcc56b83f915d501c63238af3135e02041848afd0dee38dc56b853d00e10c2649d820b15f90c1610581c8860700b40e442ff921a07220aec52502ba04d217ac51d15f90b762ca88a70cd638ca16ac5271c790b3e3f6876710110ad615f8b5519110ac61188b0a85570ccc1e542a98c8a3a0a151c40b1a350a3e2d480891342344a145cba110550a1e6378ef4828b05940e0413b828a25d2044c26116820a3c59d82a30a66280c04481b1036604ec1438b3482770aa458285210112068c4e0858308be0b44718843716da0a84512408985460a3c59d82ab068a04ec145882f058214cc0448997159e16942c4428b851e2cec1458aa71382160c1548b050546265c6a98e2d16822cd4290848d0836050a155c28f16762dec151413b851e2cec15184370276354a154c28f105a2cea151c28b154e253c15182611602289446689c1034e0742151c261166a253c1518a25119a14a44e085831d3638c43158b2c854723345f5850500a50a3e27d88cc8517080c07285031199098600880e48483166471542378a52069c3d2408986620222086c3f5021905de5b781770bb9083e0bb804e841b06c41304005800a3a9a09fc1b11925012e025813e8413012c30b4191809606420ffc04b14cd07ee02585e083e7012c5dd41c1809607ca007c04b001d06ee0258f1e8353012c2ef40db81b6069c4d740718a4e117c038415183a607fa0a1cbff1932100209dc56b0b5904e60d38142822b05fc21d410588d211c451040ff969a3a1c55a409f9dba2154491405d8a5205d402e40718f4a323437381e30aa5017e29982ce805f02d4017405d9c6a1b8a02dc09f051d01665ff86ec8097004402e820f0e660174107875100961d7c02f874300b20a92025c1bb0516083c02f805d00b60164580878108c201c409d80b5027205a414a804b086e03fc082864b01563a8c66f40718516083c02e81bb16021e0423087510746083c02f805d01ce1d0a02ec05f00ba1cb4145805f00ba01c43a3863907461a1c7bb40718376175c02e805f160210f439f872d048e06ec19a81c080bb0a2c038805d02d205d439b81bb0bae258202ec24505163a4402d805900ba14fc2a381390b660832038c28b00b6016402e824100e2054410685b302720e8c3438e8e80e301c40d3828b02ea04440dd85d700e2068c0d381a9087a1cbc359875480e30a2c038811482a303843428e8e822b090402c805d0412038434281151c321d3208ac28b0376016402e81c70cb60e8c31c815103f601c408a41fb8376069c08a415196021cda038c583048a016402e81c701c21a1417286571c6209bc0988070822b2c04088405f846e016c02f81150f42054431786b503f5054611b811500b61e8402f815103f71a9c3ca4151846e0454145805b00b21e8422e813b016a04442c186bb0d6a0e740a887ad0d5a1ec20a8c6231d621e3208ac1bb0bae0a2c02d805f00ba0a8c37086df09d21134154811503f611740a841fb841e016c02f805d0efe1e8c3528bf30ee2118c79e878a822b0a2c0dd85d705461b7c22386e109d2012c16a820f00b60174155877f0d4a07ec3b8878b05720452155c28b05461b7c22682a9070e016c02f845d08aa156428e87048547017c02e82a30a2e0aa602d805f0f4e1a9c3cc42a380be017435a82a30a2e1e9c3db845d06f50a8e35f84e90376175c107805b00ba14cc5ea87870d4a19743bb428b8096017c02e828b0d760e7428b87268517012c391805b00be1a9c390423780960a2c393804b046e1c8a145c46100b6017c14586390c5e11cc35a867d0ea6160c17c851d0f4d0a2e107877f0f0e08de02f861a845716045fb41fb80be0164231867a8377012c15841518a3a29e2025c04b0f56054415a86ba82a3012c02d805f0d4e1e72038c05900ba01c2025c20f0c7a)))) (q (q (q (ReplayFast.packedGroup 6 0x2c4c5978e3b1925023e04785250a3a2d42047c00d087a05e4293808f10d2235c447806b0f95023e006843d02f22c04123808f01b6284a047c00d087a23e2045cc29002e004c47b826505020972037c06f00950036045808f00ca0034525880d00122a82047c08b001a023c3f28987001226ea047c00d0116023c40288290156359a047c08f02ea03fc28d851d0a4e29b41a48255058e01ac2f881a31656138c3188b0e81ff160c0ba846100a638d43408f77111d023e0ba84610b06149402984fb111d022e0888065001a032c5568833011628ac0188ef91699022e498871f1d9e2d2a006c08b026e0034469811100ca2ab40478b4713c6321a047c111011e2db474d81a312aa2b942788b48811f01945568e490d02278c453400d81fe118409b80650276003444f84fb02922abc491808f028b13c4558408f80ca2b940d18aa116da2acc3308de117e9003612985830b2211840ba82c918fe01747a78c9b00763ce418888030be202e405b86830d0a19fc28d852508da11bc022818b034615d46f08279186a08242a78145001a075c0478061028e0ae40fb8226828f255c2718958827701944ca8869137a105a09bc0ff011601944bd89f90ff228ac43f85831eee1a044438a3081ff022c032880d0f96091c3fb8479106d022e018808b01fe20e42cd829504be380a07fc08b058620dc032853d101a20a42c78c4b0157091c3e5408b80ca00c40a3815901562ad4407892301160b0c559858300ca147429e87130b1e2a82055c031028e097c07f8b4d12aa166c09b8b750156057209bc0ff026e2d1c0ac82c3169614943cf85830a7a05dc09d85ed0aae1c4c38b817102d6163c2e983d5032105de29e8b290b1e312c123859e826f00c40a380ff12aa2d340ac858304be16c404582c31696147429e8137169201661068058826f1634320859f0e2503fe0ac85830062051c032825f08c205d40bb817b05860b2c5ba8f43020e07a404587a916b2147429e88870eea04dc07f87170ab6129c25480b9016e09242e681fe8117097c5ba80ab0572166c04581eb051105ee0ba82e118b219fc28e8de11cd505de0ba846102ee0b94340888712b505de032809e82bb0a54144415980ca265408881750fce18b428e815905e21a045c7886882b304440328e69030e304a0a3c1471df227320a3c0650b063be455a805d169904ee4438b4a80cb019410180310c8e2d3409d8a6f10720024598413b8276054c03282d316b2147412f8f4303d216c44e8853d028e1e0c2ad8b531d4e037a0a9c8271c3a14d4324413f8416236a09dc13b027e209c06680230a0a236a09fc8db12ba14a44e882d11c62273403284f10e1203942ea8a6e8277257429489cd13a2019470e82d11c62236c278870901ca056453740658406004403281358e1a2d4a06fce1d127e179a032c20300222734519883901be257446d82a500c201945898531067e18c47308c6c81bf080c00880df1626149c4138533139a28cc12989d105a238c446d8269034613c427180e481bf07841018011000a387451989cd0fe22d6206dca6103862c3a066c0df0cb1025e3308e491bc21a047b485ce812713bc28080e481031e9406a405f929a20d202dc53d1501014e16385ec8047008c02982eb00b6014c120802280b7017c54680810046014c2eb805f085e016c2b6859b0802283405a82c90f5e392434082e102d2258202dc05b00450206011805f1356166402dce2b00a7014c77c802280a7008c10180811512024c02d813510161184029846b0b0227cc2c885250bce14f4547405b80b6008c0c080968127020454480970046166402d899101b604d44a184e30956024c06683310992068c541845f0f4a291448389c7097d036e04089f31322094c2c1859115122a3c251805317ea1c5c47886ee819b14a4293891f1c6e2a0a040c0cd012e0204164805b048e229c23c86811c9213ec09a84e303462f2a066c08109f604ea058c4430a9e322a04bc0230406017c4d5805f00a628345778a8d08d6019c040407184aa1d22037c58105f2134c17887170cda16342508aff186a1ebc16482790ad217b464b80970a9210440f94069848a28da02dc05b00d216f4011808109e2036c4d5405b80d218b4034897500b626442e085bd0b7201bc09a87bb11e6091423c406f80d225d402d8c1900b601a44c8853d0b22160428d84790e2609144798535127101a6146805b00d216f4011806f0276020427880db151901be2e085b9051a04d402d80690b7a1eec48f851b00de0a3409a853100b601a4541845b150d01a62e085b9051a04d429885bd0f7601a4496808100460a342de81a703a21ba409d40698b82008c2dc828d026a016c2de87bb0a62160c28d82f9007613d409d808100d202c45c788a702d20b0c06684f100e22b4c06dc29504ed0336011859b0b8216f42dc87bb12260a5418340718b06146c2e082d11c620ba407081a70776205c09c8211174e09440f48061016a076c0a9880080df00b4040406b878624c438f405f89e2020202dc2030047004401189ae8077160c066804a8047160c0118ad715fa2bac0358052804700ec40e815d00b62a442c1805f14be008c17c84f508ea01c471b893b02f61c2c5d982c302d201bc05a8ba7034e0722037c2bb02a605340308117038e08440f481a319ae01ba038c05b0b06) (ReplayFast.packedGroup 6 0xbca047c5830e0901d622e858316d2221c38b866f167d01661a0850c80a3097c2d88058806301440188aa480a322740108b7700d500c627d889c805f09d478381a3005d00860088aaa803300645788020803300841998ea1004210cc708896507ea15b41f48e7d16ee006419980c300ea1cf42d58e9d0b7e01441328e591ce62fc401840518136003405a811900a226f43f081b506f61284288810480a3026c0068091013e04440478d4902a2014204fc2d9013e19946c7409f85b2363c6a481ab1221026e00687f908b21f9c262859f16ba1f32048c1a305b202446c78d83174d02460e9808f85b2363c693800b021e199408581f080eb008473e80c308663844006896507ea15ec2bb85730ada02d45bb8019066603b42d389ef0b7e2e7403a81cd002a277c12c85390342068c047868f0b3e15f40938665174e09f4088408f801a26f414587e104de1174269822a80eb21ec119825880a31a4c03f8f390f8500d65d382ad00fd008603a8ee5006a003400c8333086a0f3c1ff80b507d2008428d85310a6a004470e8b0705e61c1417c82d1089a3af4269808f012209bc02881ad096e25444a9409182221fb44c78b851389023e5b489d9108229ec34d89688043004401a8ee500ea003400c802102221fb44c78a95130500860108ee500ea387419983cf0186023c7398397086a0ffc1f480b5001a11fc0488c0f089d024603a893e80433b94010408f86662e74257843507fe0fa403a8ee5006a00640758011160e00341578e1d02aa27dc13582f3094611346f8845101be3aac14e805a80eb00d41ef801905ce0b6414c84771b1900d6772833300ea10b432c80cd0f6a3c8444583f7006901d60088074810f30c45b24075927e387400c82af00ea14c42e0851b001a0ccc21a83cf01860ffc47b8b0707d20bcc382844d1bc211440838c391cc901d600683330022387449f8021086a0f3c0618b9d07fe222c1f48e73072e113c226869f160e0bca010c435006d0066199843507fe0f3c06188f7190a00dc010808700ea31346368f050dd20094148801901a60b5c78c4087886a0ccc642802107fe15ec2b9856d079e3b8c49b82aa806310d447b8333190a0e3c6364021810e00841998435012100860438031066610d447b853518da018464283cf04ca00dc05a83df1df20084148815e810f00c4199843511ee14d4636806118520f3c1ff857b04ca321401b85770ae615b405a81cf1dc608541e483df010e3d44010cb0713ee387416782d105e6008471883a3027a026a043c29105ae021a032c93f16d22cfc7238ee8806f23e401b403b8126008a006c09f0076019405880ab011e008c00684371dea3a840c980c115420cfc556830f03da10741f08263156102c604f803b155e023c052409f84060192047c06516ee019476a808f007613ec44f408f8076019476a8aae807700ec04780230a0a21a2047c03b013e023c4e440af829e0a9c112409f807613ec434403b80ca00ec00682871d4100ee032803b013e175c05880af186d02c6058809f05b6047a058c0650076027c164859104a6160c00680b101b6175c77a80c107d202bc61b88970e9205a425186cb144d036e164863d190e3bd46fe8a008163027c01d852500df160c037409f813e00ec27d8065052a2c04032843711a6231c61b84e71b4a235c20e8e9d0045027e01d84fb10fd00ee00680c100ca3a8477a8437015600ec50f80db16ee0cfc0c9830f00460f845158a2f06ba1074131403b801a019431e803b0fc203fa01dc00d018201947508ef5086e2ddc19f802300760c3c277849a80770b242c1800d00761c2c28d80b10a4e068c271809f1c6e2c3c16e88bc813f0b6c4ac809f0669047e04f8b8281ff019c46a40f589de008a06dca2d01570194006829519b9023e5bb8065802204d446d80650a6613c428280e51086008a035c505004501964ae806b00ca29ba035c00d009e191c035408b81ea013a035c20f001901965ac813f1399003606d80ff0022019451988390156023c0068b59086201ac5a980e312ba2cc42cb808b104e30a408f80b511161ebc5378e49058a315c3408128823f0f3c052c4f90045022e15685a10b1501ae006801101fe036c0328a33011e10c405580a9104e00ea032c0ff00222d6407f801100d62d4c055883901b6023c2c18065104e0be44988a6f0e0a0e1c6f0847516260034045895d0272236a045c4310286083405280e480d703fc008870c80cb004407f88db001a0194218806b14de02a4045802480d7004407f883901b602ac03582931a2e03943fd8b5281ff003458080ff087a175c08f8179145d047e0068b0101fe13c443f40ff81560b2406d800d01fe0b7c3408e490f5e02d45d740ff81b6023c055803b0b220b24129800d087a175c123824901fe2ea461a85690a8612640b4880305c217c434181fb0aea059413c40ff81560b2406d87170e3e392427a87af05c204c43e540db815621a4123800d00222734580811f12f502ae032889f00ca00340088ab5087a175c0bc8144811f003404780ab087a2c042eb806502f2027c294890512460cd44ac40ab802214a44ae408f8022003404785d70a3a2d62047c08f0a361972047c011001a01940478ab5087a05e40a2889e811f00440478a6f002202ac07289cd00d620e2055c011001a14945a984ab0a4e)) (q (ReplayFast.packedGroup 6 0x13603482c70aaa157c026412388be047a090cc030dba115a08bcbf50009044e01680fa807300e40c8410989f6017a049c10900bd00e600c8023179200e40b980190046044c73d80928227017c0b9810980320292071c109099a038a084c2a30e0e10346de40e78d8e0222071c4cf1981037e6be8d2508963602007ce1b001d034e0ea8022819709541298108813b05440d6885081230244037809c815f006401182c1000a147c05780cb02ca107400680c10f1102be03982c101a604440ae82c71ace0d24704823f02d21c5c33980ae81a70b04126402f9c9219cc017409b822204c40a8858f08be11ac4f240998a3e051c09a815502b2117c235876700bb02d404c400581be017400288c301a50016006805d000a04ac091817d08b2026c09b8175024218b41a48583022616c415c85dd05aa379c0a6409b801a048c22c817d00ba037c00282c11c6e053405c85dd1aca2de463481c501da026202ec0e3026e01740a68117000a04ac122862d0b06026c0c240d38046141406940e381c601740a6817b0c5a04842c182e30019038e02e814d000a04ac1648129058e044c12f82c3001a116c15d824b020e045c31680e7024211341aa405d80ba04dc054c019004613e4264805e80bb0174091843100ba048c08b8005025618b407180a900bd017608b800500ba04aa04dc1a701a50046008809a83630044535405f8022017a043c011010d016e008805a834b004455441a180222ff2042c0110109067e0088d4e832f004419741938022159a0c8c011104d062e008883a82af00440ab418380223d720c0c0111e6905fe0088bec82fb0044608417b802217ca0bbc0111c4905ce0088d6082e300444fb416d80221e6a0b5c011084d059e0088a2882cb0044534415f80222ce20aec011138905660088a5482ab004455e4153802228720a8c0111371053e0088b08829b0044593414780222a7a0a2c011163504fe00887d2827b004441f413b80221f6209bc011108d04d6008899e826300444c7412d8022260a095c011159104a60088a42824700445b2412180222d1208fc01111c504660088962822f00444b74115802228e2089c0111501043e0088a648217004448e4109802227c2082c01110250406008880881ff004444c40fb80222312070c01112a5030e00888d0816f004447d40ab802221ca04ec01111510246008888881170044418406580221ff2002c011011602745b280050156211c0488065150200344618b45040a017a04ec011013a02ae3168011001a022c3238b6508b23044111806515020af42c182d105f238c42748f07005e02d404c8b26812300440328a810c5a160c006808b0122211c0558b65000a00fc5a24005802202e400289f681570044048809d908e01940558a8081230044316858300460034323822316ca1164061406580220034045809d0c8e2d940328023168a1074048848880cb022c04e817f0876027408b808b013a3154036832b00220034045809d0c8e2d9422c80130036096c12e82c3020e019204ec08b013a041c020409d802218b4045815301c2094c05b8dc30022003405b809d16ca02e44fb8037083612245a240b980222aea04ec0110b62022c04e8abb0c5a054c15680e0816f191c008862d01f6211c2c1808b02a602dc05c80e116ca304471e801104a616442c1800d0f7e2d94608816d02e638d417c87050bce19b426986b516da081c6f1867d07e20f5c0ff81c1031609ea07dc0111576004404581e113ed03860088a4300220b4c368808b057a0a446d7815f0b3a13b206dc6b51bc20e6c71f40c38bca2d12055c0091689022e00880db0022030c2f980ab0306022c540862d04aa25bc07082c311da069c12183ad0775038600880c30be602ac0c1808b150218b412a896f178608fc47681a70776199c070821100c23224282802317821952061c0c300222d94066c4590019030e008862d12de022c0618a808157004406688470c5a022c540896f0be61b0407080ab164e04e447640ab8022211c1d88037086202aa066c011108e118c4fe8039164d022e00880cd16ca0adc2d8896f0c5a160c06981a701be34245938b3d108e022c521814901cb116c00640df8022036e095805e81a7004447640cd80220adc06682d305220c1c2ce80e509e223b2066c62d0022290c476801108f6013c4fe814912dd0176316858300b9030e11b88ec8163004411140ab80222d940808b448143004429e896e80b30cb402c409f8862250442680a10e71026e70687ec808b05fc21d82bf008a05fc5ec85730c8e026c5be80028137398c77680fb038a0a5c0754045857e05fc04d85b702fe16c415f812305b60bdc11c82b500e60eac04f8167025a065c0be81c503723ae4022850b0211027e0bf82bf0b6e0bdc08982fb01da053408381a505623b5a04dc2191e22053a032c6d71689017e02f8ac30c8e27642c180648123041c08a40759bea0c942f3406593ee019202fc9d900be210403a800c80bf017c16d802480bf048c006809b00be024204dcb3f0b1e25342e887170e3e392435b84f505c20b7c0b4823f084620d202fc4310442210404d805f0a6a00640398945024208a40fc822f19ad017e5f6805e81370304420405f9642017c22d8df281232d7c16d82c313da0b2451f825f171a00347238107160e2cfc103844d0446) (ReplayFast.packedGroup 6 0x1c146fa81af070e0472050c0050b06017c0b884a305a237646fa405d8172001401680690022160c02c8039055e14f407585e6805b05ec01680190dee00b402c82b700763d1c0cc85c5107900b602c80390022044c016858302ba01060978004805b00e40898041005a05740888c0d042d00b601c82f10e2e0be423a80c5005a04e408b80c28083038408c80a1042d004602081450a3600442988533000a02ac026858305e21c5c02e80c317ea047a02ec145002214cc2988005029201741fc800c81570524091845f00bb044406a820b02310046049805f028a004427d812280232c1c2e0851b031e042405580c3023e03fc09d846b0ece01740084123824603ea0c0c43507ea375c6138b808023017c0cb8010828b00341488145030205fc0bb81c7031e00141cc83ab1b39062e6fb80048303051401d884307c2003414881771b41051601d801901263d1c19f805502c20a4419f8019001a05dc6cc8d9303863322008c0110186047c00480fe827f053c0a281530db6043a01dc54b0316072401d801904c20604006858d017204fa089c11302a1062e32381810a96062a0cac3f507fd062e130803b0032062c2c6800d027f05dc0e38c9d0bcd04ee05587a501fd00b609d802d027d063622b800482272144089815282db09840c0871080a70b1c17c805309a613a414f40659efe0012016c039005a0192090c4fb01fd033e29381448153224c0ca838880ab072c1f383c880a311c4044404198f202a436882d318be0a441198285019e046a010c05100be00140b8802104be14f42518581008200e415c81fd053601a4174870505e20b4453e8783073a37843408e3103d204847a1855f0b1e0b0c134803102da174c79682e1031a0f541248054804301440b8802080a301a4020858300720ae400281e100420bc4382825f00a21c5c1c3854504c1078628e8004804301a402080390b060bc438b80050042003203ac52300e902ee05d80048373328c0dc8cf88333005c08d819883b7067400e41d78a4e043a0eac15d006203841228f2c831f03ec0a8810f032e1e920a4c85101f60544105810e818b04540a4811e8043008433780c4804319bc01041858cde00120b9c58302a20574095800482b7091427a847502b502c6058805882b7099c6e441338a5a16040d6809d05c60572058c041013d02a632380598082013a02ac15b0e4901060028133001a01043238055025602a40a3405580aa003409983eb00b202c402f80410586041c2c088d90152191c29e858f03aa312a099c059058600340b980a9029d016602c825f03ee3d0a02cc0410c8e003402c83eb000a14f4058805f00620fc41f985650aba059c16484fb09ce2b641a38069031e06bc22140598082191c02a800d020e02c402f82bb03ee076c66b857b04a2097c1578059000a160425185b50d721c646f2813280b301cc79e8059121504ce29e8147186a054a062cecf02cd01560208f4b0af60aec15981f9018a01b46eb4041801a04cc02a8bb70082177202ac1330162017c0e380050a7a01547ba814480ab0014058805f094616041fc814f07d6163c08b87171cde1bbc02a8c02826704cc08f80b1021104ce058805f0266061422c85811ce906160998459020e0614002413388b211a40838133029e045c7878e9e830b0e6433e8c4902bd04ce5db8e510bb902c62d881d7123200340eb80051c6e02c415d81330a7a01a4299818508b60e642c18ad505e61c14718844d070e144c6f785610ac607a46f28269020e068c48d81ee830b051c0ea847900a2054a099c00d00d2001471b80b104c206042a58133030a14cc46189ac826704cc22d8bde830b230c0a7818508e236fa0ebc00d0c8e001471b81d710b60f840bb81e107320eac6e041e180d603ea0ebc2611f0203d20eac147048e03ea0e4c909118600ea0d8c16701c23c2c0b2404d809a02da0d5c33106720ee2048c091012e166471581890122025c2cc8e2b07cd0246048833b068a1bda048c09106720cfc1f140918356072402f80a506f2025c0d58329070a05c40ea85890c8e087c03480a5003213ec0d880e50121075604b81ab00be02941bc806902e2217410f803909f6191c04841c98c8e00920d5c1c900be0c7c37b8005003200340d8820107321a8c35a84fb023e375406140638b02018a0cbc05f035601a40cb41d182fa14da0e4c3391f39025e04b81c900d60f8419f8bce8393025c0c4c01907c9025e0e483850672074404b818913aa13c4436418989f6139c4374097921206242c28097175e02d417585d703aa075c33087ae83af13c41758de11752228a0eac981157d025e5d780b505d613ec273809683a3072419c89090312166c0e7c1cf110a13ec51d41cf89e2139c44141c980760bac7158baf0b0a166c05a81c901ea01ac44241c981ea01ac04bc86f114a1ebc1648096838f116422d8144809b3034026410386ca040a011c34b004507161a6802283870da401141c186da008a0dcc36f004506d61b9802283670dac01141a786ea008a0c8c371004506161a8802282fb1074011417388b61112086c3310219053622c8f7c826f11f435e40698d8a01a4002815102ba04be006812b873211c40974069987a01a2094ce3700bd01360028131009a04d43238069800a02ac27d805f0222003430d83f9072e054400c83e71c5d))) (q (q (ReplayFast.packedGroup 6 0x84c6d182b3045e133c47f8d8c80b70014020c057087e16bc2de85ad0ad60a843348d9f1d3a319c6a384c3039e016c0f181d9008235e202dc03900b6122c25c84e710de229446f847d0095016e01c869311ea28d409b4057800a10dc0028e0f1b3e017402b805b198d015e02e896700ad01766ca81b31b3d016e0da835d1b2101666e381f91e85015621b800480a710bc002404d9d420012021c35d0c7500ee0c088148013010c0048005085e175c0bc803a808700240218009022205f42308c0d0a6d010e0358866801300145f5800500722ddc00c80430062264c4cc897308c601344cd827104e616fc088846b0012261402983e90af6003406d837a80a700142cc843308020ffc2028329017a3a2a026c00500722ddc27389988087010c0028b77003225e44be89770b02118c026811102ea11ac16a404d800a2ddc002827309b625fa021c005008604442eb8ac5008f011400280e90cd101165d7800480873ce4234800c808308b4005403f814a01ac436403b81ea01ac437403984060012017c0050356250a015c08909e22322014c40f0111009612785a90f0a037a011c031156e22844fd821d157100863e788a311ba220c63f886c802321bc44288a511ca39fc037400f81da034a003c0050b4e16640694005804600440208007001e0014072814e800b0014014800d025603ea007c00f000a00440108165025e043a003c0b9001e01a42c1801100420bc438b800702ca06140064007801e02e4034858305e21c5c0038533058e340c271816c801f004400780250046051a012c005001e00440978030801f00340bd802302e6008c0158245001e0094017803908b60aec0a78ec111c2054c38f825f0326056a017c0250ee500ae07080b710a20fac2c184710315008e00c800701ea39ec130400f804600ac00781650262163c238858300b6179a007c011058e07547598583001d00ae01180e1021602dc2c18eb280470044003803908b6008c07088510216021405b858f08e202fc2e8825503462e5a011c03908b2116c0038023021e323c06a402388b600e4003800f0046068c05f803b029d003e0ae847116fd001e02f8093009a003401780450162001c22d809d10a2043c0118150800f0034015847107d6163c008802f008a02c40b8804d000e017c2c082f90e0a311c7598df50842134c35482c90596021409881a104de106404a800e805700bc02280b102e20034026809300be053c01f80e102ca057422d81330f49003e021858105f2134c0d68c6100c609a4015830104ae003c064402f80d2011c0b8800d005e017c2c080110042011c0b8804d00721c1435a800d007e0154238878f0009011e1608011004201a4006809300be160400284a3008e116c0a78055021e163c1f5847100e1011e0b8800d009a017c2c0808f00a63784023816480ab013404982c7021d00ee122803a809b00440498041828e0104018403f858e0592017c011004200e402f858105e200bc38b804d00aa311c0b2402f80be16040088031020a00fc0ac40258a7a0012003c011008a001c012805900ba019400c802f0d9201d4043803102aa171c63a4087808a02c4012805d00ca14d4008805f0b0202ba03ac0450162009402e80650a6a004402f8581015e0044066815480cb017c27d805d00be001c022858100ca02c400880250582001404c817f00b2048c029406580be053c295801100ba016402280250582001c02f85810062053c0af845f00a5017602280b1004a0304218854d1ea9016602280b100220564012805f0b02016408780190a6a1a840574059808a02c40b2805f0b02003423883eb0315011e02d88e0804709d43308de104aa0b1c36980c30b1e008c2e8403b815a008e238800c800f001c03480b6800f01140fe809f008a02c40988011026a0b1c0ae805f0a5a011c2c0803b0222026c22f84590692359c77d8019011a05bc38b81c5004606ec7378007073e0192022c011004a0084049803900be16040bf87051bc20114034804d0242017c2c0893105f1015617c84e905a238c409285ec809b0044010808b0202163c163818c808b0044010817f00be1604018810502b200fc006403b8b02311c0064033845200ca016c57b1bb6387a012c0250023191c008802d001a013402a804502ba057c0b381a50b061164136803b0a52149409480e0808b0154026800d02ee0044157805d0b06016403a8115059a314c3eb8717027a19cc02281e11dd62d6c178810703d2071c7c4833d05de3ab203ac17d08b2031c002405d822204b40be84591dcd0166016801100aa0134006817700b2045408c8c530e2e392474d811e80b3032c2c183eb02ee0abc0be845900b201d40024059833e055a02ac04d001a00b406a816508b2016c0e8404d803200340168011017201340348583000a071c0bb82f1027e1c5c1cc861b010d013600281c702ee01342c182f90e0a04fc27486b50732374c0d8403b819e075c293814f02a605f46b1402d80760adc016806900ba028400680190b0601547a386f680ab05dc00c80590072068c0cc805500be05c405d81910bd2060a02ac0190a6a0cfc41e8055021a309a050c03b00b200b402e8019000a01a40fe803905360e5c0e583af05fa0fd447b85ef001a02d407780d902ee329c0508f47034614745d340a1800a160c02f81710142) (ReplayFast.packedGroup 6 0x2a013c08d0015007e014800a803b03a400540159a0231445518d06800b002c07b8001000a265c0a140058116024c0008099001600140748407080226dc05e80190c6d0016045800509620052002c08b012600042de80050132271c0a14005801603a4000808b012616fc06e801d028201b4059807300c203cc004808f02d213742708259074e08f41c481ef001a068c2038401000a0c7c5e8801f08b2009c01680bb016e119c347402d9972049c48a4027816232e4093814d1175007e05c801f01be116c038401f8102044200ec08b012616fc00085bd044a08cc25882588013017c0054001801601540048001008a028400e80178ada02441ff4001801201040db80190002015402d80c311ea350c081834f007617f40098017004a32c400f80790506338c69f80831845007e00480410002007a012c00b00aa0df458b401780120004061804111ea01740058055043602441c84009801a002c02a8009008a0284074856d0116027c04b83fe8013002c02f80010222002441683430b0601ac07a8881009222fc22d804a8013030c02d81b711ea35140528c808003002c02f802500020064004800d08b201ac07a80a5007e28d409380750096220a004c055006d000600480410001002600b802500b62c7c005847b00aa017c0048583006a02d4006840708b218ac18f82f11c621a04013807f0f8601f40538f6f10960b92013c0630fa1002600581b700be00e400487db0faa009c3f187dd0f8630747b84017804a005c0168041163e00c405a803500121f1427d87e8806b002c23d805f006a327c27d86068063009402a840107ee15ec2b6811b012616fc2e4402d802e0006005805508f60f8400080b5080e009402f8ec90146019407e4017804a01540168c29002e046a016c01900aa11ec0168407016a0f9c000402d805a02d40488000805b01542008025005a16fc04e402d80aa10041a088f7005a08d4732402588f6013c005803d0062015400680c1009a017c0558069010a037401284691b6900966388e050049021661f8f7b029500f602a8663178211ec0274031801614a402a8663001a11642bd83e90182013402f805b0062091401e808508d231742108c91020e0b0c5c680b6810b11642338d8918ba10840be8e93020e006419d81690e2900f6122852908b211a45c18c5d084221f4759870b020e2c5443a403180160154331800d0a521164060805f00b600c423380a90486009c04285830612208403a8005007902a60188d8902fa01040db80a71a89002e02a800a813316fc2de8233045a02a2005c099001501c645f824700e102560b08003017d002e04a8189001502561f3800a80f7023c24c405780d2015a037cccb1b5207046d94057851e02b405b80e30d8d00e6004806e8043023c5d8401f91ea030c02e40018016000402b80ed01e203a404f8007003e0004035401f8002002c01485bd00ae017c060800f014a00bc010401d812a2e92000c057001603b40008057003a007c654401d8002007402b8039010e334c0638caf19aa103424088c88073023c03d401d8002015c01c80c50039007e06b800a803b021c1c980c91976007c020800b013607642de85bf003a32d2064c3630c260652063c0e90015031602b80ed001500e6005805701da015c0008041198a32d411681e31985009601c8024818700e437240238072008a010c0390041004601c8010804f00e4013407d807201f2002c30f000902fe01c8688817b001401c80d0817700e433240b9807227aa05bc03909f902c601c89b4815f00e448840ad807223fa055c03911f9029e01c8692814338ac002409f9882001204ecc6f0009026e138800481333884002409588720012049c5a70009023e2eb8004811b168c002408b8b320012043c4330009021601c887680eb00e4451407180722a5a037c0390fbd01a601c82d880cb00e40c3405b8072093a024c039114100f601c88a480531694002401d800a18d45e6819b01e20e542e185a31eb1000601c8005003a00040248057001610fc1ca8393007a0c2c01485bd0b7e168c1278019018202f41fd81da8053384c002401d8072001400e80290002012402b800b1aa2077c02d843f01ae03a41ca83931a0a2f4c01e830b05da35fc16c8e131b8e168c01e80bd07f62efc309401d80ae00a4116801c80bf0a54002401d80020124005805b003a035c02f8d04803b00142cc800b1c9a16941ca8393007a0c2c26b80a7039a007202fc039037e074c11c823b00be35fc6c381e50a82150c2e588a5110a06a444b405f9a7608b46a0405d8072093c0db8d408053079c014405b800a0a540054029800a10cc000804900160e541c9829500ae0fec1948613000a10cc13f8b770032166413982710b7a16fc52380bd0182076c01486070069015e002805716ee00345d78cfd08e2017427d805a80bb11a4599405b88d2232202bc00b00b619c40058cf9037206cc02b405b99ee069c0c88ca300af03e467d404196ee0012018c039006100a600487c480170014020800500ae3a7400280571e52015c0de805b0dd6074c685800b000a015c21f83631b3e3654268802880b7001401c8057087e3a74150805b034606f40e9800b00ba35e40ee855106c63654268886f114a110c442405d800a00e402b8e9d087e0a8402d81d3001616b42b7824f0462)) (q (ReplayFast.packedGroup 4 0x10047028bc1004a00a401140259b6236dc2258d28804705ac357872b004607046d68d0f17c633d2011cccd194a2f8c65040218036007e029807a8037004400180370055006600880030082026c0448019003600842738b328037021c0074019810e005a008c01100aa005e0018017012500562388ccd1b6e07046d64013808600a4037401180d200342388db480070004001801f001e000c01d801b002601040048099004a007c008822f00b2028c11884df00ad004600185bd0b7e00ec0098041001202640128019011e007c114807707ca10ec1c986eb001a12742a580270022023c00f80330046005401780e68023122c27380108067023c0ee80231ada00be00f80510902058a011c1cf022200ac011847100cd009e2a58d30804b007c06480010006001400c8009003e00ec0128013004e01dc0518f5e804f00bc0098003003200242df85b7004e16f400f80a303ea03f41fd819c805f000c00c808f003e0f941ca4003804e007c0008003005e12c401e8099172a3b12001c0390b7a16fc000801f01a6002c04a8003006500f60008027003e00bc258809909c100e604783e6805f16f40174037811600d602a80928023237c6ee8010801f003c00e8019008a0f92007c029000a3d4a005c00f001500c607b800a805b03b4005402981e6) (ReplayFast.packedGroup 3 0x600dc000800b003d0006004800100aa00b42004001801a001400180550002001c79e83e0801b021c0c48f5280170024018801d08010026001856d006900160048013001600140b4801100d20154014800d001e010c00a82a90111004e005800502d2004405b80ad0b26150402a800d090e003c0be400b8016000c04d8041002201a400980af015a13ac05d4013810e005c61f400b80aa000c049856d0116100400b800a8023004405c801f0022011c05c401180d2004400c80210036001402980a30086008c00280530025008e00e800d080e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28041 : (runProg 6 (evenMask 217) (s28041,get4 s28041 0) p28041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h52 h56 h63 h64 h76 h84 h87 h90 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have u42 := (R u106 Z2136 106)
  have u111 := (R (R (R (R (R Z2453 u79 79) u103 103) u107 107) u109 109) u127 127)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28041 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4967,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1079,(R Z5439 u117 117),Z1079,Z1079⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6300,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3359⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5095 u84 84),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1373,(R Z5582 u117 117),Z1373,Z1373⟩,⟨Z2461,Z6628,Z2461,Z2461⟩,Z3615⟩,⟨⟨(R u76 Z596 76),Z5210,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1666 1),(R Z5718 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 (R u52 Z2683 52) 56),Z7220,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,Z3866⟩,⟨⟨(R u76 Z797 76),(R (R Z5323 u90 90) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1851,Z5964,Z1851,Z1851⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7702 u111 111),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4443⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5005,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1121,(R Z5474 u107 107),Z1121,Z1121⟩,⟨Z2250,(R Z6364 u28 28),Z2250,Z2250⟩,Z3424⟩,⟨⟨Z410,(R Z5120 u84 84),Z410,Z410⟩,⟨Z1464,(R (R Z5617 u107 107) u109 109),Z1464,Z1464⟩,⟨(R u57 Z2509 57),Z6739,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3670⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z5238 u107 107),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨Z1724,Z5741,Z1724,Z1724⟩,⟨(R u62 Z2780 62),Z7337,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4087 u107 107)⟩,⟨⟨Z859,(R Z5352 u90 90),Z859,Z859⟩,⟨Z1894,Z6048,Z1894,Z1894⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R (R Z7760 u28 28) u40 40) u111 111),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4623 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5045,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1193,Z5501,Z1193,Z1193⟩,⟨Z2296,Z6460,Z2296,Z2296⟩,Z3500⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z5142 u84 84),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u126 Z1546 126),(R Z5639 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6830,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3746⟩,⟨⟨Z680,Z5262,Z680,Z680⟩,⟨(R u106 Z1756 106),(R (R Z5807 u107 107) u117 117),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7517 u40 40),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z4199⟩,⟨⟨Z919,(R (R Z5385 u90 90) u107 107),Z919,Z919⟩,⟨Z1954,Z6128,Z1954,Z1954⟩,⟨(R u126 Z3208 126),(R (R Z7834 u40 40) u111 111),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4715 u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z5073 u84 84) u90 90),Z247,Z247⟩,⟨(R u121 Z1276 121),(R Z5534 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2364 62),Z6532,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3563⟩,⟨⟨(R u76 Z580 76),(R (R Z5174 u84 84) u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5676 u107 107) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2663 u116 116),Z6931,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3809⟩,⟨⟨(R u7 Z720 7),(R Z5294 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R Z5843 u117 117),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u57 Z2945 57),(R Z7596 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4335 u107 107)⟩,⟨⟨Z982,Z5419,Z982,Z982⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6224 u111 111),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3318,(R Z4940 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4977,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1097 u30 30),Z5447,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2191,Z6320,Z2191,Z2191⟩,Z3382⟩,⟨⟨(R u7 Z339 7),(R Z5100 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1390,Z5591,Z1390,Z1390⟩,⟨(R (R Z2478 u40 40) u64 64),Z6652,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3619⟩,⟨⟨Z605,Z5216,Z605,Z605⟩,⟨(R u1 Z1678 1),(R Z5723 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2722,(R Z7245 u111 111),Z2722,Z2722⟩,Z3875⟩,⟨⟨Z811,(R Z5333 u90 90),Z811,Z811⟩,⟨Z1859,Z5984,Z1859,Z1859⟩,⟨(R u57 Z3021 57),(R Z7727 u111 111),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4495⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5021 u107 107) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1128,(R Z5479 u107 107),Z1128,Z1128⟩,⟨(R (R Z2266 u12 12) u42 42),Z6404,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,Z3430⟩,⟨⟨(R u65 Z422 65),(R Z5125 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5621 u107 107) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2525 57),(R Z6759 u40 40),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3716⟩,⟨⟨Z656,(R Z5243 u117 117),Z656,Z656⟩,⟨(R u106 Z1740 106),(R (R Z5789 u107 107) u109 109),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7366,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z4115⟩,⟨⟨Z877,(R Z5357 u90 90),Z877,Z877⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z6064 u28 28),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7777 u40 40),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩,(R Z4641 u109 109)⟩⟩,⟨⟨⟨Z141,(R Z5058 u84 84),Z141,Z141⟩,⟨(R u56 Z1202 56),(R Z5512 u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2306,(R Z6476 u40 40),Z2306,Z2306⟩,Z3517⟩,⟨⟨(R Z514 u12 12),(R (R Z5158 u84 84) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u63 Z1560 63),(R Z5648 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R Z6845 u28 28) u111 111),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3759⟩,⟨⟨Z692,(R (R Z5277 u107 107) u109 109),Z692,Z692⟩,⟨Z1765,(R Z5818 u109 109),Z1765,Z1765⟩,⟨(R u63 Z2842 63),(R (R Z7528 u28 28) u111 111),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4235⟩,⟨⟨(R Z942 u23 23),(R (R Z5391 u90 90) u109 109),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z1971 u110 110),Z6168,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u63 Z3230 63),(R Z4910 u84 84)⟩⟩,⟨⟨⟨Z269,(R (R (R Z5080 u84 84) u90 90) u109 109),Z269,Z269⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5557 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u63 Z2404 63),(R (R Z6560 u28 28) u111 111),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3570⟩,⟨⟨(R u76 Z584 76),(R Z5181 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1638,(R (R Z5683 u109 109) u117 117),Z1638,Z1638⟩,⟨(R u52 Z2668 52),(R Z6995 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3829⟩,⟨⟨Z758,Z5301,Z758,Z758⟩,⟨Z1822,(R Z5858 u117 117),Z1822,Z1822⟩,⟨(R u121 Z2954 121),(R Z7615 u111 111),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4353 u117 117)⟩,⟨⟨Z1023,Z5424,Z1023,Z1023⟩,⟨Z2083,Z6244,Z2083,Z2083⟩,Z3323,(R Z4946 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4987 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1102 u30 30),Z5452,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2202,Z6336,Z2202,Z2202⟩,Z3388⟩,⟨⟨Z387,(R Z5108 u84 84),Z387,Z387⟩,⟨(R u76 Z1426 76),Z5596,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2498,Z6672,Z2498,Z2498⟩,Z3642⟩,⟨⟨Z621,Z5222,Z621,Z621⟩,⟨(R u65 Z1695 65),(R (R Z5728 u109 109) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2738,Z7261,Z2738,Z2738⟩,Z3879⟩,⟨⟨(R u1 Z828 1),(R Z5340 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1868 u116 116),Z6008,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7743 u28 28) u40 40),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5027 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5484 u109 109) u117 117),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6420,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,Z3452⟩,⟨⟨(R u65 Z431 65),(R Z5131 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1497,(R Z5627 u109 109),Z1497,Z1497⟩,⟨(R u121 Z2547 121),Z6795,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3729⟩,⟨⟨Z665,(R Z5250 u109 109),Z665,Z665⟩,⟨(R u106 Z1746 106),(R (R Z5794 u107 107) u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u126 Z2815 126),(R Z7439 u40 40),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4135 u84 84)⟩,⟨⟨Z897,(R (R Z5365 u90 90) u109 109),Z897,Z897⟩,⟨Z1924,(R Z6092 u111 111),Z1924,Z1924⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7783,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5062 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1235,Z5516,Z1235,Z1235⟩,⟨(R Z2318 u61 61),Z6500,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3524⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R (R Z5163 u84 84) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R Z1574 u23 23),Z5657,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u52 Z2623 52),(R Z6864 u40 40),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3778⟩,⟨⟨(R Z703 u110 110),(R (R Z5281 u107 107) u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1773,(R (R Z5824 u109 109) u117 117),Z1773,Z1773⟩,⟨(R u56 (R u52 Z2885 52) 56),(R Z7583 u40 40),(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩,(R Z4263 u90 90)⟩,⟨⟨(R u87 Z961 87),(R (R Z5399 u90 90) u117 117),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1976 u110 110),Z6184,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4916 u84 84)⟩⟩,⟨⟨⟨Z292,(R (R (R Z5084 u84 84) u90 90) u117 117),Z292,Z292⟩,⟨Z1341,Z5566,Z1341,Z1341⟩,⟨(R u63 Z2413 63),Z6580,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3589⟩,⟨⟨(R u76 Z588 76),(R Z5195 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1653,(R Z5689 u117 117),Z1653,Z1653⟩,⟨(R u56 (R u52 Z2673 52) 56),(R (R Z7028 u40 40) u111 111),(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,Z3837⟩,⟨⟨Z772,(R Z5313 u90 90),Z772,Z772⟩,⟨(R u52 Z1832 52),Z5894,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u121 Z2958 121),Z7637,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4391 u109 109)⟩,⟨⟨(R Z1046 u23 23),Z5429,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u57 Z2100 57),Z6260,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3333,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4994 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z5459,Z1114,Z1114⟩,⟨Z2215,Z6352,Z2215,Z2215⟩,Z3412⟩,⟨⟨(R u1 Z398 1),(R Z5113 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5602,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z6688 u40 40),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3651⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5229,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1703 65),(R Z5734 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2744 u61 61),(R (R Z7284 u40 40) u111 111),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3883⟩,⟨⟨(R u65 Z845 65),(R Z5346 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,Z6032,Z1879,Z1879⟩,⟨(R u121 Z3046 121),(R (R Z7751 u28 28) u111 111),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4607 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5034 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5492,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2285,(R Z6440 u111 111),Z2285,Z2285⟩,Z3470⟩,⟨⟨Z457,(R Z5136 u84 84),Z457,Z457⟩,⟨(R u126 Z1535 126),Z5633,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u52 Z2573 52),Z6809,(R u52 Z2573 52),(R u52 Z2573 52)⟩,Z3737⟩,⟨⟨(R Z676 u30 30),(R Z5254 u117 117),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u106 Z1752 106),(R Z5800 u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2825,(R Z7491 u28 28),Z2825,Z2825⟩,(R Z4171 u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z5371 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1948 u40 40),Z6112,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u126 Z3197 126),(R Z7808 u40 40),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4687⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5067 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),Z5525,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2351 62),(R Z6516 u40 40),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3531⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z5672 u107 107) u109 109),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2659,(R Z6922 u28 28),Z2659,Z2659⟩,Z3803⟩,⟨⟨(R u7 Z713 7),(R Z5287 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1794,(R (R Z5833 u109 109) u117 117),Z1794,Z1794⟩,⟨(R u57 Z2936 57),(R Z7591 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨(R u52 Z974 52),(R Z5406 u90 90),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u7 Z1995 7),Z6200,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3303 126),Z4935⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5090 u84 84),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1364 u28 28),(R Z5573 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2423,(R Z6592 u111 111),Z2423,Z2423⟩,Z3596⟩,⟨⟨(R u76 Z592 76),(R (R Z5204 u90 90) u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1657,Z5696,Z1657,Z1657⟩,⟨(R u56 (R u52 Z2678 52) 56),(R Z7153 u40 40),(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,Z3859⟩,⟨⟨(R Z779 u12 12),(R (R Z5318 u90 90) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1845,(R Z5942 u111 111),Z1845,Z1845⟩,⟨(R u121 Z2962 121),(R (R Z7692 u28 28) u40 40),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4415⟩,⟨⟨Z1054,(R Z5435 u109 109),Z1054,Z1054⟩,⟨(R u106 Z2164 106),(R Z6276 u40 40),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3352,Z4959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4968,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1082,Z5441,Z1082,Z1082⟩,⟨(R (R u106 Z2186 106) u122 122),Z6304,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3372⟩,⟨⟨(R u7 Z335 7),(R Z5096 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1384,Z5587,Z1384,Z1384⟩,⟨Z2467,Z6632,Z2467,Z2467⟩,Z3616⟩,⟨⟨(R u76 Z597 76),(R Z5213 u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u1 Z1672 1),(R Z5719 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 (R u52 Z2684 52) 56),Z7241,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,Z3868⟩,⟨⟨Z800,(R Z5325 u90 90),Z800,Z800⟩,⟨Z1853,Z5968,Z1853,Z1853⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7714,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4451⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5006,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1124,(R Z5475 u107 107),Z1124,Z1124⟩,⟨Z2259,Z6368,Z2259,Z2259⟩,Z3425⟩,⟨⟨(R u65 Z415 65),(R Z5121 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5618 u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),(R Z6743 u40 40),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3671⟩,⟨⟨Z652,(R Z5239 u109 109),Z652,Z652⟩,⟨(R Z1734 u42 42),(R Z5743 u117 117),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u62 Z2781 62),(R Z7338 u40 40),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4091 u109 109)⟩,⟨⟨Z864,(R (R Z5354 u90 90) u107 107),Z864,Z864⟩,⟨Z1895,Z6052,Z1895,Z1895⟩,⟨Z3104,(R (R Z7762 u28 28) u40 40),Z3104,Z3104⟩,(R Z4627 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5047 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u56 Z1195 56),(R Z5504 u117 117),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2297,Z6464,Z2297,Z2297⟩,Z3501⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z5143 u84 84),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1553,Z5641,Z1553,Z1553⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6834 u40 40),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3754⟩,⟨⟨Z683,Z5263,Z683,Z683⟩,⟨Z1757,(R Z5809 u107 107),Z1757,Z1757⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7518,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,Z4203⟩,⟨⟨Z926,(R (R (R Z5386 u90 90) u107 107) u117 117),Z926,Z926⟩,⟨Z1962,Z6136,Z1962,Z1962⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z7843 u40 40) u111 111),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,(R Z4904 u84 84)⟩⟩,⟨⟨⟨Z265,(R (R Z5075 u84 84) u90 90),Z265,Z265⟩,⟨(R u121 Z1277 121),Z5536,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2368 62),(R Z6536 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3564⟩,⟨⟨(R u76 Z581 76),(R Z5176 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5678 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2664 u116 116),Z6948,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3823⟩,⟨⟨(R u7 Z722 7),Z5296,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z5845,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u57 Z2946 57),Z7598,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4337 u109 109)⟩,⟨⟨(R u52 Z983 52),Z5420,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6232,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3319,(R Z4941 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4979,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1098 u30 30),Z5448,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2194,Z6324,Z2194,Z2194⟩,Z3384⟩,⟨⟨(R u7 Z340 7),(R Z5102 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1391,Z5592,Z1391,Z1391⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6656 u40 40),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3620⟩,⟨⟨Z609,Z5217,Z609,Z609⟩,⟨(R u65 Z1689 65),(R Z5725 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2729,(R (R Z7252 u28 28) u40 40),Z2729,Z2729⟩,Z3876⟩,⟨⟨(R u1 Z814 1),(R Z5335 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1862,Z5988,Z1862,Z1862⟩,⟨(R u57 Z3022 57),(R Z7735 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4523 u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5022 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5481 u109 109),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R (R Z2268 u12 12) u42 42),Z6408,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,Z3443⟩,⟨⟨(R u65 Z424 65),(R Z5127 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1487,(R Z5623 u107 107),Z1487,Z1487⟩,⟨(R u121 Z2535 121),(R Z6761 u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3718⟩,⟨⟨Z657,Z5245,Z657,Z657⟩,⟨Z1741,(R (R Z5790 u107 107) u109 109),Z1741,Z1741⟩,⟨(R u62 Z2789 62),(R Z7380 u111 111),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4121 u84 84)⟩,⟨⟨Z879,(R Z5358 u90 90),Z879,Z879⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),Z6068,(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R Z3120 u122 122),Z7778,(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4643 u109 109)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5059 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1203 u23 23),(R Z5513 u109 109),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2310,(R Z6484 u111 111),Z2310,Z2310⟩,Z3519⟩,⟨⟨(R Z515 u12 12),(R (R Z5159 u84 84) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u63 Z1563 63),(R Z5654 u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2613,(R Z6851 u40 40),Z2613,Z2613⟩,Z3762⟩,⟨⟨(R Z700 u110 110),(R Z5278 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1767,(R (R Z5819 u109 109) u117 117),Z1767,Z1767⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z7536 u111 111),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,Z4247⟩,⟨⟨(R Z943 u23 23),(R (R (R Z5393 u90 90) u109 109) u117 117),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1972 u110 110),Z6172,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u63 Z3231 63),(R (R Z4913 u84 84) u109 109)⟩⟩,⟨⟨⟨Z270,(R (R Z5081 u84 84) u90 90),Z270,Z270⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5561 u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u63 Z2407 63),(R Z6568 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3572⟩,⟨⟨(R u76 Z585 76),(R Z5185 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1646,(R Z5685 u109 109),Z1646,Z1646⟩,⟨(R u52 Z2670 52),Z7003,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3830⟩,⟨⟨Z761,(R Z5303 u117 117),Z761,Z761⟩,⟨(R u52 Z1826 52),(R Z5864 u117 117),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u121 Z2955 121),(R Z7623 u40 40),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4355 u117 117)⟩,⟨⟨Z1032,Z5425,Z1032,Z1032⟩,⟨(R u57 Z2095 57),Z6248,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3324,(R (R Z4948 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4989,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1103,(R Z5456 u109 109),Z1103,Z1103⟩,⟨Z2207,(R Z6337 u111 111),Z2207,Z2207⟩,Z3390⟩,⟨⟨(R u1 Z389 1),(R Z5109 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1427,(R Z5599 u107 107),Z1427,Z1427⟩,⟨Z2500,(R Z6673 u40 40),Z2500,Z2500⟩,Z3645⟩,⟨⟨Z623,Z5223,Z623,Z623⟩,⟨(R u65 Z1698 65),(R Z5730 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2740 u61 61),(R Z7262 u111 111),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3880⟩,⟨⟨(R u1 Z830 1),(R Z5341 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1869 u116 116),(R Z6012 u40 40),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u57 Z3032 57),(R (R Z7745 u28 28) u111 111),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4547⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5029 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5486 u109 109),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u106 Z2282 106),Z6424,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3456⟩,⟨⟨Z436,(R Z5132 u84 84),Z436,Z436⟩,⟨Z1498,(R (R Z5628 u109 109) u117 117),Z1498,Z1498⟩,⟨(R u121 Z2548 121),(R Z6796 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3732⟩,⟨⟨Z667,Z5251,Z667,Z667⟩,⟨(R u106 Z1749 106),(R Z5796 u107 107),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u126 Z2816 126),(R Z7447 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4139 u84 84)⟩,⟨⟨Z909,(R Z5366 u90 90),Z909,Z909⟩,⟨Z1931,Z6100,Z1931,Z1931⟩,⟨(R u62 Z3191 62),(R Z7787 u40 40),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4667⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5064 u84 84) u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u57 Z1239 57),(R Z5517 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2319 u61 61),Z6504,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3527⟩,⟨⟨(R u76 Z573 76),(R (R Z5165 u84 84) u109 109),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1580,Z5658,Z1580,Z1580⟩,⟨Z2629,(R Z6874 u40 40),Z2629,Z2629⟩,Z3780⟩,⟨⟨(R Z704 u110 110),(R Z5283 u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1787,(R Z5826 u109 109),Z1787,Z1787⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R Z7585 u111 111),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,(R (R Z4283 u90 90) u109 109)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5401 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1990 7),Z6188,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4919 u84 84)⟩⟩,⟨⟨⟨Z293,(R (R Z5086 u84 84) u90 90),Z293,Z293⟩,⟨Z1353,Z5567,Z1353,Z1353⟩,⟨(R u63 Z2415 63),(R Z6584 u40 40),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3591⟩,⟨⟨(R u76 Z589 76),(R Z5196 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1654,Z5691,Z1654,Z1654⟩,⟨(R u52 Z2675 52),(R Z7097 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3841⟩,⟨⟨Z773,(R Z5314 u90 90),Z773,Z773⟩,⟨Z1833,Z5898,Z1833,Z1833⟩,⟨(R u121 Z2959 121),(R Z7646 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4403⟩,⟨⟨(R Z1047 u23 23),Z5431,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u57 Z2102 57),Z6264,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3335,Z4954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4996,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1116,(R Z5460 u117 117),Z1116,Z1116⟩,⟨Z2242,Z6356,Z2242,Z2242⟩,Z3413⟩,⟨⟨(R u1 Z401 1),(R Z5115 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1447,Z5603,Z1447,Z1447⟩,⟨(R (R Z2504 u110 110) u111 111),Z6700,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3661⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z5231 u117 117),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R u65 Z1704 65),Z5736,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2772,Z7289,Z2772,Z2772⟩,Z3884⟩,⟨⟨(R u65 Z847 65),(R Z5347 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,Z6036,Z1885,Z1885⟩,⟨(R u121 Z3048 121),(R Z7755 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4613 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5036,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5494,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u76 Z2286 76),Z6448,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3471⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z5139 u84 84) u107 107),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u126 Z1536 126),(R Z5634 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u52 Z2576 52),(R Z6813 u40 40),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3738⟩,⟨⟨(R Z677 u30 30),Z5256,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u106 Z1753 106),(R Z5802 u107 107),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u56 Z2826 56),(R Z7496 u40 40),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4183 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5382 u90 90) u107 107) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1949,Z6116,Z1949,Z1949⟩,⟨(R u126 Z3199 126),(R Z7823 u40 40),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5068 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1253 57),Z5526,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u62 Z2356 62),Z6520,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3533⟩,⟨⟨(R u76 Z577 76),(R (R Z5170 u84 84) u109 109),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1606,(R Z5673 u107 107),Z1606,Z1606⟩,⟨(R Z2660 u116 116),Z6923,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3805⟩,⟨⟨(R u7 Z714 7),(R (R Z5288 u109 109) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z5838,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u57 Z2939 57),(R (R Z7592 u28 28) u40 40),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4307 u90 90)⟩,⟨⟨Z976,(R (R Z5408 u90 90) u117 117),Z976,Z976⟩,⟨(R u7 Z1996 7),Z6208,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3306 126),(R Z4937 u90 90)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5091 u84 84),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1365 u28 28),Z5575,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2454,Z6600,Z2454,Z2454⟩,Z3610⟩,⟨⟨(R u76 Z593 76),(R Z5206 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1658,Z5700,Z1658,Z1658⟩,⟨(R u56 (R u52 Z2679 52) 56),(R Z7163 u40 40),(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,Z3860⟩,⟨⟨(R Z780 u12 12),(R (R Z5319 u90 90) u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1846,Z5950,Z1846,Z1846⟩,⟨(R u121 Z2963 121),(R (R Z7694 u28 28) u111 111),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4435 u107 107)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5436,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u106 Z2171 106),(R Z6284 u111 111),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3353,Z4960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4971 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1083,Z5443,Z1083,Z1083⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6308,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3373⟩,⟨⟨(R u7 Z336 7),(R Z5097 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1388,(R Z5589 u107 107),Z1388,Z1388⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6636 u40 40),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3617⟩,⟨⟨(R u76 Z598 76),(R Z5214 u109 109),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u1 Z1675 1),(R Z5720 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u56 (R u52 Z2685 52) 56),(R Z7243 u40 40),(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩,Z3873⟩,⟨⟨(R u76 Z803 76),(R Z5327 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1855,Z5972,Z1855,Z1855⟩,⟨Z3018,(R Z7715 u111 111),Z3018,Z3018⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5008 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1126,(R Z5476 u107 107),Z1126,Z1126⟩,⟨(R (R Z2264 u12 12) u42 42),Z6380,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,Z3427⟩,⟨⟨(R u65 Z418 65),(R Z5122 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5619 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),Z6755,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3675⟩,⟨⟨Z653,Z5240,Z653,Z653⟩,⟨Z1735,Z5745,Z1735,Z1735⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7344,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z4103⟩,⟨⟨Z866,(R (R Z5355 u90 90) u109 109),Z866,Z866⟩,⟨Z1897,Z6056,Z1897,Z1897⟩,⟨Z3116,(R (R Z7763 u28 28) u111 111),Z3116,Z3116⟩,(R Z4631 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5049,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u56 Z1197 56),Z5509,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2300,Z6468,Z2300,Z2300⟩,Z3503⟩,⟨⟨(R u106 Z484 106),(R Z5146 u84 84),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1554,(R Z5643 u117 117),Z1554,Z1554⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6836 u111 111),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3756⟩,⟨⟨Z686,(R Z5264 u117 117),Z686,Z686⟩,⟨(R u106 Z1758 106),(R (R Z5812 u107 107) u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u63 Z2836 63),(R Z7519 u111 111),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4219 u107 107)⟩,⟨⟨(R Z938 u23 23),(R (R Z5388 u90 90) u107 107),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1963,Z6148,Z1963,Z1963⟩,⟨(R u63 Z3228 63),(R Z7845 u40 40),(R u63 Z3228 63),(R u63 Z3228 63)⟩,(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨Z267,(R (R Z5076 u84 84) u90 90),Z267,Z267⟩,⟨(R u121 Z1279 121),Z5540,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2370 u42 42),(R Z6548 u28 28),(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3566⟩,⟨⟨(R u76 Z582 76),(R Z5178 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5680 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2665,(R Z6961 u28 28),Z2665,Z2665⟩,Z3826⟩,⟨⟨(R u7 Z723 7),Z5298,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1818,(R Z5848 u117 117),Z1818,Z1818⟩,⟨(R u57 Z2947 57),Z7604,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4343⟩,⟨⟨(R u52 Z986 52),(R Z5422 u107 107),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6236,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3321,(R (R Z4944 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4983 u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1100 u30 30),Z5449,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2196,Z6328,Z2196,Z2196⟩,Z3385⟩,⟨⟨(R u7 Z342 7),(R Z5103 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1392,Z5593,Z1392,Z1392⟩,⟨(R (R Z2480 u40 40) u64 64),Z6660,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3632⟩,⟨⟨Z615,(R Z5218 u117 117),Z615,Z615⟩,⟨(R u65 Z1692 65),(R Z5726 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2731,(R Z7253 u28 28),Z2731,Z2731⟩,Z3877⟩,⟨⟨(R u1 Z817 1),(R (R Z5336 u90 90) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1865 u116 116),(R Z5992 u28 28),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7736 u28 28) u40 40),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4527⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5023 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5482 u109 109),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u106 Z2279 106),(R Z6412 u28 28),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3445⟩,⟨⟨(R u65 Z428 65),(R (R Z5129 u84 84) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1495,(R Z5625 u109 109),Z1495,Z1495⟩,⟨(R u121 Z2541 121),(R Z6776 u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3722⟩,⟨⟨Z661,Z5247,Z661,Z661⟩,⟨(R u106 Z1743 106),(R (R Z5791 u107 107) u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u62 Z2790 62),(R (R Z7389 u40 40) u111 111),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4123 u84 84)⟩,⟨⟨Z882,(R (R Z5359 u90 90) u117 117),Z882,Z882⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6076,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7779 u111 111),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩,Z4651⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5060 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u87 Z1210 87),Z5514,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2313,Z6492,Z2313,Z2313⟩,Z3521⟩,⟨⟨Z519,(R (R Z5160 u84 84) u107 107),Z519,Z519⟩,⟨(R u63 Z1566 63),(R Z5655 u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u52 Z2619 52),(R Z6853 u111 111),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3763⟩,⟨⟨(R Z701 u110 110),(R Z5279 u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1770,(R Z5821 u109 109),Z1770,Z1770⟩,⟨(R u56 (R u52 Z2879 52) 56),(R Z7578 u28 28),(R u56 (R u52 Z2879 52) 56),(R u56 (R u52 Z2879 52) 56)⟩,(R Z4255 u90 90)⟩,⟨⟨(R u87 Z956 87),(R (R Z5395 u90 90) u109 109),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R Z1974 u110 110),Z6176,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4914 u84 84)⟩⟩,⟨⟨⟨Z290,(R (R Z5082 u84 84) u90 90),Z290,Z290⟩,⟨(R Z1312 u28 28),(R (R Z5562 u109 109) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u63 Z2409 63),Z6572,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3574⟩,⟨⟨(R u76 Z586 76),(R (R Z5188 u84 84) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1649,Z5687,Z1649,Z1649⟩,⟨(R u56 (R u52 Z2671 52) 56),(R Z7024 u111 111),(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,Z3833⟩,⟨⟨Z762,Z5305,Z762,Z762⟩,⟨Z1827,Z5878,Z1827,Z1827⟩,⟨(R u121 Z2956 121),(R (R Z7624 u40 40) u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4363⟩,⟨⟨Z1041,Z5426,Z1041,Z1041⟩,⟨(R u57 Z2097 57),Z6252,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3326,(R Z4950 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4991,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,Z5457,Z1105,Z1105⟩,⟨Z2210,(R Z6340 u111 111),Z2210,Z2210⟩,Z3395⟩,⟨⟨(R u1 Z392 1),(R Z5110 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u76 Z1430 76),(R Z5600 u109 109),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2501 u110 110) u111 111),(R (R Z6677 u40 40) u111 111),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3647⟩,⟨⟨Z625,(R Z5227 u109 109),Z625,Z625⟩,⟨(R u65 Z1700 65),Z5732,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2741 u61 61),(R Z7275 u111 111),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3881⟩,⟨⟨(R u65 Z840 65),(R (R Z5344 u90 90) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1870 u116 116),(R Z6020 u111 111),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z3033 57),(R (R Z7749 u28 28) u40 40),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5030 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5488,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6428,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,Z3458⟩,⟨⟨Z440,(R Z5133 u84 84),Z440,Z440⟩,⟨Z1499,(R Z5630 u109 109),Z1499,Z1499⟩,⟨Z2560,(R Z6801 u40 40),Z2560,Z2560⟩,Z3733⟩,⟨⟨Z670,Z5252,Z670,Z670⟩,⟨Z1750,(R Z5797 u107 107),Z1750,Z1750⟩,⟨(R u126 Z2818 126),(R Z7456 u40 40),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4143 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5367 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1945 u40 40),Z6104,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z7788 u40 40) u111 111),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,Z4675⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5065 u84 84) u109 109),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u57 Z1242 57),Z5519,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2320 u61 61),Z6508,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3528⟩,⟨⟨(R u76 Z574 76),(R (R Z5166 u84 84) u109 109),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u87 Z1581 87),(R Z5659 u117 117),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2632,(R (R Z6875 u40 40) u111 111),Z2632,Z2632⟩,Z3782⟩,⟨⟨(R u7 Z707 7),(R Z5285 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,(R (R Z5828 u109 109) u117 117),Z1788,Z1788⟩,⟨(R u57 Z2933 57),(R Z7589 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4291 u90 90)⟩,⟨⟨Z971,(R Z5403 u90 90),Z971,Z971⟩,⟨(R u7 Z1992 7),Z6192,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u63 (R Z3237 u61 61) 63),(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5088 u84 84),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1358,(R Z5568 u117 117),Z1358,Z1358⟩,⟨(R u63 Z2417 63),Z6588,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3593⟩,⟨⟨(R u76 Z590 76),(R Z5201 u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1655,Z5693,Z1655,Z1655⟩,⟨(R u52 Z2676 52),Z7138,(R u52 Z2676 52),(R u52 Z2676 52)⟩,Z3854⟩,⟨⟨Z774,(R Z5315 u90 90),Z774,Z774⟩,⟨(R u52 Z1834 52),Z5910,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z2960 121),Z7654,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4405 u117 117)⟩,⟨⟨(R Z1049 u23 23),Z5432,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6268,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3341,Z4955⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5000,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1118,Z5462,Z1118,Z1118⟩,⟨Z2247,Z6357,Z2247,Z2247⟩,Z3415⟩,⟨⟨(R u1 Z404 1),(R (R Z5118 u84 84) u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1459,(R Z5604 u117 117),Z1459,Z1459⟩,⟨(R Z2506 u110 110),(R Z6705 u111 111),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3663⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z5233,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1706,Z5738,Z1706,Z1706⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7314,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3885⟩,⟨⟨(R u65 Z854 65),(R (R Z5348 u90 90) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,Z6040,Z1888,Z1888⟩,⟨(R u121 Z3059 121),(R (R Z7756 u28 28) u111 111),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5037,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5495 u117 117),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u76 Z2287 76),Z6452,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3472⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z5140 u84 84) u109 109),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u126 Z1541 126),Z5636,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2585,(R Z6815 u111 111),Z2585,Z2585⟩,Z3739⟩,⟨⟨(R Z678 u30 30),(R Z5260 u109 109),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1754,(R (R Z5803 u107 107) u117 117),Z1754,Z1754⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z7512 u28 28),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,(R Z4191 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5383 u90 90) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1950 u40 40),Z6120,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u126 Z3201 126),Z7829,(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4703⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5069 u84 84) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1254 57),(R Z5528 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u62 Z2358 62),(R Z6521 u111 111),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3534⟩,⟨⟨(R u76 Z578 76),(R Z5172 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1614,(R Z5674 u107 107),Z1614,Z1614⟩,⟨(R Z2661 u116 116),Z6926,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3806⟩,⟨⟨(R u7 Z716 7),(R Z5290 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5839 u117 117),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u57 Z2940 57),(R Z7593 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4315⟩,⟨⟨(R u52 Z977 52),(R Z5410 u90 90),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1997 7),Z6212,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3315 u120 120) u127 127),(R Z4938 u90 90)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5093 u84 84) u107 107),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1369,(R Z5577 u117 117),Z1369,Z1369⟩,⟨Z2455,(R Z6612 u40 40),Z2455,Z2455⟩,Z3613⟩,⟨⟨(R u76 Z594 76),Z5208,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1659,(R Z5703 u117 117),Z1659,Z1659⟩,⟨(R u52 Z2680 52),(R (R Z7164 u40 40) u111 111),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3861⟩,⟨⟨(R Z783 u12 12),(R Z5321 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1848,Z5956,Z1848,Z1848⟩,⟨(R (R u121 Z2964 121) u122 122),Z7699,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4437 u109 109)⟩,⟨⟨Z1076,Z5437,Z1076,Z1076⟩,⟨(R u106 Z2177 106),Z6292,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3355,Z4964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4975 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1088,(R Z5445 u107 107),Z1088,Z1088⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6316,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3375⟩,⟨⟨(R u7 Z337 7),(R (R Z5098 u84 84) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1389,(R Z5590 u109 109),Z1389,Z1389⟩,⟨(R Z2477 u64 64),(R Z6644 u111 111),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3618⟩,⟨⟨Z599,Z5215,Z599,Z599⟩,⟨(R u1 Z1677 1),(R (R Z5721 u107 107) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u52 Z2686 52),Z7244,(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z3874⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R Z5332 u90 90) u109 109),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1857,Z5980,Z1857,Z1857⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7726 u40 40),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5010,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1127,(R (R Z5477 u107 107) u117 117),Z1127,Z1127⟩,⟨(R (R Z2265 u12 12) u42 42),Z6400,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,Z3428⟩,⟨⟨(R u65 Z421 65),(R (R Z5123 u84 84) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5620 u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2524 57),Z6757,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3677⟩,⟨⟨Z654,Z5241,Z654,Z654⟩,⟨(R Z1736 u42 42),(R Z5748 u117 117),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z7359 u28 28) u111 111),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R Z4107 u117 117)⟩,⟨⟨Z875,(R Z5356 u90 90),Z875,Z875⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z6060,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z7767 u28 28) u111 111),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩,(R (R Z4635 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5052 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u56 Z1200 56),Z5510,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2304,Z6472,Z2304,Z2304⟩,Z3505⟩,⟨⟨Z493,(R (R (R Z5157 u84 84) u107 107) u109 109),Z493,Z493⟩,⟨(R u63 Z1557 63),Z5645,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2611 u122 122),(R (R Z6843 u28 28) u40 40),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3758⟩,⟨⟨Z689,Z5266,Z689,Z689⟩,⟨Z1761,(R Z5817 u109 109),Z1761,Z1761⟩,⟨(R u63 Z2839 63),(R (R Z7526 u28 28) u40 40),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4227⟩,⟨⟨(R Z940 u23 23),(R (R Z5390 u90 90) u109 109),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1966,(R Z6160 u111 111),Z1966,Z1966⟩,⟨(R u63 Z3229 63),(R (R Z7847 u40 40) u111 111),(R u63 Z3229 63),(R u63 Z3229 63)⟩,(R Z4909 u84 84)⟩⟩,⟨⟨⟨Z268,(R (R (R Z5079 u84 84) u90 90) u107 107),Z268,Z268⟩,⟨(R u121 Z1280 121),(R (R Z5555 u107 107) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2402,(R (R Z6549 u28 28) u40 40),Z2402,Z2402⟩,Z3568⟩,⟨⟨(R u76 Z583 76),(R (R Z5179 u84 84) u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1637,(R Z5681 u109 109),Z1637,Z1637⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6976,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,Z3827⟩,⟨⟨(R u7 Z725 7),(R Z5299 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1820,Z5855,Z1820,Z1820⟩,⟨(R (R u57 Z2948 57) u61 61),Z7614,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4351⟩,⟨⟨(R u52 Z989 52),(R Z5423 u109 109),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6240,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3322,(R Z4945 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4984,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1101 u30 30),(R Z5450 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2198,(R Z6332 u40 40),Z2198,Z2198⟩,Z3386⟩,⟨⟨(R Z360 u40 40),(R (R Z5107 u84 84) u109 109),(R Z360 u40 40),(R Z360 u40 40)⟩,⟨Z1393,(R Z5594 u117 117),Z1393,Z1393⟩,⟨Z2497,(R Z6664 u111 111),Z2497,Z2497⟩,Z3633⟩,⟨⟨Z620,Z5220,Z620,Z620⟩,⟨(R u65 Z1694 65),(R Z5727 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,Z7258,Z2735,Z2735⟩,Z3878⟩,⟨⟨(R u1 Z823 1),(R Z5338 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1866,Z5996,Z1866,Z1866⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7738 u28 28) u111 111),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4535⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5024 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5483 u109 109),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u106 Z2280 106),Z6416,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3451⟩,⟨⟨(R u65 Z430 65),(R (R Z5130 u84 84) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1496,(R Z5626 u109 109),Z1496,Z1496⟩,⟨(R u121 Z2542 121),(R Z6788 u40 40),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3725⟩,⟨⟨Z663,(R Z5249 u107 107),Z663,Z663⟩,⟨Z1744,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1744,Z1744⟩,⟨(R u62 Z2792 62),(R Z7413 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z884,(R Z5361 u90 90),Z884,Z884⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z6080,(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R (R Z3123 u116 116) u122 122),Z7781,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩,Z4655⟩⟩,⟨⟨⟨Z164,(R Z5061 u84 84),Z164,Z164⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5515,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R Z2316 u61 61),(R Z6496 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3522⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u63 Z1569 63),Z5656,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u52 Z2620 52),(R Z6858 u40 40),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3776⟩,⟨⟨(R Z702 u110 110),(R Z5280 u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1771,(R Z5823 u109 109),Z1771,Z1771⟩,⟨(R u56 Z2882 56),Z7579,(R u56 Z2882 56),(R u56 Z2882 56)⟩,(R Z4259 u90 90)⟩,⟨⟨Z958,(R Z5397 u90 90),Z958,Z958⟩,⟨(R Z1975 u110 110),Z6180,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4915 u84 84)⟩⟩,⟨⟨⟨Z291,(R (R Z5083 u84 84) u90 90),Z291,Z291⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5564 u109 109),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u63 Z2411 63),Z6576,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3575⟩,⟨⟨(R u76 Z587 76),(R Z5193 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1652,Z5688,Z1652,Z1652⟩,⟨(R u56 (R u52 Z2672 52) 56),Z7026,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,Z3835⟩,⟨⟨Z768,(R Z5308 u117 117),Z768,Z768⟩,⟨(R u52 Z1828 52),Z5890,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z2957 121),(R Z7631 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4371⟩,⟨⟨(R Z1044 u23 23),(R Z5427 u117 117),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u57 Z2099 57),(R Z6256 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3331,Z4952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4993 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,Z5458,Z1108,Z1108⟩,⟨Z2212,Z6348,Z2212,Z2212⟩,Z3405⟩,⟨⟨(R u1 Z396 1),(R (R Z5111 u84 84) u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u76 Z1439 76),Z5601,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2502 u110 110) u111 111),(R (R Z6680 u40 40) u111 111),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3649⟩,⟨⟨Z631,Z5228,Z631,Z631⟩,⟨(R u65 Z1701 65),Z5733,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2743 u61 61),Z7277,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3882⟩,⟨⟨(R u65 Z843 65),(R Z5345 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z6028,Z1871,Z1871⟩,⟨(R u57 Z3034 57),(R Z7750 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5032 u109 109) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5490 u117 117),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z6432 u40 40),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,Z3469⟩,⟨⟨Z446,(R (R Z5134 u84 84) u117 117),Z446,Z446⟩,⟨(R u126 Z1530 126),Z5632,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u52 Z2564 52),(R Z6808 u28 28),(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3735⟩,⟨⟨(R Z675 u30 30),Z5253,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1751,(R (R Z5798 u107 107) u117 117),Z1751,Z1751⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7482 u40 40),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4163 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5369 u90 90) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1947 u40 40),Z6108,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u126 Z3195 126),(R Z7791 u111 111),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z5066 u84 84),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u57 Z1244 57),(R Z5523 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2321 u61 61),Z6512,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3530⟩,⟨⟨(R u76 Z575 76),(R (R Z5167 u84 84) u109 109),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u87 Z1584 87),Z5661,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2655,Z6920,Z2655,Z2655⟩,Z3801⟩,⟨⟨(R u7 Z710 7),(R Z5286 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1791,(R Z5830 u109 109),Z1791,Z1791⟩,⟨(R u57 Z2935 57),(R Z7590 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4295 u90 90)⟩,⟨⟨Z973,(R (R Z5404 u90 90) u117 117),Z973,Z973⟩,⟨(R u7 Z1993 7),(R Z6196 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3302 126),Z4931⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5089 u84 84),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1363 u28 28),Z5570,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u63 Z2418 63),(R Z6589 u111 111),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3594⟩,⟨⟨(R u76 Z591 76),(R Z5202 u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1656,(R Z5694 u117 117),Z1656,Z1656⟩,⟨(R u56 (R u52 Z2677 52) 56),(R Z7147 u40 40),(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,Z3858⟩,⟨⟨Z778,(R Z5316 u90 90),Z778,Z778⟩,⟨(R u52 Z1838 52),Z5918,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u121 Z2961 121),(R Z7691 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4407 u117 117)⟩,⟨⟨(R u87 Z1051 87),(R Z5434 u107 107),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6272,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3351,(R Z4958 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5004 u109 109),Z35,Z35⟩,⟨Z1119,(R (R Z5473 u107 107) u109 109),Z1119,Z1119⟩,⟨Z2248,Z6360,Z2248,Z2248⟩,Z3422⟩,⟨⟨(R u1 Z405 1),(R (R Z5119 u84 84) u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1461,Z5606,Z1461,Z1461⟩,⟨Z2507,(R Z6708 u111 111),Z2507,Z2507⟩,Z3666⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5235,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1712,(R Z5739 u117 117),Z1712,Z1712⟩,⟨(R u62 Z2777 62),(R Z7322 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3886⟩,⟨⟨(R u65 Z856 65),(R Z5350 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,Z6044,Z1893,Z1893⟩,⟨Z3071,(R (R Z7759 u28 28) u40 40),Z3071,Z3071⟩,(R Z4621 u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5040,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,Z5497,Z1182,Z1182⟩,⟨(R u76 Z2288 76),(R Z6456 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3498⟩,⟨⟨(R u106 Z473 106),(R Z5141 u84 84),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u126 Z1542 126),Z5638,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2605,(R Z6829 u28 28),Z2605,Z2605⟩,Z3741⟩,⟨⟨Z679,Z5261,Z679,Z679⟩,⟨(R u106 Z1755 106),(R Z5805 u107 107),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u56 Z2828 56),Z7514,(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z4195⟩,⟨⟨Z917,(R (R Z5384 u90 90) u107 107),Z917,Z917⟩,⟨Z1951,Z6124,Z1951,Z1951⟩,⟨(R u126 Z3203 126),(R Z7831 u111 111),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4713 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5071 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1274 121),Z5530,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 Z2362 62),(R Z6524 u111 111),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3545⟩,⟨⟨(R u76 Z579 76),(R Z5173 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5675 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2662 u116 116),(R Z6929 u111 111),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3808⟩,⟨⟨(R u7 Z719 7),Z5292,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1815 u67 67) u107 107),Z5841,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u57 Z2941 57),(R (R Z7594 u28 28) u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4319⟩,⟨⟨(R u52 Z980 52),(R (R Z5413 u90 90) u117 117),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2067,Z6220,Z2067,Z2067⟩,Z3317,(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5094 u84 84) u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1372,Z5579,Z1372,Z1372⟩,⟨Z2458,(R Z6620 u111 111),Z2458,Z2458⟩,Z3614⟩,⟨⟨(R u76 Z595 76),Z5209,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u1 Z1663 1),(R (R Z5717 u107 107) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2681 52),(R Z7217 u28 28),(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3864⟩,⟨⟨(R u76 Z796 76),(R Z5322 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1849,Z5960,Z1849,Z1849⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7700 u40 40),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4439 u109 109)⟩,⟨⟨Z1077,Z5438,Z1077,Z1077⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6296,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3357,Z4966⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28041 ok28041)
