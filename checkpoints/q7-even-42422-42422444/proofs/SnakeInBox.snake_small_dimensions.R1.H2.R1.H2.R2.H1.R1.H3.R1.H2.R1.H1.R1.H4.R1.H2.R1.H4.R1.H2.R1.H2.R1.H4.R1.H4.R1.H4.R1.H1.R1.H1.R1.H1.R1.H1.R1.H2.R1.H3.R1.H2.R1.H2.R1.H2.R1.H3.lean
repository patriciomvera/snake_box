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
private def s23003 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 864791193073483830) (lf 155653) (lf 155653)) (node (lf 88253503491431971867082756) (lf 7527172404258653405242) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899528773) (lf 972891879459455008) (lf 4899528773) (lf 4899528773)) (lf 8121147479)) (node (node (lf 1663115) (lf 126450951569419) (lf 1663115) (lf 1663115)) (node (lf 130304007577741) (lf 1035953265466703958) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 114362498351174) (lf 16040845519) (lf 16040845519)) (lf 3178773)) (node (node (lf 1220629) (lf 1008908577555300392) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 936831194992132104) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 53332690051105) (lf 3342661)) (node (node (lf 103914386186389) (lf 900822184887795764) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691421881) (lf 936831195797438484) (lf 106115691421881) (lf 106115691421881)) (lf 6912811049) (lf 85770966892555))) (node (node (node (lf 1335443) (lf 1116994971229945914) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 8265042170506912530496) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311039013001) (lf 828759099599880230) (lf 119311039013001) (lf 119311039013001)) (lf 140754200477912)) (node (node (lf 7527046286980775231620) (lf 918820090991247388) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 999876090942701580) (lf 4228243495) (lf 4228243495)) (node (lf 14497120404) (lf 936857587298123844) (lf 14497120404) (lf 14497120404)) (lf 3490077)) (node (node (lf 819742003734659206) (lf 123151745466408) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 7305649318299359805448) (lf 136352328261814) (lf 136352328261814)) (lf 1153045214564909264) (lf 3424599)) (node (node (lf 10805829787) (lf 1008918473160097844) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 828750302432985110) (lf 5033730115) (lf 5033730115)) (lf 893035) (lf 1026906483658555403))) (node (node (node (lf 13221568645) (lf 1026930675263766600) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 9150611986836148224064) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601153092) (lf 936857585284857894) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 210014103650366)) (node (node (lf 1695903) (lf 8486421093999130017820) (lf 1695903) (lf 1695903)) (node (lf 4362477613) (lf 114362766237770) (lf 4362477613) (lf 4362477613)) (lf 66526963769417) (lf 3457325)) (node (node (lf 14564139145) (lf 1116987273641361452) (lf 14564139145) (lf 14564139145)) (node (lf 12953559227) (lf 7969786148149640167432) (lf 12953559227) (lf 12953559227)) (lf 6778560549) (lf 3457387)) (node (node (lf 10625756950164884652048) (lf 7379535399074901999670) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13490495683) (lf 7969885235038023893014) (lf 13490495683) (lf 13490495683)) (lf 909419) (lf 112155286634507))) (node (node (node (lf 1122313) (lf 126453166162006) (lf 1122313) (lf 1122313)) (node (lf 11068262641749675245580) (lf 8486511190180933402696) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1062963875027648652) (lf 999900284157935664) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3260681)) (node (node (lf 14027071633) (lf 105557411659816) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 936825697433911304) (lf 3959873587) (lf 3959873587)) (lf 1818778) (lf 3440955)) (node (node (lf 12550627475) (lf 1035922479141011500) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405471) (lf 999913475613114376) (lf 106115691405471) (lf 106115691405471)) (lf 135805726941383) (lf 3219847)) (node (node (lf 11476967587) (lf 8412634131997808754742) (lf 11476967587) (lf 11476967587)) (node (lf 47834058006599) (lf 828753601639006240) (lf 47834058006599) (lf 47834058006599)) (lf 958563) (lf 1116987273641295883)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918834384642424843) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 9150485882748046737466) (lf 94569074278532) (lf 94569074278532)) (node (lf 4899528713) (lf 936839992964333604) (lf 4899528713) (lf 4899528713)) (lf 974903)) (node (node (lf 42334217805837) (lf 136347495776267) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 136347495776342) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724066449) (lf 114362766786634) (lf 114912724066449) (lf 114912724066449)) (lf 3162391)) (node (node (lf 10537312403) (lf 1026926274868150312) (lf 10537312403) (lf 10537312403)) (node (lf 105015642841239) (lf 7305604282303086018568) (lf 105015642841239) (lf 105015642841239)) (lf 12986944728738600517664) (lf 3260743)) (node (node (lf 846764701413228692) (lf 900825483422728244) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115557171361) (lf 8191102047635353419796) (lf 106115557171361) (lf 106115557171361)) (lf 8120999977) (lf 85770966990876))) (node (node (node (lf 872488965) (lf 918839882200645643) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652230) (lf 9150485886046581620800) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 972891882211803272) (lf 882806693175001126) (lf 972891882211803272) (lf 972891882211803272)) (lf 140754200232120)) (node (node (lf 1187979) (lf 7379517370382741323804) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 101165808132128) (lf 12819243183) (lf 12819243183)) (node (lf 52232775721031) (lf 972891882009591878) (lf 52232775721031) (lf 52232775721031)) (lf 3244321)) (node (node (lf 14563860629) (lf 1026943867054456872) (lf 14563860629) (lf 14563860629)) (node (lf 1414164371814629402) (lf 6272640657369000624136) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1153045214162190496) (lf 3342687)) (node (node (lf 12819095707) (lf 126450683002932) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 7305658333195195957270) (lf 13624713411) (lf 13624713411)) (lf 893029) (lf 85769020735499))) (node (node (node (lf 11074183301) (lf 109960223342664) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 918844280918343752) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12249124504285601103884) (lf 999913477626380326) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 141303889002688)) (node (node (lf 1140957193) (lf 9150593952646429409308) (lf 1140957193) (lf 1140957193)) (node (lf 106114751783085) (lf 130855843307630) (lf 106114751783085) (lf 106114751783085)) (lf 15101272265) (lf 3309873)) (node (node (lf 972878684649324680) (lf 7379535393577343860780) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953559197) (lf 972878683709308936) (lf 12953559197) (lf 12953559197)) (lf 129757741859012) (lf 3408241)) (node (node (lf 12953329821) (lf 7379562420672666271798) (lf 12953329821) (lf 12953329821)) (node (lf 15369543875) (lf 999913476552638486) (lf 15369543875) (lf 15369543875)) (lf 7449960551) (lf 125353386082344))) (node (node (node (lf 9740205152082650513412) (lf 136347495612427) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11068532859376786243596) (lf 9150611991234194735176) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989319) (lf 936857585955946544) (lf 6375989319) (lf 6375989319)) (lf 3195149)) (node (node (lf 1812111379) (lf 123151745187880) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 6493920521460625080328) (lf 12282388643) (lf 12282388643)) (lf 6510321741) (lf 3309887)) (node (node (lf 18143888236557) (lf 1026915280154820652) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309471) (lf 828743704692031500) (lf 105015911309471) (lf 105015911309471)) (lf 1108016365720846502) (lf 3441021)) (node (node (lf 12013854883) (lf 8412724203990356328502) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 7305676353091263610912) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 811059) (lf 105557411659787)))) (node (node (node (node (lf 1335429) (lf 1116992771199516683) (lf 1335429) (lf 1335429)) (node (lf 125355869642884) (lf 8412724206189379584058) (lf 125355869642884) (lf 125355869642884)) (node (lf 5973286921) (lf 1071957877390688292) (lf 5973286921) (lf 5973286921)) (lf 16712130791)) (node (node (lf 81000834017453136398098442) (lf 900805692213231644) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1433647) (lf 1117015860944126048) (lf 1433647) (lf 1433647)) (node (lf 941365585509941392) (lf 999917876880851032) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293463)) (node (node (lf 10537312389) (lf 1008916274136809512) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 6125039683181291503624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 123710025179345) (lf 3244363)) (node (node (lf 2214846491) (lf 1116998268757737524) (lf 2214846491) (lf 2214846491)) (node (lf 141300197630113) (lf 936856484565254164) (lf 141300197630113) (lf 141300197630113)) (lf 598057) (lf 819740903148535836))) (node (node (node (lf 1409392645) (lf 1035933476472012864) (lf 1409392645) (lf 1409392645)) (node (lf 2751782949) (lf 9150503900445091135552) (lf 2751782949) (lf 2751782949)) (node (lf 12175328513094792527882) (lf 972878685722574886) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2105581)) (node (node (lf 1695889) (lf 7379562406379015110684) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 114361021407280) (lf 16040452267) (lf 16040452267)) (node (lf 47834326425623) (lf 999917878491463768) (lf 47834326425623) (lf 47834326425623)) (lf 3309863)) (node (node (lf 14564139159) (lf 125351439925288) (lf 14564139159) (lf 14564139159)) (node (lf 105015911276715) (lf 7305658325498614562824) (lf 105015911276715) (lf 105015911276715)) (lf 7181492323) (lf 3490145)) (node (node (lf 14966841503) (lf 123152416636980) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 891813891356016662) (lf 15235375299) (lf 15235375299)) (lf 7315693613) (lf 94560953106443))) (node (node (node (lf 73735) (lf 1008918473160097803) (lf 73735) (lf 73735)) (node (lf 6862972516324592599178) (lf 918844282260521032) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 7305703380186586021930) (lf 112713566560397) (lf 112713566560397)) (lf 3285391)) (node (node (lf 3288473609) (lf 819749693805658152) (lf 3288473609) (lf 3288473609)) (node (lf 97318457409680) (lf 5903588682303826657288) (lf 97318457409680) (lf 97318457409680)) (lf 1777865) (lf 3473717)) (node (node (lf 85231410240267290920763402) (lf 9150449846254446313516) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244527) (lf 7305793433487435923464) (lf 35738356244527) (lf 35738356244527)) (lf 129757741613220) (lf 3252619)) (node (node (lf 15101075617) (lf 9150449851752004452406) (lf 15101075617) (lf 15101075617)) (node (lf 13490495621) (lf 7305631313796454940698) (lf 13490495621) (lf 13490495621)) (lf 16040902830) (lf 136347495235595))) (node (node (node (lf 1138699) (lf 123152416636939) (lf 1138699) (lf 1138699)) (node (lf 130304007577771) (lf 1117004865827684428) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448519) (lf 1071971072335527984) (lf 14027448519) (lf 14027448519)) (lf 3326221)) (node (node (lf 82814444134824463330082835) (lf 136347495333928) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1387172460461703204) (lf 936830095480487944) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 53332690001999) (lf 3440961)) (node (node (lf 51129505521685) (lf 900819985864507444) (lf 51129505521685) (lf 51129505521685)) (node (lf 864796144030826654) (lf 8781343810401557757964) (lf 864796144030826654) (lf 864796144030826654)) (lf 9076870067985174806694) (lf 3359103)) (node (node (lf 8338730055520019054755) (lf 9150611981338590085174) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486173379) (lf 882806692772347936) (lf 127007486173379) (lf 127007486173379)) (lf 2023603) (lf 125351036878859)))) (node (node (node (node (lf 1335431) (lf 1008908580172857402) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 9150620990736868098106) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119311039013063) (lf 972891879727890468) (lf 119311039013063) (lf 119311039013063)) (lf 2039929)) (node (node (lf 112711552966797) (lf 1116978477548240924) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 1117019159479009382) (lf 7449485359) (lf 7449485359)) (node (lf 5839151123) (lf 8781541996272953114686) (lf 5839151123) (lf 5839151123)) (lf 3375389)) (node (node (lf 10256777044239291965446) (lf 1117002666804314152) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953526455) (lf 6125057697579801018376) (lf 12953526455) (lf 12953526455)) (lf 141302345490593) (lf 3457357)) (node (node (lf 2080595991) (lf 1026930672914726964) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933327044768) (lf 8191246162823429537812) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 13355938164705535475754) (lf 918820094950866972))) (node (node (node (lf 4630683653) (lf 1116998270033264704) (lf 4630683653) (lf 4630683653)) (node (lf 26940786647049) (lf 8486511185782886891584) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893198019) (lf 936853187238281254) (lf 13893198019) (lf 13893198019)) (lf 7449862207)) (node (node (lf 1302663) (lf 8265042150715703230492) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 1071964471306338372) (lf 1450033) (lf 1450033)) (lf 1777753) (lf 3309867)) (node (node (lf 14563844233) (lf 819749693805723692) (lf 14563844233) (lf 14563844233)) (node (lf 855787295844221098) (lf 828759097586614280) (lf 855787295844221098) (lf 855787295844221098)) (lf 15504007363) (lf 3309929)) (node (node (lf 53330676293663) (lf 1117018059967332404) (lf 53330676293663) (lf 53330676293663)) (node (lf 11953940561512800755778) (lf 7305766419586253045782) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 15906480301) (lf 102263909990440))) (node (node (node (lf 1122439) (lf 1117004865827602443) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 1035937872303800392) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 8781559999676346351658) (lf 130305886822541) (lf 130305886822541)) (lf 3383707)) (node (node (lf 11879456909) (lf 1008900880973791272) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 6493884492663606050824) (lf 1466419) (lf 1466419)) (lf 16711950553) (lf 3408183)) (node (node (lf 102814874558611) (lf 8412616112101741101100) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341791) (lf 8191246156226359771144) (lf 4228341791) (lf 4228341791)) (lf 6912794663) (lf 3449251)) (node (node (lf 2617548835) (lf 8412616117599299239990) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 936859783502839834) (lf 125907840311429) (lf 125907840311429)) (lf 909421) (lf 94567060389932))) (node (node (node (lf 614411) (lf 125351439925259) (lf 614411) (lf 614411)) (node (lf 103915728511141) (lf 9150621000632472748108) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972619) (lf 972881985465417790) (lf 14966972619) (lf 14966972619)) (lf 3260687)) (node (node (lf 10403111059) (lf 1026920777309929512) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 6051207670890045292552) (lf 1499191) (lf 1499191)) (lf 15101321375) (lf 3547567)) (node (node (lf 10478164982626875817996) (lf 1035927976698888244) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 175926223028272) (lf 828753600296828940) (lf 175926223028272) (lf 175926223028272)) (lf 991335) (lf 3473791)) (node (node (lf 55528357437477) (lf 7379562422871689527354) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035941177416278150) (lf 7305793446681575456800) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 958565) (lf 136348502523956))))) (node (node (node (node (node (lf 286725) (lf 864791188308672523) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 900822185827434554) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 8191327234213792120864) (lf 40136939708425) (lf 40136939708425)) (lf 8121147447)) (node (node (lf 1155085) (lf 1117019160485757030) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 1117018059967332438) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858317001) (lf 972886383511928902) (lf 114912858317001) (lf 114912858317001)) (lf 3195157)) (node (node (lf 10182836931262867980292) (lf 1116994970222805032) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107957927) (lf 7969669054559328321544) (lf 101717107957927) (lf 101717107957927)) (lf 53332690018337) (lf 3162439)) (node (node (lf 88521223348365) (lf 1008908577555300404) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389105) (lf 828747003763834900) (lf 106115691389105) (lf 106115691389105)) (lf 991333) (lf 94567060045835))) (node (node (node (lf 1597587) (lf 1116994970222805003) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 8412616123096857378880) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7969930299079227113608) (lf 7010555472807673069606) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 140754200477880)) (node (node (lf 253969) (lf 1008892084880834588) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 114359142359060) (lf 7449600047) (lf 7449600047)) (node (lf 1605780) (lf 7969885260326791331908) (lf 1605780) (lf 1605780)) (lf 3522845)) (node (node (lf 10805764245) (lf 125351037157416) (lf 10805764245) (lf 10805764245)) (node (lf 1531963) (lf 7453223270889304653832) (lf 1531963) (lf 1531963)) (lf 1013431976446263456) (lf 3178841)) (node (node (lf 12819112095) (lf 1035940071326974004) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 7305631311597431685142) (lf 5033746499) (lf 5033746499)) (lf 7315742821) (lf 1035913685262712860))) (node (node (node (lf 10000375941) (lf 1026930675532202056) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 1035933474525855808) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249124496039062568972) (lf 7969885243834116915238) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 17249018081)) (node (node (lf 1695919) (lf 9150503880653881835548) (lf 1695919) (lf 1695919)) (node (lf 4362477609) (lf 999910175803162698) (lf 4362477609) (lf 4362477609)) (lf 1549291054346977352) (lf 3506477)) (node (node (lf 828750302433935496) (lf 7379517379178834346028) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12685107373) (lf 882806691161735176) (lf 12685107373) (lf 12685107373)) (lf 107598678076771388835266596) (lf 3506539)) (node (node (lf 10625756967207516225552) (lf 8264979114614571089974) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125907571876035) (lf 8191246163922941165590) (lf 125907571876035) (lf 125907571876035)) (lf 909415) (lf 9060401192))) (node (node (node (lf 9740061023700435124228) (lf 7114244107) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068532859376786292772) (lf 9150593976835685220424) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5302214727) (lf 1071957878195994672) (lf 5302214727) (lf 5302214727)) (lf 3293449)) (node (node (lf 14027202705) (lf 109955995041832) (lf 14027202705) (lf 14027202705)) (node (lf 3959840803) (lf 7969624018563054534664) (lf 3959840803) (lf 3959840803)) (lf 14899822746) (lf 3473723)) (node (node (lf 6862900449933387776138) (lf 1116987273641639980) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691372719) (lf 1071971069651173384) (lf 106115691372719) (lf 106115691372719)) (lf 131407143297191) (lf 3375485)) (node (node (lf 12013838499) (lf 9150503894947532996662) (lf 12013838499) (lf 12013838499)) (node (lf 56630687883331) (lf 7305658338692754096160) (lf 56630687883331) (lf 56630687883331)) (lf 958547) (lf 100064618266676)))) (node (node (node (node (lf 1106053) (lf 100064618528822) (lf 1106053) (lf 1106053)) (node (lf 125355869642914) (lf 9150503897146556252218) (lf 125355869642914) (lf 125355869642914)) (node (lf 5973286981) (lf 828759099465662500) (lf 5973286981) (lf 5973286981)) (lf 7986798679)) (node (node (lf 80999653353768227677749252) (lf 136348770959466) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486540) (lf 8486529217773582450784) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085524113) (lf 118761215950936) (lf 123709085524113) (lf 123709085524113)) (lf 3211543)) (node (node (lf 10537312389) (lf 1035933474257109032) (lf 10537312389) (lf 10537312389)) (node (lf 135802505322647) (lf 7969687068957837836296) (lf 135802505322647) (lf 135802505322647)) (lf 1585320401457348640) (lf 3342663)) (node (node (lf 846764701413228684) (lf 1026926274868150324) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115557105825) (lf 936845489448812564) (lf 106115557105825) (lf 106115557105825)) (lf 6778593321) (lf 85764591550475))) (node (node (node (lf 1409359877) (lf 105562176667712) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 8412634137495366893632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 891813892429758502) (lf 1663051) (lf 1663051)) (lf 958557)) (node (node (lf 1187975) (lf 9150404801462079504412) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 114359947665440) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 999913479773864006) (lf 52232775720983) (lf 52232775720983)) (lf 3277089)) (node (node (lf 14563942551) (lf 1035951066443415592) (lf 14563942551) (lf 14563942551)) (node (lf 1414164371814563866) (lf 6494001586253917896712) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1859683) (lf 3375457)) (node (node (lf 14966579355) (lf 7114244148) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 8191102048734865047574) (lf 15235326147) (lf 15235326147)) (lf 893005) (lf 1116978478555529244))) (node (node (node (lf 13221666949) (lf 1117002667811340360) (lf 13221666949) (lf 13221666949)) (node (lf 102816082665643) (lf 8265060189303468556360) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082885) (lf 1071971071664439334) (lf 114912724082885) (lf 114912724082885)) (lf 3162371)) (node (node (lf 2214731789) (lf 9150611967044938924060) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 1071978764957499486) (lf 106114751766673) (lf 106114751766673)) (lf 16711950553) (lf 3375413)) (node (node (lf 972878685320429704) (lf 9150422824656682041388) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12684992669) (lf 936853185225015304) (lf 12684992669) (lf 12684992669)) (lf 129757741858980) (lf 3457393)) (node (node (lf 15100813469) (lf 8265006136212335362102) (lf 15100813469) (lf 15100813469)) (node (lf 13758963909) (lf 1071971070590697494) (lf 13758963909) (lf 13758963909)) (lf 7449927759) (lf 126452897726504))) (node (node (node (lf 9740205152083120300038) (lf 136348770959446) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 97318390292645) (lf 9150620998433449492552) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 7969885249331675054128) (lf 7449731143) (lf 7449731143)) (lf 3244301)) (node (node (lf 5570207763) (lf 125351036878888) (lf 5570207763) (lf 5570207763)) (node (lf 12282388627) (lf 828743704423596040) (lf 12282388627) (lf 12282388627)) (lf 6510321693) (lf 3350935)) (node (node (lf 51129505521691) (lf 9150611975841031946284) (lf 51129505521691) (lf 51129505521691)) (node (lf 864796144299327662) (lf 936831195260567564) (lf 864796144299327662) (lf 864796144299327662)) (lf 1071983720075411622) (lf 3473789)) (node (node (lf 15235080355) (lf 8486511180285328752694) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 936842191719186464) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 679987) (lf 105562444922932)))) (node (node (node (node (lf 1597573) (lf 864793387331960843) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 8486511182484352008250) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 936853187104063524) (lf 114912455614661) (lf 114912455614661)) (lf 16712130743)) (node (node (lf 95118293082253) (lf 918820090991149084) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 1035953265735155812) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322190992) (lf 936857586895470654) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326231)) (node (node (lf 10256632915856606773254) (lf 1026930672914726952) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 7305631303900850290696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 123710025179297) (lf 3342667)) (node (node (lf 2214846487) (lf 918844280247222324) (lf 2214846487) (lf 2214846487)) (node (lf 7121298999747529801888) (lf 7969876226739257507860) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 13282196221107966115880) (lf 837755296490422283))) (node (node (node (lf 2483134469) (lf 105560230330379) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 1026926274868330560) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813212455107) (lf 999900283486847014) (lf 113813212455107) (lf 113813212455107)) (lf 2105533)) (node (node (lf 1302667) (lf 9150449837458353291292) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 999895882152001584) (lf 12819226791) (lf 12819226791)) (lf 52232641372183) (lf 3162411)) (node (node (lf 12416458901) (lf 1117018059967332392) (lf 12416458901) (lf 12416458901)) (node (lf 105015911276699) (lf 936839991085285384) (lf 105015911276699) (lf 105015911276699)) (lf 15504023779) (lf 3514795)) (node (node (lf 1318945) (lf 1117015860944044084) (lf 1318945) (lf 1318945)) (node (lf 1017924579749298371) (lf 114361558548502) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 7315497005) (lf 3489988619))) (node (node (node (lf 188423) (lf 1035940071326973963) (lf 188423) (lf 188423)) (node (lf 783720904639398026) (lf 9150503904843137646664) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323589) (lf 114361558712362) (lf 130306155323589) (lf 130306155323589)) (lf 3318163)) (node (node (lf 3288604689) (lf 864785690750451752) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 6051162634893771505672) (lf 864788446912544912) (lf 864788446912544912)) (lf 2040025) (lf 3506485)) (node (node (lf 10404098780955983101962) (lf 7527172396562072010796) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4362592315) (lf 936856483759947784) (lf 4362592315) (lf 4362592315)) (lf 1892455) (lf 3375481)) (node (node (lf 123708011454609) (lf 7527172402059630149686) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907571875973) (lf 828753601236353050) (lf 125907571875973) (lf 125907571875973)) (lf 16040706222) (lf 94561490010123))) (node (node (node (lf 106507) (lf 1117015861950873696) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 9150593979034708475980) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 8191327243009885143088) (lf 14966989007) (lf 14966989007)) (lf 3162383)) (node (node (lf 10134659219) (lf 864791188308672552) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461703188) (lf 7969660047360073564168) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 6510338135) (lf 3473729)) (node (node (lf 51129505521677) (lf 918834384642424884) (lf 51129505521677) (lf 51129505521677)) (node (lf 860289795624386718) (lf 828750301761896460) (lf 860289795624386718) (lf 860289795624386718)) (lf 843877) (lf 3383707)) (node (node (lf 1351717) (lf 1035927976967716918) (lf 1351717) (lf 1351717)) (node (lf 927851487757353094) (lf 891813892027105312) (lf 927851487757353094) (lf 927851487757353094)) (lf 1859763) (lf 126452897726516)))) (node (node (node (node (lf 1597575) (lf 1035930177937129530) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 1116994970223198266) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614601) (lf 999913477492162596) (lf 114912455614601) (lf 114912455614601)) (lf 1693419988264583256)) (node (node (lf 6346382602072256233604) (lf 7379472334386467536924) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 999873891919446024) (lf 3154468903) (lf 3154468903)) (node (lf 14564237461) (lf 972891881472720958) (lf 14564237461) (lf 14564237461)) (lf 3391773)) (node (node (lf 84023517546408279781031942) (lf 1008918473160097832) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136902151184567) (lf 6272631650169745866760) (lf 136902151184567) (lf 136902151184567)) (lf 141302345441489) (lf 3490125)) (node (node (lf 4228112407) (lf 1035937872303685684) (lf 4228112407) (lf 4228112407)) (node (lf 9445602263833815416992) (lf 972891878654148628) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 13355938164705535279146) (lf 918820090991050763))) (node (node (node (lf 9463472261) (lf 918844284206678088) (lf 9463472261) (lf 9463472261)) (node (lf 3288670245) (lf 9150593972437638709312) (lf 3288670245) (lf 3288670245)) (node (lf 927853687049044106) (lf 7969849215037097885734) (lf 927853687049044106) (lf 927853687049044106)) (lf 210014640652382)) (node (node (lf 1433735) (lf 8412616103305648078876) (lf 1433735) (lf 1433735)) (node (lf 4362477615) (lf 114362497802310) (lf 4362477615) (lf 4362477615)) (lf 53332287348809) (lf 3375405)) (node (node (lf 14564139157) (lf 864785690750517292) (lf 14564139157) (lf 14564139157)) (node (lf 855787295844221082) (lf 7010555456314998652936) (lf 855787295844221082) (lf 855787295844221082)) (lf 15504007331) (lf 3359083)) (node (node (lf 53328528777233) (lf 126450951569460) (lf 53328528777233) (lf 53328528777233)) (node (lf 11953832472922519257092) (lf 7969849206241004863510) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 130307430383788) (lf 105562176487464))) (node (node (node (lf 1237127) (lf 123154362794070) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 109958277021768) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963875027697860) (lf 891813893100847152) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3178761)) (node (node (lf 14026940557) (lf 1026915279751708712) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 828739306377019400) (lf 3691421747) (lf 3691421747)) (lf 16711885001) (lf 3424567)) (node (node (lf 10537361555) (lf 900814490588217388) (lf 10537361555) (lf 10537361555)) (node (lf 96111964126363120197550110) (lf 936859782294880264) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 61029808365639) (lf 3506553)) (node (node (lf 2885984291) (lf 8486403093894271664182) (lf 2885984291) (lf 2885984291)) (node (lf 15369543813) (lf 999913476821073946) (lf 15369543813) (lf 15369543813)) (lf 7449976881) (lf 1008900880973791243))) (node (node (node (lf 1155211) (lf 1117018060974129252) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 1117004865827848268) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 891820490707484740) (lf 16040714443) (lf 16040714443)) (lf 3293455)) (node (node (lf 12013723795) (lf 1035927976698888232) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 6124994647185017716744) (lf 30239992635415) (lf 30239992635415)) (lf 123160269275294) (lf 3178821)) (node (node (lf 10478164980977407000588) (lf 100062672109620) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028256) (lf 1071957875780075532) (lf 175926223028256) (lf 175926223028256)) (lf 843849) (lf 3506559)) (node (node (lf 55528894308389) (lf 8265006138411358617658) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035941177349128326) (lf 936857584882204704) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 958517) (lf 136347495333899))))) (node (node (node (node (node (lf 286739) (lf 900819990092513334) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 8265042167208377647162) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286983) (lf 6494001601647080685604) (lf 5973286983) (lf 5973286983)) (lf 974951)) (node (node (lf 42333143965709) (lf 1117019159478976523) (lf 42333143965709) (lf 42333143965709)) (node (lf 6936768500368374268044) (lf 126450951569494) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085573321) (lf 999907981276201030) (lf 123709085573321) (lf 123709085573321)) (lf 3227925)) (node (node (lf 1243008891726479364) (lf 900825483422728232) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135802102669479) (lf 8191029983444245594120) (lf 135802102669479) (lf 135802102669479)) (lf 53332555800609) (lf 3211591)) (node (node (lf 103914654638221) (lf 102261695397940) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197744825) (lf 828750302298767380) (lf 141300197744825) (lf 141300197744825)) (lf 827465) (lf 102263641554955))) (node (node (node (lf 1597603) (lf 1116994971498381370) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 8486403099391829803072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 972888033719779464) (lf 936845490656772134) (lf 972888033719779464) (lf 972888033719779464)) (lf 1153058410315055288)) (node (node (lf 647215) (lf 85769020932124) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 114359276576790) (lf 11879702699) (lf 11879702699)) (node (lf 14497120404) (lf 972891881875374148) (lf 14497120404) (lf 14497120404)) (lf 3178785)) (node (node (lf 10134659209) (lf 126450683002920) (lf 10134659209) (lf 10134659209)) (node (lf 34638576050203) (lf 936838891573641224) (lf 34638576050203) (lf 34638576050203)) (lf 1153045214564909216) (lf 3277145)) (node (node (lf 14966595743) (lf 112157300195380) (lf 14966595743) (lf 14966595743)) (node (lf 6644359235) (lf 936838892513165334) (lf 6644359235) (lf 6644359235)) (lf 7315742797) (lf 1035913683047514123))) (node (node (node (lf 11074117765) (lf 1035937874518523976) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 9150620994035402981440) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124504285601153036) (lf 8191246172719034187814) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 17249018049)) (node (node (lf 7600842271574581133446) (lf 1035913683047989276) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362477585) (lf 118761215402072) (lf 4362477585) (lf 4362477585)) (lf 1549304248486510664) (lf 3522861)) (node (node (lf 972865490509791368) (lf 8412535047308448284716) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12685107357) (lf 891813890416492552) (lf 12685107357) (lf 12685107357)) (lf 125909316706469) (lf 3539307)) (node (node (lf 106113677910173) (lf 8486340043499488362550) (lf 106113677910173) (lf 106113677910173)) (node (lf 13758931139) (lf 936859783234404374) (lf 13758931139) (lf 13758931139)) (lf 909391) (lf 123154362794024))) (node (node (node (lf 9740205138888510980100) (lf 136347495612423) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11068532859376786292748) (lf 8486529204579442917448) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6375989323) (lf 7305766433879904206896) (lf 6375989323) (lf 6375989323)) (lf 3326217)) (node (node (lf 1204243) (lf 112155286732840) (lf 1204243) (lf 1204243)) (node (lf 3959840787) (lf 5534689829625983565832) (lf 3959840787) (lf 3959840787)) (lf 1654938) (lf 3522875)) (node (node (lf 1286173) (lf 8412724198492798189612) (lf 1286173) (lf 1286173)) (node (lf 106115691372703) (lf 8191327221019652587528) (lf 106115691372703) (lf 106115691372703)) (lf 135805189808295) (lf 3391869)) (node (node (lf 15235063971) (lf 1035927976699150390) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 936839992695898144) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 974947) (lf 100059182432267)))) (node (node (node (node (lf 1138821) (lf 100064618692662) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 1035930175722405946) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 936845490522554404) (lf 48933166948361) (lf 48933166948361)) (lf 7986798647)) (node (node (lf 81000833945388945089052676) (lf 85765396955164) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 9150612004428334268512) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229322191048) (lf 122059750834270) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3227927)) (node (node (lf 1286293) (lf 1116998268757737512) (lf 1286293) (lf 1286293)) (node (lf 7010591510958326464662) (lf 8191047997842755108872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1585320401457315872) (lf 3162443)) (node (node (lf 846763051944411276) (lf 1035933474257109044) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288670369) (lf 891813891221798932) (lf 106115288670369) (lf 106115288670369)) (lf 991305) (lf 774704900767711243))) (node (node (node (lf 2483101701) (lf 1008911876090232843) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 8486421113790339317824) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175202411205714526218) (lf 909828290939273254) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 893021)) (node (node (lf 1302673) (lf 7379535384781250838556) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 999887086058979360) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 8191327255104513048646) (lf 48934106488855) (lf 48934106488855)) (lf 3195173)) (node (node (lf 12416376969) (lf 1117015860944044072) (lf 12416376969) (lf 12416376969)) (node (lf 1414162721943142426) (lf 828753600028393480) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 6913040483) (lf 3408225)) (node (node (lf 12819095703) (lf 136347495612468) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 936845489583030294) (lf 13624729795) (lf 13624729795)) (lf 892973) (lf 1116978477548142603))) (node (node (node (lf 13221798021) (lf 1117002668079775816) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 8412634141893413404744) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082829) (lf 8191327237512327004198) (lf 114912724082829) (lf 114912724082829)) (lf 3195139)) (node (node (lf 3288473613) (lf 9150620974244193681436) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 5534653800828964536328) (lf 864788446912544912) (lf 864788446912544912)) (lf 1843417) (lf 3391797)) (node (node (lf 972878685320413320) (lf 7379562415175108132908) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1564735) (lf 8191210127429340741640) (lf 1564735) (lf 1564735)) (lf 125909249589412) (lf 3482023)) (node (node (lf 106113677893777) (lf 8486367065097252634678) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840344261) (lf 8191327228716233981974) (lf 125907840344261) (lf 125907840344261)) (lf 7449927727) (lf 126450682626059))) (node (node (node (lf 13490004101) (lf 1035951068658057312) (lf 13490004101) (lf 13490004101)) (node (lf 103915728511147) (lf 1117002666804592712) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449862223) (lf 8191246178216592326704) (lf 7449862223) (lf 7449862223)) (lf 3260685)) (node (node (lf 1812127763) (lf 126450682724392) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 7231790284410349322248) (lf 12550824099) (lf 12550824099)) (lf 6241755165) (lf 3375425)) (node (node (lf 15944730714125) (lf 9150620983040286703660) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299327646) (lf 828747003226963980) (lf 864796144299327646) (lf 864796144299327646)) (lf 1108012517094375590) (lf 3506557)) (node (node (lf 12013887651) (lf 9150593966940080570422) (lf 12013887651) (lf 12013887651)) (node (lf 127007083520195) (lf 7305703374689027883040) (lf 127007083520195) (lf 127007083520195)) (lf 13651122103079349665842) (lf 109960223064116)))) (node (node (node (node (lf 1138823) (lf 900822189115768890) (lf 1138823) (lf 1138823)) (node (lf 56628540153895) (lf 9150593969139103825978) (lf 56628540153895) (lf 56628540153895)) (node (lf 119310502125765) (lf 936857585150640164) (lf 119310502125765) (lf 119310502125765)) (lf 16577781943)) (node (node (lf 112711552868493) (lf 1008892084880736284) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 9150621013826612281444) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322158224) (lf 7969885257028256448574) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3162395)) (node (node (lf 10256777031044682629126) (lf 1035937872303685672) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651826838) (lf 936836692550352904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 141302345490641) (lf 3375437)) (node (node (lf 4228128799) (lf 109956934729780) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595545760) (lf 936857584076898324) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 61030076604459) (lf 864776894657298443))) (node (node (node (lf 4630618117) (lf 1116998269764829248) (lf 4630618117) (lf 4630618117)) (node (lf 3288670247) (lf 1035933474257289280) (lf 3288670247) (lf 3288670247)) (node (lf 13893214411) (lf 1071957877524906022) (lf 13893214411) (lf 13893214411)) (lf 1941693)) (node (node (lf 1433739) (lf 7527172387765978988572) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 13960151157) (lf 16040452263) (lf 16040452263)) (lf 103367511432038939215151126) (lf 3195179)) (node (node (lf 14563942549) (lf 1117019159478976552) (lf 14563942549) (lf 14563942549)) (node (lf 105015911211163) (lf 7969741112153366380552) (lf 105015911211163) (lf 105015911211163)) (lf 15369789635) (lf 3539297)) (node (node (lf 35736342749213) (lf 1035953265466703924) (lf 35736342749213) (lf 35736342749213)) (node (lf 1613893) (lf 972878684648833046) (lf 1613893) (lf 1613893)) (lf 15906676941) (lf 100064618266664))) (node (node (node (lf 319495) (lf 112157300195339) (lf 319495) (lf 319495)) (node (lf 837765199746654346) (lf 1008916274136924232) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912724033677) (lf 936857585553293354) (lf 114912724033677) (lf 114912724033677)) (lf 3449251)) (node (node (lf 9731940489) (lf 900814488306286632) (lf 9731940489) (lf 9731940489)) (node (lf 105564995960976) (lf 6124949611188743929864) (lf 105564995960976) (lf 105564995960976)) (lf 136904298930377) (lf 3522869)) (node (node (lf 102815008792731) (lf 900814489246040108) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362592311) (lf 936857583271591944) (lf 4362592311) (lf 4362592311)) (lf 7449927751) (lf 3408249)) (node (node (lf 8265006124671624773776) (lf 900819986804178998) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15369609413) (lf 936857584479551514) (lf 15369609413) (lf 15369609413)) (lf 131407076245678) (lf 819749693805658123))) (node (node (node (lf 221195) (lf 1117015860944044043) (lf 221195) (lf 221195)) (node (lf 103915460059277) (lf 9150611993433217990732) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040730831) (lf 891817192172601406) (lf 16040730831) (lf 16040730831)) (lf 3211535)) (node (node (lf 10403094675) (lf 900819985864507432) (lf 10403094675) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 8191020976244990836744) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 12913153249393488019486) (lf 3506497)) (node (node (lf 51129237020685) (lf 100061329932340) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 7305631306099873546252) (lf 1581121) (lf 1581121)) (lf 8121016421) (lf 3408255)) (node (node (lf 55528894275619) (lf 9150620988537844842550) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486430125394151096454) (lf 1071957877122252832) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16510632114) (lf 126450682724363)))) (node (node (node (node (lf 1335435) (lf 1035930175722176523) (lf 1335435) (lf 1335435)) (node (lf 127005338427555) (lf 7527172407557188288576) (lf 127005338427555) (lf 127005338427555)) (node (lf 119311039013061) (lf 828755801064947750) (lf 119311039013061) (lf 119311039013061)) (lf 141303956299961)) (node (node (lf 7526974222789667537028) (lf 9150359765465805717532) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 792710508083281932) (lf 4228243499) (lf 4228243499)) (node (lf 1769668) (lf 1071971073275052094) (lf 1769668) (lf 1769668)) (lf 3440925)) (node (node (lf 12282159251) (lf 1026932871938015272) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 6493992579054663139336) (lf 16711622839) (lf 16711622839)) (lf 123709622460577) (lf 3359063)) (node (node (lf 6375596055) (lf 109958276907060) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 1071971070456479764) (lf 1597507) (lf 1597507)) (lf 13355929156955920744490) (lf 85770967367708))) (node (node (node (lf 10000343173) (lf 109960223178824) (lf 10000343173) (lf 10000343173)) (node (lf 2751766537) (lf 8486529200181396406336) (lf 2751766537) (lf 2751766537)) (node (lf 1679437) (lf 8191210143922015158310) (lf 1679437) (lf 1679437)) (lf 210014640652350)) (node (node (lf 1695879) (lf 900805694495195164) (lf 1695879) (lf 1695879)) (node (lf 35737416605737) (lf 999907976779907142) (lf 35737416605737) (lf 35737416605737)) (lf 66526963769431) (lf 3391789)) (node (node (lf 14563942537) (lf 900814488306352172) (lf 14563942537) (lf 14563942537)) (node (lf 855787295844155546) (lf 7305703361494888349704) (lf 855787295844155546) (lf 855787295844155546)) (lf 1876069) (lf 3391851)) (node (node (lf 53330676293661) (lf 1117019159478976564) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926681079912863791333380) (lf 8191210135125922136086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1957999) (lf 105557411561483))) (node (node (node (lf 1368199) (lf 125353386082390) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 1117002666804428872) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062963875027697804) (lf 114361558761520) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3211529)) (node (node (lf 11879456905) (lf 1116987273641295912) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 7305541231908302716936) (lf 3959857203) (lf 3959857203)) (lf 14966939803) (lf 3359035)) (node (node (lf 12550643867) (lf 9150485875051465343020) (lf 12550643867) (lf 12550643867)) (node (lf 106115691405495) (lf 7969903241739952013320) (lf 106115691405495) (lf 106115691405495)) (lf 61029808136231) (lf 3539321)) (node (node (lf 2886000675) (lf 900819988146356278) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 7305649331493499338784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 909361) (lf 1035922481355735084))) (node (node (node (lf 1269899) (lf 1117018059967332363) (lf 1269899) (lf 1269899)) (node (lf 130304007577765) (lf 1035951066443415638) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972615) (lf 114362364133444) (lf 14966972615) (lf 14966972615)) (lf 3326223)) (node (node (lf 12013756563) (lf 1116992771199516712) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 828744803935240200) (lf 34638307581975) (lf 34638307581975)) (lf 1843297) (lf 3195205)) (node (node (lf 88521223397525) (lf 1116992771199516724) (lf 88521223397525) (lf 88521223397525)) (node (lf 1441187619047604256) (lf 936857583540027404) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 843817) (lf 3539327)) (node (node (lf 55528894341157) (lf 8486367067296275890234) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 7969885240535582031904) (lf 1646665) (lf 1646665)) (lf 2023543) (lf 136348770959412))))) (node (node (node (node (node (lf 548883) (lf 900819990360948790) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 8412616119798322495546) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964745) (lf 828753601907441700) (lf 48933166964745) (lf 48933166964745)) (lf 974935)) (node (node (lf 42333143932933) (lf 1117019160754192486) (lf 42333143932933) (lf 42333143932933)) (node (lf 8707709976289488486564) (lf 1117019159478976598) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085556937) (lf 1071965575314260038) (lf 123709085556937) (lf 123709085556937)) (lf 3277077)) (node (node (lf 1220755) (lf 105558888153128) (lf 1220755) (lf 1220755)) (node (lf 105015642841255) (lf 5903651732698609958920) (lf 105015642841255) (lf 105015642841255)) (lf 1585320401457348696) (lf 3227975)) (node (node (lf 720662262378037388) (lf 1116994970222805044) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115557171377) (lf 828753600833699860) (lf 106115557171377) (lf 106115557171377)) (lf 827433) (lf 9060401163))) (node (node (node (lf 7158066364012550996100) (lf 900825487650652224) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 900825485704495168) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 972891882211819656) (lf 855785095410728998) (lf 972891882211819656) (lf 972891882211819656)) (lf 136905708208312)) (node (node (lf 81605370723245044590002182) (lf 1116978477548339228) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 114359545012250) (lf 11879702695) (lf 11879702695)) (node (lf 48934106587207) (lf 936859786455629894) (lf 48934106587207) (lf 48934106587207)) (lf 3211553)) (node (node (lf 12416376981) (lf 136347495612456) (lf 12416376981) (lf 12416376981)) (node (lf 1414164371814629418) (lf 7969732104954111623176) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1153045214564843680) (lf 3318163)) (node (node (lf 10671579287) (lf 1117004865827602484) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 828753600967917590) (lf 13356277955) (lf 13356277955)) (lf 7315742765) (lf 85770967531548))) (node (node (node (lf 13221601413) (lf 1035937872303685643) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 1116998268758081600) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939107644646129676) (lf 972891879862108198) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 17248821441)) (node (node (lf 1187857) (lf 1116978477548617756) (lf 1187857) (lf 1187857)) (node (lf 91880723694654925561987088) (lf 122059750285406) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1549304248956297288) (lf 3178801)) (node (node (lf 972878685320429716) (lf 9150404810258172526636) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953559213) (lf 114361558433800) (lf 12953559213) (lf 12953559213)) (lf 130307497435301) (lf 3285391)) (node (node (lf 10805813393) (lf 9150422830154240180278) (lf 10805813393) (lf 10805813393)) (node (lf 125907840311491) (lf 972891878788366358) (lf 125907840311491) (lf 125907840311491)) (lf 909359) (lf 123151745089547))) (node (node (node (lf 79791760605864921497911300) (lf 136348502523990) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532857727317475340) (lf 1026930673317609544) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731147) (lf 936853187909369904) (lf 7449731147) (lf 7449731147)) (lf 3178765)) (node (node (lf 1543675923) (lf 5771788328) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 5903624711100845686792) (lf 12550856883) (lf 12550856883)) (lf 14899822746) (lf 3244351)) (node (node (lf 18143888236565) (lf 9150593961442522431532) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911309487) (lf 8781650052977196253192) (lf 105015911309487) (lf 105015911309487)) (lf 1108016365720846534) (lf 3416479)) (node (node (lf 11476983971) (lf 1116992771199778870) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 8191102054232423186464) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 974899) (lf 105562176487476)))) (node (node (node (node (lf 1204357) (lf 1116992772206690358) (lf 1204357) (lf 1204357)) (node (lf 125355399856260) (lf 1116994970223034426) (lf 125355399856260) (lf 125355399856260)) (node (lf 4899512329) (lf 114361558663204) (lf 4899512329) (lf 4899512329)) (lf 7986667575)) (node (node (lf 81000834017446539126980612) (lf 819740897712603164) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 9150621011627589025888) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8265082710607389065360) (lf 130855843856494) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3277079)) (node (node (lf 1220741) (lf 109956934729768) (lf 1220741) (lf 1220741)) (node (lf 9076653869361651925158) (lf 6051252706886319079432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1585320401323098144) (lf 3195211)) (node (node (lf 846764701413179532) (lf 105560230330420) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 141300197695665) (lf 1071957876316946452) (lf 141300197695665) (lf 141300197695665)) (lf 991273) (lf 85770967089180))) (node (node (node (lf 4630585349) (lf 1026926277217255488) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 918839884214009920) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 114361558679590) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 208914994790492)) (node (node (lf 1433745) (lf 9150422815860589019164) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 114360350318630) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470487) (lf 8781623065464292442182) (lf 52232641470487) (lf 52232641470487)) (lf 3162407)) (node (node (lf 14563860617) (lf 1035953265466703912) (lf 14563860617) (lf 14563860617)) (node (lf 103916399583387) (lf 7010510420318724866056) (lf 103916399583387) (lf 103916399583387)) (lf 7181475939) (lf 3440993)) (node (node (lf 14966579351) (lf 1026943867054456884) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 855785094336987158) (lf 15235342531) (lf 15235342531)) (lf 7315693645) (lf 94567060045864))) (node (node (node (lf 1105927) (lf 112159246434380) (lf 1105927) (lf 1105927)) (node (lf 102816082649251) (lf 8486421118188385828936) (lf 102816082649251) (lf 102816082649251)) (node (lf 130305886871749) (lf 8781623047872106397734) (lf 130305886871749) (lf 130305886871749)) (lf 3227907)) (node (node (lf 2214731785) (lf 1116978477548781596) (lf 2214731785) (lf 2214731785)) (node (lf 105564995961004) (lf 5682227753418909384712) (lf 105564995961004) (lf 105564995961004)) (lf 16711885001) (lf 3424565)) (node (node (lf 1269787) (lf 8412580083304722071596) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 8781505937789120135176) (lf 35738356244535) (lf 35738356244535)) (lf 1062975421309026468) (lf 3359091)) (node (node (lf 123708011454621) (lf 864791191127326774) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369576645) (lf 828750302701420570) (lf 15369576645) (lf 15369576645)) (lf 16040902862) (lf 136348502523944))) (node (node (node (lf 900799099506311300) (lf 1035951066443415563) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292621) (lf 1035940071327055948) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 972891880533196848) (lf 14027448523) (lf 14027448523)) (lf 3293453)) (node (node (lf 3422740499) (lf 7113965608) (lf 3422740499) (lf 3422740499)) (node (lf 12550824083) (lf 7305577260705321746440) (lf 12550824083) (lf 12550824083)) (lf 1826911) (lf 3408193)) (node (node (lf 18143888187405) (lf 1116987273641803820) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144299262110) (lf 7305604284502109274124) (lf 864796144299262110) (lf 864796144299262110)) (lf 1108016365720617126) (lf 3539325)) (node (node (lf 15235113123) (lf 8486529194683838267446) (lf 15235113123) (lf 15235113123)) (node (lf 127007486189767) (lf 936845490254118944) (lf 127007486189767) (lf 127007486189767)) (lf 2023651) (lf 9060401204)))) (node (node (node (node (lf 1204359) (lf 102263641784378) (lf 1204359) (lf 1204359)) (node (lf 30239724199971) (lf 9150611983537613340730) (lf 30239724199971) (lf 30239724199971)) (node (lf 110514274869385) (lf 7969885242734605287460) (lf 110514274869385) (lf 110514274869385)) (lf 136356019617974)) (node (node (lf 112711552835717) (lf 1026906483658653724) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 1117018059967381604) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229187940496) (lf 8191246185913173721150) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3277083)) (node (node (lf 10256777044238822162438) (lf 109958276907048) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653868811560468630) (lf 7969714090555602108424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123710025113761) (lf 3391821)) (node (node (lf 6375612447) (lf 1008916274136809524) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595480224) (lf 7969885233938512265236) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 13355938164705535475786) (lf 900805696441352220))) (node (node (node (lf 2483200005) (lf 1116998268757737483) (lf 2483200005) (lf 2483200005)) (node (lf 2751782921) (lf 1116998268757917760) (lf 2751782921) (lf 2751782921)) (node (lf 13758980291) (lf 7305766428382346068006) (lf 13758980291) (lf 13758980291)) (lf 17181802684)) (node (node (lf 1695883) (lf 900805693153017884) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 114361960931390) (lf 16040583343) (lf 16040583343)) (lf 103367511432038389123694614) (lf 3244331)) (node (node (lf 12416360585) (lf 136347495776296) (lf 12416360585) (lf 12416360585)) (node (lf 102816351084699) (lf 8191102041038283653128) (lf 102816351084699) (lf 102816351084699)) (lf 15369789603) (lf 3424613)) (node (node (lf 53328528793629) (lf 125351439925300) (lf 53328528793629) (lf 53328528793629)) (node (lf 55530505183301) (lf 999900282413105174) (lf 55530505183301) (lf 55530505183301)) (lf 15906676909) (lf 100059182333963))) (node (node (node (lf 581639) (lf 1117004866834595916) (lf 581639) (lf 581639)) (node (lf 837765199679471754) (lf 1026930672914841672) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130306155323533) (lf 7969885246033140170794) (lf 130306155323533) (lf 130306155323533)) (lf 3482023)) (node (node (lf 10805715085) (lf 918828887084204072) (lf 10805715085) (lf 10805715085)) (node (lf 105564995944592) (lf 6272523563778688778248) (lf 105564995944592) (lf 105564995944592)) (lf 15101272265) (lf 3359031)) (node (node (lf 10671595675) (lf 8265042159511796252716) (lf 10671595675) (lf 10671595675)) (node (lf 4228341815) (lf 7969885227341442498568) (lf 4228341815) (lf 4228341815)) (lf 7449927719) (lf 3424633)) (node (node (lf 1335331) (lf 8265042165009354391606) (lf 1335331) (lf 1335331)) (node (lf 13758931077) (lf 8191246166121964421146) (lf 13758931077) (lf 13758931077)) (lf 131407076245678) (lf 864785690750451723))) (node (node (node (lf 352267) (lf 1035953265466703883) (lf 352267) (lf 352267)) (node (lf 130303739125901) (lf 1035940071595622476) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893198023) (lf 114361961480254) (lf 13893198023) (lf 13893198023)) (lf 3244303)) (node (node (lf 12013707411) (lf 1008906378532012072) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461588500) (lf 5903633718300100444168) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 15101321423) (lf 3522881)) (node (node (lf 10478164982626875818004) (lf 1026920777309929524) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 35738356162593) (lf 6272640659568023879692) (lf 35738356162593) (lf 35738356162593)) (lf 6913040457) (lf 3441023)) (node (node (lf 29140078370853) (lf 1116992771199942710) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035937878814244998) (lf 7305766425083811184672) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 991349) (lf 7113965579)))) (node (node (node (node (lf 1597579) (lf 102261695397899) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 900825484362317888) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455598217) (lf 936842192121839654) (lf 114912455598217) (lf 114912455598217)) (lf 141303956054201)) (node (node (lf 7527046280383705464964) (lf 900805692213329948) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 114358605488140) (lf 7449468971) (lf 7449468971)) (node (lf 1769620) (lf 8191327250706466537534) (lf 1769620) (lf 1769620)) (lf 3473693)) (node (node (lf 12282224791) (lf 1117004865827602472) (lf 12282224791) (lf 12282224791)) (node (lf 16711688377) (lf 828752500516749320) (lf 16711688377) (lf 16711688377)) (lf 141302345375905) (lf 3408215)) (node (node (lf 6375858207) (lf 1117002666804314164) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 936833394954944534) (lf 4765294659) (lf 4765294659)) (lf 1941613) (lf 1008892084880637963))) (node (node (node (lf 11074084997) (lf 109960491614280) (lf 11074084997) (lf 11074084997)) (node (lf 3288670217) (lf 1026926275271098432) (lf 3288670217) (lf 3288670217)) (node (lf 42336231399437) (lf 8781505954281794551846) (lf 42336231399437) (lf 42336231399437)) (lf 210014640521278)) (node (node (lf 1433759) (lf 9150485866255372320796) (lf 1433759) (lf 1433759)) (node (lf 3288703017) (lf 1071965570817966150) (lf 3288703017) (lf 3288703017)) (lf 66526426882121) (lf 3440941)) (node (node (lf 14564139169) (lf 1008900880973856812) (lf 14564139169) (lf 14564139169)) (node (lf 846779546229620890) (lf 936845488643506184) (lf 846779546229620890) (lf 846779546229620890)) (lf 7315693605) (lf 3441003)) (node (node (lf 10625612834976808796176) (lf 136347495776308) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11953940559313576148996) (lf 936857584211116054) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7449960551) (lf 109960223064104))) (node (node (node (lf 1630343) (lf 126452897726550) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 8412724213885960978504) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062962225558880396) (lf 972878686393663536) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3227913)) (node (node (lf 14026940553) (lf 100059182432296) (lf 14026940553) (lf 14026940553)) (node (lf 3557187603) (lf 7453115184498247565320) (lf 3557187603) (lf 3557187603)) (lf 1818826) (lf 3391803)) (node (node (lf 12550660251) (lf 9150503889449974857772) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405487) (lf 972891877848842248) (lf 106115691405487) (lf 106115691405487)) (lf 127008828350631) (lf 3187075)) (node (node (lf 11208532131) (lf 9150485880549023481910) (lf 11208532131) (lf 11208532131)) (node (lf 47833655337027) (lf 936838893184253984) (lf 47833655337027) (lf 47833655337027)) (lf 202317522370608) (lf 1035922479140667403))) (node (node (node (lf 1400971) (lf 1117018061242564708) (lf 1400971) (lf 1400971)) (node (lf 103915728511117) (lf 1117015860944044118) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 972885284000301124) (lf 16040714439) (lf 16040714439)) (lf 3424531)) (node (node (lf 801725406134829203) (lf 900822184887795752) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11437512784544503578662) (lf 7305586267904576503816) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 53332690051161) (lf 3227973)) (node (node (lf 88521223397517) (lf 864793387331960884) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926222913568) (lf 999913475881549836) (lf 175926222913568) (lf 175926222913568)) (lf 8121016361) (lf 85771235328007)) (node (node (lf 55528894275589) (lf 9150449853951027707962) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166964805) (lf 8191246169420499304480) (lf 48933166964805) (lf 48933166964805)) (lf 991351) (lf 837769590141796363))))))
set_option maxRecDepth 524288 in
private def p23003 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bda372c6f90dc91b5637c86d48d8b1be436246a38df21a8a398c7330e611c6e399871a8d431ccc35047398e9a1d0238cc74d0e3117b63b985ec8e531dcc39d46eb8dd61ca2380c6eb0e011c9e39387388e4b1d1c39246ab8e8e1aaa37ec7610df91ab63b086ac8c5f1dbc31747658eda18ba3a7c7650c5d19fe3b5862e8c9f1da431745ed8e9e17b2078c67f01e1002632780088c97192c0044d4981da014c6a44ddb8322376a6bfc05d1afd35c62fd8d709bc318446934d0380fe340a682c07f1a09333e02f8cce999b037c6664cd981c23362050c07b0141027e03d809e84470174111443b810210ea113c05d044d089602e822484530174114425780fe095a128c07f04a1094e03f825284ab01fc12a412180b6048204ec07b0139026e03d809a80df0164037416380fa058a1fbc05f07ed0fe602f83f899cf0eb4673422b80ba08aa341c65d0ec21a0c0824ddf8b6a18da6eec5350765376e03a80e902ce05426ecc4550921375e36886c18e9a1b026b1c0d11ac5375622b851e9ba716e41434dd1852e034c1bb82c69b9f191c1a38cbe9b9b02bc2ea4dcb8b72116a1fdc05f07f51b9e34686e69b93144c374c1a509f50e6639386e887270e6431983928e271bac38946958ebe1a526e3c073019a097c019808a9b8b039c0894dc3851a370606c82d49b7f01f40d58db69b7b03d4013456388fe158a6ddc059007e01ba33cc47d0ae1029e33c80a6825b04b418b4db989ae14a26dbc0e31b6b11cc0624d599ab2023a343c7470d0d36ce1bb81be9b631c0c32d4daf89ae14826d6c43d092136ae382870f8ec21c3a364c0a70d9204522b1c2b50ac536a615a85d28e7b1cf43b38da78eea18ea6d2c2fd0d61368e05882d49b43197c35b4d9f88f6174a6cec2b10ba5366e28e84948cfb19f40534d99815a02fc16846738ce6029a108c2110435365e20c84949b2b0144117802d00c5354606080bf0ba5175e0678233052a1ac22b1c5630bad34fe028802f081e0192358c0511aa21c9c3588219000a000c69f4d5180a2198c3488d509a8b0964166464d8012029c6a2864c8d731c9c35c46ff8ea21bfa385c6eb0e1535666ac80a69b27078410446758cea029a6b4c0491ad1364632f866a9b1f0aa41b74d85817e3612122c0770489363615e837e9b170d4c1bc4d89879e15226c3c7750dbf1d9c36f46a980a2033c0c981bf02261a343544d85815a0b521f9c05f08e20e9c1f94d5f80f6036413d8d5e9b0707442944d818eae1bc26bfc2a7044535f631787550ece1d926bdc3d50a9d35e6266849e892f125c2844d7785860de23abc7590ead19ee33d80a69aeb17ec16e82f29ae7181c279863e9ae30b74178437383520dca6b7c2e106ae0ca2691c4750ba51dc63b987711a4535b623a80c49ad70adc2e94d6983be08226b2c5fb05ba359235ac247014e351435a46b38ebe1aca6b3c6a90cbf1d4432f4d6380aa08cc6b14d6585e2344419446dd8ee61b726b1c02b00c519a63b08668998b17b43178cc50e9d3586694863e8cb319643b8863e9abf011404d4d5d839e0e6a6aac0551aa9356e0c88169014e02346acc6730ebe199a33bc677014d355e05383e70cee1c1e3a887069aab077410d4d5381da19426a8c0630002044a6a7c0811a9b11bc0624d4b8d92029a328c651014d1a363a8868c8d931a343a886768ca3194433c46538ca61b22344c75f0d1134ee029802d019e34c60318697814e34c432d468f8e8e1a5a328c6510d1e044a357cd3b0d5d35260cc81129a8f1d7c35747038ebe1c0a6a2c7610ce9350e35281c09a83029c69886a49a7f044c0318d3d8d1234ee3af865a9a731d843414d378ca61ac269ac7751a671d9c39e42118d62029c329867a8417082c00882108d8f0b1c05386c71a631d7c339474b863a188a32bc6570e9534be02f83a707ed34b60098025041133460208cd09a5718f4694c7710cb21d8e3b1862e86db0f3c24e436b86da02fc1b54d119a221b720f5c1e903d617d2693c4cf0c41349608081449a4717fc31f46cd8ece1b32690c3cb09393456317850b1a2a1d9268fc6130c8a0c6c3124d1d83c6009a68dc6090c7d346637686d78ee61b5a68bc0c309f534563b3872c8d9f071c08681888cab1b3c1bd86550de1344e3b88d118ee61b2a687c2f319d318bc67486ce8c3717dc30d4d0d839e14a238ec7730e39342e19d833d05da094a684c69d1a0f1d643674d05855e0942681c2ad04a534062da83d508b533fe2f78cfd8996190c31044978eae1d64397448d891a02c424b4cfb8c120d5417f4cf799ee2d7a67cc6430c5133de2028b5499eb0d0c19f4cf3868e18da678c05f07e533be3a3868e99db02dc05e802699d718bc39b8ce98eb21da20f1c1e303ca17d2673c05f08ee0fca672c05f0c4218441fd4ce389020312670c6450c51337e308862699bb02ac05c81d499b713543144cd98a2e335e239849499ab0aac2ea451f8a3e18da669c5150c6d0fd6238805f08260e9c1fa4ccd88e23332668c05901be107c0374ccf88e2106c1f94ccd88361252665c62f06f21d943b386ee99930d2c31b4cc7869218da662c7730ec5330e1318cc18c5e1b043a6876a997f16e431b4485890a122c0624cbd8ea632ee3b987709973190c18e84d90c4932de2fb86030c3508ae0f382ad045532d62d584e9088132ce16085ad04c5) (q (ReplayFast.packedGroup 6 0x3b7e040807d09c90076006801d04113b763bd87310a153b6e2778d1a9db31ce43714ed78e72166276ac28b016a02a416a4ed3801a00741074ed18cfe3b3e32b85de9d9b125422e4ecb85ba343a764c2ad03ce0892763c047013d07be2d382430ec61b7419341ed83da07bc2fa4ec580ee0a4c33d4ec383be0892760c4fb1d7f02b42494dab9b5610c275ec0e309253aee03c84650ce53ae606680d315a13ade2818b60840308bc0ec82009d6b010c06c826f013d3ace0d48eb1866a058a757c6050c793ab60d280c487f311fc1fc4eab854a0b42754c1e104a11dc63b887529d4f0b046654b7785260a545bb468f8d1e19b40464151833203b40a84ea58e621d92751c03902093a8603f82af01891dbe206876e9d3f115c24946c980a61b226d0cda104893a7612e8e9b83ba091274cc04d004d3a5e29c8e958c2a17d2749c2cb068e16e404a828a9d230a4c0ed825b048d352e0d380f9024104660c98d4b0231341619a8d049d1f1664746c34d04820ce2745c36f0666380a744c28105af036404f42cf85ae02bc1674e879a0e1bc2725c35d05ce0ce267cc099031d221644288f10b0e26e2442c58f0b0623aa43bc4d919f120760e8881c90df1cc43bd48538c8a18da3efc0f502c51e962e0863c88873a1c3ef87430e8a1a8c03a80731c961e94221817b02021c6c43b47cd87961292221ce4b0f4a1f3444284ed09d6214c43784cb1a42110a3efc07900ee1f7a43bc44300f201cc2528e73076a0f2c43b88530b5e111a743c7cd09a62212725c10d1c953a1639c859a9d070abc1b84e6b89ee10ea725c7cd110a38e6269849e9103132c24f4847863e1892221c443093920762948525073637fc1ca47f58b6e18da3efc59b1101110e22183d510ee16144234443876a1f34442807300ee214c2d58e8309d213b443787a50c861fd422187df103a1aec725481d8f9a221432186dd0e5220747358636888701e4039834b0c6e16dc43b88811c721c542214e83876a01cc03c88530b56111c38c87f51d0317ec33f4e7f81b6027a73ec6210bde152a73dc2db0daa0bc2721c5a31c71166e2d0859a903b390c40e432b86a60caa735c07900ee167c7354e798b56193a73bc09902ba063273ac3d5094539ce1e784a486030b6c1aa83009ce319fc39c859c9cdf1ca435d4e6d8dc2341c6ba4e6b9102166e2e0859a9c8701d403b8e429cd3073c1ca4e678d421d9238ac7290e2939963968506888b16ac2224e638222128a730c5370a6a009a71ec4eb1c79397e0ae84e09cbb180430d8d819b020dea72dc4b90c353966086849e9caf0b041324e55868618da3e6c58f0f99394e264836c9ca31ce433f4e4f869a0dea726c13b0311392e13381f70f9939263b182dd0dba0cb2723c3410c6d20761a2881c9c8b1d3471d4e438fea390616e832c9c7f07841294e3b80f201cc2224e3980f201dc71c4d7d9afa186a34ece3b0d3938f603a8073037a05e271dc7570c3538e6297859c86e70abc19a83729c6f1c6434f4e35801e082220ac3a7082a33c2353c1bf0d4e022a719c047013938c6024820e9c0b03847024db5834a03846da4e2f82de022a716c02f01a208fc20780669c57033421f8035011d38a6017840307ce36c40324e2780760272712c1a701f2058a711c5b908bd388605880af0ba5387e0cd82fd0225387607a81a102fa058a70dc0c30921386607182d09c2f11cc27d43af875e17d2357c4090ab201a4357821a9c2b14742464e139c260e2e1c8838b0c6d384e0c2851f05aa0b5c0618099092534ee1408d3a9c23038c16a4e0f82d206fa706c3870c6d36466c8808c9c070dbc1b883451c05382e15582cc9c13038c2484e07853e19da702c51703a90c5613f83149c070b9c19f4e0186c203126ffc2a9036236da6fec1b1056d37ee1cf83e481e703cc09046a78cd21a9a6f3c4811bcd338e23e83fa856f0adc6714df9874e11f46784df785ba0c9a6fac02900c537ce2388cf09be30bc436686ef06f137be238848e862b035c18a4ded874e33c26f5c2f90641040e6b281029bd312cc08d4d438ce6350a6f3c2b70ba9379634286769bc70e9c1fd4dc5803208226adcd631ab300ac3414d3b88ae027a144c6f70c5d0a161448635050933ae2d487168ee733ac2a1476f8d0601923b6c0db08aa027a3b5c66b0d0b1a1408247698c5e1d9e37b837a87570eac2fa4761856e0dc23afc2ff0dae1b2a3acc7650ea31cc4283474f81c2123a220c4410e9b1c6c3b24315892a3754248430d861a17c418a421180e6356202ac05504211d1e0658d5a8e83064c69d473b832637122ebc1930bad1cde024820880cf0144033406380a2018a034c05100d10196028806480d7014403545438bf2150a0a8c07502a1086602a8218811f01cc047424780ee091a0a9c07502a50f9e02b83e6811701cc045442f80f210ba1f2c05707c90fae02b83ea87d3015c1f4421b80aa086a08dc053023504560298114822f014c08b411980a60462089c053022510b603c842c811b01cc046409180e6024217ac5fb05e90bce2fd82f285ef17ec17b42f18bf60bc2218c0790861092603b824881e31d6407847218eb21c8236dc7590db51cce3ac87368e2f1d9c3a7470d8ece1c5a35ec7670d791a6e3b3869a80131d4400446858ea21a12339c75f0ce5192e3af864a8df31d7c38646f78df2) (ReplayFast.packedGroup 6 0x17c7af8c848a2b02ec02f86470cda19bc363851518d91b1e02f8f2d18d119be32380bb080e19bc28a8f2d18dd19be6398cb08cdb102402f805d0cde19b462285151eb119be6428515190119b633786430c8e017c208866d1bd6175a337c05f00b62f0c28a8bbe8cdb32b428c8bfc84a321cc128805f00b233da2c0c1330a510cbe02c8b4684a312fc4398f6100b6016428b814b07fa02f4055849110e6094424e4055845a0152128cae704a200641ea8e3084a33d1457384bf10e63d8421e844b08aa114c12880bb01560cbc16a805f00b219b2197cf4515ce12fc4398f61087a112c22a845304a2334c28b80bd0176017c02e86c7068619bc19785d30fb215ac3d785810fb91b1e57384bf10e63d8422584531ec519be02e8059009e04343378405166a2c5c5ae8ae3164e2c2c14a807908c61d1a337c05f00ba01645988b1315ba2c84584822d02d21e22128c5170a2a391c3378251003233cc39b466f80be016466983870cdb2cf42028b4084a30dd415c8251068e0a3a128cad700b23ae405d805f00b6013c00c82510f061b1c569866d16422be45878b2303262c6c2318d408cdb017402d80590066023c336866f0d56194c163822d16222bec58dc19303852b4e02e8059052a0a4c59446c780b23ae402f805d00b6013c56e8ad115a62b7c56a8acd16ee064c11684630d8d2b5e05d8059003209641288b1b15a6096c56b4f639ec6334a3ecc0590fb22c6c02f805b00b22b8c56e84ad15992c6e12e825f16351f6641582c10fb13d8e05c818109c93d8602f805916ca10145ac4f5f826614927abc45309213d2605d80ab05a131860ae82e7067521ce26684bf95ce12fc43983fd017a02ac02c8f57097e04ec5734873893621ca25fc3fd017a02e425f84fb18c112fe05e80b900b212fc27d8b6490e70ff405e80ab00be04ec7a444bf9e8a0bec25f88729ebb1b347734f5b85fa324a25fc4bf10b53d6602f805d18813d562088ca895cf017c5738b9500b2017c5738b9900b62bd4288851702892bd61fe8f1e95cf102402c8af500b62b945758f451eaa2b9c09f8af3095a2bc428b885a9eab016402d81b3028a133402c8f3d15e93d161fe80bd0156016427e856f1e8a12545784f4589fa0bec7a28f54880310045a94f558ade0ff405e80ab00b23d547abc495168d3d5609d856f00b202f405583fd092a2d7a7a9c5330a951d1e01987469ea31eac0de88349e9f01d43a34f4d854236922b7c56f07fa02f4055805f081210442078f4d092a32a27a6c0bd0156017c24d8495194115be204856e9e971b3417b456f87fa02f4055805f1e9515ae2b785ef0ad53d2e24a8b949e9312546408bd1880631f23b5c16f0ed52dbe5b78bd102da2dd25b7c16f02ce2dba7a3c5ff0c75046617e82a102313d1626084bb10cd3d0e2dc809908c13d061d1842c960f1d5436682f0959f2b3c568816d160d2b3e0b78167159d1dae3b5808c9e5f0d1479743bd877a3cee37e865c9c53184c18d88249be30b6c6f84cab85860dfa61ec39f1c511ed61cf83ba8c4b0e7c79d42fb9e7a189418f84d319560174626805b179a32c417d8c3d0c4a02ec05c831d1e821ed417e8371193d3d061198c739c2231ca655c4d305f630f402d8cab1792318405e80ab1a42124a79dc65d0dfa0eea655c625063e017402f82fb095a311465584d3187a189405d80b9063a3cec3da82fd06e2325a79dc05d00be311405d823318db38446364c3d80be016c02c8b65160a12b45ac42fb8c4a02ec05c8c3d05f60c7c18e83711e76202a17dc625063e016c31280bb017220ac17d831d06e2202c1aa8bbc85f720ac3128c3d063a1f0c40587ef046608bc17e82fb1be130f605d80b900ba0c7c18e882b06e2202c1aa8c3c9e7f0b0c415462589a63cf43124c6180b6017c05e80ab092a32c45e48cab080e12b441e462580b6017c02e8c91191a32145db8c33095a1894308861310be202c10a87c28c4b324402f8c8500b62edc25680bb0c4a19144158e110f860b0c6304f3d817a02e427d4f3b80b6016458282fd16993ce605e80bb00be017430885d30add3cde2e1863a9e6b0d5468d8f3386f23cc637b877c99f30d2c67c4f2f82ba062258ec23516393cb605d80ab05a93cae1a083969e5308cc1178c0a9e4f16dc2a84f2580be0174791c5330ad9316e02f8059168a08cc62d4f21801600641074f1f817a02ac24a4055852a015278ec343067537360588dcc9e370a6406686769e3307ac1114f17868a18da78ac3b10be93c4e05580a90752012c013411b8336046a788c0d500dd06060c087de9e1f19fc39c85969e1b1ca43654e4b8682392a785c05b00b207440a24cf38c8e33ca784c4cf1a411cf639e85969e0f062c0c48043013d3c1629985489e0716cc0448f018cfe1c64224474d89d21d3465a4eff8b7e14c42cb4efd869616e404c828a87870f0c1e980269df70d541bd4ef9808e0282772c5fb1dc93bde5968c29080630aa77acc1d185a165461a4ef38b7e30d26c4c5331b113bc630888258c8a134c31247b98f722092777c3cf08491c7638e84b49ddb0d5c0f7464d874619325c2c1fd1ae12e0e2d6871696d32e145c1816916d13bae17986d50eba186a774c4c909393b9e16d82f29dc30d2403d807d1dc11ee62c787b89dcb33a46b84ee3816e02cc040807d09f6138a770c1cf0315))) (q (ReplayFast.packedGroup 6 0x2cfa348c44b071910060c980d30d9109b627a826d0801146e28d863687c31a2c1f08674880316042004685848a1ae4762468381ce37921f0c3e1022919be0b780cb0d4d0e1e1fe813f017a02ac24884951e92146c26c85b9017602e40558059002e0e1c31b82d3069609fc1a18163159e16343d5438d817a02ac1c644f58b0213d4202806289eb0464080805b00b2051402c8b5f00c604641fe80bd015613d424a466786fe143c39886f489eb039c02c84fd0a2e2d940ce846909660cbc34986eb09e915de02c85810aee2d1a089c03100e6039c0c98523019619ac333868d001219cc10b81128cdb02f40558dd88b03102403145778cda0ff405e80ab1b36016408c8101071f016c0a4432f833a12cc08a40638aee017c197806307fa0e3c64045778232016c197805902020522197c32f0733147c08c432f827e018a14dc25f011508be160837e83bb066c7a64063865e046402f858117e619bc5f680631e920a041c4406380be016c5d180e700ba2f8c0158b750192018c0ee866b011609642bb8bdd0d0636520eec06300be016c5d180e700561a12031c05f16ea032402d8ba301ce01745f1802b017602e4055801702ca2dbc0b1832303ba2fdc0cd82a105fa387c6d28691045e0e645ee835b06ea0b3412c826b00c62fa20eec0170172058c19180bb0156017c1c18eb317d23514031c05d00be2f8c0ee829b0192091435b865f046e018a337c11900be016c2c08ba301ce01745f1832f0172005c6b182950cb61acc3448e1f17ee19bc0b286a916ea2dbc759816317d20c8c74e46a982320cbc2c0805f0cde0594055800b013a103c5fd845517f119be02f805b1746039c02e8d5b17c516062c0866f0d520cbc08c805f00ba016c6208bbf18d21ac46b146c781ce0412354c66f0b020cbc08c805f00ba016c6408c41177e039c796837507063d6c35446b181ce3562337c581065e046406780b90156017c02e805b002e002c0b2816f02ce31045df8b7d17aa064c04d816304b20c8c3378d5f04de305462a8d9503b20a6c6d0466f802e02e40b1832300b6017c5df805d188231a43378d630466369432d8c930d663acc74d8c548cdf017c00b829505420a6c6328eb318a119b608c81010baf016c02c81428b030ff405e80ab092a0464080805b00b213340a2457780163712291c16f0a4515be018852381960232197c119065e147e080849e865f1334197451580620e2e065876a865f0ff405e80ab092a0e2a08cc3fd017a02ac08c84950a3e01645a3851f065d100602f805908022d52197c515065d046626681188a3f0464266856e8a2b04ec08c44bf84be023a1c7c51d1e3d0e36266848e87133cb41c3c38f1c190e060ec821884f3170c1aa8eae84db133457a42518daa0bda108c6010c35046612880590232084413c838104da2d7c1c584ef00b212a41c4885b02660e1a1c5c05f00b22d52136c05f00b609b47ac838d177e31a4255838a871b017c65443898266148a136c05d00b6101c6238bc7071a31ba108c2110812084402f805d04da1044621426d8422017c02d826d08222f02136c1190422017c136841118d509b614a821104660344128819d07122bd427786b11b4a0be4136805f172e32547af80bb0172191c1b843898422017c08c825100ba016c1c48c83176a30c462f838d89660e2e11987c28713017c128805d00b6101c5d88c2b18b609b625587c28423046412883fd017a02ac02f805d00b601641368b39168a2cb457e8b4908d212a41ff8295033a2d0c57a849108aa2b6c0a5843d0f0e013c0e8882b05820b1410880010d9109b657a825100be01641368b5700b62c0c259805d166a04645a082350f8509b612884ef07120e2c1fe838d0cde101402f805b00b22bfc31b84ab0c8609b21c6c05f00b210142058b50871718cc7af43898232094427783fd00be016c02c8ae915de2bac5728af309660ffc576866f07123cfc3e14389817a02ac24a86470c6e0e24292411987fa02f405d80ab00be016408c838107162bbc57983ff15da3844337838d09290e2e08c838107fa02ec055838b0806101c5c98f1f1c2219bc1c6ccf305a10e2e1c080bb00be016c02c8b8d028a0e34708438180be0cbc5ca840717350cbe02c8af08233094408c832f070209e21c3c50316290e061c38f2c865f18cc31a84ef07fa02f405d80ab092a14941c58e1082330ff405e80ab00be016c02c811904f20e045a28b4907fe2d0c1978494870309e41fe80bd0156017c02d8059092a0e04641840d065e31ea1c0c27907fa016c02c8403080e31fc197c66f0a3e052a13cc05f065e32042038c8a8233094408c838f1e5909b62c68866823313bc09985251e5a0ff478f838304da0464202805916bd0466234805d00b6013c2038c01188e2f1c64d80cf09661e1c08c426d87fa3c7c02f8f5509de017c02d805916262d5c75b8aff0956216a128c25108122b9c25f887304a2145402f826d0b023202136cae7097e21cc128866d0a2a0ff405c805f00ba016c28b86c719062f046218bfd019e064c2078237194619bc31b826d18d60a542eb8da505f232541c087610bba32ba136c05f00320e1c13c8c17005a017c02e8c43046e02ec05580630cb619746a386ad05a6076412c826d0406315c2bb829b1aa909e613c87368d8f1044128466f817a02ac7ab466d8a2a) (q (ReplayFast.packedGroup 6 0x2cd62da8b349c7716d478b4e2f968a0d547994e2782023baa706c3d51e0936562698d949c0b136c66f4deb83ee31525f6c60317d93796377837e9bb316b44b74dc5804e0bb41c54dbd87aa16d429b854892d316b42d489688137010c04d4da587aa36862da85489b2b04342524d7d8bf6399a56cc4eb15b123660fe81fb11b1358e08684a29ab7185429d85f49ab307f40fd88dc9aab0e1c19c4d4587ae1182157c33f06760abc1294d4185b63baa69ec5f71af91d5e3ab8e5a9a7704047734d3583ee24a2461cd35118613a44644d3589da13ac53949a189a2127a44ac4ed1129228e0de8efa914322844d084ed1145228627484eb1141344602680490945310e2fd8c429a070d546654cf78b923bfc69a8eae99b70b9c30985f4998b0c643484cbd8bf61c5a65bc3551be1316e15c8c5a99633bfc69a8c92995307ec6f848d383fa07ec4694ca38392063a64dc5f1044615c2649c5c90c0a18ea63fc1bd17f931ee06b809a98e713cc31d4c6d8366393a635c26902e60dfa634cf3316893196173861506252c1e5838cb698b706cc1bf4c5783a2149262ac2db05e10946128862e98a3053c27044478112111a166c0e30599310e73d862e98830d04173835d0675305e022809c982b06f43b44c0188de14825fec3550ca92fee2d285a314e92fe60b084e097ef11bc21d4bed8bf635f25f4c2e71d2d2f8e1d6847708752f7606183708ecf1d9c3be4bc78d361bba583c2db160d2f0629785a31e1d2e8e225849c972f11bc24a4b93837a300a587cb0f0c352e36437850696ef03041b84b758102127424f83a91b792dbe1eb8e6290a70d1c4294b658bee17e44dc4b5d80c6212a413c063104d2d6e2fb85fb0ff12b3e3008ace96af0a9412b4489891203125a8c34d0c7d2d263218636968b18241aa863c968705540c54b419a2237da59ec5fb1d952bbe39c834d15dd2cd61e68f0492f70d544bd4b3183e6153a32ac6551dcd2ca677389f6964314cc5904b278c0a3cda591c36906212c8630885669487170c5214b1b8e7e2c5e68382f6961f3d2c3aa4b0b9dce3a1c1bf4b0999761f4a581c013041d2bfe0d0839695fb16040a54af99c8234446b847718ee2186a57ac353142d2bce2cd85c10e722bbe3bc863c95db0f64575c2070a9d2ba62e18eae95cf07cc17b4ae586320c32571c3531ac92b862d4862e95bf018c3f64add8b3616847284adb80c61e5a569c5f915a52b660de817695af079c156825695ab361c31e4ad38b4614bc7384ad18b522a5a567c4bd1af929962d485a1136d11460de845090f313b478146af846e1aba10bc0d3042d21ce0398f1a897f11cc76040d580f60352019c033097d216e06d8e9e840300b41004825806238ba3fbc5ab1c751f761a28e76860707a418145238062148a3ecc31f10491f4e1aa8d1a8ec306c43b047c1834a38123d7c0db1a751cee029873a8f13190c66d478780763c42271c15d09c51e0e03a80771c811dae24082b101891d1e08084a28d4f19b42cf86a71c761c642fd859f0cfd1bae0fe82668d6f073c29346b183be088a353c5fb0b3e01e403b86a70b6a2154728859a8d53330413246a78d4e17ec2cf88791ca201e403b859a8d4f1aa435385b90b0e1f02354c59f00ee01cc0fe82670d8a17ec31746a78b0e1ec2348c2e7061d19b63d98691057e19b43e946918fee1ecc33687d30b3e01e4039807704ca1aec341c7290b3519b62db85870fe1192e153822886070c0c11345d183be089a2e7cd3d00c91606079814c87c316141f045778b0a15ec2c68a948adf1854299856689eb15e42c7891488b333dc2048f5488470f84534858f12250f862c8858d12650f7e2b985850b0629aa15bca690af2299206ac05901aa0ada1eec1d9054208621ccc0d51c4d08360f0820c871b06ac3ef438b8bea0eac1c4c53b004d0e1e0f38d028537173c06185d084db0b6c66240a58926108a031c39900c6102402c80a500b6133457a8b00842f05bc14d4119817a02ec2e9411382fe0272082c63b197a186a02ac1d900a9029603181190aee13d42c0826d02260ff409f80590036002c08283dd099a10f40528217070e2d6c58a8ae108b20e2c06983888717039c02c838b07130e2459f438b83260e8c2318079009e0f821c3c3fd027e041400d800b099a029410b83dd087a039c02c804f0cda2b7c1c38ad0842f017402c8b330cda2b52052c00b07fa006c1ee843d01ce017402c8031014a0e2c58840a580160ff400d83dd087a02f40558059009e029424a8b14820b04fc073805d00b2013c1ef807300620e345ad8b33162a118c1d1819302de032c08286830d021a2432582170e750e361fe83d507191146752850e814b00c403980e70326032c052852287bf04fc07383fd00ba016402783df0cda0e3456f8ad115aa10f41c3c07908c60e8c0c9838715b2034c1f0c29507c21c3c21643df827e016458a8ae107be2cfc00583d51d120e221efc05916b6118c03c805d1666039c14a840109662d842668f3c8227006c08980bd0875044e1368577089e0e2422840a58cd619a434683e1022a02941ef811288a309b422883fd09ea1a442c080590ade01cc570456f84da0ff427a86910b0215dc09f8059162a09b4228843d07fa13d4348858100b22b840c985810232039c031805d00b2013c0b780cb0ade19a41f08b33052a) (ReplayFast.packedGroup 6 0x2d642ae8b668f0b04344d047818f021e0c72f8784814b018c41e80bd0156017c02c84b91a420294031883d079e15d442e500985ba0ca23f9c4ef0fda046400d8063201e406440c82dd0bfa40243f98eeaa01302e400b84b9093e402427050198232018c807901509de1fb400d85fd1cbe1e7427590191f5e0b6c3f98ee71dd61b4c28186a118a205da80cc05d00b60d74572501589e604623f9c10113411fb600d81190fde12f405e80b909f613cc3f6805d00be311402d8bc30e66321417e83190fc51fb608c87ef09e602f405c84fb003612f402e80590fe6313459b840909a21fb23f9c5fd0ab21fcc30a87e30e3a12c480a50178b7a041280ac05b179a404e2688ade8e3b1ccc17e871d0421404602d82fd176d359e06781bf1ace019279ec5fd0c7e18ec17e855d101e1854441401b8232018c80682fb1e7a403c78480bd003610ec26f500f89e620f2806c06310961344805c0bd0156017c02c8d210926109a804c10d02c53ebe279880a902b16bc3b847c59ade20522b5c4d106d90c4e02e805b0be617bc18941198f8a04642b5486d8a66017c02e8fae8ad721b402e805f0ad521b62be886c842f00c410b4f8f8132388a74ec5a31f1d35ee3228e9c8d6f191c35b4aed8b722bb206ac5b51af503360d880d4806703340194825819620923fbc4e90fed3fd62db8ff496cb17ec5b24cb98c2632e2136c5fb04d919460298650903b191c40e4e1381b6384a437c50710de18fa803c5f90e2d0b2e16582c9018940162648524a00713342924c57899a315a7b4cf691fb514260de84eb0a1140062d085ab14f5380e03d808108bd320e64884b3190500561a2807d00fe02cc05a8e0300293ffe29a83c90a913ff61a989809ff717cc2f783109f2717fc7c94ff98692073c0c74ff78c2a15b207fcecb01fe009a7fac537040a152a741c4f30eb1068e0d18e829c93090c7244ff38486098a786cf0d0b313f9e16e8fe69fe304346bc4fd983ee3f627f7c3c909453fb61208df69fd701f403f833e9fc702047f14fe983620cea7f3c35306513f960ad84e09c6b008471a4fe38752009a7f0c0e702293f2e7e589409fbf16541234f938c0e3e4a098c30f02620c5a7eec2b304490c0630483009fb70d4c1bd4fd99e3e3a1c6b84fd7886e116a7e9c15b1fa63f567a484e49fa7137c270843b02b633b27e8c15709c103fe7de8109068a056407f812b03113ed630a8fc90be927467da89d09f9f00ac0324fb78b6609a2794cfb7163e3ca46034fcd83ee35c27e5c987048626fa7e4c2e91f910dbe02e80bb06dd1db6023876c9f7f06bc0a54fb79f7e3eda7e4c2eb004d3f1e239848e9f8b018c3df41058bfe04127e1c4e90a1d27464ff835713a13f0627784de9f7f08e41168b2c9f7b009c084849e9f77026422e4fb98bf639227d9cb451f6618f27dbcc211e522ce27dac3551f670d4c4e34fb18db61dda07bc0f70be93e162ff8f849f5f18442b64fad893e04fc0c74fab9f3e308411b8b38968335c41a98b409033206427988169a27344c5a24fa9842a33ea7d3c2c31e693e961a98ae886df016c05c836f06193e8e049818a9f430d3c6f84f9f846a08fc5964f9d93220b0c4784f9b899a1272700c35f1c013e661a5809305960a2a7cbc045013d39ae23e8426855f39041a2815d055e00947354f95878a12727c9c605150d39ae72f8e6b09c93e464b681fd13793e3e29785969f1b13bc3e94f8b85520dc27c4c6150ad13e1e1aa83789f0b181c30489e69f073cc431e4f818c2236e632184d50c412fb61aa8d2915d1121e2438db88cb313bc32c477185b61dc45f64acf8bee2b3a7bfc4b91cb11dc625c849f0202343a1c4c53907111cce2ff87708e3b1c743a945438e66341c17b82f1020217a42a184a29efb0ed4252468585261a12634c3550b8231a26aac2e71aaa1a427bdc6110fb13de60a781889eef1c5c7bac6ef045d150e1da85429ee717043038da69ee31f4c689cd1318a93dbe309831d09a6189a7b6c10d1c713dae2e0859892d316844b446a985821aa276bc67f0a5e3b5a7b4ce8705e512261e58e7a8907120c2444f6782ba13927b2c3af07f53d8e15a8f189ec3163c47a4f5f85862532768c2c11da13d6e26d8ce1863e33827acc4f3164d1c9e023818c8b271c9c2c94f57878615227aac5c116893c6e78d84e49d070cfc741833a9c9b04fc7264f4d8b82182431d4f4b8b82369e38b8da69e9311e421d4f47856a088a7a2c2db1a1d094e0f082529e7f14cc2a64e958a663a5279bc91903ee2572796c2bf04c53c7e15e83789d9b01ec04080a9016e3b3200ac07d002a3c3a763cecb067138ee3248e3a8d9f04343678ec7031916fe29885bf0b3139061a28e409e3711e427d4f118b1a163c4714f0f86760cf403f8eca9e0701f403f833c9dff02c47634ecb85da0bbc0134ec589d2141a687c5fb1a1d3b0606d849484a70a941294e419dbe397c0ae84e508f2390427d4eb989d21d6275bc3d51d4b0ea421d4e9f8bfe3baa74ec4d3063e18a26a9c0531aa53a3e27986070b8218ea3a8c76509e612ec3a845c98a6217247478eae9bb316846ec4e9b8c8a3782744c4f3097a2e347a34e7b821a13442524ca3821a328a73bcf330c7933161ae8cc49ce307dc1784ae782022b9a733c5331b49396e10f8e518ada15a4727c47f19e1390605f81b11a15)))) (q (q (ReplayFast.packedGroup 6 0x104c1f947338746118c1f3471d80520192300c6030c022752373c46f1d491b4e17083288d8f06ac0b1469d98560bf463a4687807e083c10485cf8b6e15222aec6430a510ab60f382ad044511de23b83ad07f5156e57482c31e65143e1558da319a913c61d48f4889830ad411444b189ee300426f44418682138427284790752380478743e992be163c46b43dd879e18c4782435b89c213941d88f48862f0c640e48392860b17e476b430380b63c3c07c802685f72fec54b82df8b5e29ea113c345067a01fc78b85b91a1506860d0807d01c235320cfc30307f63d940128305044d04fe23183a307c9046e2098df8820b0274009843a814b00ac3b7401b873e0ffc1dd400396ce1bba000c0012026000a000c0010006006c08d8119014a12e403184f3020a16f40cf40a585be000c00d811b014a12e405e80b909f6046409d813f09e6405c031805d00b601642798105062e2eac5f38b3705f62e2218bc05f00b615744d08bff17862e6417dc0cf0e7600ac2e742df8002000c00d811b0972046410887531976018c30085f7017a02e427d805f00b60b6c2798d73020a16f40cf82df05fa15745e142df80be017402d8c451756156c25885ec833f017c02e84d10f7e21142b8853302ef162442040a5897204641088753197602f405c84fb014a12e408c82110ea632ec02e805b09e635cc082834d061a170440640a580ba13cc0528d7282371e5c001c003093d029e2d5874c814b404461940179eba1dd2001c119017a02e427d805f00ba016c270811b05f6000c30380170ff212f46568c4d179a12c438e87e31cb21e3c5728cdd17261f9a00bc2fb09be10ac270849d0002046400b80a705f62d6c1da811902ca13ac05284bb109634841e7885710f616bc22040a585f604640808b5d192234841e7813310ae21ec60185af1ea2343c57282db101d005e30384e1029e040405c805f00ba016c00b84bd195a31345e684b10e3a02940b283e902c60c8c775873305be0a840cd8e1f0dce0d6a052c05d09c202e402d80171cb2058c3c882e720320c5a001c2fb0232040400087ef10ce02943ce80031efe0b7474f40a58bfe1fbc270814f0202017402d84eb02ee20ac0de8ad917fa029434c880b05b232ec5a8831682ef2b94405877100c620f469085ab109d046e05e80b909f613840a781190202000427987ef02360f740b2817710ce17fc1f4882b033e3baa1f4c69d15b105de08c84f300b601643ec817719ba202c18e814a87bb13cc26f842b093a0ed400182dd00c60bcc80786d11a421c6465a884e82ef13cc4158bfd037a39643ce411b823213cc05e80b909f613840a7810109fe140c08d882b15ca202c7bf879d1dce34240bb419f823213cc02e82db05ba202c66288188237140c27f84f309c2053c24e8063014a403c16e8d21079e000c427885d15b216bc6be40a59ed20bcc00186d30d422b62000c119014a0bec00084b900c6402c80740a58002130408c900d097a20ac260811b19ba0464000900d097a12e402d80590fde1e740a281bd014a04045fe885f0c2a202a08dcf7f000102467988fda809f05741a28e4c80031304000809105f62d7426880bd017213ec17d8119009e017c02e805b195a31345e68f3d0ef61cc428480a79cb21eaa048c4c10002013c08c80bb0172017c02e901510ce184c30883711f5e217c1aa8063201e133c64a85591875013e08c8835009e0bea000c4c100021e8c08c804f89e620aa000c1190f461f1427784e1029e00040de811909de17f430d87550dbe13cc0279009000500063d184ef09c204643e285fd0c361d5434d86df0f021304000850e809f0d4c001c79d1cbe205a000c1190bfa186c3ae86f706fe0b0c00084f10f85000608c861b0eba1bdc1bf82c5058608bc27484eb06f60a5c0cf87550d9a018c02f805d00b6013c053867d0cea19ec677870b0cd234dc04880011dd62c3c16d82df07ba13cc2bc811b07d22ea2000c04f033e19cc32d867b1a6e029c677868700ba016c02c86c70002000c01b802b18aa194410c8afa8d8f067c02f805d00b6016403386c715ee2c4c58882fd01ce37a2363c11909d602e4055805b00b207540bf86c71599143e2fe81190c361d6c398850e8f0338f43c047c58f46046427987ee8f4f13a438b47a3823213042fe80bd0172186c3a98cbb0f8a185427d87a3164e20c23d1c5fd0c361d6c39885090c2a1d4c65d873306a61fb43d18c930f4d1fb672f881a8f8b17f430d875319761f143f687d30fc51fb608c85fd0c361d6c39887c50a12018c26087f30fda20123f9c7c50bfa186c58487528fdb016c02c84d11cb233743c8814505b6389a3e2c4c10bfa016c02c87e71002209c16d84d11cb233746928eea8f3305741a2833a8f2f1344031883c89831fb408c801b16b21e5c25c84bd0982127424f883d07960f3c0868ae5109e21743cc881510151e5e5ac80bd017213ec3f9801b0232406c0a785fd0172016c02c801700c6186c39987550eb61b7c398879702c60724086814509a21f1440247979cbe1e5c80f87908f2f40742688797203f13ac283501d80ba016c62682fd1799406e5728b5890372c9c40d5019869a1cca5b3c6df20112b9605c805b00b2005c18c8ae506ba058c0e4810d02852d6605e80b909f61382572c05d00b62b923ccc4eb09d21e624d0c05f00b2) (q (ReplayFast.packedGroup 6 0x21be7d789b109e6047c4dd829b0b863d645658d28908f3ebc4d884f30a123eec732466789e621ba2adcfaf0cce156c24689b1134a16ac2848847131e134c56284512015156e423898f099e156c31046678cce26744778585136d199e244866698a3314472048ef8cce0f546ca48a58db60bfa333c8a5108e263c7d789b1037a142447782c30ccd142628489aa98a316e478b45098a12211e80689ab1f5e26c427988471eb626725ffc42b1f8126fe62886d2892f13cc5ff4211892e08424c2ca650b562cd44d2497b8852378c2134509931e3ebc4d884b9097a12ec4df899d0a121dd44bd48a1815a13ea08fc9ab023e267445089bf09a23ebc4d884bd04221d6c398850709d234844d248a1823e26744508f5b131d228608f899d135625ec450877492f73ebc4d88f591ae626ec4bd831d1c09228626d85099f5e34843c2849d11420f3c7dd411f9f5e26ac4d884bb0b1a26fc423898f023e1dec39885092015047e4c78faf13623d646b9898513760d344bd8611063a1a4408f822109f623bc058847305860b5462e48479f5e26c432290150ef63d644dd84d3108d40567d789b109761cc4283901389d6402e7b688a4a00f06f44004fbb936e29948034faf9f5e26fc8058faf137e36e47dd455b8c2618444bd855b1375404630383531b163cc431f40f381e6127a7bcc1011ef1403e29980d4a01b3ebc4df500b8c223fae477857d1375156e2ad88ee9f773eec4ce4fe9893a1b9c26f48478c22211a7efc5b91ca93f462d6864e9f7716444774faf8b1e23ba796c5ad1e591fce3f984910a413e3e2e085c315313e0e2da8437078e117a7b4c4750929330604484ed198209a235ac0770d691d3e28e874e9ecb0b0c7c34b23863a2c8a7aec4ef09c1346668c82fe9ea312f410849859356263c4c2881986a635ca1e6c3cd10310ebe1d78cf09c8f191c723472388d2140c25483e50e46130a79dc23d0a8201a479d83be814b03a40524ebf81823afa7a1c18b00860622326c0790c993b6612185be8b33166476c83269e7b035c48ac043013915de2bb85730af6244a2bbc9150b0a24ba15bc577056d1a3e27c8fd082a700d406581690d1e054a799ce610a990c162d183049e3f17ec6654f0f89b62c8e3098626823f047c1738b229df70f5c2514eeb89da18ba76bc34b031139e62768e789d5b020423c8eac872b0d041ca4e498bf63922734c647069239a275dc5b9092137a602e8de89d570984753cdd705e116fe2d085be9d3f16dc2a74e9984b23902726cce91bd5205e12188169c670d5478f4e27893e10742514e23836213ea70fc5b91f75380e2f985ef061d0f7e1a48396856f0f7c15b4df981b209bc7554223815e088a6f4c1df1a6d36c62488dcf092907ae0f582249adb065c75d456581c635b207ec0fd0abe15942fa4d6d855635b26bec0cf00c9359e14f8fde9a9b07b412b41ad8832339a090c1ad024135160ca82970ce534d623a8d34999f0eb46674d3787563a6220bc417008134d628884fa9a4b39b48044b698696024c0c74af59e3e3a1c73847e78fce2da24e2caf514810ef61de835506a627124e5c9cb06ae27ea685c0e70ca10fee23f83fa8ccf13ac3334d09800e0f9258fcd09046e08c458f4d09980e08f45964c0386a60d544e14b2b81fa058a58ccb2b18062c62470c8e111a62422595c23b047a08c45954cdd8bf621e2020c04100dd33561a98cca996b174c2b74cad879e3cfa649c5b507aa380a648c4c9093d200640087d298eb01ec03f86310c660a325e0c5f9178131362dc8cc88acf17c42f98566988b16844454c3b8b5a3a9a60ac4eb1829301616e8f68980708dc11f823d18091936231864c968316dc67943259ae21b343778b4115c60c941bc4c0185ce3faa58ec07f00fa0b9c67a445189d6114258ccb1d16312ffe1ab8d6097df05a40e040b3816e02cc27d4be780fe01f41a1833c97bb0d0419e4bcf8b4a13b438b4bcd80461b1e27286c709bd2eae32484fb0c262f725d4c095068616e4146828f049a038c6a28026973307245c9c10d19f12e261a18b89049a3b1a5c4c02702c23c3a5b9c3c5086e388a5b6c43509ee137a575c5b707b62baa5b3c28d01b202725adc537040a03525acc3d51e863e3c5d183d51e863e3c23780990686397c0ae8dc903152d462d08d3c966f0d4c7c18fda962713ac38b496582560c4208bc0e7022d24fe47489af03f224fa46cc8d91a6a2592588c1fb11311c8e3818722961f05746204b099b6204fa10dc29504352bee22a8e3295ef066c7f0401b8072006a572c2dd04860cb2566c2b31e310e36272838d09bd27362fa857103d627324fec24d19e927361598307044526862db854a928b07cc06a493987aa127246bc1ab1fd1217e0678bee9057077c718481b8096127240bc35705c20c9a3f6c4811ad51f9e40b87e70fd920662da8550902f05bc3f6481598ea156461343bd93fa0d5c4e64067805e0e8421f83bd0192019a406c2b104ad20067988efa8fe7148407085248fdb2dcc0b38b6c8fcf05b45e747978f861e5c499857312691f8e49988f103fa23723e2c1f703f226e23e1c58f0b0615e449747a38f4625dc0fb89448f4707ec0fc89388f2f161c2be8a948f2308fc035478f8052022a076c0ed02291e060f18e308dcf112c373476f8692062a3aec1931acd1d3625684c28e77) (ReplayFast.packedGroup 6 0x16e26c806300b601640e8814a82330d1463040bd8b6e332205ccc3f0ab23262031c0b9017a0c7408c806302ee1f3c3e485750f9505de00c800b00c6083c05d80ab00ba0164212406380be018a08cc0bd0c2a3c9405c80bd063a046443d858f0f9104662c380b9017a0c742c187ce80c702e405e831d16ba018c3df81190afe211208cc0630c2a3c940bb40bd8626018c08c884b0f7e02ec055805d00b202f4212c2d5163102f6031880515be0b6c3df80bd001600640f9820f18aa21b436588450dae3ea2189c05f1e420c4a1c7cc9517790c4e189805f80be01642688eee862702e405d80ab00ba016416a8b190f9215cc1908f390f9507562768f44839713b46874149869602642dc828e8147028c032411998e602e60a48119017202ac02d805909a20e3c0a5810d03a9052605e81490bee046402e805b00b2135c0a581b303960c4c212830d069a1274690879d06f60f3c42786f710ba13b42ebc5af0c5d109618987ef00b2016c08c84d702960e3c0d98101017a2ff4405431380b2016c08c84d70296072c02f84250bae0c4c64145d780be016c5d88bb509522eda212c05f00b21f04213431380be12b42558c850f823202108c3cf0f2d052608c831300b60164268838f029604040d9886706261fe405e8149180a203c108882086df144c797421180ba016c1868c65069a1d9c4414149817a02ec05c82f906aa0dc42124119817a05241898b5d06de04642eb806300be016c02c814b021a12e456d883d09d606f41088ba109662fca1b7c05b00b213340a5414982920ed47cd80b901560dba0a4c0bd06262d74031805d00b60524186834d0caa06cc3aa8841107a1a7408c8d811ea11a760d98d7902022b7c1bd86ef0d9a1a7417b4755817a0c4c0a486550366016c02e830d069a2d742fb8063107a1d541c784b91cb91d560d98063017a04d4086893915b620ec1bd86ef179e212232ac05b00b2175c0a584cd0936043408c8bf1037a2b6a0a4c05b00b219540a58063100a06cc02d80590292040405e805d00b22b7c5858f9f1f891956031865510820c4c5ae88050c0612e430d875b0e621d540d98135099a046425183d51f8620ea3aac31316ba018c40286030972186c3aa86cd0bae04047738ade8cab018c402831316ba195425c8adf0c06186c3aa86cd05b60bc434ec1fb1f8919560318805017a016c02c869d069a05240a58adf020206cc32a469d80c620f405e8355084b016c34e8baf095a31e21b7cd6303a90c4e212831319b60dba34ec05f00ba016c34e4425884a02ec05c8371017a018c3dd469d8d3a2ee23ddc7bb00be0174402884106aa21b440a88448f773ce4031857310891c9e1078f28884b1e2400040bd8002209c26b8727017a109441a44d5992a2eea05ec827017a02ec02f805d1f02135441885d50b8632bc2ac8c4e8e4f1eec39388348f7712e4212c82700be01642c18425079e20ba393c8271f0220c42be87ba839b07347d1456d80961c9a2b3c5f30be215b47b18566871f01641c7474b8c261d2a653c4cf06d9328607b8846927f14d469683c90a9d236629b81df0a951a1e46c893e8447088c2c1842284470f842118587123100fe01f81df0d0e01bc05780b11d86088c6f68fae844700fc343806f044602c46d4422383be00fc343822300de02bc7d68ec296fb2df4653843f1941327e03a8d52992f0d0c19c439f873e355a64acc97096612ac64a4c97992e12b464f46879ed6077c7dd8faf03be00fc02c85d1044a047410780b51cc21a1a7ddcf6b03be3eec2e88fdd1fa604dc7e04fd39f7617440ef8fdd1ed63f040a084a09f833fec3434d5780ae11ac6ab43bf80720efa7ddcf6b03be3ebe01f820f0a661a1a7d6c1df0ade083a7c6c8dd058224327b5c03f03be0f3c107489589d22252450c0b111411dae2ee8b3e866701fc3b541a983520ccc5954f5b86820ce2111c22300dd3d5e256813e9e83038c24a47678ece2ba279ec4a909562ee2768c5f10be615a2706c5ab0ec5382e26689388007053c0014df58b0e22623e6c4d10f9937be2688d209b3b0f2c15b4d199a320dea675c5f919d532a61618ca89b2b0e9c24e4d738a663a7a001c00306f5356e5fe8ee703661b2c2928cbb1f19005e00b87d29a6b168408f4d1d9fea3d5a639c6190641315e0648df4966f16a448e42a1837a2cda14ec2a1053a3072090c1671fb503ee07d812097df0d5c6b94bcd86ae346a5c9c107021e009a3c7c1910f1d2bee0d88d34958b181c6394a65886e2f324ddc5a11ed526de2d38ff28f2303443c848ef804223ba4d8c4631e8126ae0718f68934b191c62b499d863a3c3a42fc0e31c151c76068885e88f7032438e401f88f63672006c01f0019060e0c18f3c931f036c57d49858b5a3b4240ec4cd103923be0078fd28dd704347d640158b621baa006c00d00291176274844485d30ba46ad43f399ce0fcc22e486f882637ba089c0d70225211e0248d1c8f1f032c5f740ed833203b233dc25d0f1d066e029819b0cf50ac61588e3e8a43132c32185208d6b044408483888ab70acc11445098d6a0cb208fc11f20190f760d98b92823f047c7d790131361047e2ad811f0b5629944d283dd133a26147f543dd87ba15ec4dd43dd8c62383208fc9ab0ab618c42848faf136213cc08f884710de3c141ee85070e5a0f5438b848d158d))) (q (q (ReplayFast.packedGroup 6 0xfbc1608b51011219fc1a68cc109721b040f9849d04ca3d4c1ed83c90482090c31a87bb13810fbe4a18c3b139105160a28ff10fe505162c686190446399c42087f31c82211c651882105b6180c1a4803f021a07240c4818f07de053c6a58787065a05143ab86e0908316344ad88350c8e328c30187f31a7a12e424e810d175d20d665186030b1a256c2c78c3f1a791fce2c686190446399c41e87f3132613b444f47f38c32088c7338ca3106a191c16d88410972127424f84b102023adc3f982f3071a13bc36583411976346c0e88143069a38241cb48418c06212c6a0483d8b1a256c65186031a7a12e424e85f70b1a18641118e67076a31942c6895b0ee120d62c686190446399c41a8ca312b62104301858d0c32088c733883512b634f42fb862f0daa32bc0f9883c995f18641118e67106a17dc79f83b518ca17dc31786d51bd630fa651c58d18b532861c6849e907b315441e4c958ec632ec3e983550a061da2642c3551f0e3cc43d24c8382763fe263cc14f01061dba62dc03f1ec12ebe686876d1ff1256e2d085ad12b52dd62d38e488a0b186411144ff89fe141440048ff839e390246ac5331dbe31e22a2c5450be9202e1e38da0825b3b2409641d38596074c1a383968f8714cc79183a71ca111fe1e4847e8bb313ac2ec45d389d234a456244f59dbe153429a8537101e128a110c647198d00fe3e1803f0442394c02642218f8600fc005c4cd1dbe002c5ba85b70a6631cc5d785471ad21292005cedf1b123ffc110800b18d90fbe2c6858f11aa245c12188fe844b009411243ed8b6e202a01fc7c3007e15ac02642258046004c69685b718b504b611282a7050d01b605780c3092501362c684f4807f1f0c02685d3079e00fc2688428807f14cc2a686151dbe01b401f8f230ad20fbc1f68d6b0eb604b22e9c7c30a663b7c2e985b718f315247ff847e98e714cc76f8f3f07b60f243e445d38ba61f0c29986151a5a394410f8d110411174e3e18f3f07921f0c79f8edf08ff14cc1ed87c8844314cc30a8e5119e2088465a400b8a66185446c800b08fe3c8a026c7c3009a16dc6c485330b6e15242b7c3d5091901363e18c730a66013459a8493015e38842e9856f0832104c2a68d691ce531ce23884750add013624685b51ea614cc6d0804d0412002c7108f6898db203c6bc4c6198c22fda632c93d132621e444f4c619ffe3b7c2a485ef1751316e76f83c30f821522627c3cf1cf530fe48784bd12212fde76f85510a960f6c3e04bf39dbe3ffc1ea8e750a9214dc4074b6d89a2127c5b6849c97e30ea44074b93972604625dec3c10ecd1e9e2d787a687a30d24651438789c211e41c6436982460c320a1c4cd1b0501060a1814709461344020430f870e331201ec3d1085200f4252412d825a0c3a1b3c36706d2031236bc81b0dad2eee1d38e4e9773127c24e83c5101d2ec629d8bb0976f13ec0d584e4976b1ad424f4bb18a72203c24f4baf8c2a39446ca8ff69037206c24f4ba9902a128a5d0c1b101891f0e2c187c2972731b47974b8987a2398a500c5b319811f0e50087c2872b0d741ca4a018c32088c5008edf16eb135c6bc849d05d22db61e0880e96bb0e8c6ab4acf89ee137c5b686b708722fda500cacf14012c6610f8ff696170d3408c4adf96de04240134acf937e163c30c8223159e2b7c2ec892295bf13a4244891c8bb313cc2fb85d8959f12f449145d99cca176438b49bf940226fc275858f14962b3c49145d38c2a15a47fb83ef0ba52b6e08e80268bb31764744436586ca0312525c58f0b4224c2500c58f125126fe2c78896917b22c42768a1c917322a427689d29107226c276895290f7294427688bc90db1e743dd48679dce047a031c0631cbd21762e089dc90af0d2c429c0990315213e1ab8cbb0dba346c27789be909704046bc484993a613a44eb4847940a13a450043df8c8e073c1ef48458eea1e92420c771127920f64cb8acf132920ee77d8026906b20d427684eb149520d645c84e9116920c60578e1a905f1684533482799f2316c0a44821932e13a44c9481d9b860a1a000c00119410cce0008332902b0004423480f80022e4a405c0011a391ad600086b4900b000479947f980023ab21c4c00107111fbe0008d4e8f9f000469b4565800215923e5c00117111f260008fb48f83000473047bf80022ea23ddc0011d8d0b2e00082ca8883000422041a18002068207fc00101fd1eae0008fe28f3b0004700476780023ef23adc0011f91120e00084828eab000476547278002371236bc00116e90e2e000838a878700041e1469d80023a8232ac001103915fe0008db48aeb00046fe4487800237fa242c0011b7d10960008db6818b0004062436f80021212013c001004d0c4e0de8caa83970de412082b91df905de2dc885282970d3c60a40bb8586244a050c0a11df2010c25140ab890213ea031c36f093d017e1a2805d82ba0cf202dc5dd06f1016638984308017087c7c440018016018c18f800b00b60002005c00b0f9e3f1402f85830f91006632383491ab9002e005858f16b9002e000806302960c64031864700ba0164005801901560d1c31b85b702ee1c9a055c0bb0156017402c800b00320b441048f2882ef017402c827d163d052e0a5858f101d052e26b80630c8e07447858487020204342c787f910ae1eac16d85ab0395) (ReplayFast.packedGroup 6 0xebc50f8a5b132a20fc026858714ba295c3228ef1063618442998b210c4227542b482db04260ab4280834d06ae280c1a08bdd1eb603f430d80c319e210543fa80131a5a2012280c6090c320bfa1d7ca5b0b422654161804d14ba18442c38a570a6615a41098501075e280c56f89b703e626844aa4501932a17ec4ea8cfd05b618241aa8f3514aa332c2808d18875f296c2e082c3009a29742c38a57164218441ba82e7075e1a4418e8c62936f07dc4db8dd71f9936562fc85fb1331048637b86d50dca04826c4ca2906a628226c1cffd131136061038205004d308e2799010965f2cbc11f823718452cbe59d8235165d253e1ab866691c324341a9890287030a54116838085170a2c470898b03ee253a6b5c6b5094534264258d0e95bf0b0c192497b81323e0c73a8b5b15bd246e3238dde910707cc77242518bf60942234c6890e0612cc2348d09065d0e3e79e838e8d23030c6d141a383463c7233cc4750ba91546264897a825b120433c411d985611a461940419fea04b42db8fff004e041c08e81c9123601021f8c49d0792203a096cff5068e16dc10385510a9604b402385ef0d22220a1d9c3f1076514de2db8537040a153a436c1e310d935a62668c6d079212726aec7491f1e177a184cdbd0612203c73a4bf1886e2fc266dc5fb11d52fc67eb8e1709bd1e9e2fc87a6976303d4013438d89a62ec424e849f1cb20ba466d8bf1071931e636886cb0d821b741348c792011354e29e8d9c9aa33e4c31f4b07951e13a453c4adb8bf216a430549659ee629b21cac2e706ba25941ca460b8c16170c56d43f399ce0fcc22f4adb89e6369a436c1ed16cd20ee53c8c891d890c4641d831117d20ba4407431190763bec1738b06851714f4436421f8b82047a03fc07f00f60a2a098c6150eb604c4188821f15b51e1e3c38dbb01be118248dc10d123520ee53282e9101e20ea348c35d0d212ef65de849c9a9f1dd46a2c6cd0dbe35020acc159067d2c0e0128b029a8335d47bc90089a7b315408f4d37899a050c5d18ca09a63092c06240438086220a405c2e9101534a60fc82669a4713341d44bf3857e2fca16fc53d05bd34762d58eb8892f181c24b41d38152074a64fc199193d199e30386669083103c42041538322054a686c2bf14011a3e7708acf0d1d09c63238f1706ba09c47254cc991ae13ea187c30f1c952eae15f8268965714cc4d045298a6611fc74f4257975614a2021c04304ad2b5e0968e028753328424f849d07520e1a2fbc5f70be9203656b880d0ae10d6e0ae835b16623a7a43dce9f10f6128a2fbcb2b0865111e276844684af2d9c48a80af04ad093e12785f6998b191c31b4cb5996a3e3245ec5a1117909c613883de996b0b0c65a43a5874a355a660c587123d09ee2c38936808b011413d4cb5857e2542657c5ab0b5228aa59bc5ab166d236e2d685a911b525ee4bd8dae994b0dbc2944ca39946279c30589f4994718343078a8692bf16b42d5895e986f233c2758a9095a316845684c03919613ac546497b9cd625ea5fdc8cd09da29e23b9c5f90ee5272e60189ca85bf2fec16f468f8d1e031257ecfbf15f92e5e2308b9708bd2dde0618b768aab155c2aa8c36914b182431e88a50eed2d9e5b3828699132a3c2798a86990f2a442798a8886d30da41c944339e3613821c8c3910edd0ece21983b2990b2ecc63b82fd185d3196294852501c611cc2484c5b854e3c6261fc0891f6d2d4e61f841108162d4a12ac4f3122107c612a81f098a711c424a4c3f994a103c5af4bf383f2280202cc0590cf92f465e885570ab2321a5e8cc2b0aaa30d21fbc01307ed094e1358252975f033c0e14bab88e614925b4cc8117a22d1a2cacc8f1912165462940ab9aa202aa5abc0e109252d461ed8e62966308341d484e4960f3a5c1c487c8847308e442341219fce04846ba410f8a562cc206acc931cea0354083810f0f81292e1da8f00937f01fc03d8ed492b705741ad493b80fe01ec146491b838e2da2477c5b70c923322469c5a10e2d08367ea84e08093012410648bd8b5224c245cc5b5078e3f5a44ac1fb18a9224e0808e7491070a345ab828e90f7044408487c090db234c47081f9127521262fd8bce839b0d1c0e6467b819219ea405cedf16d9050e32381428047008c47743098a6a202a07dc30901f5211e0288d308f7f02a43df44419dbe1102420c02d1e75193602b864c907b034c6a2483583622eaa181cf0306051f2e5f387ca870f0e3421d80c10fbe0e1a3b8c06d1a451d5e0868ed68c333ec43d2404d809a1e1430c42d78c6218cc143427b84f60b5a3a9c3890be918663ab8753009a1864729888489af135c41047578ee21d4c02681450b1e160c72987568ee31d4c2c7804d0b0600fc72988f914961dc2410c6471b051fce2da8bf28f7710ac2cd4757912e13b448e4753809a15ac2c189be8c3717c478c8ed08c07057c2724601912a246c27588928bef0d04436414589923482026c14500990fbe1ea8d62828b3b7c2c681450a0a16dc7fa853313423ffc63681f31e22316c583858f187d05161f78ff102890fbe2c68619007e05141118e671c8220d442388491efe180c30d884f0ea505160a2858d007e18641118e670c020fbc41e8883117a21ec1608c8487df163401f8edf0c32088c73381450c02256c2fb89dd1286272445488b913a6)) (q (ReplayFast.packedGroup 6 0x2a3c7058bfa829324d40118a45028a23344b682bd029236340de8a8f099a26f40fb85fb110e280453c8bb91b7a25520a4c96d137a17ec5c186ee828b010450c8ff11c82008c7f881450c9231320a2cff1151e29e40b583b502922a542fc814482d7052454a85f91fe22a3c0e58a7902d605160a280a68397052424482b682d7052454a8a79076e39ec53541499fe205240e5816b008228641ad8e408397010450c8ff11c822d64583416b804629140208a19126a0b0c4de81f306522a642d08f1f0c5e0d3436a8c55023227d20a4c04114323fc40118e3a828b010450c809f88563d9a001c003020235d436586cd0dba1bbc0e58df6800702641a58cf9031a06cc001405d912635d2020c9bd004629141a980411ae23594365814f1976027a020c023148a0d4c0208df70dca052454786e11a0e212c6ba404180ba096c020896c80bb008c522835306f21bdc0b54041804629141a9805d0696051402086f70dca3f6c115c1b31a8101060118a4506a61df47c7804082d71df40118a4506a60de437786df2012053c0118a4506a6027a0a4c023148a1df440c8a86828b008c5228353137a1b2c65d86dd2012053c04fcf5d1aa101760118a4506a626f42fd88cd02421df402e8d75180a1b2c36686dd0dde40246c5816b0c5e3e4c2ed863c80bb04046a88d79191101067c9863c804726f4011809f153229e446688490e9216ac7c785df008227d42fd8bfb0c5e1b5402e8934813f0514011850d0b7226f4466804113ea0b6c1a388bd1a1e040473a87cd056d017611d8c548047008c0a2809f02922864125834700b9027e0118149143205141a3829b062e02b40608155038a027c429849304550c5e45b8887062e0dbc26b422b82922864011815517ba010411589f51f1e312c64e82fd179606bc72f431782922864110c15d0865008e0a48a19028a01044fa834d06be0d843048931152a16dc54c8f8f0b421e943ba8d3304422334241824115e626ec29588b70856221c18b802307d9120e0a48a19028a16dc4438f99018a120c23c8e5e890705247b38a18862f120c70f4221808227d430489bd0bf605141a388bd1a5505260a28149065216dc1a38221119a22f402089f5062e14362d08a98844326f454c804113ea17ec0a281490b6e221c2d08317044225ec5834149952a2a6402089f51f1e18241ab863d0eea1b7c6998e9d085613940a79009137905160a488cd12da01044fa814514f202244de893505a316b416843af8bf22fca0a2c14502922334547804113ea0a9454a89bd05b63e442fc896d0b5a13ac6a9864f1a0e0e6e3a382f4865317ec4de42a587aa16d46308e3501a905161528329028a0ada194c149054a348c2dd8e4685a337ac0fb86d10d822eaa152c14905a234dc1688a1912da05245fd82a515310c5e30483571f1e34aa168c96d1532169c4de85fb0c8e052402089f50682377c5fd82d082933fc40a442d18c9e341c6f58934854b26f42fd804113ea0b84776414992da01044fa8a991c8228647c780d98c120eba020c39b0c8e143450c82a5137a0b742fd81c9126a010418b834d01b225b43ab814f1aca0ca40f986e5029229e458385ab0c5d036616e81f71ce20afc2d68c78808324d44de850d14320ae402082c912da26dc54c4041854a0c6444383d101b20b443c28041056d0e6e152831903920d241cd89bd10760ae445b848914f22c1c2d58cbd1ab922de49a859114d520ee7f882a5937a17ec45b8a79107625b42d98bfb19d220ec4b6850d143226f416e82a490770c6445b8a790b560d1c4de85fb17f6221c3b287310caa2a3c4aa856b14d62a1c25d883a92ab2a54498c5871269243e0fb8f2c917b13ac6628a8e916f26f454c85c10b42143446685fb1f2634dc5478c8909d6369a286c3191c960d7449a8ec9061a22dc129850d024a2c7a286ce4b1d9222dc620850d1f1e0a6c6fc8b7b171e2fd40ae816f119914367258ec906ba143418648b786ba0c341c983690a1b04ac24f42a59ce224d204fc3df039e191c1a48f43031603642868a19116e0cf404f82a5044d22de1ef81cf0692062c32382810c6d14364de81cf069206240808d750da21b041ef818b01b23d0c15c86470a1a0a04663450d810625b404f85ad04d2377c7c88a9487bb24a449188b712520f7444b84eb0eea22f465e88ea87bb24a449183dd0e5632ec45b43dd9252248c27983dd123a3b1425d878512250f76494892309e6122448984bb116e1dec39883dd0a1922de7478930907f01344e844d586aa23d21c7c38f09a9205e2798b8d15891f8e2398ba08f8b15cc4bb46b180ee381a293c5650902149a311cb2714f10e563f183950f8a35644a0461b9b322bfa1cac9330f8a25aa18dc6130c8a0c6c1ca8d1e8c3313cc07e45bd8c22188a17fc60905fe3ec468d42b58a66184472886b101860ad46788b208123024440c456986ae16622a4c5a704863c346ba40fd81fa29642be890e81fb03f452b8587121d105615f89b681fb14cc20a89550b6e152407e883f08fd105648780fd0b5a26542fd8615057e07dc2c78a5d1c52287c1928a0305ce399c5248d0d116e0d1420a8c3b1d1a330a20ac4e919fa295207ec0fd0b7a275420a89550b5a243c15f89951bd63b3c3684415921e16dc29980fd0a923fd42c78a5d0c223d1c3e143af902e0d5c56a40fd921e) (ReplayFast.packedGroup 6 0x30bc0338c31083e04940708ba6824702346158c2f00ce30c42038150813730bc0468c2b00ce30c46688b2d080e30bc6688b2d021a263c5bc808d185611ec33086ab0e4a019c618803509fa1d342618ba70952048c61984dd17a61e3c5f0408d8e7630ba033c067006a04e4596809b16f203246178511186602346168465074210fc0c981830e21064e2168c2c8307197c69f408d811a060c673409b805200d40868139165a026c48a85b90326301c0168c2f0a3a1444226851b17c230cc616827f04ea033c0cb846500f2308460e82930471064e01a8029021a245404d85b90506146c617408d985e019c01a851d17c214446198139165a033c6158403005e0194046865a8307132401a415199a22cb2097c47b0192364208ac473005e30ac76f80530052033c0c9875d1a7e30f432d8bd10d2a19cc57d8291184e03141a881ab02a22f4a058cb2d00d211ec7d58b1f1abe2de2003c7030d120f940038114806b30bc01480b1030600d47e384de806b04bc6148183185a0e84058802907fa1344618810d122a2de401a843f07761bec38087030cca11ec596841b024a30ac7ab8ba6830702c40148182825f02c4014812f030711bc249412f825e107c59683fd016200a44378c2b093630c46168183186606d6239849283070e8c2548723018e2f840c18b78825f02c424640c7880e031a094c407095a031e584847a816310f4063813501622f82063c0c7093903ee02684c681f3013426240c79f2a30c421e84550796112c61680c7024a37cc6188c2b080a2e9c6188c2b01c312b407e40c796f22cb46f98c2b080e11ec32d86f9136102c6014813909362cb461480cf0162031c6298ef6818f033c058802f00ca197437e87b5077630ac1ce8df2816300bc1fe841900ca1894615408f8e7630aa033c49b1851012632f847a805300a46174033825e2e9a014c0e301b6037c6108b79165a00a411f8c56805300a461a80df165a03845f080db16f2038c6108033082230c40588b8700921cec2078c288093126c77b4033805230d40708be10066065c0ca8c330fda309a019c6610d561974334865b0d2a037c59680e117c2036c5bc80e31842031c0578033170e05bc10b8825037e19ec603825906ee307475481e1184e0c8c6828ddb17a500ce019808f0dce1272019c65d0cd2037c59680db16f2038c6108c2d01f630ac07c84131f5630a421f8e2b00ce00cc12c825d0a7a301c0248c1c81f330b407d80f9185503ee0478c310cb61c0c0148c3501be2cb402880db16f201cc0708be101c63084231813f0e6620f42548553184e379c61940f9985a023c33086ab0cba19a406f8b2d01c22f8406d8b7901c6308411f80f909fa2ebc1608e2b0e7630a207ccc31005230d41fc80fd0ac2189c48884bd1231023e0478c2d01f20c9a047c0e31842036c5bc80e117c2037c5968029186a02a40588b87035a023a07cc0e117c200a461a80a9018e038c61080db16f2037c59680b1170e1984355865b00a202b46b682970526309c60e80f9037e05940b48bd301ea3ac207cc0e305763082058c65d0cd205bc10b88250cf6301c12c82b1183902a60cb819518662bec613408f985619843558029186a037c596805101c22f8406d8b7901c63084063808f08c604746168afb09ba309c5e983771c1d023e32d8073107a309c57d8c33011b11a40948ba68053037c59680db16f200a406380a9011e3bdc032808f185611ac07c8c3301c6308414c80df165a014406d8b7900e603845f080c70cb60234339819117a5023e0478c3101f230cc0548c2901c6308414c80df165a014406d8b79005203845f080b1083233c4673839d185a119c21f8f4f085a2f4c389808d0ce2315c15f8e2a81f303845f0819701b62de406f8b2d08da038c61080a918520144439865f1c59023e0548c2901c6308414c80df165a014406d8b79005201cc0708be1018e10346be865b011e30cc23681970ce5023e06380e301be036c5bc80e117c202a46148b2d005210346be80fb0cba19a461080af011a2f4c0b4867b0116307412c8e3e811b1974334865b015230a40718c210532037c596805101b62de4014807301c22f84063825f107a19cc6138193174e03e4046843f03690236047808d04ba05947598c1c84bf119c0dac4dd185903ee33186530cba19a432f8c2105322cb40288f29180e00cc6e3825f087e05a41638c2d17a606d443984dd08da30ca054c0e318420a6406f8b2d00a2036c5bc802900e603845f080c70e7630ac23583291862101c6be865b0cba198c41e86730cd2194c613819103262f4c5d380a9180e371c12f81b51e520b1a054c0df01c2053407c80df01c202b4054858101f60c2c3e783ab03ca0002194c73b185611ac0718c210532037c59680db16f200a403980c7065208fc423432981c22f840cb83279866144445043178c1a0d542e18e76856f170431683270b321b942f2877d0f49096e3fc857f1c3d072e1a7800282930b0465b41458c221882020c1950ce5008e3cb8041143205241a18145197e008c3248e0b028b0ca454c8a79028a2fec70687291976010450c8023148a3d544fa82e70b8205247c987a50c760d342778c9709be09043dd416b9f2a206c3e54149828a23340a4862d12da008c52282c1137a05ac54a8f910a861afc3788c6a82d70514466814909d6))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4c6138dbb180e00dc01d842f0e2200240ed8373183900ee014807d0aea00cc01d4047806a2e1c0738033185a0e8c23180290e0a1c243878cef085e045c19780ed15ee0be46198bd3184e01f42ba803b86e63bd201ccba7185600cc6168035170e2cb40158039008e00ec09f4047965a1024615403980722cb40038ba71856006c5f084b3095a30cc618804707fa33646174047985e30ac0198c2d008e11544d88b7900921c4201cc035170e2cb45d380e7006630b4615846300362f846148ef7032600e461984ad034a30c42898e17185d011e00d8be10a2600a40da4007806a2e1c5d380e7006630b4615846300362f84014843d185e011c614843f16f2001c77b8193186611cc0a94039807237ec01dc7090e1633bc33280a31fc1001e01a8b8701ce00cc616846300362f8401d8399022604f40b28bd3186206641ff84ad1d46001c3404047974e30bc21e8c2b00362f84014804716f20194596841f00f630cc0ce806680f7145c7e3406780362f840328b2d027a30c42568035170e00cc6168fe10d261c2c202813e80cb00cc6168065025230c2032c01b00ce2f82023cba7185e10f40198c2d1856118c00d8be1006a2e1c4c7817f17a606640238c2119a22cb401580d100ca30c4033c41d1c29019620384ad00ca001c32d4047931e011c3d78e128063115c75d8e7e803700c400d404188e236b2018c4ef0066137a00dc033185a30cc00d8463185630bc054811b1851006e61780671862006c2088b2d00623344614403180ce30c4205801b806230d40458c27032a019c6188c33006630b403c8035170e00a400d8b2d0056033c6be80cd0cba198414b829d0cd21aac6108333018e06ac5bc8bd304de30bc0b380a50eda30a200dc031186a022c6138067186606cc01a802900f6023c00d829d00820cca047c067186630bc02b8c2b006a046c250407b9866019c0d980350196034c6178b79184201ec2b28041835e051a00dcc33006230d4240808b184e06540338c31006630b403c8035170e00a433b86750ce61bfc33486a5018e2de403d803b008205940b3809d17a610f40d580c5055630841bb81c309fa01bc6178ccd083e30ac00d8c28808306540198c2d00f219d433486730d4a031c5bc86770dfe350c02084fd184230bc4d5841f011e30a2063c195006a2e1c0b78c2f104a01040df825918420dd442f40318116309c0ca8033185a01e401a8b87054602a461480c716f200c40658c2f01920544066c0510199032661780a91852019c6188c330236101461540c7815230a4619802901920ff461784730eda263c22a80c68193022c61382a3032a00cc6168079006a2e1c0648b2d00a200ac06780cd8d2e35f2064c0a9185230cc0148c2f08e61db44c78455083e031e1a58ebb19a6123a054c067006a3df2047c033185a0e8401a8b8700720efc1dd8541087a0114603402f80a210340678697005d022e03381b3006a053401a8b87011630a46198033185a00a40478c35019a15d45bc807d087e145404dc0e917a5023e01a8b87011630a401c8c33036200a461784730d3a30740d98033185a0a7c047848700fa01ec5e981870fce2de43bf843f1e9d023e2ee8c20811730bc0a88c2f00ce30c40458407011d022e0678035170e00ac61981b1005230bc239869d183a35f432e866901362de40b7808b0cf6096461082a91c31026e32e8d390cb61acc32f80cf006a2e1c0158051036200a4239869d183a0d340198c2d00f61db44c785750fc6121c12c8165186a3bd41488c211ace1ac41248e91000a06440814067986600a4617847300ce02a424a40678136019a054c511185d026e20e8c2e80cf0ff40198c2d00ce30ac231805700f200d45c38029185230bc2398421165a033c61e8d3f1dbe2f4432d80a90ce60a4406281ab035e2f4c5d381670229019e0148c2f08fa14446cb4033820a30bc0d680c716f2019c5f08035170e05bc61780e1185200e4082809b087a00cc5968ef7025d031e0c18c2f00ce2f8404d810480cf041401480c716f230bc237844d00cd031e0708105027a031c1fe8ce71ded031e01a810501c22e1c0648bd302da04f45968c29007204bc21e80c6819301cc0828035170e04ac5d380e709ba30cc0ce8c2f03420a440d38c2b023a12cc36480c9027a2cb20d3c1ad0209064e19784b30d261c2c6fd40e1985e0414237841d01c1060e2268c2e82a7145c24941258052105a091ccd91865041601a849e81c3112c04d874f17c1031e01a8b8717a605b459680c9005230a40528c2f186211bc033c51d092500ce21e844b089a019c6148b790cd619a403980cb0d1a031c5e98ccf0065031e01a8b8701d2054a019c4dd1856015c01a8b87005230cc08e8197006619d47f08291174e069c3f7409b88de00a404d8b2d0842124204dc46f006a2e1c01480cf0136198435580c702ca05bc0828b78818f11bc014849309fa14440e081971865026e0678035170e00ac237802900ca0ff42484067806a2e1c21e844d0a462de2020c0d31b6500ce25484b3006630c2017c02f1af900d601a8067093900d60338c31021a00d427e8029011a30ac02b8c2f131e2de4039809b185a118c09180e1165a11ec06480c70cb6198425484ad0d5630cc5d384730a2e06bc5f08afd0f1e2f4c03e87df018a0d9c1488041184d0386091808d1856) (q (ReplayFast.packedGroup 6 0x17405884eb09e6181c78481030bf216a46d384970b8227cc7148a42820700fc54984bb0119039e2c380ec819715ec2758adb0b86017401f8553016204640b2832309e60a6c06585a11962182c5658a6519c62afc1f189b10e221bfc1dc83cb1571032e7848a9680bb15ac05884eb09e6032c25d808d0a0e1cb4366805d023d032e05880cb06a60d5c08c80e70eea3a3c51389dd1c5229b2073c0b10d9a017469980b10196046419180e71b05032e27580cb0ccd039e4cf8645063e05dc2de893d023e3b644cd40cb897224e2058c0e7019602c2073c17309d6040c06580e6820705940b7816d0206161c01f416d82da13ac27984bb0cce141c1ab872d19d604a44f040e79456287465785f90ea102c60b684eb02ca05d40588a1d0976023451740b182de14cc308832309fa191471480e70a9615344d080b10c6a2cc4566861b0bed05d6653816d82da15ac08c84eb14a612ec0468a7a82db046427584f314ea0bec2fc8adb19d6125c011872d13c6202c0b68a5282e70594191814d89a205320b7c60702de05cc52785c30af20a845298d7b143905ce0b784eb0af612ec0468a7682df23042bd88b482db12ec283415385b61d7c773415189d23832042c085037605e20a6cd210751051e0738f52827f17ec78f8ee50c5e0ae40f986e51fda0a1a047c15d011d04f644084cb093a2cc40ab815d0c8606040be86370aba03d4258881b1dbe329c05e83c90f82151c248876719fa02bc2f886110c2608a40f840558e2e1dd4377864f0db60d54681837b058a0152047c08f093904be47981bd111d04ae29c83b282533b7c1c641258b66111a089c6470225048e1128b02823b14ec58c411b8bfe328a08cc4bd0bb102d605a824e822f2c7429441158b5a395a089c0ad03a503b60768f6d01fd03b607685fb11c503b608289110206241444881bd01fa095427580ed1a2904164718103120a03fc65c84d511ea1364321810517fa3b9c0d986cb0a4a32ec76d410581fe136428f41038206338407f410389a603fe026891881d303a401f40ed8b42245a074c53d0445039e15a8d2d0b6e3ffa070ca2905822572069c5ab07de294a065c1bd012102ee01f88070612274c47a80bb1152032c2d585fb0e2e1d242c789df0afa276c30880d30fb22722069c9d30b560b0c42e85de819713a47f889d68177274c2d585fb09da1c5c37780bb0202032c2c789de819735ec44089c90626275a05dc9d30b5617ec276867f0e72193c68387170eea35d417b8d0f019627040f982d9128616dc1a180bb13b9032e2fd8fd103ee2c5a05dc5c91ea6276a01fc0cb13b200fc06589d9017638a451140cb819613bc05d8a23134a186452f40cb81961b2c65d8f4d14cd032e4cc850514d23b9c064c1011c71031e0ae876e817702ec4ec8913058631a453340bb807e32e405d403f807e29a2019c2c3006502ee4178a5f06ea031c06480bb019606f408c88ba8197365438b86ef1956244a064c2e714be210c27584e91176293408c815d1cbe3d9c1a28c51106a2dbc21b833f03da03fa063ca5f133236545038353182a22ec06384e9149a000c4ac82c1184603f2063cd95018d02ee1a6899901763c7a02ac2db168a1f4c6218cfb08da065c02a40c780f6244a058c6110f861532054c8e90b0e26bc05889b30b2202a2058c58f11d101161ab80448153329c4cb40a58bf616b43b240a3814616c40fe82c104d217ec05282f702de05d47bb40a58daa1b3431786ef02e608ba051c1fd0b6217ec35f86c50d82341c37982f7045e05c4317409f8d22382204dc901013e026c508409f815202946538a148137028c0548589142a026c74d809e814700fc50a80a90146329c50840a99202164450240a58b1e2402051c5871201027e4e189fb139632a44c1409b8ae6284a047c4e5089e2cc2046c5c1102d022e297877280f70b0c66a40698a6a153a033c3611e5501963d188df11a207f447c404986860a3c16b8097049a009a023c5c1013e3a7200dc2e11dda178400d404584860adc0f740418682092c1af833c80771f2c1e38bf080733fa42904037842a001a01ac5fb1c9900ce1a985c10c0e39da018c04d00570b3c65a820b072a1e5c1118c0b10160c82014ccbd023d006e2d3824305c215a2004c7c91e31001e00380371851001e01883fd006a2e1c0048b2d0056001c00d8be1006630b41d08c2f08e2210460380290cba11ec03480b116f23eac0c28e13008a375442d4029806a2e1c0048b2d006630b41d0803100560ff44208c0700362f8401486fd1a720eec21e843f16f2305c0b2817f01363a8a018c01b17c230bc01c8031024500e66178039006e30a40048b2d00362f84014840d1b3630c2018cc2f000e00e46788013006a2e1c0048b2d00362f84014803b1f9e11ec0688b79184200c4709831518f500ee0198c2d08ca00ec01b8c290742196c37c842c807730bc0038029008100e60038471185d00de04680068013001c0928009006a1292004c01b027a2f82003c035093e006c5f0812b1856006c5f08ba70072001c256813d1861001e6158033185a0e8c2318ba7000e011c1f580090aa60a6a004cc2b006630b41d18463174e001c02383eb00121a2c3878ef3085d00260198c2d18562e9c0038047027e0ff41d18463007200d45c380e700ae01e40148117065e03b457b82f91866) (ReplayFast.packedGroup 6 0x180c5f8416b8262007c1a185b916922fe426f816d02ea05ac3d48871037a13ac71e86a30e6a142a0bac343026216e45a48bf909be10dc038817482db0d0c09885b916922fe426f843700e205b40bac5fd0c0a110c0b7c1510eaa1d4a0b6c4df17f204c41a185b9169205ac43884f310c505ae21b8131068616e45a4807900ee2bcc1a687cb02a3025c2dc8f091a220f5c3df8b968263007c00a807900ee20dc3d6813109d613b443a885910d2181c0ba87e111122bcc1a68353104613340b54131826217ec3fd410989922ef200fcff11eda01e403b8889003e1bbc699859a803f3db400f88110212208c00a8837021a2e4a084c0151eda20dc3fd85fb02121f8443a807500ee1e0c0b68af90dbe1b7408081f30dde209c0a88858822301cc03b818282133db403a80770ff63a644118af903ee1f4200fcf6d0ff63db443a8071003e1f840b78823030a13a442c80990fba2dcc0ae8111021204a20c2cf6d0bf601e403b888915a621f41f788590b4a39120b7cf6d002a20dc2fd807503960d3c36988590dba054200fcf6d002a20dc039807702de007c36841838b5a1aa20c0c59d0bc218ba0bbc8130f061fa20b9cfb90fd104960a28442803f1b0408a4015803e0054087c4cb19c100560b987ad03021f84444801f02ee21f42d0801500ea01e403980771c8e1fec4118ae50dc61b0438c8739024a099c087859c83030054679801e82ef0054444801f02ee33cc3f041779c861d1436285a302ee1f4200ac88902e61eb400f86470c6a1fec35384ed10b232fc6ef87e1002a21f20bbc07300ee34a20b9c8890ff605cc1a6807900ee05dc43e8e430e8a1b943c1882306ba20443048af282ef05dc00f8647017905de3f0817591121f443fd85a700e601dc0fb81750d76099a0bac07900ee1a0a00ac07300ee390c737801482e71fec00f817316821f442c3887c82e705cc411801f07be0ae403980770fc21f440fb8eab05b21e620b9c7830dc61ce403b80790b3622220b7cdeb0fa105b67368782803f35ec00f416989d613a43cd401f80f201dc3fd8889003e208c3c181639d0a1b8a00fc88902c61eb41a488751c822c3c408860902ba01d403c807300ee17040b38af310b20d3404c8f67067a007c5b8416780f201cc03b845d0e2a166a0b1c7fb10ea13ac2fd813180f201dc56e8888824b0ed403c807300ee005443e812507aa2162097c36306c904a6013875513f90466688820e820718bc68786d505ba0bdc48181f7129503c656883ef200103be2818c1a81cb1e7419d40df8452030c0cf40cd855a192c14340cb88b234bc5a940b78b523d12058c4bb0ccd02ae2d68034810f0afc61f40858bf2336a02ecd150eb206cc25c818f094a020c52540598b06008a02bc0b7071204b2029c12f11ed00be07682bf1ebd00a616d8f7106aa3cd411682fe800b13ac279860709fa003c21e85ab005201742e185c50b8e015c68e8d610ec61d9424b8d1509760d6436e86a10e3606ec3fb8053000a053c0b4845d0856139a002c4f309d6003c2d580571a3a1d9438d86a109720014224817b076a0404250400589e613ac00785ab09fa181c21e802900ba17142e380571a3a358424b8d1506b21d8c36e87650e3606ec3fb85c309761a84029802f0e2e1c7c1a9864f02ca0c8c04380890cde03340028059010a02ac25380b11c4a2c346668bd681632f0c6668b04815712dc1d285ec810b13cc68e84bb0b8e170c30385eb05c612dc1cf864d014d016624c82e501e100be0b28323005e02240b48bdb1c4a2f24002c19b0ca21ae400280ef048e0cb2017c43d08922dfc017839916c1014e21e8165064612fc450805309f611e423e805902d211241da802f073e2df41cc8b5480b301640428e2517b22d745ea4085978a2d745df4059895a19445ea80e502c5014e21e81ab035e01645cf80531a1619440bd800501de0224284405982ca059c0b48c9f170224545b54057801e10f42d5805d0b8e171427e860709e613ac01480ab097e02140dd81b700ae388c27d8ab7035606bc1ab8aa7193e2a9202bc47908fa2b0455d807900ae0e8c02c408589fa02ac007843d097e178c2d5805d0b8e17142e1860709e613ac014850b15561cb4397872b0dd21a6c3868721197611e423e87f70c7e2f345608abb06b2015c1d184310e221c4c383868d0cfa0f9c04284bb1a9212d2055c00f087a16ac02e85c70b8a170c27e860709e613ac0148ac7091a0ff40558aad16ae11c42378abd15860e8c6d58732815713f424683fd037606dc055847108de2af456183a300f2355a055c48d07fa124c75e80df01b62acc54d8aa100a211ec32f887280bb046427584f30c0e13f45628da7102e1de43bd85f90976195c39885df0a1601745658ac700da11d42ea84930aa6037c54d8791047e164c331405d82ca12fc4508ac9090213ec0d58aa702ce05a45518915153d00a62e08da7005212fc0558ac880532b2c3b88ac6801f032c058811909d6059419184f30c0e13f45328ee3005217e42d48d611b4e125c1a683530b82003c7bd8129139d003e4fb8a4706220c64174800f02622ee2014c05d0162046401489330b2237bc01f402980ba02c427584f31e1200fc25d808d0a0e199c3968353147e05dc4b480288197032c02e80b1023213ac011816d10321dd46758f09020505b606581190046))) (q (ReplayFast.packedGroup 6 0x257202ac075145217ec02a812102f2294c0a88165022d05e62d58eea82cb133449c822282a3015403a8a2902421df47d2802302a200fc29980ed128a2b7a08bc4eb14c5015650480e9030217ec03a8a2901da045c02a8a6316261bbc189411781da05e44ae816513be15f408b802280ab05e44ae884d00a905e62fd80751452096416080390146298c01f810514020a94529416580ea17ec514816512ba00e4531818101c21334051803f1272294c2768d0282cb01d45148165007e0d5465480fe82cb0d0c0b2884d0b6e05e45318011899a24e408a8011049a08145b34179830201d451485fb16261bbc18980fe80eb01d4504817912ba267c0c98a6c80eb05e44ae85ad133e01d445f8341031213ac2768a6314a6246c01f8a6d01fa07f42e0852f0c0e150c39f877700e701cc2cb418982f225742d6899f1d021b040ca818913bd06560bc895d133e392c120890f01d905e611181791682298a0bcca6d00ea22fc275899f0bf6234c3ba8e8f01f901d67f88075141239040bc8e5e80eb3fc4531899f01da29b411183ef14a6170403a4193882a03fa0c8c60906ae35144224189806a03fa0c2cfd901fd060e5988d6282f711e437440d38b52034c01f417981fa05e417389df0c1e13bc0c0818314c605ec0ae8f671efe01040e687f910ae294c274808d14d9060e0c08347133e191c3fa8fdf007e29b452985c11e9a14bc39e8775085621247b388be82f3267c07e8347109a13bc46b81830c8e13dc3fa8179007e181c1a6835d0c7e277c3ba86cd112a03b20c1c181068e235c07e84ef044205ea0c0c5a114d905ee4cf88bf0bf6298c275896482f30d0c19c81131a6105d60de888c819316ac68a40b98aaa02e201bc937006e27da05dc0bb12e102960bb8a8502f62a0405285b71ffe0324102886102ea31b453e417582ea29bc2d280c903e626a42fd84e90c9e341c2698c5516462792064c0a502f62a04430818107b603240bc88c5069616dc0b78ff50c6e187c3b3417982f62a040bc8a35135217ec0ba8a6f014a21847fa89a119fe2a1453e85a508a212e408a418182f62a0479380a4819305ec54080a509a603244d0417582f61fcc54040a582f228d44b080a502ee32e44f28925135207dc0a440a582ee25840ba88c5030227940bc8a35124a0af44d481f705b637c47d080a5069a2834120805e830306044924175924a05d44f28181933a164407e417582f228d453e81bd02ea26a20bdc587124905e66bd80230b1e24920bbc04d004505d66f58e871b1905ce3088cfc82e316b40fb8ee482df0f24034416d9e2e05ae7f8864882d30b641cd4055840a35a200ac01500a9059e00a840082ab00543394131802a1d02082c10503ee267a092c379145101d62d584e900e903362e880cc822b0fc424f411196ee388a064c5ef0c4d021e0fb8086814b3a9c65940398b5a06f401c4079875a0ec42b84077951624a410a89e880cf0d2405f836102aa019c0c4818b044e3ad45ee40759dca32f43a4823b0bbd01ce5ff863a80732c4c7ba401f934e229c0448940802f2c6c2cb4015809a005c00a87bd002e00543f4801f100600e43eb807305a1007e098801f002a005c03a8073197220b42758077019205ea03bc01f002a005c0988cb9105a13ac3f486a1002a00e400b80a50fad005e01c80170f62007c01c801700ee1f6c71e86a10dea0c4a03bc1310c86005c01c8cb909b21f543d882c302620c5c0924017803e01e40888077036606f43e387b702621364321852509de1ecc4408101002d01de160801f1bca01d403980770d361af40bc862d04c9044600f807500e601dc15e811102ce099431681790d421bd46c64111822207dc00f81bd015204c4321811103e607dc0fc84d90cda39f43f84111803e044408a41678d821bcc6c64115857a01cc03b82610d821bcc03c8e330fc901e600f813100e601dc08a86c30d4238f40b38169022201e20b4c13103ee01e20b3ccb90f8d04462fd82c100e601dc08a86c10de60dfc35f8d0705ee05c40884079997202a200fc01f002a1e5401c878d00f201cc03b81150d761ca42cd87a882c717e42eb41518bf22b82038c4ed1c1900e6038801f00f201dc01c81510f52058c0b3415180ea01e403b84eb02a238f434f86990e721b742cd832b103d054600a807500ee204c41985a102e500e603881510071059e00f801500ea01dc3c9832b0f29054603c80770b361d143728151002a05da0a8c07900ee166c39c87790e8a1b94098807506563d5404d8cb90ffd00e600a8071026201d403b881f106621c419583530dca218c3be86070c7e13bc265803880e304c400f834300e205440b381690f52215443884ed0d4e2d220b4c3430262007c03c80770b361d0c39c871b0ef23d540b4816b0f3e190c3fa87a10b0e1e2a0b5c07900e613b422241698262214465c880882cf05a40b685a102ce05ac3cd416d8f52215471e8e370fed05ae03c80771c7a1a7c3518739030105460388015106620a400a801f0f2a13b403c807300ee166c3a1871b088901c61a18131003e005403c80770b722d24038882d0f2a20cc27585a10b361ce474087e880e305ac0388131068616e45a482ef02c2235c219407182d604c47ef83430b722d2400a807100f201dc0b6815102521f2c26e83350fda20d462c816f0b86110a0b6c437078a) (q (ReplayFast.packedGroup 6 0x17ec0a88a7b09d2043402e41519732003a0a3c04d1436233c0a38a91000a2a220a3c00f1b9e348a007c04d02ce01340078937018f16447298002801f003c063804d152213a41f78a7a818f013408f896f018e051c50d400f809a0544467811f018e286c4b78dd91d021b040078a7b010e24da007c04d119e10f449c84cd001d054602688cf09da30dc7058a7a818f01340a88a91068225bc08f85fb02ca07dc0b6891b14f6343446788ff161e27dc1688083018d05b6026816784f600620b2c04d126d0546026834102a20d7418c8d550c2a0556011857d126d054608f804d13ee24dc02684fd1c8230dc055896e8293047c01cc5fb0071051e0b88936827f0134078400f809a2a440078a88827b01342e0896e80d316d41e38068825f040464841259ad617d2090c3b51f35045e22f846108de2e8c28d8f40820b2c44453406781761512027cb3109450066082804f00322902027c8cb022e25ac02781051482050c26689b90bf6019c24e8ca1076a112c43c8a74822f013c0828a4100ce285c4dc82dd10fe0d1c32a831913e235e408082f3109e1b2a027ca83151a019c50b804f000a232a089c101022d019e541860716ca2a5c027806718062a342798ad11e95029e0a78b7480cf04145208341009e232c43f8cc515a226e442581430caa133418c849d13e2114c0ea8a74809f00640828a4080333fc40278b9916ca29d417d81c90032285c0ae8756803300640538a8c809f013c7208a16809f25ac4dc8125152d00660e78647022639540338a970b8221fc1ba8121025e27c44dc82db069a140409e801906be013c6528422827b191c43f82cb070609f4293893304623042097c647039e0f7c73482cb0502320c12b412194820484520896b13722a5c5878a17024b1054499412184e2044e50b8a970692073c4dc819113e2170443f811309de13dc27c8a830596181c1ef863b069a353a089c6b7159e04841ef811305921a3a090c12f0916108a08bcd251aea053c365865909c104262fd8762814f13a408b84b91a3a13bc26f842b014e0ed408484a2822f127c084c101167a26e2082c93302120dd40188105069a0d5408b89f0820b04146bb411785ce24cc16183430672090454b8ad10b8215f40118615022e1d242ef41179a6626ec29585f482130dd44e2810506ea27146bb4105952e1bb465d87a50c0e2a0a07fc2e71d2903f607e80ff146503f648380fd194e018a07fc587120d03f60268a3681db09447a2806481d720fc63b40e98b6a24fa073c3f308e23b02070c0550005034e5b4800281770f241ed875a806717ec019408f8af6000a03acb890211018e2c8800280bf0d140e28b4280b7161400140338066005202cc6cb0d9a32ec377805b0c7901562bd858d0045011e0dc8154808b15cc02c403f8b82286a017c3530ed100a64518bc715b1000e0018029021e00bc0148173000500be02f8a25007e000c014864300be132c01785fd0c26127c4ed810106aa3b9c36586cd19761bbc31f837b09de06cc801402f805e000a01fc00300be266c308802f99fa00a60148f6f000500a60018d7b008a28840238029007e22c427580fd09e617e44e486090b52369c2e08a26805300bc00181470051011e7b68002808b011401480ed06aa00bc1618d7718d21bbc3668587007e3d4c0f98d3c808b03b42c380ba8053000c6bd805f1336017c07e89db14c22894279802901d900ce2fc862f0daa1c5c3ba86d90c0a14b41368b451dce0d5418087d30ed2340c07585cd0b9612bc0b3402f806600bc318800301da15f4070899a806700bc08f802f12e201544c486350c6200cc01f87f5127a0b046344033805e25c402a802f13123d543ba8d330bf200cc63482c1127a16e44c98bcf008e227a019c0ed005e01544c48981023e00cc07e402f81ce015401786310006011405d80ed0afa038451240458c6a039c01f8055005e289c31887f5129a17ec2cf82db008a27e403a80e7007e16d402a802f143a000c27484ed1442018c458402f8c6a000c073803f0b6a18c43fa802f011e13a427680d312ae04f444d40d381da000c073863103ee05243a580ba811f18d431880e7007e1fd400185b514a2254c1608c69017603b42be80e8805f18d400180e7007e015431887f50b6a17ec2cf862f00561bdc05d80ed005e01ec6558d7703660d34069857d011e03a652780e1863a16f2069c0030c2618d431887f512920c746aa408f8bf6167c31a864f1a0e19fc36081f71ce2243c043826904a20b64120808302020ce40c788ac80eb00d407640638996023a02fc57d01d901566bd8003809a267c00180e8805717ec5f680148007015445f80d300ea28a4015834b0b6e017c0018a091b1204fa001c055117e000c0ae818280bf000c52984e914c601547f888be8057000c5298055117e034c03a8a290bf6257402f8101005606cc11786ef0d9a1c5c2748a6300c628240828d708057017c080807501c225740158055117e01d45148f2f064a282202fc07501c2257402a88bf01a63cdc17b86d10d9a1b043778263024a3624120834d00bd00ae0fb80fe8007015445f8003141201d45148117007e00ac0ae87dd10ae29b408081b3008e1cfc3a28d070dee3b9c1bd8b0b13bd00ae08b80750055045e03a8055117e000c50485b502d9000e02a88bf00ea28a41a98003030a) (ReplayFast.packedGroup 6 0xd5459740b986aa02e202cc1f9083a0f3c10b8059021e0892117ca3d0afa2422112c9b50afa23aa087c5870ae623b202cc7971b7217f402c88810202043c3218225045e1b2c773422f8afa043c65d8279121108966ad8a3c80b32204080810f0b0e15cc02c421783f20f3c3cb8db90c26082610488fb0b0e27ba104c57d0ae623e20fcc0e1021e33f444085fd0c2604040fc808f00c623ea0fcc08f00c60166476890b1dce0d5402c400b843e002a035c3fd00d503e61fe80f881f70ff407d40038812000a0f5c40d000507162028002836f162c00141ad881e000a0d3c40b0005068e2088002832712ec00140e5868203920acc3c91bb902ee1a28158801300240f5409189fe325202ec3430345006e442819300ba006c10f809101fe06ba048c0db0686072c2db8091001e33140da823918d102460f680a909d2205c2c884b906da000a02ec1b30326072c69a81a7015213a40488347017607b427980b106ae06bc2748785063204342468ab500b902c60588c4f000502ee0d380a9017606ca048c0a9036606d447780f1037a02420d3cff1034d06ae46a8176834f348c0c9ce0b042e02565ad8e75012a203a048c09103d903666f780030b0a369400c400b801e06cc06c81af0016006e0c981768017036c2c380190016006c00741938afa036a00dc0a90366006c05dc19301e1006e13180a9043e06cc00d81af034e036c05d857d02ed02ee182801916a23b7c74a82e905d602ec1048804834f015427481490395006e1708357056e006a0d2c4e9033d064e00281ec82f308bc554828882db17ec00f8a9e822726ec74687a481c7021c06640c79d1e003a05ac03502e1015602a8edf032602d417480c717d231b2063c16d1a46015205ac16d018e13b40e581c90c0e01540e780b502f20d5c0898d78816b05b406384ed02e205b406384ed0396073c16d80551af2040417986cb0d9a32ec37780b51eca070a05ac4cd1036127476f8647068220840e889a509622cc42778d1b069a0e5c63280e3090a0f0405a8b6c818f01540df80c704c200620d0c587003105ae0b580188333185472d416d9bde000c0b683e0832701543cb8e5301c105e60c884ed02f1061680785331926360407b8e7482db0f547cd8055844a37bc001816d1cce01520b6c019044a05ae6f7805a812b16e46f7843716e60f1426f809519ae3f5a065c0cb000505a616e82db0309059607e81f903de052c0f8415985de0562019c04f0066033208fc04f02e6125c0aa41058ea2000a05ec4e9092d028e080805c801f068400781ad020a028c0c9901105860592051c0bd014605b42db800f034a39543248011868616dc0084105817a028c0b685b7034a097c08283430021041627784e1029e097c08f800f035a064c1a980bd02da34944498d22817b028c0b6800f02d602f2051c169036e028c0e28199001e06b4160811f0bf60414500416982d2000c2c8816482d3069c00c826f001e06b40cc82c106f21bb465d8ae902ee1bbc36680a3079e32b408f81f3064a05a41578192834f09bc00781ad03320b041bc86ed19762ba40bb86ef0d9a028c0e281a50f4e069c2c2800300ea3244174810110ce06aa137c00f035a0d540d583531616064a051c0a3036e05266f780030b0a0fbc00c40a38292069c2668199001e06b408f80a3127200620a4c199001e05240d6410583ee0592026c04d020909b60268cc08033013400c403f809a00fa00fc04d003d040e026810284d301341ca4267809a2382132c04d0c45098e0268fca84c301346fa425f809a321a12ec04d05bd095e026895e84ab013465a424f809a3e3a124c04d1889090e02682fa847301347ce422d809a3eca113c04d1bb1089602688c2844301345684217809a1ff210ac04d10d5083e0268864840b013441c41f9809a279a0f8c04d141d07be0268a7e83db01344d641d5809a27fa0e9c04d1475073e02689e2839701344d341c9809a29c20e2c04d14f5070e0268a308383013453941bf809a22620ddc04d119106e6026889c836f013446741b5809a26420d9c04d130d06be026897c835b013452341ab809a27da0d3c04d15210696026888a83430134544419f809a24b20cec04d12cd066e0268950833301344b74195809a27b20c9c04d143506460268a0a831301344a54185809a271a0c1c04d128d060602688b282f301344574173809a240a0b8c04d123d059e026896282ab01344934151809a25020a3c04d11b903c602688a681b7013447840cd809a2432027c04d11f900ee02688c6806f01344554023809a4002007c04d02ce03c400780370046256c2e7815d039a0d1c2b68440804703c401d80ff009a008c007803b023e0d1c2db8cc5152200dc53d84e90bf6193c683853301e227dc7a28c55020207cc0278aeb02de2d9c1b987ca807701340aa4037809a003c08f889300460fbc1a385b7198a30dc2fd864f1a0e00ec5944023809a167c80080f115a200ec00783471bbe24dc01b8385019a15f401140cd966a14cc57680cc806f01340788ad12002003c1a3859f198a2a4431680370a662bb459a8a89000602c41a680cd8f9622e41e38f830256036c6d84037809a003c1a38023019a00da01dc00f01e231040af8e4b049a0d741a38cc5063200ec1038aed07b235cc56b40f1809a003c1a381471fe203c4548811f190e)))) (q (q (ReplayFast.packedGroup 6 0x5e0e481050381002e00b8797001616dc7ff847719c6137a00bc797001603841e785371bde16dc1a384a30fea005c63a800d10f6010a00bc797001603841e784a31bde008c127800f0a6e07cc1038017041a01f45d84017820205dc29887970016006c0ac842b002d007602b81ca80171e5c0708e5302ee00743cb80e1079e093c00584f4803b15f40a3400b82ee003c2988e35003a34b40f980e11bde095c3cb83cf0946344440a81011b26185c725800b00fe09442a484e90135027606d8ee502e501a6034819c812702fc68b406989e6059a01ac1b9006a06fa02bc3e9016a073a01bc177049e3aba017c3530c5e00bc36a86e5045500d602a8035006d013e2d581c0809326fc6f481e7043a2072012cce708b6039c246401386360d0c600800d002603fc725824d0231004e18d8e4b049a0d741a18c0106323b24186800d04a6344408c83691fde0c0a006c01100260d841a1815f067a003c0608241015a03942f9800d00aa139421589a115a60062009c011001a0d0c01280af01860b241af824b1ba60a1404e80130876137c27d864703a23caa012c00d0022006c01285f10be6015c02482e70046013c78c80690226024c06b80c48227008c2f985f10596316c03480d78bf6015426f84ef025a046a034c019001e01542158d9f17c615c41278bc080af035c02b80690045035e0098025001a01a404980c5013a10e4089828480d301a409440938022388400785f30be200341a18023009e006404982d7050a035c1cb81a909ca13842158be309de32c44e681768127003402a8241066e024a02bc0130022009400d82e705de17c400682cb087217ec02a84df09de015c08dc11b049e369a094c02505de0b9c2f88011068616e40248013086e139426f8337050e0b2c02b879680933f7c2dc82ef06861d54024809705960a3421a8113866e1392027c5f31341009600d800f004a2cac00c852f0b42170400885fb001a01541a18e810b0e1c5c18287390eea09040898e4b0c12013a019c0550376016401d4025801e00340bb8045003216dc30285c10686023c7fa83cd1e4e0f4c1e18b6702c2090419d8aef0b7d00460088019001e088401982e70b8214bc2fc800d00aa0d0c12c8323003619fc3b187170c9e2f04182873919761bbc68382410226325c2f38607069a0bc407e820f0c823c7c1bd81db08ca0b140124033802208840088019001a015400d85870065004600d800d0bf601541a1800f0252004438b876305ce03fc3ba87290b9205da094c5a1001d004600d800d00aa17ec38b87750686003c7c287f50c921e941a68be70021042e2f482d90bce044a045c08b001d000e5788003172903ae1b580ea80af030c78c8056817724ec4368026816738d480740ab8b56064204cc171039606440678ee480ff0fa40b881cb082a064203cc1950156067a02fc4e109ca127427b8ea480bb3fc4020c00d1c8100960cb8684801b3fc41a2815d001a16e404c8c510c920e4403f805e801b0104006801904ba003c0ae84e509c2009421584ef033101060ae83450c923954020833d04ee062c272817b09c10106006801904ba05741a2834d0082093413b83310316063402e84e5001e10ac67b81770c2a3c547a4843b1fca042c6764041869a003c0ae8345067e17c42f982e709ca13842158be300f21d8467b82b30ae205da012c041068a310427284e117c6367c7a48479004a14e464d8cc880bf026402f815d10ae01040e6825b018a10d4271409389ca10ac5694079868a0cfc19e81b11d150036059800d001e04fc1a2815d1cbe1fd4277864909f213dc28c8f430316024c062824b01760cfc19e81290be21fb415984e5085601e40ccccb102ed02ce0ae8e5f016611e427240b39cbe3fc40ae8041039a02cc1a280c501ca1e74374805f0be60bbc176833d1e8609cc27287ab1d3d04761748b6c821f10ac22240f382d20bca05cc00b02a100267b783c907b60f3c05c86110a663b7c67887c30186002205cc6110a66159c2fa4047808e027c3088cfd01e5027e08783d5079e03cc04f8b410eda0ed41e880630171027e023810f0a660f241e780f31dbe027c190819918d9027e08783cf07aa027c66883c901e63b7c2668c6d1fea095462f81a31671043e00c85f901e60ed402d85871bde043c136814710f23fc40df410f81e63fc402380f30032016c209801b1dbe2db408e805b1bde161c2fc826d04c2013c73c8d791a0e34ea079c0f30dce2edc26f40f388e611bc26f40cf803207ec00d8268817305c40a380db19ba06fa02cc193102d011e0238177011e011c1084051879e15ba023c04700a2161c2b98f6f11f50146023805900a20f3c05c857d1bde24a459b891d010a170c2e9892281733dbc4f7405180b20142023c059008e0146031848d07aa15da023c05907ea107c20e83cf017215cc2c38ce105f237bc75f806d06e23b7c08785c50bba171c48582f906aa03cc3e987770efa1b6c37b81f506fa011c65b81310601011e02880cf00d6196c02380a883eb2d342128b3a81e713bc05280f3071d043e2b9858719c20be475f806d06e219e4087890b168a1dd405487a71345043e2d485730bf20b6c08783551a2638bc4528c99169e07d40ff82bb0d5d043e6708a2d1472174c07e40b999c20be46f78ebf00da0dc4117867905f2384411480b9125e) (q (ReplayFast.packedGroup 6 0x3ac23f84a2802f002c0078011021a126c083813b0272034c67386c6801f002c00b800f0026070a007c0170016003c27481d3033600647f88180801f003c00b800b033600640c080fd0c0e16cc0da85fb1e9613bc02e84e1014e075200cc00b0b6606d42768e810d82038a00bc031001a005c12b803300aa00641f481cb003a17ec084802b0322261461d8cbb039e03fc31c8264803300bc018800d002e095c729803300aa00640448025003d00be0198055037203c42fd802e803300c4006801704ae394c019805500320544012c01d005606240c180ff01c100661608031001a005c12b8e530066028402a800b003204847804019953e2a7441882cc802f00340198055004a00c400c800f006a05dc12b803300aa00342fd867f0c5e1c6436a8607002e0f3c6568ae709450066019801902cd00d60188257006601542a98605006a003c1278531021232ec3948072806b01540f680a901e213cc0de8edd1eb100ce019800d006a056c01c863517ed00e601a815700623fc401d810d0946063c77f80388077002c0068ff1006a055c0be817f0946014437581c70072030c169825518b900e60068eb709f6137a01ac0310066003427084e5041a10e4278816f093a18d46e48f071fe22282019cd2d0062043424f803302b63f9427284791b92061c7cb8d79114100ce006810d094601741e7849f1a2207cc0188edf0016009c12a82cf0066077c7f8848d184a317411b8141167d00ce0a381730066036a018c00d07aa358c02a800d044e39d408089390062035409d813503e609440a880a901e206f40bc40319c160032017c035130900660f681ef007200ea009cdef001a023c7338176801b05ac121800d0446004c3c280548027002c00882230062004c04d812f0081004e0188013003217e4017807b033d00be00980190bf2010c1a5802f0035010e1118ee907823244005801102d60e1a020c031003217e431786d500160044111816b0f72026c6488ee9078215cc0bb838704463ba41e084c91036002c0088bb500361f240794031801600440b580190bf200c40c881f1007e174a018c4fd002600642fc87631976002c0088223103208540228785023a059401d40138016004c00881d5036a010402a801902d6070c2d785f900610106005801300220754020816b008606d42648019040a147c02f8075029e15cc692817705d220fa021c00b019a06dc00c4041801603f40e984f302d6070c27480130022075400c85af0c0e17e40da81631ac21b546b881fb04cd004e00c800b02d6070c0cd801300ba075402081d309d2058c36a8b85036901067f880138016066c00c816b002500d62e0800e806735c43658cbb05ba0d4c5718af5029e05543038f5d0c7d00c616e800b01fa343c080849f003a12e474181d2803b0b7468440138302070c1d780cc801b00c4005c00b0286133404f849c8017002c3c2800b001a0532005c00d0026002c0198035003a02e40b4804100aa089c2fd862f0daa003c251810105ea041c0f986c7201e10ac00c8bc103fa04f200ec0350066004c12b848d014205b400e4035801a004c019803502920134027814f008607240e081cf1ade361c5f74043801a0134316862b002613a40218195033a0d5c6b281f700d9013e6b183490d9d013604d84e9032100d66b1803500830f541114035801a004c01a80130066095c6b183b5001a015c780808307a100d62fd8b6503da02a40d981af06ae02c2019c03300aa2e64031806c806700340098033049200d404a8220806b013c05585ab0392073c0c9894e80670034009801b02d217ec005862f0daa00cc00c85330b6e0bc40f9854a8067006c2fd800d0026161c03e400d8082015401a80331bde16e4766804d001a137c0f988a119ae34046e5801904420ed4045404d806610dc01a8033068210d46f785b91d9a01343aa8cc9001a13840b08d81044501362dc8def07ae025c08b8d11051d00ce011800f006a006c1a080130bf6010402a87630e521c5c3ba862f0daa3e142e0810b1dbe369c27784df09c20584006842b03e63a7417a801902023fbc6c0401784ae015400b85c10066369c277806909be02240874035809a095c01a404d809a17bc06c404d844e00d46f78223006a002c80781e30e6e39d201ac04100aa004c00e85fb16ca009605481ed001e087c046805909720db200ec055003a009401a81ed0152087c2e9403580aa1c5c3ba862f0d8a01e401a8087018e0552012c167033a04f42e94013801618540128013061d0096012804d0b6e02e42da800f00fe167c00586150bf6040c08084a31dbe019c639407f80fe01b427480a9013610540ce404d82d60064012804d0b0e01b2026cb650c6a167c04c81a101b605540cf8173013a13cc59e80a3009901b60d28170809b0064067804c804b0c64012800b0c2a01b404084df01262edc240800f1a9a1652040c00b015a020408e822280db0ba430a848d097e01b475f8e2709be138407a808108de1fbc3ef8e1d0dae3c4c75e86b50726106409283071fed02b646a800a804b002c30a8def1d9a05ac299900f07aa00943c3831901a602b40c28b5b025620347498494815b0f54005900f0c2a02cc0748ba8809b01340aa819f000a05ca02cc1ed00b202a203ec11f033d015e0e481c1039e125c0c8404383da02a40d980bd035d) (ReplayFast.packedGroup 5 0x8fc035831d0266043432d86610cc615745f286b30e4a194c6e88053048e091407d80f9058e183c2d0814b02a6223200bc23f002d0076005831d000d005e00584cf00c2001c2148427063a006400183c1000e005c06f8de319c60fec5bb8c49189618e461c40178016133c01e8ca71bde18447c08de10c6218cc59b8107021a02ec002860101d9005601681d90702080405b82028007002c00184cf093d000e003801d000600545c580190d2237b2001c007172a000c0e28016802b001c00a801d972206b40d38af1002f05045cd4015977617745ce401380320442002c0051119001e00580150016007c702800b003e3c3c0058019003e1e24091801d1a9617445d98007002631742878d850d22323c7c584fb0aae321400b8c8c8027002c00f85dd191e136c1fd8c8b19021564009401d8016006400f84db1c0a2c8c00e81f302461744003802318ba08d42ee8c8f07f632042ac88ed1216344c47d40238016006400f8e0509b62c8c00e85d1000e189c2f882cf0a1e09ac6c28c8f19ea363c2ab83bd18ed00760058015803e136c31486310c4e17bc59188771916381455a8c0f0a96082400a823b0462007462e40158032008c1ee853f0ae623b4485892b09fe0052011c01905161a1c46d8090803f002c269800b19be322c0118025003e2d1a012c02501ba373462e85dd191d009601183f700dd008e64081c51915007e0f58d2f18f9006e269800a800b007c002800b0996190c0a2801a803f001400f80050152064c275821f102d007e03188e6800b002c4ce800b0032007c07e87eb004626347c080a9000a25fc0058611099e127c24e881b0782041c39340238016006465385731315007e00f800b194e37bc4ba897712e617e42768023015206f427980c88047002c653800b1f021f144bc401f8016329c6f7801f0152190c01184ef200a35e4005813310ed008e3e98cbb1f4e23940428070803f002c267900709de138424f814f020200a200ec64b000d006e047806311d900666bd800a8013002c0048f04802f029427989ea802712b40524011912e242449488f918fe23aa007c1370195003600586210c22032a005c013001e006c00b800b0022008c00681d50032015400e400d801a015400ccff1002d003600b8023001a003c729801b0bf6002c00885b70e2e1dd400c81f1007e181c116808f035500660078023003617ec38b8775001a16dc1a988831ea600da00bcee3001a003c00b83cf0a6e2db200bc017093e004c005800f00220034086801907920e1a00cc00d002e003c29b8114802f004c246800b001e00342db80e1002e006446a83208033002c0078011001a))) (q (q (ReplayFast.packedGroup 4 0x109c02583a7002a18c4319861d059e37bc653810d020e1e0405d4015801600643488ce4800b00640058015000a01840018007184a3b7c11b801d09b6049c0998429084e2eb438e804b074e07746338b7706d633943aa861d0096041c1c58de2802b000c0028015003a005a00fc31d0015005e005801900c2192c6bf8611004207a469384db0c6218cc1678049085100560308007003a005c09380151759005e00580191f02184476f8ab1000e349c31886330c3e10a42138c6f00960e9c2af80f7004e077c0f4804911b2303414589690d0e019427f8d02802b006410985d10ab608a4260801518ce0a44638823d0b86171431c890b11f604c440040159812192c60640058032002c00b823301a2000c00384cf003e01ac18e8127026619842ae8725000a30645d28bdf01f6077407781111825001600580170466001c6538003063a043426781330aba37bc30080d100d6196c6a3865d0d5a00641198011000a07f400a401f8016329c00380030416096471881e103ae07cc2678def002e08cc14a80d100d60c74099810d0cb6198c2ae86010d66351c329821904360b1c2a98b37003e15cc03b401f810a007c5f58c4302e9007e122814b0ae6225a00bc00b003203440018007099e329c00b8e311056082c0eb81e1155e311c12c8c1f0526) (ReplayFast.packedGroup 3 0xac17e8b4b0032004c5b040198956140c49040178046009c2a84001800a000c00b801900010096093800680030084213800108ee00b423e84de80032ccc2b58007004a08c4318863300022c92016cde3093900a609980068033000c09b8006802f001c0018137000600142b5882b164a005c11d8b3e802f15ac003882b003e0a9c32582ad004a18c4319801700520a32008c019002100ae00c8052805300646e0400b8aba002a013cf81001500966f0800a8047190c0054021899e002a00ec01905a9005e00c82ce802b187c0054001801638c45818ed303ca18dc30e8000800b0064005800500c2000c00384db0852)) (q (ReplayFast.packedGroup 2 0x4dc09d813300160034002800100c500160008007002a18c4001801f021a003c02d8009002100060018007026e00140018001004a2c02000c021000a2d7c0008003000e005c00980230ac62d8c00e8b61003204cc58a401d9142024c00e876a804700842134013802e00845af8007166600a458a801f021a) (ReplayFast.packedGroup 0 0x3612740018101008e0002001c01b093d000600380010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23003 : (runProg 6 (evenMask 217) (s23003,get4 s23003 0) p23003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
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
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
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
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h40 h52 h56 h63 h64 h76 h84 h90 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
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
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s23003 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4318,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z885,Z5521,Z885,Z885⟩,⟨(R u52 Z1821 52),(R Z7479 u40 40),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4695 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R Z5802 u107 107),Z1118,Z1118⟩,⟨(R u71 Z2023 71),(R (R Z7749 u28 28) u40 40),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3412⟩,⟨⟨Z440,(R Z5108 u84 84),Z440,Z440⟩,⟨(R Z1364 u28 28),(R Z6759 u40 40),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2458,Z3641⟩,⟨⟨Z684,(R Z5328 u90 90),Z684,Z684⟩,⟨Z1633,(R Z7048 u40 40),Z1633,Z1633⟩,(R u52 Z2676 52),Z3899⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4414,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,Z5591,Z961,Z961⟩,⟨Z1862,(R Z7578 u28 28),Z1862,Z1862⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨Z298,(R Z4941 u90 90),Z298,Z298⟩,⟨(R u7 Z1146 7),Z6089,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),(R Z7798 u40 40),(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,Z3456⟩,⟨⟨(R Z545 u107 107),(R (R Z5158 u84 84) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6799,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R Z2501 u110 110),Z3719⟩,⟨⟨(R u71 Z733 71),(R Z5366 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R Z7192 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u62 (R u56 Z2774 56) 62),Z4099⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4490,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z5641,Z1023,Z1023⟩,⟨(R Z1945 u40 40),(R Z7613 u40 40),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z331 71),Z5007,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1197 56),(R Z6653 u40 40),(R u56 Z1197 56),(R u56 Z1197 56)⟩,Z2259,Z3531⟩,⟨⟨(R u76 Z592 76),(R Z5206 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1530 126),Z6835,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u52 Z2576 52),Z3806⟩,⟨⟨(R Z780 u12 12),Z5419,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u106 Z1740 106),Z7274,(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u63 (R u56 Z2827 56) 63),(R Z4147 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4604 u107 107),Z141,Z141⟩,⟨(R Z1097 u30 30),Z5688,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1976 u110 110),(R Z7694 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3355⟩,⟨⟨(R u71 Z369 71),(R (R Z5075 u84 84) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),(R Z6726 u40 40),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z3593⟩,⟨⟨(R u109 Z644 109),(R Z5280 u107 107),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1582,(R Z6875 u40 40),Z1582,Z1582⟩,Z2656,Z3868⟩,⟨⟨(R u65 Z843 65),Z5458,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1770,(R Z7413 u28 28),Z1770,Z1770⟩,(R u57 Z2935 57),Z4247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4327,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5530,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u52 Z1828 52),(R Z7496 u40 40),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z267,(R Z4715 u117 117),Z267,Z267⟩,⟨Z1125,(R (R Z5812 u107 107) u117 117),Z1125,Z1125⟩,⟨Z2069,(R (R Z7754 u28 28) u40 40),Z2069,Z2069⟩,Z3422⟩,⟨⟨(R u106 Z473 106),(R Z5121 u84 84),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1379,Z6772,Z1379,Z1379⟩,(R Z2477 u64 64),Z3647⟩,⟨⟨(R Z701 u110 110),(R Z5340 u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1644,Z7104,Z1644,Z1644⟩,(R u52 Z2681 52),(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4427,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z968 u84 84),Z5596,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1870 u116 116),(R Z7589 u28 28),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R u71 Z318 71),Z4954,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R Z6309 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2194,(R Z7823 u40 40),Z2194,Z2194⟩,Z3471⟩,⟨⟨(R u76 Z576 76),(R Z5172 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6806,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2506 u110 110),Z3757⟩,⟨⟨(R u71 Z745 71),(R (R Z5385 u90 90) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),Z7220,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 (R u56 Z2783 56) 62),(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4498 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1047,(R Z5654 u107 107),Z1047,Z1047⟩,⟨(R Z1950 u40 40),(R Z7624 u40 40),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u7 Z335 7),Z5040,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1210,(R Z6685 u40 40),Z1210,Z1210⟩,(R u106 Z2279 106),Z3550⟩,⟨⟨(R u76 Z596 76),Z5223,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 Z1542 126),(R Z6844 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R (R Z2607 u116 116) u122 122),Z3827⟩,⟨⟨(R u76 Z796 76),Z5431,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u106 Z1746 106),(R Z7284 u40 40),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u63 Z2836 63),(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4615 u107 107),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1102 u30 30),Z5696,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1995 7),(R Z7713 u40 40),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3373⟩,⟨⟨(R u1 Z392 1),(R (R Z5081 u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),Z6737,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u62 Z2362 62),Z3611⟩,⟨⟨Z654,(R Z5299 u117 117),Z654,Z654⟩,⟨Z1591,(R Z6891 u28 28),Z1591,Z1591⟩,(R Z2661 u116 116),Z3876⟩,⟨⟨(R u65 Z851 65),Z5488,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,Z7427,Z1790,Z1790⟩,(R u57 Z2946 57),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4363,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5566,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u52 Z1838 52),(R Z7530 u28 28),(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u121 Z3046 121)⟩,⟨⟨Z271,(R Z4909 u84 84),Z271,Z271⟩,⟨Z1129,(R Z5848 u117 117),Z1129,Z1129⟩,⟨(R Z2079 u120 120),(R Z7763 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3428⟩,⟨⟨(R u106 Z484 106),(R Z5131 u84 84),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1390,Z6780,Z1390,Z1390⟩,Z2485,Z3665⟩,⟨⟨(R u7 Z707 7),(R Z5350 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1652,(R Z7147 u40 40),Z1652,Z1652⟩,(R u56 (R u52 Z2685 52) 56),Z4062⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4450,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u52 Z974 52),Z5606,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R Z1897 u45 45),(R Z7593 u28 28),(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z322 71),Z4979,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R Z6513 u40 40),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2204,(R Z7843 u40 40),Z2204,Z2204⟩,Z3505⟩,⟨⟨(R u76 Z582 76),(R (R Z5179 u84 84) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1484,Z6811,Z1484,Z1484⟩,(R u57 Z2518 57),Z3762⟩,⟨⟨(R u71 Z751 71),(R (R Z5399 u90 90) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R Z7250 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 Z2790 62),(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4527,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,(R Z5659 u117 117),Z1070,Z1070⟩,⟨Z1957,Z7636,Z1957,Z1957⟩,Z3324⟩,⟨⟨(R u7 Z340 7),(R Z5058 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6716,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u106 (R u76 Z2283 76) 106),Z3568⟩,⟨⟨Z620,Z5245,Z620,Z620⟩,⟨Z1555,Z6856,Z1555,Z1555⟩,(R (R Z2612 u116 116) u122 122),Z3854⟩,⟨⟨(R u76 Z803 76),Z5441,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u106 Z1753 106),Z7300,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4183 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4659 u117 117),Z194,Z194⟩,⟨Z1106,(R Z5723 u107 107),Z1106,Z1106⟩,⟨(R u71 Z2010 71),(R Z7726 u40 40),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3380⟩,⟨⟨Z410,(R (R Z5086 u84 84) u90 90),Z410,Z410⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6743 u40 40),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2406,Z3616⟩,⟨⟨Z665,(R Z5315 u90 90),Z665,Z665⟩,⟨(R Z1604 u127 127),Z6931,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2665,Z3880⟩,⟨⟨Z859,Z5497,Z859,Z859⟩,⟨Z1803,(R Z7445 u28 28),Z1803,Z1803⟩,(R u121 Z2957 121),(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4394,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,Z5579,Z938,Z938⟩,⟨Z1849,(R Z7557 u40 40),Z1849,Z1849⟩,Z3071⟩,⟨⟨Z293,(R Z4919 u84 84),Z293,Z293⟩,⟨(R u7 Z1139 7),(R Z5864 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2099 57),Z7781,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3451⟩,⟨⟨(R Z518 u12 12),(R Z5136 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u76 Z1426 76),Z6793,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2490,Z3675⟩,⟨⟨(R u7 Z716 7),(R Z5357 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1657,Z7155,Z1657,Z1657⟩,(R Z2741 u61 61),Z4078⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4464,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z982,Z5633,Z982,Z982⟩,⟨(R u109 Z1908 109),(R Z7600 u40 40),(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z327 71),Z4995,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,Z6625,Z1182,Z1182⟩,Z2242,Z3524⟩,⟨⟨(R u76 Z587 76),(R Z5193 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1495 u125 125),(R Z6829 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u121 Z2547 121),Z3799⟩,⟨⟨Z768,(R Z5406 u90 90),Z768,Z768⟩,⟨(R Z1733 u42 42),Z7258,(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u126 Z2818 126),(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4547,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R Z5675 u107 107),Z1076,Z1076⟩,⟨Z1969,Z7677,Z1969,Z1969⟩,Z3341⟩,⟨⟨(R u71 Z363 71),(R Z5066 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,Z6720,Z1235,Z1235⟩,(R u76 Z2287 76),Z3574⟩,⟨⟨Z631,Z5252,Z631,Z631⟩,⟨(R u63 Z1569 63),Z6866,(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u52 Z2623 52),Z3861⟩,⟨⟨(R u1 Z814 1),Z5448,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,(R Z7383 u40 40),Z1757,Z1757⟩,(R u56 (R u52 Z2879 52) 56),(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4679 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1113,Z5745,Z1113,Z1113⟩,⟨(R u71 Z2018 71),(R Z7737 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3386⟩,⟨⟨(R u65 Z424 65),(R Z5096 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,Z6750,Z1341,Z1341⟩,(R u109 Z2431 109),Z3620⟩,⟨⟨(R Z676 u30 30),(R Z5322 u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6961 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u56 (R u52 Z2671 52) 56),Z3884⟩,⟨⟨Z877,Z5509,Z877,Z877⟩,⟨(R Z1816 u107 107),Z7461,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4306 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4319,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z887,(R Z5523 u107 107),Z887,Z887⟩,⟨Z1822,Z7483,Z1822,Z1822⟩,(R u57 Z3022 57)⟩,⟨⟨Z247,Z4702,Z247,Z247⟩,⟨Z1119,(R Z5805 u107 107),Z1119,Z1119⟩,⟨Z2057,(R Z7750 u28 28),Z2057,Z2057⟩,Z3413⟩,⟨⟨(R Z461 u12 12),(R Z5113 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1369,Z6760,Z1369,Z1369⟩,Z2461,Z3642⟩,⟨⟨Z689,(R Z5333 u90 90),Z689,Z689⟩,⟨Z1637,(R Z7058 u28 28),Z1637,Z1637⟩,(R u56 (R u52 Z2677 52) 56),Z3907⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4415,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),Z5592,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1866,Z7579,Z1866,Z1866⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u7 Z304 7),(R Z4945 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R Z6149 u40 40),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z7799,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,Z3458⟩,⟨⟨(R u76 Z573 76),(R (R Z5159 u84 84) u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1447,Z6800,Z1447,Z1447⟩,(R Z2502 u110 110),Z3725⟩,⟨⟨(R u71 Z739 71),(R Z5368 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),Z7195,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 Z2777 62),Z4102⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4492,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R Z5643 u117 117),Z1032,Z1032⟩,⟨(R Z1947 u40 40),Z7614,(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z332 71),Z5010,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 Z1200 56),Z6661,(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R (R Z2264 u12 12) u42 42),Z3533⟩,⟨⟨(R u76 Z593 76),Z5210,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1535 126),(R Z6840 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2585,Z3808⟩,⟨⟨(R Z783 u12 12),Z5424,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1741,Z7275,Z1741,Z1741⟩,(R u63 (R u56 Z2830 56) 63),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4607 u107 107) u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1098 u30 30),Z5691,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1990 7),(R Z7696 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3357⟩,⟨⟨(R u71 Z370 71),(R (R Z5076 u84 84) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1253 57),Z6727,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3594⟩,⟨⟨Z646,(R Z5283 u107 107),Z646,Z646⟩,⟨Z1584,(R Z6877 u40 40),Z1584,Z1584⟩,Z2658,Z3873⟩,⟨⟨(R u65 Z845 65),Z5462,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1779,Z7416,Z1779,Z1779⟩,(R u57 Z2936 57),(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4334 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5540,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u52 Z1832 52),(R Z7512 u28 28),(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u57 Z3032 57)⟩,⟨⟨Z268,(R Z4716 u117 117),Z268,Z268⟩,⟨Z1126,Z5838,Z1126,Z1126⟩,⟨Z2074,(R (R Z7759 u28 28) u40 40),Z2074,Z2074⟩,Z3424⟩,⟨⟨(R u76 Z477 76),(R Z5122 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1386,Z6775,Z1386,Z1386⟩,(R (R Z2478 u40 40) u64 64),Z3651⟩,⟨⟨(R Z702 u110 110),(R Z5346 u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1646,(R Z7123 u40 40),Z1646,Z1646⟩,(R u52 Z2682 52),(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4434 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,Z5602,Z969,Z969⟩,⟨Z1871,(R Z7590 u28 28),Z1871,Z1871⟩,(R u62 Z3189 62)⟩,⟨⟨(R u71 Z319 71),Z4964,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R Z6329 u40 40),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,(R Z7824 u40 40),Z2196,Z2196⟩,Z3472⟩,⟨⟨(R u76 Z579 76),(R Z5173 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6807,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2507,Z3758⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),Z7224,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u62 (R u56 Z2786 56) 62),Z4114⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4506,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1051,Z5656,Z1051,Z1051⟩,⟨Z1951,(R Z7626 u40 40),Z1951,Z1951⟩,Z3317⟩,⟨⟨(R u7 Z336 7),Z5045,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,Z6705,Z1222,Z1222⟩,(R u106 Z2280 106),Z3563⟩,⟨⟨(R u76 Z597 76),Z5233,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u126 Z1546 126),(R Z6851 u40 40),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R Z2608 u116 116) u122 122),Z3829⟩,⟨⟨(R u76 Z797 76),Z5436,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u106 Z1749 106),(R Z7286 u40 40),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u63 Z2842 63),(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4616 u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1103,Z5700,Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z7714,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3375⟩,⟨⟨(R u1 Z396 1),(R (R Z5082 u84 84) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1277 121),(R Z6738 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u62 Z2364 62),Z3613⟩,⟨⟨Z656,Z5301,Z656,Z656⟩,⟨(R Z1601 u127 127),(R Z6912 u40 40),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R Z2662 u116 116),Z3877⟩,⟨⟨(R u65 Z853 65),Z5489,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,(R Z7429 u40 40),Z1791,Z1791⟩,(R u57 Z2947 57),(R Z4264 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4371,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,Z5567,Z917,Z917⟩,⟨Z1845,(R Z7534 u40 40),Z1845,Z1845⟩,(R u121 Z3048 121)⟩,⟨⟨Z287,(R Z4910 u84 84),Z287,Z287⟩,⟨(R u7 Z1132 7),(R Z5853 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2080 u120 120),(R Z7777 u40 40),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3430⟩,⟨⟨(R Z514 u12 12),(R Z5132 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1391,Z6786,Z1391,Z1391⟩,Z2487,Z3670⟩,⟨⟨(R u7 Z710 7),(R Z5352 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1653,Z7148,Z1653,Z1653⟩,(R u52 Z2690 52),Z4067⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4455 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z976,(R Z5619 u107 107),Z976,Z976⟩,⟨Z1898,(R Z7594 u28 28),Z1898,Z1898⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z324 71),Z4989,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z6521,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2207,Z3517⟩,⟨⟨(R u76 Z584 76),(R Z5181 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1485,(R Z6813 u40 40),Z1485,Z1485⟩,(R u121 Z2535 121),Z3763⟩,⟨⟨Z758,(R Z5401 u90 90),Z758,Z758⟩,⟨(R Z1706 u105 105),(R (R Z7252 u28 28) u40 40),(R Z1706 u105 105),(R Z1706 u105 105)⟩,(R u62 Z2792 62),(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4535,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),Z5661,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1962,(R (R Z7647 u28 28) u40 40),Z1962,Z1962⟩,Z3326⟩,⟨⟨(R u7 Z342 7),(R Z5060 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1232 u120 120),Z6717,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u106 (R u76 Z2284 76) 106),Z3569⟩,⟨⟨(R Z621 u45 45),Z5247,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u63 Z1557 63),(R Z6858 u40 40),(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2613,Z3858⟩,⟨⟨Z804,Z5443,Z804,Z804⟩,⟨Z1754,(R Z7322 u28 28),Z1754,Z1754⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4666,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,Z5736,Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z7727,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3382⟩,⟨⟨(R u65 Z415 65),(R Z5089 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6744,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u63 Z2407 63),Z3617⟩,⟨⟨Z667,(R Z5316 u90 90),Z667,Z667⟩,⟨(R Z1605 u127 127),(R Z6936 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u56 (R u52 Z2667 52) 56),Z3881⟩,⟨⟨Z864,(R Z5499 u117 117),Z864,Z864⟩,⟨(R Z1813 u107 107),(R Z7446 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u121 Z2962 121),(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4402,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,(R Z5582 u117 117),Z940,Z940⟩,⟨Z1851,(R Z7558 u40 40),Z1851,Z1851⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z294,Z4925,Z294,Z294⟩,⟨(R u7 Z1141 7),Z6017,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u106 Z2177 106),(R Z7787 u40 40),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3452⟩,⟨⟨Z519,(R Z5141 u84 84),Z519,Z519⟩,⟨Z1427,Z6794,Z1427,Z1427⟩,Z2497,Z3677⟩,⟨⟨(R u7 Z722 7),(R Z5358 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1658,(R Z7163 u40 40),Z1658,Z1658⟩,(R Z2743 u61 61),Z4079⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4470,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u52 Z983 52),Z5636,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R Z1920 u117 117),Z7601,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z328 71),Z4996,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1191 56),(R Z6633 u40 40),(R u56 Z1191 56),(R u56 Z1191 56)⟩,Z2247,Z3527⟩,⟨⟨(R u76 Z588 76),(R Z5195 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1496 u125 125),Z6830,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u121 Z2548 121),Z3801⟩,⟨⟨Z773,(R (R Z5408 u90 90) u117 117),Z773,Z773⟩,⟨(R Z1734 u42 42),Z7261,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R (R Z2821 u117 117) u120 120),(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4594 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R (R Z5676 u107 107) u117 117),Z1077,Z1077⟩,⟨(R Z1971 u110 110),(R Z7690 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3351⟩,⟨⟨(R u71 Z364 71),(R Z5067 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),(R Z6721 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u76 Z2288 76),Z3575⟩,⟨⟨(R u109 Z632 109),(R Z5254 u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1574,(R Z6869 u40 40),Z1574,Z1574⟩,Z2625,Z3863⟩,⟨⟨(R u1 Z817 1),Z5449,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1758 106),(R Z7389 u40 40),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u56 Z2882 56),Z4227⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4686,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R Z5748 u117 117),Z1114,Z1114⟩,⟨(R u71 Z2019 71),(R Z7741 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3388⟩,⟨⟨(R u65 Z427 65),(R Z5097 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1355,Z6751,Z1355,Z1355⟩,(R (R Z2452 u107 107) u127 127),Z3632⟩,⟨⟨(R Z677 u30 30),(R (R Z5323 u90 90) u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7000 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u56 (R u52 Z2672 52) 56),Z3885⟩,⟨⟨Z879,Z5514,Z879,Z879⟩,⟨(R Z1817 u107 107),(R Z7469 u40 40),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4307 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4322,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z5525,Z897,Z897⟩,⟨(R u52 Z1826 52),Z7490,(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z262,Z4703,Z262,Z262⟩,⟨Z1123,(R (R Z5807 u107 107) u117 117),Z1123,Z1123⟩,⟨Z2061,(R Z7751 u28 28),Z2061,Z2061⟩,Z3415⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z5115 u84 84),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1376,Z6761,Z1376,Z1376⟩,Z2467,Z3644⟩,⟨⟨Z692,(R (R Z5336 u90 90) u117 117),Z692,Z692⟩,⟨Z1639,(R Z7072 u28 28),Z1639,Z1639⟩,(R u56 (R u52 Z2678 52) 56),Z3919⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4416,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),Z5593,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1868 u116 116),(R Z7583 u40 40),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u7 Z316 7),(R (R Z4948 u90 90) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R Z6213 u40 40),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z7808 u40 40),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3469⟩,⟨⟨(R u76 Z574 76),(R (R Z5160 u84 84) u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1461,(R Z6801 u40 40),Z1461,Z1461⟩,(R Z2503 u110 110),Z3729⟩,⟨⟨(R u71 Z740 71),(R (R Z5369 u90 90) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1675 1),(R Z7210 u40 40),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u62 Z2780 62),Z4103⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4494,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,Z5645,Z1044,Z1044⟩,⟨(R Z1948 u40 40),Z7615,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z333 71),(R Z5024 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 Z1202 56),(R Z6673 u40 40),(R u56 Z1202 56),(R u56 Z1202 56)⟩,(R (R Z2266 u12 12) u42 42),Z3534⟩,⟨⟨(R u76 Z594 76),Z5216,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 Z1536 126),(R Z6841 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2596,Z3809⟩,⟨⟨Z787,Z5426,Z787,Z787⟩,⟨(R u106 Z1743 106),(R Z7278 u40 40),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u63 (R u56 Z2833 56) 63),(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4613 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1100 u30 30),Z5693,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1992 7),Z7698,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3359⟩,⟨⟨Z387,(R (R Z5077 u84 84) u90 90),Z387,Z387⟩,⟨(R u57 Z1254 57),Z6731,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z3596⟩,⟨⟨Z652,Z5292,Z652,Z652⟩,⟨Z1585,Z6878,Z1585,Z1585⟩,Z2659,Z3874⟩,⟨⟨(R u65 Z847 65),(R Z5476 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,(R Z7418 u40 40),Z1787,Z1787⟩,(R u57 Z2939 57),(R Z4255 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4354 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R Z5554 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1833,(R Z7517 u40 40),Z1833,Z1833⟩,(R u57 Z3033 57)⟩,⟨⟨Z269,(R (R Z4905 u84 84) u90 90),Z269,Z269⟩,⟨Z1127,Z5841,Z1127,Z1127⟩,⟨(R Z2077 u120 120),(R (R Z7760 u28 28) u40 40),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3425⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z5125 u84 84),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1388,Z6776,Z1388,Z1388⟩,(R (R Z2479 u40 40) u64 64),Z3661⟩,⟨⟨(R Z703 u110 110),(R Z5347 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1649,(R Z7130 u28 28),Z1649,Z1649⟩,(R u56 (R u52 Z2683 52) 56),Z4055⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4443,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,Z5603,Z971,Z971⟩,⟨(R Z1893 u45 45),(R Z7591 u28 28),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z320 71),Z4967,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z6337,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,Z7827,Z2198,Z2198⟩,Z3489⟩,⟨⟨(R u76 Z580 76),(R Z5176 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6808 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u57 Z2509 57),Z3759⟩,⟨⟨(R u71 Z748 71),(R (R Z5388 u90 90) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R Z7243 u40 40),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 (R u56 Z2787 56) 62),Z4115⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4508,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,Z5657,Z1054,Z1054⟩,⟨Z1954,Z7627,Z1954,Z1954⟩,Z3319⟩,⟨⟨(R u7 Z337 7),Z5049,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1229 u84 84),Z6714,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u106 (R u76 Z2281 76) 106),Z3564⟩,⟨⟨(R u76 Z598 76),Z5235,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1553,Z6853,Z1553,Z1553⟩,(R (R Z2610 u116 116) u122 122),Z3830⟩,⟨⟨Z798,Z5438,Z798,Z798⟩,⟨Z1750,Z7287,Z1750,Z1750⟩,(R u63 Z2843 63),(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4654,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1104,(R Z5703 u117 117),Z1104,Z1104⟩,⟨(R u7 Z1997 7),Z7715,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3376⟩,⟨⟨(R u1 Z398 1),(R (R Z5083 u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z6740,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u62 Z2368 62),Z3614⟩,⟨⟨Z657,Z5305,Z657,Z657⟩,⟨(R Z1602 u127 127),(R Z6922 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R Z2663 u116 116),Z3878⟩,⟨⟨(R u65 Z854 65),Z5492,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1794,Z7437,Z1794,Z1794⟩,(R (R u57 Z2948 57) u61 61),(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4374,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,Z5570,Z926,Z926⟩,⟨Z1846,(R Z7547 u40 40),Z1846,Z1846⟩,(R u121 Z3059 121)⟩,⟨⟨Z289,(R Z4914 u84 84),Z289,Z289⟩,⟨(R u7 Z1135 7),Z5855,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2081 u120 120),Z7778,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3441⟩,⟨⟨(R Z515 u12 12),(R Z5133 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1392,(R Z6788 u40 40),Z1392,Z1392⟩,Z2488,Z3671⟩,⟨⟨(R u7 Z713 7),(R (R Z5354 u90 90) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1655,(R Z7153 u40 40),Z1655,Z1655⟩,Z2735,Z4071⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4462,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u52 Z977 52),(R Z5620 u107 107),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u109 Z1899 109),(R Z7596 u28 28),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z325 71),Z4991,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R (R Z6549 u28 28) u40 40),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2212,Z3519⟩,⟨⟨(R u76 Z585 76),(R Z5185 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1487,Z6814,Z1487,Z1487⟩,(R u121 Z2541 121),Z3764⟩,⟨⟨Z761,(R Z5403 u90 90),Z761,Z761⟩,⟨Z1712,(R Z7253 u28 28),Z1712,Z1712⟩,(R u126 Z2815 126),(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4539 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1073 u117 117),(R Z5673 u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1963,(R Z7668 u40 40),Z1963,Z1963⟩,Z3333⟩,⟨⟨(R u71 Z361 71),(R Z5061 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6718,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2285,Z3570⟩,⟨⟨Z628,(R Z5249 u107 107),Z628,Z628⟩,⟨(R u63 Z1560 63),(R Z6864 u40 40),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u52 Z2619 52),Z3859⟩,⟨⟨Z808,(R Z5445 u107 107),Z808,Z808⟩,⟨(R u106 Z1755 106),(R Z7378 u40 40),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R (R Z2876 u120 120) u127 127),Z4195⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4667,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1110,Z5741,Z1110,Z1110⟩,⟨(R u71 Z2013 71),(R Z7734 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3384⟩,⟨⟨(R u65 Z418 65),(R Z5090 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1312 u28 28),Z6745,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R Z2423 u45 45),Z3618⟩,⟨⟨Z670,(R (R Z5318 u90 90) u107 107),Z670,Z670⟩,⟨Z1606,Z6939,Z1606,Z1606⟩,(R u52 Z2668 52),Z3882⟩,⟨⟨Z873,Z5501,Z873,Z873⟩,⟨Z1814,(R Z7452 u28 28),Z1814,Z1814⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z4295 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4403,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z956,Z5587,Z956,Z956⟩,⟨Z1855,(R Z7568 u28 28),Z1855,Z1855⟩,Z3104⟩,⟨⟨Z295,Z4935,Z295,Z295⟩,⟨(R u7 Z1143 7),Z6057,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),(R Z7790 u40 40),(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122)⟩,Z3454⟩,⟨⟨(R u76 Z522 76),(R Z5142 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1430 76),Z6795,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2498,Z3716⟩,⟨⟨(R u7 Z723 7),(R (R Z5359 u90 90) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R Z7166 u40 40),Z1659,Z1659⟩,(R Z2744 u61 61),(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4478 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u52 Z986 52),Z5638,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1924,Z7602,Z1924,Z1924⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z329 71),(R Z4998 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1193,Z6641,Z1193,Z1193⟩,Z2248,Z3528⟩,⟨⟨(R u76 Z590 76),(R Z5196 u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1497 u125 125),Z6832,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2560,Z3803⟩,⟨⟨Z774,(R Z5410 u90 90),Z774,Z774⟩,⟨Z1735,Z7262,Z1735,Z1735⟩,Z2825,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4598 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R Z5678 u107 107),Z1079,Z1079⟩,⟨(R Z1974 u110 110),(R (R Z7692 u28 28) u40 40),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3352⟩,⟨⟨(R u71 Z366 71),(R Z5071 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),Z6724,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u109 Z2336 109),Z3589⟩,⟨⟨(R u109 Z635 109),Z5256,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1580,Z6870,Z1580,Z1580⟩,Z2632,Z3864⟩,⟨⟨(R u1 Z823 1),(R Z5450 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,Z7404,Z1761,Z1761⟩,(R u56 (R u52 Z2885 52) 56),Z4234⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4687,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1115,(R Z5797 u107 107),Z1115,Z1115⟩,⟨(R u71 Z2021 71),(R (R Z7743 u28 28) u40 40),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3390⟩,⟨⟨(R u65 Z430 65),(R Z5100 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z6754 u28 28),Z1358,Z1358⟩,Z2454,Z3633⟩,⟨⟨Z679,(R Z5325 u90 90),Z679,Z679⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z7017 u40 40),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u56 (R u52 Z2673 52) 56),Z3886⟩,⟨⟨Z882,Z5516,Z882,Z882⟩,⟨Z1818,Z7470,Z1818,Z1818⟩,Z3018,(R Z4308 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4324,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,Z5526,Z909,Z909⟩,⟨Z1827,(R Z7491 u28 28),Z1827,Z1827⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z265,Z4704,Z265,Z265⟩,⟨Z1124,(R Z5809 u107 107),Z1124,Z1124⟩,⟨Z2067,(R Z7753 u28 28),Z2067,Z2067⟩,Z3417⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z5118 u84 84) u107 107),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1378,Z6764,Z1378,Z1378⟩,(R (R Z2475 u40 40) u64 64),Z3645⟩,⟨⟨(R Z700 u110 110),(R Z5338 u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1643,(R Z7097 u28 28),Z1643,Z1643⟩,(R u56 (R u52 Z2679 52) 56),(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4422,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R Z5594 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1869 u116 116),(R Z7588 u28 28),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u7 Z317 7),(R Z4950 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R Z6273 u40 40),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2191,(R Z7818 u40 40),Z2191,Z2191⟩,Z3470⟩,⟨⟨(R u76 Z575 76),(R (R Z5163 u84 84) u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6802,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2504 u110 110),Z3756⟩,⟨⟨(R u71 Z742 71),(R Z5371 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),(R Z7217 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 Z2781 62),(R Z4106 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4495,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,(R Z5648 u117 117),Z1046,Z1046⟩,⟨Z1949,(R Z7623 u40 40),Z1949,Z1949⟩,(R u126 Z3306 126)⟩,⟨⟨Z334,(R Z5027 u107 107),Z334,Z334⟩,⟨Z1203,(R Z6677 u40 40),Z1203,Z1203⟩,(R (R Z2268 u12 12) u42 42),Z3545⟩,⟨⟨(R u76 Z595 76),Z5220,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 Z1541 126),(R (R Z6843 u28 28) u40 40),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2605,Z3823⟩,⟨⟨(R u76 Z795 76),Z5429,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1744,(R Z7283 u40 40),Z1744,Z1744⟩,(R u63 (R u56 Z2834 56) 63),(R Z4163 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z4614 u107 107),Z164,Z164⟩,⟨(R Z1101 u30 30),(R Z5694 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1993 7),(R Z7700 u40 40),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3372⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),Z6733,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R u109 (R Z2347 u105 105) 109) u125 125),Z3609⟩,⟨⟨Z653,Z5296,Z653,Z653⟩,⟨Z1590,Z6882,Z1590,Z1590⟩,(R Z2660 u116 116),Z3875⟩,⟨⟨(R u65 Z849 65),(R Z5479 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z7420,Z1788,Z1788⟩,(R u57 Z2941 57),(R Z4262 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4362,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5557 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u52 Z1834 52),(R (R Z7526 u28 28) u40 40),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u57 Z3034 57)⟩,⟨⟨Z270,(R Z4906 u84 84),Z270,Z270⟩,⟨Z1128,Z5845,Z1128,Z1128⟩,⟨Z2078,(R (R Z7762 u28 28) u40 40),Z2078,Z2078⟩,Z3427⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R Z5129 u84 84) u107 107),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1389,Z6779,Z1389,Z1389⟩,(R (R Z2480 u40 40) u64 64),Z3663⟩,⟨⟨(R Z704 u110 110),(R (R Z5348 u90 90) u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1650,(R Z7136 u28 28),Z1650,Z1650⟩,(R u56 (R u52 Z2684 52) 56),(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4446,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z973,(R Z5604 u117 117),Z973,Z973⟩,⟨Z1894,(R (R Z7592 u28 28) u40 40),Z1894,Z1894⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z321 71),Z4977,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R Z6429 u40 40),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2202,Z7829,Z2202,Z2202⟩,Z3498⟩,⟨⟨(R u76 Z581 76),(R Z5178 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1481,Z6809,Z1481,Z1481⟩,(R u57 Z2512 57),Z3760⟩,⟨⟨(R u71 Z749 71),(R Z5397 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),(R Z7248 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 Z2789 62),(R Z4122 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4518 u107 107),Z88,Z88⟩,⟨Z1060,Z5658,Z1060,Z1060⟩,⟨Z1956,Z7629,Z1956,Z1956⟩,Z3321⟩,⟨⟨(R u7 Z339 7),(R Z5052 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6715,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u106 Z2282 106),Z3566⟩,⟨⟨Z599,Z5241,Z599,Z599⟩,⟨Z1554,Z6855,Z1554,Z1554⟩,(R Z2611 u122 122),Z3833⟩,⟨⟨Z800,(R Z5439 u117 117),Z800,Z800⟩,⟨(R u106 Z1752 106),(R Z7297 u28 28),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4655,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1105,(R Z5720 u107 107),Z1105,Z1105⟩,⟨(R u71 Z2007 71),(R Z7723 u40 40),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3378⟩,⟨⟨(R u1 Z401 1),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1280 121),Z6741,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2401,Z3615⟩,⟨⟨Z663,(R Z5308 u117 117),Z663,Z663⟩,⟨(R Z1603 u127 127),Z6925,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R Z2664 u116 116),Z3879⟩,⟨⟨(R u65 Z856 65),Z5494,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1797,(R Z7439 u40 40),Z1797,Z1797⟩,(R u121 Z2955 121),(R (R Z4278 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4386 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,Z5575,Z928,Z928⟩,⟨Z1848,Z7548,Z1848,Z1848⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨Z292,(R Z4915 u84 84),Z292,Z292⟩,⟨(R u7 Z1137 7),(R Z5858 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2082 u120 120),Z7779,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3446⟩,⟨⟨(R Z517 u12 12),(R (R Z5134 u84 84) u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1393,Z6789,Z1393,Z1393⟩,Z2489,Z3672⟩,⟨⟨(R u7 Z714 7),(R Z5356 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1656,Z7154,Z1656,Z1656⟩,(R Z2740 u61 61),Z4074⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4463,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u52 Z980 52),(R Z5623 u107 107),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u109 Z1902 109),Z7598,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z326 71),(R Z4993 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R Z6581 u40 40),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2215,Z3521⟩,⟨⟨(R u76 Z586 76),(R (R Z5188 u84 84) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1490,Z6815,Z1490,Z1490⟩,(R u121 Z2542 121),Z3778⟩,⟨⟨Z762,(R (R Z5404 u90 90) u117 117),Z762,Z762⟩,⟨Z1724,(R Z7254 u28 28),Z1724,Z1724⟩,(R u126 Z2816 126),(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4546,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1075 u117 117),(R Z5674 u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1966,Z7669,Z1966,Z1966⟩,Z3335⟩,⟨⟨(R u71 Z362 71),(R Z5062 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6719,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u76 Z2286 76),Z3572⟩,⟨⟨(R u109 Z629 109),Z5251,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u63 Z1566 63),Z6865,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u52 Z2620 52),Z3860⟩,⟨⟨Z811,Z5447,Z811,Z811⟩,⟨(R u106 Z1756 106),Z7380,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R (R Z2877 u117 117) u127 127),Z4203⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4675,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,(R Z5743 u117 117),Z1112,Z1112⟩,⟨(R u71 Z2016 71),(R (R Z7736 u28 28) u40 40),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3385⟩,⟨⟨(R u65 Z421 65),(R Z5095 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6749,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u109 Z2429 109),Z3619⟩,⟨⟨(R Z675 u30 30),(R Z5321 u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1614,Z6959,Z1614,Z1614⟩,(R u52 Z2669 52),Z3883⟩,⟨⟨Z875,(R Z5504 u117 117),Z875,Z875⟩,⟨(R Z1815 u107 107),Z7454,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4299 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4407 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,(R Z5589 u107 107),Z958,Z958⟩,⟨Z1857,(R Z7573 u40 40),Z1857,Z1857⟩,Z3116⟩,⟨⟨Z296,(R Z4940 u90 90),Z296,Z296⟩,⟨(R u7 Z1145 7),(R Z6081 u40 40),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),Z7791,(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122)⟩,Z3455⟩,⟨⟨(R u76 Z525 76),(R Z5146 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1439 76),(R Z6796 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2500,Z3718⟩,⟨⟨(R u7 Z725 7),(R Z5361 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R Z7183 u40 40),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2772,Z4095⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4480 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u52 Z989 52),(R Z5639 u117 117),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1931,Z7604,Z1931,Z1931⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z330 71),Z5000,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 Z1195 56),Z6649,(R u56 Z1195 56),(R u56 Z1195 56)⟩,Z2250,Z3530⟩,⟨⟨(R u76 Z591 76),(R Z5201 u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1498 u125 125),(R Z6834 u40 40),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u52 Z2573 52),Z3805⟩,⟨⟨(R Z779 u12 12),(R (R Z5413 u90 90) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1736 u42 42),(R Z7273 u40 40),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u56 Z2826 56),(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4602 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,Z5687,Z1088,Z1088⟩,⟨(R Z1975 u110 110),(R Z7693 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3353⟩,⟨⟨(R u71 Z367 71),(R (R Z5073 u84 84) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1245 57),Z6725,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z3591⟩,⟨⟨(R u109 Z641 109),Z5266,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1581,(R Z6874 u40 40),Z1581,Z1581⟩,Z2655,Z3866⟩,⟨⟨(R u65 Z840 65),Z5452,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1767,(R Z7406 u40 40),Z1767,Z1767⟩,(R (R u56 (R Z2902 u40 40) 56) u64 64),Z4235⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4688,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1116,(R Z5800 u107 107),Z1116,Z1116⟩,⟨(R u71 Z2022 71),(R Z7744 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3405⟩,⟨⟨(R Z436 u105 105),(R Z5103 u84 84),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R Z1363 u28 28),Z6757,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2455,Z3635⟩,⟨⟨Z680,(R Z5327 u90 90),Z680,Z680⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7028 u40 40),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u52 Z2675 52),Z3898⟩,⟨⟨Z884,Z5519,Z884,Z884⟩,⟨Z1820,Z7471,Z1820,Z1820⟩,(R u63 (R u57 Z3019 57) 63),Z4315⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23003 ok23003)
