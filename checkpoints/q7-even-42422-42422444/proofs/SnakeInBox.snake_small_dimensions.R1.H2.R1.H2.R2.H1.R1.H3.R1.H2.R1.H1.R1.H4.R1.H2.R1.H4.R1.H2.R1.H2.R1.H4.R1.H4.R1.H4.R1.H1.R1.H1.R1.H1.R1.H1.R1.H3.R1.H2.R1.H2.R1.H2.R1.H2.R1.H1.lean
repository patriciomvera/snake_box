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
private def s40391 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473749) (lf 1130525566756962392) (lf 90117)) (node (lf 3422904355) (lf 85769020981276) (lf 7305793455477668479024) (lf 3422904355)) (node (lf 4899528771) (lf 1026943867054456884) (lf 4899528771) (lf 4899528771)) (node (lf 2040037) (lf 137999850315814) (lf 2040037) (lf 2040037))) (node (node (lf 900799099506311300) (lf 3408255) (lf 5534689831825006821388) (lf 900799099506311300)) (node (lf 1417261) (lf 126450682724392) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1026920779055136822) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 1130525561656688652) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 136347495333899) (lf 8191120062033862934548) (lf 1812111379)) (node (lf 1466419) (lf 125351439925288) (lf 1466419) (lf 1466419)) (node (lf 12618104419557378146326) (lf 136352327729216) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3195139) (lf 1103473179177041956) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897477251082) (lf 116556688949259) (lf 8191102056431446442020) (lf 85232590957989897477251082)) (node (lf 69823350956087) (lf 94565114265644) (lf 69823350956087) (lf 69823350956087)) (node (lf 12986944728738600517712) (lf 1032282) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244331) (lf 1130514568956166192) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597573) (lf 3490145) (lf 828744803935240200) (lf 1597573)) (node (lf 55528357437477) (lf 116558702215196) (lf 999906881764573252) (lf 55528357437477)) (node (lf 48933166964745) (lf 12214288438) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 1130493675550572552) (lf 1941613) (lf 1941613))) (node (node (lf 6346382602072256233604) (lf 85770362912779) (lf 828744804203675660) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 475176) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513254010252492816) (lf 1035937872303685690) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147447) (lf 1130507970007253012) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004465157) (lf 100062672109579) (lf 828747003898052630) (lf 29139004465157)) (node (lf 34638307680279) (lf 1116987273641361452) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564368585) (lf 1026926276613275712) (lf 14564368585) (lf 14564368585)) (node (lf 3227913) (lf 1103496268921569316) (lf 3227913) (lf 3227913))) (node (node (lf 14832345243) (lf 126452897923174) (lf 7969876235535350530084) (lf 14832345243)) (node (lf 105015575691422) (lf 1035927976698888244) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181492323) (lf 1026937269984641108) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 134704134553680) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630585349) (lf 3441003) (lf 8191102041038283653128) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 1035913683048022044) (lf 7674728344649111994430) (lf 88859811084653856798556166)) (node (lf 119310502125705) (lf 109963377180726) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911055) (lf 1103500665089097736) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302673) (lf 125353386082344) (lf 7969759128750899150860) (lf 1302673)) (node (lf 7449485359) (lf 109957203165224) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 116556688949306) (lf 14295916691) (lf 14295916691)) (node (lf 16712130745) (lf 134702523662358) (lf 16712130745) (lf 16712130745))) (node (node (lf 10671546515) (lf 8456192011) (lf 1071957876451164182) (lf 10671546515)) (node (lf 105015642841255) (lf 94565114003500) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584816600607743361050) (lf 954873079279550536) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227925) (lf 1130512369261789222) (lf 3227925) (lf 3227925))) (node (node (lf 1302679) (lf 1026906483658653724) (lf 936849888703545382) (lf 1302679)) (node (lf 1597507) (lf 105559156588596) (lf 1597507) (lf 1597507)) (node (lf 15369789605) (lf 1035951066443415642) (lf 15369789605) (lf 15369789605)) (node (lf 3350935) (lf 1130525565012131902) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 7231979435594699227144) (lf 13221798021)) (node (lf 1333088032240467976) (lf 900814488306286632) (lf 8781623064364780814404) (lf 1333088032240467976)) (node (lf 12175328519692063694858) (lf 8412670160794827784246) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1007667) (lf 1103473177566429196) (lf 1007667) (lf 1007667))) (node (node (lf 5435957261) (lf 94567328989228) (lf 7969903243938975268876) (lf 5435957261)) (node (lf 16040583343) (lf 1035944469373550632) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406084) (lf 8456585274) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007277) (lf 1103472078994309146) (lf 2007277) (lf 2007277))) (node (node (lf 14563844233) (lf 1117002667811340360) (lf 882806692369694746) (lf 14563844233)) (node (lf 34638576050203) (lf 900814491930394668) (lf 34638576050203) (lf 34638576050203)) (node (lf 8523620447) (lf 1035937872572366920) (lf 8523620447) (lf 8523620447)) (node (lf 3490077) (lf 1130511270018580522) (lf 3490077) (lf 3490077))) (node (node (lf 1581213) (lf 1008892084880834588) (lf 909828291207708714) (lf 1581213)) (node (lf 15235375299) (lf 15033172020) (lf 15235375299) (lf 15235375299)) (node (lf 15504007367) (lf 1026943868799320160) (lf 15504007367) (lf 15504007367)) (node (lf 3293511) (lf 1130525565549002822) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286727) (lf 3408215) (lf 5460866824533992112136) (lf 286727)) (node (lf 12013838499) (lf 105563585773596) (lf 8191327243009885143088) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 123153758814260) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030211084387) (lf 138001863581764) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 352267) (lf 3539327) (lf 6272559594774731063308) (lf 352267)) (node (lf 24741897609229) (lf 100059450884136) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 100064014712886) (lf 16040730831) (lf 16040730831)) (node (lf 9224480056518695862450) (lf 1130485979774369812) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3422773267) (lf 864791193073483830) (lf 891813891221798932) (lf 3422773267)) (node (lf 3959873587) (lf 136347495776296) (lf 3959873587) (lf 3959873587)) (node (lf 8120901717) (lf 8486457142587358347328) (lf 8120901717) (lf 8120901717)) (node (lf 3260675) (lf 1103478676735262756) (lf 3260675) (lf 3260675))) (node (node (lf 86871888846986) (lf 9060728922) (lf 7305703376888051138596) (lf 86871888846986)) (node (lf 69823216705567) (lf 1008900882987483180) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101321437) (lf 136354475212896) (lf 15101321437) (lf 15101321437)) (node (lf 3375405) (lf 1130522265537675312) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597575) (lf 3391845) (lf 8191029983444245594120) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 126454307012636) (lf 972886383511928902) (lf 88255274378863047984037892)) (node (lf 48933703852041) (lf 1035927976698921014) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941733) (lf 1103478674856214536) (lf 1941733) (lf 1941733))) (node (node (lf 774704907278172292) (lf 9060122664) (lf 7453178237092054122508) (lf 774704907278172292)) (node (lf 103915728511117) (lf 125351036928040) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101206735) (lf 14227767354) (lf 15101206735) (lf 15101206735)) (node (lf 974951) (lf 1103496267847827476) (lf 974951) (lf 974951))) (node (node (lf 10182981046450943836164) (lf 105557411708939) (lf 7969732112650693017622) (lf 10182981046450943836164)) (node (lf 65425170161687) (lf 7822239236948668891180) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711885001) (lf 1116998268758081600) (lf 16711885001) (lf 16711885001)) (node (lf 3178765) (lf 1130525563267301412) (lf 3178765) (lf 3178765))) (node (node (lf 10537312397) (lf 8456585227) (lf 8191264186018032074788) (lf 10537312397)) (node (lf 21475369022) (lf 109955995090996) (lf 21475369022) (lf 21475369022)) (node (lf 15369789603) (lf 8412724220483030745172) (lf 15369789603) (lf 15369789603)) (node (lf 3424567) (lf 118759604838488) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3244399) (lf 828759097586614280) (lf 2483200005)) (node (lf 127005338427555) (lf 9150593952646429409308) (lf 7969885257028256448574) (lf 127005338427555)) (node (lf 114912455598217) (lf 8486403093894271664182) (lf 114912455598217) (lf 114912455598217)) (node (lf 1958097) (lf 1103512759717183496) (lf 1958097) (lf 1958097))) (node (node (lf 1433739) (lf 126450682626059) (lf 891813890684928012) (lf 1433739)) (node (lf 4228243495) (lf 109959619084328) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 7114276922) (lf 46734814781461) (lf 46734814781461)) (node (lf 1040507) (lf 1130511268676403222) (lf 1040507) (lf 1040507))) (node (node (lf 12416376981) (lf 12885426187) (lf 7305793441184017317910) (lf 12416376981)) (node (lf 9076653869361651925158) (lf 864785692495446060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869909) (lf 1026930672914874440) (lf 6241869909) (lf 6241869909)) (node (lf 3211543) (lf 1130517866820010022) (lf 3211543) (lf 3211543))) (node (node (lf 12819095707) (lf 774704901304713244) (lf 7231979452087373643814) (lf 12819095707)) (node (lf 5033746499) (lf 1116998268757737524) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 1035953265466703962) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506497) (lf 1103492972534120516) (lf 3506497) (lf 3506497)))) (node (node (node (lf 319495) (lf 3539321) (lf 8191210127429340741640) (lf 319495)) (node (lf 58827831894059) (lf 1008900880973791272) (lf 8191291226307494019142) (lf 58827831894059)) (node (lf 13624688778) (lf 1008906378532306998) (lf 13624688778) (lf 13624688778)) (node (lf 111830139851395718072385586) (lf 134702523580428) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731940489) (lf 3892740107) (lf 8191327223218675843084) (lf 9731940489)) (node (lf 35737416572945) (lf 123151745499176) (lf 35737416572945) (lf 35737416572945)) (node (lf 9003002018649834291348) (lf 900825484630753344) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1941693) (lf 1130500273828397082) (lf 1941693) (lf 1941693))) (node (node (lf 1777849) (lf 1138778) (lf 999900282681540634) (lf 1777849)) (node (lf 11585104751532957843482) (lf 125355869110316) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364451359) (lf 14227816532) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162407) (lf 1130517867088445482) (lf 3162407) (lf 3162407))) (node (node (lf 15101075613) (lf 85770363109404) (lf 8191210146121038413866) (lf 15101075613)) (node (lf 11953940565910645915652) (lf 16643981364) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 1117015860944126048) (lf 16577781959) (lf 16577781959)) (node (lf 3162443) (lf 1130517869235929162) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 828743704423596040) (lf 286739)) (node (lf 15235080355) (lf 9150449837458353291292) (lf 936853188446388286) (lf 15235080355)) (node (lf 1035941177416278150) (lf 126450951569460) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 59930564976683) (lf 1103458883646619656) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1400971) (lf 85770966990876) (lf 7231790286609372577804) (lf 1400971)) (node (lf 59926672416781) (lf 100061598367784) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972615) (lf 105559156588602) (lf 14966972615) (lf 14966972615)) (node (lf 958517) (lf 1103473178103300116) (lf 958517) (lf 958517))) (node (node (lf 10403111059) (lf 12214919222) (lf 7674728321559367811092) (lf 10403111059)) (node (lf 100067571941522) (lf 94561892728876) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332287332425) (lf 1026926274868363328) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326211) (lf 138001058660388) (lf 3326211) (lf 3326211))) (node (node (lf 15944730714125) (lf 1117015861950873696) (lf 891813892295540772) (lf 15944730714125)) (node (lf 96114251522628260181950494) (lf 9150620983040286703660) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101305049) (lf 136354743648356) (lf 15101305049) (lf 15101305049)) (node (lf 3211569) (lf 134702926594110) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3539301) (lf 828752500516749320) (lf 1335443)) (node (lf 125355869642914) (lf 954848888949997596) (lf 1071967774337515594) (lf 125355869642914)) (node (lf 114912455614661) (lf 105565330604086) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438324327) (lf 1130507969201946632) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 253963) (lf 105557411561483) (lf 6272640659568023879692) (lf 253963)) (node (lf 8707655931444491223180) (lf 8456192040) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322158224) (lf 15435874362) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130743) (lf 1130534358286712852) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295474325) (lf 116553870163979) (lf 7969741119849947774998) (lf 14295474325)) (node (lf 11437512780695877238806) (lf 819749698637578284) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51133398212635) (lf 123158724870216) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326221) (lf 1103478676869480486) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 85765396955164) (lf 828755801064947750) (lf 1302559)) (node (lf 106115691389105) (lf 123151745237044) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930162274341) (lf 9150611997831264501844) (lf 59930162274341) (lf 59930162274341)) (node (lf 3391803) (lf 134706147819630) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 855785093397463048) (lf 10000343173)) (node (lf 1035927981061849222) (lf 1026906485403975708) (lf 8781623061066245931070) (lf 1035927981061849222)) (node (lf 14027399305) (lf 12214550582) (lf 14027399305) (lf 14027399305)) (node (lf 1941681) (lf 666609718919331852) (lf 1941681) (lf 1941681))) (node (node (lf 1695879) (lf 136348770959400) (lf 1071957875780075532) (lf 1695879)) (node (lf 11879702695) (lf 15301640232) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400632852) (lf 1117015860944044090) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007725) (lf 1103496267982045206) (lf 1007725) (lf 1007725))) (node (node (lf 1777815) (lf 105562176995392) (lf 8191327228716233981974) (lf 1777815)) (node (lf 9076653868811560468630) (lf 864785693569187884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820701) (lf 109959619231816) (lf 6241820701) (lf 6241820701)) (node (lf 3326231) (lf 1130525563401519142) (lf 3326231) (lf 3326231))) (node (node (lf 14966841503) (lf 774704904928591900) (lf 7969885243834116915238) (lf 14966841503)) (node (lf 13356277955) (lf 109957203165236) (lf 13356277955) (lf 13356277955)) (node (lf 56631493189671) (lf 126450951569498) (lf 56631493189671) (lf 56631493189671)) (node (lf 3195205) (lf 1130525565414785092) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1368199) (lf 3391869) (lf 8191237149027105013768) (lf 1368199)) (node (lf 90068884532267570048622602) (lf 1116987273641295912) (lf 8191327257303536304202) (lf 90068884532267570048622602)) (node (lf 5436465223) (lf 1116992771199811638) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 1130511268005314572) (lf 2007251) (lf 2007251))) (node (node (lf 1187977) (lf 1105972) (lf 8191029990041315360788) (lf 1187977)) (node (lf 11215908654132681310224) (lf 136347495645224) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6376022087) (lf 9150485886046581620800) (lf 6376022087) (lf 6376022087)) (node (lf 69826975096895) (lf 1130511268944838682) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 50029859676187) (lf 15435874315) (lf 8191246166121964421146) (lf 50029859676187)) (node (lf 12684992669) (lf 11543756844) (lf 12684992669) (lf 12684992669)) (node (lf 123160269275294) (lf 14227947604) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309863) (lf 1103512761998884906) (lf 3309863) (lf 3309863))) (node (node (lf 15101075601) (lf 7822239228152575868956) (lf 855785096081817648) (lf 15101075601)) (node (lf 125908377182341) (lf 1026937269984591924) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143297191) (lf 1117018059967381604) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342667) (lf 1130534361910591562) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1106053) (lf 3277151) (lf 7969660047360073564168) (lf 1106053)) (node (lf 29139809902627) (lf 8486403079600620503068) (lf 891820490707484740) (lf 29139809902627)) (node (lf 48933166964805) (lf 8456585268) (lf 48933166964805) (lf 48933166964805)) (node (lf 58830516477995) (lf 1130485978969063432) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 9887580933094851559428) (lf 900805696441352220) (lf 7969660049559096819724) (lf 9887580933094851559428)) (node (lf 97318390292645) (lf 100062672109608) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 105561572507706) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 1130500273425743892) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 1026920777309929483) (lf 8191246162823429537812) (lf 7748434236364146507923)) (node (lf 11363716796102272647188) (lf 954857684640104492) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709622493385) (lf 105561572720704) (lf 123709622493385) (lf 123709622493385)) (node (lf 3547567) (lf 1103490771363348516) (lf 3547567) (lf 3547567))) (node (node (lf 1279072873654419468) (lf 1035953267681312868) (lf 1071957877390688292) (lf 1279072873654419468)) (node (lf 105565935550638) (lf 1116987274044571692) (lf 105565935550638) (lf 105565935550638)) (node (lf 1859683) (lf 16643981418) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 138001998348358) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3457383) (lf 8191093033839028895752) (lf 1089541)) (node (lf 1368103) (lf 954848890023739420) (lf 999917876880851032) (lf 1368103)) (node (lf 119311039013063) (lf 8412580088802280210486) (lf 119311039013063) (lf 119311039013063)) (node (lf 69826438291535) (lf 1130512367248523272) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 647215) (lf 116557292929064) (lf 828755799320117260) (lf 647215)) (node (lf 1433647) (lf 1026926274868150312) (lf 1433647) (lf 1433647)) (node (lf 745555) (lf 116554273030202) (lf 745555) (lf 745555)) (node (lf 206716307161204) (lf 1130494776001740822) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1237015) (lf 9329000506) (lf 891813891356016662) (lf 1237015)) (node (lf 105015777091735) (lf 94564040261676) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033349713947) (lf 136352864600136) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 138001058676774) (lf 3260687) (lf 3260687))) (node (node (lf 4228112407) (lf 900805692213231644) (lf 855785095410728998) (lf 4228112407)) (node (lf 12953559225) (lf 8456192052) (lf 12953559225) (lf 12953559225)) (node (lf 13134604253569890156580) (lf 1117009263874359380) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3522875) (lf 1130514569895690302) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3506547) (lf 936849886690279432) (lf 11074117765)) (node (lf 22542605918217) (lf 94561490010152) (lf 8191246189211708604484) (lf 22542605918217)) (node (lf 58829979639883) (lf 12214681654) (lf 58829979639883) (lf 58829979639883)) (node (lf 974947) (lf 1103466580496564236) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 94561892663303) (lf 7969876222341210996748) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 1032232) (lf 12819226795) (lf 12819226795)) (node (lf 121510330785989) (lf 126450951569466) (lf 121510330785989) (lf 121510330785989)) (node (lf 1711434936395595868) (lf 1103503964563554326) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1220745) (lf 1008916276754251848) (lf 828755800259641370) (lf 1220745)) (node (lf 16711688377) (lf 8265042159511796252716) (lf 16711688377) (lf 16711688377)) (node (lf 123160135106716) (lf 1008916276150272072) (lf 123160135106716) (lf 123160135106716)) (node (lf 3293467) (lf 134702523826218) (lf 3293467) (lf 3293467))) (node (node (lf 1581215) (lf 864776894657495068) (lf 8781623047872106397734) (lf 1581215)) (node (lf 13624729795) (lf 1117002666804314164) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219142) (lf 8456585306) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3162439) (lf 1103496271203270726) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740061023700435124228) (lf 3506557) (lf 7969930263337716285448) (lf 9740061023700435124228)) (node (lf 783720904639398026) (lf 109955995041832) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 1008906379203444790) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 1103496267310956556) (lf 2023635) (lf 2023635))) (node (node (lf 1712273) (lf 123154362794036) (lf 7969732111551181389844) (lf 1712273)) (node (lf 12953460909) (lf 123152416636968) (lf 12953460909) (lf 12953460909)) (node (lf 6375923735) (lf 123158187999296) (lf 6375923735) (lf 6375923735)) (node (lf 14093884496544902398014) (lf 1103500666297057306) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 50031738740763) (lf 1008922873824018516) (lf 8781650062872800903194) (lf 50031738740763)) (node (lf 35738356244527) (lf 954857686116761644) (lf 35738356244527) (lf 35738356244527)) (node (lf 14966964382) (lf 15301640282) (lf 14966964382) (lf 14966964382)) (node (lf 3457321) (lf 1130507971886301232) (lf 3457321) (lf 3457321))) (node (node (lf 2885984291) (lf 819740901202378780) (lf 972878686393663536) (lf 2885984291)) (node (lf 8412670170696942895236) (lf 126450683035700) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16711999717) (lf 136347898544234) (lf 16711999717) (lf 16711999717)) (node (lf 3342673) (lf 1130525566220091472) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 1103512765085892696) (lf 155653)) (node (lf 6644129827) (lf 1116978477548388380) (lf 7969876242132420296752) (lf 6644129827)) (node (lf 6912811079) (lf 1035951066443415604) (lf 6912811079) (lf 6912811079)) (node (lf 1876169) (lf 138000118751274) (lf 1876169) (lf 1876169))) (node (node (lf 1138699) (lf 3441023) (lf 5682263784414951669772) (lf 1138699)) (node (lf 26941055131685) (lf 7113965608) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 1035927976967716918) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 1103512759985618956) (lf 1859795) (lf 1859795))) (node (node (lf 5570207763) (lf 9060728884) (lf 828759098391920660) (lf 5570207763)) (node (lf 3691421747) (lf 1117018059967332392) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 12885934144) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 1130494776941264932) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957989897410068490) (lf 123151745499147) (lf 828755800930730020) (lf 85232590957989897410068490)) (node (lf 69823350956063) (lf 8412724198492798189612) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348696) (lf 125359358771296) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260715) (lf 1103496269726875696) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1138823) (lf 3514795) (lf 7305586267904576503816) (lf 1138823)) (node (lf 55528894308389) (lf 10469720092) (lf 1071964475802632260) (lf 55528894308389)) (node (lf 48933703852101) (lf 954863182198292534) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742821) (lf 1103473177297993736) (lf 7315742821) (lf 7315742821))) (node (node (lf 702640716170477700) (lf 94560953106439) (lf 7453160222693544607756) (lf 702640716170477700)) (node (lf 103915460059277) (lf 116553870164008) (lf 103915460059277) (lf 103915460059277)) (node (lf 1513262256791076880) (lf 109958276907066) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8523800679) (lf 1103489670777962516) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801187861) (lf 100064887128118) (lf 6125057705276382412822) (lf 46732801187861)) (node (lf 30239992635415) (lf 94566456131628) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885013) (lf 1035933474525855808) (lf 16711885013) (lf 16711885013)) (node (lf 3260681) (lf 1130517866685792292) (lf 3260681) (lf 3260681))) (node (node (lf 86322065875085) (lf 126452293746699) (lf 7674737337554715590692) (lf 86322065875085)) (node (lf 1581121) (lf 100062672109620) (lf 1581121) (lf 1581121)) (node (lf 6913024067) (lf 1035944469373599828) (lf 6913024067) (lf 6913024067)) (node (lf 3522869) (lf 114361558327376) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409392645) (lf 3457387) (lf 828755799051681800) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 1116978477548650524) (lf 7969876249829001691198) (lf 88859811120682653817520134)) (node (lf 13490512009) (lf 900819987072614454) (lf 13490512009) (lf 13490512009)) (node (lf 16040911023) (lf 1130522262853320712) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433745) (lf 125353654517800) (lf 8191120057635816423436) (lf 1433745)) (node (lf 3154468903) (lf 1035937872303685672) (lf 3154468903) (lf 3154468903)) (node (lf 116562394103954) (lf 123151745499194) (lf 116562394103954) (lf 116562394103954)) (node (lf 16711884985) (lf 138001058545686) (lf 16711884985) (lf 16711884985))) (node (node (lf 12282159251) (lf 9329164346) (lf 7305766419586253045782) (lf 12282159251)) (node (lf 105015642742935) (lf 1116987273641410604) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825607806998102042) (lf 9150539933640156676168) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277077) (lf 1103492970520854566) (lf 3277077) (lf 3277077))) (node (node (lf 1564831) (lf 1035913683047612444) (lf 972878685722574886) (lf 1564831)) (node (lf 4765294659) (lf 1026926274868150324) (lf 4765294659) (lf 4765294659)) (node (lf 15906676933) (lf 123152416637018) (lf 15906676933) (lf 15906676933)) (node (lf 3375425) (lf 1103512763341062206) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 3449251) (lf 7305766411889671651336) (lf 1105927)) (node (lf 1333091880732491784) (lf 11543085096) (lf 7674755370644922777670) (lf 1333091880732491784)) (node (lf 99740291233317385788735498) (lf 8486457137089800208438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 1130494775330652172) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 94567060717612) (lf 8191264172823892541452) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 116555346772008) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002018649834406036) (lf 136347898544186) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007261) (lf 1130493676758532122) (lf 2007261) (lf 2007261))) (node (node (lf 14564139157) (lf 109960223506504) (lf 891813891624452122) (lf 14564139157)) (node (lf 32439015923739) (lf 116559775957036) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338079) (lf 1035937873914544200) (lf 6510338079) (lf 6510338079)) (node (lf 3522845) (lf 1130512369530224682) (lf 3522845) (lf 3522845))) (node (node (lf 1843357) (lf 1026906483658752028) (lf 936849888971980842) (lf 1843357)) (node (lf 1613893) (lf 15301640244) (lf 1613893) (lf 1613893)) (node (lf 15504007335) (lf 1035951066711900256) (lf 15504007335) (lf 15504007335)) (node (lf 3342663) (lf 1103512763877933126) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3424599) (lf 7305541231908302716936) (lf 155659)) (node (lf 15235063971) (lf 7822284264148849655836) (lf 882809992917844030) (lf 15235063971)) (node (lf 927851487757353094) (lf 1035953265466703924) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030211084363) (lf 138002266234954) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 614411) (lf 9060024331) (lf 6493920523659648335884) (lf 614411)) (node (lf 59926403964965) (lf 864791188308672552) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893198023) (lf 900825483422728250) (lf 13893198023) (lf 13893198023)) (node (lf 991349) (lf 1103466581033435156) (lf 991349) (lf 991349))) (node (node (lf 5570256915) (lf 864791188308672523) (lf 936849887495585812) (lf 5570256915)) (node (lf 3691405347) (lf 8456585256) (lf 3691405347) (lf 3691405347)) (node (lf 6510288969) (lf 9150539929242110165056) (lf 6510288969) (lf 6510288969)) (node (lf 3285391) (lf 1130500274499485732) (lf 3285391) (lf 3285391))) (node (node (lf 85772310036618) (lf 8456454155) (lf 7969786163542802956324) (lf 85772310036618)) (node (lf 96111964126363120197550110) (lf 8486529189186280128556) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025179345) (lf 15033417824) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391789) (lf 1103503966308384816) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204363) (lf 3424613) (lf 828747002958528520) (lf 1204363)) (node (lf 125905692565667) (lf 10469851164) (lf 999907981276201030) (lf 125905692565667)) (node (lf 12101460473106039095364) (lf 100062672142390) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1941677) (lf 1130500272620437512) (lf 1941677) (lf 1941677))) (node (node (lf 253969) (lf 100064618266664) (lf 8191048000041778364428) (lf 253969)) (node (lf 103915460010125) (lf 126450682773544) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206729) (lf 737338) (lf 15101206729) (lf 15101206729)) (node (lf 7986798647) (lf 1130517865612050452) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981059645083369476) (lf 109960223064122) (lf 6494001593950499291158) (lf 10182981059645083369476)) (node (lf 65424633159703) (lf 8412535047308448284716) (lf 65424633159703) (lf 65424633159703)) (node (lf 1117015867454554312) (lf 105561572851776) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195149) (lf 1103512761596231716) (lf 3195149) (lf 3195149))) (node (node (lf 12684861581) (lf 9329164394) (lf 7969930278730879074340) (lf 12684861581)) (node (lf 175926223028272) (lf 475188) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 9150593983432754987092) (lf 1876069) (lf 1876069)) (node (lf 3473719) (lf 134705074077790) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 7305703361494888349704) (lf 4630683653)) (node (lf 127005875298467) (lf 1008892086894460956) (lf 8191246185913173721150) (lf 127005875298467)) (node (lf 14564270277) (lf 900819988146356278) (lf 14564270277) (lf 14564270277)) (node (lf 1958065) (lf 1130534357481406472) (lf 1958065) (lf 1958065))) (node (node (lf 1695883) (lf 126453166161960) (lf 909828289194442764) (lf 1695883)) (node (lf 7449468967) (lf 14227767336) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 8456454202) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007723) (lf 1103490770423824406) (lf 1007723) (lf 1007723))) (node (node (lf 14563860629) (lf 954868679756480523) (lf 7969876227838769135638) (lf 14563860629)) (node (lf 9076653869361651925142) (lf 8265006130714777223212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869853) (lf 1035937872303833160) (lf 6241869853) (lf 6241869853)) (node (lf 3227927) (lf 1103500667102363686) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 94568469331996) (lf 8191210143922015158310) (lf 14966579355)) (node (lf 5570617411) (lf 105561572507700) (lf 5570617411) (lf 5570617411)) (node (lf 1892455) (lf 125351439925338) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 1103496271069052996) (lf 3522881) (lf 3522881)))) (node (node (node (lf 581639) (lf 3187075) (lf 7305793433487435923464) (lf 581639)) (node (lf 58827831861283) (lf 1026915279751708712) (lf 8191327255104513048646) (lf 58827831861283)) (node (lf 113263322349706) (lf 1026920777310224438) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023669) (lf 138001058463756) (lf 2023669) (lf 2023669))) (node (node (lf 1187981) (lf 105557411659787) (lf 8781650055176219508748) (lf 1187981)) (node (lf 91880723694654925561987088) (lf 125351037190184) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6376071239) (lf 8265042170506912530496) (lf 6376071239) (lf 6376071239)) (node (lf 1810621) (lf 134702523695130) (lf 1810621) (lf 1810621))) (node (node (lf 14564139145) (lf 15033491552) (lf 1071957876719599642) (lf 14564139145)) (node (lf 11585104749883086422042) (lf 126455380754476) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8523603999) (lf 123159530176596) (lf 8523603999) (lf 8523603999)) (node (lf 3211559) (lf 1103500667370799146) (lf 3211559) (lf 3211559))) (node (node (lf 1581201) (lf 7084369465202851627036) (lf 7969876238833885413418) (lf 1581201)) (node (lf 125907571876035) (lf 1032244) (lf 125907571876035) (lf 125907571876035)) (node (lf 16577781927) (lf 123153758896224) (lf 16577781927) (lf 16577781927)) (node (lf 3195211) (lf 1103500669518282826) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 7231790284410349322248) (lf 548883)) (node (lf 12013887651) (lf 109961632350236) (lf 972881985465417790) (lf 12013887651)) (node (lf 1035941177349128326) (lf 1117019159478976564) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076801099) (lf 1130480481410842632) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1663115) (lf 85764591550475) (lf 7305577262904345001996) (lf 1663115)) (node (lf 59926403915789) (lf 1008906378532012072) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714439) (lf 1026926274868150330) (lf 16040714439) (lf 16040714439)) (node (lf 2040053) (lf 1130494775867523092) (lf 2040053) (lf 2040053))) (node (node (lf 14161207443) (lf 12214255627) (lf 8191237155624174780436) (lf 14161207443)) (node (lf 29140480991253) (lf 864785690750517292) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769429) (lf 1035933474257322048) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 1103486373316771876) (lf 3350935) (lf 3350935))) (node (node (lf 51129237069837) (lf 1117015860944044043) (lf 936849888569327652) (lf 51129237069837)) (node (lf 106115691372719) (lf 1035922480751755308) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305041) (lf 15301853284) (lf 15101305041) (lf 15101305041)) (node (lf 3244337) (lf 138001461477438) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3359079) (lf 7305649318299359805448) (lf 1597587)) (node (lf 1026915284114751620) (lf 8265096193911231774748) (lf 972891881070067792) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 7822284278442500816950) (lf 119310502125765) (lf 119310502125765)) (node (lf 61030076833871) (lf 1103489669972656136) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 385035) (lf 109960223064104) (lf 828753600296828940) (lf 385035)) (node (lf 8707709976289488486540) (lf 12885426216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 868410) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 1130488178931875862) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 9060433978) (lf 8191102048734865047574) (lf 14295408773)) (node (lf 105015777091763) (lf 864785690750566444) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909905995) (lf 125357748158536) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162383) (lf 1130500274633703462) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 819740897712603164) (lf 828759099599880230) (lf 2080595991)) (node (lf 12953575609) (lf 125351036928052) (lf 12953575609) (lf 12953575609)) (node (lf 13134604257418382426180) (lf 1026937271729553492) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3440955) (lf 138004682702958) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074084997) (lf 3359091) (lf 882806691161735176) (lf 11074084997)) (node (lf 1035927981531652230) (lf 1035913684658733084) (lf 8781650082664010203198) (lf 1035927981531652230)) (node (lf 14564270217) (lf 123157516910646) (lf 14564270217) (lf 14564270217)) (node (lf 1712305) (lf 1130484879725854732) (lf 1712305) (lf 1712305))) (node (node (lf 1433759) (lf 9060728872) (lf 7231979437793722482700) (lf 1433759)) (node (lf 12819243183) (lf 15435874344) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726246480931749908) (lf 123153758814266) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007709) (lf 1130517865746268182) (lf 1007709) (lf 1007709))) (node (node (lf 12416376969) (lf 105561572507659) (lf 7453223280784909303834) (lf 12416376969)) (node (lf 12953526455) (lf 9150449846254446313516) (lf 12953526455) (lf 12953526455)) (node (lf 15101305045) (lf 8412724213885960978504) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 1103512761730449446) (lf 3195163) (lf 3195163))) (node (node (lf 1302685) (lf 9150359765465805717532) (lf 8191246172719034187814) (lf 1302685)) (node (lf 13624713411) (lf 1008916274136809524) (lf 13624713411) (lf 13624713411)) (node (lf 65428391780423) (lf 1117019159478976602) (lf 65428391780423) (lf 65428391780423)) (node (lf 3260741) (lf 1103512763743715396) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1630343) (lf 3416479) (lf 7674737322161552801800) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 94566456066088) (lf 8191327260602071187536) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 100064014581814) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 1103490769752735756) (lf 2007219) (lf 2007219))) (node (node (lf 11879456905) (lf 425995) (lf 828752501322055700) (lf 11879456905)) (node (lf 11215908654132547092496) (lf 8456454184) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 6376022039) (lf 900825487046672448) (lf 6376022039) (lf 6376022039)) (node (lf 69826438225983) (lf 1130512368456482842) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50029725442067) (lf 868363) (lf 8191264180520473935898) (lf 50029725442067)) (node (lf 105565801250972) (lf 954857685043019820) (lf 105565801250972) (lf 105565801250972)) (node (lf 15034212510) (lf 136353669906516) (lf 15034212510) (lf 15034212510)) (node (lf 3326247) (lf 1130534359763107882) (lf 3326247) (lf 3326247))) (node (node (lf 1008911880251736208) (lf 8264961085922410414108) (lf 882806693846089776) (lf 1008911880251736208)) (node (lf 1026937276696404162) (lf 1117009263874179124) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 135805189808295) (lf 125352782151780) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178833) (lf 1103500669920936016) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 6051207670890045292552) (lf 1138821)) (node (lf 55528088969251) (lf 900805694495195164) (lf 909834889216999492) (lf 55528088969251)) (node (lf 40136939708425) (lf 136347898544180) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261609034) (lf 1103466580228128776) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 9887652990688889487364) (lf 10469212171) (lf 8191020978444014092300) (lf 9887652990688889487364)) (node (lf 103915728511147) (lf 100064014286888) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750412361) (lf 13422362682) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523817079) (lf 134702523645972) (lf 8523817079) (lf 8523817079))) (node (node (lf 1220629) (lf 1035927978913873974) (lf 8191264177221939052564) (lf 1220629)) (node (lf 1387172460461588500) (lf 1008900880973856812) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 136904298930389) (lf 8486511185782886891584) (lf 136904298930389) (lf 136904298930389)) (node (lf 3383707) (lf 1130512369127571492) (lf 3383707) (lf 3383707))) (node (node (lf 10537361557) (lf 1117018059967332363) (lf 7231979450987862016036) (lf 10537361557)) (node (lf 105565935550622) (lf 12214255668) (lf 105565935550622) (lf 105565935550622)) (node (lf 6913040483) (lf 1032298) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 134703731900490) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3539303) (lf 828753600028393480) (lf 872488965)) (node (lf 56628540153895) (lf 954848891365916700) (lf 1071975470918910040) (lf 56628540153895)) (node (lf 14027399367) (lf 8486367065097252634678) (lf 14027399367) (lf 14027399367)) (node (lf 13503516619794991923246) (lf 1130514566271811592) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81605370723245044590002182) (lf 123154362794024) (lf 7010528436916257636364) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 105560230330408) (lf 3288719403) (lf 3288719403)) (node (lf 680003) (lf 1035944469373550650) (lf 680003) (lf 680003)) (node (lf 1693419988264583256) (lf 1130496975025029142) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3691175955) (lf 136348502523962) (lf 936849887629803542) (lf 3691175955)) (node (lf 135802505339063) (lf 1008900880973905964) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825608357357961290) (lf 13422805064) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293455) (lf 1130507971215212582) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 10469310492) (lf 882806693175001126) (lf 6375596055)) (node (lf 12953559217) (lf 900825483422728244) (lf 12953559217) (lf 12953559217)) (node (lf 107598678076771388835266596) (lf 116556689129556) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244351) (lf 1130517868430622782) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 972878683709308936) (lf 13221601413)) (node (lf 26940786663433) (lf 819749693805658152) (lf 7969930296323065118788) (lf 26940786663433)) (node (lf 58829979607107) (lf 136351656640566) (lf 58829979607107) (lf 58829979607107)) (node (lf 974931) (lf 1130488178260787212) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 94561892663307) (lf 7453376395475658784780) (lf 1187857)) (node (lf 16040452267) (lf 116554273030184) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237829) (lf 1117019159478976570) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056429) (lf 1130525562327777302) (lf 2056429) (lf 2056429))) (node (node (lf 1515669) (lf 1026930675263766600) (lf 7010528444612839030810) (lf 1515669)) (node (lf 136352328261814) (lf 8486403088396713525292) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 8486529204579442917448) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 138001058709546) (lf 3375389) (lf 3375389))) (node (node (lf 1843359) (lf 900805692213329948) (lf 828759099868315690) (lf 1843359)) (node (lf 14161600707) (lf 109959619084340) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219110) (lf 136347898544218) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211591) (lf 1130517868967493702) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205138888510980100) (lf 3539325) (lf 8191291192222633558024) (lf 9740205138888510980100)) (node (lf 95669055742090) (lf 426024) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449731147) (lf 1008906380545622070) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 1130517865075179532) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 125353386082356) (lf 828753600833699860) (lf 14027202705)) (node (lf 11879686289) (lf 1117015860944044072) (lf 11879686289) (lf 11879686289)) (node (lf 7986733079) (lf 125357211287616) (lf 7986733079) (lf 7986733079)) (node (lf 14093884496544365527102) (lf 1130522264061280282) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 50031738707987) (lf 1035944471588290644) (lf 828753601907441700) (lf 50031738707987)) (node (lf 69823350956091) (lf 9150539918246993887276) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 15435874394) (lf 1843297) (lf 1843297)) (node (lf 3522857) (lf 1103489672657010736) (lf 3522857) (lf 3522857))) (node (node (lf 2886000675) (lf 819740902544556060) (lf 999900284157935664) (lf 2886000675)) (node (lf 1026937276495052932) (lf 7114276916) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504023753) (lf 137998105485324) (lf 15504023753) (lf 15504023753)) (node (lf 3375445) (lf 1103512764549021776) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 1130534362850115672) (lf 286725)) (node (lf 11208532131) (lf 85770363158556) (lf 7969885249331675054128) (lf 11208532131)) (node (lf 6912794691) (lf 123152416636980) (lf 6912794691) (lf 6912794691)) (node (lf 2040009) (lf 138000521404464) (lf 2040009) (lf 2040009))) (node (node (lf 106507) (lf 3473791) (lf 6051198665889813790732) (lf 106507)) (node (lf 26941055131661) (lf 136347495333928) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 1035927978309894198) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 1130534357749841932) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 8456142859) (lf 7305703368091958116372) (lf 1812127763)) (node (lf 3959857203) (lf 125352782102568) (lf 3959857203) (lf 3959857203)) (node (lf 6510288981) (lf 8265096213702441074752) (lf 6510288981) (lf 6510288981)) (node (lf 3227907) (lf 1103475378200330276) (lf 3227907) (lf 3227907))) (node (node (lf 711654513434574986) (lf 126452897726554) (lf 828759099465662500) (lf 711654513434574986)) (node (lf 69823216705591) (lf 8486511174787770613804) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457315920) (lf 126458870415456) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309867) (lf 1130517867491098672) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204359) (lf 3539297) (lf 7674521149379438624776) (lf 1204359)) (node (lf 55528894341157) (lf 123155772080156) (lf 909835988728627270) (lf 55528894341157)) (node (lf 44535120437257) (lf 100061598400566) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742765) (lf 1130494775062216712) (lf 7315742765) (lf 7315742765))) (node (node (lf 774698310208405636) (lf 94560953106443) (lf 6272586616372495335436) (lf 774698310208405636)) (node (lf 103915728511141) (lf 6040272936) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396644407632502259728) (lf 1117002666804314170) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1040503) (lf 1130512368053829652) (lf 1040503) (lf 1040503))) (node (node (lf 46732801122309) (lf 100064618856502) (lf 6493992586751244533782) (lf 46732801122309)) (node (lf 34638307581975) (lf 7379517379178834346028) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272265) (lf 9150620994035402981440) (lf 15101272265) (lf 15101272265)) (node (lf 3293449) (lf 1103500666968145956) (lf 3293449) (lf 3293449))) (node (node (lf 103914386186381) (lf 136347495776267) (lf 7969885242734605287460) (lf 103914386186381)) (node (lf 175926223028272) (lf 100064014286900) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913024035) (lf 1117009263874228308) (lf 6913024035) (lf 6913024035)) (node (lf 3359031) (lf 138002669437008) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3539307) (lf 7305676339897124077576) (lf 2483134469)) (node (lf 88859811120685952419553286) (lf 8412724189696705167388) (lf 8781532989073698357310) (lf 88859811120685952419553286)) (node (lf 119311039013061) (lf 8265042165009354391606) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407076245678) (lf 1103503963624030216) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695889) (lf 126450682626055) (lf 828759097855049740) (lf 1695889)) (node (lf 4228243499) (lf 109958276907048) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 125351037190202) (lf 1744981) (lf 1744981)) (node (lf 1121531563521802424) (lf 1130507970141470742) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 819742003734659206) (lf 900825487650652224) (lf 7969849206241004863510) (lf 819742003734659206)) (node (lf 135802505322663) (lf 94566456180780) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810525) (lf 954873080621727816) (lf 1810525) (lf 1810525)) (node (lf 3293461) (lf 1130514568285077542) (lf 3293461) (lf 3293461))) (node (node (lf 1826975) (lf 1116978477548240924) (lf 999900283486847014) (lf 1826975)) (node (lf 5033730115) (lf 1035933474257109044) (lf 5033730115) (lf 5033730115)) (node (lf 15906676901) (lf 1117015860944044122) (lf 15906676901) (lf 15906676901)) (node (lf 3408193) (lf 1130534361105285182) (lf 3408193) (lf 3408193)))) (node (node (node (lf 73735) (lf 3473785) (lf 7674701293364533772296) (lf 73735)) (node (lf 1400875) (lf 954857684640038952) (lf 8191264204709729747014) (lf 1400875)) (node (lf 113263322349706) (lf 954863183674900534) (lf 113263322349706) (lf 113263322349706)) (node (lf 811059) (lf 1130496974353940492) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 94566456066059) (lf 8781559983183671934988) (lf 5435957257)) (node (lf 1450033) (lf 1117009263874179112) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 109964048269376) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007229) (lf 1130494776270176282) (lf 2007229) (lf 2007229))) (node (node (lf 1515657) (lf 109959619084299) (lf 909828290133966874) (lf 1515657)) (node (lf 11585104751532957909034) (lf 11543461932) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8523604059) (lf 109959619362888) (lf 8523604059) (lf 8523604059)) (node (lf 3178789) (lf 1130514568553513002) (lf 3178789) (lf 3178789))) (node (node (lf 12953297041) (lf 1035913683047710748) (lf 999900283755282474) (lf 12953297041)) (node (lf 55531042054213) (lf 15435874356) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911047) (lf 9150621011627589025888) (lf 16040911047) (lf 16040911047)) (node (lf 3457353) (lf 1130534361642156102) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 286731) (lf 3490135) (lf 7969624018563054534664) (lf 286731)) (node (lf 11476983971) (lf 8412580074508629049372) (lf 891817192172601406) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 1117018059967332404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030211084331) (lf 138003608412254) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1155211) (lf 100064618266635) (lf 828743704692031500) (lf 1155211)) (node (lf 26941055082509) (lf 900819985864507432) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 12885426234) (lf 14966972619) (lf 14966972619)) (node (lf 958565) (lf 1130488178797658132) (lf 958565) (lf 958565))) (node (node (lf 10134659219) (lf 900819990092513334) (lf 999900282278887444) (lf 10134659219)) (node (lf 12282388643) (lf 136347898544168) (lf 12282388643) (lf 12282388643)) (node (lf 8120967257) (lf 954868682575216704) (lf 8120967257) (lf 8120967257)) (node (lf 3293443) (lf 134702523777060) (lf 3293443) (lf 3293443))) (node (node (lf 86871821664394) (lf 9329164378) (lf 855785095276511268) (lf 86871821664394)) (node (lf 96114251527134608856825886) (lf 9150611975841031946284) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101321433) (lf 126459138850916) (lf 15101321433) (lf 15101321433)) (node (lf 3457325) (lf 1130525564072607792) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3457381) (lf 7305604282303086018568) (lf 1335435)) (node (lf 125905692565637) (lf 136349911810076) (lf 1071965575314260038) (lf 125905692565637)) (node (lf 12101460469257547055112) (lf 100064014319670) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906676909) (lf 134702523547656) (lf 15906676909) (lf 15906676909))) (node (node (lf 385041) (lf 100059182333963) (lf 8781343810401557757964) (lf 385041)) (node (lf 6936768500368374268044) (lf 7114014760) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027399313) (lf 15033172026) (lf 14027399313) (lf 14027399313)) (node (lf 974903) (lf 1103500665894404116) (lf 974903) (lf 974903))) (node (node (lf 10537312403) (lf 109955995090955) (lf 828753600967917590) (lf 10537312403)) (node (lf 11437512784544503578662) (lf 8486322023603420708908) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52233044189259) (lf 116561655005256) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244301) (lf 1130534359360454692) (lf 3244301) (lf 3244301))) (node (node (lf 14832345229) (lf 136348502573176) (lf 8191291207615796346916) (lf 14832345229)) (node (lf 21475369008) (lf 116553870164020) (lf 21475369008) (lf 21475369008)) (node (lf 59930162520101) (lf 1008922873220038740) (lf 59930162520101) (lf 59930162520101)) (node (lf 3522871) (lf 122058139721822) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630814725) (lf 3309935) (lf 7969786148149640167432) (lf 4630814725)) (node (lf 819750800901554310) (lf 8486529180390187106332) (lf 7969930293024530235454) (lf 819750800901554310)) (node (lf 13490495625) (lf 900819989488533558) (lf 13490495625) (lf 13490495625)) (node (lf 16040730801) (lf 666609718516678668) (lf 16040730801) (lf 16040730801))) (node (node (lf 1302663) (lf 9329000488) (lf 936849886958714892) (lf 1302663)) (node (lf 7449600047) (lf 737320) (lf 7449600047) (lf 7449600047)) (node (lf 51132995510293) (lf 1035951066443415610) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007707) (lf 1130512368188047382) (lf 1007707) (lf 1007707))) (node (node (lf 1237129) (lf 1008911878707740736) (lf 7969885235038023893014) (lf 1237129)) (node (lf 9076626847213796245654) (lf 8412580083304722071596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321749) (lf 109958277054536) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 1130522264866586662) (lf 3277079) (lf 3277079))) (node (node (lf 12819095703) (lf 7822194192156302082076) (lf 7969876236634862157862) (lf 12819095703)) (node (lf 5570650179) (lf 13422362676) (lf 5570650179) (lf 5570650179)) (node (lf 61029808365639) (lf 1117018059967332442) (lf 61029808365639) (lf 61029808365639)) (node (lf 3547567) (lf 1103500669115629636) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122439) (lf 3219847) (lf 7674728314962298044424) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 1035922479140667432) (lf 8781623065464292442182) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 1035927976699183158) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 1130507969470382092) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 109960223064116) (lf 7305586274501646270484) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 126450683035688) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6376071191) (lf 8486403099391829803072) (lf 6376071191) (lf 6376071191)) (node (lf 1126034063100707004) (lf 138001058578458) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 972878684649324680) (lf 15033171979) (lf 7453340374375221149722) (lf 972878684649324680)) (node (lf 12953559213) (lf 11543593004) (lf 12953559213) (lf 12953559213)) (node (lf 105785658228184424664121374) (lf 125358553464916) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227943) (lf 1130522265135022122) (lf 3227943) (lf 3227943))) (node (node (lf 1843345) (lf 7379517370382741323804) (lf 7969885246033140170794) (lf 1843345)) (node (lf 125908377182403) (lf 116554273030196) (lf 125908377182403) (lf 125908377182403)) (node (lf 15503777959) (lf 1117015861346893920) (lf 15503777959) (lf 15503777959)) (node (lf 3244363) (lf 1130522267282505802) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548899) (lf 3490139) (lf 7305577260705321746440) (lf 548899)) (node (lf 15235113123) (lf 8265042150715703230492) (lf 999903583229689918) (lf 15235113123)) (node (lf 1646665) (lf 126452293746740) (lf 1646665) (lf 1646665)) (node (lf 61030076801067) (lf 1130484879457419272) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1155085) (lf 85765799510027) (lf 7453151215494289850380) (lf 1155085)) (node (lf 11068532857727317475340) (lf 1026920777309929512) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040845519) (lf 1035933474257109050) (lf 16040845519) (lf 16040845519)) (node (lf 2007269) (lf 1103475377126588436) (lf 2007269) (lf 2007269))) (node (node (lf 12013756563) (lf 954863185621057590) (lf 7674737328758622568468) (lf 12013756563)) (node (lf 1387172460461703204) (lf 900814488306352172) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526426865737) (lf 105560230543424) (lf 66526426865737) (lf 66526426865737)) (node (lf 3449251) (lf 1130507971080994852) (lf 3449251) (lf 3449251))) (node (node (lf 1279072873654468628) (lf 123154363039840) (lf 972878685588357156) (lf 1279072873654468628)) (node (lf 106115691372703) (lf 1116987273641803820) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101272273) (lf 136354877866086) (lf 15101272273) (lf 15101272273)) (node (lf 3309873) (lf 134703329247300) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3408231) (lf 7674584199774221926408) (lf 1597603)) (node (lf 125355399856260) (lf 8412670146501176623132) (lf 999913478834339920) (lf 125355399856260)) (node (lf 13490512069) (lf 864791190053584950) (lf 13490512069) (lf 13490512069)) (node (lf 61030076833839) (lf 1130511267736879112) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385055) (lf 1105960) (lf 7453232280287582666764) (lf 385055)) (node (lf 8707709974640019669132) (lf 105559156588584) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 696403) (lf 16643981370) (lf 696403) (lf 696403)) (node (lf 2039929) (lf 1130493676490096662) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670533) (lf 9328869434) (lf 828759098526138390) (lf 117108525670533)) (node (lf 101717107957927) (lf 11543199788) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909905947) (lf 126457259802696) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 134702523793446) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 85765799608348) (lf 7305703377987562766374) (lf 4228112411)) (node (lf 12953575601) (lf 126450682773556) (lf 12953575601) (lf 12953575601)) (node (lf 13134604257418382426148) (lf 9150621005030519259220) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3473723) (lf 1130511271360757822) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221568645) (lf 3391859) (lf 891813890416492552) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 85770363551772) (lf 7674737355146901635140) (lf 8486322024707295297670)) (node (lf 7969930299079227113608) (lf 125356540198966) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130857723101360) (lf 1103464381473275916) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1695903) (lf 8456044555) (lf 7453340366678639755276) (lf 1695903)) (node (lf 16040468655) (lf 868392) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400518164) (lf 125351439925306) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958573) (lf 1103500666028621846) (lf 958573) (lf 958573))) (node (node (lf 14563860617) (lf 13422878792) (lf 828753601236353050) (lf 14563860617)) (node (lf 136902151184567) (lf 864785694911365164) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101304989) (lf 1008916274808094792) (lf 15101304989) (lf 15101304989)) (node (lf 3244315) (lf 1130534359494672422) (lf 3244315) (lf 3244315))) (node (node (lf 12953313437) (lf 819740897712701468) (lf 7969930279830390702118) (lf 12953313437)) (node (lf 14161584323) (lf 1026930672914726964) (lf 14161584323) (lf 14161584323)) (node (lf 65428391780391) (lf 126452293746778) (lf 65428391780391) (lf 65428391780391)) (node (lf 3293509) (lf 1130534361507938372) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1122313) (lf 3441021) (lf 7969885227341442498568) (lf 1122313)) (node (lf 96218878664867) (lf 100059182432296) (lf 8781623070961850581072) (lf 96218878664867)) (node (lf 7449747535) (lf 8412724203990356328502) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 1130512367516958732) (lf 2056439) (lf 2056439))) (node (node (lf 14026940553) (lf 116557292929076) (lf 7305649324896429572116) (lf 14026940553)) (node (lf 11879702701) (lf 1026943867054456872) (lf 11879702701) (lf 11879702701)) (node (lf 5570617367) (lf 116561118134336) (lf 5570617367) (lf 5570617367)) (node (lf 14093884496544902529118) (lf 1130514567479771162) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 50031738724379) (lf 16644104312) (lf 7969930273233320935450) (lf 50031738724379)) (node (lf 1564735) (lf 8412670155297269645356) (lf 1564735) (lf 1564735)) (node (lf 123160269275294) (lf 14228111444) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408169) (lf 134702523875376) (lf 3408169) (lf 3408169))) (node (node (lf 1335331) (lf 8412535038512355262492) (lf 891813893100847152) (lf 1335331)) (node (lf 954873085387358340) (lf 116556688949300) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076870067985174806694) (lf 126452293779558) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211601) (lf 1130522267685158992) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 6124994647185017716744) (lf 1204357)) (node (lf 55528894275619) (lf 9150485866255372320796) (lf 936856486981271620) (lf 55528894275619)) (node (lf 48933703852103) (lf 864791188308705334) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288176133265261609002) (lf 1130488177992351752) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 95118293082253) (lf 85767946993675) (lf 8781316788803793485836) (lf 95118293082253)) (node (lf 97318390292621) (lf 105557411708968) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750363153) (lf 954873077803057210) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147495) (lf 138001058529300) (lf 8121147495) (lf 8121147495))) (node (node (lf 29139004465171) (lf 100062672109575) (lf 7969930269934786052116) (lf 29139004465171)) (node (lf 1499191) (lf 1026915279751774252) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 9150593972437638709312) (lf 15101272277) (lf 15101272277)) (node (lf 3178761) (lf 1103492970386636836) (lf 3178761) (lf 3178761))) (node (node (lf 10537361549) (lf 125352782102539) (lf 7305793448880598712356) (lf 10537361549)) (node (lf 105565935485086) (lf 100061598367796) (lf 105565935485086) (lf 105565935485086)) (node (lf 7181475939) (lf 16644030584) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 138002266783818) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3359083) (lf 7305658325498614562824) (lf 1409359877)) (node (lf 56628540203047) (lf 1008892084881145884) (lf 1071978769453793374) (lf 56628540203047)) (node (lf 114912455614601) (lf 864791191127326774) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503584176538449985582) (lf 1103496267042521096) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1187979) (lf 123151745089547) (lf 7305676342096147333132) (lf 1187979)) (node (lf 3288719399) (lf 105561572507688) (lf 3288719399) (lf 3288719399)) (node (lf 679955) (lf 116555346772026) (lf 679955) (lf 679955)) (node (lf 206716307144792) (lf 1103478675795738646) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 3691241495) (lf 136347495383051) (lf 972878684648833046) (lf 3691241495)) (node (lf 101717107859607) (lf 1026915279751823404) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 8265096218100487585864) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326223) (lf 1103489671985922086) (lf 3326223) (lf 3326223))) (node (node (lf 6375858207) (lf 954848888546983964) (lf 891813892429758502) (lf 6375858207)) (node (lf 12953526449) (lf 12885426228) (lf 12953526449) (lf 12953526449)) (node (lf 13134604257418382180388) (lf 1117009264277127252) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3277119) (lf 1103500668712976446) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074183301) (lf 3375481) (lf 999900281473581064) (lf 11074183301)) (node (lf 26940786647049) (lf 94561892663336) (lf 8191291225207982391364) (lf 26940786647049)) (node (lf 12175256455500754599946) (lf 12214845494) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974899) (lf 1103472078054785036) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 864785690750451723) (lf 7969885229540465754124) (lf 1140957193)) (node (lf 12819226791) (lf 1008922871206674472) (lf 12819226791) (lf 12819226791)) (node (lf 119311307415701) (lf 126452293746746) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056413) (lf 1103512760656707606) (lf 2056413) (lf 2056413))) (node (node (lf 1777813) (lf 1035937874518523976) (lf 7453250302382673575962) (lf 1777813)) (node (lf 34638576115755) (lf 900814490588217388) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510338139) (lf 9150611991234194735176) (lf 6510338139) (lf 6510338139)) (node (lf 3391773) (lf 1130507971483648042) (lf 3391773) (lf 3391773))) (node (node (lf 15101075615) (lf 10469408796) (lf 882806693443436586) (lf 15101075615)) (node (lf 15235342531) (lf 14227767348) (lf 15235342531) (lf 15235342531)) (node (lf 13208400238163494748198) (lf 8486529217773582450784) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3227975) (lf 1103500669249847366) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 8191327221019652587528) (lf 79791760605864921497911300)) (node (lf 94569476931722) (lf 123151745187880) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989319) (lf 8486529194683838267446) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 1103500665357533196) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 125351036878859) (lf 7305658332095684329492) (lf 1204243)) (node (lf 12953460881) (lf 123153758814248) (lf 12953460881) (lf 12953460881)) (node (lf 12618104422856315781190) (lf 126456722931776) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3162371) (lf 1130525562596212762) (lf 3162371) (lf 3162371))) (node (node (lf 85231410240267290920763402) (lf 1117009264881107028) (lf 7305658340891777351716) (lf 85231410240267290920763402)) (node (lf 35738356211759) (lf 954857687458938924) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690051153) (lf 868442) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162411) (lf 1103490772168654896) (lf 3162411) (lf 3162411))) (node (node (lf 3422871587) (lf 10469457948) (lf 1071957878195994672) (lf 3422871587)) (node (lf 1026937276696404100) (lf 136347495645236) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2040039) (lf 137999045009434) (lf 2040039) (lf 2040039)) (node (lf 3391829) (lf 1130534362313244752) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 1130534363252768862) (lf 548869)) (node (lf 11476967587) (lf 7379562406379015110684) (lf 7969930285327948841008) (lf 11476967587)) (node (lf 6912860231) (lf 1117015860944044084) (lf 6912860231) (lf 6912860231)) (node (lf 136354878750920) (lf 138001460928574) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 221195) (lf 3506559) (lf 6124985642184786214924) (lf 221195)) (node (lf 59926672416811) (lf 8456142888) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966989007) (lf 1116992771199942710) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 1103464382010146836) (lf 1728691) (lf 1728691))) (node (node (lf 3422740499) (lf 100059450884107) (lf 882806691967041556) (lf 3422740499)) (node (lf 3557187603) (lf 126452293746728) (lf 3557187603) (lf 3557187603)) (node (lf 5973385289) (lf 8412670166292385923136) (lf 5973385289) (lf 5973385289)) (node (lf 3252619) (lf 1130496975964553252) (lf 3252619) (lf 3252619))) (node (node (lf 711654513434574986) (lf 9329000538) (lf 7231916400593078714404) (lf 711654513434574986)) (node (lf 69823216705583) (lf 9150593961442522431532) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401323098192) (lf 15033253984) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326251) (lf 1103500667773452336) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335431) (lf 3375461) (lf 7969669054559328321544) (lf 1335431)) (node (lf 55528894275589) (lf 125354795368476) (lf 936857586492899398) (lf 55528894275589)) (node (lf 48933166948361) (lf 1026920777309962294) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693613) (lf 1130496974085505032) (lf 7315693613) (lf 7315693613))) (node (node (lf 774704907479523466) (lf 94567328481320) (lf 7010456379322219577356) (lf 774704907479523466)) (node (lf 97318390243469) (lf 123151745237032) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448521) (lf 109959619084346) (lf 14027448521) (lf 14027448521)) (node (lf 8523800631) (lf 1130514567077117972) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182836931262867980292) (lf 100064014286859) (lf 828752501456273430) (lf 10182836931262867980292)) (node (lf 65425170161703) (lf 100067101294636) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711950553) (lf 1035933475868033088) (lf 16711950553) (lf 16711950553)) (node (lf 3326217) (lf 1103503965503078436) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230797) (lf 9060728938) (lf 8191246171619522560036) (lf 121506572230797)) (node (lf 175926223028272) (lf 105557411708980) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 116556688998484) (lf 15369789635) (lf 15369789635)) (node (lf 3408183) (lf 134704671424600) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630618117) (lf 3162479) (lf 7969759126551875895304) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 8486511165991677591580) (lf 7674737351848366751806) (lf 88859811120685952352403462)) (node (lf 14027399365) (lf 8412616117599299239990) (lf 14027399365) (lf 14027399365)) (node (lf 1958125) (lf 1130525561388253192) (lf 1958125) (lf 1958125))) (node (node (lf 1302667) (lf 126452897726504) (lf 855785093665898508) (lf 1302667)) (node (lf 7449468971) (lf 1117002666804314152) (lf 7449468971) (lf 7449468971)) (node (lf 51132995625029) (lf 126450683035706) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056315) (lf 1103489670912180246) (lf 2056315) (lf 2056315))) (node (node (lf 1237141) (lf 12886007872) (lf 8191210135125922136086) (lf 1237141)) (node (lf 7010591510958326464662) (lf 105564659515436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321755) (lf 1008916274136957000) (lf 6510321755) (lf 6510321755)) (node (lf 3162391) (lf 1103496269055787046) (lf 3162391) (lf 3162391))) (node (node (lf 10671579287) (lf 85770363011100) (lf 1071957877524906022) (lf 10671579287)) (node (lf 5570601027) (lf 105560230330420) (lf 5570601027) (lf 5570601027)) (node (lf 15369543845) (lf 123153758814298) (lf 15369543845) (lf 15369543845)) (node (lf 3440961) (lf 1103490773510832196) (lf 3440961) (lf 3440961)))) (node (node (node (lf 188423) (lf 3506553) (lf 7969849198544423469064) (lf 188423)) (node (lf 58827831877675) (lf 94564040146984) (lf 7969930297422576746566) (lf 58827831877675)) (node (lf 13826089098) (lf 954863185017077814) (lf 13826089098) (lf 13826089098)) (node (lf 679987) (lf 1130500272888872972) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 100059182432267) (lf 7969930265536739541004) (lf 5436219409)) (node (lf 35737416605737) (lf 116556688949288) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002017000365523092) (lf 7822320312737077985344) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1941725) (lf 1130496975293464602) (lf 1941725) (lf 1941725))) (node (node (lf 1777801) (lf 737291) (lf 936849887898239002) (lf 1777801)) (node (lf 11585104751532957909018) (lf 123156845821996) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364451407) (lf 1117002667207360584) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309861) (lf 1103496269324222506) (lf 3309861) (lf 3309861))) (node (node (lf 15100780689) (lf 1116978477548339228) (lf 1071957877793341482) (lf 15100780689)) (node (lf 11953868501719538221060) (lf 868404) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040911015) (lf 1035951068054077536) (lf 16040911015) (lf 16040911015)) (node (lf 3490121) (lf 1103496271471706186) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 5534689829625983565832) (lf 548875)) (node (lf 12013854883) (lf 8486367050803601473564) (lf 909831590682116158) (lf 12013854883)) (node (lf 1035937878814244998) (lf 125352782102580) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 59930565173291) (lf 138004682154094) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1269899) (lf 109960223064075) (lf 7010429357724455305228) (lf 1269899)) (node (lf 59926672416805) (lf 12214255656) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714443) (lf 954868679756480570) (lf 16040714443) (lf 16040714443)) (node (lf 958549) (lf 1103472078591655956) (lf 958549) (lf 958549))) (node (node (lf 10403094675) (lf 12214255623) (lf 7305793440084505690132) (lf 10403094675)) (node (lf 12282388627) (lf 819749693805723692) (lf 12282388627) (lf 12282388627)) (node (lf 8120901705) (lf 1008911876090445888) (lf 8120901705) (lf 8120901705)) (node (lf 3318163) (lf 101166076616740) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 1035951068658057312) (lf 882806693040783396) (lf 1286173)) (node (lf 96114251527134608588390430) (lf 1026915281496997932) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101321425) (lf 15301689444) (lf 15101321425) (lf 15101321425)) (node (lf 3178801) (lf 1130534360165761072) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3506533) (lf 7969687068957837836296) (lf 1597579)) (node (lf 94569074278532) (lf 10470015004) (lf 936859785516154954) (lf 94569074278532)) (node (lf 12101460473106039078920) (lf 7379562420672666271798) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1957999) (lf 138001058430984) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 3892641803) (lf 828752500785184780) (lf 647185)) (node (lf 8707709976289488486564) (lf 136347495383080) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101206673) (lf 15301640250) (lf 15101206673) (lf 15101206673)) (node (lf 16712130791) (lf 1130525562193559572) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408787) (lf 475147) (lf 7674593214670058078230) (lf 14295408787)) (node (lf 11437512784544503578646) (lf 819749697295401004) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52233044189211) (lf 13422510152) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293453) (lf 1130496976098770982) (lf 3293453) (lf 3293453))) (node (node (lf 8117414155484147122316) (lf 774704900767809564) (lf 8191327236412815376420) (lf 8117414155484147122316)) (node (lf 12953575613) (lf 6040272948) (lf 12953575613) (lf 12953575613)) (node (lf 55531981545509) (lf 8486529211176512684116) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359035) (lf 138003608961118) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3342703) (lf 8191147077034557440008) (lf 9463472261)) (node (lf 1035923583015338118) (lf 9150611967044938924060) (lf 8191327250706466537534) (lf 1035923583015338118)) (node (lf 14564335817) (lf 116560447045686) (lf 14564335817) (lf 14564335817)) (node (lf 1941713) (lf 1103463281961631756) (lf 1941713) (lf 1941713))) (node (node (lf 1433735) (lf 136348502523944) (lf 972878683977744396) (lf 1433735)) (node (lf 11879702699) (lf 15033172008) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400632900) (lf 123152416636986) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007675) (lf 1130514567211335702) (lf 1007675) (lf 1007675))) (node (node (lf 1515671) (lf 1008911876090232843) (lf 7969930271034297679894) (lf 1515671)) (node (lf 9076653869361651826838) (lf 8486367059599694495788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 1117002666804461640) (lf 6510321693) (lf 6510321693)) (node (lf 3293463) (lf 1103503965637296166) (lf 3293463) (lf 3293463))) (node (node (lf 14966579351) (lf 8412490002516081475612) (lf 7674737338654227218470) (lf 14966579351)) (node (lf 6644392003) (lf 954873077803057204) (lf 6644392003) (lf 6644392003)) (node (lf 61029808365607) (lf 125352782102618) (lf 61029808365607) (lf 61029808365607)) (node (lf 3178821) (lf 1103503967650562116) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1237127) (lf 3375485) (lf 7969876220142187741192) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 94565113888808) (lf 8191291228506517274698) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 100062672404534) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 1103489670241091596) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 109955995041803) (lf 7969669061156398088212) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 7114276904) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973270551) (lf 900825485704495168) (lf 5973270551) (lf 5973270551)) (node (lf 69826975227967) (lf 1130507970409906202) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1269787) (lf 15301640203) (lf 7969885237237047148570) (lf 1269787)) (node (lf 12953559197) (lf 136350985551916) (lf 12953559197) (lf 12953559197)) (node (lf 15034212558) (lf 126458065109076) (lf 15034212558) (lf 15034212558)) (node (lf 3260711) (lf 1130525563669954602) (lf 3260711) (lf 3260711))) (node (node (lf 1843393) (lf 100066027552796) (lf 8781650071668893925418) (lf 1843393)) (node (lf 125908377215173) (lf 1008922871206674484) (lf 125908377215173) (lf 125908377215173)) (node (lf 127008828350631) (lf 1035953267077333092) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293515) (lf 1130525565817438282) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 7674512142180183867400) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 8412616103305648078876) (lf 1071961177267748926) (lf 1351717)) (node (lf 44535120453701) (lf 136347495776308) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 1103464381204840456) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 864776894657298443) (lf 7674512144379207122956) (lf 80999653353768227677749252)) (node (lf 11068532859376786243596) (lf 1035927976698888232) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8781650092566125297862) (lf 105560230330426) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007253) (lf 1130496974890811412) (lf 2007253) (lf 2007253))) (node (node (lf 14161240211) (lf 1008906381149601846) (lf 7969885233938512265236) (lf 14161240211)) (node (lf 1387172460461703188) (lf 11543150636) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526963769417) (lf 1116998268757950528) (lf 66526963769417) (lf 66526963769417)) (node (lf 3482023) (lf 1103489671851704356) (lf 3482023) (lf 3482023))) (node (node (lf 1279072873654468620) (lf 123153758814219) (lf 999900283352629284) (lf 1279072873654468620)) (node (lf 864796144030826654) (lf 94566456573996) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1013431976714764496) (lf 15436071014) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326257) (lf 134703463465030) (lf 3326257) (lf 3326257)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 7969732104954111623176) (lf 7158066364012550996100)) (node (lf 125355869642884) (lf 8486457122796149047324) (lf 1071971072872398928) (lf 125355869642884)) (node (lf 110514274869385) (lf 8265006136212335362102) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438324303) (lf 1103490769484300296) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647199) (lf 327691) (lf 8191102043237306908684) (lf 647199)) (node (lf 8707709976289488437388) (lf 1008911876090232872) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107603027) (lf 1032250) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583256) (lf 1103473178237517846) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 954848892909928580) (lf 125351036928011) (lf 7969786155846221561878) (lf 954848892909928580)) (node (lf 105015777091751) (lf 954857684640153644) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 13422641224) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 101166210834470) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 864776894657396764) (lf 7969786164642314584102) (lf 6375596059)) (node (lf 106115557171377) (lf 7114014772) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134568224772871192612) (lf 1035944470984310868) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3506491) (lf 1130512370872401982) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000375941) (lf 3424627) (lf 909828288926007304) (lf 10000375941)) (node (lf 26940786663461) (lf 1116978477951549468) (lf 7969885260326791331908) (lf 26940786663461)) (node (lf 1663051) (lf 126456051843126) (lf 1663051) (lf 1663051)) (node (lf 1007735) (lf 1130485979237498892) (lf 1007735) (lf 1007735))) (node (node (lf 1695919) (lf 819749693805658123) (lf 7305793435686459179020) (lf 1695919)) (node (lf 11745452199) (lf 16643981352) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530437) (lf 125352782102586) (lf 119311307530437) (lf 119311307530437)) (node (lf 893021) (lf 1130522263792844822) (lf 893021) (lf 893021))) (node (node (lf 14564139159) (lf 954873081225707592) (lf 8191102050933888303130) (lf 14564139159)) (node (lf 16711622839) (lf 109962706092076) (lf 16711622839) (lf 16711622839)) (node (lf 14832803997) (lf 9150593976835685220424) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 1130500274902138922) (lf 3277083) (lf 3277083))) (node (node (lf 15100797085) (lf 85765799706652) (lf 8191327237512327004198) (lf 15100797085)) (node (lf 15235326147) (lf 1035937872303685684) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 136347495776346) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342661) (lf 1130514570432561222) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40134926016521) (lf 3473789) (lf 8191246156226359771144) (lf 40134926016521)) (node (lf 783720904639398026) (lf 105557411659816) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 8486511180285328752694) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 1130514566540247052) (lf 2023651) (lf 2023651))) (node (node (lf 1450129) (lf 116553870114827) (lf 7674584206371291693076) (lf 1450129)) (node (lf 12953460911) (lf 1035951066443415592) (lf 12953460911) (lf 12953460911)) (node (lf 7986733127) (lf 12885639232) (lf 7986733127) (lf 7986733127)) (node (lf 14093884496544902529086) (lf 1130517866014703642) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50029859659795) (lf 16643981323) (lf 8191327230915257237530) (lf 50029859659795)) (node (lf 35738356244535) (lf 8486457131592242069548) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269275294) (lf 15033172058) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424553) (lf 138001058758704) (lf 3424553) (lf 3424553))) (node (node (lf 2617548835) (lf 8486322014807327686684) (lf 936849889374634032) (lf 2617548835)) (node (lf 1026930679425286276) (lf 125351037190196) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892581) (lf 1117019159881777254) (lf 1892581) (lf 1892581)) (node (lf 3244369) (lf 1103503968455868496) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 6493929528659879837704) (lf 1335429)) (node (lf 29140078370853) (lf 900805695837372444) (lf 972885284000301124) (lf 29140078370853)) (node (lf 44535120453641) (lf 900819985864540214) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288167125515646877738) (lf 1103472077786349576) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 95118293049477) (lf 85770967695388) (lf 6272568601973985820684) (lf 95118293049477)) (node (lf 103915460059301) (lf 109955995090984) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396644407632502259728) (lf 109957203165242) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 991351) (lf 1103486372243030036) (lf 991351) (lf 991351))) (node (node (lf 46732801122323) (lf 100064618692662) (lf 8191327227616722354196) (lf 46732801122323)) (node (lf 34638307680295) (lf 94565113954348) (lf 34638307680295) (lf 34638307680295)) (node (lf 136903762026697) (lf 1026926275271098432) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211529) (lf 1130514568150859812) (lf 3211529) (lf 3211529))) (node (node (lf 12684861595) (lf 1117019160485757030) (lf 7674728330355460833316) (lf 12684861595)) (node (lf 864796144030826654) (lf 1026920777309929524) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778806339) (lf 1008922871206723668) (lf 6778806339) (lf 6778806339)) (node (lf 3473717) (lf 114361558278224) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483101701) (lf 3391851) (lf 7969741112153366380552) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 1026906483659063324) (lf 7305793463174249873470) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 864791192469504054) (lf 14564270279) (lf 14564270279)) (node (lf 13503584176538181550126) (lf 1130517864806744072) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1187975) (lf 125351036780551) (lf 7453250294686092181516) (lf 1187975)) (node (lf 4228259887) (lf 13422362664) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 1117009263874179130) (lf 14295916739) (lf 14295916739)) (node (lf 16712130777) (lf 1130500273559961622) (lf 16712130777) (lf 16712130777))) (node (node (lf 10256632915856606773254) (lf 9060728890) (lf 999900282413105174) (lf 10256632915856606773254)) (node (lf 135802102669479) (lf 1035922479140782124) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 8412670170690432434248) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195157) (lf 1103490771497566246) (lf 3195157) (lf 3195157))) (node (node (lf 1302683) (lf 1008892084880736284) (lf 909828290939273254) (lf 1302683)) (node (lf 869299194305118384) (lf 954868679756480564) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789637) (lf 1026943867054456922) (lf 15369789637) (lf 15369789637)) (node (lf 3309887) (lf 1130522266477199422) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 1071957875511640072) (lf 13221666949)) (node (lf 1333091880732508196) (lf 864785690750451752) (lf 8191327254005001420868) (lf 1333091880732508196)) (node (lf 12175328513094792527882) (lf 954863182601158710) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1007715) (lf 1130493675819008012) (lf 1007715) (lf 1007715))) (node (node (lf 3288473613) (lf 11543085067) (lf 8191246158425383026700) (lf 3288473613)) (node (lf 16040452263) (lf 1026937269984591912) (lf 16040452263) (lf 16040452263)) (node (lf 121510330671253) (lf 136347495776314) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056381) (lf 1130534358420930582) (lf 2056381) (lf 2056381))) (node (node (lf 12416360585) (lf 109960223342664) (lf 8191120065332397817882) (lf 12416360585)) (node (lf 34638576115739) (lf 9150485875051465343020) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825498701915) (lf 1026930674659786824) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440925) (lf 1103489672254357546) (lf 3440925) (lf 3440925))) (node (node (lf 1286289) (lf 954848888547082268) (lf 891813892698193962) (lf 1286289)) (node (lf 14161633475) (lf 737332) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012120989734) (lf 9150612004428334268512) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3260743) (lf 1103503967784779846) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740205152083120300038) (lf 3383707) (lf 8781623031379431981064) (lf 9740205152083120300038)) (node (lf 95668988559498) (lf 125351036878888) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731143) (lf 1026920777712959542) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 1103503963892465676) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 136348502523956) (lf 7674593213570546450452) (lf 1543675923)) (node (lf 864788446912544912) (lf 1035953265466703912) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104422856315781142) (lf 12885770304) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3187075) (lf 1130534358689366042) (lf 3187075) (lf 3187075))) (node (node (lf 85232590831888008332066826) (lf 116557293273172) (lf 7969741127546529169444) (lf 85232590831888008332066826)) (node (lf 35738356211743) (lf 1035922479141044268) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690018385) (lf 16643981402) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195179) (lf 1130512369932877872) (lf 3195179) (lf 3195179))) (node (node (lf 6644097059) (lf 85767947239452) (lf 7231979457584931782704) (lf 6644097059)) (node (lf 1630279) (lf 8456454196) (lf 1630279) (lf 1630279)) (node (lf 1892553) (lf 137999716098084) (lf 1892553) (lf 1892553)) (node (lf 3424597) (lf 1103503968992739416) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p40391 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf41d18eb1073a056c16e834ca6e706749a95341a6820e629b8c065028e01e401e8eb0a6df05947d945fb8bf608d29b6c2eb258608fa9b5c86b0ed14da611b9367a6ae4d9636f86db05660adc04882d926c14d8e15b9361840e09fa9afc48d0af14d7643587d8a6b71d4c9acc86d0e694d5e0e182d326ab0ed41ce4237846e3eca9a9c08f03111c5e340867500de01c41a68716846f08dc9a6535181820bfa9a7c6ff0e3a01e29a6c1c307660e729a5c1fb26954d1e0e4931a846f4cdc9998f73046e0b4c7c782831e5a0a1474282dd1eaa07ec15c80d3063a0ce476f8059045e00c498d8eff036604149a3934b02be392a9a5c06904b604fc11f93498e9a212c3b753479dfe04140d980691d620594725803d04b6038c9a1c13f00f21d1c39fc86b0e390e6e436873e846f4d1c7d983b11f1e070c11b839b04623cb412b8f5526860cdc1d0534783860e749a1c23707360b741698f551f1e095c1188f2ca67b21fc429533381224cf298bc0fd020a4c5a135c70f0ee108de5398a67046e07442b29006846f08dc5378a5d114e4cf47b9826904d60e6c5b486230b3a228c4528a6714e64ccc340867506ea4d041cc839d063a0b741698f55069a3e3c11f876d0e0e1cdc9a180bb01c64d160b28e4aa6871b1c99284590df6186c440883f90e620fa9a0c3b31f654cfe3b880bb0e1e1cea99ec2d904f54cee94e9006a6674ccc77f81b31dbe08de99c8fb2846308c400f8236a6730ce499bc3b307314cce0d880b101560e6c5b4808f031206340cd818f033a007401880fd1d623a1402180970e561cb438187070f221d0499982331e5a088c0935333836202d40559333073a0e8c1da82eb1f1d4cc60479330a66b07ec11f53338362032406b9333085f15e4803439b885e1c5c1cd5333837606dc76f8eff266304440c6532f85d64cb605d878f265721ac399532981ce0bac3c786ff0e6602ec237847126454c9e02b80a0a64b11f423c93239fca4b1c7f84717819a033c1d0439b873610bc5af8e0f0d8e0dd499182dd05a63d547c7871714e24a2c539471784b6392c38b860301014c8e217931383860e825b0c71b1e592d7e06080c30741238e03882dd0e370814126439b873610be21793130d863eca38ac07105ba0814127442f8c0610bc5cc8b9526261b1c1ba8b5f02ce392c53885f717221684351871b106e1c5444186f68e37176499185da885f1a7c21747178db619f4336805300aa1722217c3750d8e4c4c281931d0c062d845cb88e30db649dc42e88650e361c5c41987e50bee29cc5c985a10bb2176c9918e4b085e126420b86551faa03cc02a8080885f392c36d867d0cda3ff421780f507c6020402985c8a647107c12d8ffd0ca63e3a98ec69b0dee4a269449276a6274c4c300931d17294c8603983d1081d4c7e0108035045d4c769898603200a2d7c5cc85f717221a8c2d0931d11061c5441b85d90842107420c8e4b1ffa3f54224c05508914c765cc86c706ea1bda98bd31b1dfd21be43786d8a6274c4c98b531b811e063298bc375262d4c662488578a62f3b7c8028e0f0d8e4a2c5cb931716c217ec5c985a10d3a1ae442e871b106613bc2ec53178a1e4012945c69b25154c5619b8fb2a6270ce47d9439b87320d647d943998736034c1cc531185c219143d6c0d507391c6638c87aca61f0d9c3d7871b10ba1ae2975d2eb0f5d084610782110d114c36291869306b21b120cac17503294c2e34d92eea5b74b6c3d7530990be1e6e439879aa60f218438a87c7074d4c1637f87f309414c0e07c81f2a6031aa420184fca5ff126432a52fd8d624bee34983570d894be6358869306aa1b1297bc71b0f854bd62c1868f096a207c3ff84d0a5e71a9c37c52f18f861e9643f87a4a5df1b2437c479d8f3a0ea438a87c6a5db21f4975c87f0f314ba618b820b8db2082c3ce52e78a16100c93652e5860608ec196485790ae19a23ffc8630ffd203e407887f0eb54b8e828904306c240aa970c81510461eda96fc87f101d4b7640792db90fe217296cc0f705fd4b5e27e87fb100f21fc40352d58ebe0bf6431879c85ef0bf417b80d884ef0b6413b52d3a4ee4b462c092cf90c2218c40f52cd8d4e0e0419652cb8d1e141c25a84cea1b343641469202a593124495752c78126122c1ec846aa58b0bb4961c76910d61e3a960c1cf0ae14afe1b686eca57b01cc20552bb90961d3295cc0cb01a200da95bc6d91056082e4318874841308241058688a56b01cc245840aa567024c723848d08d54ac624a80d8a1e3447c87884ef22314abe0e28570a55b4a7494f52ab817e03340f952a980da114404052a781a607ca952c06d01e60202951c06d089a0202950c5930dd94a7e71d85371c8d119604983d308c915ce242807308620f44206456f8ae603542b7444980da03d42248080a53b071494dc58f2533121c2ba529780da121421e840c88cb120c23252958db20e9c43888730f894a4e43f886ea523083413b528f8d161ae42da928d90be20a64398828a5171ae437b928990ba4a1e43f887c830f045c0c346bb8d161a8435d5285897e130401b52838d161aec32e8314a4a71b3c184837706c9472e929924b0bae472a940c20d05ae095293fc5470d9a157425c853aa4fb14342878cea988b14342878c44a4f734742858cf0a4f308ec12f52778d161ada215c4030855) (ReplayFast.packedGroup 6 0x4d3406480d7266e4e44713825b274d4cde15e823900d219f433a8617266e096c9b885cb280b17d496393e2a66f06c470c8e3b036611ac70e8033263518e611b82bd00d24ccc99c9409266e50f412d816502b638647138e15011207ec07f813f0e9a212c3c1863904de504ca02470b8e1618e23b7c13f020a03fc746463980d21ce43b780bb0c72091aa1ed409046e0af411c80690cfa19d49b88a6f114a17d431b92c7265a0594a025337863a4cdaa1dc26f282302ec9ac877e8efb21ac3be5409846e0dd45398b4504ae5044598839906120d645cc8b230d161a84a045411972e2d14363835717322c8c3458305062a1e8c3cc87cd10fe20c443487af0d720d9432c869d0c1a2e4c2da85f7171d5006a0894011cc9509e36d92fe8e0f3d949638f628dff01a416080bb0e6e1c1c3b687330dfe1e3ca13543981220b6413d827f050207d49a05427a84e4cd2a1bc1fb0bae091aa1ac069266a09142eb8f62a86702eca18d389266950be42d876ca85b04fc75d542b81c6037c709540581c6501430b8e3aa84317f49b8541f84ae096c7105411851a0a1478353ff90b61c829e1c06904b64ffa041d3390bf6020ca0f86db1d725084a0840838106021c0448ee51e5e07249e154118bf63ae4a088067046e509416080bb0e6e1c1c3a583b307320c7409f54298c2e3d12a13c31d07320e8c17853b58e0e4ed2a12c47b08fe508e7a292c71e8150860dd939d1ea1507e071941d82ca3892a08c0fd020a5042a0dc4f90af23d42a0cc0e70175505e18a92eb06cd505643f87aea827038c06f938f278a384aa08d3471dc9503e06a83a0a81b024c233540b8d22502618a9407a6121ae2a02d33301b6038c06f8e271cca013ca01c08d01494e9e99981c92636043c74b9353031e0b049b98e650086025c39593a705d950061418e5ea7ff00f403c53fd8d0219d40e1934d069a0e829fdcf450bae3f5a9fcc86d0e554cb699682eca7ef0c7499a53f59dca3bd42eb92c71de54a4e33486d92526214a9f9c7330efa02ec0bc8272a7e33f6c98c8ff8a7df16d499ec669267a209a9f6c05901414fae0e693191ede14dc0db808b00d21c0c05d80e327d305347134703811601a439a87370e061c1c3f5876d0482005422e476b8ed64f9e436877ea7134e243b653e580d24f1a9f1cf451c764f1c07192c4a7c31ccc4358728a7bf037c14682eca7bb023402780a0a7b700ec387807d04821c7400a86ff0fb210229e2c48327894e5e23d847f1fad1c4e3f180bb0e261cf2387c7690ee21bfc387871d0fc24e5a9ecc73701754f5e05d87330e6e1bfc383871d0fba4e5e9cb807ca7ab0f0c05d84090e6e4f4e42d87dca79b0734998839d07420e8c18e82f10f1e1bfc3998769017609149e653d1854209ea9e7c06900d63d029e6c1791dc94f2e0fa827ea7934ce47d753c783f609029e2c08d08cd4f0e98d82d9278300c413f53bf80d208fc99a81f51eae4ef616c827ea77711ec23f93b99f024b1c7bf53b78c2e0f2429b8462a6fb022414280df001123869638fe08bf717ec9b2933326fa23847ad53b58e9604fa9d9c47509023da49d2d29d1edd39ae77992c71de923869d282370bf64df49b282dd03860e741d0834311c239aa9d7c079000604fa9d6c053255123867618071275a06cc03380df050a0e8c163808911c24ebc06c93b188da4e829d7c6db01f21952470c09311c2185c7ce53ad9dda4eae0f09352a7531cac9d3c86d0f214e969be8f76a703024c24180d8a6fb0b749a645fb85ba01c49be82052702070c2fd536fa6de02ea9d1c85b0e954e7e3a5938990b61cda9b7c70b0e7117ee16e80eb26fa081402c808d26de01c411b839d074203641d1834326e64e241409393049e4e7c7bb82c108da081403885ed0bf63b0c03393a301c64e829d1c06708da38e49d1848709f2391a9d1c2c1271e4e8605d873b05de1e563878794a73f3b0c0d98eeca73b4a7432a539ba7323bf40dd8eb2a73306cc0db8edaa72f001c20445fb8bf60202004c2c105d64cbc3c7800900ce01ac37f8ebb1d9a1df4963826f272b185c7675393810e0224773538f81ce038c71f5389840a0164117537d85ba02349b78071046e1b7c36d82af03860e741d083a3066e0d0c07580d926e64df49c78f5b1d863ddc77682c70366021c236808d00ce4cbc07193891c5d4e4677381b31d754e3e7bb938f1e214c9e04681a9264d4e3e1418f5aa6ff21ac3a3537d85ba0e8419b937f009e4df29c6c04f271717fc0405389809e02929c3c079270b02ec995d32b0e394e0e16e807127030cdc126537f8dbe1b6c16e808d26de0abc1ce80eb03c202829becf1126f73ddc12e8e2ea6f30894580537784ce2ac43188aaaa6e329bc539863114d94dbe106827ea6d30ec419b8398a62b0c741d1936c846f08dc9ab8f8e8e171c2c3a6813e846f4c5411b86df0db60b9415782d9269a3eca9a0c2bd00d202ec997873707461c1c1cc876d063a08fa98ac1c326294ca604680a28e7f1cfc3b45317a6524cbc7fe932526754c569b48237054e3e3c9b78e4b26824c5c12d93151ea94c5e9b493731dfe4d0418e936f1c96019411b82a71f1e0a847b982bb26e21bfc3a38769266a3d541a18edf262e4dd60d9813ea6e34d049b48237054e3e3c9b78e4b01c601941508f7305760a0434086750e3a1e3c03c937105d6)) (q (ReplayFast.packedGroup 6 0x3bb436e866d0cfe078452a81691832138c0918dba870f269c49c87af289e516c48e8c89124231bc4918387071227e40f081d903de062463c8e8d0abe00f477e8575253a11b42488ef71de6039420f8ba381764cac03d49f993f21ebc644892318de513ca2d8e1d037e06240f48c790abe15bc72349f99246269c3d7944f28b61b74336867f03c207640b389f90312138c7468ba3024631924d3c9a7011e4f324d3c7af289e516c0a38eb302363bb41ac8c86923f269c1c2891e990f37f449c940719122e8c643830528d20c5aa03cdfd12721ebc1848385065230646fc9407062d24e649c87af289e516ca358efd03de15baa35ccc90aca338249cc93928d606fc0c4546b8f5e513c0f0945aa8d31e8c3e6886928dd30f6168871a98234b3c2c14a9984ba3b8a3d7c7af18223bbc49c9469187a062436e866d0cfe2a647df84e3197a14140f18cce95333e4c6648ce11532333c2af856f1f812a665db86910a4e2a641ad4c3d999230f4670546999923384087931b187b072c2b28fc09823228c1cc946b03920e8416e82d3182251b479c8f7704ae3c42608c7af176e0e643488a99999233841ac8cdf28de217443f887d28d11ebea388a9918221ebc1d98c3c8f5f30445d18c110d8e0c141b387af0f7221fc3e6885d111251d4a398c86a8eb1a44a378c88a8e7322433686750d8e1b14293944b18f151c67c98c111746381c54c8c11187a3224363830506ce1ebc43f885d28de0d64643546f8d361ae2a36ceed28a3070c9ab934726e600c400e9365045d020e0418f329be717b41294d2b91022046439881098233044353830911461b1c6f98d2b0d220d9c3d787b30f7221fc43187cd0f321ea44448315065a088c11d945128de1be2a28c6c725e651442fc85651ba151462b28dca9a573044363930f25e634ac440530f8aca2fea6f9c6a70d8e1a2c35c885f1a5721cc3d88a5898230c243638c111bf21a2c350930e98230c2460c8691153234ac45186c706ce1ebc43f879906b23e4c77681c907420b741698c191e723ddc12b83149533228c36383a30732381c54c830906ce1ebc3dc887f0f9a1e6442e888928da51c46088c19062a088c3008df298231b1c18483670f66218c3d487af10fe1e6470388a328a24b3412b823b062a17f460854718d8e37e4979946f9bf215946eb546d8d421ae254ccc8918de2a6464383a90f961f3444494698aca4c2a54cc3a30732228c70386c717460c141b387af10fe1e6418a82230c0231fa451caad15322aec585837b0752228c3e24a99953251a4777946b87663bb2a34c8cd15f306fc0f0818895332be409c8aad16161a0433a8375070a2a641a9834aa8cf218c43054658e7602ea57ccaf915053b5e77792ad1d892be6a31814f155a0c14348946528c60c5c08d88cd1d6606fc0c48aad16161b74336867f02d207840f18ed709c62aec57c8ae306f6144c76293b116115196a318b0b155a0c14363879910fe1ebc1b3837b157629641a98a98a8c73b0ca30d2ad1dd91ff643987fc914721cc3d888a2a8bf1a44182831691472ab436388a2a8a709fc7ae544f8746514ca278ce0a8bb2d045cb837b16a1516ea298c96965f2cbc5a0545980d24cd411f93cb1dcd515e7728eef0d0219d47598351064a514c615545587623bb2597cb97070a2cbaa29d45306ee0e14695545399120dec61e545194b24bde1d392f70f5d513e1c08c2aa89b4cd41c082f0a8971a942b086f8a8930c1418a54479f7211ec7e25421811e5082a22c1c90741508613e827b0062034c98d53cd837e043c0c6537184ca0ef49b994011cce0a247855331837e4dca956c1c72661299e0478a66a53f023c01d803d1cda3a84533c10f0346062a52cc309070a0d9a452c0eb264d228e1b38305150518e643f887d2615159e17283750cfa19d436386db0c72159c11b85fb05824a7c5398a5d14ce29bc45288a326e2508431b85f514e24b1c345869b0caa17fc2fb8a6b0c4616749e692ad14b21a2c182930ea55b05e499680e32559510e77386171de94f365338a5d0e2e1b7c36e866d0d8e19fc0788081003a0144027805514b24d1c27381af060a29944d78551096e4a4a94fc2e50ace17ec31c8f3904ae096c7888e2f01e20b9436d93ad0ca9159e31c86810cea0b840e183a128860d342b38f3904b6053471748a7a53e38722b3d333038619d434082e1074218e4a21834d26624e4ca20839d07461c5c5398a5d14ce229c45194450c8a03642e580db03ca07c49e689af0aea159c0ba8efca88b11b42478489092a15a499780e71ff23fa429b8ef68ad305e42b48efca8870b840e183a10c721c5c99983430bce1914127846d09121254018934727264e6c1d08343073a0e8c76180671eb63e9415d80e72741510615d82bd1e5d50fe7b784f91ec550f61e48016a84711f423c9422a82f073419c83a0a8130974781463985ca18e4a048082a827179c32246398c725026170934ca5671a4495953b186b20d5c1cc53a7a76219129a0c2e1057a01a40fd934108da19142e592c5278d18e60b28638a67311ac99bc4830ca94ace18294168c7318e405881b1057a01a49999337170229bc5a08b9704b6507c0bc85691c4e38740fd931b04de00c400e803301fa043c3c082332566385442d85c71c761c1471a83c50096005a99bc639016202ac11b93332672) (q (ReplayFast.packedGroup 6 0x175c3b78fb6874b381c04381b100ca1b1c39d870d0eb202ec0bf80e3031e52ec1d280170f8a0f341e794dd90e6536e42a8668a9b304e406993fca9af14dc56654d5a7fa3f02a49c3a3274204e40df86810cea0dd41928351292653340e294d129a91cbe04382c901a6031c032836102ea3dbc13f827b28e207d41408e81047e037401d80970e5e1dc2a6aca9b29a70dec54454d1810e0b240d880c101a6019412d82591f1a3ca417f937113f2192c14086531ede3a048038ff903f60d8406e8475282209b2a67c57b094953360e28efca9270c94a49856518b9532e2b28c2ca74304e40df80d30d0219d477293fd038a0d4479d8f512742532429b8f45258e13e47a054c9a92653161bb838119954e860e28f512846034c09c93fd1e761a0433a8351037e3b9404381b101aa031c03294c51e5e09fc13d8035050211ac7a285371a320be479980e3057e4e8268ccc351a320e1464854c5838a3d44069813927fa3cec0df8ee506c2531464c856519215316069813927fa3cec16281c51ea2508c0ea94c51e66531e1de8f38a98b06fc772808703620304063806501c64e8414082850506398c9f68f02a9870f4426e83f4a983019412c803f00f152fe06a80d30bfa1912a5ed3ff0f2552ee06080c7297300e401d80a31cd9514e06980c703ea07eca2954b78b961912a5acf7326e23cb2a59c0d5018e119aa58c2c505763de2a57c0d501a611dc23d8fe1200e52b62f88644a957185c7f74a67807600f47318a671d2552a62338fd6a94f0b347b954a59e3e4b1c27c8f1aa947516c38d8f06a9433ee4a4fd2c709f23eda38dc0d3019a1c6a5b0c31d01a603345b04ec981aa034c06680c700ca4b1c2358ecd006a0f041e982551d92172ca4ec41b0811526e2e5824ea9331bcc31f549781aa034ca09534380ca4ebc40d8771047e00440029342a75f0194392874f275d52562409324a7134e24122549398e60dec612549181760e3c39c948f90961ef2a46d3711eba0354063864b1f8a185ca45c4671f71522605d873310d61e3c178548787460a0417f5485a8e2395aa41c47908fa3b3c9638ecca9033de41928ebea8ff0b4ca22547d820a06cc0448361064a05f469493a30ea951eea278c96a6b3005c05d93590e0151e639d826d10361e12785cf0b1eae4d8604893608f7f07ec3df838b071e0d84379864b1dfd1efe3dd87bf10b6206c3b6873b048e02ec2e58481264a0b543225477a8ee3bfa9b8c20726e151de1b08f72a8eb081c1595473859e3cba3f1c7c10fc551c6046829d04f551be9f080baa8db01641508207045d51ae39a80baa6b70d8405d935b02f951767ab83611ef1516e0488af8a7072cbc1d6537b81da0bfa9b8c091053209f29b3c20527054d1e03280dd012e01ec987d3ff0e5934a6082813e963f0d8413648a38aba3782430c07118791de60e4877785a60e7237cc08904d906263a38b1f070e4c3c45186f90ef20624956808f0dbe1a0433a86db037e4c6c9b9802526ce0d2c1a8823915f20acc17283bd05a2093c2fe825f0ef61ddc3e6886310d21f1c5db8d2910c2337a5dbc68b28dd2c7e0c48747011e06fc98d937300621ec20c4c747255a1be45db9421011e228c1c386810cea06fc0c493731e2207840ef934706a23c54a2e9401163e3c2a9a3d357066e3c2c12d8f02976f1d1c1c38bb7045e4c3e95686810cea00c4102934706a14bde17383ac976f023c00e81bf03191de660c8747037e4dcc67086f9255a023c4518387176e2e5c18286910dbe1a0433a86c70db64acc18a83750f3e0d44428823915f21de415982e504bd2ede0df931b003a00c49b992ad0d0219d41409421045e5004785935701ee0d2c1a88353163f0b4417f46f98e8e023c45182170df206fc98d937300621ec460c821f172d21861bd83a68df3228c37c868b28de218443187c704ba085c3a392ad011e0e1c03a81bf26f64c6c9b980310f62508458f821f075a2f1c9b883bd1ead2c7e3a3808f042e06fc9b9931b00621ec403a88a3070e4ab49bd86c7163e2d0497b835316a11be6451825d042e1d1c956808f070e01d436381bf26364dcc018937b0df2087c3d88b9716822e5497b835516a11ec636f86db056e0ad4167827e8df30e1c3638c19182e2edc9878355178e0eb41bd87c50f9621cc3e687b111120d9c32e86f8a6f71a0433a834b26ae4dea97bc37b060a4acc1b3825d25ed515e440940790e61ec23c1c84b0f053a360e482dd07391d1e3a38e8d02b63bb29e6c7f90f821cc2643c073090a0f44205472f90361cba4fcc0ed054e0bfa3b7c43b08211d1e1c3831d1146046c7768353029e05940b48eb31c3a3bec033803d13f23bbca2b81b90ede1d1c435871d190e3ba49e6807b2657039499553cd88524cae3298ef6990f038c03d84290842109c77b8ef31de217b42b949f9866e4d5c4fc4c79811a03b415393ec98cb4d5c7744b2fa8ce1f1a57cc20d05ae09fa4fccee504b63ba24d5c57b0add269e3c2801710361c3249ccedb0de63b7a491c2d10499248635c891f8db2217c4398870923b1e7c3d7c8510ef10e1e1c389a70f5e24e448f944f28b61b7c36d891d1d1a4ab40df931b26e63a240188e53064a3a7474983bd049a0b5c74c89211d2d247649c87af070a26aca27945b15f22472490c2b3050a2cba48ec9390f5e0e144d3944f28b6) (ReplayFast.packedGroup 6 0x516461b82010656516c2fd945909f6002423d8ec88013071419585fb28b6516410084fb037e4e4c0d8806501761ccc39c886b10961e3c3de80090de653347b7836107160c7438d83291e5100260df832b28b64e4c2fd94590362019405d873910961ef4100838f063a0e34399886b0e3a070427d800929462a6601f825d00f100260df832b28b64e4c0d883610312099c38d8a99001113ee0df832b28b64e4c0d880651ee651dc0e29007264a02ec399873910d6212c3c787bd07162d84194c25d05060baa100c32b28b617eca2c81bf272606c4032948d04023bfca3b81c1038a3b7c8038105264a02ec39a886d0ea6060c29b8ff1258e13e47f2420180ca06fc19585fb28b65164a4693930362080427d860d0c2e185476480bb0e6e216c3ee932b0652533477a81c1258e3acc27c8ef2a6573b243798631038a035406380651fde4b1c2358fe107820f4c9954ec989025242194c361199606fc195945b272606c403286c701761cd439b873910da216c42587530fba1ef41c8831d27660704194810502fa152c25c832086530cac7648ece86430ca41909292a767035406384671c1513ee9c981b10d8e3b9c70193b30382071405d8ebb1ede1cd439c886d10961d4c40c820309f21c1a101c6f3020a14dc309860b030605fc2b6835f0a9e13ec279929284034e4c3a382010382071475d8f6f0de613e46ec85370e0d08060d880c1018e0d8467086ef0de60804101877f10da1cd405d949188fe07144704dfba58e3fba101c27105ce2ab2100ccc90d8e11ec298853901761cd443687530efe09cc1388011040608041408285050e05f4949818f014e37eaa46d45b272606c461bc1c51dde3f147ae8fc103824e8476280bb0e6a21b43f58c3729414e5e9cb8fe508ee3fc20e7cfc1039e3b12a42c7330175520e9e28fb8a903525c1955459a9620afc7ae432b83820caaa29d3931dce07ec3df4e6b88f211f4735534fa69e1cca9f6c5e51efd4e8623c847d1f724b1c7db537da6fa0b2c1668f3aa6fb3d541648fc491c323847f7532ba93a3f4298bc5371f010f3638e83cca587194c7b44f079eba3d9437985371ba930de29b87bb8c2e1182397c6c70de60d84665839119c214dc29a852f0c2a18347a28e0b064f0c9c18f9292874b185c664432b838a0cac0df81b101a6031c0328eb31d723b6c04383a529061eec75d827f006a081c75a82590e5e3b7c1658c370f7e038c06e94851d7d30de06a80cd0b96175c2098ecc8e5f0cac0df8eb3038a3b6c06380d501a61eec75d827f1d72081c75a825929060e9404381b100ca19142e58c1d0f7e0b2439747bfa67e09023ddc32b038a3b6ca418eb9074a06fc759808703620354069806505861eec76f86450b961efc120877110361cec05d8c1d81c6039475f864d1da51efe12d864b1d7d1eee19581c51db606fc75980d329663b3c29b86171bb21bcc397d3fd1d890e9606980c703ea07ec13f8eba86571a0433a813927420cac1d28375064a0d443df8c372586307406e81c5064a1cbc19282c901aa034c06380651c0e0d840ee8245047e172c0fa81f70c8a09fc7858f071ee639943798c7903aa30fa0eec1b10eda216c3dd838f0ac2159468c81dd18d130760d8832505921efc9a1472f9f5e3e341de8d190e5e3072961d3a106560e9419281390d0219d41ba83510f7e30dc164806501c64b0c98b81c5200e021c164932b1ede0d84544532b8362035406980c704fe09ec01a828108d64cbc23d8feea62f019416483250f7e038c9618c37010e06fc0d880d3018e381c98b86f30902524298bd31728ee0a0413d52c381aa034c32285cb1e231d641224c37859206fc0d880d3018e5334a2c87690eda21ac42d878f0f760e3c3798eff0c963ba407182f08f7f0c9416481bf03620354032825b04b230dca668eed1dd23b8c1de93712656242c3df8ee6986f096412d8325038a30dca688faf077a3e3261bc0d31c0e0d847858f11077a346461f81750abe27ac0eb8c369e233d6c9b88f109c0f532c61243a5a74204e40df80d3038a5354a6c8eef010e381c12d82591f263de41de83a49c0f53649d0945302721a0433a835101a60714a6a832b00ca2a3c7c992c326fa3f14325948101c6381a9bec1bf1dde021ca2981390362034c03282cb09024df4a4093ed04821dc440d873b0176527c06e8fb91cda14dca388d152877185c7ae53ed8bae3edc9638fb90a6e2ad29bec2cb00ca038ca4452c3837e3bbc04394530362030406980c700ca07541de948101c60af47038fc509024cbc140827b1eba4df41418e6d27da3c52703c2bd01aa034c32285cb04821d6696182f0865704e40df80d32926071419593fd1ddd0cae043949307464e8409c80d329aa0cac12d825927fa0e960d880c101a60194a298f791e2a0bfc9b889f90c9652341408f5d1cda3f1416180dd090250ea195c0d30272524ca6a93a101aa031c340867529b20d4419582c31eba09fc01a846b29ae3ee2195d453020a021c0d880d501a60334032832b1f76039423980bb0e661cd439b886b10da216c38e87010ea61db412085cb0c8a3f142eb8fb7258e3ee429b817f031e0e941e08007079b103420a807c874b030406380652972005a195ca8f06560c8ca29810500ca0f3412087711036527c7dc84790a6e0e921e6c0d501a603342e586451f8a)))) (q (q (ReplayFast.packedGroup 6 0x2b600480e501c60cac06a80d303860714056940d071a3074a418e711f823fbc8038361074939c6a41838d01aa50340e18fbf1992332c98b86f31ce14c5e1c68fbf1996034c06a832b0012038c07280ad183a070476f8ffd09da1584802859519853efea4181c303820d84762931709da3efa98bc1c301aa002407280ad29060d847dd93171f6d520e06a832b0012039405681c50382516c0668f631d763dbc7b484ed1eda10e4800c5ed08213076a568f7f0c9a3f6a1c6c00901ba039406a940d038a070460e838d1fde40042768feca00302b406a800901ca50341c68fe9262e3f5a1c6c0ad038a034c06a832b0012038c06e80e5071a537ca2d93b3038652041b081c10d0219d429b86171fc2520c80081d903b6325c667944f0a1a0d2c1ab8cdea907002407281c51ff2035498bc0c10872269e2ca84b0871b52b44d38fda815b07140e181c10012039406e832b28b60e34056949329060d846648ccb294a185c37981cf262e3b6aa52d00709f23b7aa41d4771f8102b61c681c50382070c00480e501ba038c195945b16c2307472b8361262e073c29b80ad1f194c5e27c8c799d024f147fc49f99d0a4f147fe41cf9fe23fbc37994b2815b0caca2d800901ba03940e28b610386395c1b081c1183a04141c680ad037e4e4c06983c90a6e401c7408617039e3ca463c81d513f1395e7e08fbb1cda14dca414c1da9c2395c9e28ed296c33dbc7328f690a6e4f147b2438d838a070400480e501c630745b0864d07192d8627c8ff8934f19347338f8d278a4c5a0e7c065007e07e44d3827280130cac0df80d501a6073c0048ef3258e52b4a514009839e00240df832b28b64e4c0d880d501a601945b081c103860714a6c94a501761cd439c886d10961d4c3bf87eb103253a4a5694e9258e53aca7394d5020a060c1b094ed8f763ee2a73cedf29ce3f12a75c6c71c063d743838ebb1ede3dcc37982031bb153a67668f631f6e539e0828361030553961b08caaa9c7001c03d54d59d8a3b3c22d9496a9574da47ad54a98de652aa39ec73d01752d860e78009037e0caca2d93930362035406980cd018e01940e081c3038a5204a6c93b3294a0d8405d87350e7221b442587530efe1fac3de94a916c24b1ca6f94e129aa04140be54d586c21b1c2a58c371fde382c29a86f319c253541c854e19db614dc76754dfa00e14dc9914b61a8b64ecc1b08fe51fc214dc3798fd7072211ac18e8b60a9530cac06980d5039e071406394ad1fc214dca5454d9a9b20b141638fb7295a3f12a6cd45b1eba3d8ca56948ca997105420554b990b61c12a57c70708f63dca9dbd48d276d30de22d8c36a94b035406994a5292a3f84a578dfaa94b52b43268fe108e63f6aa40cfb71f824b1c29b8fb8a7671c1c29b8f6e839f06fc195945b272606c403294812766073c77f8ee729b20b1c05d4e718c2e3ee20e7c1cf1ce2070c992d32528ef13e476253b79eba0b1c7e241cf9ce24ecca4081bf0656516c9c981b100ca04e40e681cf1eba3f1416380bb0e6a21b43f59477276e3ee2a3bc1bf0656516c9c993b30362019473894811f8a3d7416380bb01aa034c06680c708d651dc1e98fb49ce34ecca408009037e0caca2d9393036203340328375291a02ec39a886d0ea61dfca6c81c1038a24e473894a502fa524c0088101020a09b4744828129be229475a82891cad52960e281c10656516ca524939a72652946658183020a24e2a52c361292539c60c781bf0656516c9c993b303620194a40948d017653640e281c10e72212c3de873510da1dfc3a98009019a05d4a498e7129965384a5c94e3050209b4a5281f91d69538e06080c7014d52e6a5c84f91cad5386a2d948d18f230f4a5c8e85063a1bcc1c854cb812a0644a5c84f91d1139c60d8832b037e516c9c993b32902523403280bb29b20714a658e70a94b06fc195945b272609b413881f91e5a3ca430b94a4a99700eca6594e10842107c0ae8ff4a9c306fc195945b27264ecc0d88065290252345d154df8d0219d461e815b069553669d99481065606fc06a80d3019a031ca51846b28ee0f4c77854d7883e01eaa6ac60d0c2a0c82738ce7101aa03040638467014639dc29b8e809ce30caca2d9481291a4ecc00481bf272606c406080d3019a017c02b8e65290e39c2a68c5f70469532e3298008a977172c1c5c25305fe0c741d1838aa90f019405d873910961ef439b885b0fba1cd4436877f08360f0c20485cb049e094c0fa831d04da521c1c554b99db63abc7408105032205f2a59cccb0a6e529e27c8ecea9470caca2d81bf29430624a4fd4431dfd527673b8e850a6e525e30b8462a9273aeca48c4f91edd523616294a6a8ef1cdc42d87dd078200d4032841b293610229ebc31d04994ecea40847f08fa0714803532b88d63d92992c1c503863f024d5c9ab09493b269b48fae8e374ffc3fb40098656002438d8f79292e17ea38dc32b0012035406980c70e364eec7c794ad1efe11dc2338f808e370caca2d80091eae0b140df8ee9272606c406a80d300ca02ec39a886d0ea61dfc3f5871b1efe4b1c7c0845b295a3e3c61bc61708bd116e1628361002600540c1845b04e51c6e004871a96c300d4126471b8382071427dcebf071b13e47c640098656525c0044329a81a3f5a100c06527ad00260df832b28b64e4c0d880650bf6) (q (ReplayFast.packedGroup 6 0x206c426863e82e305ec01185371fe214bc29a9495036e021c004806502e23d94163934b127e3ee41d0831d128602ec39a87370e7221b442d884b0efe1d2c3b687bd29160c9a4a1c0e3296524fe7b283610de6250c49f934f81f203629a5c0230a6e3fc40b88f65058e05eca4a81b7010e01949a580bb01c6194c7c0534b804614dc7f881711eca0b1c0bd81b70012019439b885b0e961db40e78fb907420e7418e8df329163d120e7c4851fae0d840e7872f829e3e721e6cff10cfa19d49a74171804614dc7f89495036e021c397817107991cbe07180dd1f0251c473b417b804614dc7f89495036e021c0328fe901ca1cbc15c80bb0e72212c3de934b1eca05ec7dc82dd05a653ee7a28f8129eb096c37f417b8db605ec168865482f714dc0bd8ff0a69f17d49fd8cdca6971b6c16786548e5f14dc7f480e500463fc42978535292a06dc043800900ca1cbc1e68f65058e02ec39a87370e7221b442d884b0efe1d2c3b687bd064e01c49a58fb907420c74a45534b9fe21b6c1b086f31286036407b8654864f0b1c0048f45064e3ee41d0839d063a37ca193cf4503f60b1c70581b7010e1b1c1b086f304da09cc1c886250c2a0c9a1e6c06501222be413f8f45004e00d40fa820705963c7c05d8259007e1ccc3df886b0b960f349fd472f8a6e3fa407280231fe252540db808700120194068849707fe05c47b282c701761cdc39c885b10961db43de872f29020e841ce831d1be63d1419b8f9c9be7019499a825b1f3a0ec47c0472f8a6e3fc416381b706c21bcc1c8831d1be605ee0db82c70e5d05c606580230a6e3fc4a4a81b7010e019457c827f1e8a081c1658f1f0176096401f934e804739c4324817b1fde14c429c8e0d0046021c03286c71ff20394237817105720b5416f82e105b63e347a88fc11ede096c0fd81b501761cd439b886d10b61dfc3b6932d04e64cd41438619064d05c60bd8fef1ff211bc072800900ca4d2c0b88f6f29ea02d40da93991f820e841ce9357063a0d0c1d18f8d1ea253de12d8758a9eb19142e5817b1fde0024a7d8fc1074253d4a7b943388de01941e49432a9f719142e5846f01ca021c03282c501761cd439b886d10b61d4c3bf87dd08b653a4a7bc5e51fc153a60329433883e10220b8c17b1ff2039401180870012019436f86db01222be413d827f1ea20a04013820701b23ca417d82591f1a0adc15e932d013a05c44da534b82f63fbc7fc80cb09263f841e4841f26963f04a198f6f29ee53a49cc47598eb24cd2a7bc009073a107c0bd8fef01ca021c03294f705763e34a7cc3b11f5d53de2378fbea9eb0c747f7846f01ca021c03287dd0fbe216c42587370e9a02ec1618f5129170d0c69494e0a86700241d0831d1ff20394043806515f209fc7a881f5040e3ca412c803f00fa1c7443586fd002e05dca19534b82f6124c7f0841f019611bc072808700ca06d41958f6f058a3efe05d93050e650cae0328af904fe3d4410382c906563ca20bdc64902f5399e07180dd1ccd05ee0bd82e101ae032429b948b02f60b7c16a82b901ae032429785350a6e06dc01180871f7e119c9a540ad815a02eaa79c41b040153c60fd94d984b61efa9a5c0650d8e382c7f48f811e8a039423981fb04b602ec3df87330e6a1cdc435886d10b61e3c3bf876d05da09cc11f86250b420c9a7dfc17b05b614dc0db8fbe82f71924a79940d29e619140bd94f10a6e06dc7dc94d929c204149ab800907420c747c085e705764d2c7a254f382f614dc249848f1fae536427c94e0a9e314dc0db808729e250340048fb91fd23d941ce80e508e6024457c827b1e8a0be47c0825b287153c604380cb08da123c7dc8fe91eca039457c827f1e8a081c78f8259287252ce9ab8f8082f719240bd5317812209fc01386df0db6024413d827f01b2081ca59417b804605ec1628e710a6e06dc04380651fd2039423980bb0e6621ac3f993170c8a53bc2f28fd6a9df11cc072949b883e15742525317810e14dc7f480e5036e019423980bb0e6621ac3f984931fae107c98b5483800601eaa1ec06503ea00540fd840929363d1298bcfe908e632dc2af849e82f714dc0db808702f6528c7dfcfbf0e0d05ee7f48f6508e6024457c827f071a07d41039482804705e40bd93170046033c170943d1f81008e0118fc1269a3eba011c361287a3dbc013802304fd53ae01480d8a62f39c498b532b8506159a98bd3170a6e3ee4170934d1f394c5e29b8361262e009c0118029019e034413f932aa9d3505c7d754339ff2021c23794e91ede0b0ca1954e99ff211bc043943929ab4d5c7c6543d810e002436f86db06c23dbc0488af905b609eca51827f1ea23fbc0fa820705923ca412c803f287a3fe424494d4a87b0194072846f0f7e02ec2e587350c8a21b42498701287a3f82a6ccfb905c2505c7ce53178a6e05e404380090dbe1b6c1b093172766024457c82db04f609fc0fa820729463f5ca41848529ab036432694b381de0adaa51c09105b609fc01a848f08d5520e0328fd71fd23d1478f849301ca11cc16482590c8a172c3df531786c205e43248fbf88fa14dc0438e71071b01947b28fe901222be416d80e5071939c6049848f08cd0e3613f841f1e8a081c1648f1f065702ec12c803f015b1cdc9ff807c801306fc00480e301ba03940568ee91cb63bdc9e2864d2945) (ReplayFast.packedGroup 6 0x3ff49a1c4870b1615d27e8c0910012019403e803b007e15e47428f2d01ae4f42764c73310d61c747b9809115f23d54a6094b49caf0c949a14e0d98f23f5c23786491fb531e623b84710c923fa25b0c2bf05923cca37fc2db0bca19122eac0651e823d8c7bf809105b609fc12d81f5048114be0048170864319241c64171892a15e2011c02302e20c849638fe116c214bc1398fc10baa4f249cc45d5a00e1bfc163847f010e01940fd85d50bae3b243df42738a5e021c0da836104e514be06e80e518f109ce0498273284e546c7fc4273a58e395c8038fe108fe0b1c03280bb0e6621ac38e873710b61f7470680710e72212c3de873510da1dfc00482d12a163fe429794e90b96093c12981f5063a09cc31883908a5f024c2974e0da00e3f8423f80651ea2175ca71840896c3008c0b8900706424b1c7f0847f0126021c7b78af91ea20b2c2eb8b610a6a3f040da8e0c96c305c47b7832101c62d841678f8c9c1b024c57c8f511cae4b1c7f08e0d04023b2612d8f8c9caf4b1c7f0841b083e3f442328ff89c1b4b1c7f0809300120b3c195950b083e3fe2190c1710642038c7c680e50ca63fe2705cf51200e19f433a8fe113f317d43b4c5d719b115a616794708643008c0b890071fde11ec1908fc10a6a3dbc30b85690dff3d4476485fa8ad3008c0b890070a6a3dbc043816f0baa3e3412d8b0b0dfe15a455645d580120b4ca7c839c8a6b0024032809115f20b649998f5104fe0e841ce8281059607d4103831d07463ca412c823f0ed221ac3c782eb29a90c860118171200e11ec0438065036a0b3405d873510da1d4c3bf87eb0642516c61b8f6e8643008c0b8900708f6021c0da8065059a02ec39a886d0efe3d441908f6f0c2e0d840fd8272864305c47a88023200e11ec04381b500ca0b3405d85310a720c847c6825b01220b3405d873710b61db470686c7265a0a0413e81f5040e1efc11f8f290baa173c18f828f25250c86048873310d61ca40b88087059e51c413d8e8105024d2a0b9c173002d05c60118171064214d44fc8e0b01ba0394a798e569c170c8401181710a6a27e47e282c7012652540db808700ca02ec399886b0fe6382c2fd94812936546c7dd4e0b8046525404381b7064205c429a89f91f8a0b1c03280bb0e6621ac3f9800905a2542c70592c72936541297fc09329f9382e7dd93691f4927e60db808706c227e416894ff012627e406b846b006a0b44162949500ca02ec97f87390e761bcc425881b0f7a21341c8863f063a01c42e5825093f353bc06e80e513f21bcc7058cdd156201dc2ff8ca6a9df0b14a77950f29f553f629794e8a5ff1b6c97f80932a363ff2a77d49500ca02ec39d881b109a1ce442587bd00e253bc3798391063a53f431f54ef8012542ca4a92c71fca53bc7fe54fd8b96094a29ac1712a0205c4a81853501c603740728e5726ae53f229ac3210046540c7e282c702e24b1c0499495036e021c03280bb0e6e216c3b685352a2e5464a84951b8906119aa8cd495010e06dc7e282c729df019405d873310d61fcca77408381063ce2a8bcfc51f6e3d04a7a8f7e8a6b008ca4a83212a063f140b892c70aca021c0db82c700ca02ec29a9512aa2b3edc1ce83b11f3114d629a9504aa270024a83cf3b2a0e0e7229ac73b103621341638534aa230c741d0550b8126542aa84c2c7001201947a48fbb03f6175c1d0831d048d54169ab8fb6aa07008c33a8171258e19f42fa8321036e021c1b082c52a121bcc66e950f2a060394a8255038de6525403280bb0e661ce4435884b0fe61ef4a818390aa1f120ca0655038126119c3798675258e19f42fa8cdd292a120ca8185d729363d22a81d5031e815426a8480dd01ca27e2a84cf55058a19d4963867d0bea525403280bb0e72212c3de9508aa1b0f4c23455098aca5422a85c48301f653aea75846aaa1333741c8950384762ac2297c3c108d10c86011852f0642516c7ae94f3a6ae17ea190c0230a5e3f140b88093292a06dc04395030642035c15c82d9059e11aca408f3b1ef20f4c2eb80e304b653cc7da4321aa060c840b8550787623ce2190c093064154167a485d71fb53f1611b8fc4aa0714bc0b892c71eba50fc0b8950181265402a1fd43f1d76505c7ad452f82e2024c297950181ae119aa7fc0e301ca53f673393c51f0953ee36d8654a96701947aa8fe51f1e3f5412d8041083601f2297c17100462d84a45852e82f7329c2ff817aa917516ca4a8087036e0194a4680bb0e76206c4268f730de618fc705c5cb02f701c4049817b049d2d86049800901b6038c06e80e516c209fc01380d909063e14a388e7a8a5f008c0b880930a5e0c84705534b8076026a705c6f30046525404381b706ea4df403280bb0e76206c42693b31e5e14d62eb863e8a5f024c7b9832184fe05ee01a846882e314dc0119495036e021c7f8817102f63d941908fb905ba0b4c4a194fa864314dc0bd8f6502e20ae40118ff11c1614bc29a9495036e021c03286c706c21bcc670860d0c2a4d2c1688f8101c602ec39c884b0f7a0e447ce8321029e53829a5c0230a6e3fc4379817b1eca0d847a2934b064a1cbca70534b86ea1a0433a8c2d127f0d443b7c14f069105ee0119495010e06dc0b882b900ca14dc1678f8101c6032457c8ff105b23ee437980d7019e05ec19385cb0ede4fea193c0bb0e76))) (q (ReplayFast.packedGroup 6 0x11b406b80cb010e123c2498fd71e820b2405d87330e6a21ac43687290ea61dfc3f5845d000e116c73acf630ad209ec73a8fa58502026a3b7c1b5010e0194003845b00fa3d8c12c93711e350cae011808700ca19f433a83ff08e2107c325937d0bea0cac7e08f3b1f8a06dc7d2432b8656192c9be84710046021c0b7800900ca1a0433a81b501761cd4436875301ee4da4049846b005200cc06c82cf12721dbc0a253698e6e216c3ee873510da1fac33a83ff0cfa17d42388023010e4da4a7493f308ba4fea9f9c471004619d41ff867d0bea4da439a886d0fd6021c22e8ff0a6d30f242028fef1fe21bcc6ea432b883e11c41ff8023010e019433e867506563f0479d81b70c963f149be85f51f4b175c05d8dd50e6621ac3f9856109493c463ed8eb590da1fac22e4e939cda15a47ae432b883e11c40438065036a192c9be80bb0e661cdc435885b0e3a1f74195814700f6001c01e94e91d62175c74943cd806611a2195c087036a019405d873510da1d4c06b80cb004605bc49c94a506564dc413f84f91d6a07d4a388eb886433ae40a88f4c82e706d4011808700260f240c183610641008e01183cd02e6038c072887d26ae53fa670c00900ca0b841ce83a10c8a0e8c18e85cb0bca4fb47a0825b1e2105ce011800902e615e243ed29d1f751c5e1a183a08d6f4a749ab8fba8ba7024c23541798e2e03620b9c0230db6121c24a86550012035c1e68023092254540118495090e1b6c32a800901ae0f34011848702e63eec1ce83b11f4905ce0118495090e1b6c32a83cd00461234a8081731f724da47ce417382f254041e68023092a3f140b982c7083e11b406b80d10ab6021c032861719c2328ca828cd90ba6180c3028cd5049e337c34681f526164fcc43e886b10fe1fcc42e84a50a1a1adaa82c41f0bfe328a0bcc46d010e0f3401184951f8a05cc163806502f202ec399886b0fe626aaa80c3cd004605cc24680d700125404a828fb9073a0ec47ce55058046125433a84910cfa17d41e68fc501ae002430b8cd90bae541aa80c3cd004612547e28173058e123423680d7010e0024032817901761cdc42d87dd0eda544c0fd85d72866091ca888fb882e7008c24a84870db605cc32a54ab85820b2c7994173879a05cca2d94ab1eb905ce1e68023092a3f14248867d0cea17d40b994fd996632dc4fcc631196105ce1e6802308da035c043800902f205d423381730ad23d741ce83b11eb505ce1e68023092a3f14246846d1cca398c165817288cf00ec04c872b10da1fd44d543cd804600241e680e508ce4a742ad93f08cdb121c2488fda88cf008c1e680dd01ca540404680e329fe53f41b080db001219b4a81846713f1540e03882d101b119b6011848d0cd9540694e8e7a93f3192c94e8fe91ffa185c4fc54ffa53a3e12a7ed29d295b39ec2b48f689feb3dcc2b48e848cdb0f3407280dd01c6008c36e866d0cfe121c9e48fe91f0a39ec2b48f6906c2185ca568ca30ade18142c68cdf1fea13bc2848ed3197a051c27154ad80ee2ab24fcc3ff0cfa19d44fc8f48879b008c004935f07993f46212849e879b008c00483cd08da15e261bc2df29590f367e882c5036a008c043800900ca02ec39a886d0ea61dfc3f583cd29fa30dca7954fd879a008c00494bba84e15e2a40c2df282550f603285cb0f7e096c9f65427892212547f243cd804600241e685789fdb108420f8fed0b163fa21e6cfd1058a021c0da806501761cd443687530efe1faca408c37079a01c4317873710b61f741b0802301ae121c7f4841f287a09b41409427083e031406b8071010e06d403280bb0e72212c3de873710b61f74399886b0e3a538ca5d94e8a9c70194a7143cda90218bc1ff8fd1058a021c0da806501761cdc42d876d0e6a21b43f5877f0ea60d8433e86750bea30dc7a283cd27f607ec3df824704b60e047c08f9d077a325261bc1b5010e30daa40cfd1058a021c0da806501761ccc43587f3004626ac00485792793121c24a8ffc9fa3008c9e48fd0a7a3024c2468466a79300249af4fd18046002429793c91fa20b340da8023010e002403280bb0e6621ac3f9948128b64f44a6ad45b29aa53e60048578a9ab121c7b489ab883e26aaa40cfd1059a06d4011929b02e65354a4054f3a6323f5aa40c023036a021ca4094ef80124c647a05481859a019405d800929020244004827b05024c64399886b0f1e0b347bf825b05d953561668087036a019405d873710b61db4399886b0e3a0ffca6a8f4527f63e0412d8241000a01e2a6ac08700ca02ec0048e5f1e662a64a40c0d70af12a66048873310d61c74032827f040e2a647814e5f8122019405d873710b61f7400485d7286615e406b848704fe3e140fa94d882e7024404380650176008c00482cf26e215a413d827f050207d40b993190e6621ac3948087269639d20b9c08700ca02ec39a886d0e021ccc43587291cbe00fca388f451cc60f240b9547180ca175c12c87be9cbf1cd443687010e6621ac394808700ca3c7c72f83c9007605ce0b98096a5370b3404381b500ca02ec39b885b0fba00247b28f2f25364f4698c8f62a53700242eb943325363da27e8c0230a5e00247e893c9a6324e5a7e8cf7301222be47aa837526fa06d4043800900ca02ec399886b0e3a3b247c7825b1fa24c647f24fd180123f44210841f200a) (q (ReplayFast.packedGroup 6 0x8c76483611996521c0c186f31faa004c7fe846508ba073a764c73510da1fac101819305a2516c011808700123da4a858ec91ec93db6043848f09123fa47dd8f6907920b1405d8eb59d6a1cd27a6c57913553c7e1008fb89e37516c01180090af20e967f08f6f200e4b1c1b083a51fdd3c4639a886d0fd6064ca2d800912d315e4139c023010e401c7b782731c023fba101c20303260b440388023001203dc4b480d884074d5c1014e0f89263e62700c3c9292d37ee6ec85611b850e2e66585611985080e1c58203036a26ac2488fb684070e2c0c9945b0c964edc011808700ca02ec39a886d0fd6080c7ae8fb71f8a4b1ca7642038326516c32593b7010e019405d87391096206439a886d0ea60e2c0118e01040637ec1b08cc91996185c3188cc70bda3f842468fd69bf73dbc2488f628407516c04386c70de6332c6ec856d06c215fc3838e0304063db40a88eba8717064c004838b036a06cc6fd8ec48717064ca2d864b276e008c04380650176383c39a886d0fd60e2c7e0848d1f723b261e4845c8717064ca2d864b276e021c03280bb0e72212c3de873710b61f7439a886d0efe1d4c70780c505a201c40118e7506c2060c009801129d209b42e58281071539d6a2d8f6f0e6621ac3f994d49c1f192c0c980091c1e51dc6fdcdfb1f25383e043849907fe156c24b80c50196064c16880710046383c1b08ccb290e1bcca868fd49c1f064c168948a9bf701c419e892300620512190c0bb0e6a21b43a9877f0fd60c824d5c1b5036e3f020b9c73710b61f7439a886d0ea650cca7481731f71064e9ab81928a6b14d47b74985a71202ea2e8c2c326690806048943b130d064e10081930ca63eea0c9c0230012064c23685790ba11bc6236940d272d1746236864b292a401c23f847b1bf654420c9c193040253e4011867d0cea032c06b84870922125424693c90cda3d247f485f50bae37446638dd50c2e0dec94d8d1308b70be413d41938402008c004845b0c96064c7a88f491eaa1bcc07d8ccb1312263406c836128e5064e0da808700ca080422d864b26fa02ec011819307fe4b1c2e886f106c23324a548cca8de301cc00486f11ff23dbc07d832a8de301cc01180090de6263407b80d9059e4b0a2e8c1b5010e019405d873510da1fac3bf875300463b24190932283274df401180090cfa19d42fa95110326175c4c28cc71baa0d843798fa51edd064e39a886d0efe1d4c0da8023010e1b1c8038e0f1d920d840fd8cc9199606040c1826d198e1bc4080810b02120a0431285d125263ac40c988a51d09116e0da82010046021c032864b26fa02ec399886b0e3a116c78d84851ff23d247fe86f319960d847b4937129823c8a22dc0230cfa19d41ff85f508b63d447a48f550edf1bcc6ea84eb08063d342278d5088b706d4043806501761cdc42d876d01ae032c011845b0bae331c6ea8361070a1bcc7b793cb048d116e0da808700ca02ec39a886d0fd61dfc3a980231ffa3b2424181cf0643116c22e42018642080423694f88403080479d8321001215e40118087092212542468fb71f8a3ee42eb83c91e2250ca230c86d0fd50806100847108ea11bc325932284030c8400482010af10cae04882cf01b108060da8321010e0194248849526fa02ec399886b0fe608044d58f408403021c0da806501761cd443687eb0e6621ac394848d0922035c06580230402107ca138fd708c2117430b80071ce9080604381b500ca02ec39a886d0fd61dfc3a9873310d61c7424a8491091a008c1008fd70ede1172100c087036a019405d873510da1d4c399886b0e3a008ca8a8087036a019405d873710b61f74764929b0bae4dc4100943304b23c7a190c023010e0194195832127e640147e08f3b1f6e06dc03992c71f72192c9be80bb0e661cd4435886d0e3a1fac22e83c129964da29f9c47308de2382802c3210656008c004864b26fa54449638087036a019405d873510da1fac01193f30852544ca808361199654140da808700461cd4436875329ce054480255018e6a21b43f58023010e54047645513882a01cc1e0840aa7e71cd443687530e6621ac38e81b50046021c03293f32a2654561b09483a906060aa82d4972a09544e039873510da1fac011808700123e9422e8706aa233f847f286f3199626241b08f631f4b0b3c7d2550980ca3efaa83c06501761ccc435871d00fa00143df4fa5812209ec3ddc2fb01b10c861958023010e019406580d708da0c847e08fb7036e4b1c2498fb926fa3f1405d87330e6a21ac43687290fd611740038fa50f763d727d2c56904f63e947365369a58e3ee403283c1000e0f1403e8fb504b23c5421a85c700c20fda190c46d0656008c0438065036a4da49be80bb0e6a21b43f58f1b258e38041909500aa0b1bcc7f75501aa021bcc6c0550188ba3fba190c32b00ca008c9b4846d010e06d49be80bb1c023c6c39a886d0ea61ce44258819258e0c84a8284150e76206c426873710b61db406883c1002600540c1840f0b96091c1c2863e9c031cd4436877f0ea606d404393231d92116ca804321836a11b404386c71c023d447a28f550de637642b6857f04060c82a82c73310d61fcc23684a0aa031cd443687eb08da008c043845d26454fce399886b0e3a538a78dc0231fc23d047f286f319960d847b193711e3609645795369836a) (ReplayFast.packedGroup 6 0xb3405d873510da1fac0848f85004600242db945b1eae080c3ac842104e64d0c7c445b79f0a1c5c24394f888c7064c08486491f090426084847108ea11bc9f9852f26450e361b0832518490c8612d86b6821312640c986db02121952041c25b01050a1e98c8f8c8297021c03280bb0e6a21b43a980230072000c002803b02fe042c742818f050202a2085c08700ca02ec39b885b0eda008c12d932f298a08fa084c14b0012042417083a10216520419b8e0e8217064c085828719c2510415e86ff1e810a1e00482e107420c740438065092a124c7a08fe104b60af40db9439017650c47b1410b9efe124c37f8c3719c21c847ab41098296064c011808700ca261c084945b2902516424a848f092626ac7eb8fb706423d8a084c14b130e002460e8f4d0296261c60e8193010e01940848fb71e761bfc12d82bd1eba07eca1e86450192030c9968281050a0a0c7368f1500b20292084c14b130e18bc0c98023010e019436382bf01761ccc39a886b10da1c743a9877f071a0d846648ccb08c6060c21280110216042413682870506175466385a10d461764419883510fe21cc41388550b6e19a46628dff0b8e38222eac5e5287a3d021c6c193010e01940a58987057e02ec39b885b0eda30742ea8f63071a01cc2f28415084a10341e88f608bab0b6c37f86450b96175260ec023010e019406580d7092a124c4d58f411f6e0b2412d80bb0e661cdc435885b0f1e1db499682f10502532413d831d266a3d8a4c3c62f0326008c04380650d8e3de47bf8e05036a4b1c24986ff1f0230dc7ab945d1e662d840fd8cc9199650f405d8619198e1cd4351886d0bb21d4c41a818310e6042c08494da829712640c986db0296195238bc3ff0cea19f42fa8f791e663e3c7c681738de6175c6ea414b8296107c01186c70c5e05cc1ba82e10c8a17fc2fb85fd1aa235246a7868d251505ce0a5948100123d3420f8193010e01940b994b101761ccc39a886b10da1c743a9820308c60d8479d825b00fd118e011808700ca520a101c08700ca064ca5880bb0e6a21b43a9873310d61c74132802328ba520a0b9c193040605cc5b082bd1e7505ce101814b083e021c03280bb071a528c16d94b702e50e36043806501761cdc42d876d0e6a21b43a9873310d61e3c38e80231e5e3d7412d807d000600140c1823f06ee0bc2101c1931ef23d5ca51838c829712640c986db0caa052c06b8009092a080c4d587172731080e24784950296516c06b81930012080c1ce83a107460cdc1a1949308c60aec27d4463832613ec7d78463294d080e20f8193010e0194101848f0296516c0c98023010e01947ae8f571eca0afc4c3414b8932064c36d814b0ca91d667bc8fd51f1d0bce9be94ab046d052e06b81930012019424a814b016a06dc4d58f511f1a0e741d0825b07460c740e787591edd073e06b80cb04fe09ec0fa828126d9052e24a80d70326021c0048065039e0e8418e814b1ea23e3412d82bd017650c475a414b8326052c13282f328821c861618f3285e7052c00480d7039e0e8418e839d0746123c0c9808700ca02ec39b885b0eda0bcc2318df31e89118e043806501761cdc42d87dd0e6a21b43f5873310d61fcc20f8023079250cc23185cb274e099c252857b07150bce06b8f7709f2505c75f414b81ae00240e7839d0746123c065841f0326021c0328c1d04fe09ec0fa820705023ad40a582bd1e0600fc12e807d0e42216c3c982f28297035c0c9808700ca3ccc7c08f0b079200fc12c807d0e3a21ac37e801709f213ac0808ebf1f12052c74c4eb581ae032c004839d0746307413d8281091e019405d873710b61f743b68eb5274e4cbc2e5825b28663d1275ac00901ae0e8418e80cb1e663c2c12c93be983b01947ab8f2f057a096ca4446b786c22a920e7c48f01ae032c20f8193010e019435b81cf04fe081c1c68f3b1ef23c5415e825b007e02b21c6c4990326008c043806516c20e344c3c0bb07923ad235bc41f0326021c0328203a9623efa0e7c0c50326021c0328f571eba3cbc15f825b01761ccc435871d0f1e01f4176803b007a0a0473293271d2d064e011800905ca064c038945b05a2073c23682030d6e307478d8fc508f60ca407d80d9131a18dc4c34f1ba92a008c00483a51ceb4c6437846b7840611b416883ff08ee0ca4a85864d272d0ca6a068fe8840711b4238847508de4c8c61b8328839f080c0e781b526ae1adc4d541cfa6ae073c101819305a2516c03882e5004600243368c1d1e3e3c6c73a92c29e3f3eec7e280fb2a163c7c06c52c39ee63d747b486f301f6263406c466d8cda3b247888f99200a3f541d250059f7612147db4fd586c21bcc6654f999d923ff42428fe49e233da42428f629d9312242498fda839f4d5c101819305a2516c0118087001201940e7864b276e02ec39a886d0fd63e64788808700ca064ca2d82d10406073c32593b7017601c401180091d9239d61b08ccb126a1bcc06c80fb1ff9073e101819328b6021c03281cf1eda4edc05d8e751f76121c7e04e758e6a21b43f582031eda064ca2d8023010e39d41398487091a4f247008fe89edb12542448ff8839f080c0c982d128b6008c043800900ca3db49db80bb0e6a21b43f581cf1f333d747dd8fc52a1638047dc41cf810e019405d873510da1fac3a9855b018a080c0c982d100e2))))) (q (q (q (ReplayFast.packedGroup 6 0x4d04552826715dd052e2368009021606040a58e711eca11e49d242018106008c1008287292a0bcc19083611992332c31b933a8643020c1439447258e1bc2143c201010611b41438c371ce20c847db84771f710c8601194e4850f020c2368009050e4e842bc8fc0850f0c8494e8535004608041b082871ea2096c552453581060a1ca11825b04020d840118aa48a5f0a1459c43218106042400483211fb64b1c7f4847927e10c86041810908ee11f47f493d11ff10a1e0c9808300120c847bf93b908f20a1a231d4c91a310c86041819308ee11f47c093d11f190806041800904025254179933b08fe11ec73a88e085e7020c0848ffd08f61bc49638fe884074eec7c7420181060604100870708f214bc7b7420188fa31e49e88f6e830311b4a5186ff1c19042e7c28f5705b64c5a041c1930046080c0858181046e17ec1798201010609ce03280750cfa19d45528af315de18c41338617280a2bb2100c193021606042fd82f3046e080c0848023010e05bc00480650cfa19d40a582010d6e3cbc12d8af315de18c457685f507fe1c1c9f593910e0602ea100c1090406042c0a58193030217ec1798237010e01942438201017606dc29a42018012042c06b83a1063a0e741d181090406052c2428487032606042fd82f3287e261c0e7c06504b6073a0a5cf6905b2052a0c0c10b0212002417083a1030219247a4834329023b4c76484f91ed90606101818105760024085818385c20e8418e839d07460194a7b418182160b8410181090c92052e00483a1063a0e741d180651ed2024457c933304fe3d2414081f504b60af49b6410b840604240c98023010e002403284630216516ca2c80bb0e6a21b43a9877f0fd6052c190827303023eec7e28fb7258e3ee41008617292e004c00a817f04de063c14082851cda03bc05341818cda5164231808706c2332449a8183030253ec0088101031e09b414082850506503439d8fd50c2e53cc1d242738642052c0848463010e019410181930216516ca2c80bb0e6a21b43f5802304e63eec7e28e012a1e3ee2139c32102960424231808700ca080c0c9810b28b6516405d873510da1fac3bf8753004600241b089350306060400980110202063c1368281050a0a0ca7d82730e763f544b4473b9d623a14796805d135509ce0118361126a332c04380c5090e120c139949d0de60284758805d1e590c86084810b28b6008c7b48f5b064219b47b1857380e210ec80043218216516c0848f691eba052c231808700ca080c0c9945901761cd44368753004605bc94e814f1271052e0848463010e019410181930216516ca2c80bb0e6a21b43bf875305be0c842b9814b1f7515ce0848023010e0d8449a818303020044080818f04da0a0414282830c923aac73d8f232902017406280a086430b7ca2d8f6902971224a09410b8212118c1018023010e0194190937d01761ccc39a873710d621b442d871d0ea61fac3b6876f0216052c7dd8fb71e763f14963825b1f724f1ca4b85cb078a15cc7da414b80460424132866d06c23324a06814b0b6f50a47aa414b8212118c043802306c2060c001806504b601e2085c76f0212118c043806506424df405d873310d61c74101810b1f763edc8028f3b1eba01cc12d814b0ae63ed40208a98829702442e5885482171dbc0848463010e0194190937d01761cec40d884d02163d547a094ef1e9201cc24285b71ea1042e3b7810908c6021c032832126fa02ec399886b0f1e080c0c9802304b653ec4c680910216261406780d70b96052c579863119920dec178414b8406096c043806501761ccc435871d1fca052c54cc07d082a10424c6c76f064204240c9802300120b8c7b987071ec619b422b807325360e94379898d269d261604880bb0e6621ac3c789850f7e0c740fa94c904fa0a04175410b8122042c101476f8212118c043806506424df405d873710b61db439a886d0efe1d4c399886b0e3a080c0c983ff29f61dbc54c83611e763f1412d85d7278d2a6633a867d0bea064c01180871992332c49a81830302331c0088101031e18c41368eb129660a04142805f1d0a26ae07780a08edf0c849be810908c6080c04380650ede3cec7ae8fc504b602442eb88558f7e07d413e828126591dbe011819302120c84a7d86750cfa0ffc2fa8463010e01949be80bb040621547aa8f2f130e53e43b78f50930f035c54c48558046042419086750cfa0ffc2fa8463010e01949be80bb0e6e216c3b6873310d61e3c101825b10aa024499682f10502532413e831d03ea08fa42ac3ff1ee650d42eb8cc7070a3752085c27f021609ea390c06501761cdc42d876d0e6621ac3c7825b2899118e0da887d13550c862318649040604240118f4906423eea231c649040604247a48f691f760b2404882db04fe09ec0da810b83ea0a0408542038212064c01180091f0a381410184631f1e17ec79985d51efe4ee424286b71eae185c6648dd915de0d8c12c8f7727622fec6eb946906291ade16c93168bab17ec7998f8f0dbe19f433a86db07fe175c2fa8dd1198e2bb412c85d504ca185c1338f8116fe4f1415945d59eae0b6478542038212064c7c2808700ca3de40da84631f1e0b3405d873b103621341018f7f090a01cc7bc8f8f059a53e47c685b78de618fc21d85cb0821080e0c98f79036a021c03284631f1e) (q (ReplayFast.packedGroup 6 0x80c04482c70c2e3ee4963846b1f6e11b4241848d050e3eec7e0841f03762e8a101c17b04060b3c7ae417b8c9600240bd856d28b60b44190940d040115b60bd8023001215b43858093258e11ac779803303191c2e2b6864b26fa05ec00486810cea1c2c956832106a215e416792ad0046062408486b70e261c1c4708f451d9e1bcc1928c2d04ce0bd45984713811e00240c680fd255a008c0c48065011611ec30b8f2f1d760c9409f874d10961ce405d80dd26e6399235bc0230212023c004818d01fa4ab40328f73200e1adc04494950e9a212c39c871301751c2e01180091de608040398fa48adb05ec00485790cea192c33e83ff0bea4df40bd802300120194084856d08ae024c235803307820f4c98d8ef11dfe3bf49fa841b08fe1bcc20489a30fba216c39b80bb01ba0a1c9e28e5a8adb19d4325817b0046062400486810ada1c2c956832106a20b3c1ae87170c2e1ceea538fee8e2f4ab4a52471381ba15f2385c6750cfa0ffc2fa802300123bdc77f8ee51dfa080407d86f30bae024416789a101b115b632583ff272e008c084937d02f6062400480650d0219d4072870b011e4ab40c6832106a203f4167835d0ada022405d873710b61d2c35b84f927291c2e07283ff272e008c77f8ee51dea175c0414201804652820bdc0230312002406b817b0402516c3858f991e22185c38b8fd7090a3fa2385c0d70c96516c38592ad00121c0c1ff84972a1617562ea8ff8892f194c24b470b804606240048ef71dfe542ca214201804605ec381810901ae032c325818900124df41008f990e164ab40c6803101fa09fc78886170e261c5e963950b1fb51c4e3788287090a3f5a385cef7090a3bca381c0d70196008c0c48009090e4f242468ef71fd2063430b803104fe3da2100c17b01ae008c00482012a163bdc7fc92ad0bab13e4769420180460424325937d01ae032c0c480090d0219d410092ad031a0d4401880fd04fe1bc406e835d0afa185c9b98e7686bb19d433e83ff0bea3dbc27b835c840311b406b80cb0046062477f8ee51dea510c04593710ad209fc7718e5b03ea0374a38417b88da035c06880cb0c96008c004806501ca05ec10081090e06516ca4685d5255a063401880fd049e1c2c22b92c70e0e3b3404480bb12461cdc18e93b48e1712642f684968e07008c0bd82010212192c9be87028403035c065802303120024a139319091a080430b8fd68e07039423680d70196002403285d5255a063401880fd04fe1bc422b92c70e0e3d047668089064a4dba378c46d00460624032866d011202ec39b885b0e961adc30b8f450c2a3b3a35bc0651dbe18547aa466d88da035c065806502f23cbc75d808b064a02ec9cf942c8bab039423680d70196008c0c480651de63bfc96394431dea4dc42b4827b01163b8c72d8281017600fc9f0809a82f7035c06880cb0c96008c0c4800902f64ab40c68031021e09fca468535049e172c2ea848d0c9a107c072846d01ae032c032808302f23a9c044803d1745175632585d502f514d606b80cb00120634018827f01fa4ab401181890d0219d41a885d5091a14d4326c1b91dbe3b3c2dbc6171d7514d6a4680e508da008c0c480650a6a13dc04480bb0e6e216c3a585b700ca175c76f8615864a04fa29ac3ff0cea19f42fa80e508da035c065806501063fc47a281791d9e07ec04485348bab0ffc0658009031a00cc24c8469092d15f69b98e848adb008c08483ff0cea19f42fa948d00ca401c7b78f511db602242eb81fb0a6b0c943858c8489ef3dcc2eb8f2e86bb3dcc7978ebb0de60c94642417b883e039423680d70046062403286c71bfa3bfc166853528b64e4c77394430c2a183424681091dfa02ec37987330e7221ac42587f31032526c0bd856d06ba15f427b84f1252514d60118eff059a107c072846d03123b942eb8535288612341944535804601949b885691dc6396c12c93da8653008c77f8ee50bae0ffc33a867d0bea0b34072849908da019408484971dfa1bcc4d180bb0e6e216c3ee92fe8643023c0c6802505e703dc06c42878046002406e80e51cf64dcc77b4273a6ba1c72101c02300123bbc7ae810b811e042a100c02300123bcc0858f6282f3008c0048ef51eca042e9e0818c821306e40de8edb255a3bf205cc08b083e5422041c06501161c4ca1940238012008c04180db01c6039405c81091cce3e1404693c51286042c11b85d51efe121435b8f570c2e0804577410b85c212249a6817882134d5c05cc08301ca038c01180b90212042ca7f87591f19080603b843b1a99064e0a783508213008c04180e301ba039405c81090216399ca7f8f791f1e3d5c0468f8d15f21bcc38b8f7f15e6020c011807708763542085c0230106038c06e80e50172194c084cf851f763ff4a5683611faa33247fc86171fd2123419440b9810603940718023001202e4244864d02163de41b081091efe2a94041802300ee10ec64f41098172193404180e301ca53fc7bb814f09f502e604180e501ba038c06d802300123e147dd8e7b295a0b541b0808d1266036424a8f6d154a020c01186dd00ee327c1c585250b2d020e01180090326020c23680b90402042411b85fb04060bcc23f94250d6e52bc12d827282131924084414b9f0211e47c64109832604240418201029611b405b8023010e3e14a408f4904b6) (ReplayFast.packedGroup 6 0x1cdc42d874b27ae04fa101c08b004602e4777808f001206340878ea126a6063c0bd876f253e3de49e1871f10da1cac9b980991cd902e60bd8023001202e4101945b0cda39c418f92c70126008c00486db06523bcc0c6803326710ca6049800908160ca41e6818c8653008c0048eb3065213e42bc8efc8817008c03292ad1dd24e4c77f80e308fe02ec399886b0e3a0ca42e983d31de2010420d807a86531b6c99b42038172008c0048203063f4d7c084420382f62d8405c92c708ae008c10193b91de63d0407192ad0a65080e0bd80b916c2052c049800904064ab40c6803308d614d4241848d0ba9080e5b0814b08ae008c0328eff1dd23b949fa847f01c6096c10185d307a63bc420d95070e1e003412042038046120c24683291ded052e96380230012019424794a30ba600cc1e9931b1de23ba47798ee52726010420d80e304b601f438e886b0e6602ec23886491ded02e601181890172080ca2d8201255a193405c820328b608040478009031a043c07e8033006205ec3b792ad291a052c032831f1fae3b3c7538f65007a022420580bb08da52542bc8fee881701c403287330e6e21ac42d871d0e9601ec09f8415063a102a18fc0b90406516c100808f0012063408780fd006600c40bd876f255a52340a5806501160c7c05d846d08f211ec217431f80460624a2d807100ca1ccc39b886b10b61c743a5831f0c2e3d8c74b942d007a0c7403d84150817093406b840a863f1ccc435871d00e201947588fe5007a01ec20a85ed081d080e0a580b902f6008c004937d08ce4ab410181b902124c64766420382f602e40a5937d08ce1dbc956820310324ee2101c0b926fa05ec0a58467011e4ab43b78009031a00c407e82030ada0c7c23c847b08de4cec7fe431fa8420a04045808f0012063407e9353031e1dbc956806501761ccc39b886b10b61ca438e874b0afa0c7c53380971cc601e41509408863f022c18f457d80ca3afc30a8f328adb1c4ca7c86b688cf008c0048eff04023ba477a8ef31dca022c23d846726320422233c0e300ca02ec399886b0e3a1e3c12d80e30122119c018827d09f70a04176446780e602440118065298201e477180390082081c01b83d11de1052e05c817b004606240a5945b04024ab43b7864d0402023c004818d021e52341ff939700ca13ec2338f651d4e022401e80bb0e6621ac38e807b083e3fb4381857488cf00242bc948d00ca022c05d873310d61c740118189011e00240c6810f26a6063c24387030ada119c30b857c89f70804956802303121cec1ae94910c2e52921aec5b71dbd0a1e7c08f570c2e3e3a0a5c0b902f6008c9be814b050e04243ee85350e050a1e0bd80b926fa052c0478009031a03f401892ad0ede080c2bc80b926fa05ec0a5808f255a1dbc004818d006203f41018759017205ec9be814b255a0d74340867506a21dbc1ff9397050e13eca10831f85020c7a1aec08b0e750c7e12d806526590a1e0a5808f255a1dbc004818d006203f410183ff272e01943a6835d0d6e3e0404481fb27f65362101c0d704fe1bc20a5c3ff0cea19f42fa939700461b6c77f82011dea3b940a5939d0211052e2eb808b00463ba412d80e31cbe3bf43798b06817302e4a4080b90fba02e4004857902f602e41018287011e00240c680250066052c7a085e50825052e0bd80b904060a1c04792ad00121dbc0c680250c220b6c0198b610296096c18f872108261bfc72b8ece8e43395c76646ff83f6022403285cb287a4f1c23c87711db6206c19293ae829705ec7c08f7f0116052c209461196c219142f293ed1e821f74299c7eb1d990c7e72b8eba82973d5c0a581fb28790a1e5b0802300123bd4772857900463bcc37f8ee703f60624308861901163ba412d80e31bfa019436381091dfa39ac3df80bb0e421cdc42d876d265a4cd413386ab063e332c299852d2525080e05c94810172080c95687dd02f61dbc5b0828705b61d347c088199e8a3b3c3f5c25b1cad1f7601180090af204223b7c00926e6399a3a6c3c908ee022c5b08009255a019405d87330e6a1cdc435886d10b61c74380876d0e2e1d343acd41b1d711d360478009031a043c07e92ad00ca07ec00b803d1d323a2412d832526691c5e0478009031a043c7ab8e9727863cba143c08f001206340128031255a191406c827f0b96036c324857916c2008c084873b00ca022c23b80831ed23d24a788f84840702e40118ef502f6008c77480090af2008c23b808b057e038c032810901761ccc43587f30c923bdc20f84a0817305ec011800900ca032c06880d708da122424a8493050e042410192ad031a00c407e810f04fe19b405c8f7f1fae3b34752808b01761ccc39b886b10b61c743a593c3027e4f5c7a040b982f6035c06580090406063401880d101721c2e2f3824e8cdb52c4a2c8f568adb0a1c0328e971ed200f4a6b40b981ae032c004817b04060634018827f021e03f49568023092a0424244828708da01945b0866d011202ec399886b0e3a15b405c8f811e8a4f0c753456d850e3d2475593c31f0902e6236817b16c2008c24a810909120a1c05c4203804612540848489050e124c23680651dd23bd477b8efd1de60afc045841f01761ccc43587f3094a15fc27c8efb1d66055c776417b8046062400480650c9605ec7778ed71f8a023c0c6929f0066))) (q (ReplayFast.packedGroup 6 0x2e605c8f6e82e700240c18091059e09fc0b98e1d085e05cc3258eff1dca3bbc340867d0cea17d477985d704020d4427b8eb2840305cc0048e1d02a63bb20b9c18301220b3c13f800902e638c4217818304ca05cc74993711e2a011479d80690c96511c7dc808726fa0244167827f03ea3edc1e482011d8a04140d980170e0221b439a80bb09f2038443e8fc08403002411b8e3082e7021c325818301220b3c13f802704f60a042b49371036a05cc1ae8201085f03cc013801f0817110c04042018012080471d435d81f6121406c423783060244167835d04fd08060048e4b08f63894034820082e706d4043864b03060244167827f004e1a0433e86750bea08dc1a8840b085e05cc7a28ecf1fe24fec27bc32518ad05ce2b4809126e20b3c13d828104fe009c04381b502e619d433e85f5279e07d4132838b08ce11ac24bc1651e7111ae1928ecd29fa175c1c28d9688cf315c62c863118b90e2e0438edf1ffa3fd4a5a8fe5020a0e2a205c18301220b3c13f802726e215a413d82810c96021c0da817301e6125c06c4173a72e4f3c100842f02e508de33a864b272e4f3c0c18091059e09fc018802704f60a042b493710d02102c2178237040110be07d848701b1102e325818301220b3c13f835d02e719d433e85f5001238947258e39114e05cc72343a59ff23f847948e8107170f2402280e10136005ca5c872c86bf53846558d81070a31421aec031004e1a0433a823782a60d240a242018012389471f8e211c260b2402280e1031351bc04d4183801206243258183046e080419486810cea0d441b0835d1e8a3b3c7f88325185a1bcc98c8fee86bb0d841ff86810cea0d441af83a5071633241ae8617064a3d521c5c3ff06be15e41c543a58d0219d41a883ff09220e361c583a508c63f541de8fb2871714dca7083251ea10d7e1b08c25185614dc30b94bb200d08060048201065338c40b28f92840319d4325867d0bea08dc0c1868103120d441b082011e8a3b3c7f893fb064a30a2100c2370c96060c340867503120d441b08c210cea19f42fa82011eaa185ca278f39077a325a100c3251d9a3b7c1ae876882f70d84340867506a2080429b817b200d08de32581830d0219d40c483511eba3d947978ebb1ee60c9411b83ff26320c7e7b793b3050f1bcc63942379ee6380c33e86750d8e3d8c2fa84f7185231b46428c8306be14e429886ef0c26182c949420188c607bc612838b1ea20c9476d41cf8d0219d41a880091c4a386471888a7071906260a5864b030605340bc4183a93e1d1a0bdc6171c1505e6004867d0cea38947188e3b1c960d8430b8cc9114e4c642fa87691c71052e00493e881733dcc33e86751ec617d427b8f06804714dc7d7400981724d5c0048023063e02e2004c0b900460024a2d817908ce4dcc9b2814b0ace5144a00414b804602e423385fb001205e404782dd00e24d4c1ce83a103ca036424a834302963afc0dd8f8c82f302e4011800905ba0e841a1945b02964e6c1e68200804702e400481790126008c956818d006611ac06b93fc804705e4049817b029602ac05a80b9004600247728ee903063b9c16c839d074209fc1d1831d006a073c235418382f6008c7748ee504b605e49638ef308ae052c05b80ab016a02e40c480650cfa19d40c182370bea4fd49bb8a6d278e4d9438793c5083e3bda0c1c14b015602d405c8009030505e605c800902f2023c0c68031277a05e40478009031a0074018817b0172008c0c4840b050e4dcc9b28567045e5002101c84b0e8505e60bd814b015602d405c8023001201947728ee904b605e4048933305b209fc140839d074207d498a41798046052c05580b50172002410081831dcd052e05c81790406052c233831f9ce217ea101c2030171052e0bc80930012052c0c6803308d6035c18f414b82f205ec96380b90046019433e86751dca3bcc774825b057a052c11b85f508fe175ca2988c9287105e605c817904070ca49ab876e82f302e4101800905ba0e74a2d8179275602e40118ee7057631920bcc0b90406002416e839d00e20194217808f26a6063407e81e501b211b429980bb0112022c0bc45338172002416e83a1063a019439b885b0e9604fc05c800905ba0e8419b802328c5119e9ab80b8885f02e4101800905ba0e8419b80231dd9080e05c86810cea080c19492ad0ede1de4a3f83b106990ca607180b900463192101c0b904060ae419492ad27f90ca605c800905720e740118ee5057a5154774420381720024101808f031a00c49de832902f602e4011818900ca01d42178237050e11fc23d94250c6618dc383825b1562099c9f1442f8406102e05c92ad05c24ff2194c20301720c7c16c83290112022c7b24329804606240bd80b904060c7c16c82e1050e08dc03280bb0e6621ac38e87170c2e53d47a2431fa55a4ff405c420382f6008c7748ef51dca080c23c846f1dfa4a7477b420384b6008c77a808b0172002403280bb28721cdc1008ee710b60b843b693f7074105ee05c802300121a0433a82d3073a0e841d89461069902e6011800901723bbc047818d006605ec2348fb882f7008c05c8ed71dde023c004818d01fa0094018817b0ede062404582031e76516c7ae866d0c2e3f1416f8329063e06ec7e083cd892a520218fc065063e02ea194c46d08ee30dc7db431f80ca) (q (ReplayFast.packedGroup 6 0x1a0433a92ad012e0d2c0a586df077e064a04bc14b004600240b28e3b1c62022c0df93530336063c9b992ad001238ac70c942b1c26385415f80670372010c0c080970e5621b439a838b017638fc23c929d1c8d06060048281050a5084713414b83020b44a2d807100464ab404780090d0219d40df937301ee060c9a9818d0642066c018801d08da248c127834b077a0bfc2f386530bda0a049c593b71c7238ec70c8e3f1c263854035808b037203840a5423780660fea0c0c023255a1a0433a835100120ca40df9353255a06040f0819283ab00247174181877a05940048e251c320c940c041cf9eb6185c7d941939d8606041928f388303060461841798c0a0d6a0a5c0430311008e0e780231f26064c011c23700461a0433a814b03aa05940a6834b04da05e47d9426d85be01c434086750696179c12941d5829609b4297414b846e0d84136802328b6002436f86db1c56052c0ea8271154a32441738b39055e0b8e10282e284e300241e688a683ab008c171801f03a9052e00486db1c964e740a541d5a8b609c4075808d001238ac03886df0db60b7c17182051c420abc14180a11672075495888a685c70b7c143c0710e1509c60048e2b0dbe1b6c1598e13050a2cd2136c02328b61a0433a864b276e08dc136814d02ca0d2c7d9827102f305e47ce42718046192ca2d93b7046e09b436f82e30db609c415a804f01ee02340f080a284e303dc16880710d0219d417f838f077a007c143892284db0d84a2d9393001238ec725814b038a4c6471c83c90012392c30b847b01ee0b4413682ff050209c43c2881b0fde117a171c16505c50e3e1de80f705a201c43408675029a0d2c9c58252871b070406c435f806a0fea171c0710d0219d461e8287829a0d2a136c009077a38ba11bc0230012516c71381651eb50806102823483bb4c143ec40238046073e776800902ca3872011c0230305064e00481651c6105ce16d8644817301b402980808047008c0b986db273a02e20bcc36106bd02e605c8009074902e605c8173001205e42988e4682f31a0433a8537071a064c231414b8012389c4538fd51c8d02e60b980090dbe0efc05c81651c7502e60b986df077e008c00480b9283a07740a583a300d205e40b28009114e391c3798af328da507a0bcc47b02962d840da808702ca0024723942b0de602ec39c884b0f7a0e3c18e814f050d052e00481651c5502e60b986df077e00240a580b908ce38920a5c1730dbe0efc01186810cea07040a540b98046077434086750172052e1a88165050d02e60a580eb011a008c0b982e300de036405c817906c2185c1368533199102e60048e2701721214136414b82e6073c11b8459029507760049344839f00247158f3309ee09b20c0cc2106f631720b8c0910dbe1b6c9b1827a804700240b88023074905c636d86df02e605c404882db04f609fc10382b701d607d40138b610d0219d406a81c10c8a0d442e581cf271a07140e080091c4a229c723941f1c3201a4a648241064a0772011c6db0dbe05cc0b8809105b609ec13f8207056e03ac0138b61036a021c0c080d90912125424993cf085e08040b280230719080616d809104fe081c13d8281001238949c7941f2659073e013801f00124e2c71541718d0219d40b881cf1e8a3d940e081c506a23b3c1008fee839f05c406a80d30c8a030406681c1038a08dc22d938d039d116e06080cd00124e34713423782e611ac11b81ce82e300240b883a59c7605947ce417182e605c424b845b074a14ce94e85370a6305947d7452f8dbe05941df445ba53a05cc00481cf114e053c1c6445986c205cc5b081b5010e1b7c36d82b30a5e116c14280df167223645a0853708b23d4405d81fb28f114be00488a70a5e384a27bd29d085f0024715842f1f19125e94e846b9ede14dc1c6800902ca389a0bdc739017505c60b9817b02e2125a233c42f1ea105c60b9817b02e209b21c5c46f283109b60348b61036a08dc1c5836103f610bc7fc846f01e2021c7c680e701761cd443687530efe09b414093dd114a063c757810102f90e2e2178f6e846f1b7c36d82b3046e0d841c5845b9d0210be29b83a582ca0e3636f86810cea0d241df846287172cd465582850a6e3e3211bc6810cea3dbc29b8cab1b020e140b2834918a105ee5b081b5010e00247128e3f1c4e38ac03480e708de0d840fd80bb0e6a21b43a9877f04da0a0414282831c2638840468059114a03ac70a80a10202063c0be4173801205cc0bd8e1d299a07040b38eb309da3bea0bdc17b03070024194417b82f605cc06980c700121a0433a864b030638ec7a2838b06a23b3c192838d046e3d921c6cff106c230b437981c51fdd0e2e397818382e607140c1435f8c2e51ea18fc06928f9060e340867503060d44325817b07fe05cc06980c7063e09fc21782878012389470c8e4b114e391c1928286863f0c7c1b0838d06bd0c7e7b98f2f1d760c9418f435f9856309430b94de846f10bc13f4201864a0d84703417b82e605ec7db81c1264905ee329867502e6192c33e85f501a6031c340817b1e8a3fc49fd81c106a23b3c1928c29190a0d841bd8f6508b630ea0bdc173038a1a0433a818306a205cc325867d0bea4f3c04380d3018e05ec05c93710ad209ec13f835f050207d4082838b074a119c29b846b298e118a0c1c1c102e5) (ReplayFast.packedGroup 6 0x79e59783a883af079c0eb80d89c1704c42714e098a1237f2703c7210ddd381636c865724ed380e17c865486d70c141b54e01840e09e26ffc08b0112187a6fec91f24ed37ce0438085032d3746a3392768c3f167430f4d4d896e15026a4c08d01d60362694c01d045d34661e884332579338602d9328998f017411a4c97836606dc0da914684e71024139807c830f12440df818703ce15c2641c695046931e6020841b081209cc03d4c65987a48142139200987b106c2109202985b03cc615c055254530760dc8325027d2fee070804701352d86029845301012c7e38e807c95f3016ca014aef95de11cc23e926295df49bc23892648ba309642e84aed85521bb254cc5570dd90f761ee83db0d11299e04482c526b52966380868093571cfc12041cf864a073c9a4823e934706b499449a1a69204fa4c6c3bb0dd9261e242840c930b0b4c07b83b505fd25a60fb94c10e7e08fa4a1c47508e248c491285e5086a10321dbc3b70dd9236601d842511b124e6214893580f624ce39387070949248e32886ec91c3064404c438d80de0e3246cc87100f523262cd85ba914f035c25848a580ae4ca243ec0ed00b221f20bec361036a05f243fc2a910a121f6153940290ef074443b487b821a051243cc491032521de17092b090eb1244208487383c60dcc95048718e3e4fe404c486d860a0d92435c0f52551218e02f94c290b710ec95e4859890a4af242bc5e5032521569a4824690a7121425848518c9e1bb2427c3d12579213601a83f690971a4c3764847899604a2421c129107b080c336483987a2064a41bc027045d20ce18e8396905b172c0c9482b80b24ca2411d3ff00f9208624983d10819206e1e18408903312140c942b1809e4ca2156c2b10dd20ab240ac3d1086a0fe2155c05901d60aac406c1ab0141202e170839e9007171c1fc47f98e6a19a23f8c0590fd703bc99447e987460e5a3f3c0ef28051f961e883f88fbb1b643ecc74d07511f5e0d583d7835a1bb21eac3d707aa1a223e8c7a50f3119ee37e87390b010d3e07c84b08147015c0d480a2868f0d1c33d834e8f9b1204a4c4189810a06223dfc0690f7d020e23b80828e1f01ac38747cb81122c7a3e0c0e51fa11ef60458e008f7301aca1b47a9810a4d1a3d1c6c925151e3e93e927a8f1b01b49c5440b80e6102a1aec07306b91e2e23894e88f0b02149a547838d9e4aca3bfc6cf14b11dee00488a68ef31b2498e47718d924bca03ec06500f901e6032807880f7019403d407f80ca01fa30fc6cb0c3d1876365861c8c371b2c30d45438d9a150a29fc6cd0a7d14ee366853a8b731a342dc45bb8d1a16ea0bec08702f908fe034823e8137021404d426f811209ba0bfc08702fd1026035840888bf022c22f424380d2090a123c069048d09060348240848b01a4122413f80ce04fa22ec08b08b90266042809886331a4418c43178d220c5a18dc6910635135634784d489a71a3c26944d18d1e134218ac69106291ae634586b88deb1b2437a43658d9e0d922a0c6cd0a8114f6366853c86d71b3c1b543698d9e0da21b3c6cf06cd1af634586bc899f1a3c26746f78d921bda37dc6c90df516f634685bc8b671a342d945b58d1a16d23b7c86310ad1db643188368ed3218c405476790c61ea23b1c86310551bc643986f08ec321cc3c5475d90e61d72326c85b0c991d0642d87408eb321aca42461590d618523abc86b108d1d4e43587e88e9b1f343e5474b8f9a1ee23a3c7cd0f451d0e3e6877a8e771f343b147399046208239bc82310291cd6411880c8e67208c401472f90461f9a395c8230ec11c8642888428e2f214441c471390a21f92388c85110591ade43f86b68e1b21fc41e470b90fe20ca384c7c1109d1c1e3e087f88e0b1f043eb470390362132380c81b0ecd18de43686368dff21b43e846d990f61b6237ec8790db11bc643886d88ddf21dc36c46c590ea1b62334c8590cd11ade4298668802f1c4400b46818e1a005a336c709002d193638280168c6f1c0400b46158dfa005a2e8c0690ba11846082806726e915ce24285728bab01c449145c98d2251222dbc6c9289509de048827681530234054424d80e20932234c09308d10956038825484a301c4128424f80e2093a129c07104a509fe048827e84f3024413c427b812209ea2bec091252109f6048827c89c71a5c271440d80e610320a2c06f0289028604680a0814f0234053456d8d2a1722274c69709d1139634b84e489c31a5c27044e78d2e139a040c06d010115a634986c4830f023c0c34185811e06120c5c08f0315103e039840e882301cc208445788ae02ea29ac47127e504260da81088a670f6495a453180a64a92297c0f5275913de0389280892f002472544898012391a235c0091c85119e0048e3e88c7002471d445b801238e222cc0091c6910be0048e2a8827002471343cd801238921d2c0091c410e3e0048e128717002470e4387801238c2194c8510f190c8607193c284e30db4157426d84ae0bb20e7c1b500d20c9469440a3811a03ac05140a5811a0a04052419b8fe6128a0c9c073082506360e285788307163495741818f061d5a0b7c6eb077d052e3e087f081774d5c0114097a67e091a011c0971f3a008c04b8f928047008c9568097037e05bc340867506960e1c05d945b011e06340128031049a0b7c0e740bb8046)))) (q (q (ReplayFast.packedGroup 6 0x44bc2948899115200a400c92b524de404a95ac899225e140c4ac8957221f153497a4899a25e443c0f08529115201cc4cc922b083e22644ab52b3883e109430083f92431443e8978529221e255c0f08898a21f01b40148019221e4ac69379052a21f22a4039806d082e4152809c0732026107c212910ea02701cc0369015082e404a954c41f084a4862951c62d0dd949d6039806d20fa107c935512f933244ba932c4b5099d44be89788a900e601c40368019004e41f48eb926b083e4aa412c9007235d44be95892fd0c0a44bc454807300da00a400c860124ca1074214842307ee41aa937c60107f1498e277912298f30f0c63c51d980e601c4036903d226745f412e91b4a25f0344066807300e244bc2b891d2a25f0344066807100de13bc2b8913292f701cc038806d083a10a481e48a9a5460d5c45492b112f6034405f8605096201cc038806f225e13bc8e7497b92f617f428592b892f717f4302926e91534a8c1ab897b2566181445448c784ae096482648ab9ec20c52454c07100da00640138601046a22ac81f91d522fe194c324803f115246dc8ec825d01c60b0493a8078915700640138601046a17f403688ab118e096495a9078918f01b481b91ab04b64bca455c0731156231c11e880b0c924c14329926325fe4812982c07300da41fc2eb9074a5ff0064013823500e6038c93191a51152530493ad4bd05d9202e066807300de453c93383250bae49344059274a56b01c4036903f0032009c32992b4a5e7006401386530c0208d48c552c386ea0d4295cc9170476263a95ad04d04ae401c81b52098ca64822932c90d0bfa499237fc6ff07cd4ace1ac92a2a56322ec28592a98c0a22ca951c97b133248f60378073247248ac277913e93330344066857692f71b0c06880cd00e215dc8e2897b019a03442bb86c300e648d4324922b0bae48f24bdc6c301a2033429485230aee00a400c85fd0c0225744bd899907f20f9491048999132048c476529f87021dc494dc3a725271d3444452918dda155c1fa528b85320bfa941cf3b28bd4a06038806d207646cc12e917aa4f7096c12c9184a4df2434932c23b12b9498e20188b2a46301cc0369055245b096c8fa52038032009c11a47f98d521fe498050078c0208d2802c0d1017e12c2797c6e51e5d1c3e3878240a0034bc41d44ffd83ee0b2c1204ff98aae13827fac49f1047208c3fb4ff1a57210327f7c49308193fb62f68ef69fd30f4c2e94fe581ee0ed40f9858d02d905fe080819102fd1fbe22f863b0e061fba7f0c067037651927edc2c3048d044e08981449faf03a404048fb91f61dca7aac26f0f0e23ee384863a91833d5431d48a99152230410f88fa9153089411088a89fab01c4127802d01b13f4642f88290b65203e40781969f83138c27484bf07ed3eee7b083169f73199418c4fb787ca3d162ce85b28cb7196c32e8f449f6b197435c4fb383863aca731c54d1cc53e962a3855f0a7508de00e8236852f189c11082e7052d3e661c083a89f27488c82f841b2459082e348820a9f1f46c48df8617238d3e3636282fd06293e262918568935726ac03e4f858d16145c2a78dfc9f030a3485c4f7f844216f27bcc6fd0b053dde29385689ee719a47b6c733099d3da6378885f0a1a49da7b2c08d00360244016823505693d8e2da8f618e221e7a796c36d011a024417c8f2c9ebb0c0c18b4f5b811a023c2ab8131035d3d5e08d81ae9eab1c0ca32420b841617227a8c85f0f3617227a6c59d0b693d2625b84d09e8b13447a0c3171e771d1c4024f33803600b41174f2f99060ad2796c62b05653ca637787110b653c8e390861c9e3f0ad478dc01b005a08d2703ce070c393c5636786f09e0f1d1c78347198e3221a2788c30525d13c2e01d807b261e1e1270ace150d893c1e43486b89e070b5c106824e9dfb0b4477b42938d221e6c37882930635085610982150d113bee04482bb28c93bde102824e9de31f9c1b893289ddf01a40fb86149ddb03dc1de82fe9dd3022c23c87589dc707240c24edf8d461bda76dc0f70386036276bc0f71da7071406c4ecf89261042766d1f5241a070c16983b5072d3b2608281b300ce51ac9ec8637285e101412347c787521f143e3879b28ce4a0a31cc63910b93b1694686b88b7716742dd4d2b9a5614f2761c0f901d6425a75fc2830df13aee01d80989d7314dc22e4eb58e36128237ec7390df9211e02588468c7b185c31e4eb381220b6406c4eb181fe04148414eaf8c56500a755c11526353a9e31b871e9d4b0184750c5c704693a6603080369d2f0aec0fc828304dd071e0e381110289396e2458e5a9d27072416c83969d130bf43e345cd8b9a13f2742c23b23713a062cd85b49cf712d428284d09ceb1c2c4134e63896a398a738c59b27dd39b62b085b71cd7160c733c739110d398e28285b709a21ffc4414e5f8aa6138272dc3d90819392e3b188409c8f18a43764e438d260ff61b8862b0dd90fce1f9802107f938fe03083fc9c7719f43764e398abe38d62a385829c63188c6ff45438aca150a717c37b06d138ae2b0850d0b05389e1f784e89c4b0c0c1c0832e8f131c343c44e1d8a1238742684e218ffa158440e85808a7f157c29f4e1d8e66386643392769c2b1ffc2684e138d3649da707c2d9073937ce2a78df28f770bd43dd4d4d8a923532706c69f24ee) (q (ReplayFast.packedGroup 6 0x48ca979d229223f10a491350139fba109c7e3498f9fb213762128fc682c7263c88f8421083e404c0b184dd02b648ca26ed01309ba058c4c7911f08424bca97ac1fb0f7d4bce2c7815b24714a06313822506363d842de52099e923f3288fd01302c6263c039911f241210a40ad9226a41301cc0ad9228a4070b0c9f2511f89ba404c2c7911ea39f09644b451cd85ca096c8ec511f80e6056c915511da41249ca4c7c1632026263c0ad9114a23318e45db511580e601b482a905b083a41624c7d01309ba163c4c750fda85e09027f2cf071eb93d2601480190d2e1a541fc498f80da056c82e416389ba404c036898f1e92162c0b1905c9e93404c26e898f1e923f940b1851d082e01b48298415119d066e3ac819aa1eb4cac209445788ae118a7f2d013131e01b49794f49931e44548094c3d8a923d224c7c4dd2026263c20d842507c601cc7f2858b18793f9603981632571263e26e9013082a01cc4c7858b02c6147446792a9243930f60b1922a931f105428e88cf02c64882467c02900320fd226ec8cf21ea1374201898e89bb30f409d9013082a3f94467901321ea30f426e807100da43f481d9053082e416432985f7209222ec12b9203206143f661e81632025137620a8029003243f426e85f707f1444e12c9192a1fb106c20f807300e222ec0b192b92376194c9404c3da1ea233c80990fd083e10848898c3ca1fb0344066806d21fa15dc83e4c3d8836107c038925b239a194c87f8c3ca1eb404c0ae90f4a22b01cc036816320a943d6039806d21ea43f483a50f5a1ea105406880bf00e643f492b8425262943d6467813b132243d4809511380e2009c99293191175444632e8316a1fb233c87bc13b0a1e264287ac50f082a034405f84b1005200641fa84dd12f601cc036802720ea4c9488e901692f701cc03891d112f6473a80bd1a50852468a809c8cf082a01cc038806d0052006480b90fd202a43dc88a901322220fdc2e3911d21e9444680b807321ee4454039806d202a10a488b9013082a4bd287bc073202e44642c790f6a20b3bc442850f7919e405c0368073202a01c487e865321fe441280bd017119e1054889900521ed43fe12d88baa1ef106c20f911121fe4ad487b50ff80e243fc88ec2591175444e20a90170836108420f91130b1e163488e5113a23e444c97ac029003214741fa41ff83fe07f435b5019a4ee1adc42e501780da01bc807901102d213bc80c48cf882a034405f806d0af6029446792f50962405a97ac57b25e91ebe3cf87af04c14bf62ce86230b694bd620a80d1017e233c25892f48e5f1cbc43352f5814a01b497a850b20f14bd603680a525e7058c82c48cfa5ea233c0b192f2919f029497f842125fa233a4cfc2c91cad233e97f842108364bd4052813b00e2009c98e899f262e4c8c46793258b8e331a991d25b0c92498298ec071004e17dc66388cf919e4c6698c825904ba475432991b6a63345fc8d5825b0ca6462a98bc421082a034405f80710bae12c48ea52ff8a16029409d807300e2499c8e88653240a096c97f53158962499a982c79b06354bd6052841501a202fc03992f50962445297ac0a5082a106c210900522224bd4982920321ed4c1603890ff0276096497fc8cf25fb1af443387390b094bd603890ff0b8e4ac487b52f3814a105406880bf25e612c488552f382ba029420a80d1017e142c2589232a573489c959c41b24394a0612d91f2900700a400c8802a19349ec94040a5882a04ec039806d080a4acc82a8429255248a405291091fcb137429540a5a56601cc202806d20aa10a491492a9245601bc89c8071237a127420a813b019a046c01e80ff25721c7438f872526fe4fe41cd8795183a483497990c9014a3f940c78129098a14aa052c07300e246f405f801923ea48c415e80a505d94bce036807320aa00f408d80cd00de009c04c8785031e0a0413b8fe523be0a148fa52b980da01cc82a8071237a53048c892b58b8e480a959cea7080a05a42128429082a01cc92b807300e24744014801907ee171c8d292b184b222d2955c6670cba13f2723c6951c8d44be4458758a09f1a6c37a4ea78a1610140368073133305a483a495986f64c2a454c4d70a55101620b841f01a2033403684050ae241c2244c0d10052174a202c41502761014295848886f30de41b24489883a22a2202c41d09121014454c99924e9122606880cd00da15d42444405882a19a426d8405083e1a5c37688a912b20dc475388b4a083217c79bc79b06293a9e06880cf019a02fc00c802705fe08bc2bb807100da410481c8257209d256626d88a92555255e11185c891531a5c44cc3b90dd9223e11286270b79101620f84048cd300a400c85c307ed1016036899920b904ee454912f0d8604ec291841500e601b40148019080a4acc82a4405882a01b40148019083e105c958430ba552415209dd12f11324ae430286ad0a46255c25a868f0a06256436192f3111e22a4039807100de01b40318029003222cc2fe8601256a256c1fc823b0b3646f481d912d1e6e46ec20280e5027619a4020830b1d4e01ea44cc60500de44bc3618071068e0dd444c8503128a2564291895725e61f241d44015802a001413952f38a9a1ce42c1489986b244bc2918898a57314a448652b58a5225727bfc6271efd226644c815d225d49be25a93009133) (ReplayFast.packedGroup 6 0x106c904800901fe119415484f9014a107c0b1803d084201c48eb90e924e2447404283c906421c7477792b5235d11ae20a80d1017e12c4052819f083e108406880cd09f215c4939419f814a13bc15180a502c61054036866920f2105c238906f1332067c99287c708d6200c07f806d00c604fc9b78749010a00041cd897b201911ae0368e4108d60384073900d208a4132401c06d0cd241e406880cd037615e493a47c780da029433490790546058c07f8471100601c481f80cf019a0c74192839720cd067e15180a50cd2058c07f806d20f211c440180cf019a245c833883305460294334806d20f2058c07f8471100622d448b80cd017e07cc44c819f13323904038903f08d6018c9b781bb03663a9c09d902f129a26440d0892311f222ec82682570f8d2666038806d207e0af4165904d0c9641fa48bc06d019a02fc40181f3113201c481f806305920c940dc936f116b12744b54899810a021c806819d205d200e038806d207e018c1de83b3209a419c15e80e7064a06e49b78353111919a6052841501a202fc258806d0b1e13e483e440588d61bb20cfc18f08e201c4036903f01fe033c0668063004e06ac0cf8371201a40bc13c8085008603840d99047058607ec5338ec91066419a151c06d054601bc81080a509f20a8c03680a51006416488a905d0b1a1012154c66901a202fc00c84b11de24c9437642a38546038c06e80a5083e106c03681d5082a0aa48fb91f31e924312154c65305460374052841f00da075420a80bf00e6006488a92b91f42433487786510dda0aa440647018e0208a2151c0a5083e01cc03882a311324ae48e094c1256a464a44cc1630546029420d8071113246ec190910a9133058c01e82a300f2194c95a90c885471c7c151880302c6029420f806f227603fc20a839b007a0334014802500320fd44bd84c5219a04a4993818f030a459a401c41501a202fc4d3806d02c6046c1d5c06f02d90a8e052841b00e246ec20f921d0e4a1e5438e936b019e01cc03680270c92194c7c991f30bae0b0412d82ed27ca0a0413c91dc814b105406880bf00e60a8c44c88b5014a4aa44d39226814b22d40398899054601c48de84150032009c88b922701ca029438e94c11d424642052c8990546058c0378073227203fc20a88b5222e489c07280a50b1a48ac0dd847307560dd49bf813f063a3b340398071237a018c12d82bd225d0296151889900e610540b1806f227222d488b922701ca01c48de8063014a48ac0dd8473100647d480582bd064244bc38e480391320a8c0b1806f00e644e407f8415116a445c91380e5014a48ac0dd84730756033c06680bf076a07cc0c78803106604fa401c2a3113201cc20a8163007a01bc89c88b5222e489c07280ff00e246f43a492bb07361c8c09494c1098a200c8c843ab80de01cc89c8071237a018c1a3920d05920c94446936e814b2264039841500de44e445a9117244e140c03891bd0ab604ec052899113320eac1ba8325068e245a1d5c07323ea48341da894d07562cbc35e4999854601cc44c8415116a445c913855b014a01c487f91bc916b058c037889900da046c0b64899913222d4151497b817e00a400c932907ea063c81648b592f61054014801907ee171c4cc88b49e933d2405f80191346441244cc2a302c601cc44c816923992266327889898cb0f942839256913340542c9807300da116c802889918c940160b4901298cb25ec039806d08b6105406780cd00e201bc0b48c652026405c8a691d101fe0c8438e937f183a492480292a1119e45bc4198610a02f105406880bf084e12c4039806f2292163c276925892f7194c0b4841500e600a400c897b239a0fdc2e392b1202d47368e68429084e49528e6d257084a499a822c65115d940b62628128a01701cc038923123793f061bd91189c331a7c641c4fd0e6a38624ccd1cd00e6476441bc2592311170e0398019004e320c78c43b9803220da155c08903f618da151c16300da01cc82a841513324c74839932320ea141c211906b0b860ee483182a3262e40b2151c06d00e601bc81180ff00e240f460e874907363f049f382c9017e0064993900b055602841519033050241140fb87caa64f010c0c881289f8301b4039806f204603fc0c781ab0252010c80543b98772033c066839c8eab1d043aa48cf819a00940cf81848b874c94039806d1c6e116c08d80190dda233c2e18fc0a64b00a400c855307e94c8e036807302d2415298ec99900da01cc03790230b1e165483b84ed20e92666036807320aa01bc811931d13311cbe93b872f08594c7627690f78a1643da04dc28d0135442e32991f295db033c05f83b715da0bfa0b1d10b02d2058a98bc0cd004a4c6a979c7470635442e885841502c6445e2ca9004a217058c88b815d2215445e88b806d02c6107c0ae9010a22f058c039815d221143be014801909b60fd2876d0ed20aa109c90c50ed88421064829500f880647420b1c06f201e4bcc876842102c6056c877416382c613e4876d2f300e601bc88b815b21d9445e0b192f309da445a98ac6b926120c5a88bc07302b6445a979d00f00e6058c03792f3245213e489e52f380e6058c037842109da44e2807c16300e601b4807905509d6416a80ac4152009403e0ad816300e601bc036901509f2403a88ac073222a4bcc21092ff883e))) (q (ReplayFast.packedGroup 6 0x20be1f28ecd1eda20ba52fc2250446297a9c4c5491af14df612685f4a6ef0f9469b536d8e8e4db2267c51107ca133a9bac54917bd4dce31886a30de940661819018a6db197418a5369a09a50329b1c5490a9a35da9afc5490a9a371a7c6c6911f194d6e10f8ade9e833d0426a5359844629ca9a9c5610de9445628384b522294d3e2d08c02a69b0c0c35586b6a36b08ec20191b4a05b1684318902ca6973d8418d4fd78e721cd439986a51fad285628a851314293f5e25a85611fad405680a8e7aa69312d49a3d1151eb94d161129041a0821aea609cc1b0c62304a98bd31717954d061818314a67f4bcc36c43e18c460f82154c03500420aa299dc5a10c62186a99cc625162d4cde6c7862716d90f863128b6885530f841e982a8a66b15b430183f4a65f048c32d532b80122432992d32514424c9e2a78d6aa64b15342a88a248fbb0e043ee53239ec20c62975c82f10621d1c39992eb06314c7617282ae9e5f188c67d465b8cb63cba98cc257074d4c5e3188bc4a2170e0488552eb8cce134a973c6231b054b863118d90a5bb188c51352cf8d3a1ae295cc6f3074d4136241904ca56f17dc5f252b584463a0277fceff09a54ac63488dfca21f15848874f798ac23de21efc3df0ba54a269269249082e490a93aca81150e2a0c3188edea4e3188c37852318d9616743119209a56e16d2820c303208137460b4834c88d71b2423548418b064b3c93b47b38f661a6c6e8476390821d8c7a252078d161a3460651f58012258a8ecc00912c125160048944a0270e0480951d58012257a1b5c17506d53da634f8f68a39b00c4019827f01ae174a88ec0d301aa44728e5c2d903920e728bac0f5010145be08d8316a2cf0c0c18c514f85ca0eb230fc6230c3d45369c19276a2971a9c1c086f6a293074c06c51398d96168434e94dd220944de975886c9e231b3c3488f10a2670dec5db92db10d944c69708d4ca25f1ccc4175129a8be4c245db511d97aa09fa806d00d1105445e97686f69e5f49dc42f879b0ffa3cba88acf3b09a1444682086bca2171e747ae50058d924012882c85f0d7125be34d896f108143fe42f86bca1ef1bc4362885f05fa444435c50ef8f320c52864d30510bd3e9625b8fa50d3643227ebc4cf09fa105c2c04f939fae134a6dacd431f2636d2873c38123952cbe1d68b2f0d71387625a8e1ca19b008411a50c9a5ba1ae2826c48f0ca9411601380cf04fd40be1b592eb0b9118e631c9276a05b100c2ec50298ac2160a813c1231cf540961f292caa02f1ccc4338e129c3b048c34f8e1ca02b20143a38f5ca027079c35d500da8ce2eda805c68b0d1e2fca802c6f110be2eda3c1c37b0f0523b600488ec9fb7048c26a8fd79e760c6a7e8c1bf03e53ede666863119a53e4e31892e69e93515c37b4f2f89a23bfe33383169deb1b2434d8dfc923f247c35e4ef38ac219a2778c35b1f4d306636486cb18313b9e0728ff48fdf11ec3f74ee58dc23cba0e7c2c9039d020e0728082935f03dc4d749698d3e25a276dc101264d026e022809a855701a41554ecd8c463eda757c0ef1d5d3b26070809891b30b4c76d45438972150a29fc5470a7d22ee07088d88f970b143e547bd88ee1ef23dcc2c70f711ea601d87a88f471a2c3d148b580c222ea448c46f1169072e0e588908b77188c2dd4ea787021dc273dc54d1cf5268e07589a2881703cc205478581ba1e12576c08701163bd49638ef301123b9ca2d8ee529463bfc33e867515d93a860c5803326a603542e981c90045045e0e58116833f178c0cf404f809e3f5a2bec2d70af937fe2eb80149a7f021c044836a97ab00d42e947898f1223ca576c5d70bea25c2533c4911a31285e09884e693c71b2437749738a32165a4b7d4670d71237e102824c8f1318a44b7862b0c42021404488df044a25cc14a87891bfd273e11086271d0127261688252936300c400e8234901b03ac40649af877a07ca4d3c20504a12666343834c8e1f03bc0534015802a1c3a0e8c49503a215d24bdc1fb1fb525e602e8136929b15244a649698a1212d4280494d8aa2288a491c55309c5245e354869f0d4a37da47ccbd51a7e048c50b42b187ca2afa08bc117263503a607482b091770a642e38207046506562a581948cd31a6c33448b5878a117244cc5e51fdd20de899825b106d224624685749007200c44889c90446273a448c21f0442278a401c9af138208944d843fd8c560bfa190c55507f907360e6839e833f19dc337867d0d060844168824e8143016c0504105810e04140d9935882c71a742cd8fd10d710296284850d12f100260cf8009014a058c037807111221084898841b22964ad489481f7083e453c3299137057a096c19088030e392246037806d204e107481288910b1e13ac814489189d643da419c25b057a4e1a405c71d00f1200e9b5840304811f1e20b907a8dfb152425b84ce8cd34a2437a457184d60902235c6fd0b0d0aa6117856c85471a5c349852a801300240cfc169054500260b182a3014a1054038819f0842106c20f920908d60aa48ea925b264a07bc0f18009240e038c190825b057a1c749b592b5235625a40fb831d10160902004c009019e033403880250ca22bb43768eed21ce0a940c2931922ea064444842a9855211ac2c7819f014a106c21084f924bd0aa60b1846b0b1e1054052819f0842) (q (ReplayFast.packedGroup 6 0x17245f5547386f6307aa38c56119a1326601e807a97972f2c2e48c98a8df185c3f74c8986ee099c6444abd95362ac41bb8abca2d7087c8174a8ba2d6534c5455291a52240c493d917aa8d32b645f5821f28c5097e10f825ea857087c2e44dada85636b2a30d40328b3030c060839ca89f513432a5449843e2aca9decdf904ce338a5a7cb4f0cd10c3e186830e9f8301c406794489a4b34943764b4f969e3f0459fcb3f0c622d025c9cb93277a2d3c4fc8b950c622e425a7cb4f16a14ef63348b6e97272d145c48b9917264f8c367942b2779513606180c50c894c465a28b99172e2c8c5c9830522731a2c89c427584ea03ac57c5291a89e516213ac5c704e90c3e1878036a2d3121c258431fa3ca471489f9169063e48528b5c381070a2a728a0c2df049d3496988802299b745ac8f391c7242e0c7c8a046fb8dea1bec3518cdb06f6349213ad3bf04e9367e2b08d9ea2930abc32a88a704fd09d61b8862904ea0abc027869507af115c1eb511981ca473a13ac05b06e218a434a827501ae0354948827ea08b0dec977945706d109d6822809d00b60234a308557026209d4271851d00b6027414e944d0c524c5a4fcc66922320dec4fc4275a50a09d48a45461853a016ca26809d06e218a434a83f5006a09fc16c8023209e4c5e2588654978f4c5c5e34fb79f6e333a4fcc9f91965337e66f863119b5517665392531899513e12e8257207551361b88629289e18a434a82db02e609fc06a848f252300d47078023252126564ca855d13114fd625c8565260106be0d781d326353bce709877910be1e6c779837b0b922ef2779c6691de6157c6564edfa8c251749fa4de5980e2ff42af944c9ba71bec76f8dd30abe3792a31cbeb196e367418291109e9333042e48bf497630dec5d84db98d0e0d2268ec37b1e920da2675cceb19e2342c2888d1c99d736e428a851319d551866b38dbd0a2237b2a2ec5150a2635626cfc5651b3d51668d9927b2091343e2b08d0e991f0c441ea4c33991e0e1461954558ece220aa29c37b1255077e0ef9148a26f17241bd9136a8a33d445db52eda5da452aa27c64b055d51365f5900d17d1512e2af8d7e9a1f33ac6878d1b0aca100c915544980de03341ce8346a73b1ae45db939ca88f0dec3d1504f8aaa1bb2806d00d209d3bce6bb8ef31b0100a600c802900da01cc1fd8454a887143c67343138626134a947c225251d51060ac84548c37167430d52c38d4a4b0aa1fc2cd0fdd50f6169839ea8771b243658dbaa873220c8a550d9a1b24682a1bd2930ded50d61f28d38a8630f9469753cf8a9a35b27b4c68b1ed1497692e85b4a587201c94384b90aca13fc977813925854d7e1f193ce8c731a6c31c4f4d8c463d323b7c3030d4e1dba946c6270c462e523b1c7630c394066350901888bb11ec22e4f4da4ee4a347a652cb900e217293cd2cb0f311d0e418874324f136b69af8dac9a571a9425c85651a564bbaa16c09329d54d661129358a85715342a38da6a85339ac9775359a6b22c8aa13cea725db4bb49a054258262148c2714b4f8c622d3a30ec59d0c39508e11193411ec23d32a10c225283f22ac7a6541d8d9a1b2c6e54f238dde1674791541b8476176a99bc303044a3d8c18a523187ca2f321f0c3e1266d44be34692308b7b44bc2de541981aa12c29e4c68b1de925be9e4896ea5974b7c29e4e218a223884965541780b606ba261c031006a130aa09c2e7253d50262a68bdca80b03142bb54018de2220437a53fd891a174a9b1c5051b11382634f8e089edb4d8c7b653fb8c4a2c9a99ccd710c4a2d8a702d33917cd37f636686cb1b850ca636583288cbb38143a383150cc219746fe53f79b0e18945b34b498abe2d227dacfb5062925560048954a7eb36b428b8d44a7e70c0c350832c9b7336e468253f185ce0e9a6dcc51719cd355e6ab8ded1bd23794201863124d936d62958dab1b7a36d46dc4d3d9a7a141428693f09a7b34f428493f29a7b36ac2878d3ca7e7141c6ab53f18a16350a9f7c5610aba2ffa48fc68b123d4fb62a38bdea7d7023c04681aea5d31a4497453e98d9a1b2c6eb4e0590d238129f2c54718a14f8e6cd862516e13d5e2ab8f56a7c336643128b6ea7bb155c098852109d145be259866722dd4f6e314884aa7af087c18a53cf896613829e5c565209d4f265db900510ba4a1c296c52d26e54a6e8a5838125354f1e2b0850d0cd145be8b784e69eaf148c9dc43298d921b346ec42958d221b1437782fd06520c6414a80951ead4f1610f9340a7871f141d653b5a76a0662887c505221d4f06146831aa77f0f4c23453bd8d3a4e9a947cbb724d34a3c42f86651e6d497632e88aaa0f74974934841b20f5432686486bca777151c6be53b9826213a29dac6910ebe1cec17e86d90cc20c5a29dc4b90a754ece1c085b694d308941118a689f730bf47dc53b181da19529d7c225044629c29d6c557142d4eae67c854719ed24863458920a74f1a2c6fe53a5a51a49da4b7c96f26754e865c4821f15f94e7e34d939d8d3a365a5acc50f16b14e6e10f8af4a73328b42a78d88a72f360c2a78a26a72b33e42a78a08a7272f842a789dca723018402e84e6855318a41544f6d9eda35a29c7c6231ad9380e314940d08d2120c2478e0305514e36112935aa71718ac7015307a60e1ae2762c6231d8a3d127b6c5471ad5) (ReplayFast.packedGroup 6 0x18a415a82b70ada0bd42d4827e96a7155413a8371013a18a45a98c091dbe333401a8b95042e08bc87f4ccd86e218a41fa822d19b60ada604c27506e202743148c09006a171c5ca4c0996a609d41b8809d0c520fd411682b705ca4e0c5db4b5383c215542a28ceb1a06384c42f88670ffa1ce45a94b95856a0adc17a827e96a70f8c81492651a0909d62fb8274969f0dec88b85c896872edc3ecc37b03cd1f0e284944284eb078c13a4463a6ea2f7213ac27508c636742868de70f861e3e34e8f0688c7078423181e104ea2edc434874d0f1e0ea42e087d916a521460df931a8fb34bdc428446388c62d0a2b3c42f0ace0e3a1d2c305074909d60f1827488c734045f48cb506f62b5c10f84628f87334c6928c0884eb09d4a348b7084eb17dc13a42958c4a32ca13ac1e104ea2d0c68087c3052a374a13ac1e1172a1f6413a48518d162ab45558aa50c4a25ba3ecce1310d21d3442e928710be1e6c4fc885106f61f649f885c924e92146345885127ee333c661896f199921462af8caa84eb2d3c13a837b0ef221442af8b66972b1a2c9d58b471dea189467f47c3996a0dec5ca87c3250e16da5cad3f115ad2e46379918c90db09944364b5386f62cd25a1cb4316a62c845388b91172a0dec35185a10c621bdc440888311121e6c3b6874d0b924c642ed4dd399a2301c89b8de89b8b0dec9f84a178c52285a6dacb930ca9343e68792429b5b476c7c091829aaf482c91086f324452cfe0498b3e967718a432a47d98d7a21a43a6885d250e1de498593f10fb23edc2af8aa4874b0dec1b3427584ea2cea0d6c42f004606b41d24d298a9a161a692d3a10b91343e92f86f324c1336e17293830d790aa615485d29727035c5c94c898182506260bd195219e0a348fc4c05a3e2431c146918c928b47d44a291d900121e8c1c0890c9797034c9a84b93818a0bfa2b3d3330ace0a142094b81808e3b225bfc0c301ae4c5a5a5c0311a512d26874907d24be22ec9394b3f87a600da577c6fb05c2503a50bc01f006a4cd23dcc2f9056d0dbe23c8aee863f0b6413f4295970e2bec10f8c0684eb2cfc59c855f201906b699990f48357185c137409d813a013c0d681aa845f1e6ca3b8cb683570dbc31486950dda075470183b30045068e341856c813b078c04e8275035608bc0d18687275908be2ab86290d2a38ec2b641a3813a155c13a808d00b208bc11582950346139c2609285019a4c6a14ac275013a08bc153822b00b206ac2fb808d0c521a5414a83991696155c098816909ce3f0494242958aae0a54a3680590aae023418f91d907ad0c7e2ab808d273a21a43a6831f23ea0f5e9428a16863f155c09884e7097e4a140388b7e852b4da4692422f833a1a5413a809d00b218a42fb81ab28c20ca410b855707ae08bc6f68c1b0aea338c6fc8b991bb60c143128547052908be1eb8059045e0814a36818f0ade2e4c0b48b4502a20c7a1ebc059045e155c01a8b49040a51b45c08059045e081401a946d042e155c027840f273a217c434879b280e1d345e583d7172604c40b484e7096619e4988834925ee1ee45584b938aae138433f86ec97032edc434874d16ff063c2b7840f169605a40a88cdb063e1bcc1d48d0e9697155c9dc4b498c96349482685d2968b15942b08dc4956f18c44ae486fa0b647e412d91c2813b078c04e4851970218c45bf47e78d22402a3eccbb710d21d341d3885d250e4fc4141913324e91ee664491df2086477420d945c8ed70b7412746fb85c219122fdc491081915d69de8b9885431a9c712409d8542016404e85f70c521f9ca0180ed289d0a8604e85f70bf60a846758bbd28fe15d4a248b928aeb2adc10f8b4916950a862fb809d0fb217ec150862904ea17dc04e856d0bf606b433e86950aea19540d588508aeb3db437d42a185ca03b432582ff05a634f406b840d01a615d4295876b1aae512c150476b976e27e4434874d2572305c92846fb8c5e34f4194876b27c23794348886f250e1bec6e9837b28e11dae4fc8c170ef117ee04e8edf1b5a0ca49f1891f1b3917061bd83a888c74fc474485c887af217c434879b0e9a0e9c1eb85c915620b9c5a243d7950e0b9c59142a1996a0dec927409d84ea17dc02786290d2a0a041b887d9013a1554827867d0ada11a415082a71a4a118c01184130caa10bc24b83990bf60aec4c38617063a0f3422d81fb0f721dac137409d980a17043ec8c0508d216a41b8804f0c521a5404e83d7055d027604e8371053a09fc16d9148980b34f431482750ada1f642fb8695081e085c234837128c62fa40d68d251b6a12d48888c04a69f1af49f788688fb3078c69e87d88fa34d043e88e248fb318a42d382750ada085c2fb87d9269e518e35e946310d251fc9f7c74d13f2305c1d4534f97d244461828cb4982f0dec2b08cac980b14aca31947f180a2fa418a8799250e52043178cdf1aae304e1bd85b6980b0ca434586bd2222304c34d885d27de1adc9a78c04982727e4a314bb1a7de2f823ecd46328fe2ec43ec8cdf06f60ea43e2879b0b92304a3eccbb713f221a437987d89827304c60b4bb1a90251e45d854819bca32d42e4837b0f324a1c6e9547f977a34045db947d90be1e6c2e48c8c97631e8c8888bb0a8f70dec65a54798f4619a4888837b0abe2eba55bcab70abe2ad213ac5f704e944de1339136a8ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x88c5ba53198d2a1a5c6d48add04462fba98bc06106be08d281ac62720694c4699e85b2a5af109c2148fca97a30af41204ba99752276c0ba8bd0a5ab03946674dab9492048c6d547e580aa1f92962c6950d2e1f9295cc123137d4a4e1f98e32a51f13bc2768fdea4eb088ca28491d8d56506a12fc91d04bd0e9e1bb9253074e099498e4a998d2e0dc454c513384424bf281ac2251c41408e81a84212345213600f884ca017088c7104ab7892a2ada38cc3850d421b7c38c8bb68dbf08ec80546db80ca408a0d6c6df0db60abc0d6502380ce01ac8115129a252097489952738d36189c94752698d3e157496952618a3a13a292fc6e70dd60aca59ecb3d1622088c52e4ecd9d9a14549d2525d80be13826dcd265096a4b5a1b2c38506120d9206fc28d01be4b12693c55709cd325633c8db89877349c64a8385187537fe23f8dfea4a30b6c13f4e258d5608ec712523d890a1042903d2931f31477e34785510de1477642c91d580420202538cb03150a08945384c0d843e08846064b2ba3aa2e7c10f8b2aa3ab088c1108b0ea25300fc8945151807e01ea8a4c253049e0cfc1084cc78412331a89bc20d050d44cea5e82eaa253097403c4ea19d420e2a643c431190d43fe01d807aa09f0074827436786120d9a852c089010e4292827c03307ed323e01a8033191d223e991888ea0531c1439849f393e626fc11d8a46a033083416b824ca02f122c1ec81929f5b067c77e856c9f030f4c9fe4f779b7614746f5433180ce01a419842718c5609c27a2cdb30a3a3782791c2df04a538d608d91289c43388432c925c9c4349a435c4b1f8246154432d49ad8aba38d24cac6912031262623784a092a3154c2558972924b046c491491b896a142480b84d08deb1a7431886f4910b1c5c44249098e8e1722481c59d0e221c8471085b491a71a3479147d18d4e1f4244fc1c326a902b603280ac911b17b441c479781ce0bb425087070f2d215604882d701b1177e11d85de89eb470c192921283ff517c79d8e7a8277038c03e409784b22c7a031c96b10aa04ec03189030ac223b434f85211dea23d2031c855027605a4281896b0d7a2174943885f0ffa002406880cd0aee018c04b898903fd025e281806312d61af442f87fd001203440668577012e07fe44f8962812f1af442e9287001201cc038806f0ac216dc91591c506ea3e041a3891b0bfe2432031c96b0d7a217434f868b01a203342bb807300e201bc0318fc111a63d14446892512123eb43348639227e48ac8e290ff059a11fc1c184f51f0207fc04b48d392d61af442e928710be1e6c34f807100da26244a89341042e4534172929111a5262603885611eee16da42ad13301a203342bb896b00e601c403789890d9204ec345869b132a384c42e92870ac216dc93591d722a243c482782c909ea3e0407f81b9027e07fc42a4995a05204ee4b589890ac204ea4c4c00912c626b44b5850d0d7a219c39c89950b06151c4c449ad8c0a26b27bbcf77238944ce4ca80d1019a15dc0ad923c827704ec4ba5117a5261702888c769103e160a87fc8690e9a219c39c858521eb039c1d6423d847a176a45cd2911171382e2ab8e0aa09f01c403791d7064a4542814c50d12d525fe0918f5c913f14844b5897f1cf6048c0f0889ea0170c241964fb7896a13f27c0c5d70cd13dde0378325227d26564b5856113293d6e277917e9e8b15844924ef58a9a144c4204ef3a29651549664edf80e601c48de84f923893b2636783050d6d3a263cd86cf060a1adc378854522dd39d681d85d720a938ee73a85dc963f00fc7778b1e9c4b0c241bb832c9c43187410b8265055d26463fe926492fb02944be8505132137962f8914086df156c1b7461b8c46186a6e9c55728491876311861c9a4b15449934ced8c463d1204dc0df013533ae348920699b71ac41ab8f768f9b0b343e64cd380ce4dba4a1c46f1285333e212804100f5333603c800504810a4e66682918da20a4414993c2999b1bc436287c505fa4f041d6453d897205d429e4c098246517a0cac19525aa517a5a9c51d12452d260f386b8956f0b5476b4a178a9e160a4a2c54d1c4116fe91c84f9245111a69f68be087af33b43188cee84eb12dc269422f890612c204ec5f7013a078413a8371045e11a44a28c09045608b42ab8f5b0b7e3f041eb49458aae04c40b484e88b7f07842df8275013a0dc42348c09045608bc7ad822d0aae0f5a234c27506e208bc04e855707da18a434a85c7056e1bb4616846908ad16fe4a291f4880b190c13f422f8bee09d41b8809d0c5208bc15982b7040e078c55b422f84ea0dc404e85bf045e30240f1853104ea0dc43148404845f15541178a171b3a14c42df809d031e194c2958d3d0ade2d145a44a178b7e09d41b8809d181116fe2e3862904ea02741b885bf142e2e52202c6950a5634f4202422f83c608ba3d8d40d004508be04e827506e208bc3d8822b0c521a542958d3d156e0acc2988404956f4dc466747b1981218a415a80910d2a16fc50b87b10dd927e62d48a16928b00244a28ab723a908be2aa809d04ea0dc45a98c09042e27e476f822f10be4e7c93b49f984ea02741b88b531812085c0f08555199a34f470988690e9a15541b88c090456085c31489f9199e0b9495c8ef2999f0acc13f80c301ae0b6c98b4ccd99d62ef4a3e8e129813) (q (ReplayFast.packedGroup 6 0x46426e84a7054e0a7434a86970912027c32588150ce23c5a244c11900e6137425382a7053a3c14044808d00ca02d434b82f502823a3c01e8489003e016c78b867109262adc6f28d491e4e3c0403d81b108e60b0c9c246719e0a3cac96384751e3a0f14563448985f64ca208cc64b0231050602b8136823313741538f19083e129c14e8f0505f60bd424481411e3a0f2408c42ab8efa128208cc6950d2e0fcc08c8ce10bfe06740d4824f1dc23a3c780803d020201ec155871e8283016c34a869702811226153829d1e0a3cac16384dd1e32107c23884a70112023417a8f1700820f0c5638f1d091219c42468ed6958f262430b877d8fea118422f46719e4e19c444f8f128ce301940de8ba289bb0a9c1729332894f0a9c17280e52665102e1f98f1687f31054140829928323f2c7af8fd3083e0b1c7e3940d0bda4b1c3948f3d1f921df40fd81aa86bf0a6477286950d2e090e03083fa839f017c09b414187a60fea096d2c71fce0f14a3741198d2a1a5c00f835e821b1a5437282fb0c561eec195808d1e3d02d6086815b0169043605a840b05f20bec34a89b11e1a00fc086802500561eec236812d02ba07cc7d3810f8af612a449c8fa0821b035405a810d021e3bac34a89b11e1a102c012802b00620bd446c81119d8219ac339834b1f22093479a825903ee073a05ac1411bbe054434a89b10816377c012802b0f76129c70d846d0066007405a8f211d1e00f475a846d0d2a1a4c34b83f91e2e10941218cce816b19cc338811905f203f434a840b1bbe0bd4012802b0f76129c70d81110066007401886971c923bc41fc80b484871c9c38394cf0a5502d623686950d260b9432586071d6e02d438e91512982333c20f8f3d0bda3f1a05ac6930d2a181c2e5846d26fe1d4c3ab8243183a02d424584910bda3d0c7a78f3d112210942b28d3a816b172c337866b26fa0c7409f80b5037606e431f8639158e107c26e4ac78d2a1a4c6ae8ac704462f6260ec5cb1fa63d4c63c85ed1fc5090e9b5937f04b230741218ffd24060c747e18e931ee13ade2e58edd1d8e3af466785ed0e3a3adc9b582591ff93bc6205803f08da3ad620a8ea99d6a01ea724c40b007e03f46ef82f5004a00ac3dd84a71c3600cc00e80311da2392438e8ea9087e3f6427c8ff7091a17fc7f3824f01160f247778f469d5311b403286950d261a5c1fc8fcb0c96181c7fd85cb18f23f6424584910bda3f9c7fb8f4703760b2c7744e49881600cc00e86950d261a5c8a894c1082a3d1c1fc86070bda3f2c20d8fd89c3703940b48fa0894f1a4c34b84a7095214aa6efc111081601d434a89b101fa0be4792803f0fb60c740a1816d1daa374409f92bb0e46377c03d80e50ca63fca6efc40b0066007434a8697082a0fe43298fcd084a3fca6e8c31d016a02ac0dc91cf1f7a0cdc7a547db8d263bc2088c40b004a00ac17d82f505f204443ed80d9028319cc3388141037e04623edc6930d2e129c2548d3c8223140c34a89b1004a00ac37182810fb615ec2cb8ed7092212342368111029e301c7478ea9007e24e2603c03d12723f642778ed09273039449c41118a0601d434a89b101fa00c40b68143022209347758fa11e1a3e5c7cd8f35010e039421483c9012d1f6e34986971a7a105434a89b10ce619c43ed8119029e2e0c78647db9fa2063c0ce87a917063972205c01d05f61f6c040840b08a605940a68bfa97071a4c34b8b83180e14142868bf2980f2e0c3498c0726312e0e34a869317064c642848ddf04462bea5c1c6950d261a5c282850d17052fee7d38ec109de3e5a3efc49303251f6e3ed86531c791f6e34b8695046e374417c82fb05ea0a047198499286e050c70b8025005600c433586730c96392423a87db0bfe093c1a8834d11b205a422a8e41092213b472247db893250dc0a18e17063a1a5434986070b96510c71b83c308121f6c3ef93f925762fec30884f91c22386c2778e45033a3f442c68e40a887050c012802b0dc619ac33986930d2e17b41a8834d11b205a42488e410b2e34f26e8c2f9003a50dc0a180330d2a19ac33986930d2e10541fc86071c66105c2118e371c8217b46e854378d260d6c7164c078a12301a9e6d3cd094150967818efd0569508e1f98fca9dcb00d40108ee4a8370fcc73752c580b64b12a0cc6950d2e0fcaa06c7851cdd18f6163863ca8070e04a394d0d98ce33041bb8d0ca7df29dc52f8ab8a7db0d5c1a353c381e64f0602a8080a77b007c01a83f8a777158427e52db896a142426852538d764b6c92945198aa614647135207a40e3a9a9dcc2c519a54eae06e8f0aa74b1e6c9a047af8f5e0c62188c03500660c429d0c62b10954e763119422a7371a7c9c6d3a519d94e0e36b900a946b153c2a68a34a6eb4eec6c3536f856a03b4994536986f650dc2e04307860e047418b53558a9e1bc2993c695264d4c3e98787849367048c4d95351883e3f7275ecebd1d963b1c0728c789f6b519c7da4f379e6e19942dc533d81c601ea7c1c0e501c63e0a99ad4bd05e13af676886531d7907f60fb81fd06294cce79086531e11090e0fb82590485300634986971a791bfe37f871e970736c41118ae496371a847839340926b039449a4a7d94fa30041108b1a94d329a49cd8b82a64f0a9c11853238cca0c5298ed3230d2a1a5c98e8a64a6471a5434b938ca63b) (ReplayFast.packedGroup 6 0x1f241458a5d229e0ab272bc8230362034c8048e971dee3c0c12990851cc2422418e825d192a427404482c72116420432990971cae03940df8eb119a53a5e74b8e998382420274bc5ed1d2e071484d4e9789f2424a74ac0d3050d3986842825d1cc13a4632990969d1f021c669480ba032022484447bf8f7e1d64002880a9d1703dc8454e8389de05a484c4e7f85a23bf41298c95210939ce21e91d5252d3986325908a9cbb0ab4141825d14c1396615d828305d9395e2378471212a405c84947e985760a0c3f491289cab13e43ed4e49837642040a681b7836e402270dc43b212d379684693672109377e329908a9ba3107c21090970b164262162c089058a4f62685c47119af11bc23a9093212a42742f29016992b0964846833d210d324e1ea8e98987706e461cd08d067a420261bd3d30fee2622424c64b2139137615c82bb057a0b048449087226e42720dbc63d00d6422c073825d007e01f438e936b1092421c15e81f70f9608fc84e831d092a123c84d90951dd206ec0db84dd2101212631e908b01ce097401f807d0e4e1c1c39287950e3a4d7442485cb183a427424a909b09f2309e275908102a2426260ed08b04ba039c1608f0305da0a0c844484988da039ca199095091e4274007c00f09491fce0788ec3201218f412e803f0e111f6e0a290808f234af406280808eaf0ef484645638ac613bc3ed470981ca01f231ec41f083a1f6c804426d850609b22b1c14d21010e0e4d59087040a039c3ab87f310924f4c381847f00d6107c252800f0b963c0c77b908905ba3bec84781b92102094419e908c801f107c3c59433001e42542b181cd21350bbe30b82bb01123a5c141878727ce1c243c8946b0c7a0e0c1774c07858e3d520a9c2cf05fe1a1c14c945b210e4214341867907be0354247848b091a427484985f52136175c1ce908f0de60fec5838c9506a209640a9900897930cdc8464437886e4f025d1c08925e928467499082935f095c12d9085201226ac297909693571f2c44fd0091047059484647dba13205ac84647cb81ce0b2c12d873f883e37fa13bc2bd00d21efc99681f503f60a0413b90888ce3000400689aa8687395c84041cd891a024c03881b101ce11c4338840927a61fdc252857b0396420c0da81b3211e420416e834301b207ac0e6467187824ff231bd0810ba3053c846400f801e0b04073847100d63efa2e1cf03211113760e39082894f10d444c44a1894241bc20f925a8943105c20d90788913189c5b843fb987633741bb8c8487f33204690837719ad0e361c68c39070a324a1c6c38106f6309a153cc3b07020dec61441a98b3617720becd0b1422048c5e4410d81ca208c4c440b5816a05f40d48169029e390470b84ef09da38dc7228073021906a605a8e2d02fb0be40be81a902ce1f6a0d4c2f90d2605f41ad814d1d8201b427784ed1f2e3eac086c1c5021905f60b2817d0303059c7d3417d80da053433586731d820d2c27784ed03863e5c7d5810d89220432096c471094104662498c36821f03fc66940b585f21a4c087835b063a04b414e808d023202d4371866b0ce60bec17a828102b605a40a7817d0af6076c0f18181113e0d44a81846d0952165c2488c071daa37447de8ff301fe03947b580892771060674a8e870302062c745418183f20c7430887490e9e4f9c13587cb030105f6087816902b604640be8b831d59060674f83370ba23a420bec10f0d260be40a7816906b60c74096829d023200fc03282fb05022e0c7b58ed5011207e407f8dd1027e1d249f3863702fa26bc7e881c31df21f2c7de417d87821a5434b809f07f63f341e183c51fba4b1c7f54111a6a23fca087c697016a04b40a0829d02320bd417c82811eb207e474d810f031e06740e98eeb02020e747c887cb030205f2087c12d011a046401f82fb05ea0be40888151071a07047d3846d021e07ca088c697016a04b40a0829d1eb2023408c807505f60bd417c816d035216540f98fd103863bac088801f265106a6760807502da07e4044806505023e8470d81a903e63f440d881c503863bac7d58f9108e60b14a0887ca835301942c68fab08e606a438e82a683533eac0dd80890eb213e416282c3058e3b7c7cb8f911f62124c46c414183520502153c6950d2e4544667841507e63e52096c119007e02d417c812d054e039403d871d26fe0fe473481691cfa2e0c0f1869306b60c740a7818b1caa184472c43f9854e039409684dc854f1224096c1190d2a1a4c34b84150ca6192c30385cb054e39e47fd812d1e8e17b41afcfd90836508a096c0dd02590a9e3498695082a181c325811901ca1094214841f054e0d7c34986950c0e1a5ca6083f90bda0fcc7e343f99e6a05a47a5435f85024c3a153c5cb1d0639cc2f68e61025b0964a60873f1ff9046634a869302320a9c096849906be1054212864b07f2181a1afc12d01ca046415386951e360bd4253835f1cde333c3938707094211b423984711cfe170c76b435f82320d7c15344a7825a0a040728f0a825b04b425344dd85023c2a096c2a70532046434a8693082a181c329864b0b960fe47b38ffb08360b1c0968fd8894f0464244c4890ca639e2244c28127550a9e08c82811cba03741538f0a881715fc49c42a78d2a1a5c1728415266610942054119854e137408c8489082a10949628f168913))) (q (ReplayFast.packedGroup 6 0x31c44f8177059e0cac17f84910532426c8428259007e06ac84c93870376054484041ab885215fc7fa4177913e192c84e80ab210e175c84985cb022e396c84a8823201242240a593212121052e23d814a822f02ac843864b213a0b2c21d8435212e424408b80c700e60cac84485cb202e425c23a889f1046402484a814b878a185c22f87510fd9045e248848b213642540458105886a424441190090fc61df2055ce910b963c0c84480c70c964274163808905a23f5405590931046402477e9085007e093c0fa846d00ca00ac44f841f0e7a426c2468651212a0f2430b810517260a04a1281ab06e21e043c393e7030a19340a5946b210605dc3de41059046402477e9085007e0b4412781f5139201947298e4f05f2118464a9081211a04148a48117210511865628a8314de180c9bc40ab85a2077c05542118422093a220cc391ca903d607a8e72859303d48ee41b788e2105c40d406ba126421c03581b7210901ae15e806b113e11b4062802b018e26ac84e848f092a425484d808b0c7a26d4a32875904d61c7472a84eb063a42644168b61201106de1728563036d0836172909d092a426c035889f08da0814106908521120aec72482c883bf11840ef43c189220f040c943d9913e0b7416b82df211e422484e81b90112335a1e0c441213210a444f803507820f6484a846f1e0645048448ac72139110621f8874872f272407d9097066f423418e833d066e0cfc19a90810b86423a1aec25b06c24ffc03f4343a10206e41a142f3a1320b041b08421050e421c4d78dfe850f42644d3833d09de420213bc3d1094d00b6015802d003600bc049909508ee424c2f2843b1fe106c619a908c805700ac84985d121023a0c846413b811203f6a2d9088815f172c12740ab890a425a015c1b1201203f42e580af063a174484082870066009401582f3210e0c94847908d027602ac0dd81b32136420c24883b31d262364844908b03f6096c120936b0e3a393209dc5d1210202bc1799087211a0c9484781b1201204ec07e85cb063a0a1c063835d04ee422c1d8839684ef0a1c1b0813b01fa172c0d8900904b62e8c84485d1210202bc192908f063a09dc220808707462842220c36104ee0bc400690fd0f250d7616982d9211642241b0825b17450bce2f680fc8363110c019801d0f2104ee07e813b212e11d42f2909c827700cc236885a81fb00cc0c98485212e227c2e8908100ce11b4248909b03760a1c245909501161d6438e803309da103c84c8433088242446679008815f02bc248909b0ba2420423681bb090a425c44f80fd050e122c84a808b19a502be01992bd0ee64aec3918823201202bc843813b211610ec84b8361199e2234848413b8062031c17982d106b902be41190090ee64aec391874f04d61054143813b0362422c05782f2836310ec21a81b1212d20b6416807c8277096c09d882d800a08fa3b9c4150ba24204416908f1cae02ac05b81bb05e6426c845882320123944843825b1c360a1c01980c70326172c12287730e0e12942bd85769ca30b747284e578ba2420407e813e905b174484080fd037204fa179c5d12102019c143803305e60b4416982cf210e423c84481b9011220b49ec889f10b6425a179c0250056031c1794e518056009406380d90ba242040188e531c9e06ec0d9909b2106061c08a828b049d0d761ae909d0be2093a416d42f105a25ea726c07f082a4af22f9d0950b96405a2f7c48d21290a2e2f785f30d110a1e72682b9006209347268287213a0b3414542879c9a0ae401882869c9b421c1619089057200c413f47e3837618da3bec06508e6227c9ec8751a7fe333a230c0350326405c3ef840f08da124484a909d21361184843820d2112185c21f8443086a426480490910afe0f143be87c088c3124484d846d082a10fc221843521324024848857f078a01043e08ee70fea0964230908508be081c30b908886bb11d423f847b212e424c84a809306b9170e0dc8067113e1d441ea871d27fe4d749bf813f0016004c66b909d0232424c238878b058a172c2e143d5913e394c7278ccf21220f5403d8415083e424c2f6840e8ea306e4033889f0002001c001803f027e42143a893a31dfa1f8c2e5878b212617c484e8cd788ea0b349ec4c27a11e06e40a790808277096c09d4aa780820f0c23f84190b9610243f187270ca64cf4845473d8e7a26d60dd8c268e7b107c44f847f00d60b1c04487590e3a2a9c39e85d7210e3bf4842803f00fa39fc27c90808e7b0224163847f00d6227c39e87e30eb21c7420f89b4954f01ac44f873d0fc61d6438e841f0b9626d6a71878a8f9b105c9ea41ab9e06093c84481f5058e06aa164c08905064cb20d8cccf2121031e3e69097018e26d466b40c78f9a425c44f80c7210e06c40e081bf03860b24840489f81ca227a4dac9b51d310b2684790831d620b241928e8e936b071427c909a8f9b227c3e681c3211d1f3674c80c7210e1f3412d8dde8f9b031c84381b1133e038c6ef473b8e3a01fa308c43924790d86071889e818f0704063428b9792423a0efc5ed049d031e84081c3211e071484d81bf2106034c063824f049a3a542e5831d213a18443a787030f99031e0e1908f037e420c72b80d501a603340638e4d1ca20814106908521120d840ed81df03b22a9c4da8a9d0a9e066439d872b0db2) (q (ReplayFast.packedGroup 6 0x1c84382bd1046402412d8361018e1f2c035841f08e24274007908901220b6c06c806f21020054445802e802b06e401c908e801f001c8438823201202ac12d82bd08e20d8420f80150b961f2c84e83ff00d6003c37d908e80730b8401580c71ca6393c0d99083011e036432388cf0dda06840c2402f80ca00ba007c007210e022423888232012107c05582bd04b60d84032800f005f1d6439d400f837218da003c0ab06c2208c8048065005e0ae416f82d705ba4274844908f0112020c84b8475001e424c20f807d210a08141c180070b9618fc31d86f30c2e426c84a8ea5039a1f348484007904640240558361005e0b7c16b90890106425c0079093083e01f484282e5000e423414386c31676181a007c0070106425c01782d721120b7c84e80d701560d844119009111a17b48488e5b02964252003c02f05be42740558083212e0b5c844808905ba423c15c80c906c2208c804841500fa42140a98007020a424a003c41508ea0d844119009000e172c4d380b7040a01c44119009005600e4020803721220fac11a4007801e001a0a9c0ab005e0ae416b90890106425c04481052126054c0ab4105904640242f681050782426a0abd09110464024055908d06c200bc16b9089082a01f48428083212e035c1ff83c308aa055c4d3833d210213e40c1909a82af208c80480650b961e2c0ab93d307b24202041c02f05ae422416f909d01560d8441190090106105403e9085211a10ec2278447212642648488aa705e5045e21d909280fb00fc12e807d0e4a1e5472c4083810615cc84940838106045c2329094822f00bc16b908905be4274041847f05ba423c055836110464024032811705de42120a9c823201209748428117840a3a92041c8232012424420d8083005e0b5c84480ab05ca045c4d38e5d2109045e41190092122106c0208083005e0b7c84e847f05ae422404482dd211e0ae4055811704ba4214846816905e5045e1b08823201202de61d80ac810700bc16f909d08fe0b5c844808905ba423c15c80ab06c2208c80485cb049202dc84a8465212201041e1841b010609ca05bd09d2112022417288232012185c1e48083158a106c8488ea5210a0ab41418a6e8107172c23f836110464024032825d210a4234752909108362a9c204909927a6055c9ec81b9210100be03880ab06c2208c8048065018e394c7278083212e4e0484a808b005e424c05b8477079209743249085211a427477b936711be0cf419a833f0582172c2f1908f21021a240dc93d927a6102427c84150842106c84d90992122374436188a8805f020c84b8071018e121406c802f0bda206205bc083212e01c406380b72136121c42a80d9211219240fa40b78056031c27c8440810702ac4119009018e02dc849847102a6172c2f3909d0582003c003825d210a42341c1936711be0cf431f908f21021bcc0dc909b01064254246942c800f0d844119009022e00e40038041007e1e2c84890850fc2171c102879509f608ca007c4711046402420f83610e3a1c9c9ae8707001d054e05b909301560b944119009018e3bdc842803f04ba045c3928795183a093c1068fd48157422c0a98ddf212e02ac84382d1016f17b40ef40ab9bbe425c845815300e6031c14c80ab08ea11bc84e909505aa024c06c40aba116212484580ab03ba42241618ddf212e227c411900900ca02dc04493d9285e25ec18e829902a601cc01580c704d6425404980d905a606c4847426ba11602ac0ee90890586377c84b889f10464024032826b016f0a640ee908903f64234845815300e602ac06380b7184e0b4c1d880d90c960bfc049909d0502425430b8c068533077484482c3104640248468ddf212e227c84581530156019423684910916124c84d9095213a09ac0a781bb210109ae30b808911810776411900903ba423412c908521160ef40bb41dd9bbe425c44f908b02a601cc05580c7211a0a6419581dd08da12442458493210a426c84a909d01163ff4165826b076d0a668468ddf212e227c845815300e602ac063908901120b0c901942f04d60bdc14c80d908da124484d83b7829e3f848404299a112024c465829921290bde8448089113e208c804806505aa0b4c84e908f184e335a14cc5e503eb427430b88cc83bb377c84b908b02a601cc4119009018e0cac45a848b21224254020810c82a7194c84980ab1046402484b889f083e11c40a9909503ba50ca0d8c3250fb5054e0a980c70126540c84390972126208c804864b213a0b2c2538259210a06c417c83b905ed06c6325909d212e208c80482cb094e0964842817721121cf484d8471113e02ac7c08c79212105de167928a82a7424c05588232012394c72781770dce1bac1db84610c96194c84e909703ea421c0cf942508be17ac14c9095091a426c39e908902a606c434442999046402420f889f186e50ca0fac28108da208c80482cb094e0964842829921121cf40fd81f4894f208c804889f0e7d118617c83b688bf406443082b4876f1d5c5c94177a126394c72783b7172619440bb43b78ca20a04055846d104640247298e4f0c96194c84e90970dda0a6c1529089210a07e439e81f5980e426c30b85ee82ef0edc8464117883e1c22086c425021902ae74887570c96427405590870bae424c2e581171cb6425423d808b00e60b2c411900900ca) (ReplayFast.packedGroup 6 0x2172130d1e721a20a148fe4115822a062a06fc25701bd0936311862716a109262d086310bb509162ca834e84830c441ee423f860a0c62119c68f1c29083e978832c841b1a8449041f58eea09820f2c223036d077e367830929b907763fe869106265372023c04707ce40a404c41b78d221bbc36c87110e8e06da0e6c627044a20a43cd81b7a64616d20d8c7d91c25061e3a685c08307143435e41578bce3c8a0a5c14b15a1025604a82851b59054e1ee92bc82970ac4565413b8aa23f6a094c377070a33ca08bc43b10a5043623c8eb8820b019441940fd8d8a197c2d940fb80ae1faa063c0c70a463672064c3dd081d031e2a98d8b1b02140c34f927710ce1ce44d640b7891e3fa2057cb451bd901ae111806b063502ae28993a6811f088c182940a8107188c469407f8d224a52035cf610b7100fe049848d1da500e62b08dc0805b19e4343834a80570be41df4015a0fa41fc3799066802312842129074801f1544091928309a9001e3a08128800b1a1433b8348800711cc0de87588003000400380f709ba422a000c0070002342c76140018022000484380031792001c411900911c6421412e8e8a8007000c01687250f2a1c749ae80110002421c007908b000a0d041a28015212600ac84280fd000e036c72c402b800e3b0c06180bf017a00ac7298e4f040a00e484880af036d00560038ec30ba242040dd909b0366420c41190091ca6393c1e081870515001600380030ba242040d9908300220004843800f2116036c0618823201200ac063800521121fa46f240059dc6079474940038002421c09d85d12102001c06d8823201201949c38003007e334c842831d00d5000600a800701b6003c845807f07464cd400a800701b6208c8048079005a0004002407f8022001c06180c7073900b600385d121023b0c0dd909b01b6208c8048ccf00fe424431e84292126299c84c4005802a001c06d80c510464024032875927b24e1c38e942f000a01fc12084150806172c2089092802b001c411900904b63a2a008c5d12102001c06d80c510464024032908f037200b484580fb212e00548438325239e00448424015805a422c00a908f104640244309085007e001c1cb85d1210203ec84b81b901b601942ea9019041e42242f582c527fe0f52016c01510464024016825d04b6020c8428205210d00b600380db104640242e89081211e06e4016899f210d00b600a8823201200b401f908500d7081400380c3049900b62e89081211e06e4411900900ca001c06d9387002a423c2e89081000e030c0448001001a42240169085040e020c035871d26d6023c46f9086811f0c9411f4083800e030c411900904b60934843406b800e036c4118079201100b600a85d12102423c411900904ba00b48438325115900b64058015a11e00540169086805f16340e5402d805a022c84a80892112001c0628e531c9e3c0c84685e30d660cd41ef8688805b174484081b9000e036c0618823201201943ac93d90e3a4f4c041802d00d6422c848802f04ba42147f68ef72126172c0db40839d86001a035c5d1210206e4411900900ca001c06d87590e3a031405f80bd0056394c727802d2116423419a833f007242143f9888d212500e61028c92805b208c19b9008802b0c742e89081211e06e400380db018a208c8048065133e473c12d9085211603ec84b8011802a1d649ec8cd30e3a50bc0018011199e01ec1239091083e172c41c9092802b001c07d90970ba2420406d8823201202240059089027e22d495d90910e46333a007c0f7000f003c8498015000e12443f1909a800f003c8498823201202ac003908704b6005401690810372423c06380731d66422415e836100721c74392936b0f2a480c176826d0b960a04842931f032500b60169097001e424c0558007210e0af4411900904b600ac0638145063a00e438e936b047e091400285cb202e20e484a810d212100e60169097001e424c41190090156001c843825b06c200bc03f9091082a213a00ac02d212e005400790930156001c84382bd1046402412d8361007242440208425015a19c404585f28073005400790930156001c84382bd1046402412d836100ca0f4401c93d90116425403585cb0ce201f620a853280d7003c849808b212a122c41c4039801e424c01c92bd0072003c849848b212a022c20785cb00d500e641190090156001c843841506b900be02084250e1100b6324802f001e424c03e802d212a42740079093090a031c039808300723acc8448617000e421c00a80ab057a208c804825b11f6480a041c02d212a022c035800f212600bc03ec5cb247901ae00a80ab000e421c15e88232012096c1b080650f7d00e68478485018e06f484d858f0aed00be0078116805b003c0179092802b00540169096802b005484d80ab000e421c15e83611046402412d85d10686423c007909300e611d4237909d212a024c43b402d801e424c016909d08f64254017c43b0a6500b600a909b0156001c84382bd06c2208c804825b0ba20d0c847800f212601cc0168876802b02ac0039087057a0d84411900904b617441a1908f001e424c03980c708e6120423c9097213a42541709380801f17440079097002a192484e4015904640240558007210e42040079097057a096c1b080c71bfe108427c90992686426a007c3ff0156)))) (q (q (ReplayFast.packedGroup 6 0x415209bc06f0ead00964a380cf12aa1d8c34784c5082a01bc036802502da04dc0a0818f03c625ac4be854d20b63ea486782930f511d8e28187630cb61534292896a8ec714944b581ff127513d627a913c8eb3147472f475783c604da067cfc1128e033c0668605073e1d5c2fe8759070247d23acc00900e2257474288b28eaf181499547558d5e15a23a8c4ab0ca91d3e2a989728e83154c2cb473f84ba40fa39ec68522891cee02f94168e6b1a743508a96875701b41d547258aae13a2391c0f102ce4f04274461b9c96186a384ca6914f91c0e371859685070a0c857420180a6080404080c31dee0814a6846fb810a022c85446ef8aa613a236fd28509cd1a1634284f909da4922342d24b09de493a100c603040119c65108a2d129a0f0232fc1c303e5197602188e08c8f014c11a420180a6080231fc4ab288118f61f2859b10021c4438987170b7210b412c85dc85870d5c3588f8880b3016411a426f895e19520fdc1fb058609ba31dc6910aa2048c99f46399a6a35bc1f28d8c8c6f166c11185b88c3315946f046139ea249da2f9d359150e08841118b228bdf125432a45eb8112021485e45e389d613b48a145dfa51a2e343128df08bab0dc451645d18a1612e42ae87f8841f083c1d4447982ea11e22e1c09b27524f7a2dac68b21ed159ea018ca68ac703c405c44fba32a47e412b91c28267157c09944dd84b6052a1cec2e10739133e1278f0305a20ab209bc019004a01b409b44a782ea49e4a2f44a18d6a0d6a16ec02d05ba0caa247cbb9140a048c660448b80c2171c40a4137826e05b223dccad0a9e27f223cc37706cd11862a689e0876f0c1411183b688bf32a42898cac87f3004469b43cf87ca003a1d2c6231b350e3658f89fc866733d45de8b1f14110c663d983a485db0bb4753430d97ce28040918cbc86030ccc1cc42799e760c62099c37b0c7104be1c683f88197114432a40c787fe140c28e8521018e0c34065812f0d3e04cc6348c7b036a4b2c70941338602140c28e8521018e0c3420780cb025e1a7c3458329098a04cc6e38f77097249dc42f94dd0b3a17dc7a241338a06147429080c7061a032c097869f07fe384c42e8807036a330c1c281330c7106d625c856509f904be20785030bee226442c83ff0d3e119493b885f10ba4a1c0da812f18d631cc6128b9d24ea2a42097d287025e332c5d78cc527664d14648938b167104be943869f0d16084c5ff8dcf0c461674097939a84270e142db41b59bf637646378cc902ff0e143b8412f87c63a22065c5211132103c95e8491018e084c18680cb07fe140c29185f7025e33ac1808d9918b61ab4230412f8a4631c46eb8dcd17fa4e7457840cb8a3a148c6c440c782fe14742908523257a06d423c869f0a060f3c345849101ae226442c830107fe031c230938b04f1031e0bf851d0a42148c03992bd019604bc23c84b90d3e140c1e7868b0d9a103c1808687098a0ffc22f80c709ce0f8c2fb8f450c46167498843cf881e172c18083ff0d3e12e41e78deb0aca320a1e7c4b90d3e1a2c366855d09fa202439a881129ba221c93f83cf1b364c2ca1f83ea88f3140c1ff84791bd237e425c855d0d4a13f43b4881f1c7111e66c4840f0a0611ec2fb8ceb08f111ee3528d9c88f3157425c86cd06020ffc27e880929ba16746c8446189721b342ae84fd10122044a6e927f0c2618648f741b58a060ffc0da846107fe119634f84b90aba320a230c55d1b3a12e435284fd1a021cd4443947b25dd06d66c4850307fe06d46f5845f8aca1a6c25c8c82836b103c34586cd0a060c041ff869f0972362c2b284fd101253742ce85f71b0505fe28e8d770a46148420792bd019601cc097845f08c2140c6bf86690a4214cc95e849100e6148c42c8899019604bc22f840f08c235fc06a80c501ae1a7c09785030d0e131413f84791d5611ec232830f091e122c0bf81b50c71123e02d84e70a8a2102232c4790a063aac23d8687098a0e84250817f0916123c9c584648943054464b448f95f24eb40534479a20211e488d448ba1c611e4861447ba2be45cc23cc6171af91196709885d250e31449d98cf688c3376c28186871bb2031c27383e3273617dc6e7445f8a3a04ce0998d8088832d146ed41338ac235da097c12f026600da124c6a304910b1628382c48813153426743eb8d4a4d4a1b0c6c906c1065e2a78196869310e41a443dfa6ca159a1eec0dd21fd09c617c827086bb18ac1ae43d9810a42921eac0ef19c10f26345896e87831a3c70443b98d1e3dca1dbc623283d0ec6348865c872f11b44a143838c4a50821b0c6910edd0d761b687b8869f188c3b14349890a09121a2cd510ac2351a1a1c231046a081c92f434181d6338219fc68b0d222ff20bfc17f0eaa3b6a19ec05b07a60fda19bc1c91d650cd616d8e00865719e44cc4327837a1bcc193401180221284210841d083241b2008c0110656109c211907286574954214906a8023004492b430b8616489a189c2dd04a50c462908e2685ef18ac54c42f38ece0cb2177c561240d0bb67338a1685bf1ab4201859b0476177216bc6ab0dbd0b5660886bc858b15347eb42b18d5a100c2ef429999b60512089c11310f6138a145c68b20090a1e2cd891c84e71a54951426d8c564afa135c7030c750046008926680570db4015416382c60f8c967885f1d12) (q (ReplayFast.packedGroup 6 0x1a8467d86cb0c4602ac67a43c78d420f9c93e83c722090f9e1f386358d6a26421f3ccfb0aae18d21e3d3dd07c620a4676887b19f5040e7ae8bc2802f1a8435c885f0f363d7458d804910ba1e941818331107e1b2c34586230b3a38c4762821d0206477ca6e8307078e005c382850f07cd040e02486b910be20fc365868b0b3a38c4762821d29ba040c1e3883d108d25a61818968936b088c9a049af8d424d04983825727e526ae20185dc933f27247918654933327241298f2316fd2646301809c92fb096c8f8497b9eba2f8a4bac54f123d25ce365891e92df297c9f78221162525a61848ba68d77188c35d885d0d961a8418184c725610c8e25a86a10b4244e420185dd064625a245cc8b913dd18d63b18bbc8c6718949aa45af841a15142d744078b4218cc20385d8847b168431a823c928f217c3cd885d22de25723a7c947144516be82083e30b5e1d3a1edc40f07b613824b5c6911d911976070865c836b1a940da44658a1a119236fc50d0dbd1bee04386fa92c71a4474442938d220a4a06fc2bd01bd25863658e0681fb1a3407e495f80ca4e1a082c0e3020902ae2a680aa835703940d540838d96020a04ac2e501292576348934c84171b3c105438386060e0a3b1c6bd10be1e6c41486cb0b3a1d8c676495b93ba152c5ef485b8a1a216a263c68b0b3a3b1426386b68f9b143c3e64959941a152c6884955945625362a58d7c916b22d45134671929a19c42a58d689287250c4dd49478a8e28924a1c54b15991b4e4ee855117b919c6369867090a31584428482b870229d21fdc36d0c5620ac13842a7854e0fea49dc6cf0d962ab2495d3891ad923fe47f8d6c8073159401c4925a79e360a48ed40917c124566818377196d24464f7854f18a5243651785511ae9242667a85511411240e567854f137523fe2a88a26864f120419348fb896a4eea47acc4f0aa227ba478cacb0aa226ea476c50917b923863128ad48fc728d43f18da891bf14245f848d990560aba469c55102463d02467c7c50751233607582b291972d5c3128d369183145c35d88690e9a219c39c86a10752153c1be837f229a161c24e849b265922e62a58c50916b152c6bc48b3843e4102456c399025e484a454c26724a5227e3128a2a911b1b3c3658b4088c311844ef854f17dd205628488149117152c6bd487b87de4f7243bcd9f15cd218628685091a09216e2848a32873b361436b8f85145107260e4839c90b33224981482b90560aca42ac561142d214e168914883e7031406a81f2805b00b410848518c3236fa424c05122e920ce95c8adc905b14346aa4823818250121efc45707bd206e4c8888090330f8c932434d82d205441a648158a1a2b72407c2af00b20aca405c0b5179503460688d328ff3497427147f38d36151c2af92d282a712140a944618aa211823f5c56512b1129e2a584a68fd3154470e4395872a036213cc4b5024609e426847e3946a154452247e18a9e2f4a3c3c78714251f6e2848d2c8f9b14246a247cb8c46240a3dfc5650689159e2af92068253159c61785670252322a2b3c56706ee500c62647bd9a721ee669980d10f711eee25989248f7334cc5e6900b157d058e2cd869d0d16058a3d9c80f0a811e46413870d0c391e2e0a084e28f0f152c697477d9426153c698477381864a9a3b7d135224e0974810473b8e7629e2387c55709c613a426084bf10a21c3a3b3c3e30e491d8e1f1874fa2de26523a1cc8f07ed1cee1128a608e1f1cec1fb46df8a8e49a2187c30f06991a162868b588c7714345e941d382da074c0a245798d3e2482290c221139e0b9c3a1400980121b7a19bc009066d00fe004803e8943002455b43ab80122cfa187c009061d0e6e0048fb285ab002476b41e7801223620ebc0090f75060e0048d4882f300240eb40d98012036201bc009006d05060049284826f189c112863a824f24244184101860a12d4354859b0771029e38793b1014d03463118d36819b0ddc1d440a58446166c181934d21dd01ce9b0929080e3350ca1a8d5c80df1b3c64d4063a452470c2eb923a80130024031406d82464052014c2571c4500260f78008804f096489540258c5a2a62004c00900c612ac01480d1019a15e43a7401986e20aba004c009116623b4013822312b617dc00489470032514c4b14019804a00641ab91d90012251c4ae81e7259d009e012801911da0d5c8ec80091166009c2fb895b270644bc4af402791da00248ec895d259e217c3cd85c912550066052800900da258448688ed0032009c80380250d860024459807300e201bc30085fd12b62574111823b22fa3d6c89140cf8d0a451a05fc50d05a900a629284ab0c0600a2052c179004901b62508025804a251c0678101017e23d44b5818310d21d34052807100da0eb4172876f122a410410b88b8817f255406680bf0a420eac09881f2820323c4067869f00de255429283ab023601c409383470d3e0402093c94706ea2d22080cfe51221033e0678974804b033c01288ff020225ac26289550a4a04da080c4b50a9a144c35e885f0ffa1344932804b10ce1ce42bd8025019a02fc03787670b0e050496a871f073607cc0c788bb024e03fc08090a1033a4482012c955004a1d8c031476f80e201bc1a383751c191d9e34f8ef48ec7046c29283aa8eaf038c8a6414180e601bc036902109f2) (ReplayFast.packedGroup 6 0x315207ec9d102462de2048c6b910be519c41480fc802f005c19780910d421ae442f879b06fe2f9a048c3230d42024435c885f0f36005c5f38f5d02362c6c181832f0d6a14742a98b5309d212cc1f1811d0d421ae442f94071052519c3458a2b129a0e0c36894dd0b5a335423c8dca87070e0c2bc439d8ada1a0c272438381fa50721bfca2b12fe35c21bec66309a50cbe0f18323802e024435086b910ba4a1c6c393b31b35024600b8cfe811b024404682b4847b18ac7b240cd8dae19c2055c50f0a122f3a00bc0cd0156005c11e88ed0f760fbc31f8518847b143c301863a8347143c64e40cd8346005c06686030bee1a8435c885f0f36219438b823d12fe0c8a0d1c017015603340d186a10d72217c3cd8f5d02361ad408e41a38d421ae442f879b1eba046c58d82170346216c4bf83118a1a35aa0d1c50303fa0fbc18884e50dce068a0fec50f0a1a34c20e9c6031a7902ae055801703a6180c0fe41d383a602ac00b85f70c060cbc58f83238d421ae442e880710ca1c5c509832314510cbe35086b910ca1c5c11ecd6f1a5a0cbc2d089aa83a7078c055801703a603340559325002e18a435086b910be1ff43cd86cb0d6a2c6c7ae82170bee27e4301852b0d6a0d6c12891c3065e206411e432f9ade08ec565423d8ada487c2cc84c9132908a652c822883a7074c0fec5f70d421ae442e880710ca1c5c5ee8bcd06462f920e9c603002d04f60278c2d056d033631a8016815702ac00b80cd0d421ae442e87a5175629ec71292b6819b005c35086b910be1e6c35a8f5d0236033408ec51906b6040a066c0cd0d4202ac35c80170d96180c2fb811d0a8a1df41ce85a1128e0f8c35086b910ca1c5c11e85a11636217c3cd8f5d00920c0c42e87a50e261d7409e8403080e1774216823b0eae257c4498df31179047636586a101564ac400b85f70c06033435c830310ba1a2c08e81d31b0a35dc2d084b912b9074e31286a10d7221743d2830306622c6c433873910ca1c5c42f875d142e2cbc6f9855d1a5e35ec46085a10806095c2ee411d8d96284c5128a29144616842e840cd802e21ec026c6b50139005e08e804d002e237c31186cb019a1b4c10640cd83c614242868bee802f005c2848d6c809b047405581d3009a2f8c36981fc809b0dfc02686a10d9623fc958404d8d421ae442f879b1eba2c6c024885d0f4a0c0c19888690e9a20fc36586230b3a38c40268383043a4ac44ca83070a9612ec0668e0d0c9a0df43c087ed0df2187422e861e83a7078c08e81d3065e11840fe8be2865f074c08e832f0d961a843f192b106ff4e3c58f92dc865f1a8435c885f009a349442341d3865e2f8c19786a101561ae4434874d10be501c58d821706fe074c3108371074e32ba1bfc32f023a1a84365892525610cbe0c7811d0d421b2c311804d123a2482026c6a11e9a4e3402686b910be20fc718859d10ba1e943cd86cb06063d7410e89950d760cc425d84bd108504f61bf813d065d074e0e98b1d11522eca0e9c6a10d7221743d2885f0f362c6c0e988a906ee26bc53541d3967a4f14554411d8d6a0d6c35086b910be1e6c08e850303a61f841e3811b12f50f1e2a9870509d2113408141d381561ad41ad811d078e140c35086b910ba4a1c09881e31c161c9426083e303a63b142268722823b1ad41ad80ab023a14742a981e30c1e22b4365820d0d421ae442f882910ba1a2c35b87630612275c2a58bae823b02ac08e83e717c64e5c35086b910ce1ce436592b125ce26b46bc43e78156047435086b910be1e6c3658623271a16bc1f3411d823a404c6c9411d8aae1a8435c885d250e217c3cd86cb0c464e3408e83e30b5e4f749d68be109662ec49d98e1925a6105c5ed47e18aa614743508ec5002e0f8c274863f0f77143c5e6460f8a3a1a8435c885f0f361b2c311860f17c63d743dd89948c1f188c3079253195d1d963f089da8e47143c6a993b31abd0f1e1e3801707cf4e4c0fe43c78a1a360a0fec6cb0c46083208ec76308d1040e2a987230e0902ae05581fd02061a8435c83c719ea217440388650e2e1424301811d0aa217dc4f043c792d21a8435c885f0f3617dc1e384b307cd0f1e5a9811b078d040e08180ab0d421ae442f879b0eca2f0c506897f1a0d1d9631186cb12120832382c51d124605b426081db0289040e0fe80ab02051ade365859d0b664d7c35b463f8aa6147427084bf0c7e25442ff887882071a8435c885f0aa614743458103023613a41f18ec512b22182081c6a10d72217c3cd86cb0d16040c7ae862313b21bc42a58bc08c671b2c31941fd907a02ac3b2411d8d4249dc42e880710ca1c5c08e8bbb0e0a2efa08ec5ab0d4249dc42e880710ca1c5c42f879b0d961a2c7ae93410de2012431285f713c225fc08e8ce7129634242d0840303fa25724f0ca0714160c8c507476593c22ef42d586a124fa49dc432871710be1e6c42e86cb268217dc3b2939512411d967ae80490d961894672894919fa28242d0840312ba04740fec5dd097608ec77781fd0eca08a24f0c6a124fa49dc42f868b272a21863658f2f0de120f6301883c908f1b2c3459270907b02ac9ca86cb0d4233ec31189208e0b0c8c2fb8bc4878f3d745de40ab83c61c1405586a1078e218493b885d100e219438b8cf519ca0c8c2fb8cfc8e0b180c05543e7a27233f2055ccf9078e))) (q (ReplayFast.packedGroup 6 0x2f7c3f58bea863349dc42e932f0e0a25aa14ad27710be501c14a8333195235d41bd83191c5e1de43068be6860f0e345d542298c0608a214ad3a727921b2c60c943b265e2952114d39f0d6a0ca406682290f762482114c3290d6a03343df93c926723814997875c835f035c3d640058c0600120d5c353005500160d782f9035e1a543148005131a380c05d4005800a07bc0d5819f0a8a0a2a0d7c6b5013a028c114800503de06ac0cf8843051506ae286850f1ab1067e3c793f6826b155c00e8135035d00162fb81ab05f2028c0d581ef06a61a5431482950ada067c002429586520eec9df939f017649dc376885f0a8a0a52002c3b5000906ae2fb86b51322028c0d5822986a618b41b682af005608a422e831e852b1a2c18386f0835707bc19481ab03de4e7c93b885f0f360ca41988295123d0cc618393c90dee2e22183d3f727c6158442042b18aee4a642f742959c0a0a54312942b15a908a61b68341056d028e31a80a2841b078c29540a38146083462780a3041a08a4301850f1a5908a6001822906ba03a42fb80a3041a27e412882f905622b2a114c307014608341144307814608345ee4229959622cc5b1420d8a1208a4051820d11ea196c09189ee84532e6c106c20d045217dc05189f904a2000c702850905f20d7407482b114f5083611480a30a121b4c10642298bee028c4fc82510006218435086b910be1e6c181931502461ad44dd93c513960be41ae80e90c06285429583ee8147180c051420d92e62f9a051c20d0c5a000c1ae82290a060d04051839c8453000c106827120320d74027822905f20ac6948816907dd08a654785f70e6a1ae442e87a514f60c0c198885f0f36083400182b1050216ac7ae9341009226ec5698acd060e08a49c584990dbd08a645b86b910ca1c5c3178ad50b4244e42ed85d9079607dc11442b190c22b3a106c861113e17dc15883b10c12083434286570d3a1a84488885a8d0b1ae442f879b278a4f5c48886611241182643083b1056217dc423869d27262484287806e87630ac41d88609139622344ba460990c22d9a1d8c2b1113e218430486bd26120ec2304c86105621af442f93930d163c545d542b18bee227c43082b10d0a2064304878f8a2e232a304cc531b0a1e3c9e242b19196227c35e885f0f36381445188650e2e17dc5b58b270d3a08ec15884030bba18245b648a3a78a50ac610420d96ce145c037877d041a2c921d8c21f278a24441d8489f90c217dc39a8903113e24ec490489f91c2298a449c50f193521e68ca905b04ba47e2430c1ef0005216e1068c770a2e3122423cbd70a2e300a421c50f0f0d20662868818907f04a420182a6907b1bac15b48198a1e2f4a40ad18d2372095c8f847ed82da07040a247e381e24f023f0c44b0a551f1e30788a5018609fa3dfc90d27c64e9a3ddc8cb0a2a4ce23c9cf0325211bf628a86fc8f23189c59347758c4e298a14ac29516691d8e32480108ebb227c4e54757906e40f412b904a8e7f1e4497e472999a2141465f46bb8d762b3a392c6ab047638ec4e742d98c56030c17a82d911b11c8e516854b1afd1c1625a84b914611be611085bc8def25d44e546bb8a8e2b3235bc81515f6141457244d3896a134a038c5d100e119c62448d928cc7189c5b3463fa5c2366212ac0d704a918ee0e081128b5f18fc31d85ae8c7f48fc8308421248518ee213841920c5187e30f83850702323230fcc2106f630c230ed2890c3a490420e923e8c3b106421192468c37337c67142f38d4e1bdc179888288831b24a00403980721102307d36f055d17462e8860f1b61185e6868c3306f60e04611460f87ca36422e8c3e51ae516fe2a78d768b7b1a3490445afa0ce106c92445ad9146373a01cc0390aba3752220c0391bcd02be057855d0881161e1f28d6a8a3b1384373856c8a330f944a244c98aae0fca22ec6290b5215b21bfc37f08b9116e22d903a88f31c5477e83be84d343b413444618042103a22ed22925fe416a22dd1bd083e4702203d0710f8e41da1f7c3ef118e40dc12d918a87df46dc39f917e87cf40dc8d5841f234901e615e8078878f2bdc5708945160d0bc62138421243101e6071825b05e252f403c43a7a42a44fc19291c4872316fc89e42eb81c60af4175879327fe50bc66643458f7e0d142ae8d588077186c97e4001807a00ec000432f88ce116420b845a86170c2c19792b320b10e0e91b922f0c2e478a1bfc37f20b2107482a437f8842447a134c269243d0de638587fa865f4aa420b905285d3035ca074269a0b6106c914426387ca16f481241fd8eea098a0d5c6d703fa1d3c4ba854b1aed065e672902d19f9062667b854b141104762a58a24802f09a41bc4003802e000c62c4103807611cc0d540038006078c081801713de2e6c3f48c4e8207000c08e80170d6a2e6c62e860306b6308471a810282f7319c2a889fa823b0474001801703c622e2090c85f0645000e00b832f002e0dfc365800327f6247c3018c448007005c001850d18a5000e140801706fe18d435e89ef10be219c4348c3118a6244c4878b9b0eba1ce43a68a1707520eb42c38473151e06f415f82e902f6000ca478729070604840c4819718a205d471c839087071af442f875d2192026c0cc437f802e0474197d3e518a5047600b811d0d161b2c362946706471a7c35c411d8c46) (q (ReplayFast.packedGroup 6 0x352a11ec67d1d4208f4040873b8bee513236fcbb728a2217c9d28c1e8d671b649b68920865b1a9c19694550ee1097e11d93c505ce097a34ed11718250c46188802a85af0e1416b43e787ce408c214841d206518260788c2a89cf1804301846988d2001469c44698c06326c23482170c02180c2fb85c90e8e21a41a68d3888d3180c5e643cb97b61724653434d8d722edc1a643c199e2353c6b38bd9143a32940ba8782869b1a746b1431183d60d6a115c22d045600da081d051242a431c90881032425092e9b18d72847b180c314823d0ada11246168654847b14bc298865483630db439740df83ee037c12b8bd0825b1c1c09641358c124fbc5e1821f169902465ba935b17e1002600186b303c2000c0f18131012216ac18885030d7a217c4148371047a04d400483e319da366c67f81b1196500262ab84e700121a1c125834c862317fc1e540918b560f84234832901220c4448f40038782000a35dc6df0e7511a623493830d751f2e82b905d0a6e40aa3e3c39900451f0e11288c88f7f1a4499f47bb909a3a923d9c5e51d9d1d5e23787c0825b105c09645e38ea622422d6c8510b59009e01385e30f66095c3ab84ef20391ece81984ef2035178e41b825d04b6498a240d1d104ae4692013c48109de4494013901e819f178c06747ad95162af23d2d04723da106c8f5478fa032272415647778186229a0a0c14109c912063ab918888ff120423f922a8eeb103c91447679e0e0c6a3aece0f0eee0aca2bac3750055110622085748eb3141c69c474fa47a10447678db48e6b060c15b4407a0f6101c20f842524b116a631685a9045615b2397c8cd11b1085610482148e4b142ca14430f8ac20c3a387c21f04f115d66fc85751bee16844b0430f8d4a4dcc442902c82ab014c0aa830e8e0b1c1412746fd94a21bf460747058986084237ec1231b6517be10285ee8df3048c57246f796f6048c4e945c18c4e170236fc22304422c52369c223225d1b3e3648f788d432f9c1118be7044a29ba016c6b10d2600b41a3468587ca144232cc6270cb119c625a8507105d196e40d83ea8cb308942de43b9896a1aa41dc45118a221a8c20185611b7118e628884b50ac24c02307c5ab0c71085610a860e8caf05d465245c18d921702312c68d1ce1170611285c08a7b159429e45c18d1a1702304c5ab12dd05b63f1816c826b027c09a45efa2823bf432a45db83d60ec22e0c6c51f7216f21cec39d1fb916fe01a90cc878307841e045b58b5616c611880ee8b3b189c37c459987c616e22c3c62326a9151e1f286fc88cb44bc62c43c18782062410b8e210c462c6c62c43c197361a840c482170d72217c41483a5a5fa2f9a0c4c0050312364c0778005031233ec5db836b8fb232ba051c0a317290cce5048cf5177a151c6814307860e1b3c2bc811d823a16fc3a7430788f632cc65686cb1ed106260c483a5145e0ca434f89210a9636020c4c33301de2edc434874d060e0a2c5db88690e9a217c42e869b06d6152c0c485c119550dae51589dd06d627f2183c623060d0cce199890d06660f045178587201611940918aca8b0f188c3f48d7087832f745f386cb0c460f02199c5870dae0ccc3694587976e217c3fe879b0516188c5f38d711456048c18d85b11dfd024634580910cb2195c79445478246246a284c0e919c21152232c5b50cae198498a445d8b361c9208ec54702390fee346931087970dc438743bb8a961eca193c2cd064d0a4636b829087630be41fd42798aa209e2052c69101490e7620d8fcc86d716741b58ec4871b0c0c1828a888623140c3b340ef862203bc56c80051b260e94805436b87c6258a198ce411f0e0974792431183c207bc1c6833105160c444814331871a0cc41388265176e217ca0380ef0c460dac93a8cb286d72a844dd836b15990e36198827104ca2edc42f940701de00145138caf06d635e2199d00b11e20a2a077cbeb06620ccc07781e917ce2edc432836d0c560be43e5862f0c62195424c8be117be2f943f985ff103103be0f78bb710ca2f9c1b6862b05f209c41ae87cb0c5e18c432a8be501de17fc99484b1003e035c13f4333800a2f8a198c00506620ccc1c68671206a402c539438d97d60cce198833306622c5c5db885f105229ec8998be6866749cc531927324ea2cd2198c0051b2600145b4800515a22edc42f879b17c650ac6574319a4622f72188c28b201611a214ac44902be13a20d1c5871b0501363ba8ad0800b17dc301804d0009065e2868dfc8147015c3e340178a1e20b2002c0170c0600142878d3a800b180c9cf8017000a2edc43288690e2e1d3418381970b82224a00bc603052a005c6c58d971a76100c2328d80802f0a540d18603000a028c18e8311273e49dc43287170e26217ca03879b07c6366c65b8beb1b2e340c69d85c9060a16842158403002e177488c872e862318a42b686830eb10c1e67f85c119650a569cf8603000a49dc434874d10ba201c4328717060e065c2e08294860f0c1c2e08cd919464fd466443079a4633bc9fa8d14852b32c48168c9a8453142418841a3a73e001411486b910d21d3414a83070632170430181a28633180c3e143078c061f3214ac509045308a49cf862d000a1ad406683071ad20a54654817514410c1e00286b5019a0ccc93b885d250e217c3fe9265060e0f8c2b685990632) (ReplayFast.packedGroup 6 0x12c42a983f2800f4704070809321f6010c03e91c3025a46ec21184cb1702011c3968013000d04b603e91c32382038404990fb008602f40b083d103ae46fc2378099025a1cc420a84290e0e40ec25180550f1a15fc2fd91c483af4b1c0b0c07d2386470404990fb008646f420e8471025903760a6912c80fb059c04990fb008640ec03e831e818f10cc299407da38240ec45d91bb01c23cd479c841508b601f41e883971d761cc438384a30af64c842f485e10bfa0f4429584d7018e1a22060c483089e091204dd2d50e361d5a049c1ed065e09d405e809b238a163c8e081592076024c142409b82c213b48e1409382c2470c21483dd0e4e1c1c38f93f901ba09d42bd849f08ea11bc8e391bf0126026c06091b282c30dbc1b1816110c646ea0b0c275066a0d8c1b7816120760a6423781d686df058481d91bd06de470422d8471053246ec072832f04ea15ec05e8ce1216624cc1ee436f8b2a09d21b1c52504e90a6613a857b05310cd62ca91c0865f078c13a431f87ba037443842d58ca619248d991c705824f7a14cd2d50e4e1c1c3e04285914a42ca13ac15d0ade47148e1814709da44b2131c487255d08de30083f283b715fc96491c483af14cc8df4183a5aa0f1437f412d81c24f3404c40eb82a244b2060c47508e6471c25091c4817b03ac05e80c50182030c16a91b301e240ec0eb81db275503de096872681b726248df40c1a38a030406180c5030642cc07b91b303b6030406180c501f247040c190b301e240ec23981d701b64f343c241db85020a3414281db22f507b60a3912c81d703ac85941db9c0246c20ebc0f92382031420a81d72386108c20e91bb109e46f20ebc1d7018a076c68c91ba83b703e48e0842501e240ea0ebc0f901e2116a04dd3ab01360a04142917b066a46c20cac7c51b89049e11281271d0105f6283926e82530f7c01140e9a23a4c6a06cc55324c102de399837c811b165c2aa85450e82000404680b701b22f34696932f1425036605b808d00021d043ed40b78b2e00042aa808d03121d040be80010b2e155404681890ac603a2046c0010b2e155437586e70e8218bc0468217016e158c09486010c9608c4397826501b223e439f8be71a82048c50d40d9800202343a0856302522f3406c8d2c825305f407440d98b2e00040468563016e15542a2874101b204a40bec5c707e504a607481038c0234ca074c7b30ec5036606c83e52862284c0ca8c9a81b316ac1f985fd042e4bac2dd85630b7e3fbc1fc40b7811a085c00085970aaa15143a080d90b5601c45f48a2d1afe02dc6b940d997d21d0404682170002165c2aa854501b204a43a08d73000234e40818d7f0bee02343178d9501d2201441d8c3d083236646ce85a10d461762081c08d0b2e15542a2874102063694521812301d2201426941038e8202342cb8555020604a66b981231459040e2a280e9100a09d46b940e9842e4bca06cc071149e37346d880b7896e048c7c9408d811a02dc6c8808d016e2fa43a08001011a02dc69c807107e62b5c111918f233e4684303841d085217940b29032816f000432587030b2e1b743d980b701b217f4373874101d20b840948abf004e053c94840e9800202dc08180e88253267c3588704804f009c1f7410383de336c09440e98002192c3d980b701b217f406781c1053200c400e91410b2e15540f6814f26524a4408140d983de053466d83990252033e067873c816f165c00087b30c961d041f985550a8a1bac373801101d20adc0f78cdb07c20e6430e812f0c2e19c43508262811b18042fb80010b2e155437586e70c9634e404683411042182415b83e715ae2fa410f8b6e811b1d042cb86e7000234e42b685a7113200440b2814d07221d646b9400182fa03642cb808d016e15541a0832f03121bac37387410af6192c30182b7046e181413b844d039e027481c91a9234e46b40008477127105f62cb8555011a0d040f7832f0dd61b9c3a0864b0312180c15b82370c0a073c04e8be921f2462c56b817d05ce1bda06cc597011a02dc2aa8341065e1d0427580d9031215ec30182370c0a09dc22681cf013a0dbc819831f234503662cb8555011a0d0419786eb0dce192c15b408d83da076c2cb8555065e06242a286eb0dce180c046860508aa14240b2864b056e02748c8919709d64652046c60303da06242498363011a075c06c82db0e5d0d8e302809d1b2244bc6cc432f8c96165c2aa86eb0dce1d0430185bf046217fc121872f040e08d402987df08a90c7e0008938803318ac00c423da446175c8dd41ad8dee2c820bad19923fa0a34868409d94e2027460693af164102765818c0d171900ee01080350cae00ec0ba802308ae0e645af831f035a16fc98f8601013a0ec20bac021006600d496383ab2a1e0cba01dc1750042195c3638033006a08f43de85fd04a20f3433e86b5188e2a346258c4d1892188c31886a3092e192ca5f9251085e4c6c209825707160d8c312803b0a72310a35ac0210cae00d412883cd0d6a356c5618d61273a2f5a35ac67d04762b145648631070a3f1457783868cfb307c54f823b1941195e04080c516be1ec211ec6011a9e027450e8657047905d601086b50f72027411e8ba90f7205d465386df042e00120bac6b50f72027433e817513da26e450f87190bee286233ec7b91886354456087190bee))))) (q (q (q (ReplayFast.packedGroup 6 0x41c66941018c023db428185fd0a522afc080826915961a942b0831d096a0b1428c840907ca221c24e849b0ff6144432d92ef100e25c45408aab059a0e2427f810f03fd09a655f8aff15be052c28841019eda2b9c58283e5150e2ac4583893b0201012e1b8804a8493189c3e14245934e1e3a121c69f1d9908ae36584c6827b113409e421b82d60a5210cc25b05d5080e2a7828d051e4ed20fec0151a6507b634586b283b70be41ae8271009e1e4a0ebcc771bce0e0468d41c5838a18046c441c78b8e33841ae41c597c203bc10b8b1b18a5066e0158313000d061e0918d6a830b085c0c4418384460b9c0e681fc82db1e6c4da4161a61a148c1ac816d0cf21392095d01911c60aba094c1870db104263008990819b171c002406997ce18c460d401583de18a42fb80150b2616442c4808d0caa0b942aa85530a8a01a49cf8b2f066501a63008182802b07bc34a862900d203340c286030ac60054084812910e5042625482a8802b01a4066950f002903360c281e30fe1005634a818500d2180c2b1862902524a841908185053e01a42fb8603247a0614324858f0b2a158c2e38601021209a40ad84e902c20334134835b04d2085c28787a50d7a217c42e879b0ffa04ac145801506ea1c54180833b1c1a1e8c961860d1a2904ae7a492db28ee123a084c5f70c0618040c28217078204ac1a6885f0f360f2c1eb8b43193501a60c286030ac6171c31480690caa1ecc27380bb8ec605a41854069830a15ec2e386030ac64dc432586290bee3eb443e8069038a391a034c0bb26ae4edc233838708260e3c1e693d10a6a042404480e100d2066a0e2c2a503c60dca0c2c60103090706909920d084241420dfd04323b609748c141b38b4e15b20c2c005030717dc0b0cd9d1b3207bc6ca8d010c621a8c9b48cb482872e448cb412da3fa466412e905e82570f041a6885f10ba1e6c94383cb279633a4a238c9e821b164c2c4808d0ca903de4be905081d72db43188b6a81bb0f1c56140dba6e6221412440c7965629d452d8225152903062f98b05171e087c60740bd813a3c32054c5050d921a3c7bc409fa1ea34a204dc22b0009024e11d800680fb01841fb851f048501ee0918a448097027c15940158b5e0054687841b24d61bcc9364047a0be096c8fe40439cea417a01fc435264100ce1c68316804b43cc881825d2021001e01f903b0066105404990fb007a010c01291bb08624704072807b0e4e1c1c00380da804b00948e18033082a024c87d803f207600f40218007237e132c0c1843b238100960198415007e40ec0218007237e10e421991c1004a46ea019c07d2382011c019929d2389011e03e91c10086011c8dd803f2076109c1a491c2806701f48e0804300964af4010809321f600fc81d8f351e7200cc64c83dd01c642cc8d989a31d5e1f5c43f80a88067001c8df804300964af4019804723760f1438e8753021a45540df818503c60d1203ec007237e011c8dd803f20764b5404d871d0af61d4c2b788910aba4712025c047237600fc81d8043000e46fc24284912382471496a809b0e3a15742f14047812643ec01f903b007a010c1e88c87257a47042368491238a011c20591c2808f010c1e892bd11324c840638151008612448e2803f2076321c8e080e5238e11b42e58065000e46fc045912d0376012c02391b305820c9c66991b9063a0ba2025c03f207603948e38007237e022c8d88f8f058e09ac7f04047a38e010c24891c5007e40ec07285cb00ca001c8df808b017a011c19391b8808f035406b83b5130a0ff414d829d0eb900fe02180470086110c04990fb237600fc8e081672386132c2118d2d237600fc8e081672386108c04980430dde076c698403f82ce112406e91c32376010c21e80bd017245ec01f809321f603fc03384cb000e46fc1e2804b011601f41f480c10d0219b43ca82030256088c16a40c1800e46fc1e2809321f6132c025807d07d203fc10e821b02561d143ca82d480fb024c87d80ff00ce132c00391bf078a012c04587d50f9e1f4c3ca8615040604ac10c82d48087010c0e091bd01ee470c27591c500fa030494c91c0818346f407b91c3008603ac0a6903b0842024c87d803d018203948dd807b0e3e4fe40a181c722aa19740964143a37a03dc8e1804301d6053481d8421012643ec01e80e500f61c7c9fc80c12376050c09680430382024c87d865d030a455203ed1bd01ee470c27591c50086001c8df84770af6163c8e0841d00fa024c87d803d126904b61a090b281ef054402140eb808605448de91c309d647140f1856e808746f4896804309de059c8e14043a07644b48de84f909de47148e181c50b1a010c94c845a8087024c87d803d000e46fc8de8477008647040728ea88183001c8df8025a5aa03940124043817a113c2c79168807f013c859402f81ee4b52012c7270e0e2622003c0430182010c8e08025008603ac2388043000e46ec017903b25aa4ffc0728065017a13e48e2858d039600fc8aa82b9010e06cc9ec40c7812643ec07f80ea805f059c0214025a37a10fc29940078086024c87d80252166031c8de812d000e06448aa8151225a13e401791c4825b010c241844504890096021844b00b602f49948af907a63ce41fa80250679010e9e88043238901f60a6903a808f02f421b4043a38613ac96391bc8027) (q (ReplayFast.packedGroup 6 0x4be40958ad10c0208c4302806b1a6607bc01c92f9009a1c24063850b00610136300860500d634cc0f7804d0072034c3aa92f902860c0c11d80310f5e109c8c741439a66320463a84030ac2142c8d28875235d04ae1b6802b03860b641d0406b82562b6409592f90eaa15a406980390c0a07bc33c804d03da01ac34c8675159e17040a1830f14dd04ae97c87550ad2034c01c860503de19e402681ed00d6088c2328223060608ec15280070f5e03f4178406b957e01ac6258d65047617040cd8b5c80d7088c348862325fa20c4388874722ce278c626404d807215a433a875525f2013430286010c124c8469981ef03c2413c3f681cf09be01ac118812b0dd2193c328826b07ce4a4438480c1061e2c02095c5690cea4be430486050c02413c3f681e1039e137c03581ef009a34cc3aa93210072212c1d7837f0ca607640a382b10b5a05d409581c082eb320463a830f18fd04ae11883a70472465c06080db070a3352026c04d0b5615a434c867525f21814304818706da05d401582f90c5604ac11f87bb252108fe54d81431525061e3aa860526424be4304804d0072166c2d583e301a615a434c8231018e16e441388310e161d1c11f8c1f15120f9c20186530bba49ec819406b86da4e82026c3030072166c1f180d3062e01ac3cf87110b6616e410b85ab0ad219d43aa86050c122afc990837f009a0db49d0835d09920f5207ec40f082200d412a40398c0215a433c81ef030e07b407e80d30eaa4be401c8281046209846428def01820c0c3138f0f25d109862e08d8c83db15142708f6c807307bc2b486990cea1d5401c8af7160e29b40a1c36d0ac218149d0802b157e15141ba8724807307bc07e80d30eaa4be401c8c8518fa31dc5968223185208fc3cc92870aea16da01cc1ef01fa034c3aa81ed0446459c3cf871125fa378c07e81ed0446034c8b387a10e6607bc2b486790eaa39ec0a18db71ba6294c01c82851baa129c66e414381fa07b411180d3260a22040f785b707d60dd401582310ade050a0f6c1ef0eaa37746f7856103da15bc91c41ed9bba142c3028d32830f07bc07e80d30eaa4be41f181870c0a1804130823103da2e2c5ad8a6d0446099a0f6c60107c603f4069875525f207b407e81870c0208c497c875501a607bc1f182610c0a087c9408d3304cf142c8ca41ed952e07b457f426198ee37745c281ed8606089444741878c02061c30283f2830f0db43aa81ef01a615a433a818704e6137c2b780392219061e30485690cea0db497c86052742413c26f87ec82eb1a4c136862b05f204320b7cc851b6e294c6b184b50aa2141c9a340fd8eaa2f92069c75501fa034c5f240fd81fa05bc3aa80d31add05be069875502460784514416194a6048c6db4157830e291a07ec11b02c1034e08d816102de063c06981ed0eaa4be407e8ae70476001c27b89a704a22724135801f06da123c4068b7d1b5a099c6dd40fd82de063c06981ed0eaa4be407e80070476055c3188ae282af05bc06981ed25f21d540c780fd000e08ec0f78f6d1ad615841f588870e72160c2858605157d03f60ab8313134e09444e4826b003e0db440680fd0c62485c0ba8385166d03f65f3830d01fa0e14602416f81a615a408d86790eaa4be415481e10566055c27b831304a22724135801f02de0db440684e3139a28e431882608567078406981ed0236001c11d816113790aa60f080d303da15a408d86790eaa4be451d89c709c608ec375800704d70c4c4e483be81a707bc154812304d6034c28281e11495034e154812304d607b401881e1138d00c63aa92f90476001c129825101a6035c01880350aee064c0a28390855309ac0f681ef17c22a1c25a86050c022f6c60782df06f21022135c1ef04d50a9611d8223000e269c8ca426b8c0a09ac0f684b50d920a9455f8601014a34ca152c26b024607b425a84c51eda180415281e10d92291405289be854b141c2b091110c7109ae2628f6d17c21414135829f8c622f9a135c5611cd60faa0f6c11b03da058630085690cf21814272904f25f205840a687ec83db4be462786010c0a0fcc300860525f2310462a850707ca487a098cb9f024627d204dc09b03de005e00b8131032f0ca42bc41318d3e026c35c81310c46005467d836b1b2504c667f8d9b0fb232ca04dc2290136046c09881850a1a1a7c3b38be08137143404d8be1195a04760c482170b9203363a388690645026e04d8197002e15e428692e71b0d026e2818e0b0aae065c00b800510f6085c40c81ed033e0dc49f584c1097e026a00bc0cd03c6005a066c0cd0d3e1ae442f882904d62552066c50f0f0e180c45a4017823a3db42a28503053e005c09884e907c61a7c76280cd0a1e34ca14fc50d1eda21ec9ee93750d3e0f8c7628d82853b517c656429ba226416214cc303284e0e0494f825706590a563158230851f1724656428b8a1611aa142c4b91ba907e615d81f91d7d09d62cd865884e3166c4da82231ec509ae0c292fc821b164408642698b7e103a124c123016f088c18d806b016e1e8203fc69100fe082c36c82e5042e1d2c43682ae821f20a41118f36820f4d2c124410195961ac497d810115ea2bf429486a50d9222f428184b51eda0c7455f902507ca17f440087fb15ee1c4c38b88070806166c1dc842b085a17742ec817d0a0211d407282cb0ad6) (ReplayFast.packedGroup 6 0x3db42e486d71c42005465741cb85fa3ed20e4c2990fa213cc052400b80160c9a082c00b020902b600580ac812f002c04b41a78016334a0d2c00b0d010676005864c832b002c996417fa43a171c8c9417d8a4600c20b6c627036d03a63139336809b013c02640d592fe048c88a40cd802e1af2059c6b910be1e6c2e48caa8163048c066831a8117100c3548af30116369c7b6863d2049025611d816d044607d2045c08b0a1e376a045caf3011631cc04a8dcf0bfa375416f883502da2ffa04ac50b002a371a045ccdb0a16371a044cdad012a0a248c24087839e191a042c6f9150900366ee8af5047631d2005c00b0242501c14e88f28017003400588a11316021c045808501650036044896d12ce00340be89490a9625dc0be808701621cdc44385651a56336c753827a801b035439b800c81ab002c058889c801b1edc00640b1810e022c2a140898112021c04580850162262c059c4b9077502c6043808b1be61d6c96f853f12cd0226005889a801b002c0be8087011222547178896801725dc0be81e301aa02c4006800b01660d5c043808b010a02247ce90cb22ca47840d391cb241e0dec12340b381620034005808b010a236c0598357033a432a059c0870116022437d915d28da23a4457821f22a502c6497800d01620e643e3808701160214059892706ee0d9c8b690d50f6a06940d387211c8e267471889a8816700340588399010e022c042837b22da067486a40b1810e24a44a9894f12161dfc3a588890425003604380b10ab602cc00680e91252242c3bf945702fd03a600680b30162156c043808901d223a413988e681d3002c058855b016600340748261010e0224822902f0d461a9c11289710bf22462074c08701120a1446d400d8162156c00580d5001a09f206ac00b11ba24a40438089051d00360598087011200346568e2f280e065445e400d8166002c006857d0162123406a87c51102304c45780e927e10356043808501121d84a038e2f115e0a5c13340b3801600342be80b1091a254c472894101aa02cc074c37525824fb2059c087011202cc1b440d5928223944a98087124e0ddc1b380b3a80e1f149f888d4801b002c0e4800b010e022400688dd051e24a2006c0b10396021c04480b3001a0e64483838122b500360438089001902ce2ad8087011202ca058c08901d202c406a80852186069c7b7800b048e022407480b1054a24a41548399120e0e048f442a986ae4792152c00b0162022413e80870d4a4114147c8eb205e087c458427d810e022446e88db11ca02ce3529044816302cc0584247834a091a13dc90b06f6241a0e4c8e51282021c044890522d62352059c5cb01d203540428089202e07240598561033a17ac2758403218214a44b24247810e02244728941120a40bc11293db1339072607480d50b96405c0ce8085011217ac2eb90b103923a3485d41c9854a0722074c0e901a90726379895312820ddc49340d58016035413d827d01ae2f52085d17922ae175c8b840d587b22bb434987890fad02ce0438089129e265c6568d1d0d4602c62fe8970801b0d5c8ac400b81aa0a3c15886fb010a022c04490bf00164354a2c83368017022c1588085051e002c872856f0552438a005c28f010a022c15886fb0392435495690a30ade438c27c84ed21b6438400585291d9d002e042808b001a002c05880b30b9617c485a83251342091a06ac28f05621bec0458085011242fc06b80d502150ac62b7828f0562022404283d9255a427c86192c709f217aa158d4a3223a383c074856f051e021c04290ab215a429c154c6f3132e15744c542a5810a02241ab90b8853b34fc497428f851e2bb417b808701160a744a0898b1302353440b874b1a7e241214ec28f15da0bdc14e8967010e022c29f88170e960a944948d3f11d50a96043808b0a7e205c3a580891c5e24ba14ec087011602244a78983195a35ac8988e2e851f069c1478e42852b42dc87585d721bd0a3e045808501122bb41478e6501d239da147d33115d90a1646b82738d4e4112130c929120e2504a0988ae82fb05f4130826b8a4e00c2074d1cd01d109860be826b134a38c4422874b04c224f2135c0151335098669f890082fb09ac4bb89670062148c294817d006214a42918273102e1d2c69f828482fb09cc40987690ffe23bc47b84b90aba10240be826111f90a1613988130ed21ffc498892d096e1574204817d04c224da139c08b24fd09ae043808b1326260c01884b917c2148c7b68541102e1d2c69f8cac84cf180449b42618bf225c212ac4010fdd063e0c7818881bf175c06f423f87260e5211cc29d17c107b631582f90e5d073ea3a82b683834e4411a419b851e2f820c3ce9b1d3a1bb20bac4e900aa1e2a02cc20500b1051e36684b90149050e11d91d28257087c1118a69167a07fc5ba40db8446087c5b440d386860ada049c5c5052900c61ac803080d722644c3938a809b0adc0298342807309ac0494031806229ec03586c90c0a180401880390eaa4be40f781e117c215840958231009a034c2cd81430a16036c11d8b0f13aa2cac313854f0b79050e3b2859d1629036e8eb917f10ea403c35d40d3973e34cc11d84030a16474443a91d680d71814300803100721d5497c8bdb174a303c201823b08ba066c591404d84722f9c0f78bb101b500c6300806b03c2))) (q (ReplayFast.packedGroup 6 0x38da014c6930d2e16542954001800202ac022802900ce3e0c05e8ed11daa10fc2258ecb005e3b1a05ec1510156053c7d34067800202ac0334029800202ac02286e10caa1ecc01480679c2e0544720402980de04440a88ed1083e3b2a001cfc71f96107c7194001808a1b8432a8695000216fc014823105020b8c0018ff71c8a3e2c7ef8f4f057a107c238825b0f2d000e03381bb09f2000a014c49310ad000e0228fd91efa38dc79f80bd08e60af412d8194800302ac02286e10caa18bc34a86e50d26000401485e71e0604641578003013a030433484f91efa097471b40039e4e13e478c40018d262b5c34a813900061a4c30380450dc219543178001159e4f1c56c4001808a1b8432a85250001000e02286e10caa18bc34a86930d2e19042ff86430bce01bc00188c316062b7c53f8b05278e2c7c57a81791381000e349869700062b944688b090ce23db42a881791389000e33586730d2e000c1a883750ef22b9c1218b0a81a3011419840ab8dc6140c2cb80ab170603442768f2681a3140c05586970dc6165c34980451a7a17fc34a86e10caa16fc3ef928e817b011406840ab808a02f405580d19f06039c71440bd8dc6140c2cb80450dc2195434a86930d2e3fdc2758d3d1fb217fc2498193170616fc79040ab817a10a406880ab0fee4ffc96a91511932036c0ad814f1d0d036e34a86971f2a4c5c78640d19db2053c7d540bd9c2e02d60a78e2c815715fc23986950d2e129420a842908464a4a053c13118c100a605380291c3e096c780402984ba00a2053c0451c523c2412c8f30812f011434a86e50dc2081404b40a181f20e6a04cc0451c52109c7bd4097901e08c2022c0b5008a025c03786950d261a5c5b18b6f16d2090c5b640458d2a0a041188045012e01bc3298099185a013c7378e790846059c73e4099850201143298099012e1a54349864b0c0e19bc3358e111c3e027405085f505a216c49bd40a18d2a0a04349809d0d2e03045db885f012e4b14719814b048e036c5f14099812e01bc34a8697013239e4212941a8133025c34a86930c96181c34b80991e4202842f692c51e8e3f2c12c814a8143025c03786950d2e0d7a04cc0ed012e01bc3498697083e10942148099131e3f7410680a08133025c34986970dc24b147e6820d014d011632980d1050202640a680451f41026614080d1059e3bb405e809700de1a5c7868fa70a2a4c74055404581c2025c349864b0502034434b852b0af6053405e8f0d1f62011423a84a30fea4fe40c78098829b0b3c77640d1812e1a5434b83f301a2025c34a86930d2e01c404d828107c2052c191885f0f36091ca0e891f17c6087c0fa40d19e2e0a247af4097812e058416982d101a219ac339893e812f0ef407280971c5903960a6844308a62fea04bc1e1077a105437186950dca1a5c37080971e1a4c9c11889b112f239a4140818b030e1ea40c88eea812f07bc1da83bd082a1b8c33586730dca1a4c34b86e117063e9c3f0843f089e05740a88f951f2e3e840c38ec106960f0c23880e501fe025c63c80070b9627220b0c0b525b1040e34a8693015e000c2d640bd8d2a1a4c11880bc81a302d4405869306b61a541188f0d026a031ca1e80c107023e42037c06f0bfa0582037cd35179a01bc0b18abf03621b4c699406f82c2040c0b18be7157e01bc2d580d103c900e62e5803883971a8c11d8303038f0e0410741c58d1a1f720d8c60102c1058e69d8163179905be2cd838506121a8c11d82d7065a1e9c3d581df0e2e13c42ee41638dae05843008d3302c62afc95a8827250e1c3436b8ca3193e14b499d416382c218046998305157e1b5c95a82231155058669c816302c207f4345806f0b560c8c42f80d10de1058669c816308d234cc191885f105205bc0b083a482df34e4234816f1a6505c6182822a82c7058c2348d3282c734e4191885f0b561a2c03780d10de23db43be8bcd001234d40b18c9a82df4e0c55f416b8b4a168c38081a482c3085c0f18188814b0294368827082ab08a412540899b5a022414190c4819b4b4435e40bb82c2305200bc16b02a900160848023000a005430082170c0617dc0b780cd002e05c46ca4017802e4e7c30980bb17d5033665a80cd10ba4a1c65b8cb326e632c20b7cbb1015e005c9cf81cb0c26207c0b78cac83571ecc32a41719b12366469c830f1b3905be23d816f1c56329a0b7c51713fa215465b40bb864621749438be7176202ec9b98bc70fb22ed2002c601000a367400a8601000a362430080050046340434e8cb4817740345f0855f1782511c5d740239e5a008c0b780bb047e06aa05dc62d05f202ec39d865482df18b417c80bb0caa04241b680c502832364928801f2652073a011c023271602ee05d85a903620054301816e817704242e383d506b9008e01181090c02071c5af83108047180c0e2862d05f206c416d810906da3cb400a86950b52008c0b5815f009e0d740b8822d0dda05042ac40238c06008c2fb86491d9e02ea0e2c1b105b64c4c01540bf809e0d72011c6030c5a0be40d885f704c2180400a81c506da1a541a2826700461bb42a280bf1a71099e2fb81b105d205ca130c2db209a19120d8c2f90c5a04240d8416f8eee09fa0b0c16102dd05b6112816c84674ba4333823283670fb40d942479052073418c8f7f14f5084e118818883eb) (q (ReplayFast.packedGroup 6 0xa601487f282232edc434874d27e22c5a083c31d0c3e2452081c00f032e24ac231854927062b2a080c1c303ce1cd2076c50700dd039607282932769039e04c823481cb1b5c14881990ebe1cac17e87c90636080c1d640e3a442486c29b916081c3467414690d68023004422a806e81b71b9c41e40d5844a041a000c0010e8503460008214819b000412040cb8002054a064c001042102f6000826c816b000406440b380020c82058c00110a502b60008cc68157000495f409980020822045c0010dd9021660d830519c501962b881a4801f003c0328cf680cf0c2c037406597be3604033806503962b32032c0ab00c9019e032806718a2336c1618f6d01161b4c6e1806700ca36046288cdb05863db4302806f0bfa35a4a1885111af501b61bd807e80cf35e430080659b0232ac6bf8b4319ee003e0f0800e80730e043ce400f9b02019400a8039001e373466d80850bfa37243558aeb04762fdc18181c700cd003e5ef806500ce003c01c806d15e2336c5488d811276250c0e2406d80da00e400793e90e460792036c68d00ce003c0328cdb0bfa3604364806d18da290444587dc80db3604364806519b6003c13888b903c9003e01c800f0132345c648806d001e019401c8d1719b630d436a8d810bfa2ad40b78d128133026401c8d7e813318040328cdb0daa360404c8baf173a2fdc2fe8acd02de2fe204cc099015717f46bd40999b022b340328cdb01321b4461280ab198902660328cdb18a21a8c1bd8305013102ae11181c8813308ec107409787ca01ba01cca2317be00e40c48217016235a201cc06500720c8c42f8189042e2f7c3cd8829260a0c5408d86650b32036201cc065012e0c8c42f879b00ca062410b85c90071025e00a8bf680db1804688406580da01945ce8d8100ce0bbc5f0406580ca18040368bf71b024e4c5f082c30bfa18145f68bf90d0a01ba036c06500da18046bc406d80ce01946c0806d058617f43028f6d00de022c04b8d6b0d3a32e204bcd8107ca092451e85111481022e300810080db01b43cd87c51b02019c7cc8c5080db31446c08067136a0bbc574406580ca019e0078cf680cb35dc6bf8067144635f42d5832310be0cfc319806480cf0c8c42f8067067e27fc1948cc90b0e3312033c69d1b0100e600a8cc4801f2f7c0078d7f1b021a6c0c280b2801f022c302817d00de003c0368be0801f022c0be8f6d0c0a01bc01c80310a060d5404b80670b563604194856f0bfa05b4007856115b6368c5b982230806465c91585bf00d5003e018850302fa181403780671b02022c04b8f6d07ca026400782491549019e0188503011605f4302806f012e02ac05681ff0246019a056c6011989025e51e8d6b195a18041e78dbe8117336c01cc08b007235fa045cbdf0312085c58d8c50807300c4293860500de05f404b803900db2fb47b686010bfa2fdc5fc83e50a22022a01cc601012e00e40558c6b00da28fa055c17d0c02368201cc17d1eda0d640558c5f1b021b242fe8da304ea2dcc1b6803915b502ae04b8d8102fa3db4302806f0062140c1f280990276234c11183031521026628885fd1481025e0be8f6d0c0a01bc5f08a3d18d203546b540858c0231aa033c601147d01965b280051af101166c992fd1b3500a623783c50555000e1f9814b23fd00060008003008a01940378067000200a47d080851f2e10642248f94810b000401482c91f4100a60378067083a108c7cb80291f29011602286e10195019e000816503020002001c00300cb0594000402f857a170a014c0010d2a1a5c3f240038c9200040b38fa11f4e00a40018f968053000413b84431f2a002e211806e800700047d0841d01ca01ba000c0030016000402286e10caa12540c6400b8956098c0004003805e002c0378029084e000a017c065001601bc01480010b1e0114370802e80cb3004005402f8caa09dc96b4029801601bc34a86930d2e5064719809b0ba1002e0148e4100021a5c349802f1c6e01bca0c8e33082e002c71e402f8002011437082a30b1606aa014c02900020114349869700ca00bc0058f86805f00a40178065808a1b840d5402f800200a404c858b0add00a603780010ab61a54349869707e600bc0018425083617447ec858b1eda03340d1400380de1a5434b83f3005e000434980030017162c29540018d2a1a5c014800b00de019400083f3005f0e7421384211f8d000604b8065001601bc033802900021a543498697005e0fcc04c84270ae6056c0f18f3d01363a8c516825b0109026634a869707e63f342b984dd1e9500be000809700ca00bc005806f00521a5434b809918023f342b985ad1e960f9412d88768133321c000409780ca002c03780450d2a1a5c7c383f3013101960b48066805f002c033802900de1a5434b81691ffe109c017400b8002113c00084ab0d261a5c0aa80010c923ffc05a8fdd08fa02ac7de81bd008a3e1c15f802901c610540328001200617fc00580bd0bae01047a580ad1e06025c06840ab816a0004255806701563ffc7ee80db09f23b5206dc339020502ae34b80aa817b111c7e640b588760002033c00100ce12ac22786971f4e02ae349815480cf01147ba802900021a5434b806f07e63e5420d8f970ae61374003402f87e63f3a014ce45016a385c01484ed1c8100a672280b51c2e0004014843909f2) (ReplayFast.packedGroup 6 0x4bc82a41ed977a2fac9038b9a83d7487482c81e9833e489a0f3c1271b71047608e8123026107960de8f1083bf40440cf910882df04840918110813706040b7821f013507462b2855d029907260ca819702aa1b240b641c78ac2045c50b409f8f8a027a037c41700dd06d620e806e833f106c0374175883e01ba0b4c42100dd056e212806e80ef01dc0374157884e01ba0a0c41900dd04be214806e824f100c03741178a1601ba086c6ab25c903d637582d881531534054409fa5ee027a06cc01502a61a442fb81c9036a245c0e340958246443a045c8250e9a4bdc081402f8702233a001c44908a221ac02881670062000c06c8f5710b1000e224810d000617f407a865308a214bc435801f02ce00c4128804f00de180403a802f0116045c03786010a0e049c67a408b8062100c04a84810a0e33d4173808a812b100c8da8b2b2311022e5948b75012a2c62017c06f025e100c017850714ca052c045402fa34a4744902802f21b904be57f8a6d15c20f9428390d8824f2ddc6d7822105ce183c8c3411782ca13ea06fc15717c1000e08686010bfa1924329845110d614bc0278087003e006c02880db099e059c0ba844901ea037c1cc800281bf01bc41f861718ca04ba001c04f0006059440a40038296000c922919b239248fc06f90d2821b1ac41ab81670ad103860998195024e065a05fc1950c022f8a057c18f0c0233ea055cbbd17ca2e6c2908b16811f2f8465687090415022e070920080e317dc2fe8069839a023c0ca8103076e04ca011c08b007601a417c80230c5601c41f980af00560434055816508b102be04581f105f218ac05786550c5e008c034803b00e2022c0f481cd06da2364132834f011d02be04581e906da0be431584a9095e0e6c46c408b83c201a4011803b06da18ac1f9808700e211642ac808a810f0db4011862b010e02fa01dc06903c200ec0f7856f015e008c1b682f9074618ac1408117011601341a981ed20ba47ec30385cb0432516c003411786a63eba01dc1ef001e01a41b682f9004618ac08b815b0caa0b840e886070bca19040b4808b288a00ec9b285d3028105a60e8836d009a01bc057840709b605a20adc11700d2056a0b4c4df209e0ecc3f6415b85d22d7c2584141809e1dea08bc02b00d205a40ad81eb03c2008c2ed90190c0e05041ae8ce12652139400f86790d0610142fa811727150506103840527161ddc9b0406980d2023a041c123030d01a60f082f906da18ac0a0938b095a23641328751033e17fc01181cd0106071431881b500d20edc0b8414186da18ac17c81e103d605020e7c28b00dd00260048daa839b00246c84085801202120e4c00928e1071e004844080d3002403441ad801206b20e2c0091b290276004809c8387002439441bd80121c8a038c00900e102be00480ae836b002430d41b180124fa20d5c0090bbd069600485d4834700249f0419f80124e620cdc0091ae506660048c5a832f00245b7419580122fa20c7c0091a0106360048d88831300244e24187801228b20c2c009149106060048bf282f3002457d417180122c320b7c00916f5058e0048b8682c300245cc4155801236720a9c00919c505360048dec827300246de4133801232d2098c009197d04860048c1a823b0024501411980122aba088c00914ad040e0048ad681df002459040b38012279a04fc0091509026e0048ae48123002431f408f8012366200bc201002d021e0278531010d011642c801080530244091880280130024002808f06460114301806f033e4f8c36b8029001d023e0048635060e011600a800880532174943885f1022023c0984009801200a40228188811f159429d860b2795011610b8bb7008a217a014c1e3005100260048d92808b20a40224029805200240778caf001233ec0048b431b2500a610b832310be1e6c0cd8029001d01160048be3008a514465740298646219c39c885f042e20a404d8e39008900260478029013e00240f08d0319fa2edc42e928719fe003c2b286f4813f062410b832310be20a497e8cb3001e0c8c42f8811023a2fac4ee895b0a79023e047809f196d023e04f80b30d3e023c56c40b397d6027e5db885d250e217c41480290136027c05992fd042e0624004934e8167361c6098cb2813f04845db885f0f3620a401481110c4633b497e83e3042e06240598009001e19fc69383c9023632c4a2f8be480530c8c42f88290052085c97e812080530464191885f0ffa00a4037800f0a8e33d46ba8b43195100a60c481e3082a0c8c42f879b0b56003c081862300522fac56c8957196d00a6191811910d21d34433873910be04cc6548bab154232b4646845f1f4a043c04f80288267046409c8bdd17c22ef428981328273046419192750fb22aca090ccb317ce366c93a8ad4823303bc10b832310be20a497e879b074a172465941118b6a0464090832310ba053408881530272188c5cb87d9168104e60888b35029a0484088868b06521bc4191885d02a61e6c41481391686517c5cb8b7d099a33b20a9c3290d1609345aa8b3316262d4467a86f10d3605c209ccb1102722c8a0a6c009029a044609081cd022105365a38b71166a03aca23413996862c4a088cbbd17562fac1bd811114f504c642e8807250e217c40893cb0aca04c4166930a826312e40da930104aa14ea08cc5ab0425)))) (q (q (ReplayFast.packedGroup 6 0xf8c012816701130f8c818809102b618448c9407b80e2076a012c00900e2181411885bf010e01ac012806680ef025c05b403b83de01fc02f807b1ad500ae0f781e100fe017c4194025801200c401581e100fe009402f85951eda126434885030c02027401d846b0ac2161440e87fd00b601ce9329027012e270202dca650c4e2b7a01dc07f195a26fc182809e805700241b6802500be00c42ca8f6d03c2140c2fe82f9005619241ba923d00b6002431585fd0c02006c397814b1e0608f490c4025801200c40f0802502ce07542fe82f9005602f407a85db1e0601ca012c0090c0200242fe8009046248f4018816700be16547b6849900fe1a44329802525221dac9de809107c21c240e780c0804b0024118923d03b200c42ca929902ba05440b381e10d7e194c3249291025a00943b783bf007615f423f80ff03720b340df8089063a0d2c09f81a7022a1d2403b93e72062412497181f8811308c4948857d00fe017c128801f277a2034048809b0112088c0918b74813b078403f89c715620c1404e409f801201fc018850300be35ac3848278813b002403f80310a06017c060827915cd026e11881e110060242001c003001102468c8918f033e40c2047c0971e81022e1f9814b243902162068066810715742b28d8a80ff002430280090c0229ec02f8bdd001217f4041805f04d62f847b680310a0601fc004826b17c2017c7b683590062140c93288010e223dfc5f58069162d020e02f831917c501fe6058c0f00db1a942b081e680d30024018850300560dd4736406181d62dc202fc17d0011003600680e280bb103c033405b95ee39b45834057a64248f4905815b2421015681084ef20a90146028805520c6055c92440558282067c8334051a48641840b4923e808b4144909816902ae4834990920a807741448c6825d23e1006e11b8008801b1f2c0cf8202800b00242fe84108003002430280090dd61b9c161800d0c0200042b48679003600141fb84df209e16fc09e87ec800300241618601001a1b74360803b00360004002403b801217f42ab85530dba00c434384d9016a0594022400d80760024006800f0aa615bc01882c30dce17f4300874f046215740fa8009234e46bc0b481b52072000c8d6400d8012003c2a9856f05861b9c2fe86011332003411887090c32460201dc0090586003c2ab8553006200ec3138663091209343c889cb0abe045c176403b801216ac01882c3001e1b342a985450bfa07d40db80ab14f5001627084e51ff2006c01d8004809b2ae454a8b05221629fa01dc01501f61bac373865301a500160048e5f09ca3fe40028605001215a4357815900a10016004803b09ca138436e86c1000a02b201dc009003a138437586e71ff2397c00d803b0cee1abc28e8051254a0132028c009006200440f9841080771394270801b1ff21bac37386dd01a2028a00ec6050011006e004860500121fe4010801b09ca014401d85fd081d006e00485fd001201843fc805b01b6015400d801d0aa6155c00783f109be015c2b486e70dd60ad416786dd00624c84058864b0ade0b0c0a781f30202062c02e805f00da01fc2af806880ff15bc0048031019e15940eb810b052a0644878406d80da379c63d8afd028e3782036c56f0aba01a608b90f122ee0644874405f97c21574004803103d90176004856f006201745f089d513ca27644f4856121cd017600480310ade017c02e8a2e80bf26dc4f58a0d028e283a02ec0cf070227ba02bc0090d621b043f6403b80be017402b80110ca6036a00ac601001300240028068801300240c78069002a05540cb803b00da06340c3808b038d01b63018068807726440344023a0b6487c0cf9228801307840de80090076008c0e481cc804717dc011800f001201b400a856f03a2180c314807f0366103c0e2810301060d4c0e289990332049c0a14083824e48aa03fc06d042e04240de81a3032a082c06c406d801200ec0e281ab039a002401d80e080130024090807f17c2060404880a8801301fc036800900460244041821f013608240b1408380fe3db43f380910416054c65681c30d9d01fe0f7800880db00240f781710fce02447b681790d6e1b3a004c18f03360654004809100fe18ac1b881e31eda06c40aa806d026501fe004809100fe04240f180911eda023a03fc1b10a9a01fc7c680a9010901fe084809c80131f9c04881bd00fe066c0418009013e03bc05981110f7e039410f818882231b2433081710222141438740b3812205bc36480b281df05840d6910e816706f410280a90221027e09080b301de1b249aa809e810701fc0ca8015013a06f4041809103621efa004cbe1029a1b240c28163037a024400481370466074c0e6407f837a1f9c04881b100fe04e4094813080ff06c43f38195037a024408c86c50ffe01fc08e8e7a80ff02440de81951e2206c40ca862b037a024403f411983621f9c0ca862b037a024408c81e500ff05bc091837b034a01fa08cc1b1037a024408e8cad0d8a005417e81cd0636088c08c4209815205820ffc23b05e5024604881ab021202440d58015031a066c0ca808303fe04ca048c0050121081e2688f3b0471081609180e4840748ac8b185372449077e0ef91068107020c0cd416f82de04e2100c3030d4e083a0fed20b033e48320fac1350e1203042b380c683e3) (q (ReplayFast.packedGroup 6 0x1c07b804301f5004e03880130006010400c806301e64f0c0da800b008d006600a801f0032015200fc0b900a6004411a4019800618ac32a808d092a013c0b982ac802701c400c8111008248f401180150ca618ac324809d00aa09bc33c84a900260fcc42681c1016a4a440224019803e026c0849019002a0074038862b00b203f4027899f00320f54011401f8136007c1224023820e008a002c01d00ea001404e80e100c501d600280750ca6010203ac071000a002c0da811101e64f0c023c08108c24862002c005003f038404e4005802a001460a8ad91bde02740718c85273a37d2002cad9008e01d406b80c315b2005400e8005013a038c12889a7109a007c040810710f101d603a82530137038c04e407595b2011e003823b008e01d456c8015003a000c04e80e3174a320404d81270446060c598862b0caa1ecc2b19190808f011c00e864902220102023cad92522010c00a801d04d1010e00380470086175c916405580aa01840018041022604560da800b013a038c90c800505d20452089c60900ab018400a8071013a044433c80e30082193c91e81071332006c644884d209e00043fc9299028a08d40078055252205a456c856524550186038801d00c6018432487b3008248a4088806f0c12487a031c01d0ca6010408880f32786020490f802100de1dd2030c01d00c20444020923d0046193c04e80e3022e26643bb801b1912018c0008113016613d454b4061a476007402780030caa18ac0498c1700c1045e43789a710f1044608b8111007e07c49144117822e002c0979052822f487c0ad905a822b06d490c8493092248846ab857f1b1504460da817520b50436000863a820f041c82a81572431041e0a0816920a5040e0838103025e06d48314107a0ca491c0b4924c8207419c0ba924881b3030409180d881e3041c0818c5c802300d406292bd002a03e4078884d002101160828044821700040c98839097e1382084c07113910096012865e809b009402640af804a02ba055c0250155041e012810680fb00940d7400980fa0022082c0250f5900b601680088207009430f4101804a1dca07fce43001103ee01282a681eb009409a40ef86ae0022075c6c10011039635f800881c71ac400440e18d5e002206dc0251a3d03660128a0e81a7009461840d1804a2ae2060c02519e902f60128bbc816f009467e40b5804a0e62059c025073d02c60128bc4815b009453b40a9804a2f0a051c0251575027e3618008813b15a4004409b804a30fa048c0251a41022e28d80088113009454e40878a52002203dc06907e501e601889bc80e700c44f8406b804a20ac53b405b8062277a020c0090c0a010404392268083009400480730a6601ac003805b0a4601ec062846d0922124c05c923520b2122c90e804100f204148fb8177070618046b893771b1d01e603981bb00f1021e004805b00f6031405c9059042e01cc29183ff033e07ac0bf8e3e80f70024300800900b601cc2918e3f0b7e4af40b3806680f3054489d406b8012016c2fe80930bdd016e00486010012464c039852700f21c2403d905900d6002401280730a4e148c7b685031f3e3e8c043855b0b0219ec40e862100b61ff493285fd0e9e07a2043d23500ff158456c406b801200948c9807900f6416403985270e120a6c12e800723ee0b4417f882300d6030203dc16700e501e68c9807300f647dc03c816720b101e612e807880f7002403985fd05ea059c00480730a4601e414d8007049e00d49de805c80f300240398523011501ce00485fd246601e403d807320b101ee03c8005081e03148ea4079a44e48cc0b490590282182490e407382ae4c8490e406b8ac248d2034c523001100f629380088077000499083da806300ec5738025006200ec5fa86170012319c01e810d0bfa36da01ec0090f4e1e6c4da86011ad900ee5ee803b007a00ac0128cf50532017e2b2800e807b00ec565802519ea00e601c89b48077313c018c025001233d40188ae719b635ac34e8aa2806300240188cdb1ad500c6004801d022e18042fe8031142e207440f879b0ed2009408b8cf51ada00ec5fa869d175900ee1118957062a32ec09392aa806315846ba402b8012180456f402580120d640124029824e3eda012c009004a017c1358f6d0062140c014802b1ad612d4103402980121804004803d004a24ec02f826b1eda181403881e100fe00c4281803b096a00a43fd880700d61a942b0806909fa05b40938afe80d7271c6048ab080d300244039287004a017c1358f6d00e201fc018850300d21a942b083eb14ba29b42e6896a80770024038807f004a24ec02f826b1eda00ea01ec00903c201fc012893b00be09ac7b6860500e21e843998015005200ee5708ae715be01a413a8a648053002403f80310a0601ca012c0090c020024012860500e2078403f80310a06017c01d807b005200f41f193212322049c526813b1b5d00f6004803b00e218140188167007900a6004807f04d6017c014812a807b02248c7402980fe017c014403b801201c402f826b1eda18140f08231136238fc2df808712f201ac0ef803b00d21bf2012c0090c0a01c40f0807f00be0e8c1118025012208c44d88e3f06da021c17c8979220e414c23c91f3007a01e40034091801201fc1118605004a017c1f9918e804b002430280710062) (ReplayFast.packedGroup 5 0x1401e8071002a002c07c8005010e002c2588003000a0024005865303aa001c03480e301ae0034948824f09860322006c005010e01a4005801b0c2212640a580dd024e4862005c00502a20014043800903aa01a400584110036019a005c00301ae01f4016400982ce0012003c015000616fc00280e31e36005c04380691c7e103c0338151000600142df80e31e36005c329809303aa08c407c80070132039c004834700fa028402580248013093c781804b0201001e00182dd1dee0caa001c071000a021c0018007001202d4082801f0015002600a807b0009001e00880070006005400981d5000a008411885bf0c5603fc004800d0032019c7f78654803300443bb8c89130e19240598018801b003c002801500120bec02e8987045e45a40d0800c80430054002807b0022000c00a80132522194c00280e503aa019c066840e8027094c12880d70eee00d44268084800700140348087002a0fcc001804100460204010840f016a004a011c041018a2d7c208801381e2004a003c00500d200540088f6d00e2010c00380330046009c060805b006228dc0e58a3a804f00142818027060640540478036804f00142818be1004e1a94022809709aa1fec9438807000a140c9d98561005202c2022c2ef0151009e60a8c0f04761aac0938e7b06f206a2011c0331eda00142818073004e2f848878022804f01dc6408077004e025401b40339eda0014281807915b2013404b84d5100a1d1c0198be100d6398a003c04300e200447b680050a060114003804700f2013c029812317c202b41778ad880a727cc4e189c10d5a049c04b807f1b71013e4d98a74808f001c7b680050a06011c03980a7012e013c0298be100da2e92029c0970246043c4f989fb1012049c35288fa809f2e8409189f6808f08ec06f80bb0ac2011c17780b0808f0a6406c4045802204041294043810e001201bd34918e9009e4fa90151489008e0398ad9174a32040bd8076803f015c8284013a41601bc9064011807a0012005c1fd20a1001600e800b000a0152005c6530015001600880130016194c038923d013600140938015000608c401183f3109a0434128802715a500160058071247a48ac02f80048023163c005c071002a010400e81110086027433c80130022002c01b809b000a031c07a8381003e052c1f9920b243e0ba40da84112431010e02a80612786045201bc041003a004c08880110016026c0028015018e03d402f9413053202ac58e401181723ccc98f8b4b00a6004401b400ba32a06d400591912642463a00fc0010e82138c270855b02360f8c9038a7514b62a5c06a8a948027026c00e80128033))) (q (ReplayFast.packedGroup 4 0x35d2005c0050016317400686a3000e005c111800b01a62d3c610401780160014547400b803a1aac0038303096a0064052893a801300341b09438800f29ec05f8beb000a16ac00880bd00e22e6c8a588830eda0a1c5f2400383ee0192000c00501e2007400580b5000e0024000800309c213a433f86870196006a001c017190e001c00080b50006003c2b7808320d2493c0b4924a802f02d400b401b9092014200bc08b00e2163c08680cf090a042a005c0b500d201c400e803b0016040a008c071002200346c64011801a2b4c00680b70022003401c8be4802701c463e4011801a01c462b400d8c6200340028c58801b0a7c35186c90d220c0c00b859b001a0e0400d400d802e00340528631014500360038013002e0c0c31885cb096612d4060800109c6138425d84bd023600441f1803f1f76046c2cd86a30c6e16e400e8227043a049c0068f5d0db61e7c3cc819d0e2e50543c085dd03f60d94044401ba0020a8490383a90f8a13cca6e4019812e166c07684b507721b5c1fd40138026005e31880190476005c00a80da8033006400a80d080330e0418186910d461b2480092cd0542173c90384f329ba00ba00bc3810401004e2cd80e88007086c00140118292000a006c15f0005002e0b28002801303ac0014007813e000a002c0ef0007) (q (ReplayFast.packedGroup 3 0x47c15e8881001e000c2a484b70b3e0772000c00118c500660008dae802f00045704013800236da006c0090025002e0048071016d0026004800b015d002600a8005000e00240058017001a006462a40178016364a004c01b0016001c00b8ad9002a00240028a948013005445f80d1001a0a048a592ed11021e6c7ae8049023e003c0b584b70011006e002801b15b2002c0038015171e024412f8c808037002c00d801515a1006e00a801b0016001462a401b801a002c003830304763bcc057401986060e040ff4017800200ac005c0010016030400b800d000e1a8c00c8223169e32a200cc00100162b2a00bc00b0002) (ReplayFast.packedGroup 2 0x1d002a01c4003800b0012000c00c8013000a005c01c8000800700246cb8005000e002c004801100062bfc006830325364bb412b8ef28007001400880070016025c00180390012315a001c6c9000a001c0048a97118a0c0c88586a72536452c9768ef3024a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40391 : (runProg 6 (evenMask 217) (s40391,get4 s40391 0) p40391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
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
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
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
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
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
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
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
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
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
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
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
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s40391 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,Z6692,(R u1 Z4 1)⟩,⟨(R u1 Z828 1),(R (R Z4975 u93 93) u117 117),Z7705,(R u1 Z828 1)⟩,⟨(R u43 Z1767 43),(R Z5397 u90 90),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z5902,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R Z190 u84 84),Z3882,Z6884,(R Z190 u84 84)⟩,⟨Z1076,(R (R Z5083 u84 84) u90 90),Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R Z5498 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),Z6092,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4307 u90 90),Z7115,(R u1 Z392 1)⟩,⟨Z1235,(R (R Z5179 u84 84) u117 117),Z1235,Z1235⟩,⟨(R u43 Z2213 43),(R (R Z5606 u38 38) u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3319,Z6350,Z3319,Z3319⟩⟩,⟨⟨Z623,(R Z4587 u127 127),Z7498,Z623⟩,⟨Z1560,(R (R Z5288 u109 109) u117 117),Z1560,Z1560⟩,⟨(R Z2475 u64 64),(R (R (R (R Z5731 u38 38) u102 102) u109 109) u127 127),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3521,Z6512,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3762,(R Z6754 u28 28),(R u65 Z23 65)⟩,⟨Z877,(R (R Z5002 u38 38) u102 102),(R Z7745 u28 28),Z877⟩,⟨Z1827,(R (R (R Z5420 u38 38) u93 93) u102 102),Z1827,Z1827⟩,⟨Z2772,Z5976,Z2772,Z2772⟩⟩,⟨⟨Z294,(R Z4119 u127 127),(R Z6907 u28 28),Z294⟩,⟨Z1108,(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),Z1108,Z1108⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5527 u93 93),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3022 57),Z6136,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z457,(R Z4355 u117 117),(R Z7178 u28 28),Z457⟩,⟨Z1353,(R Z5206 u90 90),Z1353,Z1353⟩,⟨(R u76 Z2283 76),(R Z5642 u127 127),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3353,Z6382,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z682 80),(R Z4706 u127 127),Z7542,(R u80 Z682 80)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5322 u90 90),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2518 57),(R Z5762 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,(R Z6550 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3805,Z6815,(R u1 Z39 1)⟩,⟨Z940,(R Z5031 u109 109),Z7771,Z940⟩,⟨Z1853,(R (R Z5443 u38 38) u102 102),Z1853,Z1853⟩,⟨(R u120 Z2857 120),Z6014,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4166 u84 84),Z6978,(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R (R Z5130 u84 84) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),(R (R Z5550 u93 93) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z3106 116),(R Z6194 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4419 u93 93) u127 127),(R Z7256 u28 28),(R u76 Z520 76)⟩,⟨Z1378,(R (R Z5231 u93 93) u117 117),Z1378,Z1378⟩,⟨Z2320,(R Z5668 u117 117),Z2320,Z2320⟩,⟨Z3415,Z6424,Z3415,Z3415⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4915 u84 84),(R Z7592 u28 28),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1659,(R (R Z5344 u90 90) u109 109),Z1659,Z1659⟩,⟨(R u116 Z2590 116),(R Z5818 u109 109),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3613,Z6592,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,Z6848,(R u65 Z71 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5061 u84 84),Z7814,(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1895 u38 38),Z5467,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2944 57),Z6050,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4240 u117 117),Z7023,(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R Z5152 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2183,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2183,Z2183⟩,⟨(R u126 Z3204 126),Z6238,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z587 76),Z4506,(R Z7354 u28 28),(R u76 Z587 76)⟩,⟨Z1461,(R Z5257 u127 127),Z1461,Z1461⟩,⟨(R u43 Z2407 43),(R Z5698 u117 117),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3456,Z6464,Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z4945 u90 90),(R Z7646 u28 28),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u65 Z1704 65),(R (R (R Z5366 u38 38) u90 90) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2642 116),(R Z5842 u127 127),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3649,Z6644,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3718,Z6713,(R u1 Z10 1)⟩,⟨(R u65 Z845 65),(R (R Z4980 u38 38) u102 102),Z7727,(R u65 Z845 65)⟩,⟨Z1788,(R (R Z5402 u90 90) u127 127),Z1788,Z1788⟩,⟨Z2720,Z5922,Z2720,Z2720⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3886,Z6889,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R (R Z5088 u84 84) u93 93),Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R (R Z5505 u117 117) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2964 121),Z6104,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4318,(R Z7130 u28 28),(R u1 Z404 1)⟩,⟨(R u57 Z1248 57),(R (R Z5188 u84 84) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2245 43),Z5612,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3323,Z6358,Z3323,Z3323⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4646 u109 109) u127 127),Z7515,(R (R Z649 u93 93) u109 109)⟩,⟨Z1569,(R Z5297 u127 127),Z1569,Z1569⟩,⟨(R u80 Z2484 80),(R (R Z5736 u38 38) u102 102),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3527,Z6520,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,Z6761,(R u65 Z27 65)⟩,⟨Z887,(R (R Z5007 u38 38) u102 102),(R Z7750 u28 28),Z887⟩,⟨Z1836,(R Z5426 u93 93),Z1836,Z1836⟩,⟨(R u126 (R u120 Z2809 120) 126),Z5986,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4126 u84 84) u90 90),Z6926,(R Z298 u102 102)⟩,⟨Z1116,(R (R Z5109 u84 84) u93 93),Z1116,Z1116⟩,⟨(R u120 Z2064 120),(R (R (R Z5532 u38 38) u93 93) u102 102),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6150,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4371 u93 93),Z7211,(R Z462 u12 12)⟩,⟨Z1360,Z5212,Z1360,Z1360⟩,⟨(R u76 Z2288 76),(R Z5648 u117 117),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3372,Z6392,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4719 u117 117) u127 127),Z7554,(R u80 Z689 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5328 u90 90) u93 93),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z5768,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3575,(R Z6555 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,(R Z6829 u28 28),(R u1 Z43 1)⟩,⟨Z956,Z5040,Z7778,Z956⟩,⟨Z1857,Z5449,Z1857,Z1857⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6026,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4171 u84 84),(R Z6994 u28 28),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R (R Z5137 u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2145,Z2145⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6204,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4427 u38 38) u102 102),Z7265,(R u76 Z575 76)⟩,⟨Z1389,(R Z5239 u109 109),Z1389,Z1389⟩,⟨(R u62 Z2354 62),(R Z5681 u109 109),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3424,Z6432,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z745 71),(R Z4921 u90 90),Z7597,(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),(R Z5350 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,(R Z5823 u109 109),Z2611,Z2611⟩,⟨Z3618,Z6606,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3864,Z6853,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,(R Z5066 u84 84),Z7824,Z1038⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5481 u109 109),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z2948 57),(R Z6062 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4259 u90 90) u93 93),Z7031,(R u71 Z361 71)⟩,⟨Z1199,(R (R Z5165 u84 84) u109 109),Z1199,Z1199⟩,⟨Z2188,(R Z5590 u109 109),Z2188,Z2188⟩,⟨(R u126 Z3208 126),Z6252,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R (R Z4524 u38 38) u102 102) u109 109),(R Z7359 u28 28),(R u80 (R u76 Z591 76) 80)⟩,⟨(R Z1471 u30 30),(R (R Z5262 u38 38) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2417,(R (R (R Z5709 u38 38) u102 102) u109 109),Z2417,Z2417⟩,⟨Z3498,Z6476,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4951 u90 90) u127 127),Z7657,(R u80 Z800 80)⟩,⟨(R Z1737 u38 38),(R (R (R Z5371 u38 38) u90 90) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2647 116),(R Z5848 u117 117),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3661,Z6656,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R Z6738 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),Z4989,(R Z7736 u28 28),(R u65 Z853 65)⟩,⟨(R Z1816 u107 107),(R (R Z5408 u90 90) u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2729,Z5954,Z2729,Z2729⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4050 u84 84),Z6893,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1092,(R (R Z5094 u84 84) u109 109),Z1092,Z1092⟩,⟨(R u71 Z2021 71),(R (R Z5513 u93 93) u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6118,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4326 u38 38) u102 102),Z7147,(R u65 Z424 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5194 u90 90) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2253,(R Z5626 u109 109),Z2253,Z2253⟩,⟨Z3327,(R Z6364 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z657,Z4666,(R Z7524 u28 28),Z657⟩,⟨Z1579,Z5305,Z1579,Z1579⟩,⟨(R u80 Z2493 80),(R (R Z5741 u38 38) u102 102),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3546,(R Z6534 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,(R Z6796 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5013 u109 109),(R Z7758 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨Z1845,(R (R Z5432 u38 38) u102 102),Z1845,Z1845⟩,⟨Z2836,Z5996,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z308 7),(R Z4139 u84 84),Z6959,(R u7 Z308 7)⟩,⟨Z1125,(R (R (R Z5114 u84 84) u93 93) u127 127),Z1125,Z1125⟩,⟨(R Z2078 u102 102),(R (R (R Z5537 u38 38) u93 93) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z3048 121),Z6168,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4383 u93 93),Z7223,(R u76 Z479 76)⟩,⟨(R Z1365 u28 28),(R Z5221 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2304,(R (R Z5656 u38 38) u102 102),Z2304,Z2304⟩,⟨Z3380,Z6406,Z3380,Z3380⟩⟩,⟨⟨Z705,(R (R Z4905 u84 84) u90 90),(R Z7568 u28 28),Z705⟩,⟨Z1637,(R (R Z5333 u90 90) u93 93),Z1637,Z1637⟩,⟨Z2579,Z5777,Z2579,Z2579⟩,⟨Z3591,(R Z6566 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R Z6839 u28 28),(R u65 Z63 65)⟩,⟨(R Z967 u84 84),(R Z5046 u127 127),Z7793,(R Z967 u84 84)⟩,⟨(R u116 Z1863 116),(R (R (R Z5456 u38 38) u102 102) u109 109),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6031,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4184 u84 84),(R Z7000 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5142 u38 38) u84 84) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2159,(R Z5570 u93 93),Z2159,Z2159⟩,⟨(R u62 Z3181 62),Z6214,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4466 u127 127),Z7287,(R u80 (R u76 Z579 76) 80)⟩,⟨Z1393,(R Z5243 u117 117),Z1393,Z1393⟩,⟨(R u62 Z2367 62),(R (R Z5686 u109 109) u127 127),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3430,Z6440,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z751 71),(R Z4933 u117 117),Z7614,(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R (R Z5355 u90 90) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2629,(R (R Z5828 u109 109) u117 117),Z2629,Z2629⟩,⟨Z3633,Z6620,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3874,Z6860,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1047,(R Z5071 u84 84),Z7837,Z1047⟩,⟨(R u7 Z1984 7),(R Z5486 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2952 121),Z6072,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z4270 u38 38) u90 90) u102 102),Z7050,(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1207 u56 56),(R (R Z5170 u84 84) u109 109),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u43 Z2200 43),Z5596,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3230,Z6264,Z3230,Z3230⟩⟩,⟨⟨Z603,(R (R Z4535 u38 38) u102 102),Z7380,Z603⟩,⟨(R u126 Z1546 126),(R (R (R Z5267 u38 38) u102 102) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R (R Z5713 u38 38) u102 102) u117 117),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3505,Z6490,Z3505,Z3505⟩⟩,⟨⟨(R u80 Z804 80),Z4956,(R Z7688 u28 28),(R u80 Z804 80)⟩,⟨Z1758,(R Z5376 u90 90),Z1758,Z1758⟩,⟨Z2658,(R Z5858 u117 117),Z2658,Z2658⟩,⟨Z3670,Z6672,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3754,Z6744,(R u65 Z19 65)⟩,⟨Z866,Z4997,(R Z7741 u28 28),Z866⟩,⟨Z1820,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1820,Z1820⟩,⟨Z2738,Z5964,Z2738,Z2738⟩⟩,⟨⟨(R Z269 u38 38),Z4074,Z6897,(R Z269 u38 38)⟩,⟨Z1103,(R (R Z5098 u84 84) u117 117),Z1103,Z1103⟩,⟨Z2030,(R (R Z5520 u93 93) u127 127),Z2030,Z2030⟩,⟨Z3018,Z6128,Z3018,Z3018⟩⟩,⟨⟨Z436,Z4347,Z7155,Z436⟩,⟨(R Z1312 u28 28),(R Z5198 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2279,(R (R Z5631 u109 109) u127 127),Z2279,Z2279⟩,⟨Z3339,Z6374,Z3339,Z3339⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z4674,(R Z7530 u28 28),(R (R Z678 u16 16) u30 30)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5312 u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2507,(R (R (R Z5748 u38 38) u102 102) u117 117),Z2507,Z2507⟩,⟨Z3563,(R Z6544 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3789,Z6803,Z35⟩,⟨Z917,(R Z5017 u117 117),(R Z7763 u28 28),Z917⟩,⟨Z1849,Z5437,Z1849,Z1849⟩,⟨Z2842,Z6004,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z316 7),(R Z4150 u84 84),(R Z6972 u28 28),(R u7 Z316 7)⟩,⟨Z1129,(R Z5121 u84 84),Z1129,Z1129⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R Z5543 u93 93) u109 109),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6184,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4408 u93 93) u117 117),(R Z7250 u28 28),Z493⟩,⟨Z1373,(R (R Z5227 u93 93) u109 109),Z1373,Z1373⟩,⟨Z2313,(R (R Z5661 u38 38) u102 102),Z2313,Z2313⟩,⟨Z3386,(R Z6412 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z722 7),(R Z4909 u84 84),(R Z7588 u28 28),(R u7 Z722 7)⟩,⟨(R u80 Z1644 80),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2584 u52 52),(R Z5784 u117 117),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3596,Z6580,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3840,(R Z6843 u28 28),(R u65 Z67 65)⟩,⟨Z973,(R (R Z5057 u84 84) u90 90),Z7800,Z973⟩,⟨Z1885,(R (R (R Z5460 u38 38) u102 102) u117 117),Z1885,Z1885⟩,⟨(R u57 Z2939 57),Z6038,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4197 u93 93),Z7012,(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5147 u38 38) u84 84) u102 102) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2167,(R (R Z5577 u93 93) u117 117),Z2167,Z2167⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6222,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4486,(R Z7333 u28 28),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u76 Z1439 76),Z5251,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2396 u102 102) u109 109),(R Z5692 u127 127),(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3447,(R Z6454 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z4939 u90 90),Z7629,(R u80 (R u76 Z790 76) 80)⟩,⟨(R u65 Z1698 65),(R Z5361 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2634 u52 52),(R (R (R Z5834 u109 109) u117 117) u127 127),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3642,Z6634,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3878,Z6874,(R Z162 u12 12)⟩,⟨(R Z1072 u117 117),(R (R Z5076 u84 84) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),(R Z5490 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),Z6082,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4286 u90 90),Z7091,(R u80 (R u71 Z369 71) 80)⟩,⟨(R u120 Z1223 120),(R (R Z5174 u84 84) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u43 Z2207 43),(R (R Z5601 u38 38) u102 102),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R Z3234 u64 64),Z6278,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z615,Z4562,Z7396,Z615⟩,⟨Z1555,(R Z5273 u117 117),Z1555,Z1555⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z5726 u38 38) u102 102) u109 109),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3512,Z6500,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z817 1),(R Z4962 u117 117),(R Z7693 u28 28),(R u1 Z817 1)⟩,⟨Z1762,(R (R Z5392 u90 90) u109 109),Z1762,Z1762⟩,⟨(R u116 Z2694 116),(R (R Z5871 u117 117) u127 127),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3696,Z6680,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,Z6698,(R u1 Z5 1)⟩,⟨(R u1 Z830 1),(R Z4977 u93 93),Z7708,(R u1 Z830 1)⟩,⟨(R u43 Z1773 43),(R Z5398 u90 90),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z5906,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨Z194,Z3883,Z6885,Z194⟩,⟨Z1077,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1077,Z1077⟩,⟨(R u71 Z2007 71),(R Z5499 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),Z6098,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4310 u90 90) u127 127),(R Z7118 u28 28),(R u1 Z396 1)⟩,⟨(R u57 Z1239 57),(R Z5181 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,(R (R (R Z5607 u38 38) u102 102) u127 127),Z2242,Z2242⟩,⟨Z3320,Z6352,Z3320,Z3320⟩⟩,⟨⟨Z625,(R Z4623 u109 109),(R Z7502 u28 28),Z625⟩,⟨Z1563,Z5292,Z1563,Z1563⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z5732 u38 38) u102 102),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3522,Z6514,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3763,Z6757,(R u65 Z24 65)⟩,⟨Z879,(R (R (R Z5004 u38 38) u102 102) u109 109),(R Z7747 u28 28),Z879⟩,⟨Z1829,(R Z5421 u93 93),Z1829,Z1829⟩,⟨(R u62 Z2777 62),Z5978,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4121 u84 84),Z6911,(R Z295 u102 102)⟩,⟨Z1110,(R (R Z5105 u84 84) u93 93),Z1110,Z1110⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R Z5528 u93 93) u117 117),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z3029 57),Z6138,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z459,(R Z4356 u117 117),Z7202,Z459⟩,⟨Z1355,(R (R Z5207 u90 90) u127 127),Z1355,Z1355⟩,⟨(R u76 Z2284 76),(R Z5643 u117 117),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3355,Z6384,Z3355,Z3355⟩⟩,⟨⟨Z683,(R Z4707 u127 127),Z7547,Z683⟩,⟨Z1606,(R (R Z5323 u90 90) u117 117),Z1606,Z1606⟩,⟨(R u57 Z2521 57),(R Z5763 u109 109),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3570,(R Z6551 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3806,(R Z6819 u28 28),(R u1 Z40 1)⟩,⟨Z941,(R Z5034 u109 109),Z7772,Z941⟩,⟨(R u116 Z1854 116),(R Z5446 u109 109),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 Z2858 120),Z6016,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4168 u84 84),Z6979,(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z5133 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z5559 u93 93) u109 109),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u116 Z3117 116),(R Z6196 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4420 u93 93) u127 127),Z7258,(R u76 Z522 76)⟩,⟨Z1384,(R Z5233 u93 93),Z1384,Z1384⟩,⟨Z2321,Z5670,Z2321,Z2321⟩,⟨Z3417,Z6426,Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4916 u84 84),(R Z7593 u28 28),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1663 1),(R Z5346 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2598 116),(R (R Z5819 u109 109) u117 117),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3614,Z6598,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z6849,Z88⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5062 u38 38) u84 84) u102 102),Z7818,(R (R Z996 u28 28) u52 52)⟩,⟨Z1897,Z5468,Z1897,Z1897⟩,⟨(R u57 Z2945 57),Z6052,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4250 u127 127),Z7024,(R u7 Z340 7)⟩,⟨Z1177,(R (R Z5153 u84 84) u117 117),Z1177,Z1177⟩,⟨Z2185,(R (R Z5586 u93 93) u127 127),Z2185,Z2185⟩,⟨(R u126 Z3205 126),Z6240,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4510 u127 127),(R Z7355 u28 28),(R u76 Z588 76)⟩,⟨Z1464,(R (R Z5258 u38 38) u102 102),Z1464,Z1464⟩,⟨(R u43 Z2408 43),(R Z5701 u127 127),(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3458,Z6468,Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z4946 u90 90),(R Z7647 u28 28),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1712,(R (R (R Z5367 u38 38) u90 90) u102 102),Z1712,Z1712⟩,⟨(R u116 Z2643 116),(R Z5843 u117 117),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3651,Z6650,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,Z6724,(R u1 Z12 1)⟩,⟨(R u65 Z847 65),Z4981,(R Z7733 u28 28),(R u65 Z847 65)⟩,⟨(R Z1813 u107 107),(R Z5403 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2722,Z5930,Z2722,Z2722⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3903 u84 84),Z6890,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1083,(R Z5089 u84 84),Z1083,Z1083⟩,⟨(R u71 Z2016 71),(R Z5509 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6106,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),Z4319,(R Z7132 u28 28),(R u1 Z405 1)⟩,⟨(R u57 Z1250 57),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u43 Z2247 43),Z5615,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3324,Z6360,Z3324,Z3324⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4647 u109 109) u127 127),Z7518,(R (R Z650 u93 93) u109 109)⟩,⟨Z1574,Z5298,Z1574,Z1574⟩,⟨Z2485,(R (R (R Z5737 u38 38) u102 102) u127 127),Z2485,Z2485⟩,⟨Z3528,Z6522,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,(R Z6769 u28 28),(R u65 Z28 65)⟩,⟨Z897,(R (R (R Z5008 u38 38) u102 102) u117 117),(R Z7751 u28 28),Z897⟩,⟨(R Z1839 u52 52),(R (R Z5427 u93 93) u117 117),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z5988,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4130 u84 84),Z6929,(R u7 Z304 7)⟩,⟨Z1119,(R (R Z5110 u84 84) u93 93),Z1119,Z1119⟩,⟨(R u120 Z2073 120),(R (R (R (R Z5534 u38 38) u93 93) u102 102) u109 109),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3033 57),Z6152,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4374 u93 93),Z7216,(R Z464 u12 12)⟩,⟨Z1361,Z5216,Z1361,Z1361⟩,⟨(R Z2289 u107 107),(R (R Z5649 u117 117) u127 127),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3373,Z6398,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4720 u117 117) u127 127),Z7557,(R u80 Z692 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R (R Z5329 u38 38) u90 90) u93 93) u102 102),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2560,Z5772,Z2560,Z2560⟩,⟨Z3577,(R Z6558 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,Z6832,(R u1 Z44 1)⟩,⟨Z958,(R Z5041 u127 127),Z7779,Z958⟩,⟨(R u116 Z1858 116),(R Z5450 u117 117),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6028,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4172 u84 84),(R Z6995 u28 28),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,(R (R (R Z5565 u93 93) u109 109) u127 127),Z2151,Z2151⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6206,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z576 76),Z4431,Z7268,(R u76 Z576 76)⟩,⟨Z1390,Z5240,Z1390,Z1390⟩,⟨(R u62 Z2358 62),(R Z5682 u109 109),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3425,Z6434,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4926 u38 38) u102 102),Z7602,(R u71 Z746 71)⟩,⟨(R u1 Z1674 1),(R (R Z5351 u90 90) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2613,(R (R Z5824 u109 109) u117 117),Z2613,Z2613⟩,⟨Z3619,Z6610,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,Z6856,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,(R Z5067 u84 84),Z7827,Z1041⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5482 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2949 121),(R Z6064 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4263 u90 90),Z7035,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1203,(R (R Z5166 u84 84) u109 109),Z1203,Z1203⟩,⟨(R u43 Z2194 43),Z5591,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u126 Z3209 126),(R Z6254 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4526 u38 38) u102 102),(R Z7361 u28 28),(R u76 Z592 76)⟩,⟨(R Z1472 u30 30),(R (R Z5263 u38 38) u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u43 Z2420 43),(R (R Z5710 u38 38) u102 102),(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3500,Z6478,Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z4953,Z7663,(R u80 (R u76 Z801 76) 80)⟩,⟨Z1741,(R (R (R (R Z5372 u38 38) u90 90) u102 102) u127 127),Z1741,Z1741⟩,⟨(R u116 Z2648 116),(R (R Z5849 u117 117) u127 127),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3663,Z6658,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,Z6740,(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R (R Z4991 u38 38) u102 102),(R Z7737 u28 28),(R u65 Z854 65)⟩,⟨(R Z1817 u107 107),(R Z5410 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2731,Z5956,Z2731,Z2731⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4051 u84 84),Z6894,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1095,(R Z5095 u84 84),Z1095,Z1095⟩,⟨(R u71 Z2022 71),(R Z5515 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6120,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4327 u38 38) u102 102),Z7149,(R u65 Z428 65)⟩,⟨Z1296,(R Z5195 u90 90),Z1296,Z1296⟩,⟨Z2254,(R Z5627 u109 109),Z2254,Z2254⟩,⟨Z3328,Z6366,Z3328,Z3328⟩⟩,⟨⟨Z661,Z4667,(R Z7526 u28 28),Z661⟩,⟨Z1584,(R Z5306 u127 127),Z1584,Z1584⟩,⟨(R u80 Z2495 80),(R (R (R Z5742 u38 38) u102 102) u127 127),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3547,(R Z6536 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,Z6799,(R u65 Z32 65)⟩,⟨(R Z913 u84 84),Z5014,(R Z7759 u28 28),(R Z913 u84 84)⟩,⟨Z1846,Z5433,Z1846,Z1846⟩,⟨Z2837,Z5998,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z309 7),(R Z4142 u84 84),(R Z6961 u28 28),(R u7 Z309 7)⟩,⟨Z1126,(R (R (R Z5116 u38 38) u84 84) u102 102),Z1126,Z1126⟩,⟨Z2083,(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),Z2083,Z2083⟩,⟨(R u121 Z3059 121),Z6172,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4390 u93 93) u109 109),Z7224,(R u76 Z481 76)⟩,⟨Z1368,(R Z5222 u93 93),Z1368,Z1368⟩,⟨Z2306,(R (R Z5657 u38 38) u102 102),Z2306,Z2306⟩,⟨Z3382,Z6408,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),(R Z4906 u84 84),(R Z7578 u28 28),(R u7 Z716 7)⟩,⟨(R u80 Z1638 80),(R (R Z5334 u90 90) u93 93),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2581 u52 52),(R Z5778 u127 127),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3593,(R Z6568 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R Z6840 u28 28),(R u65 Z64 65)⟩,⟨(R Z968 u84 84),(R Z5050 u127 127),Z7795,(R Z968 u84 84)⟩,⟨(R u116 Z1864 116),(R (R Z5457 u38 38) u102 102),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6032,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4186 u84 84) u127 127),Z7001,(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5143 u38 38) u84 84) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2161,(R (R Z5571 u93 93) u127 127),Z2161,Z2161⟩,⟨(R u62 Z3182 62),Z6216,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4467 u127 127),Z7314,(R u76 Z580 76)⟩,⟨(R u76 Z1426 76),Z5245,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2386 126),Z5687,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,Z6446,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z4935,Z7615,(R u80 (R u76 Z785 76) 80)⟩,⟨(R u65 Z1692 65),(R Z5356 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2630,(R Z5830 u109 109),Z2630,Z2630⟩,⟨Z3637,Z6626,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,Z6864,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,(R (R Z5072 u84 84) u127 127),Z7843,Z1049⟩,⟨(R u7 Z1986 7),(R (R Z5487 u109 109) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),Z6074,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4271 u38 38) u90 90) u102 102),(R Z7085 u28 28),(R u71 Z366 71)⟩,⟨(R Z1208 u56 56),(R (R (R Z5171 u84 84) u109 109) u127 127),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u43 Z2202 43),(R Z5597 u127 127),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3231,Z6268,Z3231,Z3231⟩⟩,⟨⟨Z606,(R (R (R Z4539 u38 38) u102 102) u117 117),Z7385,Z606⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5269 u109 109),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R Z5715 u38 38) u102 102),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3506,Z6492,Z3506,Z3506⟩⟩,⟨⟨(R u80 Z808 80),Z4959,(R Z7689 u28 28),(R u80 Z808 80)⟩,⟨(R Z1759 u102 102),(R Z5380 u90 90),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2659,(R (R Z5859 u117 117) u127 127),Z2659,Z2659⟩,⟨Z3689,Z6674,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,Z6750,(R u65 Z20 65)⟩,⟨Z868,(R Z4998 u117 117),(R Z7742 u28 28),Z868⟩,⟨Z1822,(R (R Z5417 u90 90) u127 127),Z1822,Z1822⟩,⟨Z2740,Z5966,Z2740,Z2740⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4079 u38 38) u102 102),Z6898,(R Z270 u38 38)⟩,⟨Z1104,(R (R Z5101 u84 84) u127 127),Z1104,Z1104⟩,⟨Z2035,(R (R (R Z5521 u38 38) u93 93) u102 102),Z2035,Z2035⟩,⟨(R u57 Z3019 57),(R Z6130 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z440,Z4350,Z7160,Z440⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5201 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2280,Z5633,Z2280,Z2280⟩,⟨Z3341,Z6376,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z679 80),Z4687,Z7531,(R u80 Z679 80)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5316 u38 38) u90 90) u102 102),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u57 Z2509 57),(R (R (R (R Z5749 u38 38) u102 102) u117 117) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,(R Z6546 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3792,(R Z6808 u28 28),(R u1 Z36 1)⟩,⟨Z926,(R Z5020 u127 127),(R Z7765 u28 28),Z926⟩,⟨(R u116 Z1850 116),Z5438,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2848 u56 56),Z6008,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4162 u84 84),Z6973,(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R (R Z5123 u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z5546 u93 93),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6188,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u43 Z509 43),(R Z4414 u93 93),(R Z7252 u28 28),(R u43 Z509 43)⟩,⟨Z1374,(R Z5228 u93 93),Z1374,Z1374⟩,⟨Z2316,(R (R (R Z5662 u38 38) u102 102) u127 127),Z2316,Z2316⟩,⟨Z3388,Z6416,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4910 u38 38) u84 84) u102 102),(R Z7589 u28 28),(R u7 Z723 7)⟩,⟨(R u80 Z1646 80),(R Z5340 u90 90),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2585,(R (R Z5785 u117 117) u127 127),Z2585,Z2585⟩,⟨Z3609,Z6584,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R Z6844 u28 28),(R u65 Z68 65)⟩,⟨Z976,(R Z5058 u84 84),Z7808,Z976⟩,⟨Z1888,(R (R Z5462 u38 38) u102 102),Z1888,Z1888⟩,⟨(R u57 Z2940 57),Z6040,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,(R Z4199 u93 93),Z7016,Z334⟩,⟨(R u71 Z1171 71),(R (R Z5149 u84 84) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2173,(R Z5579 u93 93),Z2173,Z2173⟩,⟨(R u126 Z3197 126),Z6224,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4490,Z7334,(R u80 (R u76 Z584 76) 80)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5253,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2401,Z5693,Z2401,Z2401⟩,⟨Z3451,(R Z6456 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z4940 u90 90),(R Z7633 u28 28),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u65 Z1700 65),(R (R Z5362 u90 90) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2635 u52 52),(R (R Z5837 u109 109) u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3644,Z6636,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3879,Z6875,(R Z163 u12 12)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R Z5493 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),Z6084,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4290 u90 90),(R Z7097 u28 28),(R u71 Z370 71)⟩,⟨(R u120 Z1224 120),(R Z5176 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u43 Z2208 43),(R (R Z5602 u38 38) u102 102),(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨(R Z3235 u64 64),Z6280,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z618,Z4570,(R Z7491 u28 28),Z618⟩,⟨Z1557,Z5275,Z1557,Z1557⟩,⟨Z2454,(R (R (R Z5727 u38 38) u102 102) u109 109),Z2454,Z2454⟩,⟨Z3515,Z6502,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z823 1),(R Z4965 u127 127),(R Z7694 u28 28),(R u1 Z823 1)⟩,⟨(R Z1763 u102 102),(R (R (R Z5393 u90 90) u109 109) u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2695 116),Z5878,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3707,Z6686,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,Z6700,(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R (R Z4978 u93 93) u127 127),Z7714,(R u65 Z840 65)⟩,⟨(R u43 Z1779 43),(R (R Z5399 u90 90) u117 117),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z5910,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3884,Z6887,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R (R Z5086 u84 84) u90 90),Z1079,Z1079⟩,⟨(R u71 Z2010 71),(R Z5502 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2962 121),Z6100,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4311 u90 90) u127 127),Z7121,(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R (R Z5182 u84 84) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 Z2243 43),Z5610,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3321,Z6354,Z3321,Z3321⟩⟩,⟨⟨(R Z646 u93 93),(R Z4630 u109 109),(R Z7512 u28 28),(R Z646 u93 93)⟩,⟨Z1566,Z5293,Z1566,Z1566⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z5733 u38 38) u102 102),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3524,Z6516,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3764,Z6759,(R u65 Z25 65)⟩,⟨Z882,(R (R Z5005 u38 38) u102 102),(R Z7748 u28 28),Z882⟩,⟨Z1831,(R (R Z5423 u93 93) u109 109),Z1831,Z1831⟩,⟨(R u62 Z2781 62),Z5980,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4123 u84 84),Z6920,(R Z296 u102 102)⟩,⟨Z1113,(R (R (R Z5107 u84 84) u93 93) u109 109),Z1113,Z1113⟩,⟨(R Z2055 u56 56),(R Z5530 u93 93),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6144,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z460,(R Z4366 u127 127),Z7204,Z460⟩,⟨Z1358,Z5210,Z1358,Z1358⟩,⟨(R u76 Z2286 76),Z5645,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3357,Z6386,Z3357,Z3357⟩⟩,⟨⟨Z686,(R Z4715 u117 117),Z7548,Z686⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R Z5326 u90 90) u127 127),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R u57 Z2522 57),(R Z5766 u109 109),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3572,(R Z6552 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3809,Z6822,(R u1 Z41 1)⟩,⟨Z942,Z5036,Z7775,Z942⟩,⟨Z1855,Z5447,Z1855,Z1855⟩,⟨(R (R Z2877 u117 117) u127 127),Z6018,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4169 u84 84),(R Z6982 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R (R Z5134 u84 84) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,(R (R Z5560 u93 93) u109 109),Z2136,Z2136⟩,⟨(R Z3120 u128 128),Z6200,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z545 u107 107),Z4422,Z7261,(R Z545 u107 107)⟩,⟨Z1385,(R (R Z5234 u93 93) u127 127),Z1385,Z1385⟩,⟨Z2348,(R Z5671 u127 127),Z2348,Z2348⟩,⟨Z3418,Z6428,Z3418,Z3418⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4919 u84 84),(R Z7594 u28 28),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1666 1),(R Z5347 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2599 116),(R Z5821 u109 109),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3615,Z6600,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,Z6851,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R Z5063 u84 84),Z7820,Z1023⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5469 u117 117),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z2946 57),Z6056,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4251 u127 127),Z7026,(R u7 Z341 7)⟩,⟨Z1182,(R Z5155 u84 84),Z1182,Z1182⟩,⟨Z2186,(R (R Z5587 u38 38) u102 102),Z2186,Z2186⟩,⟨(R u126 Z3206 126),Z6244,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z4511 u127 127),(R Z7356 u28 28),(R u80 (R u76 Z589 76) 80)⟩,⟨(R Z1469 u30 30),(R (R (R Z5260 u38 38) u102 102) u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u43 Z2413 43),(R (R Z5704 u117 117) u127 127),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3488,Z6472,Z3488,Z3488⟩⟩,⟨⟨(R u80 Z798 80),(R Z4947 u90 90),(R Z7649 u28 28),(R u80 Z798 80)⟩,⟨Z1726,(R (R (R Z5368 u38 38) u90 90) u102 102),Z1726,Z1726⟩,⟨(R u116 Z2645 116),Z5845,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3656,Z6652,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3722,Z6727,(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z4985,(R Z7734 u28 28),(R u65 Z849 65)⟩,⟨Z1814,(R Z5406 u90 90),Z1814,Z1814⟩,⟨Z2723,Z5942,Z2723,Z2723⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3915,(R Z6891 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R Z5090 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6108,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4322,(R Z7134 u28 28),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R (R Z5192 u84 84) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u43 Z2248 43),(R Z5616 u127 127),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3325,(R Z6362 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4648 u109 109) u127 127),(R Z7522 u28 28),(R (R Z651 u93 93) u109 109)⟩,⟨Z1577,Z5301,Z1577,Z1577⟩,⟨(R u80 Z2487 80),(R (R Z5738 u38 38) u102 102),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3531,Z6524,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,Z6772,(R u65 Z29 65)⟩,⟨Z909,(R (R Z5010 u38 38) u102 102),(R Z7753 u28 28),Z909⟩,⟨(R Z1842 u52 52),(R (R Z5430 u93 93) u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 Z2816 126),(R Z5990 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4131 u84 84),Z6931,(R u7 Z305 7)⟩,⟨Z1123,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1123,Z1123⟩,⟨(R u120 Z2075 120),(R (R (R Z5535 u38 38) u93 93) u102 102),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6154,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4375 u93 93),(R Z7217 u28 28),(R u76 Z467 76)⟩,⟨(R Z1363 u28 28),Z5217,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2297,(R (R Z5653 u38 38) u102 102),Z2297,Z2297⟩,⟨Z3375,Z6400,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z693 80),(R Z4730 u127 127),Z7558,(R u80 Z693 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5330 u90 90) u93 93),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2567,(R Z5773 u127 127),Z2567,Z2567⟩,⟨Z3579,(R Z6559 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,Z6835,(R u1 Z45 1)⟩,⟨(R Z964 u84 84),Z5042,Z7787,(R Z964 u84 84)⟩,⟨(R u116 Z1860 116),(R Z5453 u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 Z2914 120),Z6029,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4176 u84 84) u117 117),(R Z6996 u28 28),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5140 u38 38) u84 84) u102 102) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2154,(R Z5567 u93 93),Z2154,Z2154⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6208,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4442,Z7274,(R u80 (R u76 Z577 76) 80)⟩,⟨Z1391,Z5241,Z1391,Z1391⟩,⟨(R u62 Z2360 62),(R (R Z5683 u109 109) u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3427,Z6436,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z748 71),Z4927,Z7608,(R u71 Z748 71)⟩,⟨(R u1 Z1677 1),(R (R (R Z5352 u38 38) u90 90) u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2625,(R Z5826 u109 109),Z2625,Z2625⟩,⟨Z3620,Z6614,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,Z6858,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R Z5068 u84 84),Z7829,Z1044⟩,⟨Z1977,(R Z5483 u109 109),Z1977,Z1977⟩,⟨(R u121 Z2950 121),Z6068,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4266 u90 90),Z7046,(R u71 Z363 71)⟩,⟨(R Z1205 u56 56),(R (R Z5167 u84 84) u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u43 Z2196 43),Z5593,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6256 u28 28),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4527 u38 38) u102 102),Z7364,(R u76 Z596 76)⟩,⟨(R u126 Z1541 126),(R (R (R Z5264 u38 38) u102 102) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2425,(R (R Z5711 u38 38) u102 102),Z2425,Z2425⟩,⟨Z3501,Z6480,Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4954,Z7669,(R u80 (R u76 Z802 76) 80)⟩,⟨Z1746,(R (R Z5374 u90 90) u109 109),Z1746,Z1746⟩,⟨(R u116 Z2649 116),(R Z5852 u127 127),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3665,Z6660,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,Z6741,(R u1 Z17 1)⟩,⟨(R u65 Z856 65),Z4995,(R Z7738 u28 28),(R u65 Z856 65)⟩,⟨Z1818,(R (R Z5411 u90 90) u127 127),Z1818,Z1818⟩,⟨Z2732,Z5960,Z2732,Z2732⟩⟩,⟨⟨Z247,(R Z4067 u93 93),Z6895,Z247⟩,⟨(R Z1101 u30 30),(R Z5096 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2023 71),(R Z5516 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6122,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4330,Z7153,(R u65 Z430 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5196 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2256,(R (R Z5628 u109 109) u117 117),Z2256,Z2256⟩,⟨Z3333,Z6368,Z3333,Z3333⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4670 u127 127),(R Z7527 u28 28),(R (R Z675 u16 16) u30 30)⟩,⟨Z1585,(R Z5308 u117 117),Z1585,Z1585⟩,⟨(R u80 Z2498 80),(R (R Z5745 u38 38) u102 102),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3550,(R Z6538 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,Z6801,(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5015,(R Z7760 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨(R u116 Z1847 116),(R Z5435 u109 109),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2838,Z6000,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4146 u38 38) u84 84) u102 102),Z6965,(R u7 Z314 7)⟩,⟨Z1127,(R (R Z5119 u84 84) u109 109),Z1127,Z1127⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R (R Z5540 u38 38) u93 93) u102 102),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3071,Z6180,Z3071,Z3071⟩⟩,⟨⟨Z484,(R (R Z4392 u93 93) u109 109),(R Z7238 u28 28),Z484⟩,⟨Z1369,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1369,Z1369⟩,⟨Z2308,(R (R Z5658 u38 38) u102 102),Z2308,Z2308⟩,⟨Z3384,(R Z6410 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4907 u84 84) u93 93),Z7581,(R u7 Z719 7)⟩,⟨(R u80 Z1640 80),(R (R Z5335 u90 90) u93 93),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2582 u52 52),Z5781,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3594,Z6572,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R Z6841 u28 28),(R u65 Z65 65)⟩,⟨Z969,(R (R Z5053 u117 117) u127 127),Z7798,Z969⟩,⟨Z1866,(R (R Z5458 u38 38) u102 102),Z1866,Z1866⟩,⟨(R (R u120 Z2928 120) u128 128),Z6034,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4187 u84 84) u127 127),Z7003,(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5144 u38 38) u84 84) u102 102) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2162,(R (R Z5573 u93 93) u117 117),Z2162,Z2162⟩,⟨(R u62 Z3188 62),Z6218,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4470 u38 38) u102 102),(R Z7322 u28 28),(R u76 Z581 76)⟩,⟨Z1427,(R Z5246 u127 127),Z1427,Z1427⟩,⟨(R u126 Z2390 126),(R Z5689 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3445,Z6448,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z787 80),(R Z4937 u90 90),Z7623,(R u80 Z787 80)⟩,⟨(R u65 Z1694 65),(R Z5357 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2631,(R (R Z5831 u109 109) u127 127),Z2631,Z2631⟩,⟨Z3639,Z6628,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z141,Z3876,Z6865,Z141⟩,⟨Z1050,(R (R Z5073 u84 84) u90 90),Z7845,Z1050⟩,⟨(R u7 Z1987 7),Z5488,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2954 121),Z6076,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4274 u90 90),Z7088,(R u71 Z367 71)⟩,⟨(R u120 Z1212 120),(R Z5172 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u43 Z2204 43),(R (R Z5598 u38 38) u102 102),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R Z3232 u64 64),Z6272,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z609,(R (R Z4546 u38 38) u102 102),Z7388,Z609⟩,⟨Z1553,Z5271,Z1553,Z1553⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R (R Z5716 u38 38) u102 102) u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3509,(R Z6494 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z811,Z4960,(R Z7690 u28 28),Z811⟩,⟨(R Z1760 u102 102),(R (R Z5381 u90 90) u127 127),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2665,(R (R Z5865 u117 117) u127 127),Z2665,Z2665⟩,⟨Z3690,Z6676,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,Z6751,(R u65 Z21 65)⟩,⟨Z873,Z5000,(R Z7743 u28 28),Z873⟩,⟨Z1823,(R Z5418 u93 93),Z1823,Z1823⟩,⟨Z2741,Z5968,Z2741,Z2741⟩⟩,⟨⟨Z287,(R Z4091 u109 109),Z6900,Z287⟩,⟨Z1105,(R (R Z5102 u84 84) u93 93),Z1105,Z1105⟩,⟨Z2048,(R Z5522 u93 93),Z2048,Z2048⟩,⟨(R u57 Z3020 57),(R Z6132 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z446,(R Z4353 u117 117),Z7163,Z446⟩,⟨Z1341,(R Z5202 u90 90),Z1341,Z1341⟩,⟨(R u76 Z2281 76),Z5636,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3351,Z6378,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z680 80),(R Z4691 u127 127),Z7539,(R u80 Z680 80)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5319 u90 90) u109 109),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u57 Z2512 57),(R (R (R Z5752 u38 38) u102 102) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,(R Z6548 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3801,Z6811,(R u1 Z37 1)⟩,⟨Z935,(R Z5029 u109 109),(R Z7767 u28 28),Z935⟩,⟨Z1851,(R Z5439 u117 117),Z1851,Z1851⟩,⟨(R Z2849 u56 56),Z6010,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4163 u84 84),Z6975,(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R (R Z5126 u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R (R Z5547 u93 93) u117 117),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6190,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u43 Z512 43),(R Z4415 u93 93),(R Z7253 u28 28),(R u43 Z512 43)⟩,⟨Z1375,(R Z5229 u93 93),Z1375,Z1375⟩,⟨Z2318,Z5665,Z2318,Z2318⟩,⟨Z3390,Z6418,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z725 7),(R Z4911 u84 84),(R Z7590 u28 28),(R u7 Z725 7)⟩,⟨(R u80 Z1649 80),(R (R (R Z5341 u38 38) u90 90) u102 102),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2586 u52 52),(R Z5788 u127 127),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3610,Z6586,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R Z6845 u28 28),(R u65 Z69 65)⟩,⟨Z982,(R (R Z5059 u84 84) u93 93),Z7809,Z982⟩,⟨(R Z1893 u38 38),(R (R (R Z5463 u38 38) u102 102) u127 127),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2941 57),Z6046,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4203,Z7018,(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z5150 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2177,(R (R Z5580 u93 93) u127 127),Z2177,Z2177⟩,⟨(R u126 Z3198 126),Z6230,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4494,Z7337,(R u80 (R u76 Z585 76) 80)⟩,⟨Z1458,(R Z5254 u117 117),Z1458,Z1458⟩,⟨(R u43 Z2402 43),Z5696,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3452,Z6460,Z3452,Z3452⟩⟩,⟨⟨(R u80 Z794 80),(R (R (R Z4941 u38 38) u90 90) u102 102),(R Z7644 u28 28),(R u80 Z794 80)⟩,⟨(R u65 Z1701 65),(R (R (R Z5363 u38 38) u90 90) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2637 u52 52),Z5838,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3645,Z6638,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z164,Z3880,Z6878,Z164⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5081 u84 84) u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),Z5494,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2958 121),Z6086,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z387,(R Z4291 u90 90),Z7100,Z387⟩,⟨(R u120 Z1228 120),(R (R Z5177 u84 84) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u43 Z2210 43),(R (R Z5603 u38 38) u102 102),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3317,Z6284,Z3317,Z3317⟩⟩,⟨⟨Z620,Z4582,Z7494,Z620⟩,⟨Z1558,(R Z5276 u127 127),Z1558,Z1558⟩,⟨Z2456,(R (R (R (R Z5728 u38 38) u102 102) u109 109) u117 117),Z2456,Z2456⟩,⟨Z3517,Z6506,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4968 u38 38) u93 93) u102 102),(R Z7696 u28 28),(R u1 Z825 1)⟩,⟨(R Z1764 u102 102),(R (R Z5395 u90 90) u109 109),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z5890,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3708,Z6688,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,Z6708,(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z4979,Z7723,(R u65 Z843 65)⟩,⟨(R u43 Z1782 43),(R Z5401 u90 90),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z5918,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3885,Z6888,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1080,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1080,Z1080⟩,⟨(R u71 Z2012 71),(R Z5504 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),Z6102,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4315 u93 93),(R Z7129 u28 28),(R u1 Z401 1)⟩,⟨(R u57 Z1245 57),(R (R Z5186 u84 84) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u43 Z2244 43),Z5611,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3322,Z6356,Z3322,Z3322⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4636 u109 109) u117 117),Z7514,(R Z647 u109 109)⟩,⟨Z1568,Z5296,Z1568,Z1568⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R (R Z5734 u38 38) u102 102) u117 117),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3525,Z6518,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3775,Z6760,(R u65 Z26 65)⟩,⟨Z884,(R (R Z5006 u38 38) u102 102),(R Z7749 u28 28),Z884⟩,⟨Z1833,(R Z5425 u93 93),Z1833,Z1833⟩,⟨(R u62 Z2790 62),Z5984,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4124 u84 84),Z6923,(R Z297 u102 102)⟩,⟨Z1114,(R (R Z5108 u84 84) u93 93),Z1114,Z1114⟩,⟨(R u120 Z2062 120),(R (R Z5531 u93 93) u127 127),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3031 57),Z6148,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4367 u127 127),(R Z7205 u28 28),(R Z461 u12 12)⟩,⟨Z1359,(R (R Z5211 u38 38) u102 102),Z1359,Z1359⟩,⟨(R u76 Z2287 76),(R Z5646 u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3359,Z6390,Z3359,Z3359⟩⟩,⟨⟨Z687,(R (R Z4718 u117 117) u127 127),Z7549,Z687⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5327 u90 90) u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R (R Z5767 u109 109) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3574,(R Z6554 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,Z6825,(R u1 Z42 1)⟩,⟨Z943,Z5037,Z7777,Z943⟩,⟨(R u116 Z1856 116),Z5448,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6020,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4170 u84 84),(R Z6992 u28 28),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R Z5136 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2141,(R (R Z5561 u93 93) u109 109),Z2141,Z2141⟩,⟨Z3124,Z6202,Z3124,Z3124⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z4426 u38 38) u102 102),Z7262,(R u80 (R u76 Z573 76) 80)⟩,⟨Z1388,(R (R Z5236 u38 38) u102 102),Z1388,Z1388⟩,⟨(R u62 Z2351 62),(R Z5680 u109 109),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3422,Z6430,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4920 u84 84) u127 127),(R Z7596 u28 28),(R u71 Z742 71)⟩,⟨(R u1 Z1668 1),(R (R Z5348 u90 90) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2602 116),(R (R Z5822 u109 109) u127 127),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3616,Z6602,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3863,Z6852,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R (R Z5065 u84 84) u109 109),Z7823,Z1032⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5472 u127 127),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z2947 57),Z6060,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4255 u90 90),Z7027,(R u7 Z344 7)⟩,⟨Z1193,(R (R Z5156 u84 84) u127 127),Z1193,Z1193⟩,⟨Z2187,Z5588,Z2187,Z2187⟩,⟨(R u126 Z3207 126),Z6248,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R (R Z4523 u38 38) u102 102) u109 109),(R Z7357 u28 28),(R u80 (R u76 Z590 76) 80)⟩,⟨(R Z1470 u30 30),(R (R Z5261 u38 38) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2415,(R Z5707 u127 127),Z2415,Z2415⟩,⟨Z3495,Z6474,Z3495,Z3495⟩⟩,⟨⟨(R u80 Z799 80),(R Z4950 u90 90),(R Z7651 u28 28),(R u80 Z799 80)⟩,⟨(R Z1734 u38 38),(R (R (R (R Z5369 u38 38) u90 90) u102 102) u117 117),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2646 116),(R Z5846 u127 127),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3658,Z6654,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,Z6731,(R u1 Z14 1)⟩,⟨(R u65 Z851 65),Z4986,(R Z7735 u28 28),(R u65 Z851 65)⟩,⟨(R Z1815 u107 107),(R (R Z5407 u90 90) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2726,Z5950,Z2726,Z2726⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3927,Z6892,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1089,(R (R (R Z5091 u38 38) u84 84) u102 102),Z1089,Z1089⟩,⟨(R u71 Z2019 71),(R Z5511 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6114,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4325 u38 38) u102 102),Z7145,(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R Z5193 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u43 Z2250 43),(R Z5625 u109 109),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3326,(R Z6363 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z652,Z4654,(R Z7523 u28 28),Z652⟩,⟨Z1578,(R Z5302 u127 127),Z1578,Z1578⟩,⟨(R u80 Z2489 80),(R (R (R Z5739 u38 38) u102 102) u117 117),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3545,Z6532,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,Z6775,(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5011 u38 38) u102 102) u127 127),(R Z7754 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1844 u52 52),Z5431,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2825,(R Z5992 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4135 u84 84) u93 93),(R Z6949 u28 28),(R u7 Z306 7)⟩,⟨Z1124,(R (R Z5113 u84 84) u93 93),Z1124,Z1124⟩,⟨(R u120 Z2076 120),(R (R (R Z5536 u38 38) u93 93) u102 102),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3046 121),Z6160,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z4379 u38 38) u93 93) u102 102),Z7222,(R u76 Z470 76)⟩,⟨(R Z1364 u28 28),(R Z5218 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2299,(R (R (R Z5655 u38 38) u102 102) u109 109),Z2299,Z2299⟩,⟨Z3378,Z6404,Z3378,Z3378⟩⟩,⟨⟨Z703,(R Z4904 u84 84),Z7561,Z703⟩,⟨(R u80 Z1635 80),(R (R (R Z5332 u90 90) u93 93) u109 109),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2570,Z5774,Z2570,Z2570⟩,⟨Z3589,(R Z6560 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,Z6836,(R u65 Z62 65)⟩,⟨(R Z966 u84 84),Z5045,Z7791,(R Z966 u84 84)⟩,⟨(R u116 Z1861 116),(R (R Z5454 u38 38) u102 102),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6030,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4182 u84 84),(R Z6997 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2157,(R (R Z5568 u93 93) u117 117),Z2157,Z2157⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6212,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4443,Z7283,(R u80 (R u76 Z578 76) 80)⟩,⟨Z1392,Z5242,Z1392,Z1392⟩,⟨(R u62 Z2364 62),(R Z5685 u109 109),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3428,Z6438,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z749 71),Z4931,Z7613,(R u71 Z749 71)⟩,⟨(R u1 Z1678 1),(R Z5353 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2626,(R (R Z5827 u109 109) u127 127),Z2626,Z2626⟩,⟨Z3632,Z6618,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3873,Z6859,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R (R Z5069 u84 84) u117 117),Z7834,Z1046⟩,⟨(R u7 Z1981 7),(R (R Z5484 u109 109) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),Z6070,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4267 u90 90),Z7049,(R u71 Z364 71)⟩,⟨(R Z1206 u56 56),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u43 Z2198 43),(R Z5594 u117 117),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3229,Z6260,Z3229,Z3229⟩⟩,⟨⟨Z599,(R (R Z4531 u38 38) u102 102),Z7379,Z599⟩,⟨(R u126 Z1542 126),(R (R Z5266 u38 38) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R Z5712 u38 38) u102 102),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3503,Z6484,Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z4955 u38 38) u102 102),Z7686,(R u80 (R u76 Z803 76) 80)⟩,⟨Z1752,(R Z5375 u90 90),Z1752,Z1752⟩,⟨Z2655,(R Z5856 u127 127),Z2655,Z2655⟩,⟨Z3668,Z6664,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,Z6743,(R u1 Z18 1)⟩,⟨Z864,Z4996,(R Z7740 u28 28),Z864⟩,⟨Z1819,(R (R Z5413 u90 90) u117 117),Z1819,Z1819⟩,⟨Z2735,Z5962,Z2735,Z2735⟩⟩,⟨⟨Z268,Z4071,Z6896,Z268⟩,⟨(R Z1102 u30 30),(R Z5097 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2024,(R (R Z5517 u93 93) u117 117),Z2024,Z2024⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6124,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4342,Z7154,(R u65 Z431 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5197 u38 38) u90 90) u102 102),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2259,(R Z5630 u109 109),Z2259,Z2259⟩,⟨Z3335,Z6370,Z3335,Z3335⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4671 u127 127),(R Z7528 u28 28),(R (R Z676 u16 16) u30 30)⟩,⟨(R Z1600 u93 93),(R (R Z5309 u117 117) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2501 u128 128),(R (R (R Z5746 u38 38) u102 102) u127 127),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3551,(R Z6542 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,Z6802,(R u65 Z34 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5016,(R Z7762 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨Z1848,Z5436,Z1848,Z1848⟩,⟨Z2839,Z6002,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4147 u38 38) u84 84) u102 102),Z6968,(R u7 Z315 7)⟩,⟨Z1128,(R Z5120 u84 84),Z1128,Z1128⟩,⟨(R u57 Z2089 57),(R (R (R (R Z5541 u38 38) u93 93) u102 102) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6182,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4399 u93 93),Z7244,(R Z491 u90 90)⟩,⟨Z1372,(R Z5225 u93 93),Z1372,Z1372⟩,⟨Z2310,(R (R (R Z5659 u38 38) u102 102) u117 117),Z2310,Z2310⟩,⟨Z3385,(R Z6411 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),(R Z4908 u84 84),Z7584,(R u7 Z720 7)⟩,⟨Z1643,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1643,Z1643⟩,⟨(R Z2583 u52 52),(R Z5782 u127 127),(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3595,Z6576,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,(R Z6842 u28 28),(R u65 Z66 65)⟩,⟨Z971,(R Z5056 u127 127),Z7799,Z971⟩,⟨Z1871,(R (R Z5459 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u57 Z2938 57),Z6036,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4195,Z7009,(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5146 u38 38) u84 84) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2164,(R (R Z5576 u93 93) u127 127),Z2164,Z2164⟩,⟨(R u62 Z3191 62),Z6220,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z582 76),Z4474,Z7329,(R u76 Z582 76)⟩,⟨(R u76 Z1430 76),(R (R Z5247 u38 38) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2393 126),Z5691,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3446,Z6452,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4938 u90 90) u93 93),Z7627,(R u80 Z788 80)⟩,⟨(R u65 Z1695 65),(R Z5358 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,(R (R Z5833 u109 109) u117 117),Z2632,Z2632⟩,⟨Z3641,Z6632,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z160,Z3877,Z6866,Z160⟩,⟨(R Z1070 u93 93),(R (R Z5075 u84 84) u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1990 7),Z5489,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z6080,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4275 u90 90),Z7090,(R u80 (R u71 Z368 71) 80)⟩,⟨(R u120 Z1217 120),(R Z5173 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u43 Z2206 43),(R (R (R Z5600 u38 38) u102 102) u109 109),(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨(R Z3233 u64 64),Z6276,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z612,(R (R Z4547 u38 38) u102 102),Z7392,Z612⟩,⟨Z1554,Z5272,Z1554,Z1554⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R (R Z5725 u38 38) u102 102) u109 109),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3510,(R Z6496 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u1 Z814 1),Z4961,(R Z7692 u28 28),(R u1 Z814 1)⟩,⟨(R Z1761 u102 102),(R (R Z5391 u90 90) u109 109),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z5868 u127 127),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3691,Z6678,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,Z6753,(R u65 Z22 65)⟩,⟨Z875,(R Z5001 u127 127),(R Z7744 u28 28),Z875⟩,⟨Z1825,(R Z5419 u93 93),Z1825,Z1825⟩,⟨Z2744,Z5974,Z2744,Z2744⟩⟩,⟨⟨Z290,(R Z4118 u127 127),Z6905,Z290⟩,⟨Z1107,(R (R Z5103 u84 84) u93 93),Z1107,Z1107⟩,⟨(R Z2052 u38 38),(R (R Z5524 u93 93) u109 109),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6134,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z450,(R Z4354 u117 117),Z7167,Z450⟩,⟨Z1352,(R (R Z5204 u90 90) u117 117),Z1352,Z1352⟩,⟨Z2282,(R Z5639 u117 117),Z2282,Z2282⟩,⟨Z3352,Z6380,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z681 80),Z4702,Z7541,(R u80 Z681 80)⟩,⟨(R Z1604 u127 127),(R Z5321 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2515 57),(R Z5761 u109 109),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3568,(R Z6549 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3803,Z6814,(R u1 Z38 1)⟩,⟨Z938,(R Z5030 u109 109),Z7769,Z938⟩,⟨(R u116 Z1852 116),(R Z5442 u127 127),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2850 u56 56),Z6012,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4165 u84 84),Z6976,(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5127 u38 38) u84 84) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),(R Z5549 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z3105 116),Z6192,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4418 u93 93) u127 127),(R Z7254 u28 28),(R Z514 u12 12)⟩,⟨Z1376,(R Z5230 u93 93),Z1376,Z1376⟩,⟨Z2319,Z5666,Z2319,Z2319⟩,⟨Z3413,Z6422,Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4914 u84 84),(R Z7591 u28 28),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1654 u128 128),(R Z5342 u90 90),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2589 116),(R Z5817 u109 109),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3611,Z6588,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R Z6847 u28 28),(R u65 Z70 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5060 u84 84),Z7812,(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1894 u38 38),(R Z5465 u109 109),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2942 57),Z6048,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4211 u38 38) u102 102),Z7019,(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z5151 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2180,(R (R Z5582 u93 93) u117 117),Z2180,Z2180⟩,⟨(R u126 Z3199 126),Z6232,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4498 u117 117),Z7340,(R u76 Z586 76)⟩,⟨Z1459,Z5256,Z1459,Z1459⟩,⟨Z2404,(R Z5697 u127 127),Z2404,Z2404⟩,⟨Z3454,Z6462,Z3454,Z3454⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z4942 u90 90),(R Z7645 u28 28),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5365 u38 38) u90 90) u102 102) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2638 u52 52),Z5841,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3647,Z6642,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3881,Z6880,(R Z166 u12 12)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5082 u84 84) u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),(R Z5495 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2959 121),Z6090,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4306 u90 90),Z7102,(R u1 Z389 1)⟩,⟨(R Z1229 u84 84),(R Z5178 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u43 Z2212 43),(R (R (R Z5604 u38 38) u102 102) u117 117),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3318,Z6292,Z3318,Z3318⟩⟩,⟨⟨Z621,(R Z4586 u127 127),Z7497,Z621⟩,⟨Z1559,(R Z5287 u109 109),Z1559,Z1559⟩,⟨Z2459,(R (R (R Z5730 u38 38) u102 102) u109 109),Z2459,Z2459⟩,⟨Z3519,Z6508,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4971 u93 93) u109 109),Z7697,(R u1 Z827 1)⟩,⟨Z1765,(R (R (R Z5396 u90 90) u109 109) u127 127),Z1765,Z1765⟩,⟨(R u120 (R u116 Z2698 116) 120),Z5898,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3710,Z6690,Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40391 ok40391)
