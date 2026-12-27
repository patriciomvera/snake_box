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
private def s31645 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375481) (lf 7674728331454972461094) (lf 90117)) (node (lf 15235080355) (lf 85765799706652) (lf 15235080355) (lf 15235080355)) (node (lf 13490512069) (lf 8412697182392592056374) (lf 13490512069) (lf 13490512069)) (node (lf 13503516619794991923246) (lf 1103496271471706186) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 900799099506311300) (lf 116553870016523) (lf 8781623070961850581072) (lf 900799099506311300)) (node (lf 97318390292645) (lf 100059182432296) (lf 97318390292645) (lf 97318390292645)) (node (lf 745555) (lf 116561655005256) (lf 745555) (lf 745555)) (node (lf 16711884985) (lf 882806691161735176) (lf 16711884985) (lf 16711884985))) (node (node (lf 10134659219) (lf 954863185889493046) (lf 10134659219) (lf 10134659219)) (node (lf 11363716796102272647188) (lf 900814488306352172) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 104576584825608357357961290) (lf 8486529217773582450784) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195163) (lf 936849886958714892) (lf 3195163) (lf 3195163))) (node (node (lf 15944730714125) (lf 15033491552) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559225) (lf 123151745237044) (lf 12953559225) (lf 12953559225)) (node (lf 1035953273856082082) (lf 134702523695130) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227975) (lf 6493992588950267789338) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204359) (lf 3383707) (lf 7969885246033140170794) (lf 1204359)) (node (lf 94569074278532) (lf 1026906483658801180) (lf 94569074278532) (lf 94569074278532)) (node (lf 7969930299079227113608) (lf 954873077803057210) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 974965) (lf 5682263782215928414216) (lf 974965) (lf 974965))) (node (node (lf 6346382602072256233604) (lf 11543830572) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 1035927976698888232) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632852) (lf 8412724213885960978504) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577847519) (lf 8191246156226359771144) (lf 16577847519) (lf 16577847519))) (node (node (lf 10182981059645083369476) (lf 1105978) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015642841239) (lf 11543199788) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810525) (lf 1103489669972656136) (lf 1810525) (lf 1810525)) (node (lf 3408169) (lf 6493992585651732906004) (lf 3408169) (lf 3408169))) (node (node (lf 121506572181645) (lf 981901273039798283) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161600707) (lf 1035937872303685684) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 1103475378334548006) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 7969741127546529169444) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483134469) (lf 819740903416971292) (lf 999906881764573252) (lf 2483134469)) (node (lf 1035923583015338118) (lf 119857237147676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 1117009263874179130) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 8191029983444245594120) (lf 2007219) (lf 2007219))) (node (node (lf 1302667) (lf 105562176487476) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 981894675969933352) (lf 12819226795) (lf 12819226795)) (node (lf 6376071191) (lf 125358956118106) (lf 6376071191) (lf 6376071191)) (node (lf 3326211) (lf 7674512144379207122956) (lf 3326211) (lf 3326211))) (node (node (lf 1237141) (lf 900825487919087680) (lf 1237141) (lf 1237141)) (node (lf 11585104751532957909018) (lf 116559775957036) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510338127) (lf 134702523580428) (lf 6510338127) (lf 6510338127)) (node (lf 3375413) (lf 7674728321559367811092) (lf 3375413) (lf 3375413))) (node (node (lf 14966579355) (lf 1026943867054456843) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 1117012562409111604) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941383) (lf 1103496269324222506) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440993) (lf 891813892295540772) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1105927) (lf 1116978478555529244) (lf 7969885257028256448574) (lf 1105927)) (node (lf 783720904639398026) (lf 1026906484061798428) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712209) (lf 116561118134336) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 828753600028393480) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 126452897726516) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 116555346772008) (lf 11879686289) (lf 11879686289)) (node (lf 8120901705) (lf 9150566961834990714964) (lf 8120901705) (lf 8120901705)) (node (lf 3244303) (lf 7305649320498383061004) (lf 3244303) (lf 3244303))) (node (node (lf 1777849) (lf 954873081494143048) (lf 1777849) (lf 1777849)) (node (lf 12953575583) (lf 9150566939844758159404) (lf 12953575583) (lf 12953575583)) (node (lf 15101321437) (lf 1103500665894404116) (lf 15101321437) (lf 15101321437)) (node (lf 3277119) (lf 7674593214670058078230) (lf 3277119) (lf 3277119))) (node (node (lf 1843345) (lf 85765799608348) (lf 1843345) (lf 1843345)) (node (lf 1035941177349128326) (lf 8412616117599299239990) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 59930564976683) (lf 118759604838488) (lf 59930564976683) (lf 59930564976683)) (node (lf 3441003) (lf 8781623046772594769956) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 155659) (lf 3473785) (lf 8191246172719034187814) (lf 155659)) (node (lf 1351717) (lf 954848888547082268) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 8412724203990356328502) (lf 114912455614601) (lf 114912455614601)) (node (lf 1958095) (lf 1103503968455868496) (lf 1958095) (lf 1958095))) (node (node (lf 352267) (lf 123151745089547) (lf 352267) (lf 352267)) (node (lf 103915460059277) (lf 426024) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916739) (lf 126457259802696) (lf 14295916739) (lf 14295916739)) (node (lf 1007675) (lf 999900281473581064) (lf 1007675) (lf 1007675))) (node (node (lf 14161207443) (lf 1008906381149601846) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 1008900880973856812) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825607806998102042) (lf 1117015860944126048) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3440925) (lf 7453376395475658784780) (lf 3440925) (lf 3440925))) (node (node (lf 1279072873654419468) (lf 15301640203) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1597507) (lf 900825483422728244) (lf 1597507) (lf 1597507)) (node (lf 55531981545509) (lf 1103478676735262756) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457353) (lf 828755800259641370) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335435) (lf 109960223064075) (lf 972878686393663536) (lf 1335435)) (node (lf 1026915284114751620) (lf 7822284264148849655836) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 1035937872303685690) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974931) (lf 828743704423596040) (lf 974931) (lf 974931))) (node (node (lf 774704907278172292) (lf 954857684640038923) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449485359) (lf 475176) (lf 7449485359) (lf 7449485359)) (node (lf 121510330785989) (lf 8486529204579442917448) (lf 121510330785989) (lf 121510330785989)) (node (lf 16510730462) (lf 8781623031379431981064) (lf 16510730462) (lf 16510730462))) (node (node (lf 14295474325) (lf 116553870163979) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651925158) (lf 1116987273641410604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 972852294557827080) (lf 6510321749) (lf 6510321749)) (node (lf 3195179) (lf 6494001592850987663380) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 1026937272333533268) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 15033172020) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219110) (lf 101166210834470) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359063) (lf 7231889378995314442276) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630814725) (lf 900805696709787676) (lf 972886383511928902) (lf 4630814725)) (node (lf 26940786663461) (lf 10469851164) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 1117015860944044090) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 828747002958528520) (lf 1859795) (lf 1859795))) (node (node (lf 1433735) (lf 109960491499572) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 109958276907048) (lf 16040583343) (lf 16040583343)) (node (lf 6376022039) (lf 125359358771296) (lf 6376022039) (lf 6376022039)) (node (lf 3178761) (lf 6051207673089068548108) (lf 3178761) (lf 3178761))) (node (node (lf 1515671) (lf 954868683179196480) (lf 1515671) (lf 1515671)) (node (lf 12953559197) (lf 126455380754476) (lf 12953559197) (lf 12953559197)) (node (lf 15101321423) (lf 1103500665357533196) (lf 15101321423) (lf 15101321423)) (node (lf 3506485) (lf 8191246162823429537812) (lf 3506485) (lf 3506485))) (node (node (lf 1302685) (lf 123154631311456) (lf 1302685) (lf 1302685)) (node (lf 8412670170696942895236) (lf 1035953265466703924) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 1103486374122078256) (lf 1892581) (lf 1892581)) (node (lf 3375461) (lf 1071957877390688292) (lf 3375461) (lf 3375461)))) (node (node (node (lf 581639) (lf 9328558120) (lf 8191246189211708604484) (lf 581639)) (node (lf 95668988559498) (lf 819749693805658152) (lf 95668988559498) (lf 95668988559498)) (node (lf 1513254010252492816) (lf 126456722931776) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7986798647) (lf 7674593206973476683784) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940557) (lf 136348770959412) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 1117012562409111592) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769417) (lf 1026937270387376212) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178773) (lf 7010510422517748121612) (lf 3178773) (lf 3178773))) (node (node (lf 50031738724379) (lf 1008916277022687304) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 8486529189186280128556) (lf 1581121) (lf 1581121)) (node (lf 15101305049) (lf 1103478675795738646) (lf 15101305049) (lf 15101305049)) (node (lf 3440961) (lf 7969786155846221561878) (lf 3440961) (lf 3440961))) (node (node (lf 1335331) (lf 85769020833820) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 119858981978166) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261609002) (lf 1103500668712976446) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3244399) (lf 828759099599880230) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 548883) (lf 3219847) (lf 828759099868315690) (lf 548883)) (node (lf 55528894275619) (lf 1116978477548339228) (lf 55528894275619) (lf 55528894275619)) (node (lf 119311039013061) (lf 1026920777712959542) (lf 119311039013061) (lf 119311039013061)) (node (lf 1958125) (lf 6124949611188743929864) (lf 1958125) (lf 1958125))) (node (node (lf 1400971) (lf 126452897726504) (lf 1400971) (lf 1400971)) (node (lf 103915728511117) (lf 125351036878888) (lf 103915728511117) (lf 103915728511117)) (node (lf 981901281160872082) (lf 8412670170690432434248) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1711434936395595868) (lf 7674701293364533772296) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1220629) (lf 1026920779927552054) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 7379517379178834346028) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066907) (lf 1103463281693196296) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178789) (lf 7969930265536739541004) (lf 3178789) (lf 3178789))) (node (node (lf 14832345243) (lf 868359) (lf 14832345243) (lf 14832345243)) (node (lf 5033746499) (lf 1026926274868150324) (lf 5033746499) (lf 5033746499)) (node (lf 13134604253569890156580) (lf 1103489671851704356) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3293515) (lf 936849887898239002) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597603) (lf 85771235426332) (lf 7969885249331675054128) (lf 1597603)) (node (lf 56628540203047) (lf 109961632350236) (lf 56628540203047) (lf 56628540203047)) (node (lf 119860392116362) (lf 15033172026) (lf 119860392116362) (lf 119860392116362)) (node (lf 1007667) (lf 7969660047360073564168) (lf 1007667) (lf 1007667))) (node (node (lf 385055) (lf 1026915282100977708) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 7114014760) (lf 4228243495) (lf 4228243495)) (node (lf 121510330671253) (lf 1117002666804592712) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 6124985642184786214924) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 125353386082362) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 109962706092076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853205) (lf 1103463281961631756) (lf 14832853205) (lf 14832853205)) (node (lf 3375405) (lf 7305658332095684329492) (lf 3375405) (lf 3375405))) (node (node (lf 6375858207) (lf 1117009264881107028) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 16643981364) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007335) (lf 1103492970520854566) (lf 15504007335) (lf 15504007335)) (node (lf 3359067) (lf 8781415881189735350308) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221568645) (lf 954848891969896476) (lf 1071967774337515594) (lf 13221568645)) (node (lf 1333091880732508196) (lf 954848890023739420) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040730831) (lf 136347495776314) (lf 16040730831) (lf 16040730831)) (node (lf 991349) (lf 6493992579054663139336) (lf 991349) (lf 991349))) (node (node (lf 1695919) (lf 116557292929076) (lf 1695919) (lf 1695919)) (node (lf 35737416572945) (lf 15033172008) (lf 35737416572945) (lf 35737416572945)) (node (lf 12618104422856315781142) (lf 126459138850916) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3293449) (lf 828744804203675660) (lf 3293449) (lf 3293449))) (node (node (lf 14564139159) (lf 1008911878707740736) (lf 14564139159) (lf 14564139159)) (node (lf 35738356244535) (lf 8265096202707324796972) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008928926708908190) (lf 1103466581033435156) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424567) (lf 828747003898052630) (lf 3424567) (lf 3424567))) (node (node (lf 1843359) (lf 1035953267949748324) (lf 1843359) (lf 1843359)) (node (lf 6912811079) (lf 981884780365168694) (lf 6912811079) (lf 6912811079)) (node (lf 16711999689) (lf 1103496269726875696) (lf 16711999689) (lf 16711999689)) (node (lf 3506533) (lf 7674737337554715590692) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1630343) (lf 9060171816) (lf 7674755370644922777670) (lf 1630343)) (node (lf 24741897609229) (lf 11543085096) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206735) (lf 8412670166292385923136) (lf 15101206735) (lf 15101206735)) (node (lf 2023655) (lf 7305676339897124077576) (lf 2023655) (lf 2023655))) (node (node (lf 1450129) (lf 864791188308672523) (lf 1450129) (lf 1450129)) (node (lf 3959873587) (lf 1117015860944044072) (lf 3959873587) (lf 3959873587)) (node (lf 14564368585) (lf 1117009263874359380) (lf 14564368585) (lf 14564368585)) (node (lf 3293461) (lf 828755799320117260) (lf 3293461) (lf 3293461))) (node (node (lf 120407194837147) (lf 1117002667811340360) (lf 120407194837147) (lf 120407194837147)) (node (lf 21475369008) (lf 12214255668) (lf 21475369008) (lf 21475369008)) (node (lf 1859683) (lf 1103490770423824406) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 972878684648833046) (lf 3178821) (lf 3178821))) (node (node (lf 3422871587) (lf 94568469331996) (lf 3422871587) (lf 3422871587)) (node (lf 48933703852101) (lf 12214681654) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742765) (lf 1103496271069052996) (lf 7315742765) (lf 7315742765)) (node (lf 3482023) (lf 882806693175001126) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 891813892698193962) (lf 1138821)) (node (lf 55528894341157) (lf 9150404801462079504412) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490495625) (lf 900825483422728250) (lf 13490495625) (lf 13490495625)) (node (lf 1941713) (lf 7231754255613330292744) (lf 1941713) (lf 1941713))) (node (node (lf 9887580933094851559428) (lf 136348770959400) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8707655931444491223180) (lf 900819985864507432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 46734814781461) (lf 8265123239698251857992) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941725) (lf 7969876220142187741192) (lf 1941725) (lf 1941725))) (node (node (lf 46732801187861) (lf 105562176487482) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505339063) (lf 8412535047308448284716) (lf 135802505339063) (lf 135802505339063)) (node (lf 999920078253867162) (lf 1103472077786349576) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227943) (lf 7969669061156398088212) (lf 3227943) (lf 3227943))) (node (node (lf 121506572230797) (lf 16644104312) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624713411) (lf 954873077803057204) (lf 13624713411) (lf 13624713411)) (node (lf 15906676933) (lf 1103500666968145956) (lf 15906676933) (lf 15906676933)) (node (lf 3244369) (lf 7969930273233320935450) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409359877) (lf 85765396856843) (lf 891817192172601406) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 8486403079600620503068) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465223) (lf 16643981370) (lf 5436465223) (lf 5436465223)) (node (lf 111830139851395718072385586) (lf 828744803935240200) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187975) (lf 100064618266676) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 1026926274868150312) (lf 11879702695) (lf 11879702695)) (node (lf 9003002017000365523092) (lf 126458065109076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260675) (lf 7010429357724455305228) (lf 3260675) (lf 3260675))) (node (node (lf 10671546515) (lf 136348502523962) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 8412616112101741101100) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 1103472078054785036) (lf 14832803997) (lf 14832803997)) (node (lf 3211569) (lf 891813891221798932) (lf 3211569) (lf 3211569))) (node (node (lf 1564831) (lf 1035947770123173978) (lf 1564831) (lf 1564831)) (node (lf 11953940565910645915652) (lf 1117009263874179124) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 1103512761730449446) (lf 16577781927) (lf 16577781927)) (node (lf 3539291) (lf 7305703376888051138596) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074183301) (lf 1008892084880637963) (lf 7305793463174249873470) (lf 11074183301)) (node (lf 58827831877675) (lf 981870487788011548) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 8265042170506912530496) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 7674584199774221926408) (lf 2040053) (lf 2040053))) (node (node (lf 3288473613) (lf 123154362794036) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681310224) (lf 16643981352) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5973385289) (lf 136354877866086) (lf 5973385289) (lf 5973385289)) (node (lf 3244301) (lf 828747003226963980) (lf 3244301) (lf 3244301))) (node (node (lf 14563844233) (lf 1116998269764829248) (lf 14563844233) (lf 14563844233)) (node (lf 11732417495893935505438) (lf 9150539918246993887276) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1585320401457348696) (lf 134702523645972) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440955) (lf 7969732112650693017622) (lf 3440955) (lf 3440955))) (node (node (lf 1843357) (lf 1117019160485757030) (lf 1843357) (lf 1843357)) (node (lf 927851487757353094) (lf 8043645207327418089526) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2040009) (lf 134703463465030) (lf 2040009) (lf 2040009)) (node (lf 3457383) (lf 8191264186018032074788) (lf 3457383) (lf 3457383)))) (node (node (node (lf 79791760605864921497911300) (lf 1105960) (lf 8191327255104513048646) (lf 79791760605864921497911300)) (node (lf 59926672416781) (lf 1026915279751708712) (lf 59926672416781) (lf 59926672416781)) (node (lf 1008921229322158224) (lf 8486484164185122619456) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1693419988264583256) (lf 7305703361494888349704) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1543675923) (lf 12214255627) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 136347495776296) (lf 12282388627) (lf 12282388627)) (node (lf 16711885001) (lf 1026940568922259546) (lf 16711885001) (lf 16711885001)) (node (lf 3277079) (lf 8191120057635816423436) (lf 3277079) (lf 3277079))) (node (node (lf 981871590655615114) (lf 14228217940) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115691389105) (lf 109955995090996) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024035) (lf 1103503964563554326) (lf 6913024035) (lf 6913024035)) (node (lf 3293509) (lf 8191246163922941165590) (lf 3293509) (lf 3293509))) (node (node (lf 12013838499) (lf 8412490002516081475612) (lf 12013838499) (lf 12013838499)) (node (lf 12101460473106039095364) (lf 8486457137089800208438) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906676909) (lf 1103500669249847366) (lf 15906676909) (lf 15906676909)) (node (lf 3473779) (lf 972878685722574886) (lf 3473779) (lf 3473779)))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 7969876236634862157862) (lf 155653)) (node (lf 12013887651) (lf 864776894657495068) (lf 12013887651) (lf 12013887651)) (node (lf 110514274869385) (lf 8486484158687564480566) (lf 110514274869385) (lf 110514274869385)) (node (lf 1648378493627121710) (lf 1103500669518282826) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1138699) (lf 119855827861544) (lf 1138699) (lf 1138699)) (node (lf 103915728511147) (lf 3892740136) (lf 103915728511147) (lf 103915728511147)) (node (lf 680003) (lf 119860189937736) (lf 680003) (lf 680003)) (node (lf 1121531563521802424) (lf 891813890416492552) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10403094675) (lf 981884783385329718) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461588500) (lf 11543150636) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 104576584825608357357961242) (lf 1026943867457142880) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277083) (lf 972878683977744396) (lf 3277083) (lf 3277083))) (node (node (lf 1279072873654468628) (lf 15033171979) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12953559217) (lf 125351036928052) (lf 12953559217) (lf 12953559217)) (node (lf 1876069) (lf 1103500666297057306) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 6272640667264605274138) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335431) (lf 9060024331) (lf 882806693846089776) (lf 1335431)) (node (lf 125355869642914) (lf 85769020981276) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 981894675969933370) (lf 1663051) (lf 1663051)) (node (lf 958515) (lf 6051198663690790535176) (lf 958515) (lf 958515))) (node (node (lf 702640716170477700) (lf 11543085067) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719403) (lf 1116992771199516712) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726246480931749908) (lf 8486511190180933402696) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577847487) (lf 8781541966586139164680) (lf 16577847487) (lf 16577847487))) (node (node (lf 10537312403) (lf 475147) (lf 10537312403) (lf 10537312403)) (node (lf 135802505322663) (lf 954857684640153644) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321755) (lf 1103490769484300296) (lf 6510321755) (lf 6510321755)) (node (lf 3457321) (lf 7305649324896429572116) (lf 3457321) (lf 3457321))) (node (node (lf 8117414155484147122316) (lf 981901276328181844) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235342531) (lf 1117002666804314164) (lf 15235342531) (lf 15235342531)) (node (lf 56631493189671) (lf 1103478676869480486) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473749) (lf 6494019616045590200356) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630618117) (lf 85765799510027) (lf 1071964475802632260) (lf 4630618117)) (node (lf 1035927981061849222) (lf 123155772080156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731147) (lf 1026940568519524410) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 6125012661583527231496) (lf 2023651) (lf 2023651))) (node (node (lf 1433739) (lf 105557411659787) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 1008916274136809512) (lf 16040452267) (lf 16040452267)) (node (lf 7986683975) (lf 126458467762266) (lf 7986683975) (lf 7986683975)) (node (lf 3449251) (lf 7969660049559096819724) (lf 3449251) (lf 3449251))) (node (node (lf 10134659209) (lf 12886007872) (lf 10134659209) (lf 10134659209)) (node (lf 11585104751532957843482) (lf 119858310889516) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510338079) (lf 1103489670241091596) (lf 6510338079) (lf 6510338079)) (node (lf 3391797) (lf 8191237155624174780436) (lf 3391797) (lf 3391797))) (node (node (lf 12819095703) (lf 1035951068658057312) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276696404162) (lf 1026943867054456884) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 131407143297191) (lf 1103500667370799146) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490145) (lf 936849888569327652) (lf 3490145) (lf 3490145)))) (node (node (node (lf 73735) (lf 94567060045864) (lf 7969930293024530235454) (lf 73735)) (node (lf 783720904639398026) (lf 9150611967044938924060) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750412361) (lf 119859653066816) (lf 53331750412361) (lf 53331750412361)) (node (lf 991351) (lf 7010510420318724866056) (lf 991351) (lf 991351))) (node (node (lf 9731940489) (lf 9329000500) (lf 9731940489) (lf 9731940489)) (node (lf 12953460881) (lf 1117009263874179112) (lf 12953460881) (lf 12953460881)) (node (lf 53332287332425) (lf 8412724220483030745172) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260687) (lf 7969732107153134878732) (lf 3260687) (lf 3260687))) (node (node (lf 14564139145) (lf 981894678989979720) (lf 14564139145) (lf 14564139145)) (node (lf 12819292335) (lf 8412724198492798189612) (lf 12819292335) (lf 12819292335)) (node (lf 123710025179345) (lf 1103472078725873686) (lf 123710025179345) (lf 123710025179345)) (node (lf 3350935) (lf 7969741119849947774998) (lf 3350935) (lf 3350935))) (node (node (lf 1843393) (lf 900805692213231644) (lf 1843393) (lf 1843393)) (node (lf 1646665) (lf 8486403093894271664182) (lf 1646665) (lf 1646665)) (node (lf 61030076801099) (lf 134705074077790) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457387) (lf 6494019617145101828134) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286731) (lf 3506553) (lf 7969930279830390702118) (lf 286731)) (node (lf 29139809902627) (lf 981870486713958428) (lf 29139809902627) (lf 29139809902627)) (node (lf 14564270279) (lf 8486511180285328752694) (lf 14564270279) (lf 14564270279)) (node (lf 1958063) (lf 1103512764549021776) (lf 1958063) (lf 1958063))) (node (node (lf 614411) (lf 125351036780551) (lf 614411) (lf 614411)) (node (lf 130303739125901) (lf 116553870114856) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916691) (lf 13422641224) (lf 14295916691) (lf 14295916691)) (node (lf 1007725) (lf 1071957875511640072) (lf 1007725) (lf 1007725))) (node (node (lf 12013756563) (lf 1008906378532012043) (lf 12013756563) (lf 12013756563)) (node (lf 65424633159703) (lf 1026915279751774252) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610379350227) (lf 1117018059967381604) (lf 122610379350227) (lf 122610379350227)) (node (lf 3490077) (lf 7674737324360576057356) (lf 3490077) (lf 3490077))) (node (node (lf 10537361557) (lf 15301959780) (lf 10537361557) (lf 10537361557)) (node (lf 4765294659) (lf 12885426228) (lf 4765294659) (lf 4765294659)) (node (lf 59930162274341) (lf 134702523777060) (lf 59930162274341) (lf 59930162274341)) (node (lf 3162443) (lf 7010528444612839030810) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597579) (lf 1105931) (lf 7305793455477668479024) (lf 1597579)) (node (lf 125355869642884) (lf 8412580074508629049372) (lf 125355869642884) (lf 125355869642884)) (node (lf 981897982089117834) (lf 1117002666804314170) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974899) (lf 7231790284410349322248) (lf 974899) (lf 974899))) (node (node (lf 253969) (lf 981879286095626284) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 116553870164008) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 1026930673317609544) (lf 117112149942421) (lf 117112149942421)) (node (lf 16510730430) (lf 5534689831825006821388) (lf 16510730430) (lf 16510730430))) (node (node (lf 14295408773) (lf 119855827861562) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 105564659515436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321693) (lf 1103503963624030216) (lf 6510321693) (lf 6510321693)) (node (lf 3244331) (lf 828753600833699860) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 1026937269984591883) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 15301640244) (lf 1613893) (lf 1613893)) (node (lf 13208400238163494748198) (lf 1103486373450989606) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408215) (lf 7305676355290286866468) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9463472261) (lf 10470088732) (lf 999907981276201030) (lf 9463472261)) (node (lf 22542605918217) (lf 136349911810076) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448523) (lf 1035953265466703930) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 7305604282303086018568) (lf 1859763) (lf 1859763))) (node (node (lf 1695879) (lf 1105972) (lf 1695879) (lf 1695879)) (node (lf 8781505959783715651750) (lf 1117002666804314152) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6375923735) (lf 126458870415456) (lf 6375923735) (lf 6375923735)) (node (lf 3211529) (lf 6124994649384040972300) (lf 3211529) (lf 3211529))) (node (node (lf 1777815) (lf 954868679756480523) (lf 1777815) (lf 1777815)) (node (lf 12684992669) (lf 11543593004) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 1103503963892465676) (lf 15101321375) (lf 15101321375)) (node (lf 3522869) (lf 7969930269934786052116) (lf 3522869) (lf 3522869))) (node (node (lf 12953313437) (lf 1117015861950873696) (lf 12953313437) (lf 12953313437)) (node (lf 1026937276495052932) (lf 1117018059967332404) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16711999717) (lf 1103489672657010736) (lf 16711999717) (lf 16711999717)) (node (lf 3391845) (lf 7305793448880598712356) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122439) (lf 100064618266664) (lf 7969930296323065118788) (lf 1122439)) (node (lf 1417261) (lf 94561892663336) (lf 1417261) (lf 1417261)) (node (lf 1513262256791076880) (lf 12885770304) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 974903) (lf 7969741112153366380552) (lf 974903) (lf 974903))) (node (node (lf 1187977) (lf 100064618299446) (lf 1187977) (lf 1187977)) (node (lf 3959857203) (lf 1026943867054456872) (lf 3959857203) (lf 3959857203)) (node (lf 123709622493385) (lf 9150611997831264501844) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195157) (lf 7305658327697637818380) (lf 3195157) (lf 3195157))) (node (node (lf 50029859659795) (lf 1026930675263766600) (lf 50029859659795) (lf 50029859659795)) (node (lf 175926223028272) (lf 9150611975841031946284) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305041) (lf 134702523662358) (lf 15101305041) (lf 15101305041)) (node (lf 3506497) (lf 855785094336987158) (lf 3506497) (lf 3506497))) (node (node (lf 2617548835) (lf 1116978477548240924) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852103) (lf 123157516910646) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288167125515646877738) (lf 1103512763341062206) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3285391) (lf 7305703377987562766374) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548899) (lf 3375485) (lf 7305703380186586021930) (lf 548899)) (node (lf 29140078370853) (lf 7379517370382741323804) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027399365) (lf 9150611981338590085174) (lf 14027399365) (lf 14027399365)) (node (lf 1958097) (lf 6272523563778688778248) (lf 1958097) (lf 1958097))) (node (node (lf 1663115) (lf 126453166161960) (lf 1663115) (lf 1663115)) (node (lf 103915460010125) (lf 126450682724392) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 8486457146985404858440) (lf 1744981) (lf 1744981)) (node (lf 2007277) (lf 7969849198544423469064) (lf 2007277) (lf 2007277))) (node (node (lf 29139004465171) (lf 1035927978913873974) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015777091763) (lf 100067101294636) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245001371) (lf 1103464381204840456) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260709) (lf 8191327223218675843084) (lf 3260709) (lf 3260709))) (node (node (lf 86322065875085) (lf 1106026) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570617411) (lf 1035933474257109044) (lf 5570617411) (lf 5570617411)) (node (lf 107598678076771388835266596) (lf 1103490771363348516) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342667) (lf 972878684917268506) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7158066364012550996100) (lf 774704906874748956) (lf 8191246178216592326704) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 8043681221830785957916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981897982089117834) (lf 15301640250) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811091) (lf 6051207670890045292552) (lf 811091) (lf 811091))) (node (node (lf 647199) (lf 1035922481355735084) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 136347495383080) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834406084) (lf 119860995244116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3187075) (lf 6272559594774731063308) (lf 3187075) (lf 3187075))) (node (node (lf 3691175955) (lf 125351036928011) (lf 3691175955) (lf 3691175955)) (node (lf 12953526455) (lf 7822320301741961707564) (lf 12953526455) (lf 12953526455)) (node (lf 14832853149) (lf 666609718919331852) (lf 14832853149) (lf 14832853149)) (node (lf 3457325) (lf 7674593213570546450452) (lf 3457325) (lf 3457325))) (node (node (lf 10551960982613777399830) (lf 1008926169741606923) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 55531042021381) (lf 1008922871206674484) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040911047) (lf 1103496269055787046) (lf 16040911047) (lf 16040911047)) (node (lf 3391835) (lf 828759099465662500) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 954848888546885643) (lf 972891881070067792) (lf 10000375941)) (node (lf 1333088032240467976) (lf 9150539909450900865052) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 13893198023) (lf 109964048269376) (lf 13893198023) (lf 13893198023)) (node (lf 958565) (lf 828752500516749320) (lf 958565) (lf 958565))) (node (node (lf 7600842271574581133446) (lf 116553870114827) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91880723694654925561987088) (lf 15301640232) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12618104419557378146326) (lf 15301689444) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3326217) (lf 6051225687487578062860) (lf 3326217) (lf 3326217))) (node (node (lf 1220745) (lf 1008911876090232843) (lf 1220745) (lf 1220745)) (node (lf 35738356211759) (lf 8412670155297269645356) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 1103472078591655956) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 6125057705276382412822) (lf 3522871) (lf 3522871))) (node (node (lf 15101075615) (lf 125353386131556) (lf 15101075615) (lf 15101075615)) (node (lf 6912794691) (lf 1026920777309962294) (lf 6912794691) (lf 6912794691)) (node (lf 2040037) (lf 1103503966308384816) (lf 2040037) (lf 2040037)) (node (lf 3539301) (lf 7969885242734605287460) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1122313) (lf 105557411561483) (lf 8191264204709729747014) (lf 1122313)) (node (lf 59926403964965) (lf 954857684640038952) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101206729) (lf 8486457142587358347328) (lf 15101206729) (lf 15101206729)) (node (lf 2023607) (lf 7969759126551875895304) (lf 2023607) (lf 2023607))) (node (node (lf 1712273) (lf 900819990092513334) (lf 1712273) (lf 1712273)) (node (lf 3691405347) (lf 1035953265466703912) (lf 3691405347) (lf 3691405347)) (node (lf 16711885013) (lf 8412724223781565628506) (lf 16711885013) (lf 16711885013)) (node (lf 3162391) (lf 7305676342096147333132) (lf 3162391) (lf 3162391))) (node (node (lf 120407060603027) (lf 1117002668079775816) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691421881) (lf 1026920777309929524) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913040483) (lf 1103492969447112726) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 7305793441184017317910) (lf 3195205) (lf 3195205))) (node (node (lf 6644097059) (lf 7822194192156302082076) (lf 6644097059) (lf 6644097059)) (node (lf 44535120437257) (lf 136351656640566) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693613) (lf 1103500669115629636) (lf 7315693613) (lf 7315693613)) (node (lf 3359091) (lf 891813892429758502) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 972878685991010346) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 900805692213379100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564335817) (lf 12885426234) (lf 14564335817) (lf 14564335817)) (node (lf 1941681) (lf 7305541231908302716936) (lf 1941681) (lf 1941681))) (node (node (lf 9887652990688889487364) (lf 94567328546860) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488486540) (lf 12214255656) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972254741) (lf 8486484168583169130568) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941693) (lf 8191237149027105013768) (lf 1941693) (lf 1941693))) (node (node (lf 46732801122309) (lf 105557411708939) (lf 46732801122309) (lf 46732801122309)) (node (lf 101717107859607) (lf 9150404810258172526636) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920078253801626) (lf 1103473177297993736) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260711) (lf 6125012668180596998164) (lf 3260711) (lf 3260711))) (node (node (lf 10537312397) (lf 16643981323) (lf 10537312397) (lf 10537312397)) (node (lf 14161584323) (lf 981894675969933364) (lf 14161584323) (lf 14161584323)) (node (lf 15906676901) (lf 972867687720615972) (lf 15906676901) (lf 15906676901)) (node (lf 3342673) (lf 6272640672762163413028) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483101701) (lf 85771235524636) (lf 891820490707484740) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 900805694495195164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 1026937269984591930) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 7305586267904576503816) (lf 2023669) (lf 2023669))) (node (node (lf 1302673) (lf 100059182432267) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 105560230330408) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834291348) (lf 14227947604) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3285391) (lf 7231790286609372577804) (lf 3285391) (lf 3285391))) (node (node (lf 12282159251) (lf 136347495383051) (lf 12282159251) (lf 12282159251)) (node (lf 136352328261814) (lf 8486403088396713525292) (lf 136352328261814) (lf 136352328261814)) (node (lf 1008927827197329564) (lf 1103473177566429196) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3244337) (lf 936849887495585812) (lf 3244337) (lf 3244337))) (node (node (lf 1826975) (lf 119856096428122) (lf 1826975) (lf 1826975)) (node (lf 125907571876035) (lf 1026940568519524404) (lf 125907571876035) (lf 125907571876035)) (node (lf 15503777959) (lf 1103478677137915946) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 7674638258362913259556) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 1026906486007955484) (lf 7674728344649111994430) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 9150566931048665137180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 8412616123096857378880) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 7969732104954111623176) (lf 2007269) (lf 2007269))) (node (node (lf 5435957261) (lf 125353386082356) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 1008922871206674472) (lf 11879702701) (lf 11879702701)) (node (lf 8120901717) (lf 16643981418) (lf 8120901717) (lf 8120901717)) (node (lf 3326221) (lf 7453178237092054122508) (lf 3326221) (lf 3326221))) (node (node (lf 14564139157) (lf 13422878792) (lf 14564139157) (lf 14564139157)) (node (lf 11732412989545260630046) (lf 8265123224305089069100) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1585320401457348688) (lf 1103486372243030036) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506491) (lf 6494001593950499291158) (lf 3506491) (lf 3506491))) (node (node (lf 12953297041) (lf 136347495776267) (lf 12953297041) (lf 12953297041)) (node (lf 8486430125394151096454) (lf 109963377180726) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136354878750920) (lf 134703731900490) (lf 136354878750920) (lf 136354878750920)) (node (lf 3539303) (lf 7969930278730879074340) (lf 3539303) (lf 3539303)))) (node (node (node (lf 9740205152082650513412) (lf 327691) (lf 8191291228506517274698) (lf 9740205152082650513412)) (node (lf 59926403915789) (lf 1035922479140667432) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 9150593972437638709312) (lf 1728595) (lf 1728595)) (node (lf 206716307161204) (lf 7674638242969750470664) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1812111379) (lf 12214951990) (lf 1812111379) (lf 1812111379)) (node (lf 100067571941522) (lf 819749693805723692) (lf 100067571941522) (lf 100067571941522)) (node (lf 1117015867454554312) (lf 9150612001129799385178) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293463) (lf 828759097855049740) (lf 3293463) (lf 3293463))) (node (node (lf 981870491076804746) (lf 14630838362) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953575609) (lf 475188) (lf 12953575609) (lf 12953575609)) (node (lf 15369789635) (lf 1103512760656707606) (lf 15369789635) (lf 15369789635)) (node (lf 3342661) (lf 7969930271034297679894) (lf 3342661) (lf 3342661))) (node (node (lf 15235063971) (lf 8486276978811053899804) (lf 15235063971) (lf 15235063971)) (node (lf 12101460469257547055112) (lf 954863183674900534) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1957999) (lf 972886379418288198) (lf 1957999) (lf 1957999)) (node (lf 3506547) (lf 999900283486847014) (lf 3506547) (lf 3506547)))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 7674737338654227218470) (lf 286725)) (node (lf 15235113123) (lf 900805692213329948) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013063) (lf 981884781439172662) (lf 119311039013063) (lf 119311039013063)) (node (lf 1648378493358686254) (lf 1103500669920936016) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 106507) (lf 119856096297000) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 105557411659816) (lf 97318390292621) (lf 97318390292621)) (node (lf 679955) (lf 123158724870216) (lf 679955) (lf 679955)) (node (lf 1007723) (lf 936849886690279432) (lf 1007723) (lf 1007723))) (node (node (lf 10403111059) (lf 981884780365135883) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 954857684640104492) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 9150612004428334268512) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3375389) (lf 7305793435686459179020) (lf 3375389) (lf 3375389))) (node (node (lf 1279072873654468620) (lf 15033524320) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12953526449) (lf 7114014772) (lf 12953526449) (lf 12953526449)) (node (lf 59930162520133) (lf 1103473179177041956) (lf 59930162520133) (lf 59930162520133)) (node (lf 3293511) (lf 828753601236353050) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597575) (lf 100064618266635) (lf 891813893100847152) (lf 1597575)) (node (lf 1026915284114751620) (lf 7379562406379015110684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175256455500754599946) (lf 1008916274136809530) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1007735) (lf 6124985639985762959368) (lf 1007735) (lf 1007735))) (node (node (lf 774698310208405636) (lf 11543863340) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719399) (lf 105557411708968) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400518164) (lf 1008916274808094792) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577716415) (lf 7969930263337716285448) (lf 16577716415) (lf 16577716415))) (node (node (lf 14295408787) (lf 1138746) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322647) (lf 1026915279751823404) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241869909) (lf 1103496267042521096) (lf 6241869909) (lf 6241869909)) (node (lf 3522857) (lf 7674584206371291693076) (lf 3522857) (lf 3522857))) (node (node (lf 1302559) (lf 1008922873824018516) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 14227767348) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 101166210785318) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 828755800930730020) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483200005) (lf 864776894657298443) (lf 909835988728627270) (lf 2483200005)) (node (lf 1035927981531652230) (lf 125354795368476) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989319) (lf 119853881704506) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 6272586614173472079880) (lf 2023635) (lf 2023635))) (node (node (lf 1695883) (lf 109960223064116) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 1026930672914726952) (lf 12819226791) (lf 12819226791)) (node (lf 5973270551) (lf 14630600794) (lf 5973270551) (lf 5973270551)) (node (lf 3547567) (lf 8191020978444014092300) (lf 3547567) (lf 3547567))) (node (node (lf 14563860629) (lf 12885426187) (lf 14563860629) (lf 14563860629)) (node (lf 11585104749883086422042) (lf 123156845821996) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025195727) (lf 1103490769752735756) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424565) (lf 7674737328758622568468) (lf 3424565) (lf 3424565))) (node (node (lf 14966579351) (lf 1035951068926492768) (lf 14966579351) (lf 14966579351)) (node (lf 954873085387358340) (lf 1035951066443415604) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 135805189808295) (lf 1103512761998884906) (lf 135805189808295) (lf 135805189808295)) (node (lf 3514795) (lf 972878685588357156) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 94567328481320) (lf 7674737355146901635140) (lf 188423)) (node (lf 95669055742090) (lf 1035913683316555804) (lf 95669055742090) (lf 95669055742090)) (node (lf 53331750363153) (lf 123158187999296) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147447) (lf 7231871349203642138632) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187981) (lf 136348502523956) (lf 1187981) (lf 1187981)) (node (lf 864788446912544912) (lf 1026940568519524392) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769429) (lf 1008922871877861460) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293455) (lf 6494001588452941152268) (lf 3293455) (lf 3293455))) (node (node (lf 972878684649324680) (lf 981894679258415176) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12819292319) (lf 8486511174787770613804) (lf 12819292319) (lf 12819292319)) (node (lf 15101321433) (lf 1103473178237517846) (lf 15101321433) (lf 15101321433)) (node (lf 3375425) (lf 8191102048734865047574) (lf 3375425) (lf 3375425))) (node (node (lf 15101075601) (lf 10469310492) (lf 15101075601) (lf 15101075601)) (node (lf 44535120453701) (lf 9150485880549023481910) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 134706147819630) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539307) (lf 828755801064947750) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 548875) (lf 3539321) (lf 8191327237512327004198) (lf 548875)) (node (lf 55528088969251) (lf 1008892084880834588) (lf 55528088969251) (lf 55528088969251)) (node (lf 119310502125705) (lf 9150593966940080570422) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911055) (lf 5460866824533992112136) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155211) (lf 125353386082344) (lf 1155211) (lf 1155211)) (node (lf 103915728511141) (lf 119852807651368) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569923) (lf 136352864600136) (lf 14698569923) (lf 14698569923)) (node (lf 1007709) (lf 7231979435594699227144) (lf 1007709) (lf 1007709))) (node (node (lf 14161240211) (lf 1008906381418037302) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 1035922479140732972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610379350219) (lf 1117019159479009382) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522845) (lf 7969885229540465754124) (lf 3522845) (lf 3522845))) (node (node (lf 10537361549) (lf 15436144742) (lf 10537361549) (lf 10537361549)) (node (lf 5033730115) (lf 954868679756480564) (lf 5033730115) (lf 5033730115)) (node (lf 13134604257418382426180) (lf 101166076616740) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3195211) (lf 7453250302382673575962) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335443) (lf 85770966990876) (lf 7969876242132420296752) (lf 1335443)) (node (lf 56628540153895) (lf 8486367050803601473564) (lf 56628540153895) (lf 56628540153895)) (node (lf 113263322349706) (lf 14227767354) (lf 113263322349706) (lf 113263322349706)) (node (lf 1007715) (lf 7305577260705321746440) (lf 1007715) (lf 1007715))) (node (node (lf 647185) (lf 1008900883859898412) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 123151745237032) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237829) (lf 9150611991234194735176) (lf 121510599237829) (lf 121510599237829)) (node (lf 16510599358) (lf 5682263784414951669772) (lf 16510599358) (lf 16510599358))) (node (node (lf 117108525670533) (lf 119852807700491) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 8412580083304722071596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820701) (lf 1103512759717183496) (lf 6241820701) (lf 6241820701)) (node (lf 3260715) (lf 7010510426915794632724) (lf 3260715) (lf 3260715))) (node (node (lf 4228112407) (lf 1035944471588290644) (lf 4228112407) (lf 4228112407)) (node (lf 46734143692867) (lf 15435874356) (lf 46734143692867) (lf 46734143692867)) (node (lf 13208400242012120989734) (lf 1103489671985922086) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3424599) (lf 7453250307880231714852) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000343173) (lf 10469212171) (lf 1071965575314260038) (lf 10000343173)) (node (lf 26940786663433) (lf 8265096193911231774748) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448519) (lf 125351439925306) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 7969687068957837836296) (lf 1728691) (lf 1728691))) (node (node (lf 1433759) (lf 425995) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 14227767336) (lf 1450033) (lf 1450033)) (node (lf 7986536471) (lf 15033253984) (lf 7986536471) (lf 7986536471)) (node (lf 3227913) (lf 6272568601973985820684) (lf 3227913) (lf 3227913))) (node (node (lf 12416376969) (lf 981890280943468608) (lf 12416376969) (lf 12416376969)) (node (lf 105565801250972) (lf 136350985551916) (lf 105565801250972) (lf 105565801250972)) (node (lf 14967070927) (lf 1103512759985618956) (lf 14967070927) (lf 14967070927)) (node (lf 3359031) (lf 8191327227616722354196) (lf 3359031) (lf 3359031))) (node (node (lf 15100797085) (lf 1117015860944044043) (lf 15100797085) (lf 15100797085)) (node (lf 1026937276696404100) (lf 900819985864540214) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2040039) (lf 1103490772168654896) (lf 2040039) (lf 2040039)) (node (lf 3424613) (lf 7674728330355460833316) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1237127) (lf 100059182333963) (lf 8191327254005001420868) (lf 1237127)) (node (lf 26941055131685) (lf 864785690750451752) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502259728) (lf 136352327729216) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2040055) (lf 6494019600652427411464) (lf 2040055) (lf 2040055))) (node (node (lf 11879456905) (lf 100059450884107) (lf 11879456905) (lf 11879456905)) (node (lf 3557187619) (lf 1035951066443415592) (lf 3557187619) (lf 3557187619)) (node (lf 136904298930389) (lf 1035944469642133588) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227925) (lf 7453232280287582666764) (lf 3227925) (lf 3227925))) (node (node (lf 85231410240267290920763402) (lf 1035937874518523976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 21475369022) (lf 1116987273641803820) (lf 21475369022) (lf 21475369022)) (node (lf 15101272273) (lf 855766400827375638) (lf 15101272273) (lf 15101272273)) (node (lf 3522881) (lf 891813891356016662) (lf 3522881) (lf 3522881))) (node (node (lf 2885984291) (lf 774704901304713244) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 125356540198966) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 1103490773510832196) (lf 1941613) (lf 1941613)) (node (lf 3309935) (lf 7969786164642314584102) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 7969786166841337839658) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 100066027552796) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912455598217) (lf 9150620988537844842550) (lf 114912455598217) (lf 114912455598217)) (node (lf 1958065) (lf 6493884492663606050824) (lf 1958065) (lf 1958065))) (node (node (lf 1155085) (lf 9329000488) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 7113965608) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132995625029) (lf 954873079279550536) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007261) (lf 7305793433487435923464) (lf 2007261) (lf 2007261))) (node (node (lf 46732801122323) (lf 100064887128118) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107957927) (lf 7822239236948668891180) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 675614719150833672) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309861) (lf 6051207677487115059220) (lf 3309861) (lf 3309861))) (node (node (lf 103914386186389) (lf 868363) (lf 103914386186389) (lf 103914386186389)) (node (lf 6644359235) (lf 1116998268757737524) (lf 6644359235) (lf 6644359235)) (node (lf 15369789637) (lf 1103492970386636836) (lf 15369789637) (lf 15369789637)) (node (lf 3178833) (lf 999900282681540634) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1089541) (lf 774704900767711243) (lf 7969930285327948841008) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 8265042150715703230492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 15435874362) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 6124994647185017716744) (lf 811059) (lf 811059))) (node (node (lf 81605370723245044590002182) (lf 1116987274648551468) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 900825483422728232) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834406036) (lf 123159530176596) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195139) (lf 6493920523659648335884) (lf 3195139) (lf 3195139))) (node (node (lf 3691241495) (lf 126452897726522) (lf 3691241495) (lf 3691241495)) (node (lf 136902151184567) (lf 8043681230626878980140) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305045) (lf 1103464381473275916) (lf 15101305045) (lf 15101305045)) (node (lf 3522861) (lf 8781397857995132813332) (lf 3522861) (lf 3522861))) (node (node (lf 1302683) (lf 1008926172627337306) (lf 1302683) (lf 1302683)) (node (lf 11953868501719538221060) (lf 1026937269984591924) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040911015) (lf 1103500667102363686) (lf 16040911015) (lf 16040911015)) (node (lf 3440987) (lf 7010555471708161441828) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074117765) (lf 954848892238331932) (lf 999917876880851032) (lf 11074117765)) (node (lf 1333091880732491784) (lf 8265123215508996046876) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14966972619) (lf 7822320312737077985344) (lf 14966972619) (lf 14966972619)) (node (lf 958549) (lf 7231862342004387381256) (lf 958549) (lf 958549))) (node (node (lf 1187857) (lf 119852807651339) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 15435874344) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 136354743648356) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 6272586616372495335436) (lf 3178765) (lf 3178765))) (node (node (lf 1515669) (lf 1026926277217255488) (lf 1515669) (lf 1515669)) (node (lf 35738356211743) (lf 8486457131592242069548) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690018385) (lf 1103473178103300116) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359035) (lf 6272631657866327261206) (lf 3359035) (lf 3359035))) (node (node (lf 1286289) (lf 1117018060974129252) (lf 1286289) (lf 1286289)) (node (lf 6912860231) (lf 1116992771199549494) (lf 6912860231) (lf 6912860231)) (node (lf 1876169) (lf 134702926594110) (lf 1876169) (lf 1876169)) (node (lf 3359079) (lf 8191246171619522560036) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9740061023700435124228) (lf 109960223064104) (lf 7969930297422576746566) (lf 9740061023700435124228)) (node (lf 59926403964941) (lf 981879282806915112) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027399313) (lf 9150539929242110165056) (lf 14027399313) (lf 14027399313)) (node (lf 16577781943) (lf 828759097586614280) (lf 16577781943) (lf 16577781943))) (node (node (lf 14027202705) (lf 12214255623) (lf 14027202705) (lf 14027202705)) (node (lf 3691405331) (lf 125351439925288) (lf 3691405331) (lf 3691405331)) (node (lf 15101272265) (lf 1008926170412744794) (lf 15101272265) (lf 15101272265)) (node (lf 3211543) (lf 7453250294686092181516) (lf 3211543) (lf 3211543))) (node (node (lf 711654513434574986) (lf 14228185172) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691421873) (lf 1116992771199516724) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181475939) (lf 1103496267982045206) (lf 7181475939) (lf 7181475939)) (node (lf 3227973) (lf 7969876227838769135638) (lf 3227973) (lf 3227973))) (node (node (lf 11208532131) (lf 8043555121041219354652) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 8265096208204882935862) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941733) (lf 1103512763743715396) (lf 1941733) (lf 1941733)) (node (lf 3391859) (lf 909828290939273254) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 7305793452179133595690) (lf 1335429)) (node (lf 125905692565667) (lf 10469457948) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399305) (lf 1026926274868150330) (lf 14027399305) (lf 14027399305)) (node (lf 1712305) (lf 7969624018563054534664) (lf 1712305) (lf 1712305))) (node (node (lf 95118293082253) (lf 900814492534374444) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 981884780365135912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132995510293) (lf 981894677043822664) (lf 51132995510293) (lf 51132995510293)) (node (lf 1810621) (lf 7674737322161552801800) (lf 1810621) (lf 1810621))) (node (node (lf 10182836931262867980292) (lf 109960223064122) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669479) (lf 864785690750566444) (lf 135802102669479) (lf 135802102669479)) (node (lf 990912328639266970) (lf 1103478674856214536) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3309863) (lf 6493947549655459119124) (lf 3309863) (lf 3309863))) (node (node (lf 12684861581) (lf 16644137080) (lf 12684861581) (lf 12684861581)) (node (lf 15235326147) (lf 1008916274136809524) (lf 15235326147) (lf 15235326147)) (node (lf 15369543845) (lf 1103503965503078436) (lf 15369543845) (lf 15369543845)) (node (lf 3375445) (lf 828753601907441700) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630585349) (lf 819740903148535836) (lf 936856486981271620) (lf 4630585349)) (node (lf 127005338427555) (lf 9150485866255372320796) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449747535) (lf 1035944469373550650) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 7674521149379438624776) (lf 2007267) (lf 2007267))) (node (node (lf 1433745) (lf 100064886702132) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 13422362664) (lf 16040468655) (lf 16040468655)) (node (lf 5973368903) (lf 136353669906516) (lf 5973368903) (lf 5973368903)) (node (lf 3293443) (lf 7305577262904345001996) (lf 3293443) (lf 3293443))) (node (node (lf 12282224791) (lf 136348770959418) (lf 12282224791) (lf 12282224791)) (node (lf 34638576050203) (lf 900814490588217388) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 1103475376589717516) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 972878684514615316) (lf 3309873) (lf 3309873))) (node (node (lf 10671579287) (lf 1117012563415990362) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 1035947767908483124) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526599) (lf 134702523826218) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375457) (lf 7969786163542802956324) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221798021) (lf 1026906483658555403) (lf 7969876249829001691198) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 8412724189696705167388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 8486403099391829803072) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 8191093033839028895752) (lf 2007253) (lf 2007253))) (node (node (lf 3288473609) (lf 125351036878859) (lf 3288473609) (lf 3288473609)) (node (lf 12953460911) (lf 1026937269984591912) (lf 12953460911) (lf 12953460911)) (node (lf 6510288969) (lf 8412697198885266473044) (lf 6510288969) (lf 6510288969)) (node (lf 3162383) (lf 828752500785184780) (lf 3162383) (lf 3162383))) (node (node (lf 1515657) (lf 13422911560) (lf 1515657) (lf 1515657)) (node (lf 12953575607) (lf 8486484153190006341676) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457315920) (lf 1103489670777962516) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522875) (lf 828753600967917590) (lf 3522875) (lf 3522875))) (node (node (lf 15100780689) (lf 774704900767809564) (lf 15100780689) (lf 15100780689)) (node (lf 1035937878814244998) (lf 8043681236124437119030) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030211084387) (lf 134704134553680) (lf 61030211084387) (lf 61030211084387)) (node (lf 3359083) (lf 8191291207615796346916) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9740205152083120300038) (lf 1138728) (lf 8191327257303536304202) (lf 9740205152083120300038)) (node (lf 11068532859376786292772) (lf 94565113888808) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 696403) (lf 1026926275271098432) (lf 696403) (lf 696403)) (node (lf 1693419988264583256) (lf 7969786148149640167432) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5570207763) (lf 954863185621057590) (lf 5570207763) (lf 5570207763)) (node (lf 1387172460461703204) (lf 94561892728876) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1794139) (lf 9150621008329054142554) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 7969786150348663422988) (lf 3326231) (lf 3326231))) (node (node (lf 981871590588432522) (lf 14630469643) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953575601) (lf 116553870164020) (lf 12953575601) (lf 12953575601)) (node (lf 15369789603) (lf 1071939182941552662) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 8191327228716233981974) (lf 3162439) (lf 3162439))) (node (node (lf 11476983971) (lf 774704904928591900) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614661) (lf 9150539923744552026166) (lf 114912455614661) (lf 114912455614661)) (node (lf 61030076833871) (lf 1103503967784779846) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539315) (lf 1071957877524906022) (lf 3539315) (lf 3539315)))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 7969885243834116915238) (lf 548869)) (node (lf 8338730055520019054755) (lf 10469408796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 9150566945342316298294) (lf 14027399367) (lf 14027399367)) (node (lf 1958119) (lf 972891876976427088) (lf 1958119) (lf 1958119))) (node (node (lf 221195) (lf 123154362794024) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 109955995041832) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 125357748158536) (lf 14698586323) (lf 14698586323)) (node (lf 1007707) (lf 972878683709308936) (lf 1007707) (lf 1007707))) (node (node (lf 12013723795) (lf 981884783653765174) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 981879282806980652) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584816600607743361050) (lf 9150621011627589025888) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3391773) (lf 7969876222341210996748) (lf 3391773) (lf 3391773))) (node (node (lf 10478164980977407000588) (lf 15301640199) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 869299194305118384) (lf 136347495383092) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 59930162520101) (lf 1103475378200330276) (lf 59930162520101) (lf 59930162520101)) (node (lf 3342663) (lf 6494019610548032061466) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1204363) (lf 9060171787) (lf 936849889374634032) (lf 1204363)) (node (lf 125355399856260) (lf 105563585773596) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175328513094792527882) (lf 1026930672914726970) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974947) (lf 6493920521460625080328) (lf 974947) (lf 974947))) (node (node (lf 774704907479523466) (lf 954857688062918700) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4228259887) (lf 109955995090984) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530437) (lf 9150593976835685220424) (lf 119311307530437) (lf 119311307530437)) (node (lf 16040845503) (lf 8191327221019652587528) (lf 16040845503) (lf 16040845503))) (node (node (lf 10537312389) (lf 116557292929082) (lf 10537312389) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 94565114003500) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869853) (lf 1103500665089097736) (lf 6241869853) (lf 6241869853)) (node (lf 3162411) (lf 7969732111551181389844) (lf 3162411) (lf 3162411))) (node (node (lf 2080595991) (lf 1008922874092453972) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 14630469684) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219142) (lf 134702523793446) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539285) (lf 7010528450110397169700) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630683653) (lf 900805696441352220) (lf 936857586492899398) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 126454307012636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 1117012562409111610) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 6493947543058389352456) (lf 2023603) (lf 2023603))) (node (node (lf 1302663) (lf 109955995041803) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 1035937872303685672) (lf 16040452263) (lf 16040452263)) (node (lf 6376022087) (lf 136354072559706) (lf 6376022087) (lf 6376022087)) (node (lf 3383707) (lf 8781316788803793485836) (lf 3383707) (lf 3383707))) (node (node (lf 1237129) (lf 12886040640) (lf 1237129) (lf 1237129)) (node (lf 12953559213) (lf 125355869110316) (lf 12953559213) (lf 12953559213)) (node (lf 15101321435) (lf 1103496267310956556) (lf 15101321435) (lf 15101321435)) (node (lf 3473717) (lf 7969885233938512265236) (lf 3473717) (lf 3473717))) (node (node (lf 14966841503) (lf 123154362876000) (lf 14966841503) (lf 14966841503)) (node (lf 1026930679425286276) (lf 1117015860944044084) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870067985174806694) (lf 134702523875376) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539297) (lf 999900283352629284) (lf 3539297) (lf 3539297)))) (node (node (node (lf 319495) (lf 9060122664) (lf 7969885260326791331908) (lf 319495)) (node (lf 94569476931722) (lf 1116978477548781596) (lf 94569476931722) (lf 94569476931722)) (node (lf 12396644407632502259728) (lf 125357211287616) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974951) (lf 7305658325498614562824) (lf 974951) (lf 974951))) (node (node (lf 11879456909) (lf 136347495333899) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 1035947767908483112) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 9150593983432754987092) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 828753600296828940) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 1008916276754251848) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 9150593961442522431532) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321425) (lf 747680009770287126) (lf 15101321425) (lf 15101321425)) (node (lf 3408193) (lf 6494019608349008805910) (lf 3408193) (lf 3408193))) (node (node (lf 1008911880251736208) (lf 1026906483658653724) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 48933166964805) (lf 116560447045686) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288176133265261609034) (lf 1103492972131467326) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3162479) (lf 7305676356389798494246) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 286739) (lf 3187075) (lf 8781623047872106397734) (lf 286739)) (node (lf 29140078338083) (lf 1026906483658752028) (lf 29140078338083) (lf 29140078338083)) (node (lf 13490512009) (lf 8486529194683838267446) (lf 13490512009) (lf 13490512009)) (node (lf 16040911023) (lf 6051162634893771505672) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269899) (lf 125353654517800) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 123151745187880) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 8265096218100487585864) (lf 14698569875) (lf 14698569875)) (node (lf 893021) (lf 7305766411889671651336) (lf 893021) (lf 893021))) (node (node (lf 7748434236364146507923) (lf 1026920779659116598) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 1116987273641361452) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610379350171) (lf 1103458883646619656) (lf 122610379350171) (lf 122610379350171)) (node (lf 3490079) (lf 8781559983183671934988) (lf 3490079) (lf 3490079))) (node (node (lf 12684861595) (lf 15435874315) (lf 12684861595) (lf 12684861595)) (node (lf 5570601027) (lf 981890277923356724) (lf 5570601027) (lf 5570601027)) (node (lf 13134604257418382426148) (lf 1103486373316771876) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3244363) (lf 891813891624452122) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597587) (lf 85764591550475) (lf 7674737344151785357360) (lf 1597587)) (node (lf 56628540137507) (lf 9150449837458353291292) (lf 56628540137507) (lf 56628540137507)) (node (lf 119860593516682) (lf 14630469690) (lf 119860593516682) (lf 119860593516682)) (node (lf 1007699) (lf 7674512142180183867400) (lf 1007699) (lf 1007699))) (node (node (lf 253963) (lf 1026915279751708679) (lf 253963) (lf 253963)) (node (lf 7449468971) (lf 125351036928040) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 1035937872572366920) (lf 119311307415701) (lf 119311307415701)) (node (lf 15973728446) (lf 6051198665889813790732) (lf 15973728446) (lf 15973728446))) (node (node (lf 954848892909928580) (lf 119856096297018) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 864785693569187884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 666609718516678668) (lf 15101305051) (lf 15101305051)) (node (lf 3326251) (lf 7231871355800711905300) (lf 3326251) (lf 3326251))) (node (node (lf 6375596055) (lf 116557561544788) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021443) (lf 868404) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007367) (lf 1103490771497566246) (lf 15504007367) (lf 15504007367)) (node (lf 3490135) (lf 7969759141945038684196) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074084997) (lf 10470121500) (lf 972888582535184458) (lf 11074084997)) (node (lf 26940786647049) (lf 8412670146501176623132) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966989007) (lf 126450951569466) (lf 14966989007) (lf 14966989007)) (node (lf 1108019663920054450) (lf 6272631650169745866760) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695903) (lf 1138740) (lf 1695903) (lf 1695903)) (node (lf 35737416605737) (lf 14630469672) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104422856315781190) (lf 136354475212896) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3260681) (lf 6493929530858903093260) (lf 3260681) (lf 3260681))) (node (node (lf 14563860617) (lf 981890277923356683) (lf 14563860617) (lf 14563860617)) (node (lf 1564735) (lf 8043735273822407524396) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 1103464382010146836) (lf 14967070879) (lf 14967070879)) (node (lf 3408183) (lf 6272586621870053474326) (lf 3408183) (lf 3408183))) (node (node (lf 1581215) (lf 1035953267681312868) (lf 1581215) (lf 1581215)) (node (lf 1630279) (lf 12214288438) (lf 1630279) (lf 1630279)) (node (lf 1892553) (lf 1103492971191943216) (lf 1892553) (lf 1892553)) (node (lf 3457381) (lf 7969876235535350530084) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1368199) (lf 100064886702120) (lf 8781623064364780814404) (lf 1368199)) (node (lf 26941055131661) (lf 900814488306286632) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448521) (lf 8265096213702441074752) (lf 14027448521) (lf 14027448521)) (node (lf 16712130743) (lf 7231889363602151653384) (lf 16712130743) (lf 16712130743))) (node (node (lf 14026940553) (lf 864791193073483830) (lf 14026940553) (lf 14026940553)) (node (lf 3557187603) (lf 123152416636968) (lf 3557187603) (lf 3557187603)) (node (lf 15101272277) (lf 9150621005030519259220) (lf 15101272277) (lf 15101272277)) (node (lf 3277077) (lf 8781397853597086302220) (lf 3277077) (lf 3277077))) (node (node (lf 85232590831888008332066826) (lf 109960223342664) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 900819985864507444) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976714764496) (lf 1103489670912180246) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3547567) (lf 936849887629803542) (lf 3547567) (lf 3547567))) (node (node (lf 2886000675) (lf 774704901707366428) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964745) (lf 126456051843126) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742821) (lf 1103492972534120516) (lf 7315742821) (lf 7315742821)) (node (lf 3342703) (lf 855785095410728998) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 882806693443436586) (lf 1106053)) (node (lf 55528894308389) (lf 8412535038512355262492) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270277) (lf 1116992771199942710) (lf 14564270277) (lf 14564270277)) (node (lf 16040730801) (lf 828739306377019400) (lf 16040730801) (lf 16040730801))) (node (node (lf 80999653353768227677749252) (lf 136348502523944) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 136347495333928) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132995624981) (lf 9150539933640156676168) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007229) (lf 7674728314962298044424) (lf 2007229) (lf 2007229))) (node (node (lf 29139004465157) (lf 1116992772206690358) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015777091751) (lf 8043600165833586163756) (lf 105015777091751) (lf 105015777091751)) (node (lf 999920078253867210) (lf 1103466580228128776) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162407) (lf 7305586274501646270484) (lf 3162407) (lf 3162407))) (node (node (lf 103914386186381) (lf 1138794) (lf 103914386186381) (lf 103914386186381)) (node (lf 13356277955) (lf 13422362676) (lf 13356277955) (lf 13356277955)) (node (lf 15369789605) (lf 1103496268921569316) (lf 15369789605) (lf 15369789605)) (node (lf 3211601) (lf 7969885237237047148570) (lf 3211601) (lf 3211601)))) (node (node (node (lf 872488965) (lf 774704907143184412) (lf 8191327243009885143088) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 8412616103305648078876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465227) (lf 868410) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 6493929528659879837704) (lf 679987) (lf 679987))) (node (node (lf 1187979) (lf 1116987274916986924) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 12885426216) (lf 11879702699) (lf 11879702699)) (node (lf 9002984002601856041108) (lf 125358553464916) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227907) (lf 828743704692031500) (lf 3227907) (lf 3227907))) (node (node (lf 10256632915856606773254) (lf 9329000506) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622839) (lf 8265042159511796252716) (lf 16711622839) (lf 16711622839)) (node (lf 15101304989) (lf 1103466580496564236) (lf 15101304989) (lf 15101304989)) (node (lf 3178801) (lf 7305703368091958116372) (lf 3178801) (lf 3178801))) (node (node (lf 1302679) (lf 1026940570868416602) (lf 1302679) (lf 1302679)) (node (lf 11953940559313576148996) (lf 1035944469373550644) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781959) (lf 1103503965637296166) (lf 16577781959) (lf 16577781959)) (node (lf 3490139) (lf 7231916400593078714404) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221601413) (lf 981870486713761803) (lf 1071975470918910040) (lf 13221601413)) (node (lf 1400875) (lf 8412697168098940895260) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 8043681241621995257920) (lf 16040714443) (lf 16040714443)) (node (lf 958517) (lf 7305649318299359805448) (lf 958517) (lf 958517))) (node (node (lf 1140957193) (lf 119856096297012) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 868392) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510288981) (lf 15435907174) (lf 6510288981) (lf 6510288981)) (node (lf 3195149) (lf 6493947545257412608012) (lf 3195149) (lf 3195149))) (node (node (lf 1777813) (lf 1026926274868150283) (lf 1777813) (lf 1777813)) (node (lf 11732417495893935570974) (lf 954857686116761644) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 12986944728738600517712) (lf 1103475377126588436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391803) (lf 6493992586751244533782) (lf 3391803) (lf 3391803))) (node (node (lf 1581213) (lf 1117018059967332363) (lf 1581213) (lf 1581213)) (node (lf 98531217785703672605851654) (lf 105565330604086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16711983305) (lf 134703329247300) (lf 16711983305) (lf 16711983305)) (node (lf 3408231) (lf 7969903257133114802212) (lf 3408231) (lf 3408231)))) (node (node (node (lf 9740205138888510980100) (lf 109960491499560) (lf 8191291226307494019142) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 1008900880973791272) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206673) (lf 8412697187890150195264) (lf 15101206673) (lf 15101206673)) (node (lf 2039929) (lf 7231916385199915925512) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 12214919222) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 1117018059967332392) (lf 12282388643) (lf 12282388643)) (node (lf 16711950553) (lf 9150593986731289870426) (lf 16711950553) (lf 16711950553)) (node (lf 3227927) (lf 7969759128750899150860) (lf 3227927) (lf 3227927))) (node (node (lf 8043492070650799079562) (lf 14227767307) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575613) (lf 105557411708980) (lf 12953575613) (lf 12953575613)) (node (lf 7181492323) (lf 1103500666028621846) (lf 7181492323) (lf 7181492323)) (node (lf 3260741) (lf 7969885235038023893014) (lf 3260741) (lf 3260741))) (node (node (lf 11476967587) (lf 8264916049926136627228) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 8412670160794827784246) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941677) (lf 1103496271203270726) (lf 1941677) (lf 1941677)) (node (lf 3424627) (lf 936849888703545382) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 7969876238833885413418) (lf 1597573)) (node (lf 125905692565637) (lf 981870486714007580) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564270217) (lf 13422362682) (lf 14564270217) (lf 14564270217)) (node (lf 130857723101360) (lf 5534689829625983565832) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 95118293049477) (lf 900814492802809900) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 1026920777309929512) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102762974726248130400632900) (lf 9150566955237920948296) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134156258083004) (lf 7969885227341442498568) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 10182981046450943836164) (lf 109955995090955) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642841255) (lf 900814488306401324) (lf 105015642841255) (lf 105015642841255)) (node (lf 999919527894007962) (lf 134702523547656) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326247) (lf 6125057704176870785044) (lf 3326247) (lf 3326247))) (node (node (lf 14832345229) (lf 981901276059746388) (lf 14832345229) (lf 14832345229)) (node (lf 13624729795) (lf 1026930672914726964) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 1103512761596231716) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391829) (lf 7305658340891777351716) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409392645) (lf 819740897712504843) (lf 972885284000301124) (lf 1409392645)) (node (lf 819750800901554310) (lf 116558702215196) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 116555346772026) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 7969669054559328321544) (lf 2007251) (lf 2007251))) (node (node (lf 1695889) (lf 3892740107) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 954873077803057192) (lf 11745452199) (lf 11745452199)) (node (lf 6376071239) (lf 123159932829786) (lf 6376071239) (lf 6376071239)) (node (lf 3318163) (lf 7453151215494289850380) (lf 3318163) (lf 3318163))) (node (node (lf 819742003734659206) (lf 900825487650652224) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11585104751532957909034) (lf 9150485875051465343020) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510338139) (lf 1103478675124649996) (lf 6510338139) (lf 6510338139)) (node (lf 3326257) (lf 7305793440084505690132) (lf 3326257) (lf 3326257))) (node (node (lf 12819095707) (lf 1026943869403299936) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 119853881704500) (lf 125908377215173) (lf 125908377215173)) (node (lf 127008828350631) (lf 1103489672254357546) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408225) (lf 882806693040783396) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7231862348606289805445) (lf 85771235967004) (lf 7674737351848366751806) (lf 7231862348606289805445)) (node (lf 96218878664867) (lf 9150593952646429409308) (lf 96218878664867) (lf 96218878664867)) (node (lf 8781650092566125297862) (lf 9150485886046581620800) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 6272640657369000624136) (lf 2023543) (lf 2023543))) (node (node (lf 5435957257) (lf 125353654517812) (lf 5435957257) (lf 5435957257)) (node (lf 12953460909) (lf 1035944469373550632) (lf 12953460909) (lf 12953460909)) (node (lf 8120967257) (lf 981901274113589332) (lf 8120967257) (lf 8120967257)) (node (lf 3211535) (lf 7010501415318493364236) (lf 3211535) (lf 3211535))) (node (node (lf 1777801) (lf 954873081225707592) (lf 1777801) (lf 1777801)) (node (lf 12953575599) (lf 981879283881033772) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401323098192) (lf 1103496267847827476) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244351) (lf 7305658333195195957270) (lf 3244351) (lf 3244351))) (node (node (lf 1581201) (lf 85765396955164) (lf 1581201) (lf 1581201)) (node (lf 1035941177416278150) (lf 8265042165009354391606) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 59930565173291) (lf 134704671424600) (lf 59930565173291) (lf 59930565173291)) (node (lf 3391851) (lf 8191327236412815376420) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9731907717) (lf 116557292929064) (lf 8191327260602071187536) (lf 9731907717)) (node (lf 11068532857727317475340) (lf 1116987273641295912) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107603027) (lf 1116998268758081600) (lf 6107603027) (lf 6107603027)) (node (lf 206716307144792) (lf 855785093397463048) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1812127763) (lf 954863182198259723) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461703188) (lf 864785690750517292) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232909840411) (lf 1117012562409242714) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 891813890684928012) (lf 3162395) (lf 3162395))) (node (node (lf 1286173) (lf 14630871130) (lf 1286173) (lf 1286173)) (node (lf 106115557171377) (lf 119852807700532) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007331) (lf 1103472078994309146) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 6272631660065350516762) (lf 3211591) (lf 3211591))) (node (node (lf 12013854883) (lf 9150359765465805717532) (lf 12013854883) (lf 12013854883)) (node (lf 119310502125765) (lf 8265123229802647207990) (lf 119310502125765) (lf 119310502125765)) (node (lf 61030076833839) (lf 1103512763877933126) (lf 61030076833839) (lf 61030076833839)) (node (lf 3252619) (lf 7305793449980110340134) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p31645 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a0a846c08f211905de047817682eb023c0ba417b811e05ea1eec07107b90f7e03883dea15f0e7c85750a1809e4282899c0ef226542160379084875315ec1d447338e8e1fc4399513b81ba44ea8d8c347052d458612482d48def1cac3ff86f7215706a4033830922c11cb62b390aa8147023407280a2814b023413580a487c301c41f047038e5a1c0a8d7c69d070d1c6638c87ff0ebd1e4e3b187928dff203c37f51ad805e0f2a8d5c5d9067546a60fa82c7232b01bc8ca51a7836e034a8d2c031079543de09d810e8efb43dc3be50938122424a8d1c06b009e0202371c44f0c3d02d637180b4a3430534198519f881e02028cec0f5089a034a8cdc0f52333113c06947eb8e2e026a377c7eb0ddd465e13582d4a32b16d4120519381e2034a8c8d11f0d9110be049842ea2f701bc203917aa2eb0e448ba510d855644323c6c8110f19463e04882b701a5463617080d28867024c219518b80de0ae4069518987e6119a8bbc06322ed461e184871c885f112c2175185806e026a8c1c33102920ca2372c0b50dca46063dd87ed0c0945f621b8063072245f28bfc06322fb0fb41eb46dd816a43dc36e46e18dc202d2889d11301691b8637086cd00f145ee2dd83dea2f315b423c5177800e01da373c6e7016945d62f28428a2e71b343cc51718dba02d2887d10f04691fd640b87f50c7145be2a9846ca2db0e5c25783c4a26b018c125803b00e94466366873a8e3b018c89a87bb0e3a08cc0078005223144d603186d10df644d23b0c7eb0ec1447600a80b5223a1ad2890c09122411dd63ff8774a2d707dc14d47878ec61e1a38bc71701690a1e02a828703ee088236fc6df01691c0619e80b50e0205b28aac09122a945a68ab8370a2cf07d457a516580c6035c04b807722c71b3436c516181fe04da12dc33d04b5457e29184810a7e140a883c06f220d4576044825aa2b70b3c1b84757902e1d5a396c7eb0e5945663cd87630db50f66038844d072e0f628abc8050ed145560fe82bf04d1454e15c823ea2a319ec8a7c6911006205c40a47238e8e1fc439151078572441a3d9d0c90ab11d5640b87b28d8f1b1c3aa4805900e20128a6c6e501691e7e40b879ea297195c17582fea2930bac17e46eb8dd6204436551458cae0bac8a24729816a44743944727901e1c9a8a3c7ff0e311b363ff86cca277019c126913aa28b0bf48758340a28720843aa5141812610ba89fc65705fa43e433d513d811a029289dc03900e91b5e40886d68e6f1cdc16a50958c721a4484a87f2a26f2044394512d80ce44da38bc6dd101e1b5235fc0d904ee0b52359c7170e3a1acc35f86c90f0a44b289cc6e1016944b689680788f031ffc3c0513783de08d289ac075000604da899c04f21491ce636b88110e7144c6049844b01a51aee35d80b4a25f1ffc37b46bb8d761b8a16bc0b50dca0b5c39ec6bf0e7944b600383d68de7203c379512b8b9e0202894c075221702d488586c895eb0b140378317047d1be610c8af48d771aec37c8136a24f02340515117a22e1c5a892c1a7026d448e4078716a24307dc134511f901e1df2380c701223b204436f5113a2261b920bcc08f02f1446e05d82e48e371be43f5871aa23304dc03a86f3222f203c364511590221baa115c0910455444e11991118d7e1c723efc8170fbd443e38e80b50d7e1b92115c2c104c9088e111801d045505f6047817ca21b07bc119417d820a05f239bc0b50e6e442e40786dca21301bc162910783ea08fa882c071072e0f72881c01f0062088220ac0510829204e4098690a203023c0be50ff88b215ba3a9c6070d551b163628752a1d743ac3aa420183fe080432750fd8cda43ee279865906721a0a0c1c169030543868708754a1f3200c3a1c8170e851b0e40286c30ed20daa87bc6b30f2a11a287ac66707a2133a879c66f21e3196419b86828ecb156432a847d0f821e8425046c78d8e1d941b650ef86da0c3c876c7650e9b20843a647458e8a0db43618768a1d720843a050e985fe07ee34881fb0e89439e38487a1900e1e823d8c7b110421c12872c66d0d55438e41087b0a1c3208440050df81e20b923fbc5030c721ed440387f6a1bb133c3ce87a990421ea2869d0d30c9d436e38490d9900e1d1286bc2e305ba034a86ac6110d3d434e016802f0b0143461a4869e84c30b0413050cf802a1dc440786b0a19b19e4865c5572193201440387c0a18f195426c847d093d431600d802f07893c1e78382772059430e22c90a8a1830d1c59050bf8126114c1cf8432a17b02ec05f8550a17711640e28550a1730d1c34f50b780e20f6285ac7eb0df142ce06280cb006542c634887cd03f7201c40c41f983f207ec32750af80e2114c1ec50ad88ba034a855c44f215306ec2a850a78172031c0f350a580d6107404050a38cb219b434150a180d603b4040509f80d61064040509d8ad61a7a215c093073210aa84dc44d00e20ff41cb83da882b01ac0778415010110ae225842aa133113420483d8a12f1a441b58815102e1d9a84ac8211025424e1618264a123194433d858f211f200c3e5c8170f95423608681768cfb1944332867ca11712242458032a113194433e862b05f9421e34482f106a20cfa842c1fd057e091a280c5230d0e14fc240850098b3137c2708c5897bf137c2708bdea10708b412846798ca219e21fcc3d107f1) (ReplayFast.packedGroup 6 0x1f543e4527b820605d293cc487096549de1cf83daa4eb1f343f052738bea1a7a938c659079b0d2c2fb869e87870f0c00f83cca4df1e9440a526d8a461562935c531090e12d2934c5ef2471499e24384b8a4cb0efc25d47318fba1cc2931c75921b2452a930c4db24bb4974250525f8f7e155a92ec7a5101619e292dc7a1094149662be857b006548d62959234a4af121c28b52558c8a145a8c6c2db231948c62929230a4a7182c30481cca4a3182c069524f8cc619e40eed15706d907360ee81cd01a5493609484b4a49704640c3524989b619e2923c4db246d49161a7836ca487450c38252418d22189433c523f85be187a91ec2eb068948ee0fb8262a473022c04485eaa46f453c33c5235810e02140c25233a2be1ed440286788bd715d42f5523188fe141a917c08d01ca034a916c01b044148ae1cb83ff216d1c3e2d487d90e1d48a602b9126a44f016411351fb81e647ea8c8c3d7232201e2846c459036a423428881dd0aa148960dd80f32331488e32d8226a433036490c522181b2010c3f5502d807a0fa41eb919100ed40ae787903107ea40aa787c3e907de40b2784cf0f0b4a3c22846c5112119487e076909f80a2427a90ec1ad061204da0c5c103036a062c0ba521b81b64866021809aa0f705d40bc810d0a2d41ce027841f010141c636480788b83015c89e44458b8210ec22290708b8341ec21c90728b7b16f42e0864ea21b092c886521785221a7a90ac5390d3d0e8e33986a887430e8c1d0864e8e03022415687008e2b1c5435e50aba22e08d238dc30921561c6c1195213833e449a908c39d07890e0e1c1869ea41f1824354520d857603c41be82e4a37b0aec8de505183d644d488b8232a08b10f421c9051208a16cc20083daa41701b40e180d286ff0dfc34f51ff806e0fcc8ff520987ee481e03b92058da61e6c23652038c361a7a900c1810131469e03691a6a3ff479403b51fd81a211e28fdc56703cd47e60e38366a3ef014c893416d867a06a40b651f5852247528f9c34b0bee0a728cdc2bb038e466a856c1c721590c9619283210c9d47c622c83e0a15b0b2485651ef88b20f7a8f6c6ed0db147ae1cb91e988b242da8f3c1d9069a42728f2c6cb0dae02628f1c2eb067d47868a490eb067d477e07790a4a2db016c8b651dd880e42da8edc44d216d47662d983e0a3af113423c51d58c321a7a8e9c5d3044547468a18812a39f0e5c85b51cd80620f1a8e5c6590d3d47263ae8638a38f126c08f5189a3120d9a8e2c11f23871bbc35c51c1872e0f828dfc023044146f60dc83668453166c11451bb860a0d9a8dcc5a107c146de02a9126a36b07e411451b38d9a01e28cfc45b072e0f6a8cec6c10e81462616486a8a30b0e2c1eb517f889a0f8214cc04b224d0a5614c869b052945d61cb840107910a4e02a80e5052645c60ce80a0a2cb16741e447af8f5e1fca8a2c05501d2449a895c36906cd443e074913c90430e5c1e4481f8d221db41b6481d833a067c34f439d873a0e6c327432f81e611e2051c0530336028a193c3270c8e0cba40dc4490c091fae04287ea9033019c88746b380d21aca12dc08904b5205e06f91889023022c8ba480f810a4592403c06b22551ffe038919e8ffb01c48ce47f1887245fa3f7c08523091fb6344914480f3018c03c407580c601d203dc06300f501de031807680fb018c03e45eb8d0a17aa2f4c6850bd1179e34285e68a131a1c28445058d0e14122c8c6530b21164e329859282db021c0b6423380ce08ca04dc08501350976044825c82df021c0b743d780d20f5a04bc085012d109e0458426846f019c11b423b80ce08ea11ac067046908e60338238826f019409b44258116109204cc08501310c0632b830085ff195c17f43038cae0c0a252c6550949128e32a84a28943195425042fd8cae0bf2214c08b085119ee328867a867f1a2419f45078d0e141a281c6870a050d16344834486871a241a143418d120d0233fc6510cfd127e32a849e8b1b194c2c6458f8ca6163a3d6c8070f591d4640387508f9b201c3e647e7902e1ff2383c8170e0d1ade3ff86b68ddb1ffc37647c5901e45c2358c80f0d611e2e40787e68edf203c3c5476d8ede1db23aec76f0eb91d2e3b7874a8e6b1dbc39a47258ede1c92386c76f0e1906ce3e281b28f871f143e147b78f8a1eda3d7c7c50f5d1e963e287a48e171f1438547e38fe21f8a3ecc7f10fb11e263f887888f9f1fc43e746c190421b023eec8210fb91f5641087d48ec71d8c3f7479b8ec61e6a3bdc7630ef51eee3dd87ec8e2b1eec38a46b590221ad23b9c8110ee51a4640f8690902b207434847fd902a1a423fdc81b0d211fe640c86908c731ff431c47f38ff618e2387c7f90c711b063f9863883671c3c0d940158d82005235ec6bd00291ae635c80148d6f1adc00a46b58d6a0052358c6b100294436033910ca24b03fc0329124a2f711348bd515380de454a8a4c6572291457e343915e84c30244130509980e24262054c08d015108fe037823e885b024c2164431812610c2123c06f048d090e0378242848301bc120424580de0912134c09104d1098e048826284cb024413242678122099a25ac65d09690f6e03883da827f01b409f40a1811a0282053c08d014d167e32d859e8977197425d44b78cba12da259c65d096512e632e84b8810301ac04046838cb2)) (q (ReplayFast.packedGroup 6 0x8544334f159e463c9c2628f149f0f01bc120802901a51fde293868705e205a43fb4f838f6206127c0c6071e9f19c43544ed9896a12ec24483c69da70ec44e4c5750b192716314862b1f0126d6339835d0d59062e24385670ada14640c5926a934f06e494d49a3803646b24b4c4ef24d5240602b80a891f7410c74583e9209907ee32b81fa919f3f947fa85e51ff922b64188228915713cc3414815a15601e213ac65109d214ac91b4229924a08a440a82750cda226a13ac275133921f6334857721291d4e338875290ab09dc778481584ea20544ce48378126023c299851a902b075c33682290d0613cc11480c5018220542a8808f106e21544d388cf134520de1148815106e176443e4837818a03042a8808f115a20dc45588cf82d214fc7ca481591f608a4049808f25de19b4467851b0a3a14f423d88a50d0625e49798689120214a440a49018caa135433582f10d1213e44b485cd138a43d43d587f50aee2722467c8cf130921f60158019078a0244014895d0ba6265c4c5822510fa096448048cf914a4bcc29092ef0d1225e440ac655102a1e9493f88cf0232213a480c3b1042a3ea244dc4f70d0509d647d92eb0452229444d81d712024bbc427827503c626d213ac651018602340488029011e149c0b482f10d123e2476c8f5104ea1a443ae8341061208fc7c24901914a075c427899712f217c429686510d121f9c40186652491226e0eb884f114a1944344852b11363b4c969890110264bbc87189071dbf05a48af4ed39da6229276bc5510d5d3b4e332852b0ca21a249798e458fce200c26f867891372294114852b09ca39143d2849302fe1a2404680270032226c08c812f094218a433c8eb704f6200a44dc4e50a561944344889b11f5397e2fd834f0d55226e33e880311361f9a722c6510d12202c40a867d25a5274629792da921b200c3a1914a845308a448649158232244617f874b101a19e2486c831114922f62fd86aa911f149c4bf486f811a00640488029044e0a72434c08d01220a6c14a85f925b9217e2c7883b8f9e1d1a418c347011a024416f92e68ea30ba417f4229845224922f1c7bb229908a6418822910fa00a4135801904421d440618029047e09ac05b801901223e6c41d8fa3049a178c727483b81864aea3a8c0c3005208fc135809102ba1d4472f824f25763f8a3a8c0c301224aec47145e38baa0202114c83104524bac0618029047e09ac00c82250ea2178c41d89108bc709ac0148019044a030c11f85e310de20ee434809106f64bc22f1c5f30122024c34c80c3005208fc05b8019042a3eb47cd8fb1132e178c2c787d30e6a09f4166824d1c9e429430f4751906208a49758339133a20ec42f826b0052006411280910ea208541bd8fa68ea3244433282f1067e1d643a8830d045a181c4e8485f84d600a400c8225069e21a430a815d117920ee135802900320894061823f0d120244437888f05e217cc41d833f069e21a4978483b8a4219448e8483184b2265a114d2eb06722674135801900520e141bd815d1062217c41d8ed3244608a242fc0c3005208fc048808f1e9e3e0c7c38f8b1c8a0c2442f483183ae078c41848e38496092473648bd818600a411f80911f363e8c9788e4f10bf0934437422987021a7c00c8029045120c61bd8385018600a411f8831117a217c47148bd8d121944437890d25a622f4295821303f707ec8a448e384d60064014822101224bdc978485f84b2225442f821311c5217e48a885f0cca4bbc965867911c6237e40188418e86452241dc08d011e09c41368ed6906309ac00c80290442030c11f808d01222104418883b04263b4c978833d1dbe09bc7da486990d2084c10c888e90d321a410a88dea5ef21f410988cea5eb15d42c752db8126023c2a3851a90bf4b6c42f52f38be2265a978cfa71eaa0c247cd52ef8126023c29892ee9f03128417f8f7f8e961e9a769c08d0122023c7698f7f04de3e02977c4870a394bb600c802904414bae0608027027d4ba6911829ca5cf17dc14d52e58ff61f3c2c652e3829246ba970c7e30bd14b7e14e92dd803200a411352db82d226ea96cc6890fcd226e44d85f111c54b5633292d4a5af1d5c3a74f938e963e4a96ac30f0cf21b1440652d38be22452968c2eb21d14b3e01b807722c61fba966c98509ca25e2965c9af09ca272292dd25b0ff149be937849e9f27203433d4f3d9e7a3e4c0c08f02a5930afc0fe8240a58f0ae496052c58c4e18cc267427b8cae1d0c3f3827b0605081610182050c9d4b0e04482a322994b060fa8240a57f443c1a59126a57b019c0f586b0a57703c41c282e4a573022c22087c4a56f037406f8fbaa56b06fc0ba52b381e24ac60dc80d2a55f03c4956c1bb01a54aae22d83dea553409481c81b905760df41b352a781fe069c03286df22721ad48a383d3047542261b687670ed21d0c4029088a54b423c33d45938aea164a951c0f301ca3b02950c03701314a7e15d8366a53b45cc23451c7808e471a301c5e50c054a6e04882c101a51bae1fa849b0dd601da94cc0f901fe3ab2375c6eb023d4a5e2fb913ca52b15840cf81e6a527042c88052918d6a1b2a947c05d251b1674113528b80ba00ca944c2a303da09b412e5287837a041409f527788a649da942c1bf05820d9a941d0d90ed14a062b9858ea4ff11f426b84a0a4fb) (ReplayFast.packedGroup 6 0x1974231846507c6031c05c806f00da01ac0308021002e398471c8e81095e129c2568e29105621ac11789670d3e0d1c1a480a102ea385c724803f030202640d3871692cf009400b8599078d21ae0358e8908ca01ac0368e391c5203e424980cb018e1544853817f10d6385c01f809923da047a435c0cb004a06343f9c42d0a3908be15982a51d16185473a4133845e21ac340813309e60f8c038806b004a005c3f993311d051fce1f1806b004a005c1f683e526591d969958e82826721ac3b2930d0bb219ac279895f08fa195426a89670d024c74414822f00e201bc036806b00c2009400b88750b9a174c97d896b079208b42b98ff31cc23d746d48ff107a6037c09987f3007a0bcc94880768ecb1764036886b0d0201bc193834f0eca135449f896709e6257c98e876b06d94c8629485588027004c0029190a63b14a43e185588ecb0ce443584f30ec94c3627c88f2a5f713e44b647658eca055c4354f3f88fa43d23b2c86b09f23cfc1178025002e1d949908e2a8ecb3cfc43584d512ce257c2948764908f257c08c88469e7f3cfc0eb886b09f208bc0388025002e4bec2e583c926564c7297dc86b1e7e4ccc27c822f00e2009400b92fb0ba60f24995930ca667075c43584f9045e01c40378ff307da4c7698e895ea6630fb41f985d3079240ea79fc86b09f23cfc4af81d726393cfe0358025002e3cfc996d3211d013cfe117807100d60f947414e2b80e238ac1f683f31e7d38ae038806b1c5a0f947155037a06e21fa995c3ed07e640ea993c30912254c962fc90b8a0f3089c7bcc5f90d3d3d9630a90e4917301c40358ea707da41e2435cf65045e01c403590a3066e22e443585d31ef217649958e9e9ef3037c443882300e201bc0368061002e008c1138f790bb221d423183ed1eee173409a8891200e4c2689a86c904621f1292fc47d093d3de60388fd307da4c9245cc07100de005c0118f7911720fb480385d30496089c7e948b980de01ac00b80231cd6174c1138e5b0b9a22e27bcc5d300de005c01182271ef23e842ec88c5042e25aa7b2d32721e617647b2822f00e201ac01280170ba64c241f583f707e20f1c74a4f65a4be3d92990c5d30791497e2ec925ea63f13147a9502d871640b27b2c5d91ec94c2e038806f00d6399c7becf9f049e3faa7b2c22f1ec2032c063807100de257c7b28ff31efa40227b2c0cb018e01bc03684c51eba3d947bec55102aa49aa7b0c07100de01ac1f583f71ccd08be98f8337045e4c9c7be80cb0172176423c807100de01b47b084c52009497e26b84d912cd3df67bc85cd09ba3df27bcc5cd0bb24c2a45cc8b9042e243c11689ce917322e411688e0845f4c7c19b822f24be17647bc53018492092c73e500f90760bf27bcc06f00d6005c01185d3044e3de4735900b1f421874309803b1f163fb4807824f01ba0aa499480749ef3005c01185d3044e173403593012642092c7bc8ea4a64301ac72d8fdb049a4c82980c07110d6224411890810c264cbc30e9301265a40c2997c07100d63aa42d28e9ea65b005c011822700e203749808fd31f1644d4994d11905a94206038806d1ef641d418485a520c61a9c8404f7980de01ac7358017004618747bc5321802e008c30e85d3044e3ef281bc9ad045a23f27bec909045a270a7bcce7d04924bf472d422fa4be01c47bc907900de40340368f7d20fe4c8498f8061066e4ca4411886b026a04cc996866d0d52185c2e88413206e224483682a501ba08bc1ea83d3007a4472996d25f00e23de483c932b8b9a21d41e88890a653093483bc61d206d3de692f9321263e01c4037806d20ee3d947bc83ef066e176443a930991e6173498453238ee60ed283bc071098a41dc92f932126464c9e44384dd264b176443a532380de01c4804824d0c3a40ca990c07100da01ac7538e41098a3a8298fd25f21454c76423811911894c1e95e93070f894c6e29c83c4a6330a0417253178aa21ab2458c213042e22c298ac5330d3d4c4e7bf914aa62301bc0358e611fd2093c7ce530f849a092c7d9530d90ea4c2e4799309845a25b292fc4d509f213cc340925ea60f0d4c186530187a221d292fd3010cda17342e9930725fe009400b83c900d64c2492f896d135a273c1d88e8104963efa92fc3d124bd4c26038806b1d06092c7e05307804a005c1e4807110ea21fc448888d260b0f441d8903aa60701c40358e83049a409292fc06f00da257c4b3896d12d6199c32a847d0a5208b42b988f3065a247417386890fea497a980c07100de01ac01280171fe63fdc730861d0ba63fa41e48ff125fe0fa47ce824f10e94bfe00b8023044d1ebe33387af21e94bf62e98226a5f701bc036835d064d4be606580b908f14ba634b92e88d671acc11a50ef834e06a487752f78c92193410352f183d60acc11a52eb88ce46ce8d98798a5cf10dc21283b50eea1e3a96dd0b307b54b4e22d83daa59716ec9605249873210ca8e8c0f106fa079c2b28164a35b19cc35545118a2244028afc201047d180621386010f761e42855c065035e4532852c0e5031a028284ac3a70c9d413628990bea0870aac11d4fe3821204fa7dac19324f53ec607180809f533ea438f4fad84ba1cbc7d4c7630c01178e2f186009f4f0f0402c859e832b065493d4fa388ae0e9c2164f958fba1d027c5cf8b111a084c46d4f8b8432))) (q (q (ReplayFast.packedGroup 6 0x1b40358e2d0996387a80cc071203241dc1f7933787da414a83bd0491e870fdc8234f0f9bf20fd46f649c79bee0fcc6f6482b9e8641dc1f783ed138e3c3c415815520a520ae4e3882b1e1e3d0c83b83ef266d4cee0f78818a66f159c0aa9054a6233d246f95077938e3c3c7a1807120ee4c441fb8155208d4c46038815520914bfe155912ca0ef20ac4e3856720ed4b161259050a44f0b34126930aa0ef01c40aa904aa08341dc83f4f439e1e271c7a18155203301c40358e831d0e0fac7424f43938e20ac2b38f429ec30f9c73c4f4da28e08d27a5cf930ea13d2601280170cba196c1e44f4380d605547444f0f9056271c0358f0f1e86158c0ad8e889e87271c4158f0f1e863d240ad84ef07ca01ac74083e31c5d3d264e38f0f00d64cda7a1cf0f1e96271a792d2c50b4d3c3e41589c71e1e0fa41f983ab00e23d0c2b18f249e8701c40ad93349e1f20ac4e383e300e23c3c2b1815b09de38bc995903c9e4b056c8254f0f87c613bc717815b208138be0128017078920ae7178f2510560f444e1482b905604cc4e383e3203238bc4e38f2510563c3c037806b1e86398474083e51d0a18742e48e75110e092497f8e529e8720ac0ad89c69e1f0f8c01280171e1e12bc2e483c89e1f0fa41f6807100de221c0ad93351fe21874988482b9e4a38bc4e3882b07da0fbc7a48f0e90573c947178133139601b40358f431d4e38fc7a683d113861334415867900e201bc40187cb137e181c2e34f4d87c6032c05c806b1d320f9499f4f0f87d20fb4037906b200618747998f0e9e4b271c0ab8f249e9701c4035815b1d053c96038806b1e4a3d0c74f4f259e4a0f8c06580b900e23d0c83383f326853c96717813313963c944e34f4980de008c9139347110d3d1631582fe9e8738bc7a0c13309c2272a792c4e107c6032c05c8479004a005c1e284af1e4601c403580231d3e489c7a58e2a9e4701c403790071ec24012715cfd307ee3f424e3ce2f07c601c4037806b004a005c4e38f311c5a3c947a28e2b1e820f1c2ce8f4b1e453d064e380711e4a3d14038806b1c5a0fdc7a38e2b07c64cea792c071138e3d242b38f249e6f4afc8ea4f259c5e271c03580711c5a01bc798861d1e663cda4e3c9c71c5e0f8c7a192f91e493cce12688869e4b0fa41f68f411e664ccc7924f3380de3ccc7a5c24b110d3d0e1f189c707d20fbc1f68f430ace15947a54f439e9a3d0c99dc025002e13bc1e241f383e607c4360506f8cf238c63608800938f01ac0368e1f1c5205842628e30937f0eac2b88595137e271c2f7858c9c5f0f8c06580b900d6154c052906f267611e4717533b8aa64cea9a6c22d112d4cfe23c8ea4a67b15d42f7858ea6770f8c06580b920de11e4052806b26761374752533b80d6029499bc15b1d0941be99d906f02b64cda837c0a5267e0fbc99e906ea69715cc2c653498562461a9a2c24b112d41be99f83ef07d24cec052813300de008c9a589d9268a41bc9a492278b3a489a837d06b0c2641ba9a5c06f004617249139349912e4d1e9a3824b049e402c30e8feca68f3e847ed824d0c3a3ef29a2c3ef07c6032c05c806f0b4a11e4805533f89ba0294099807100de41d4803861d2062093499f534388f241d29a0c74306054cee05283e3019602e4038933b08f23d1299dc0a507c60fa41f792f91e824cec9a092ff1e494d060378f330266092c99fc897267b19fc40587c30ab94cee0378f330b3a4cbc7925339806e44a299bc0a507c6032c05c933708f23cea99bc157014a0f8c06580b909ba11e48295335a08e4cc61f4903ca62309348115165804a005c8b251d1a61e4c42052c3e3026601c4035822f26623a0c1fb932b2092029479c9019895e13ea052d33100e208bc0358e8307ee4124995904b00da3db40378ff308ca0f8c09980c7022200e407c93350d921b2c36886f30dae445439e921d2072406477f80a523a205fc08f849309f50296038806f1fe602e400b902526060a9405282d4a03301ac0388e8300720444063806d004602643f7817f04d609848e8901904de409299ac06b00e23a0c0378ff3226a3f04999c59d25fd4cc6993822f02c20fcc1fb83e300e2419c038806f200e009400b83c70b3a3f4c997c24b10f149ce32d9272a65b208c3e2532789ba08bc0358071263b058474f4e9b80de01c40358e6705660ac475186a71d1d263625384fa845f0f941f683eb0266032c063806b045e3a647408e9b131a15448f6c4870a62056c25c511381960094216498d80d60f941f683eb1d320f8c27d46e587221092117c3e3026608bc27d8025002e0f8c11783c90b3a17241f683eb08c61194099806b1172396c035806f1cd620ac37286a7265e26b44ec867f263a202a372c06f00d639ac0f5806d1c7e018474986ab035a0c2415886151cfa09244119112845f0f8c4b383ed07d6118c23280cb0192031c036806b0046197411788b91c7e154493585310d3e06547268087034e1b9430386a704d23a4c739833d07a224d2372c06f00d639ac0308ea9265e0acc372482b80de01ac735806d1c7e19cc35086710d4a4cbc9938e92845f0f8c4b384ad045e1974230869f105647b41a5898ca61b200c97dc74305f926361f18967019202e4172861f0c0e0f444c651ed895a20ac853490d842e4522435c90d0cfd20ae32e871787021a7a117c3e507da) (ReplayFast.packedGroup 6 0x3cdc70e482580d6349c06d80e11c3a4c2c73e4701833a01ac1488ea5018e00840d781a7117239342a39100861701ac05282911d4a08bc41580f908720c2c0378e6b0192031c182830906ce3a4a0cec22f014a0a4441580f900d63a9421c830b0192031c47d8e93237608bc052829100d63a9441580f908720c2c41288fb018e02e40f38701033a2424693806f1cd6018435d81af034e4c9c0998e4d12a2272c0c8920311b2221c73e824921112426037806b1cd60a941598e7d0c2a3aa247dc06b018e02e418581e70e0201bc735806105620c240d686bb104b11944c04701810a021c70e818d1c990c2e037806b1cd601841c2837b1cfa3a4c15280e1061206b435d833310490a4605283e3019602e423c806b0ace132c753419d82fe10e4037806b1cd603e406480c700c2008c0ce818f069638747268263010a00fc06d81a71ce60aac0f78701254e46ec749422f80d60a440368e39014a132c148806b014a23ec74283e51d02406426a806f1cc201c40368e890aca08bc1858909064e1a9c3528e8b065a169432585c713850c2e09989cb00d63a240368e3900de39840388309061639fc33c88030d4e1a943e58e8b0b4a270c4df85c68527259c06580b9002e11e495f93510d3d0a4614980dd01ae02941f683e907c60a4481390231e1e3bea148c61d0526035c05283ed07c602e4038801720324cd46ee8f011e2e186c34f829122e10a4e05283ed00e201bc1498e2b266a3fdc89a93331f8538ae4158293014a0fa40378e2b1fe244ec83b4e2b905600e414980750c3a4ccc8e842938d960a4c47d882b014a0fb40368f6f01f20f8c88a8039018e00940108017078a3cdc2498f01023e3b640bf81751f2123ee1f180cb017245e4035882b022218660368164852702941f4806f1fe20fb481e86d10e7a1b2489180c900e201ac01186130c3a23ec81185a50552093416a912d04d6098c80b40a587c6032c05c80710526186471580a5265645e482340a59c5601c430c829300de3fcc1f1801700463ce482380df014a1b2489a928d1f81029630c8293105601b40388f6d01f20f8c7158f39208e037c0528565209606bc21d8f33069e1bcc09b8305255201c40378ff300c20934152932c814b0a4c30c807107c620ac0368f6d1c563ce482380df00de3fcc03080a5209606bc21d8f73204a489c152913b265a1b227b9c619052620ac03680711eda03e41f18e2b1e72411c06f80a5209606bc21d8f330192031c05c837d03ce05fc7b991bb026d3dce149861900e20f8c415803900da3db47158f39208e037c07c806f1fe61bd485a91150d9e047c89a849322ca3f02799c06d00e23db40378ff300c20c9c81c82b10612209435d40a58c3201c41f1806d1eda38ac79c904709aa01bc7f9853d026602944e58f331ee60d3c184832712113dce038902520720df44a88f4986de455c33f4f33852601c430c83e31c563ce4823853d014a01bc7998ff29c5720ac036861900d604440b246198c3238ac1494f378172009400b9127078a05fc9814f23804a005c751842a9c5738ac1f18025002e0f1c2ce91bf10f13c3e7a480b9002e484c79b4717835e04da30cc293105601c430c8161269d186630c8e2d0ad601c478787171e453c3e0b08f0e9e4738ac03883e30192031c037806d02c240ac7878f231eee401c07c913b0d921bcc90e906125f242747178f9723764492791c3e3019602e41fa847900e201b47b98567098241a2715c61d02c20f8c0388025002e3c8c9a783c70b3a4cbc715534fa69e0fdc1fa9064a69f419c1f99074a68706b49a4530b8c363c62981c493023d489e038806f26063fca90bc0c70042065c0ba51bfa44e01c49858f3b84963ee274dc071002e008c9118d929c97005c8df4599811207bc35a4293905601ac038806d1c763a0c08883e3004a005c90b93431d3a4d3c74f84c109c213641f88ea11d2a166474d8e8f0526392c79d8ea3a4d60f12149c06b00e201b471d80f900de399c90e86f5222a3a8c89b82b10172005c76c8e1b052602841448e5704d639c40f5825a9db300fc0c0811e9d4701ac038806d1c7603e40bf819d023e00fc70d4e9b9db20e04035807100da38ec07c80c9018e01847178e4b010e0d9c18285471d361a9c7519353087a067435d80db1c354d4e19b89bd10c205a449c4e2f818e00847174ed980d601c40368e3b018e00840d38e4b1c5f063c0ba4599a6a201c40358d230222005c34f8e2f0b323b629a8c025002e14d41e2534f80d601c40b08e82a687485c035807100da38ec2b3856d1d42130474f531d8c9212e290bc06b00e23a0c0368e3b263a13047a0c4dd1e81026e13b809aa0ef18748114f19819202e41bf921705c920ae78c8161105540ee0f582329e8f09648434f3b818e00848804f199e320f8c4158f398ada4be2714ce291e720fb479d4f1990563c640ab8f3a9e333c64035882b07da055c7144f19905601c40ab8f389e2f009400b84ad0789387e70f8e8307ea40ea70fc3ef07ce3a02415c06d1c3e41dc78b83ef1056055478c482b9056132c78bd07700e201b47a381551e2d3d1e415907709823d1a99fc67b21f20bfa7a3c07102aa3d1a83bce1f00e220ac03690772092132c7b8507780e220ac03683ef09823db270fc82b00e201ac70f8e83097e3a1a716c3e325f1387e0aa882b00e2)) (q (ReplayFast.packedGroup 6 0x4dca9c4c5f7247d1b0e361867aa54b17bc95289c8a70f148c65a53858be61f9a536c219042e29b2858d0b113914e0e11f85c6a08715f4821537d8e964df29c0c4e30762127a3b4c7cd0ed14dfe23f926ea0df0ba4837537d8c560bf29bdc5250a5232fa9bcc25705394dde2728c08a6eb17c4596537384262b729b8c3d109c24dc289dc4d908fa44ea9b8c67910121f642d3536f85d219a4360536d89be338a9b5c4e709ca28d2813d0271e654da689d8750a4df1954937528da51a19f29b3c66d0d514d96334865322a141b6380906ca6c71984523536184324d7e17482fca6bb11f42505095874a4252836d06d08594d5e2f793568e0300c400f8700a0db034405f906ca6b717c4581535999a617cc5a553578be22d1a9aac6450a3141b6172906c8e030e9c1cc8700a6a7167c2ea83c4a6a313949a7c11913894d1e9998a3f266b14ac65a53338a5214b452153278fa21f4c3a587a5264e0c02997c2cd052d4cb6225856e9ef717bc63349c5938a3dea993c63709454c6e2f78cc8a62317bc66a530d8bde2912985c6610cf54c0e216906d889641b297cc5c917594ba6225842ca5cf19cc3564f779eee128a968c4e519914afe32b9236a5670e9421652a9873e114c2165063a0c641841f2905ca54f17bc3f352978d0a15d42f79295a162163a946c2e9261949fe0b0832ca4c3184c35450c98ab2432433c47e18fc21f344e452398ca2194c5e5502386a2408a913c0a512e124fe052893ea42702944b752038ca2195c4724e458cc639128ffc11105fd47ee16683708bd717bc2f55169a2d219e28e8c6650cf546fe0e480d2a3771a142bb86610fea44728bcc6890cae4b428b2c457058645928b8c6710b8d459613480310865455e0de810502ed3dee33c88030e861e7c7bd513b9efe1282896d30d0cfd4476401867a9e8b1f9c3fc880321b23d1433d50eb8e820bf2844d34110054206336920e94b3046452c507f842e2be283ec37122ae19ea81ec47d207941de00f8226a0db115c30f503588fa40d243ec68505d221f2834d23d21d64522828c3d10b4d410e0fb859ea0830324019503d823240d63319260a04f1e9c3a58750a047077433e50198ca219545dc5017836a034a806c0a511893f7e27184e519613ec608c84a51efe0c0a7ccc0a512bd3e5e33686ac9efb06d40f34f7b89423dde31b82fe9eeb453c33f4b858d121a145c24f738676377a7b7c0df25d5180622186009ed31a4c9744f63871a4b9a38dc2b10e3538fe0788e3e93f3198c4fc409b8082026a2ccc0670b313b4e2f78ed2831714d40c54f5981d24a5a7a0c0db01313cee0dd92949e730aec9594f3781b647fa12dc2ad04b5204621f8810901f00dc407496780ba259a484c437121120960e088248b2717bc2c94f338a5249fa791c1bb23f53c6607292128fff03b43ff47ef81ae1fba288c1c10a21221e2d888869e2f012c7d84f138b4a004a788c087011248f2398c73111993c3e22e82c301a53b6622c922a9d5304a425c4ea789d615ba451c1f5047d1cc62fa89890bee17b40428089114608644ca827f0e6248e2744c35d235939fe10a85f32501393615c82449c8300b400d82269c7f0e140f34e3d83ea090a716c64d06591ace07480a68027004c3594e2b83de410a51bc059025d277e29289de93f3136c23e84d293bf14b452049dd8a6a12d24e1cb9f1922046451b49bf87622af2288c10d0a2126960f582b104650a66071829892cf0a042ce81f704492566243851892a3036c21e87ea8307149c0c14909871a109247dc5b325a523667be824d1e750e8e1d18366917322e446c89ed042e27e246cc213042a283a45cc9dd13ce08644ef43cd8a6e0f32443c6430c7a192410082b904810d5e34483569057015c050422f810e03fc0d3911c833b136c26f89a4814b08bc0ce80a5105601b403788b907de3d8c1f48f7526663d640f583ed1ef618747b482a5049a44ec44386c8917301b40358e3f07d638f445c8567097e390245cc4bf1e8122d63648074910f448c1e88234905b149423f849e8617149423f830a904b144c0bb47018442167a266c65d0cb213ea1c0c305250906760ce822f82c208ba185c79f093d0a4e43f882d0232219a148c4910c9d0676415822f014a0f8c037819d07de0fa41f6931105220a4c805906b26a20764185903501ba44ec12682a50d92448c9998fdb20a207ac11a84cb210241fa185c0c9018e01bc010861b1e321a7c95d8f11051a05d49a38f99030220b2149c2930522159c0ce80a507d20fbc265906c852720ac08882910ace0f8c052819d07de0fa498880f91e460a4c26580a507da20ac01c83ef00de4034789907d208202141c8913b0d924af49998fde8523029426580a505220c2c1f1819d07de0fa4988882b07da03e4117806f026615743e3876d070238b4805906b0e0225642669203206a44ec36486f3243a0db2380c06f20160e1481a824d112d133606380b9004a005c98d81e68703031c05c838112b2079c1a588b522b6225a185c9cb099604ca148c3e3019602e423c80a5033a0fb41f783e920d601bc805882b02220f8c06580c70996133483f86790aa2202c93587c322ca3f6c125855d110d067605284c5045e029441583e300d60a4475283e508723a64484819d26a20c2c412870101f201ac03081370d761bd40428001222a) (q (ReplayFast.packedGroup 6 0x192c321832ca94f1a2417586c0a94b1d0c34482eb0d821f9c29091fea94739842d28e82a0e300ec95e9070a9430bc41a8830ca63b4c742cf549f875610824e5c19d1362135c4e554218b865142222c53d0889179e2f785e6a83f14e4a1053c38bde507a99ac52d266927262f789c88137036404d4f3b81ca3cea93cc53124f148e632b9238a78319bc19b889aa613019c984481b856a206a35dc0650d75411621b904484f70fcc01e807684f34f04345827904f64f0a9e0c7e70ff21d9c86c93c106e14e163299384a93b19b435482c91f2d183e338860f0d55526e02d83c4a1b7060c86d914aa93313bc4ee549783ba19ea928c60924a152562a4920ea9270af4957549186c20d7c069548f8a561562a46c08f0126147282ad0550996412289ec6450c8e043a071c0e322794f969f28ba8a91714944bf537f8a4a4dfa820c0c320810c2e401830b27e9522664085291909521e243848b22013ebe2be8faea90b17d414e829f0b3e0b6c2be8268a9070a7414f82db04d109f612c827ca87b50f465d54818cc23e4a7cac12924d517a612c94571f2a17a2941c213250551fe1de8489097151aea358c30a8fb17c461b546b8a4630ba80ac5f118d5404665e8529199d3ebe2fa946a9dfb51cc30f4855a02221547d24ee39dc6405477e82711f793bde2fa861e9dc73b8c13682771ded3b8e771826f1f5d51ee0c7851aa8f314a46305477816e030c17254758e0210b2a39c0d128e50cfe12c833ea81f02eca07511b819a446aa39c0bf05c93d060218f40a8e302f4068944ca8df06fc880546d84b241a2916c02d245910c6218857b0732167aa35c01d00624d4aa34c2df053d11162208444a8cf0b04134425d8bca0972a32c3a50865518e324859e8e8b1d1417e54619d0e40a41268ff8a033195c80c545f86520544198545b858a09021edc45907b54a0e6739283229105ce299848f02e6516ca2ed3ff0a39516e29994450a3210b40b990b2a8b3120423e8ce0a61f00e403b46018bca180273ace751ca64c3c7ce425184260942a2bc21322910be617b82f8a8970bac8ddc651237539d6a258e7485f30be40195455889e11e2a29c0a510e951461638240832714e4243851d032649aaa27cff91f8a092c743544d88f2187aa25c24f04923982a24c64d065139d67f4930f1ce9511e17d839ca37f07548df54458a66145a683caf1045a341aa21c09d05355106246842ca87f136c2708c949fc3054c2104fd79f5e3f5c2f28fe08bcf15d42f3543d8a4a3312a1dce5b049a3e82783cf071f9d140e2818812a847194ca11543987623232a1bc5490d5d50d61d88c82a4a7494c35454338a7212d2a18c529196d39163288e44a3a31d2c40691d0a85f139465d53bda77a163a837c66520dd4f2e1d593caa84708641749422a5eb17bc97a523389be48caa16c5f30bde2db23f0c7e1283d423e847867ea0df194c837542b8cca41ba212c44308494bd633c908fa11e4bd2a14c60b03b6034aa13c3b1190950963e987252105508e335919d26bd504e7cb94130aa14e9e10b93a6a84304a427984b4a83f15d42f4541d842e5072858c685216150769af883b25e9506e10c900fa01e4bd2a0cc6870d0a33e2a0bc2c321c94b863fd857525c1505611685a8a827439422e8f96a6b311542a852458a7a49147cb5357a6ae4d62a08c3a107c14a5e3299296a467198c919540f819e11e2a06c5fb0a7a4d9aa05c0d105863b5aa04c4552281140e8718502a80f1a1c3428cc4a80b0f447e05403805a00c424854018a522e929ffc45508594ff62fd86a8a7f7135c66752478cc6491a9c3c53d0d594dee9bd9386a7f32fc49fbc5f116254fd665d85f116814d6e9ad8baea7e7007401883c499eb1a1c3428cf486170c2c9f95237a4821d2c17e86310c5648da9f9ccc50be22d0a9f8cccd0be22d129f7c63105f9256e052895a99bf1a1c3428cdea7db0ba4332830c99cf0b3c1b54ca7994e135c26f93ec994f339c26d8ca699cf339c2708c8e994f136465353ed89ba325a9f5d14127d3115422b9366977f1a1c3428bbea7cf14fc5d34f758ca23dd29f2c523174d4f8e22e90a88347023c04681a2a7c315f410350e98cae43a29efc34f0d594f76343868519fd30163438685180949064069240a7b7148c5f453d981a215429ebc39908594f5666d85f116994f4e29c812909e212ea9e8c4d5097547fe23d863723fd4f3e17382fca79b084c17e53cb88f612ca8ffd1ff097107e60fc8220a793084c9af53c78cca4afa9bfc68726fd4f163f393c38ece0dc29e0c27706054efe2958a48a5f74244401863525f54ef6315900ea113422433f53bb8a4633129dcc111276f13cc93553b590764a029d9c523198129de10c821714ed4ec66638523199d4ebe073861ea75b086410b8a7ea7574eac67b852714bd4eae291852b14b53aa629c8ea8a75331942918c62a2a319448a853a7843229d29d2c651246d4e8e8478678a7430854544539f8a62121c259926b0732016c1e3506d8bea41b29cecc7b0a5628ba9cdc57726e12cde2708b36a733084c57553758bde4dd29cbca4b0a56333a9caccc90a5629129c9cc650a56289a9c8cba90a56281a9c7c531090e017402c84b88e0317d4380538d859e425a9c3d38719654e2e2f78cb6a087410c131523f8bea4504218844b08ae48fc38053738432) (ReplayFast.packedGroup 6 0x2bf410b8a6a9da73b4c27393a2a1bb497c23e90dca4db1914a244f13888e3c4a926c2c304d148f6334822d2941472e22683dea363524435651998caa14b43f3514ba3b6007c04050ef95ee2a5c10c8a7e9797084c10a8bca963343bc5b98213163143be10b821515f5429e02781f89d4f00ec7535071807601da81cc24504820c741004097806e025a81bc4e10cc619e487c93cc9f1711549244f6b83fa46527afc4fd02ed0b4e88c82d29d4f093c03a43d987fa0f626bec391087e0f5a6b6c03700ed359e22593d686830bc41a04d15838205d24dcc089010e3b524dbc031005e511a4d6cff3061240e24cfc77b0db5264e0fe82bf047d25ee229839f07c1257e1cc93fe92b30194033831092ab17dc8d8494d8a5e151c28c4949858e09122a2c545265a145a49fc93f0c4e4ef249fd2fb0cf524ae08c852d1389249e06e932900f1246629f926c922b195ca154913886e11a2488c53508e63a9a487c11113b9240e32485190a3a0e9c9ff48ef88aa10ca475c74b22912306178852b030a0d443829143068122ce32992e089ff13fc7c248b1836a05d2370c0630dc1229e100824291430244046829510c9220e2dd91c08e7f038416a84690f361cfa431c0ef00d6071c8cc483d81220afc0694833820a2092375c0390dd520a61bb869e8ebf0e2c1f3849b0769131e26387668e3314c44ac45ad89e6428a2d1c22d0b59157629991ca89a3452c267cf7f1e650f4e2fb90b883e70d3c9c341b381ba01e203dc24b20e10186336807b214e018432284d50992272a030c07b0c8619144c08061036604cc90188e50ce6489c48b8719136214a499083d30f7e1f9c3a1879f26be07cc92f43d38d1224e20f9c3ab041217b42c5859f13a906ce33680610ce601ec33889d90676245c06480c700e201bc03681b31eda3fcc184836707a506ce037806d09964d347ae406180f6018446081b31302197c32184cf0ce623bc49f928d041219e4401879f05d24a34488811109a207cc4a444d18a52497c1d589190d1239142f6858b0b3e2552267c9810a7e2532030c0610ce623da030c1b31302232c03085290cbe19e4406876d06da02941a88833123a01ec322871880c3197c4c08679101a1db41b8880b0f86157c070806106da0a9c0d8843b10061d5c2d180a50db90f4e038806d1ed6132c81c41b38ce619c44c0865f0cf2202c3e1875f291e20043d4874d10061d0c052883d201a23cc4b6882905d24d7c48884cf0366134499083d289a320343b6880b0f8615740708370836704d41aa90ef0365133e07c848509a10f4e02280a500e201bc0358061023e1ba437786cf00ee0f4c2678e6709064af21e9c3d507a64c1a118c2310b5120f64c0865f0cf2202c3e193210c8a01ec38c897490670d4449348279cea21fa3afc98100f6197c322893f295a252438cc4f1214e132629c924c898f1d5c1ac407b80f6232ca5b89810196031c1ab84c70aa21a84264865f0ce619e440587c30e32155c23088f7251a4e24052875f113a218c2ea88b08ebf084c7c585d528a51c66295884a899318ec1a485330d3e197c33c88030c8a444c28e816712421d5c91e85f71326096445044c7a96e2604465835700f6191426384c922265112264c4c70c8a031c05c8021002e05d428c86990d3a14c4893865f0ce61324441883d122a23f2264c2e9251a24441048293042651a445381191065131e263852312f5131e32f90c886af137c4c0407b91962604a5b807b0cbe19c433984df0cf2200c3cf8743099214fc29e86510c860d5c48989b9126a52d43449149135a50ac104852924be162472283ab139e17b42cf439582321d421abc65f09be19e440184c90a7e19441ab85290a7a0e54a5a897486af029432f86710ce6137c33c88030e861324265853f0a7a1944321807100de0d5c1ca94b512be23f449382e90d1245243fa8e45041215cc2f689a9206e167c20b9006872b02943a1865f0c8a0e544b1899f0d120bac8a584f10fea04442b984b7077e26da1abc79f09be3ccc08c84c706ad168e788882686af18ec481883d0a660d2434f88eb0bda0d5a263c49300e201bc2d184c7045a058480344c78926131a2d1d4ab045a131e0eb8292872b14fc495435985d60d021abc6891c8907ce278926a80f719cc338853d11962604a5b86510cbe137c2a1853f0a8201ec48989b905d219fc96a880310021d0c3a6831103e611f4a5a89ac83e70da41ab82b10f520294036806b09a607cc360839507ae1e0c3c2876122220d6411a914928ae092c12488b305be38da1abc2b100da01ac3448d1505fa0d6412581eb1e9a1d7a03dc9810a8652dc26f88cb0ca20da432f806d00d6131c33c88010e9a1ea426983d106ae0ba418892d50b4608b4118942b0d123454488835900721d7c366807a86af197c26f86730cf220043d484d307a2200c3a1865106d223cc44187190cbe01b42d285a306ae1b043518d7c8e3301bc0368d670d8215cc2ea890e86af01b403585a30d8235b468a82fd06ae092c38c89a4910719cc17588ea898f260429f86730ce214f4038806f00da11f42638f5f110652d481b488380e201b40378f5f0ce6240c1168882a96b1914a5a54b985e20c32a5bc66d133152d629891130a2d52ce2788ff8a96313147d054af8a724342a56c52909ca4322a55c07100de3fcc2658ffaa953))))) (q (q (q (ReplayFast.packedGroup 6 0x196c34b82e10bee46348c7808d25bd02c6080815501610406058877f05be0b8432d8e411b1600ec0808021004e463421a812302ae079c6ef81398aa611c46968ddc8203033c05881010206360432d8e411b161dfc0108027005a0b6c79c81059ad618ec320832b1baa08fc6d3824b03d61c6a058c139020a052c32d8e410efe04140108027231a36647b98435005e006c0588d971aa600e493f84350cb6196432e83c91b220fcc11b827a8163190431f810f05be03dc32d877f020a0b6c0108027231a36647b9802f003600b432e9209253a0f2405842378da61e6c8b784fa816310d432d8659059a18542ed8d7b01621b24838913504f60fb46d685bb1bd902c632c865b0bb6168421a863b0de61e2c11b8dc50162116490740b18b4218f431d9383060a04dc05886049b8b16846fa8db9205a16ec6ff4237a2461bcc125921d046e4bc497f83051bd64a146e24d7b8b4235ec6b794c704f616ec3648d652246092c978529d8efe00ec21a927f87c6486e94e8076a4131dfc01d80f7020a0b6c0108027231a36647b9802f003600b46ba92090d92486c2058df70996382422a85cf1c0209040458391257a36ca90dc43500c6196c32c865d079237c430a85db1c1616848168df708a611642dd8e011c1236cc0d782b3257148263bf802f0036196c32c865d20e244d41f18db30792176c2dd8df107d237da7b9c0df02c237726ccc6590cba11bc23884fa820b04143bf80730cb6390407b82df1b3200ec3ff8305027605946bb8d5f026e42d43678f7300ee037c30e8e049ee71dfc017801b0cb619741f183c90c3a37cc1f98e049abf0c1405880ab035a4b146f483171b691ffe32c8f72820b1dfc010802705c20b6c16f81050ffe034c09cc6410c7e04e40da810e8fff196432e846f08e2329a082c4d50cb6390401080270d2a09ac3ff85530ade4abc22c8455086a04140a492071aa6357c01d8d2ca40f00e46968df7098a35d2696c0df2411041626a80730cb6390407b802d02ca04ec082823f1b0237746c58dd91bb6369c04380df07ee0e4403d47ff8cb2197465383e30cb63904320863f0ffe043c0a48d051b151ffe7be817f031a203c6828d388eff006c170877f01021ffc20f815d028e345a682c6590cba341469684d709be2ee2696cd050cb253d4a614d058cb6196469694c309b6341410b8af09a5b196c32c865d09ae137c9034d179bbe35ac2628dd88f07116c1f0477f8efe1874692477f8cba196c4d1927f05be0b8416d826b1a421184a7b813b1a260084013802d0c76190430a8d2d087a1dfc2e7824106620cb479c81610842349c22c84c11a551dfe23094f70276344c182865b0cb2176c2d094f91a460e2c1eb877f0f061b5c85a921b224a132c6878d17098a34ac0c68f7d0aca349aa7cc13b0042009c34a863b0c82196432e85bb06620cb479c816108b2349c2b78ca6a4ff0b7c00d94f7027600bc32d863b0c82196432e83e30792176c69083e507e2348c69385bb24fd53de32c833b1a3d53d626d8bc6a2b3456423454f3a5924b1c14e54f1878637c27b4c031003e3da2a77c3c31a8552d602b94b4a9db196c32e83c2a9d71fbc6a154e981be41c413d8d908c070abc30154e78ad60cbaa72c10b02e92a165428a6d1571538e02880808a1b14347c549378d121a1449b548b88fa136c25050e9823243a2870c67d21c2421a447c88f109d13ae29a84eb24c924be3438689125d25fe4c2852312fd4f1632893c4a3e7023404891f292f3522c4bc54e1855a1aeaa6fc52b103d537606280c125de13b42a84e1581ae4b3a709c08d0122383e70994dd1c1e09b470a54dd84de09c47284e6d8186030411483669c9f00ac00c83c69c27384c72782771cd9536e018802f05f550762f7941ca7474e8c4e454d98d1e4ef2527c52b0a52293a9ddd3bb1999535e14e80e7224d0bbe177811305fd535629587e6a6e7196c9b95163a2c61fbaa69c6970d260244046829b045153461f68df8a98f531c6b88d6f01be40b2a67c0dd00ed533628990a8a997037c06e8dd0a993446416c54c79aea18746b441f183d607c417e54c59b2e18746c4423783d6092c11b53998cb219746535323a6461b2a903cceb042e2b8a5e1c6651f264d7a584c0df240d2a3e5478bc3042a2c2253bca7727322d8a9b9c28f04452d4e31a82fc8fb71f6c32d865d16a629ca3edc65b0cba4dca362c6c50fb52d4e10b8b52a987196c32e8ce315b6085c5d954c180ba52fe8d28226a29f453c985542b8be650aaa5ec3f507ee37c2a5dc119176152e606f827aa94300aca5050b18bde42c2686c6591b7e36b46f78ded1bea17942d28d0ca96f1994a4b482180a22082a5ac65b0cba2082098c13102c9528632d865d00320f2aa49ca870232278aa29c3c31a411d7e023875ea8931a5431f80c5291a1542a0ac4c5098237f21a2c2eb04b20d12391c669282909463918250a65f0d44843836b04ae4cba04ec09d053d43a629690e8a88f1a2484b52158cba0d2c90a542b843224fa72cce5907de3f428e6c01d23991fb60b487eca77b085c49f538788ba524a9a6c22d29713a9e32d881d0bf2170271dc06300ca01a471d42d39d4e093c169532d839e0d748d681df24a14c1e32e85310d3d466e9b3919b21c94bee331853f21994b8627784ba81c71a6434e829a8097012c07152d5964a) (ReplayFast.packedGroup 6 0x3aaa6adc7951d6a0384127803b00f21b4c3cd86d10e7a1b2488f8d5b0b42357c763845d1d8a132c6b0c4bf1d56052c7614d5f9d6a093c07082a925920b541368eb29ab710d4070917d1d7e115c763800d801a11b26abc0eb254638343ca824f00761fa26aac13f1d55354685b80bf01011ffe1c28eb68e371c6c26287fe8fd3037c03c479587da0fac3ff8e0c8f1709b48b0471b828e3aaa2a1cb951d6207d4070878b0f2a1fa43c087bb088e01a41f6846d001a168496492c11d660b149618eb9035a3aac121831b1d6d00361f687f122fa003475f85430e363b12301c5e525121cbc3b186029a9b0abc7d64d4b8c8a4acc22a920e9a8b0c5c75b4d3b8806538a69bc089267534d69428eac98eb09241268eaf1c1a2e548998ec0972b1dfc517ce0d102b057475b47ff9d86058c75b477f81c20acc126826187da3c4a033c2a500ce206439b81e903de09ac1308eb28e53000400588148e4f461c755471b88721c9c3f4878107ae0e2c38d8eba8e4f0aa421c86048e373e2c2898ead034e1c4e755870382923ada006c00d0552038421c80690db91bd69648eb28dc74a1c75646b5880223ea2a2c4b5099249ea234c0d324a21b8c907429385263a641f6906a85270f941f48ea4851f0a3c138826d1d9d0a3e764826f1ead08de63a8a2f02322e52080c0df2366244a058c0b1046e0a3c0b081491a4e344c26284c11a4634ac0388100851f02c468f823785be08dc147815f0ffd0a3e16f8659046e0cec0a38d6b00d613142608dd91bc604060dd8100846f057411b828582be377a11bc06b028e18ec3208d6b0656131426081b91bb2378c080c4590201048e21c8468820b116ca1085c300620f82058c2df0cb2041419d8305046e0a14046812301621a5431d864105c209ac0aa816102920a3c2a981d103b215141498331231610d4238856f08b2481c6bb8d5f1bd2381407c80df1b860224a7042938aa618ec32e83170d6a0a4ca4a8f388d6b00ec1258db50c3a18546d98db9087a34b22a2cd571a9e15144588d508a8b07b418291250dea1bec89b911104b61512147c10502c20554091828f1a0a35822a2cd5b062e44346aa428f820a196416f814902c20cec1828237050a048c01d806305c209ac6828dc31aee02240f680f91abe04dc37a91370d6a0a3c71f8f7d0372360c12d8de8851f0e2432d865d013e0f2c6f9838b071a37e49548e0282db1bbc3894139a9a23812082c65d016208dc1e48285011a048c17082db05be09ac6de81ed1ab204140bf818d03b207246c08d0501f6377c0a581391baa096c381816c827335ac6c08dbd0c7619041b38305065a4494037918b0df6494421a920f0f76379422a86031bb5041611b808d024600ec17082db05be04140a591a7036e377c21a813903cd041632e80b1046e0f241428dbd011a048c03982e105b60b7c0b2828f0ada079c7be81b91b02041400e9126851f35ac039816503da0224031826b1bba3dcc14781e71efa06940dd81b91b02378c6ea843b055a1ca412d428f80c615946f1843b0a8a1b2414745459bc606bc04487c509960ab415582af295637646ea8de508b63ce21e4c19b07910a3e32d865d20e209ec1f183c31bad08de091803b041202c434b82e105be17dc14e82370a8a037c03b86c90de61c6c6a081611a9234140ec865906760c140a4828f1a6a449469b471b8a8a037c11b8d7a851f024495a81b51efa0a3c0bb4545846e1c9a147c6950c76190432c863f067605840a483310a8a462a11bc1230cb6196432e83e30c3a18542ed85a1051e351c70582371b6616ec31ecdf707d253c211bc0d7046d0a3e32c865b07c6176c30a812301be0fcc1fb83ed051e18f432c865b0bb6197489a871b0b760f0c6f6471b9b4e05846da463d84d6458a147c5a11a9a35142dd8d3b046f092c89a911725e1048e32d865902460a3c11b84610c7a0f8c1f986150e36176a31ec23701be048c147865b25ba0b6c3bf863d1a8609ec369879b08d210d421d84391a963a6c957463d824618f4147477f846e09ac06f92ce846f08dc3bf4d7b84d64b3a11bc28f0502048c32d865907c6176c30e86150b421c6c6e08e0b07d20abc11b8df68eff048c393c7270c3a351a393c26b1c2916660ba8518851f048c1358d3901ae4b3c32d865d059a0f8ca6283f30e4d048e1478d7b024616641f183f3296a36422ccc1231af61dfc14782850cb619742cc809f0c2a45d46bf8d908b33048c0388d7b0efe0a3c1428d870112023403180b10cba0b6c1e48d530072166400e80571b2235fc22d9387284248bc6ce8d8500ee069421d82ab221535fe6c38d9f255210f46ca838d1bd5166617091268247185409143c980a604ba091cd7b051e364c1f6877f050a361c17082db1b320f246ca83910cb619741e181232452173c0c6819b048235fc6a98d85007203ec03b85990d950f2602b865b0cba0f226ccc28f050a361c6cf8d7b1b260fb421c877f011a0b6c6c8838b1bd636548898d9908aa4aba6f5c9130bca37163cb878d084d366631d86a89af70a3c16694c48eff0a3c16680df29891c9e1e18d908e370f8c135828129da37c46df8df507da0abc6f694eb0b764aa436a8dad1bde1c9c0f7825c8c7b0a047b4865b0cba180602e83ca80b7016c09743c987320f2a11bd2a91c020e3430041238cb6197400e91a48203)) (q (ReplayFast.packedGroup 6 0x10d40fa81fd1d5e3acc1518def05610cf637e833c871311641c483e09bd728bc16282bf058e3ae47598ec7035a02246dc43899d363b0c1fb8a2f00620e241cf8ebf086e4b24a288eb31bd63b1a74dc40b23dd3a6672680f51d821bce75b830506360c5c18e83151d561bcc75c4d51849a206c366807c8e4f3aac0d6872698eb3b0c154881b07de34d47588c751e2534d67618e3d0636131475546b5872e1ad23b1c1611d6d1cee0338029003200ac0498ebf087e3af42d9840725b51c7e18a8eb680cf019c75e87031d563a9475b46fb88aa533237ac4550a2610ca2e1c089081b455475942b58b420902086c6131d8102b62268ec080cf170c706810d0b4202b418287031d560ad40178021004e1bd475883091d723adc03380ab035e069c7628ead08b20dec9428f391d663ad40f7824d046a448c3648e9880cf1c0c75580ad0dea3ac475b83091d72170c706840d021a168418282b5034a1bec0338eb506f20d9a033c2b51036103408685a10b8638341268d371d661c0c75580ad06123ae418280670e3e021c1b48d348e3f206c03382d900163d3439d46fb85760b0475a8eb31036093469b46f58b7604322e1c40f005e006c6a8440d821a1034760843d0b663b1a206c02f086a4772086c02f021a0f82139c03d0202413475f410d889a3b0451787031d56019421a84591d8a06bc15a84531d7e022c3e286c9005e13041ee8ec307fe103475d827b1c1902b605684591d8a1c0c7558435035e11347608a2f01ee0ad42298ebf01161aea056c02f216e043485a86cf102a38340568eb104e63ad42038ec1103609ec4418eba84e700b40d28e9b0572170a056c8151c1a043485a86cf0df644441f182b50dea09cc75a80ad1d3509ce203840104e63b022dec5bd00f11bd612681b30b7b0014119410d8e063aac7b48eb91ede02cc0d38e9b1d5a3ad440a810b021a383437a8eb1049a0ad40178d3107c216842de82391d8e1c7c3b186048deb0b1437a4f6f8e063aac07b81369ed31c0c75580f7035a04da74dc7031d56019415a802f1ed20ae415d82b71d623ae475981ad01123a6c89c8a2f23ba3b027b4c021004e06948c946f5804e00840d280d30e063aac0168d31035e069c7628ead211a042c2df82408b871bd476385c304813a6e8a391b91c553a6603e83e3216d1eee75f85a112f5171622a8ebe8b7f16fc2e2864e856b3a64150802d047e3a6474d8ec7056a1eea74dce99054200b48ca4e999d620aac75982a11bff00b41344dc5835e1c4a3fec063087628bc89c878d8d9a09ea37ec03107c225ec3c183dd086a116475f8ec71d8a1bf475881fd1d661794205840f08023b0c7068ebb0aaa0e346e288168dfb1164762843507c6102c20784011d86383475d8555071a00f440b8f6f0f2e092c3c68eaf084e07dc2f28eb28deb10f422384431d823af475f80930ff91bce0d68065145e1bf43c386c90d9a447c3798137001200446dc8ec7020a3af421c87f1055a168437a4787945e34c413d8ebb073a01dc1f183ed1d7a16ec1ee46fd835a01945178001000e000c01d81371d5e1bf489792c70f0e16843f88ebd0b863b1c6dcc43d056a44e26b0ceb9035a052475541b3849a06ca699c43708cd34be01e838b088e0f9c2d083d70f0e1b4c30e94cf1d691b9e3738aad835e3582373c3ed145e111c03482af01121f143648d2f0dce169475892c71d5e00ec03c8e9b09963aaa373c089055e111c0348a2f0dce1e1c3e286c907da2ab2697c069145e1b9c3c387c50d920fb42d08aada2ee1fc212ed2c904823acc0f482af04b90ac6044826d0e6d09ce13d8eba834b2ab476081a51a5e36e20d2caad1d8228bc1398eb1034a06dc0da81b905623aaa517c0df145d34be6978f8a85633ae4756929905620c247b44d2f8376132c76249a586122692556ca2f155a06e475c4aad9f1609cc7588aad049a376a556c2731d6206949a480dd1bb52a96102826893c31b2403e481b81ba28ba139c1b704e51eee6a28eb8867b16ec12042739d5606e475c81bb1d8a06d475680cd04e6090411f8f730b420c1476391250df61eec40d427383723ae40da8ead1bfe033c06680c7018234bc69981f503fa3abc759833d03a246fc0e78aad13c22a9429581890e1a1c2c348876b04e629ac8fd82949bff20540d280cd1c1a3df496092c9048a3abc74c8eb3060a093c6cf8ec701120abc75a8eab0c3a3b046ff80df036a4a6435d4f7d9efa3e2e0db8eaa9efb16ec7be81bb1d893df62658ebc9ee703348ca4e999d5e093c74c4f6b8c3a3b027b4c0870d7522d64c980891d65206640c87c5000a22d2767c0f11d693b260e1813e9d4b13140b08ec29d370ae496382451b3e3aba74cc6151d69382e14a826d049e29ba700c2a304da0b526ffc43708723afc4bd8ebc85a70a8c136912b05a537d62658d549bdf06bc75581470dc71b8c7064de99d6e459c7574ddb8c3a3ad26e1c06b01da034a6e0c3ed07de3b042b18ec2855b022415691389b7b10e46dcc437087a3af475f8ec70b6625ea6dac40723b5367e1258eb706363ac26ccc39d251536560d68d839d6e0c6c7554d7f8f021e644894d7b8c2a3b1a6adc2a105460a941548eb31d623dac76346e38f2a01a475a80e1049e00ec03c86c92246356c75882a503d61dfc1198ec7060a117422b8ec51d7e4ae40d781ab0dc6) (ReplayFast.packedGroup 6 0xcc75d83bb044d001e006800684c302b40fe82a1057e3acc1128ec1011205ac75e8261055d05ae40a8e0d0b7605ac1c48ec4855f3aec40a8e0d015a3adc40d81fd058e0afc75982c507c608f475782251d820f3c1c58421055e38f418e86aa855f205470680630b421fc40a887811bd63aaa112c1fd057e3acc1638ec7015a206c40a8e0d044a0f8c11e8eaf1d6e101c20d84131d7a3b0c75d8d2f18e90a062038ebc847b00ec12780790da21cf47004225844a45ec75e4225844a08f46b38ebe847b07f415f8eb3058e3b1c1128447015a08f43018eae84c32054706824f1d5e08f60fa928e844b20547068ebb07d208940fe82bf1d6602b4166823d1c7a382c757423d902a383475d83e9007a08940fe82c71d8e111c15f8eb301120b1475c82a1015a08f41278eaf1d6e058463a423d90362054706822f9b2a1b82112c1fd058e3b1c22382bf1d6602241628eb9054202b440d88151c1a168411e822f1d7e359c75d803d07160fa41129190845f3b1c7598089059a205470685e50722089456483e91d764a3c757829504da29f2112c5a1088e206c40a8e0d00c6093c7578eb7251e3aec1f48d2f07ae3b0c3c08151227206b475541fd80de02b440d88151c1a018c0d28d3103fa3b048988ebf011608bc75e8225087e0e4412786131d5e3adc76392c122ce228c18d8315063a0aa42d085b11d723aac32781ad22721e041eb84cb07c60fbc1f48ec51d863aec6e08681131908be0fe8ec100de069422680d3005616ec8bf422583fa3b0403781a5044a3b14227883d01a63acc309850c844b019c0d284cb0dc507f605688151c1a0a0475e843903fa16842da8ec705520034003824f1d5e150c302400790362054706822f006a001c01e803b0fe23aec75787850b3a07d439e91970449003621c88151c1a0fb440d86c90da6447c3cd800c83fb0a0475e80ad059a205470681a525823abc01d824f045e1b4439e8d5f048207f47c340ad9d6a09846ed8ec1015a3ac415c82818b760cf2056cddb1d823ad41308071034a109c056843d086e3b1c75f82bd0126034a056ceb51af63ad405682af1d660aac6ed8ec1145e205470680630b8a022489c91471c560c14213826100e2019c0d282b31d7e024c06982bb05023ae2159ceb5015a0abc75982ab1bb63b0451788151c1a018c15985c5884e0abc75981ef1d6e3ad41308071015a06940598d6105760de4069861505ca024c763826b1d7e17946a64427855e3acc15588151c1a3adc6ed8ec1145e3ad413080ad00c610d422c845308b63b1475f8ec7056605240d78eaa8567179404485e2855f205470682b31d6e092c7578eb5070a0aba159cddb1d8228bc75a826100e202b40d28eb70b8a463c213843508b2114c22d8eaf1d8a3afc763808b25e20acc88886e68b8b3adc6ed8ec1145e3ad41308071015a0694759808905564bfc8a391110dbe1714069843508b23b14373c14921563aaa2e2ceb30126224c2e28ebe8dbf3acc0448a2f102a383403182bd05763b1c75c8d611b7117162d9850d9d8e179444a44279bb63b0475a826100e2205470681a5231e259c2298ebb1d7e0dfe01e810084c3187475e80ad102a38347608a2f07da10e41308ebf0efa45f2140c3091aa9098614081a50126462c7588ec11d7a205470686151d8e0acc130824b1d5e0dfc16f8e4b21ad0dfe40a8e0d0c2a3b1c76082b304c2092c757861b1a620abc75986e71d8a0dfc34f828d22064ffa1bfc8151c1a0acc130824b1d5e0abc75986e71d8a10e451780ad0a1a40b475d42af856e4c62140cebd015a34c415786990d3a109c30a861d1d8e3b041408eb1110e53cc2e285b906fe3afc6a5871f0c9d0dfe40a8e0d07da28bc6bf917c850309ac21a88151c1a0acc130824b1d5e0a0475986e703de0dfa130c8151c1a28bc13045c59326441c14e44278ffe51ca157cebd1a62109ca39861b055d109e30d826b015a10d440a8e0d1a62185430e8ec71d821a7c141828d1d663abc0f686e706ff353476285e50b890abe1bf8eb6845f0fb43f4410187e60402056cf6b0ffe185476380ad1d62169475e85a1045e49dc75f8443011601c415988151c1a018c0d28a2f055e0adc8c782e508b20a047628eaf049600ec2138ec3225206bc0a58eaa884f0fdc2aa92ea855f28bc30a8ec7015a3ac42d28ebd0b4208bc93b8ebf102a3834759825d220a3aea12ec44304b908be0568eb10c2a3b1c159840708023b0475d822f034a01c48c78eb30b4225ec760843d145e20547068ebf04bb0e342f284270f1a1e3a117c45908a63b1475f808b02d7100475d88151c1a37143fe40ad9ed616849648eb3034a185476382af01120ae47c380ad1d7a205470692c71d5e00ec12081e9086a018c0338a2f07da1b9c76284550c363afc1c885e5045e51cc13594f304ba0d2c395872f226e05d435b87930dbe3ab40b58810845f205470692c71d5e00ec15c824103d239340318d3105be1be46cf8eab1d6e08bc81c85111d591be65648a9514fa175437c40ad85720cf405646fd84020902371cd831be903be077914a8b7b10e41f2918485633af475885bd05623aba2dec2a500d228bc21a80bf00ce06945ca8ec708ae117475f8ec501161e54556914d0f8a44443648df5097e0c1476185bd20e63832158c2cd0e361b8a0fec2cd1d8e11747628069145e))) (q (q (ReplayFast.packedGroup 6 0xda4a6480018016001c06a88151c1a01d403e8001000902be0068eb5001600243818eab000e2054706800f000a06bc76292a300fa1b2489180af1d7a1dfc3538ec6815f001c3818eab254606bc76281a71d5a002c05f80b9016e20547068067015e04041398eba820301741cb803303d208d42d091c0815f001c3818eab254606bc76288151c1a0fcc1fb80af1d7501f600387031d564a8c0d78ec501aa2054706827b00fa3aec3ca83f71d7a02be76c8ec2800b002c00380d5017e205470680630f8a44e489486c9228e001403e823507c60f442d083df1d79003e3818eab000e035440a8e0d0112021c0578eb31d5a0e0438e400b800e2054706824d1d9d00263818eab000e035405f88151c1a018c75c81ad00163ad407a8ec1001e3ac418492c500123aba007c00b1d6a003c75c88151c1a441c757803b000e3a643818eab01ea3b040d680d500c6454c4c981ff1d6616e415686cd0f0d002e00788151c1a002c127824d021a3abc0fa8eb08017001c06a88151c1a1c0c7558eb9035a002c9a48eb08017003c40a8e0d001600ec757801383ea001c05e823e80171c0c7558eb9035a20547068063000e0354894800f1d721c0c7558007017a0224000800b1d66004c75781f7021a04043649123026e228c7584137861208ca086c007017a2054706824d047e3ac2080c00701aa205403a8e0c8027003c3818eab1d722054706824f00263ac4184886c802722d4007ceb9001e004c75840b38aca1bea009c013010e3ab40458ebf01123acc00380bf1a624b2475b85b10cea0c54327851528c9004e3818eab035a001c06a80bd102a383403187c522721b243c08101002602cc75a8ebb021a093c75792cb25823af42d085bc82034a8c00340b38e063aac0d688151c1a018c00380d50f8a1b2405f80b9016e019c69880131d6a3adc18a831d015a3abc6ab88831d7902b60fa8d98802720543798e0c801f0c143818eab1d7206b400380d5017e2054706806326924b141268eaf1d6a03d4760800980121f1489c86bb0d92451c001800f04f601dc11d8ebb07da16848e08ebc8013001c07a8ec10e063aac06a88151c1a02240048eb3026e259c85a8ebb0d9e09ea006c0f1000f003475e8013000e11646e28ec4800f003475e88151c1a02b40038eb1049a004c0598eab035a3ae40d2807125363acc152881b02d61b2436891230e7a4bfc16a878b0b4209ac757910307c102ce0598ec1001a3af405680071d620a9440a8e0d049a019c0d2813f060a05ac3649123046608e400285a112f6470475f81011d7505ae0598ec1001a3af440a8e0d015a001c758824d1036043403e8ebb07c6473a009c0b31d82004c0068ebd015a001c75882a5102a3834126881b02d63aec01e83f30dc21ca404587ba82d7004c0068ebd015a001c75882a5102a3834126881b00c60e5c0b5913901163afc0bb85a10e5206461f190ae82ef003475e808b1d7e114c8e0416b801a3af40b590b702d6003475e84531d7e022c1ee85a102ed05ae40a8e0d015a001c75883e31aa1043601e83f30fd102ce309810d001a3af40c880b31d7e3b1c0068ebd089a0694038810d03fa05ac94d8eb30bca001c7588013015a0a9440a8e0d049a3ea497f41fd81663afc0458177001a3af408681918b42472a0bbc013015a001c75882a5102a3834126881b00c620620b5ceb903623b143a991ee821b003414040b3801a043475e4013802602cc760401380263b1405680071d620a9440d88151c1a093438187271d72003475e8071087a10dc7638ebf012642b2059c00d1d7a02cc76384431d7e043620390ae8167004c76280ad000e3ac4152881b102a383412687030e4e3ae40068ebd00e21cec8564013815a001c75882a510362054706824d0e061c9c75c800d1d7a01c40d2843b089211047608ec71d7e0b24898400d801a02cc381810c801b205470680ad000e3ac412682a5001a3b040b5881b00260fbc3b18ec282d716940b5410d801a3b04086816b8c263b1a086c10d0b42205470680ad000e3ac4755800d1d820a94126881b034a3c4c22380a51a6e132c7598ec5089e4a6c3a9410d815a001c75882a5102a3834126881b00c6043476385a5088e263c40c410d821a00361e780ad000e3ac415288151c1a093440d81a50efe0ac41f684391d8e003475980910586034c0368eab02ee208c0b54177835a05dc75c400d800e3ac440a8e0d015a09343bf8ec7079e0ac40068eb9059207f40bb8eab2416023c75681ab0d4e3b120bbc2c900ce069469881a7035e3ab4762808f01a61844717869f0322143c0bb41fd800e3ac40448439102a38341f680ad054a093440d816b80c605aa006c0071d62022421c88151c1a0fb405682a5049a206c031800d02d71f144f0400d835a1c4a003c0ad1036205470681fd05420b1c15f8ec71d660894760843d001a3af41f6823d1d5e150c00385a10c09001e40a8e0d015a206c0fe82c7057e3acc1128ec1001a3af41f6823d1d5e0b340038eb71a6a1a0477b85da801b001c1128ec103fa0afc75982c71d8e0344056881b102a383444185bb1d7649dc12e8ebe800f07f41638ec7015a089476082bf1d6602241628eb90542030c40d88151c1a0f8c11e8eaf04c2001c0b58ebc800f0f8c21e881b102a383400385a11c7a08bc0fa806f102a38340338035007a) (ReplayFast.packedGroup 6 0x26024b1c4f51302134449c48c583b220f2099d0a309f23714036806f0526029485180cb004a231448e93c109e626040998f990a7e134429e8963108e10b4a224db99b723f026e2d0a30cda031c27b81330a7a09726e0ce771ec239f26dec06f00d639d26dcc5a51f91367e239861e9b3314d42b74d95849e39aa6c1d49105692a8633086651541186603586188f670b043d94d7f9f661a047de4d7b8a7212ea6b6c0eb02be538c25d4a8f89be136c5a845e7a4ea179a026c04d010129de53b8a8e9acf023c80b4d61816e02026afc73504f9356e1368edc9aaf02140458eda9aab17541134d518a6a12ea6a6c125096d352e327848f091a00ca6a2ca3f1496277c3b24d37807e480269ad2cd133934c602782269a5f11cc7f044518d5a11442b748ab866e19bc455405580aa089a63ac4770c3d2e560488f0e96a706fca724b2f8ae6085c2c848df91be19e2556ceeb1fd609bc7f34a958d564e1c35642a381120a8c89c4a7d811202147794a2fa85a2dac2f88d0a9447085c9da890c941b0d2c52549e1841245224dfc2af0b8d131e0b384c68f5f1374240853f0f5d0f5e1eb836c937305a44aa499f82d2206a4c6c81b25ae48f24b3c653216125561a886c710351ce6153809b0e721afa45ac6511e8922ce35687c30a7a523a451c0eb2345131e263836c912b06e412e4893811a0a52443c2a501c252e4126932891071a7422690fe9083085c420412f805e007c097483d802e0084035883c90db19dc19d483d825e0592411cc310a56287240dc351068120662948a0c902b539486981748e770bac10b873a90230bac39d47ff985a139461847fd80ce322a3f8c3b1001d1fa64958a1c8fc31a7434d89030b3d1f566308b8b1256289a3e2cbaf1446046461f47bb9f46145a180cf7f0601107620e861e8f67191c320864d1549041e0838ec88f2b05ec28e479389e242dc22c8f8107b90496092812b0065114607984508f1b14a49c0427d8be209f20b9c02d02e51c76066871c8f1714b492547878a560612372c43f0dc91be620286f88b8b14d42e2426180d609823c2c0d71ad91e0616f895481830304a24471b8bee1c6a3bfc53124ad06f604289b882fb06f40be477d81d248a23b2c655248d1d8e2fb94828e7717bc807472f8cae48da394c65124811c9e2fa9352886b10d48224173803605ca38fc5f128351c761af940a8e370d1ca3447138bde1f82381c52d26a11be622682b28def088c11381f701c51bce07292288ddb194432b8bc08dcf0ff48eb409784de025a371c2eb1c611b8602b8399078d1b7e0df929a8d9f0b0c91d42938c8a38b2033c06705260fbc1f583e71d2d019e03386cf07ea0fc474e46cfa0ca0fdc74a406780ce419a362c765208d1aee29a84ed0add19d616282448c7313c493246298bee4852308c669269918163038e888c071ecc33f45e58a9a483a2f1c48121e9168e33583d10b45171627684b48a07149c0b485028b87196c7bc45bf869e4b9a228c451000516f633185710c864ff49b845b986c646b22d8d35b274915fe2b985a680cf019c83a4543a71e46d203ec34700f91456042806301ae4ce2286c5ef0be62cba252d07b0a35114e3298655192111262bf82688887493414a42b38ada0cba147c2b3051e3b32220d4db0741109e195832d058a1bf2206c2c5048d0ad615a86ac87af43b418643cf8cca4542129c72104a50eee10b832287131a2417887f48703010c1da899f01310c8e32b87fb0d221f3c3a58322867b17cc10c87cb0e860c8e5a9858e863f137c33f431d8446089c2fb916a862b15cc333863885ab16d44a442d38cc244fa15fc6670f521f5479242b5870e4e1c355417b82ea05ec0e0851685030a0456942b3812a0a3c7aa82771ecd0ac604a826f10a90abe1d090b6855b0b148fc4281937e2b3213dc27704de3e6a139c52d1f61098607589a684bb4624356425b880e475a11fc0fb0dd507be0f786f704b508f60dc81e7017a0d9a11dc0b70182079a11cc7f90c5a163211ad34d0d8a1c8a004c347001108ce22b9248815f085c0578302845f19c433685da844b13949d241ff838e1d4a0fec21705d644fa0d2c5ef198905de2f788b282d7195c84b413797762a345838e7f177904363169090820318a4312852d24b502be41d8590815b024c22a92ac81431914326832a80fb0b7c1c3406785260fcc74f4013a92a0784069400f8a5a046498984a4801b1bb408f400b89aa1322004c5f7260d001e07480a0800b10ec0d887c480070b2495840018002001c0788d5b1d69000600380011b7a4a8a000c00900023ac40018d45000e205470691091d5e093c7674003800601f4368873d0d92447c00480011d62003475a8005063e0c8c0058ebd001e3abc206800701aa3802007c007254602f405c80b700ce34c40fa80ad1d760ad42de400b800e4a8c3818eab035e3b140d38ead102a38346988389211a16fa002c00700061c0c75581a71d5a00240008eb1001a3ad406a80bd102a383403381a5000a3acc1698de8800b4ad40ed92848007000475885c30e063aac00380d5102a38340319129000600ec35d8eaf060a004a000c0091d6e0dec40a8e0d034a001475781eb000e035405e800900160004364912304660c140068eb505a63acc11a87031d56003c9429309034e3ab2002c00b000e03540068eb5015e)) (q (ReplayFast.packedGroup 6 0x232e46580251026450c6298c8b04b2421c5ed48cb804a2cfc59d93651621227659885f3004a11f4937484b994e522401280b9284e2e5c175884b1c89225e1098b9e912314b42948a34911b509c8588ca490ff0d441b64879804a3dd243ac025140a28e4438c2170ae60ba49b790ea90a3214455f48678ae6219a387c57305e219a411687f7281a1c3a436cbe3137228e2433c2f10cd2472440d486185d600946518ac310b724343a5831490a3243441d8e7e9097162c896484784d2493416086aa908317cc2f78b3c904f209c99e449d85d64a9424e933e8dc7114c6418c1f1902321c6458abd0bde149437148279abe1f4a371c0250b031fe486c8220898f13548794357a2420a6a110c90d172d07f6330915081970f047d384b8818f085c3a240b9992e50e465640a583d24a42038c66d0a6213b4037c0170a8e2744228806b8a8e1aa2030c94d03a21512012c689183d005e05c8017067202e400b81fd13020184052868321f613e48068f99123a13440eb884680471894317925c804341247fc85a520ad005e43c895b03fa008401285311396148400b80b9066614cc035891711ca26c4011886080d725d4465934f109500960fe801700c2008401280cb018e01c403584f100de1544258822080db11f41c44025817200840fe81d70a75005e01081fd002e2662011c47d02324da200bc0611302198c1ab867910161f0c05c8521002e008c2ac853d0d5a0df46aa8dbc8043005c01180210baa089c4208dbc804301b40fe80250046018427885cf0baa01bc2c0802080df02e406580c700dd008605c8061066613c432e80cb018e01c4035802100460bec327848709561544110d261084101be935837b262d01b605c806d06f60ccc263406d844202e4037806d1b7a0df419384c783fa131c4e5898100c21ab429e88270dc5210605c837d0c2a186c1c1863b0d55209e41389b1122e239441ec119204d209e29586028dc721846e288508c33092468d44c783ae02e2110c0170046088405c8347002e008c911907887933ca4713824b1e4107f60f180b883df14c4933419d84963d6a099d1230d9206ca064c5f9242902e626381ef033a032405c8133066e13c430c83c9017204cc19b819d03de03242788619240607f447289d5136224e42b9847d0cce1a2448682eb233907f60f780c909e207f446d89a9126211f417591bb13a507f64658661017204cc19b819d03de032427881fd0c33480c44b8867111a224443f8871261619842b9847d0d121b8a263c8790792131c4c08023002e02e409981ef044e0cdc037806b0c32239418f84df101a1db441e8827287520f61b88942904f01bc03588268c33199c09980b9098e250c4c081ef066e01bc035861913aa24c418f84df101a237c3b68371104f093c1248e6a8c3304cc05c8337133207f60fe8920898f07bc06480b902660cdc038806b08e610841d583c90cce131c47289d5165e1f4c49c874b1219131e064807100d611cc21083ab017204cc0ec815503de250c985880d0eda0db41a7930b100601bc03686730d5a0cc42b0864d05ce12d426388db254a2eba263c7430f962cbc17f885b023226a21e4c1ef033a02e40998337139e23844ec86630cf6200c420893483df175406441dd86960a5a0cec5cf0193029443a900d033a085c4b585c9026602e419b9227014a21d40ce894300de01ac4b6866103ba0c4c06486c3049e092473140c98172029409981dd06260cdc913887512da4c2c40487d90cc240340ce821712d6084c44e85f904120324036806b004646b42fd86150886484c1348577052e16a490b82490496238c72381ef1c6d0776099806f00da07741a786730661077605c8133066e489c052894312da0774985419d817204cc8068337244e029443a819d0b9225aca6c929712dd067680680a5244e25b498588030e86452448e4133833a0294099897111e6403400b802325fa02e434080a510ea01c4037806d0ba617344b5896d042e08b47cf94b11ea50a4e26f860284f3106c30f419da35602e2099c86d017309e44a18133052602e44688981063e20343b6819d00de01ac1b882cd098e23f49468209104d02e64ad80c7017213c430c812903cd0a4e46581330cc601b44ad84f50c32044403783c9064e198c14943c992860d3ca4b42939e9623da099c133133109e6099827911ca0a4c4c0849312b613d41e4429388fa14a4272867f10061e7c250925f008e202c3e1855304f2031c05c806d1b8a157c41e94b90d9644540f3817f1e6e047407c80fb1da206347a8427992b604cc4a1806d00d609e40888963130201840b284d51bb614f414986630cf220343b693df06d9131e037806d064e0d3c9274293928604cc4ad827912c62604036806b0222059426a8ddb0a7a031c05c81e700de14fc4de85331bc20c9c149834f0a32131c49c4de1928604cc4ad827912c601ac03681111302059426a8ddb107a14f403089170cd60ba4356834f07ae4d143a24ddb80de01b403593210f7e1f1c3a1876d06da0dc41a782cd064e371448b935f041239d444b4dc58cc652b24b1c11109ea1862462c0dd22d120f6038806d00d638e42658e82879301b44624279928604cc4ad89630caa124c1f1806d00d600840b2883d079205fc0ec8981139614a47438de11e0609e4407496389aa258c4e2852909ea) (q (ReplayFast.packedGroup 6 0x1194231873698df03a414d4c5b8a4e2fa262bc5271981309e109928c893f18bc24f4c1984b243825f0c387039e1b8a5e6c0cd27b12e7e2f88a4896f32cf433989bd00252c9e3448685164d1eee32485470f7601aa5b7c34b0b8528263c191f10d510ca633983330651206640c8a090a562eca59ec3630c1646b2553caa719952cbe05e9228921b136c486437386e61a7a580c3bf27a527bea3e89ee827b04f41934adb89be136c6374ac7a7e213949fa4a4d89b6293213acccb0d1e09d45234ac5a36e0a6a560c57d02492ad605f80cf03cd26f6339836513792a9e2948cb8953317bc66b41f3a91e07cc1b645818d121602050c0a10df92a5638c845514dd2a1e26f8ca494df121c29881038f2a040c28e4a5d8d3a1e5251cc52915a128ce9d38a8c943722e42958a7693c70d941b189ce93b31974243864e939f11bc23a80d2936f0eac92f4935a3420ca2196c16102960cb2486c4df15b52346160844890db0d8c0694867891a123c21688b10a352186509885b2749015614b80550535216e4688c8690834d5c3f34543890e150a40cc52d10311fde4da845d1d111276291849c8fe71a249c2400383c2000a037c52f00dd1c3e296903c8d770d7459745438cba150a2c0c68518990c0623e8119060212821ebca4f0a5a29721e3ca9514610c561049378844300bc45840c789b63202038c221192243f4648822111560884648866d00e217940958531090e197427992790a8a26dc3f94071818e0f5c03887f70ca600941e383150b02315c5c48c5d158a2ad22c0c0c707ae01c442083c70fee0c54329835113c6160435d870f059e148ca2347f78ca6009460c8c25179a2a9c58f8c230be6085416785230d22425c392834f21061d4c61440718442324445580708d772c0439d8b3c8b03273c53740719922088435d853d0b9a01c41eb80c710b60c540ec87f70b01216e60c8bcd154e2c7c49a8c28878f3e044ec8752818f088464888ab018d04ae2a78f97037e1c62063c22119220f5c063866d0cba13cc93c926b136e04ac1e340c79156031a387c653173a120443040c78c52173450d885b062a0bc43878c5715822e6c1a880c68e1f05a4436870f10cd0c565b78a9917ba0bac48684810e960c5250dcb79179928162a8825c90db21b462e470f8ca60094240870e90cf194c0128ab515322b1c240886693c72b045cd873b19391aee9b386130d75216e3298025143628e45028a3313c60bac240885a8fef1fdc5608b9b283a32723fbc169150e1fdc563941d195d1fde32985730cd212043fb4a8797122e844c68a8696f3194c0128c2316f230a45538ac5890221c22c0c653146612042c043d78442324462d8c270b9a32a45cf83d711562f821ebc66705d60d441eb822d15890b4e17482d299271974a574c919922323224ec4df0939324664388d11921243e23d890e9923321c5cb93bd1579317e0b49232972b3e0c2834b3984b24f0a59bc3ab02224f42597c67306660ad2564c85105292b0e3e487dd27852afe30184b488a3114435440618a6a121c0304a958a4e320a509ca310a5632124ecc1c713ab4f641b349d39856317c1a88be4939f2b145438aa715920bac38f49cb86fa23f24dfc35d1cda238a4dec54b0d5926e635693e30d5526c61d58d7a93530eac4d3d1ff122926664db83c6862b194c012831517c52606336845126cd25d629192fa92e30be4196496f89be2cda4b6c4df173907260b281c9027d25ae8478bae855f536c15749638c9219344df495b83ca2382171c2e305ba074c470943701a5250e3a985da9273198c8a84935842a39fc1679424802f005c5ca4931802e359a490c0171b05247600b8d4a88a3005c2284917802e353247ec0171529049600b81248dbf005c36f42b5802e0ad2056c0170159004e00b80128007005c0014469802e11a247bc01724b123ce00b932c91d7005c8d848e5802e466a471c0172921238600b925091b7005c9c348cb802e46fa17cc01705f1227600b9428912f005c4d34891802e4aba446c017253521e600b8f3890eb005c8c64851802e48ba0e6c01703991f3600b92248dc7005c86b40d3802e034a019c0170065180e00b908a8b034f042e68a1310ea278a24ec53f0c05114e47587d28443320422986e3190e0884290852f111a23443e68c1f08a600942c0802509ae11f4a49925a8443114c3718c1f093a1f3464388511122223446884d708fa114c01287f924de4364110828090a319b42f286590a8e1ab47c0884b037e05d424788149097151c4a694410a351f36371849d183e1f34648853324e22ccc2e68b9910a2324a3e6c1d708a61b8c60f849d109614cc43c8c850a5249c401285cd10822cc43fc87cd191239fc140934a90f349c40128c5b19422ce42948cab0be21a4439a8ac5059e225c13e484b802e19b42a389d124a51ace08c84d0893b320424e889d194e212c6438c8d11a221e224ec1e30939029e35993af014d22760eb849d893a212c44e88cb11a317bc64548cb893a307c5cb82eb004a43a4518489d995a270c81a484b8a5a28c224ecc1f093a321c4659489194e212c44e48cb8dc6307c24e8c870a6617dc1a5869f0786329c27d884b1be5127660f86e308a6151c4e88f81190e23441e688db26ae232c6468b971916198c24e48db802e19cc92948d1802e27442a3863b24a5) (ReplayFast.packedGroup 6 0x1d0c17884d50b1228ac430894582223a6a430c5350bbf280c25d84190449162633b833b05e2251426a8129099235ec24581c908322622178c1130d0a1624277853503b2177c1e782f100c22912178c685079e199433d88030f96200432893a313f226a41d582f124f228042938b7e8b13044c314858917564e54332867b10161f0c40187430d0a1d4495f8111139209ac332867b10021d34401874310c21b0c1a88c32939313c4935931b123233022c4c6290cca19ec40187430d0a17bc9d18589139128ae29a84ef0cca4a9400a83ab09762444514c4e1172d28964b48a44921f14d427786650d0a17bc9d189a9079e0eac93c8e388bbf13bc332867b10061d0c34285ef0bbe2eac3a8890f1229177e2f785df21c230ca4c4c4e100e1261e91a846290c317bc332868510c24c6c98689871312118a4a2c945002a27269c88710928b137c66447118d0a17bc1e7467d8a7204a4332867b100619442ba93a313520eac75481ef08f60e245c0852316fd1196232864e8bff1f642d542258a6a35b45014113844a1c444a286650cf617fc63088010f5220243ec84db0baa044c29685c9144917fe33e86650cf6200c3a185c90bfe11ec4e445ffa93204442ff4945928a0894332867b10061d0c5148b9114560e546384a298bde1a1465783ce940713bc4ee81650916074409f49458e2208944a249f98d0a15d42c693cb0d81244629a84ef0966122469789110b9e47c24a2c6650cf6200c29a84ef0ca22514088896909760eac9528c771d6d2516332867b10061d0c34286511d621d442f792a514061f9c1d5852724f22e3a2fec6850bf91c4656d82251289044e332867910021ea440487d902262e244fc8b8c8227160c332867910021ea440487d910061d0c34286510ea24d7c3f380450be217245128395022631544a58c730aee0f443888e46944b289451483071459251675c8b8b0b06199462c867910121f64401874310021a149af85c9128a4e4c8a849458ea2011434285f118a625146348a270aee0f4472381130e2316ac241822d257a07c4388821a9d73199462c8679100619449c98eb78d0a3dec3f34adb8baa2b6a5c9c6850ca24a9a56dc22527261a143328c670bde45424fcc3070b922e4a2ffc751171508960ec89f9044a19942ff8adb0cf220043d488090fb2318462983070b9231a24fcc5d5044927268dd8c68844b31942ff866518ce1a142f7822518c117fe33285ff18b2272488e45ff8bfe04a4342866513f24e9475b93a893f303244fc4eb78a7251fc75a81670cca19e440187571716306c064834516553ad6243945d0e3117fe63385390bfd27269e983ab0f9627245808c669d671a148a84eb18ea22e4200ac6650cf6200c3a1875117860114400874d05d225643ef86850ca217bc2ba9269254a084475891990fea0bbc1c780150ef613841da4eb1808a19ec40187df0d0a19442ba9269254a08443fa80fd071e470c8e3467d85d219f2757d3c915c13ab610b935e8d8719949af86c304924fb2755c577045a3a9e1e885aa963f15dc116923d0b560f4458f4ea59c9a252430f4e9f9c9a09144a494709d3b14e49394d83849a360a74dc75117553a662958f749d2f1a147ba4a6d94da2a1410a8afe93f317c4595467d85e22dda24ac5ef0cfa2004342866505d2125495f430788fa19942bb91bb07a216ac18389f89d2b11f48dd4c5b98b628522ffc9a9171517f62f894d48b130f3c290858887ab15dc2fe83d50b4d08c62bb85ff046137a64018743100247fc72349a79bd229022c4d28d075616244d34d578cae529a69bc0db1a6d025e06b8096821b1894086497589be25d2232c64708c905ce01781728643021c6ab41078642041a73ec6572949398e32b914e8a071a2428142398ca608e211ac6690469188603191288203188408042258a5208920bbc68502ed0436345810c85630b341584545a90e1512725c0e51d4d391e32b936e83f71a240fd471f85d21c7a4d4c67f10061d0c3e586850aea26a44e44e39940e149c5d34a4d89be29324b1c64512c538c67ba802319bd2a569d98cc894df29bc21680cf24f62a52717d40726f63dd2232c64d08ca2532716d4071ee938ae327839d0956526a713c97f1ee938361d589c8892b19442ba92a5092a1b0263bca2b0a4e31da44ac8950d59382e5248e018a4e33126fad3bf199928e651c8acc98af00bc2164a4598ae29126f7c4db08fa41ba5fac4df09b62fd25b1c4df16c537164ef8dc51bd7149c6594de19bc227926f4c523148537862938ace9bb7281c2968ba49b8b1a346a24dbd981214ac50b4d83854a249a607c6650cc2303a562c3470bee2b143c04d678d121a145584cab995632da6afd2d126d93556a188cc89a9b302c2728bf89a9717d432d90d09a3750045d44ce397d614a45f34cd7942a14ac5f54caf98c214b45134cad95a214ac4f24cab8a5a2912286c50d26ea31f2654cbe70a5a2852650c4db1749293e2f88ad687af293c1eb8ce2976b136c5da4c5d89be2baa627c6890d0a313a614ccd718ba2fba363c6c7185131765a48c69183230d23ddc52f0f752cee56282968d8f32bc59d86c718b91eee32187ba8d8f096484383510d8d3276072829a992329bc9354b53966217c464544658a8e2d4c356446389d219f4406876d10161f0c332836d0a560d4c1aa91690abe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31344cf8cf885e70c3c49c413585ea00545d786650cf6200c3a18751101a1db407f813506da0d443e2413585e617e433282f50cf6200c3a18015175e1d440888bc304120d5409a9023186d0d5627883bf06a7167c32484b6861f08e4a0c42f381fe00545d782f504d60bcc34786650cf620043a682e912b220343b6880b0f86200c3a1870714923334669836d20fa3ab426f85590abe0d4c4c385410e7d0bce332867b10061d0c5d782f3060f29241ca8cba85e7199433d88030e862ebc3a8811110161f0c3e5880514923334669852b0472137c48c83ab03de33120e4c633094503fe0ec8015060e03fc6668529061e17e4332867b10061e7c2728baf1786082423e82f324bd03fe18386650cf6200c3cf817f002a19444ca8ccd19a6136c4c8852908fa497c1d983af06aa1a2c2c28def01fe07243fa4355975e333429493c7061f1a2461b4307802a18a465d42f5802a31aa179c91507560bc62b8859e853b0244046829c84eb17dc437409da3e621d404e80d284631a3c6e242258c8e49343d986aa83930bd417991c2823b1a7434d931c82274bbc4bf40fd89c2136c5cc4015822603f400a811d194228a41df891109d5047627085d512d9044e0e48015022617542e486650cf6200c3a188090fb204741ca82248393005407e81130392199433d88030e861d44088867702d90726332867b10061d0c3a88111178608240e48a4d072a086e26f8cb48393135409a83bf0c7212dc34c9462826b138426f8c848227044c07e8015026a07642e486650cf6200c3ab81c9151e3d1c3ff41c985d2135426485d508f646ec27086c6826b03240ec86770baa329a07ec135002a03f42ea81c881fb03f409a80150b92175410d892b044b199433d88010f5220243ec8a31060e291a10dc6650cf620243ec811d9972320411285771d4d03f60ec80fc81ff1e7c332865108fa522c3fa82f5023903f609a801501fe03f409a9347002a17d4332867b10061e7c3a186850cee2f0c3a882090b923ebc2ea84fb0cee0cec1218ff9044a26dc10d4225997208b4566421b8b3e40fc2b88499122907b638a821a81fb04d400a80fd01ff03fc0e4c5c90cca19ec40087a910121f645d28b97060e2eb207fc5d5002903f600a85f5026a199433d88030e861a1433b8bc30ea2082402285c901fe1a742908533257e10c42ea84fb03da3ebc08886650cf620043a682e912b217d440187430cee03f4862833b039207c678b921f053d03f62e485f50b0619dc2cf833b048615c481f904f1ff224541c7808b03e2126407e90cf077103fe00a81350baa044c2e486650cf6200c3a1875102fe160c400868524e60d2c0f68c29257e15dc723849701fe30b20f6c6650cf620043d488090fb217c49fa8b31060e30a209ac113002a04d4332867b10021d345bd8a89247a4be209ac0150cca19ec40187430cee1d44088813502db13ac19d8224826b05b433281130cf6005434285d50b9207b42908a1304ea15dc6f483ab0cca19ec40487d9046215dc5e188030e861d4402282e910021d343c48707026a0f441ea85ab07f608b44628621105e48d444441ed8d0a199408992bf002a17242ea816d0cf60ba4400865103da0bc41878ccb197e15dc2408e46861f17c4332867b10021d3417489591786202c3e188090fb2200c383948f20fa48d429f8c831986118c2bb83d1049216aa178c6851462290c5238a410aee1eba0f6c665022600542e485d502da19ec40187430ea2044429881ef28fe0eac75a81670cca19ec4018757103620043a682e9026a1a1495f85f117861d0c3a8804512b220243ec87890e0e287460f8c35124630c40c284630aee08c4391895107f105b608980150b06124c0bf80ff05e20d54a3540ff9786199433d88030e861d4402282e910021d343ab8c1906a2206c87086c3061e03fc0f6821b02da047a1aac53924e6199433d88030e861d44088947f031e3ad2178cb010c52044c2e486650cf620043a688090fb21a1495f8c290be22c7c538401585e20d5400a8bb50bde1a142128ddb079d10960ec83d789b6137c5d94015802a136c65b435585e2044c1eb83551756376c38843558bbe0d54332868519564afa1aac6650cf6200c3a1875117860114400874d05d22564406876d0fbe1a142f7857524d20d5438f8211257e24541778527090621fc92786b706a61cac3c7915d278610942f543d783b20bc424a83d710321c445d543d7892a0bc42c486850cca0f5c95f85dfa71624ac98645898cca19ec4018355266a2e4a24ac4951756125433281130cf620343b688030eae2f0c10485890cfa17b41a5932f1865162624a82f10cca1a146aa92be892b05fc17886650d0a17bc1aa84859a3645421aac66525ea4e8c024867b10061f7c934857510021d343a1868505d21d441088915092a25642418485238904d61aa8135061d0bc633281130cf6200c3a186850ca20bc42c485df145625140ec8a251081177e332867b101a1db42ef8b6322b631722efc6650bde15d484884df14ed162633b833b0cca19ec40187430b12076448789450a6a13bc2ef458985e2044c2c4867d0d0a19942f792f514360f3a2c4c5890cfb19f45858c19170519f6332867b10021d344018743178619f460c83510d8629e233ed2d527922aba2c4c6850bde19f41e742f18cee0cec332867b1006) (ReplayFast.packedGroup 6 0x169c1c981eb03d917765cc8ad08b472e6452785c90b4617744b78b1117121894330866519ae2e325c4c67b10061d0c9e493cd19ae18c48a8496f973217742d185c9171219849c8915109c200922eec0050bea168c2ee86510cfe200c4b789f10a564b6474c90c10d0e4c1c5a1496f97322d122eec5a3149e2e642ee867f21f22e7a2eecb990b4619fc40193910ca24b645bd45a38b92293c5cc85a312de2c7c2ee8ba189d22d4a2eecbeb199652049e445a396a6293c33f88030e864d6c5d088090fb217245a48b130cc208b42d183d10b5617745a54ba1a792515c5e74b11968a13a40128a13079e2c425cfc2132792335c3974a4f973217245508cad149e359c8a84a4f949e29c24adc5772339074e0e9895a9733078c0024b8d879e302c2748be297132e842748bc4970313841e34b7f8a7a43d23b0d4070ec21f9a58fc4df163d2d8e0128d291bf60fb47034b319e2e487c14a4b2f8d3a0a7a58fc4e117392b960e080d295b705940db813e958703aca714a8f882e13ea24fc49f0fcd297e13b8f0c94a71e3c8fb80bd04d124565978268905b24549fa882d168528b65a984e727e928ae2f98b12945317cc5384a25a8fa2c8250ec52f0a31286e3098066940702343478ee31141180e32782070c0521b61b2886c9403451407144ef89de01c24fcd0bd0aa20b94062846893bf2e7c4f8427984f2176a4e7c8d91cce092473c49c9a93e1c4a4dbcac3267926a662484d71881267e2948b40813b17dc04e4945928a2b4243fc87f1ee9265630385cf2899264610288468c1f0d7c307487f90fe45424c4c5f7017a0b6c1608b3a930f292c2938cc692ff0d7c1b089cf271125b657289e7155e317c575466b8cd6199c60a49218bca077c490496989b633924a8cd0909ae33c24a2c523159d24364868af109ae2b8a07ac0f508f1246652f84d714a524569fa85f1105a3312488c9ff0a562d9a487cf3319ed23e6081842d27fe033c93d85188fd70f443f5440d99de0f4464b40b98f0e02e2123c69b0fc2167c04788f68363091c20681b091eb315c45848c58d121a14628422ba12608ac355439d82f206fc0e086ac868b0d1461742f593be0bd2148c39d052122964de88e09107189c391487f8cc219946a6486fa73e3242430d31119b5212e44183de8e432184425872090c3416474683ef20b9212e1fa83e71d1d2066831881920b60fac82c481987ce0fc482f47fb874242cca0847eb8ae6169c93e858e8f1f535c14b47878f0e1e3c67547dfa5e622923c7c3b119a91e1e1d88cbc802b008c00a47618a4e1cae2958cbe8e47194c94a47219d260fa4830471f8bea167a11ac57704691c561d88cb48e2316742ed46c38e221b0c1f483f320bd1c4682d8e8d07da4162383ce230492389236ac5f50afa167a361ce8f07ca3a42241c4830d851ade35b8e60875f387c1d746c79cce0f9c73246c5a00e400c1f2900a8d87412499b8e868d6f3fcc1f68ff68d1f1a3c9808e5b049a3ef2347cfed1b2a3e8233ece5b1fb60fb47e946398786019a319c3c307a9161e15285868c433f041f68fc28bd714fc87a45e786be11a22efc5df1cd20fac73345df87de0fdc802455f8abe39aa2c4ce6b200e0fb4805458781ba093403ac2d9223201d22c2d43f19e21364658455fa0060fa48034541a0aa3dc2277d0b700cd13ae2f3933c894700e401b8000892b13541fa83ef2056093c7e543d58d8a0f549988e848907120c74283eb1d05120e1f78f4288c747bc9559366875f0ebc81f4425842a209a1fcc52f10950f5699583e51d010ece1d98c9509ae32921d9c4d909ba33921d7ce8707d241221c7c72104a90d6e32a87fb0f9e0ec42c6863324dd0d5629985c2825b0f0409681ee868b14fc61842f59bd628fa168cc2f0a4e2872163c9bd0ce614bc2a3806b094a115c216884b005e05d20b4c67300d504062938a4280c3198c9cd401582024e92002c01517e200140ec8061002a28545b8870f17cd01860028169002a13bc0308b7117d22f3c24085c905d646ec5f7416982d200545f641b1858e1aaa0b4c2f5000a00540b481d9195105a627781d90cc64a941d5927918b5045e40182f2816b45245e84005802a0d54002852119c6335c1878b01025251fc75a816717be198c33c88030eae335c6718b71179e0d143148b12800b001405a801517e902d600a8355000a2f9c5b8867f1002198c23e85c917de15dc6ab8bce800b00541aa8685000a4fdc7ba85d517bd001600a800509be2faa002c26b002a0d541c7867f142a200c405880d17ae2fac47c88f516e21c1c3e1876d291e0db41b8855f0a7a10ec54d81b1054e0b4405a80050ec21b541d781170fd61e1c0b3871917d205a41ad43af8cfe200c3839089013606221c7c68516022f7c7ba85f101922c4a1aac01505ea338c66b81290cc60c3c93581ef09aa0eac9d18bec861f4f6c5f54307a6ee2fda17ac01505e2194434287f9100a0bce331867a85e317bc5f640ff85e20e2200ac015175e199407f867b10061d0c5a593c9002a2b5a11cccbb0a5233320b6c67b100620143e58238826b1a241e740ff802a03fc09a86650cf6200c3a18307175d04d609a866505ea19ec4018743002a2ebc3a8811117860ba407f867709de14d44b49499097611ec1d5816d0cca19ec40187570f9620143288a491c020bcc34587f50b0e)) (q (ReplayFast.packedGroup 6 0x1d8c04f8199034243dc01940618c523ebc1a58e4b0ec5017e02f82f5014601143398e9d00c2501c07f85f5024e169c06781131271049e02f80a305ea01143398e9d00c203fc2fa8127019f2cf433980cf13f2483c46541278fbe1262030c17325de04b447b824713b20ef417c405f85ea17d433b805f00c2167c2b88ca70cfe07cc33b8ca7280e19440f68e2f27e22d4c51285f105d62d243d78b4280c3017c17a86770756329c33f830b1c5d017e0228b3d0bea19cc051865b02e6179498a8061048e1f8400c812702e2065c069807f00bd018617a80a30cee011433985e528ea329c33f83ab03da200427d865b0bea4c5459e826500c20e74353835304722a9c51c8fd70cc215dc1098b21133e21ac6ab849716a10d4e07f8045167a0bd47d786730bca0eac030834f048219dc653867f101a1db41ef84fb06a60b3490f861d06d62d8c2de8f74873b14cca3d40619f5e011459e82410ce617941ef91ad0bf6185417a835304722a9c030948886a70bd433b8ca70cfe20243c488030f3e19441a986891eea497c9fa4353944a127c1fd41ed9a364d6c0f642f583b2028a0f9c8030e86501c3288b4b06a6200ca1e87e6823b137c67a40a3823a135405182f50baa1774a038b811271047608e804505ea17d40518673093216142ee9307051247b4213411d808a028c1638b79111e38b2051c0450ce60bd42f680a309aa175459e811d105a2c7c2d381f305d60e7433091bb267e11ec08884b7096a1a744b7439d89be332a0f9c4df1861047605185d50b522de402240a392b2011459e82f50cfe20343b6880b0f86200c3aa85ed0ce603fc48b85f1126e07cc05182890daa167c13482410c9615eca2f8761024a0d3c08e8297059a0dac6328a2718c63b7c60d428987820ef42538288814703fc02286730cfe202c3e1880d0eda25640f985ed05ea028c43d41f3930a213c0f98946851319cc32d82f90b2a193a051c0ff12b208ec02282f50baa25642ee86730bda2cf407f867f10161f0c406876d122e17c449b896f0d3a0ef41e088010f520be44ba847b014629045218a470bd628c2051c04501fe19cc33f880b0f8620343b689170be224dc2ee85ed167a25bc34e83bd07820be44ba84ab019e0e7421889c50146413c79e85e10512406a051c0450cfe200c3ab85ed01fe38fc0518ab521520a549738257069e478c9278c1a938b2ea424e8ba6819f033c1b290a925cd25d632d864f158212d24b7c3c10cb649cc3c784a9154924de2de893713e1256633f880d0eda03fc0228b79012202343ef8295059a0dc44a3405380a6294a2c2d4070ca219fc7ba8585100524de0f993f0922f20343b6880b0f86333463581f3149121ee2cf86d50c9215ec48b482d89c22a1a3b0c12503dd16f680a8b2a8b0b1d844d3449f8f3e127a17ac2f5008a16142de47d58d121a1461f4585985a161426f848119660b1c65a45bd85ea011433980ff0faa19fc405880d0f861db42de82c7147e07cc65a45bd85ea30b465984810b0b32ec65c944b17490bd6022867705ea4ccc118c2c704610bd626d82f50bf2161433f880310021e7c3d4866308fa497c1d585d50b3e15c46ab8b97175a2dfc2de421b89b6086a394c47d1aad16163f48b7a87f7308461e8aab07a223641fd42f58baa0bd433b84fb194e03fc2c29347008a19cc33f8f750e52202c3428d9b0eda1f0c5d78b4b04262bbc55d81f313d116169a38ac710590bd602282c70cee21ec51685850d0a198c17a487b8cee08c44168e311eea1a1c3428bbf14b2337a17ac2f522a120b69fa935b269e277a38ec8d9139e395a2eecc9124d649e41cc8a6e8b5313844ae45a797424fc207fc0ff008a185474445a3a7e61b5207fc5c901fd126697789371c4d0ad60dd885081ff03fc02288f303c600a415a44278cb61c7c08e86490c9605142134353a6b628942f8945715ad0ad60e78b3d06ba26d43fb88f3048246bc2a8926d2919067e1ae8673056903fe1998045808a03fc24c800481ff0d4c02280050692196c2fa8faf262a03fc2d1878081ff03fc32d8045000a0d242fa9315180a17241a98ce327f221fa07fc045000a03fc2fc865b2172067c38d40ff808a001407f849986923a72242c71d04c903fe2e485f5090a169c1a9937b280e1994328867b10fe3d2c40193f5144a2b1c3cf882d0756126407f448586a619949ad84848b4f01142998d4b000912165c284848b471c74134435383b201120f5c1d909f50116022835317ce01141a981eb0baa138464043939d662eba0f5c00507261c6c14c85c9008a0d4c7d7824305be07ac56643938b4601141a983928b4701141a98ba487272b346138b4086a7136c1c9804506a632a44e2811914290e4e5b8835387260d4c2e480451f5e090c002935b09b60b7c38d829903d62a221c9c353008a136c6ed81ec86a717240228faf048600145cc86650cf6200c3a182e9267e046433b89e5279227c416f871b053217549b584fb0d1d0bbe2728e98808b175402241ed9d2e2eba022c5a30bf2001438d804509aa028e37980a306a5011600285a30f02264c38d8f17008a0b7c0f5ce7502c21a3a022ca9b0b922a8433d88010e9a2a24174895910061d0c2d180050012177413585830ea24d7c02289e515aa2b3c17781eb271211844ba41eb90f619ec40487d90bf62b5c2bb91bb0b52) (ReplayFast.packedGroup 6 0x2f6c11a8c1e922f245c2164937a20651d448bd3ff08ae1aba484c5c90baa49da2c8c2a5049240ea156c6db02471e6c09141ed8b222a145c882131659074e16a82ac82db076409486290b064d5c0e984d524d62424a03816c83a7160c9ab81d3122d05b60b681ed1ee9074e0e993a11605245e49f896a92134f94a6c894491ef33f4603822d15d101be92a806e855f0abc85b48e5a39a4a3a465c0bd01760d9a45ac5b32555227621b881682470f9409148938ede24220cec19d1126227412489cf098a38d244ece57098a38ca449c8d9049e093498f47eb837206ec7cb43a1874228220cec7eb098a3d5c0ce8e36910739cc81083e9203d0ab687282ad26cd21ee24a87eb07ce39da30bc61711c921c684a92e890d742f4a2a484f817a47f2411cf0d1fa609dc81847ff87d639ea3f5c9cf1f711f8633a894921c91eee7248f9107da3e3a3d7ceff1c2e0fb478047a3a3de4aac35447899f260c0a3b2c4d919190f7e8e583df25563bf23b1c34706fa1caa2bec5f90afa08742cf472b993a2cea38ac5f50cb60e0a0fcc4870cba4e3c0fc4703809e053c4b8468d8cae2a4233bc24128061bf22adc1f50ab519be533811919e11996578852b13d518be08c8ae28c572d6408c89fe8c4f085c94b419f868e067a306ca33274e08545834225946a2e746128225191d0286337865901420c9a2f5c7f70aa226d22f0c2190fd515fe1d8857e8b1b214414d457f87a2199c92f90dd0f4614f43ec857f0d5116162c2858c8b7f11f45bf45858c5e16143e845bd978e135c5dc45a9933e2d12100c2f70ce608041694101934e0404395457f8bf615fa2c8c58314d916163d2878c8ae32b0c0b2455ba8a24b1c30f42f583be0bd2093c1271471148e1d88c60827b0d9409e44b5a52e2eba24fc09111251266a178968892f15343068f4e848f091c6fc4465806241da118c1d70461109e111811287f70eac2c8431f823227a2188c21713d10bbe2f794d485a30b44291852713ed0b465ad852b13e908c611881a1041224fc2f78bc317e108c65b886650342082433d88030f9607f699e8bae8343044c02281a118ce07f4664939507f6137c149924f0a7a16fa0fec3fb008a06844c58b7880a7014ca4141a1834208c416881fd05de1a2449c81011bea0c4439589a685df208c61b8c310d0a3912168c1a107f6044c2f78673199a0c7c26f8916834308c429a83fb092e0bbc3398427280e11940d082d0892f17bc4cb8b7888cb3dd40b68b3706a90bbe5bd86890ce6109c163ce39127108c6118934705de0b1c34285ef12ce3dd49de835509362b32163c2c714910bbe5038ba5175e2ea434285ef05dd0b1e65d8703199908c61fd867704620fec33b8465092e292416386850bde351224bc497277a0d5408c8acc892f17bc3878cba88cb2e945d786850bde1d92218c1190606162c7bb43118bba135433f886b100604443e5831083430b1c3318e0b0cf64a942ba81a0884f197421342d18cba0b444118427890e1eec23243fb822600120b6c65102da189c31292e4862338340f7413185d21d4418881110261005608c8014873b0a6491484208727225c5644355916a1894318933e844b0bac15a4203840608921a9c5311d69008e34680228203148c080401383a2004a005c00b194d0ca62938b9486171a1c3d743018c12227217ac2df15890b4e1ae8328856b14b418042798cae21c2123c3e91be5074e9de942b14e105de0ed88e2826b4d54354411383ae044c38d8135136a1fdc59e82b4826b044c3c0871b0cee011409a81d3195a091c12b82790bf605dc56b42798cee04d44c9883127121184074825b05ea198c2ed867b12fe202c35787c30a7a156c56842478cee0114089813503a62bac54889e70e062b74004896c83a7044c3c0871b0532095c0e98247042e09e42fd8607136e4ef454c82d317e109e610b8677008a04d43c089930e364e24074825b05ea20c49c48677026a1e044c982df0bee09e42ed86630d1e25fc33d86af10061cb43a1800922921ffa123c1130f021c6c14c8247249a00740ef9126848f19dc02281350f02264c38d938901d2096c17a8831271219dc09a878113260b7c2fb82790bb61a3c4bf8d5f048e1aba17ac75311a245c2123c0090e59074e0898677008a04d45d581d303fb4e440f9c6630725074e2f78bae826b20c40e9883105be17dc9c48c7508e211cc4718942822701140f9811303c618149ab8135195a359c0fe942b1cc629ea0fec1fd152504d69ab8605277a4e445c2830b03fa2c32089c1e303e6011409a8113019e32b417a411382264ef209ac04503c64e4412380cf150604d4540424783c64e4402281f30226091c185c2150219091e57d8665048d0bd6a158a6b026a29a2123d151021a1a2410a92d48227044c8e88a2a83e701140f181f30c0a2b4c9ca9357048e160432891510d2218ac330874b279a2da2123c3930cc22f220f9c04503c64e540f980cf155e04d454f41f38cc601145d58c330cf60bac4018743279a2d1a0f6c4d5136106864018801075639f2086c10d110645420b9c6770bb504b6a2b8baa824f3554a6c8d1a822717cc5158ead160503fe38a8cc8819f28a456940a3a9b6425204fccc10be62d0a030c3492629017e1a58354808b17242ea8045014617d402f862916de3ebc030859f0c92192c2bd91f30696))) (q (q (ReplayFast.packedGroup 6 0x55c1d58ff91fee3984210819b08b2428c69a812f0ef647c227fd1f71dcd066e0bf819b09fd05160ab814489ff3cdc77341459ff2010c8518ca682873fe40a084c11eb901362ed861d0c71010e0a28ff90d9e1da47f981431eba010c1cb84c123d23fea021c04d1cc2010c7fb81451ff21b3c3b48ff31fe249e437394b90da61e6c44e84f0809b1b3c06a804c828705147fc80431fee13fc1fb81431cc113fe0a28ff900863fdc36787691fe61fbc7fd8555025242bc27f47efa3d649e485d44ff9fea3fec3bf8c9922ae13fa3b4c1450ed23fe2367c1451ff2010c7fb87ef1fe249e44088ff30d9e1082408c40f1cc252e4369879b0dce227485f8ff48fdf05147fc84010f211dee0dd80d30c1e079a373c55521863fea278d0af1fe9051627884af1fe2010c7fb8493028a3fcc0ac90af1cc23fd41f9803d076b52e41c69322828b12bc7f880431fee124c1f2838b02b2398401e93232971010e06a804323ae51547f98ffb076a132c0a243b59ff63fcc25f8ff880871b9c7f887ef1fea0e3424980d507c613c47fc812923ee3b9c02183b50ef61b4c3c28e610812050c7f987fd898a3d723f7c0d5089611e4a5986e709aa49e485f87919fe61da626286008dcf104c06a86e71fe612bc7fc9455097e3fea3b2c3d30445177e06d9159013116a60a58f5c894710f421d8ffd11b63fea06ac5df016e02fc06a80bd11223fa40758e61094616a470a46cf898a050c7ae46398b3a39d2091c1230da518ae4898ff481ab3fec05d80bd017e214477380f11fd216a405d80bd017e03cc7fb88511dce03ac730843b094603548ac87ee8b5309ac13b826f0b523e72300c1411eb9177e0728ee68b5348ec7f244a381e63fdc05f83e309463fe41f883eb1fe2473c7f944a3894602fc2d4922b1fe116a60798ff707e603ac73044a381e603ac35b409b9c2a026c135826f1f3a1b3c7f24145828a3d72229d1810f211116336936723f21aaa1ced103245a124213ec7691cfd08e610c84532501049e093839d094628e411c844504fa346a29bc757067d0e7668d8521268e352c1ce8d548a5309648f0439d824e086411c88110889049e222839d0a52049c4014529a022086c33f41278e86404468d91490412011409344a3a8f23192222cc310a5230b21cec5a9268e1484938433189b23cfa00bc88d002e1aaa161c53525c105ae32b86890d221d740fd820902d6478c166825703b907263d281c8846f455459e82030fee26d4423822b066207140fb88510e35089e32b92d8818f18e4038405b8ade14dc2908d9900b6089c11b80c7172e32049a78a30818f08dc113805b1b32031a11bc56f00b614dc11381a11b32128c02d856f0a6e089c0d088a30739089e02d856f0a6e1a7434c8d990bf6089c1048237114611142e9861504461cac12b82c3138626dc5d78c95023228ea161c05b044e36644518445172e0b0c640444589460e72161c56f00b6089c45182370a5e14dc2908d9905861114251c59d078511161ce85d3190d0e7645a8a1a85870b0c1d894351462436c60f42c38b060f0c2e68209264e164c451846525a61ff214eca1902322ff211bc99d03a207844704227844e016c11b8070833b0674347423780b622d46cc83c300ce03ac04081d100322382113c5d30b92016c2b785370d3a1a6430a8c8d044e1bcc8cf86c3053e19f4119cad91762084c5a642279b3215bc34c805b191a167c2bd88fb00ce05740a385410eca32f202dc237058615bc297829d046614dc379822703421a7434c8d990aa618542ea829f1346176435a841900b6245c72e8fd91faa3f74251843f1a5908de2b78537053a1bcc0f182270d3a1a646cc86150342175414f89a30bb2016c48b8bb11e4e3ef456c8237059e18aa161c56f0a5e0a7411985370de6089c6cc84bf058606842a985d51346176435a841900b6245c2228e570bbe3f42161c56f0a6e0a7437982270d3a1a6430a829e853b07840e8856f0a6e089c0d085210d3a1a642ea829d0bb210841ce815d0c2a0a7c48b8fc11f8e12fc7e2429d8baa07840d0845b0c020a7443a80d305861caa300c5d9122e335494b8cda844f18542b785370d3a1a646cc85d508ca088c2e786010e5607dc113804f0f0610822efc4a31a5907762fb81dc8b13177c2c441db83b6034a48bd0ef122e2f2c9d68b0e922f2bdc5e58b6a921308240224887a4861e2a3e0c69126fa4542128d3c9059e0942399c79f0e864664218c52d086117a62f885e88b33166403e427d859e084c13e873328ad19f633e8e5907ee0fac72b47179ca23ee41f78fbc8d8703ac84f459983be0cea1d3c21f043a00ca1d2c0f90e2d0cbe5268918864f4fec65e42e78baa17d411a859f082a487c30f4235a266428430f4225812617d432d92a9122e00c40178399074e0e942ea859f046a174c29e8455281251d42a7854700be09ac43a832f0ce6193c17388a3235a184c3a98b3d25820894193814b0bba329c743905320523fe4443903e844b08240aa816103de019ca448ca7044a15643df87c10e86201417e867f17450cbe17d864f0d420cbc30f42358bea167c49b821d0baa245c1d2802f25ce1abc2fd861308ae493430a914100be08d414c91a301c602ec2cc42358bea174c361833b000a1754484823507aa274a361c3470e5508d62e485d512121b0c6448c8b157a) (ReplayFast.packedGroup 6 0x347fb815f1ff20fc40218f2b008e126c7b184fd001635443738c84801b057c20a819b1ff23fc4005840901aa468c7ce80ad00863cac07c8065093600447fa838d008e022c00683b900361af435c873d0dde048410b8140803700447fa838d00863cac24d8047001a0ee407c8211041a0484378873d028100360218f2b01f2019424d80111fea0e34023808b0ef21dc43bb873d0d621bbc090820b0281002e05981b71fe6004402180d5001600347fc84bf1ff602940f380691fee113c396926b214634d419788e3003604ec35d926d14b9006e0db80431e56035409f928700363e140c091271dcd01a67f9800d1ff202cc00581471cc20fbc0218f2b0072050c06f8ff100ee1b2c36b80d7250e3e1469b806881af3fcc0068ff90166002c0a38e6107de010c795803901be01dc36486cb0dae1dbc0a18ff1027601a405981b71fe600447fa80431e5634dc7c28f5f0dc902967f9800d1ff212fc7fd80b300223fd421f85530ace3fdc1f580d700863cac01c8b0880d31bcc773400d829602ca005c0b30296048c730817f1fe6010c7fc83ef097e3fec005801b15b6075c006926d02a5003600c800d02b23b9c7fb805702863fc2005cff31ff212fc7fd81231cc202940ec8ff31ff20fbc05981b700163f8c059810900863cac01c817f00223fd47f9839100d2022c936800d1dce02340c681591f0a3fdc07d80df028601dc7f886c907361ac40f4803280173fe4851800a814b075c0918ff303b205fc05981b70022010c0528fe3027e4a1ca1980f7023e14cc28e411f9ff212fc7fd84bd098639841f780431e5600e40088ff5072201a40458da51b521cb48518ff7028a037c03b86c90d96447c35891151afa15e4176811f0d821fd426b84db0e821d3c0988c0c814b02cc0918ff31ff212fc7fd8e6107de010c795803902fe00447fa839100d2022c09d815324da0034773808d031a3e1407d81591fee108406f839b00ee0294019415986c61f32006c0111fea3fcc1c8843f01aa00343c2844f0e5a1b2444b84fd0d4e1dbc467842882a73fcc7fc84bf1ff605fc0a98ee7001a1cb4299948d167a1f320a9c0431fe63fe425f8ffb024639841f78f2b007205fc0088ff5087e063479d8f850a3a03ec3968ff701be01dc36586d3222a1e6c08f84d708cd048e0a380b39fe63d7405984c502be3fe2059ce611eba00447fa8ff3087e132c2628ffb1ff2048c35b83d10e5a13f430980b30dca114c7fe412380863cac01c80111fea3fcc21f81231fee037c90d414380223fd401fd4b901be00fa091c0d5083603262b394548167187430982a8815b3c5c77340ab8ee60edc2c18070812f048ca5c403f8da61e6c48940118022054c0088ff7012e00442d48439002200fc7f880ab1cc252e436680df00c603542658ffb0aca1bec0568f850542021c0d391388157057c00840979fe6102c857403f8022010c795803f1dce06ac7f98097001a06047c2814b1eba132c0598ffa812f00442258411056500fe008841700ae035489385c107320f1406486e0802300fc0088ffa807f00fc00f93fe807f257c7f8845500863cac04b8f8501f600fc7738ff901aa449c0bf91c70dd21bfc8a084fd02de02ac0d386eb1eba035e0a38e60812f06d406a803f1dce025c893801b02e9025e01f818d1dcd00fe7fc809300863cac1c08e6101ae06447f983ef0f0a00fc7c28181047e025c00681431fe100fe211803f1ff6144c3968423007e3fec0c88ff3001a05fc41981588323108c1c0803f1ff639841cf819108550e061c0839f21320e047fc80431e5600340c08f85028e3d74260904d1ff50f5e06a8d3a87033fcc7fc81470ff905667ae84cb1ff6144c412802f11dd00fe7fa80119ff212fc9548ff2801b3fdc06d80431e5600fc0ac8ff907ae3fc41f8849b1e820e0436c801100190f5e0ac8ff91fee036c0218f2b007e03541eb839708063fd421b80990bbe1b6c1f183f70f3639842358051100e15541ed8ffa88070f5c1cb81591ff23fdc0218f2b007e10d47fd8555087634b473090bf00a2100c751443587ae06441cb80d50c7210ae0498785217e1bd427e80971f090f5e0ac8ff91fee010c795803f1fe60fac21c85de8337051c7ae415982be010c795803f1cc205640cd41ab87fe42ba0accff71cc23cdc7f880db07c61adc0c88397086a4a8436d879b08d6154c88285cd072e1e4c27d409780863cac0c080fb0d921b2c37f86d7012e05ba0a9c44b08360aca04bc0431e56060406a81ab03523fec7f78455112e21e404b414389fa10aa04dd4b922e62272021c60107ae010c06a81431ff6159c7fb81531cc2026c27f4143828613047fc409b82863fe41fb87850da61e6c36586d701ae010c2a98467087a10dc7fe8ff50126026c2518fe882871b3c35f814322da3fc20a1c0430b7a1afc36781591cc2050c21b84f08d9f05647308ff30d9e3fdc35b843902863fc406f83d70086154c06a92291dce48143c246cf8ada010a35fc4f50085050e0218553028518e669d8e60812f3f9404b8fe885533ff41548fe88b7b15b47fb43d783b2010a0cdc78501ae47920a2c3d70b79010e02181450836101c3c88ff8828318743098fe91ffa0aa435f404382823d740218ff102ae3fe40a284c508023fca0a1d4b90da61e6c40b404380863fec0ab81428087054c06a8043028a)) (q (ReplayFast.packedGroup 6 0x200c3f9810d042a2a0a056c5f3272202b2270c4df28562ea20edc17f0341072e0e581da89930d8416f85f70bcd131625783c2849319f42c4824904961a3c3ff871c898717dc16f872a897b45ac14f44bb867612d666c8ad9014a2fca251c6990f1e1a6448a94828937207c63643b987722ea224cc24125821b52245c3170905050e0a18cd888cf356434f4455884213ba226c44d23d1114e32c866d074111362e891f088973f4c7e783e51fb510fe1168b12886f049c39144358672428a217c29f009e1bda215c4d926b910a62af86c707ea0fbc7ff44198cb20f4c2fb82df0241104633a8e4d070d102643c88fc880b194c34640b38166078c201c005016607640d0806f02534b745bc40b3843602cc0888129041a137c3318789175102ce26f80b3078f2ea4618839b834208240d1d149023b1d2c40682f2816702cc26a926b023a05d449c84df26363332059c4d5099214e4935811d02ea01145808209163e0cbc2d3834b0346122c24480b282eb0e6c0ec817487370f1c20186630cf6200c3e5839b1c150f1e20184e1078e1754522440380d605d60ba810102ea13542ee812682eb049c26a8f95024e148426a8403105a04a425d83ab0cc64a940ba84e1190d100e26f812716024f4c9dd866307564a9466443ff91c2034c35582bb0c3d0f261e48707049e093478f43fd9e3638841268f1c87f3092472a43db8cda28121ebc61521ca0aec22243c588c60f521dcd14918610ede8158dc0876b17cc2f043a7a7d210b21cfc5731d5a085c42f439b841a4cf213ec27d19cd04862b4812083930464057c217060602bc0e48748815b02b40d0439989b215fa1b8c5f3276a4d820c4c1191e661e9c3b6870d0e960dc41b681890e720c0a1c8c63f12c50e3e3318ed2819303cc064438d8cc619aa1c0c091140507c620c81f0867f1064598409d8696027219ec61310d61aa219ac06f190d0cbe32887c0826700ec099859085db341c60642b38b3a48a438d42a991be30c214ece3d210a1e020cfc335033d0a3634292a6847f0d9443a42378c42394a119c66720a1088632d932484232ce472f833e841b08240d041e9842e0b3c19e838e82d31d0c756406b80d608340b4406b83d201ac106c1e913a21824001406b8372078c2a3852f00d6191428b894d06ce03440ec88f483d327442a3852f0d5a1abc32286090c16145c4a681cd11e907462a684570efd06de67d821715d106d630488e10a9e23aa0d5cb39175d069e4c99109052d066e2b38894832352ec65e41758b3a01120b7cbf915be2edc9e48b5482b30a745ba406f8bea01bc2b585690ac2016c30f81e30d521abc33991bc80df078c0374143985632c459f8ba3159603ee2bb85e880df196c2fa815923ce0564037842f25d2017c110814280df196c07d81590c26159c2b685d5114616742e485d304120f348e586a90d5e01bc339834f067600141d7813a82b3174c07d816f0cb617d40ac861f0baa228c2ce860b079a22d40ba833b02aa26f433981e102b6058425d846912c225cc464870f109105d62ea88b50ba603ec451859d07aa32344ae800503c222920b7c0fb0bea056430f85d5114616742e9910311f6182c30481d903c207440ad893111c2009443b8b531282227c1fc8973111e0b3c9e2415b943605841ea415981f649cc14681d9069903ee2e980fa82a708cc6dc4123845a2b6207dc12303c607440f085c90bea054c2b2815b0baa47bc0ac86ab235a190c0028ea506760b9c66c8483001601a407d8aca82b3048c2fa81e103a2054c0ad861f0a92056443c415b91c20566022899c82a701140a986ad0d52483c4ce800282a7078c022812303a207842e485f50c8619cc2cf8ea506761b0c0a9861511c239d444c41538bea187c94f86ae8247078c2e485f50ace011493086430ce6167c30e861306761b0c3578675024505162bd859e828715ac2b3847110ce28720a0c7af0f760604714413b947a30ac5d187ed193d04c60ad83d4824739d456c409b93d6026c38e41218ad6158402d861e823f15a42b0805a821333641e88aca81f7092c6dc40f796322a045348219153d035e5088a6714c62864a0e89ea81ab245c6c540b3874e0112056c209021902ae927867f069e22cc40540a5845a002a04dc3d1147901de24c895080d3528c7454047868e170c0ef81cf11c21abc9c485d5089e539a021c2df0bee0d1c1ae87f7136a19cc59e81bb046e163201fc3f507ee3edc84d8fba80370c8c25a401194fe2be4559891728da2a5a006c2450ce2457a005c00d1cc2006c1f180431e5600e4005803f1fe20ff47fb80df00ee1b4c3cd80110c5500fe01f8ff900360f8c0218f2b001a398401c800b00223fd424d83b5080e3fda01fc01b07c60034730800b00223fd420283ff1fee00fc7f8401b808e026c7fb800b00363fc40068e6107ea1be47fc404781363fdc0058047216e007c0218f2b001a39846d38069261e1e1406e8ee71fd23c647ac881d23ea02a2034c0111fea006c7f8838d00863cac0068e61007201a204dc0111fea006c7f8838d00863cac0068e6100720fcca5c806981561b2a023c01b1fe20034730800b00223fd422684591fee3feca5c809b0d9214fc449401b80160e5c85b9105001611647c0400d80160f5c005840f00863cac7f8800d1fee057c7fc849b07e232047f880111fea) (q (ReplayFast.packedGroup 6 0x2fb20cbccd918262a8c5ba8a2317a905660be806b0ce219cc208800b070e19b40cb82ed18262a8c5ba821702b2186c983419780d603c433986710462065c5b98a171b7a0a4c26f892b0a7a2fdc357871903a20af4498417d8ce60e1c45682e302f9065e6808aeb045a30220bec67302fa14f435788ad0c122f820c2c8f70a7e0bb20bec66d030a2b6433886730822002c03e817d045a065a0accb7517fa06640eb81588333133c18141978cda06140c3c67317e506163388673082201f40be800b030a08b40c3830f0525061e3388673082201f40be8185001608b45f5418595a22514149417d8cda19cc3388cd9046206140c3817d15da12745734187975212745de418598161274601417d8ce219b466c82e902fa2d9481b8ca30baa34020bec49d09be309c5ae41178d5a1aac22e8613039e04360ef83fe8117183c24b80d28113073c0ef853125de19740358089045e17d447083830c3e51543574089836a1aaa043c44f15c9020e04181170eae13fc466408580de14ea041c17d109a020c0448085010e26cc91a870522863c44496408786920224041899b030a0214045808712a614043da90d9115623c44398ead0ba6255a043c5270112020c4cd8185010a021c045810d0902141c3da90d91156242c4448ead0ba62702086c527010e022c91a87050e16438c3b592450a090216043808b010a043446a4185811205f4043808b010a061446a883911a611fc1944185830a020c04481970232061c277892c832f268465a84e10f6248d20c3c087011602142784185811205f4043808b10ae214c91887b90eba3c444214083811205f40c281870106065c42b852510a5065e293852d1341061e46a85271071020e041899b0cda061429084ed08a214f4044817d030e210c293892c830f266c1a4808701163c44277875b02221edc2e2847b0a12253c4aa8196830b266c336808902fa020c043808b010a061c29a84ed08a214f40cc87b90a0a215c46a892d1e221d6c38581848333266c0be8349010e1c343ae84f903323c4440d93c1117506660438085030a210a0c3c0870116061c384870521b2438c0cc899b011205f442b88d5134204643a88197a78224120c3c08902fa021c042818710ae23543c589a0830f266c0be808701164f040cb883910a620fc41792310f6a43647568186832f021c045819703331204283419793364f043da90d9032e234c44088ff1d5a12820cbc087010a1e2c466418780de2172086c481065102260868089117d043604483491236065c0c3899b021a022491a87090e1a1c2c86c87c70ed61d441ca836d02220d3c7cb853d291e13549358928830f01ac4c1410d811201ac618899b0112043445588ec821b065c0448929246a046438487a11e6502260be8689021a01ac41c88590cae3c443ae818710a6049c3488f110eb21e844cd817d010e022483484d724be162c2e9885c830f05f4086883909de04449db899a821b266c086818700d62ea49dc84ee830f0434043808500d62ea40cc8cb4821b04344cd8087010a022491a88c10e0a450c7888343069e061c46992350e1a1f1c7cb853d09ae523a0c3c99b115622ea086c4fd133605f41a48087010a0434422852b11863c443ad870b0f16061c9dc894a8333221c7884197909a05f64cd834903b205f432c866d03324fa40cb81bf1f2e527411581bd014610b20dec36510a206f20dfc197033205f43368659010e02240df8215066e3e2210ac0a327fd06fe336822a832f19b40be822b0332065c37d8f97293a06fc28b8366833305f43368087011602240cc822b1f1906660be8215032f19640cb81990e621a7a10ac66d01160214044822b1de905f6045808501120a2c10a842b02fa3bd41908f97293a37fca37417d885608541458449011202140de817d1d9a3be485f84cb14f91126215821522ca4d9a215c2150516021c0428089085607040e383211daa4594872442b842a0a2c9ac866d0cb20c8488092930a2200b43278551010a022c0448ef501a2117422c84490856263a28bc08501120cdc778442b9e120904776428b842a10ac043808b0112145c90a828b27d63e3228bc97712fa021c0459231119a1ee43ae84ff9e22248a27cc91b1e22230a215c19924e10d261a4842b09ee10d2250c06f135510ae1a484a113b649a43f2875d085513c691887b10f1510ae215893a894301bc4eb442b9e22239a1a4c349094210ac4cd44efa4c63c42215c97d086a13cc27c842b086a13e427984e10f721d7478884ee885713843da87ad0f42231c46984810a7e1e34198842b11b913be27087b50f5a1e84494891f08fe14fc3c68331085624ca270c08b0a0112861a48087011627344d9843509022ea427981270a0e1ee43ae8f11186110ae2e5898e8693260c4cd88cd09420d24270852b09c219b4043808521f610ac78882eb0eb21d6c86c870b0f164f34440442b8cda43ec0438085125204643c590e7085513864218f1105d61d6486c93cd105d0d2632c83490e624c52250c7310cda196404180610942138441a44a1a1fa14ac043808509de061c250870889df19b404181191152138619c8347124112863d090d9086a1354041875105fe18dc25088ff033e22a2215c43509f2247c2158928842b14cc938410d929e01ac4a940ada85602b4086816d024d04362f984e10cfe) (ReplayFast.packedGroup 6 0x13456c401f8bea324c00385d30b2a0efc2e48711008a196c25883bd133a01bc00f86090e2a187a00fc4b1095623e424280cd095e4414388812503be538c4718201001a081c32386ab0bf618540a1824915b1001e2fa8c93000e14c424381ef02061c045374007800e182400f81df137d01a624483a8806b1374176401f80de26e42fa8c9300de001c2fd85c90c86197c33685d50e3e4aac10481010276050c451861302b5001e03780cd0b92126474485f52086324c2e9801f071a032c2ea871f041208d488183dd006a187c0038131020201a409dc0b305c501a6357834f1d12336409d83d1061e01a40e8901280d31abc1b4837b00d20f440a98037007a3c120a9c3d1061a161c5568b66826301bc435403582620d8401a86ae8263032c38f861d0b92175488183dd1d1208a43718035247e117a01ac06f0bea032c38f861d1d1208a42e985d50b92440c1ee80350c8a324c11a8209071a501c352810102a604c40be84b882633234098806682a702cc16e4035819a00d2065ce89045201bc06685f50c8600d635586a906c242f41be8468803f00d432186a90d560d8400f8e890452174c03780cd0b9212642fa8a09217a11a41bc8597008a33640a9800a806b3a2401a801f0ba617d4649806f019a172424c904306d2175438f8fa707ba082411a838d0202032c1a7837d0c3e21ac3548645096e13541718cd902760f44187830d199d0c3e6238cff11ee2d8412c8fe6861b0f4429f8ea12066161c80442e3a80e0b72065c5f51f4e1aac32280cb02fb12dc34e816102f90b762d888df144a3dd2068c5d509f5033606680d106be182c76b42d793fa24ac5ab42bd8fd230b2150c22303410a2e271828b06b5020e19786250c6244fa03dc08300f5095604186dc846f020c35c41e581061cda0e8ccdb169a096461c4169a082090200bc549002d04de109946c816b15f4a3340738be60c8a01fc583016a088c2e6860d007e079405a94770c2e446ca3982530cda01cc09b861b07fe03b411b41378c2e19b430d868107fe03b433e407384a60f8c231403f83ca02d412985830b9a01cc5c78b070446183409b8a8d0fa60b3c392803f04a901ce0e880b50c1a01cc12981690be64a043e9874b0b06088c2e681e507c6118c9b08bd903d22a720e8c4c703a107a616783d11f71074612983e30b9a02d4306807308c6160c11181d107a23f4a0e8c0b50b06088c306825307c6173403984630d0250120b4c073016a094c336816921e61a0444d85ad024e0e645a74169816a29d43068583044601cc2b982530b9a1f8458b8169014a19a40e8822d0fae1a042d583ef1f4101ce2e68bbd03ca02d4129858318f22d7410c822315ce07a4167803f80e63ecc3408d7f007e1c5a149c667076907fe0ff8f8083cb1fac21a80b5054207942b28292854319b42e680b50c1a160c11184350bd61f8419c815f115a272c73a8a75151a2b9c1b88a9c834b1a041ea40b58542069415e85f70cda4f042e683d70c3e182c05a888500250a8620c81a58fd60a8205acba7042e069441d80b485430a8416b88d7120e2214a0e89ba85430cdc15042d7a82619b416b80d1017e1824264844485af0b5c34082a085af10d41ed42d19e2e10ba15ec25305630f8c30980c926cd0aa623c945521010a862d6825307c6160c1e185cd08c632cc9828cc2834b06949408cc2853b0e5408c913a85170ec4316868b0b09094e129828b00e217646634293a10226fc7cb428b8baa320a12dcbc119b2296c6238ce128b2199c08c8d570f3a243a129c25304b60a2c4b28b9b0b92326c3308293157a4c2c400874d00862f74174822d061a0d3c023429384b6172464d866117362cd433d8abd1006084c3a1914918450a2e12985d504b7096c0eb8cc10462010c05682d1160e29d43138b5e84b707640d0806f04b608c4133c0430445096e104806f18862eec52b82eb04b6337426d82b484b701bc32e85350ec9094e5d38c2f04a6068c10480451981094e61782530d122e9ca1581a5127e08240d08b430c52049c49c4253974e50ac331867b10061d0c8a48209034200145a18673167a47cca4a81cc816b4d7c05a42158fc2029208ec119023a0c0a0e8c22d02d2085c12941bf84de09dc7d541bd837a09c413b8dba837b361c1378d88833b215415882711f65064625e8d3082b32ebc10b8d0a822715342a786e2800301ac339866d024619c445683690cbe05240aa815d070a05840eb81df039e49ac47081270d5e14f42a680d3054206f40ac86990c3e118412d80c908260f8c2ea819104d60a7400082310226357c10490cd032f0aa45d440019c7619b4339867119b221840cb80d7033a46dc00081bf045a07440c08e151c8507460418e3b1dd23bbc7728e111d9606b406e82d7088e3baa000c00115b208b41fe8f291e6a3cb47988f2f0352111c910419d833a0f2456c419d833a06fe3178a968323088c08989171e2a064406b41598d5e153433986710c7619141e9851d085a00c40ac41bd8ce6048c0ef81cf0ce222b447086af0a9a034c0eb838500d618ec32286fb0a1e0f4c0bd802d02b3090c13382ca824719cc4568645070e03c40be812305ba08940de86af0a3e182449841238ce219cc208800b0cda056403e82230226048c66c41bd8a9a22420acc17d0ce219cc336863b02b201842f681970462))))) (q (q (q (ReplayFast.packedGroup 6 0xd41ee804700de00a417b828913b20cf456c80b5067e122c10340b5a5920a0c1248ab504c102a61e085f90cb649cc251878f09520812029c0cb167a19cc2e485f9004215f438f84990c92192c19684b3096e1a740294021819617242e9804519b217540378faf15b2329c27d945b0ce60d943d180cd016a034478b80a9052a38fc01040d18d1e18740338c8c819b032c1b286730b923ebca2d85d500de174c27d8ca7008a2b64423833f0d1e38fca2740cb8ba6011c19d85f900de17242ea8e9f008a174c2e484b481531854221409b9676493400e91270979021678b871a80fb175402f834709860d1c02f800900fa262404d407d8baa01f419985d300be0bd40378599056615f40429389109e09a2042c57d00be493417a4047868e20c40288047010a000435581b50ba61662042c0a9008f17e441882df008e0d84042861f03be2382042c831010a01bc32d83d30bf2324c02380cd0196448438d877d016902160eb865b010a0f4a065c2df14021e02054c05f00120d7c2ea85f90ec6026ea3391210b4502265d78b0d0be207cc037800d024d01ce33980aa80d318a4006404f84320cdc4558d8d024e013a028c0430095013e10c8072809b24248a4404b8ba601a459e806f0ce600342fa865b0baa329c2e480a90096013c02880bd0112165c960922d2206193c1698491017e0132044c6730152012c0378b3d001a175465385c9009e01442fa80d080a300a4976824105a651dc1c0404f8baa013c00c8d60809f175478b80a90ce608ac037800d194e17d405e80ed009e165c77180451699013e2fa80a9017a02fc027804b0ce6003432d864f0b3e23cc026839c809f17540258673001a196c028921080971754339865b0c9a192c02782e7214e026c30480b70095013e03786730c9602a42fa80cb017a02fc02786150dc61aa40268550809f1754339806f0b921e8c081859d020e2af432d864d041200346538b3d0dfa518418991ad009e0222083c67314360ebc18986aa820717d4054864b0ce6032c068c0bd017e012a065c00d003200ac9768726817b2cf433980d308d21fdca3940a986ca06ec973409ba346538c38f406980de0034068404d8b9200342fa806f0baa174c3d184fb194e013423c83ff0a9e1ab41b281c306761502026c00d0baa01bc2e984fb0b921e8c2fa80bd009608242ce92c1009a013c04480690d5502262fd8a1b028501a61a788c527aa003480c806f024e126a027c00d0baa01bc2e98ca7024e198c16e868b0e5e2e12026d1030412329c0938235009e02a42fd82f9126a0d3c02682f310121f6433182dd0c5a313c1198024809b2b646368bb1169a4a0c61c404b817602f400685d500de174c65384fb0b923ebc022824104c62b64026804b1b863b8c5a6404d994e13ec204868e806b0ef40a2400d8baa01342e9800d000e17d403785c907be41b40448069013608240fc833d0c3e156c01a80cb1146019a065d2ed02b6058c38180a9800a12ea01ac03527624f940ba866311be307a04dc5f50b92001c1ef906d011201a402685d3001a01bc022859f0daa026c065833d01523232065d2ef0ec102a630f945102b6053c0b194a90975026e32484b7133a0492044c00720da17d42e483df0ba60134006806f07820ef4388804519b2026c04480cb1202012c88785c1032602a430f93b1217a252401a848b0d59032e2e485f507be1c44022806f191a33645a68ad901962ea463d821303d1032e1e884dd104502a60228c8d07a21c7456c409b99b21c440148091004e023405b8973113222dc0b4909f07a223647074089895a49cc006865b094e174c03785c90e22011466c800720da17d41ef804d05120cec453834d0456002c04493b115b200d41168e7507a22c6c0259025037e3bfa044c18f0a39013600680070bea01bc30a906d28ee51cc88d86ab0d52154415d8531090e4c1c28e834d032a0d9c7548289286500d60128b5312723232006c5f50ce2001c2ea83df0ce60014336864500de41b400685310a3a1dfc94386a51d3e0cec66c800b006a04241e8822d17c900d67b689ad17e5003600385f50ce2190c2ea83df0ce619b419d800500de0034338866d19b219cc3508949191a002c1e88185209500362fa85d507be0cec00282e7001a007e71e84ba801b33646468ad907a23f04741824b049e002c7269024800f001c1df83c100de196c2e485d30b2a1c44022800d0c8a193424380cd090a26743018245039e17aa006c01f000e16541df85f500de196c026800d0c9e00d434e8829137100d634f84ad1372041c1bd8570801b001c00f86c300de0134066865b0ce6003432383bf0b92174c3888045220a17d464983c101520ef4242899d27c200cc044869d095a00d430486150d464b8c0ef8931021d00d633980cd19b2032c04d861f281e05e489e81490016323401a8f3c81974aec1be8122811317d402680070ba60efc2e48711008a01bc36180cd0cb619cc006910515b2022438a8e750c3e0dcc43586ae811317242e98cd90bf618540a183d10e3901360038595077e17d464983bd260e013404485f526060dd411240898efe1a94044404d877a0d4c29889d90bca042c9eb817a803f17d464980070ba616541df85c90e22011432d84b1077a12ac47c899d00de12140668125003e184c20a8e89001a081c32386ab06e6) (ReplayFast.packedGroup 6 0x2fe5308685261a1f9a056c0071752283c0558b90813b2884106914881071a2c3428083175d010e0818043003e02b2021c0a9024e010c1b281ff25ce153ca03809d175630cc1758cb719a23a54669409d85e6200440186510fce17bc54c8cbb175e30dc2b98020808702b41a58275000e17dc59e80cb020e027405f804308d20d3c16682f3101a1db4085840301ae3d2455b82171715042e1b58c6681af100c17988030e861f2c08591491e92035a085c2f3101a1db41b58c1a820f001c056834b04ea02a42018b3d05e6202c3e188030e86049c065820922420ee40838875241e14f42ac41078bee0d2ca218468815b1944054812705e6200c0258841164e02b42c040a98152040c1798803020e2cf4065949500de0d2c13a81cc820f01ac328810712f224bc3ef87e6820f2cf40659495039a02a60378007080602a206bc1fd172102a60d0820905e6200c3e580a903fa2eaa054c1a104120bcc40187430151033610481d90341032e336867302062ec4087810b011218ec1e6866d0ce6040c035867119b2041c06593dd28b203347238741072a035a087c66d0ce6040c3388cd9020e032c044806b27ba516448b810b1c8e1d049af410b8cda19cc084c10317e5041e0378088819b0224037808900d619b43398671020e3364a2c8bb917fa33ac0668ae281130224083c6730207001c00240cb8ae615dc6854089811219b45d8408981960224336867119b219cc5fe8ae3045a197c00f8cf116b215dc9e485d50e8e10342ff4089819619b43388cd901124064339865f003e17540818ad905d2231423e8107165231444ad93c8820f11f41168107167e2db41e8857707121f5c2d5410788fa08b4174821328ae094415a87411aae15dc53381d718fd040e5518bd5182e007c2bb8b1b00421d04a2b40cb819619b466a40cb819619b456c866d0ce23364066847d1979033613c868b073d032e3368186811319b410d832680db1934a7294db28b901462e985d900e2014406484350b9a47bc19c90fd02be18ca028c5cd00a2174c2ec8f9706f610d40af93670c260f1403840519f2e10d41bb93670cb2174c20b83c3095a4352011c855033a356c77d401586ae0a7a003c023008e008c037802303ae005400385c900a21754a038101008a082443f85a726b64fd416e892b26c5001e003802280c3432c33f40438d5a1174355402383ae078c021801500460f8c12980610462303c106806c80fb29dc1dc406d816619e40cb88030e861d540368a0f1dbe2e0a030c2670341010e3028042804705cc01180438ea622b4303860f0ce206842139121068e17dc16f938918de1322011c60502e50056011801503ae010c00480610d42150c0d040618166010c0118663001201ac0308a77032d01860118e890462075c0359395002a008c74482310cc619e440587c300864bbc089853d0aae118430f85810bda4e92021c1d7002a14f4011806b024e06841048061008608c43318d5f2192065a036d149251a2f4a030c023084d00564da8231004601ac044806102ce1c640368127034208245e18c11142e0c1c5fb82f1002901860448061004626d4118858100d601f431d865f016603340d093950412032c9d240cd8a660f4a03ec089136a08c4011806b0d5a1aa41a7807d0c1220dc0bb407d83424e5403e820901972f0c1788c10811326d41188023175501f62c086510d221d741e7835917a501860308023136a08c4114806d02e23e046078301004626d4030806d02ce08c435780b3069e19e461988030eae0d641a08b7280db14cc28c81350a36123422b842c80c30a84011c5d50cb6033403080b300d6032c093802300fa172402586631eea19e440188090e861f64081806d125605bc04485f11d5e2fea044c2d7166629cc7558b1480db198c3288baf011217c42bb8afb15fa01b458241038166198c33c88030e86041c08189ee820f2ebc2f889ec82070bac08193cd0be227a2081c0b305ae27cc74a89fa80471a2434287d50f8a008a066c59b0089032e2988221000d017e00f800c8043199c394401f808e007c00282f310061d0c010820900be452403784030ce6165c10e821f0baa172432d892501964f3c48e40cb85e620043d48c1f185e0d142f18c3480bf01bc02380210412007c00282f310061d0c1dc88010f52100c33985d50b92033402f8bad0196034631480cd971602ac50340cb972e2e949f38330803f174c2ea85c919b2007c034805f20322ec466d806f199e30e42bb82eb191a0c2c663401f8ba62ec401080470b92174c00f8c3900de174c0238c6d199e174c010820922921d243e182eb00de4e5c2ea8745069e4b9c29e855909ba323205ac8b50c3d02a68a482bc80a7153c9734035a35a08fc30f40218baa174c2e4806f008a032c010834b1d3a017c7d78ad9194e13ec3398b3d0f460cf412080350d1e18548d68c8d0cb6019c2418595218a0c4c14840358bf207c478b94848043174c022806f199e174c02285d5191a174c02280cb00424b9c29e91ad0bf601bc9cb85c919b20f4426e82bf0f7a1562010c5d3008a175464680530b2a032c33985d50b9217e4010803507ba01bc32d80a9016a29bc25784ab1c560cf44c88313067e120a05ac69d00a60084065804700de02d411d83c105122afa05ac5c90ba601140298595019619cc2ea85f90042)) (q (ReplayFast.packedGroup 6 0xf8c020802b1b96360c6d6402b8082532c03083e301c2360c6d889131b65000e03080410802102c2e794cb0d26187c017806508b20f8c32d86590cba03e4082897b0056119402480e700f21b4c3cd8097121a0104a65806107c6012407380790da61e6c349861f0aa6000c03a8d331be101d603083e30082532c07380790da61e6c36491230cb6196407089131b66365c6ba82a51b062694099807504d652dc48b40039ae636c49a180031bcd025e03083e31c0a244c701402f80ca010434981c5012e187c07c8105005e04fc35380d4812f101c030c0b500c2009404b83f501e102d605c8061004a025c032856700821a4c05a40b9a732018205ac61f0d6a52f204bc061004a196c32c865d29da3484059878680c3018469380650cba196404b8d23004a53b469083e501ba3492030c06500c202e404b91eb1be5025e03280410d2613342b180b480c30094032853d0cb6196432e83c3012e03c41f983e90f0e37dc2b1812700c203fa078c0250cb619741e1809700ca196407e80dd8ac613ea04bc24707ea0fbc6f640658c764984032407581ba01d2032c06501e20104083810b2996043c6ba8d770816105c6b880971add043e0a580f10292377a085c06501e2042a083c06501e20104349861f116a041c085cd130296349a083c0250272052c6ba83ed1ae103f66f68df107da3482070c0411ba234741bf8dce815316cc2ed406580821a4c30f865b0152119407c822304d646a40328e091a56374c6fe8db7054a0fb421c824d0e7d019603281af0996038207cc45b23b103860208df71b9a348c6d780e108760a9412681e481530104349861f0cb61a5c32c865d0152039c2da92c9020a0a5c03b8d9d0996364a054c65901522b62078c69509aa15bc0788d0501f213046ce40f989aa03c432e86950ade19640208ca70b9e196c349861f08ca1e0ca0a40e180820382078c04101f203c4070d4cb01c2347207cc69509aa15bc02086930c3e196c32c865d1c1212fc6538df70b9e116c1f08d0508ca365a078c0f907ee03f407887990d9a52e4838930f020e05540a48d4e820f196c32e8dd72982362a07ecd790292378a07ccd130292347a078c5550876196c32e846d07c60fdc1f8945281cf039c0788d19049a3612078c24f0c31039e0208d1d1b12092c6d140b18082196c34b869303ea02c206fc041037a34fc69c826d1a79026607988968093026469080491a3102c602a822280f7017432d865d297d0106058804100f6009432d86590cba2d045a68b47071e2d2a020c65b04d6088c0204099807a00ec6c84041808201ec012861d0132487c78b8d431a8e0fc40af8d48813309ac020861d0132346432d826b01b7196448b80a98cba020a04cc07b004a196c32e80991a8e0fcca77409980f6196c32c86150bb6197404c8d97015216eca5a8db31be2092c14040a980f6009432d865d0c790266073807b004a196432e83ed07e60fdc04c89c71bf207ac415409980f6196432e8693296a37cc0f580a680831874054826b0132037c0208ddc813309ac05482b7257602b403d80250cba362c6ef84e70fb603f2020c0db00f6196430a826b0152197427d855301be02b46c58de5008210f423587970dae076c04c40df856e4aea054c07b0cb619741e180a900f602e632d86590cba02be04180b8815336441388dbe80f701ec05782bb057202a406ac63b0c82460a03dc385019a01ec68f40cd828e103c20f8d1680f7075c1c283e30d2a196c34b865d0d2601ec6c593730446390451b8d4104d622c4233880f0302360203dc1e306fa0e141f186950c76190434b86590cba1a4c6828ddf151e102c20d81570296375c6ec8ddd08ce35ac195838b0872037c07c807b205a002c2d08e4c815f02c486f40ad8cb6196411180d4815302c432c833b0cb619741118d8b00ef020c48b407181e2079a022c72123be2062012c0250ba601c2012cc8d0152011419a8651004a160c179880310b61f9a022cc8d0152011464382f310061f2c03b80cd03f901de646804500ee321a054c0a9190e011664682f310061d0c5cb804513c2307a054cc8d05e6200c2c18651004a216c3f3812702da284a03bd4d91579003e03b80a90b0602b403880af024e10d426a83b10196003c2e6839914c9003e5d7800f03922ac2057c58300e20ec40418d0914ce3f7c5d78af902b209ca056c0830bb234240548083175e19bc83f8198815301dc0418cf1067202a45fd85cd15c2085467640a9935e032c1ae86bb0d36045a03bccbb01521a2c5d78083019602b46848c7f14ce1ccc3b387bf06da0d3c356853d00ee523a056cbaf0b06049c06580ad023217342ec8a65076615fc03840ad975e160c09385d900e20ec405789e915de062455d40a9975e049c05680a901af085c9f783ba81532ebc05482eb156102b65d786530e8e1d2c3e786910c5a163c10b8ad681530c7c17f40838152049c17988030e861e7c05680d70106041c5d7811908620d52083c0a9015a0bcc40181271725020e0548043015a049c083868501060c445d741078152010c05682f31006049c32887e70bde292206bc0ad05e6200c02180a9024e194406b828d14a102b605680bf8206007c02540ad85e6200c02180a9024e194405f80430152032c06b81071752139405641078e1e035e00380a9019632d463080b30155) (ReplayFast.packedGroup 6 0x21e051807b09ee019c2ce808707c62392033c06708420092051c4f7013f057485140938d8a024c80083e72009024e1f583f11ffd01ee03d82e100f619b427b861d0fd6174c2e685d9292a21d472787a3004a0064040806680f719b424f8093052a01ec0f0801709ee114200bc54b002d024e27b80930d321a7414b849f0ad61fac07280970a9201e204bc0d3111a505a049c4f70086021c37993c1093e19b41f189810a92018c0358f170e5a019a047c4290d1e1c7443d849507ce0fe2043c5d9004901ee34c8b2e80f3016c9b3407791563182001c003014501d6001899880e7000c220406980064352032c0030741018e00182ae80c3000c438405f80061bf202cc0030ced015e001899080ab000c3fd404980064c52021c003079901060018324807f000c40a403d8006207201dc003282100e600191d4806f000c85c402f80064272015c0030d3d0046015803f002100ae66085d3002300446638651008601a4314802b05e6201404f94190ff2076454a402b974e331c00880430c5250ac5a1401180560044663402b8ba600fc660401194822e9c00881a1041204746594011802200ac1798803034208245d387430f964d0417e81110c6a0fec161402b802200ac17988030e8600440d08209229200ba015c06f17750046008802b0ba63302015c03f002300440158c62802332fc6638037148233142c182f310061bb42fe8010806f0bcc40180370dda287ca038c4505de310a01bc03714162f04015800504a613a40394037806e08240d18cc6806f068401c93ab006e07ec67d85ef19fd00e60d081b7006f172466c8cff0aee017c12d402f80de310a015c02b000e331a015c039007e10d426a802f21fa1764012803b006e00f42688119005500f62e98c428077295465a8c310ba61fc4679402fa78200ec0178cc680772e9c0d0820917862fa2017c43509ee00bc01cc5d3007e2eea017c5d3005e00fc01b8c01107a295a01bd0fd0ba63372017d0fd024e17640128ba914aa2ffc14e8cb48057174c52b40119686007c66040038006004401c802f004a00dc001802b1bba00ec6ec83e7082a375a01dc003005603bc6ee402b804a00dc1f583f11bb200ac6eb403980821a4c20e403780060574142800280230044017c15d000500ae001865b0cba2082008c6130006057c6ee8ddf005600446ec402b80061ad42078dd707e20092008c0031bba0fac0668024800718ec00180110c261aaa008c06500c2000c23980c108ea113c00880410d2a196c31d86970cb21974349863f038e278c2f3888d0aa2020c28e92e900620cec02a80ac80071a5431f80110056147403280410d26187c22e8061000618ec85485650c161084a5080128057019402086930c3e1174049802b0c161a9c2a780d310a2010400880750006196406a81df29ee0cec6ee8dc71baa36040058dd91a820a9c0d4824d08721452015c42300ca0104349861f08ba17ec03a865b0d2e196432e8083086611948b280e7052e2bdc57c891709d5004603280110a265022008c075000601841f18041005e00dc01c80e700920044a65842100f21b4c3cd802b04d61974041816101590046030801100ca18ec01d403980c20044032863b007200ee22784750c261b7c355403980821a4c30f81f7249900de32d865d298201d407383ab0022095c03080410cba1a4c209861f0bf6020c01b402f802201d412b80610082196c32e8693005e0eac209861f0bf6020c01b94c101cd00de32d865915f21c4c57b402f8cb201d432e8d21005e039c0418ad8805f01840018d230082347432d8697050e088c687831d04d6036490c80590db20ab468887751a4a1d7c20d8d26802301940e080410d2a196c34b86930c7e004401782231c820a6c880818d0f2900be02086970d26346414b802e8023004434b80650d2601dc353804100f60a5c01b802f1b1100de03281c1006e015c01e4037807200dc01d8d391f6a354a02bc0410d2e1a4c14b806107c6360c06f8057214900f603a80e700c20f8c6d58da1054e361401d826d124d00460318061000601d403280770d4e07040b383e3008200f404394cb0842023c0088daf1b6636ac21c82a704aa002c0d681511ac9004603a806107c6196c31d86410cb209341528d83036609ac368873d05b20da4008945f0009023e0308003084201d403280770d4e0f8c0208dd11b9a37246dd8da308720aac12a8dc7035a05446b4408780ca07040308077011e11d4470403d807200f401b8d5d1f6a350a03bc065011e018400180750b9e0f8c02086590cba1a4c30f841308ea021c16580830b720d7c68694f7067600f40568dc7001609ac6c140758cba018403a847308ea019422780410c761a5c32c869300ee020c4ca81b1210a00740fa8297221e037c5a6407780c201d4239847500ca010431d86970d2601dc2e792c901620a5c06080bd038e1aaa03bc61300eb000c03083e30082196c34b865d0d26187c2e791a928a23a949648297003a00c40178d191b2e36246c992b71b0e362c031843906360c5c6b18d8f035a0a8c36683cb29d100be32d80da80070184020865b0d2e196432e86930006173c203861f005e46a49648d19052e01da017c0410d260184203861f00ca1a9c06a80650376000c030840708b2010431d869329ee534c086400380c2101c001402b80c2))) (q (q (ReplayFast.packedGroup 6 0x146c34e85330c2a026a01dce75004629c2016c21922921d1c3a087e322860bac108400d802603c405a8087013a042401680a50676000405c93c90e8e1d043e7874d1cfe1844002834f001a013406588bd01f500b6084809d010e02d400980f1000e252412282430cea00b401886ab0d5e01345e6808906a6059c68a8137131a18a40eb8b2a805f001c0938629019d00ae7d58ee104de3ee200dc84f10c5004e2e485cd000a0134004c0b5010e1cec04e400780d600440098481000e02e405a80cd00de001402685750d0e508c5bc8108800f01ac0088013000e120429e8043016201bc002804d0bde48e4281809c800f004c00380131f0203c4021806b01be02d40378005009a17bc008923925ce0424240887c800f001c0dc8001253e19cc004806f292a001402688750182023439d80aa801300040dc8007253e19cc166834f0bee01c41a58629007a002429e80b5000202cc2fb836f0ece1dac3e1801b1862023c070932080371d5c3a19149062a478a004d20f019a21d2003c007037200042fb801b001200bc0cd856d02aa19144ee80ca8013001c1898319062e006c004801f037200042fb803b1e4615b42b5815508e611c400286130bb601340308391094a277406f802a8077187c353816100b5006e003800902ba000400f8005037217dc11d816103ce2ad411e80f301ca0c641898035009a036c2fd86070bde176c067803b0412006a01dc29504ae00ec4e44009869621a40ea81d903720022015c0af12cd001e00f80010372001c002802b03ce033c07280eb009a4a5c104829522aa39d4043402b8c5200142fb8001037200ac0178007008e007400c808906c6187c02680db00f611a407280410412110a023c0050bee00040dc802b005e001c04483630c3e013406d807b0c0e1824428804104120a54221915504c21ecc0188065065a0f2c22a40418aea10da017c3670c16187a015c1b90002001c07981e7069621a4004c5f70c5200f4044829b058211a2003c007001217dc30f82c901d606e430486a7072641cc02d4009800e03ac23984710132468c14a81dd0531001e0378005037200042fb8043000e11cc2388477005e03242b680990ad6009406886130746030c1628009075e0eac1e191cd2452062c14a8011041201740268593157e1f443e981110e161d2c0c183030159002642583d91b6a16dc2d78391096604bc031804102c9001e2fb81b9008601bc30f806b05921824353811f02f2214402d802b01a213d401288b507aa13140a0400180020b7c2fb8121006d00060eb8001000e002402382df0bee0f0c04284fb01510216000940f00120d1c2fb8047005614ec41882df0bb6184c3a98605011608bc24b81a701d2018c2e388d10535001e1a380470bee001c04240a98c3e02a4033400983c6000416f80470bee002430f86070bb500260048001008e21ac7c085da800303e42fb82df1b3e4e242378475068e20c40e788e31dae000435540f9868e17dc16f81d703be026a002c00519a9005e002801681e3001466c40ef800a245a073c0050cc9038600289a881bf00144c340dd800a244206dc0051189036600293dc81ab00149ce40d3800a28ba068c0051419033e0029396819b00144ce40c1800a23a205fc005197902e60028b4c816b00145d840b3800a31b2058c005149502b60028b868157001444c409f800a22da04ec0051871023e0028c40811b001449e4087800a2b62041c005152d01ee0028860809b001466d404987ca3f02003cf1721420642002c08305e6200c3a18005017e001c314807d03b2001e05f8103000e04a40d04007878e001605f8083009202cc0818007000a18a40268c6680f321b402980d2809b001417988030e8619cc055809d141d0126026804905e6200c3a18005186604b45a3404d801a020a024c00515a62a2417988030e8601345544005800a020c0248007171618a41cd8c1a800b00141b48083009218a433181a10806082497a8c36800b001403c839a800b0da40418049016601ec0028ba90ce6034203dc08300921a245d785ef00d618a41634049809201e60b680828093160c1504017941a17dc024401389ee027c2ec80ad00f201ec00990f303b2428c3f5802505aa185404680870cda05740f082491056005c047886511c102b6309809f8bb2174c87985cd0fc2009403d843503b2428c0ae936721ca0d3c046808700d600443438567241a19f412481ed080a033c6f0881e811f3b8c70783f707de3c2c0df902e811b004c35a8397089a4d9a009c5d9015a004c30990e48027004c33685cd0f45004e01280ad21461874043809f011a19b40098025013e02b4851861d010e0234058807b058a023c53840b1813e0edc043866d016203a42b58981002e02d405c80c104da3f2c1f78fce818340741f78882817302d41fa83e9110609b47e940b5817202d41368e7307ce39c205cce5504da39ba058c3b7016202e472a82771c3102e605a82771c3a0f9c70d40b59cae0f9c72d40b181620fd41f48a5f1fa502c678383ef1f9609dc782408d876e00a4048808d15ea0e0404788a11c260fbc1fa81bf1e0902b69e0809f0cda01e4033854900c5028e22580a31f9a0f9c7e840a387d60fc47e54087a3a601ee043936700d61cb403d40878c2601ee043807b0146119422680f926cd028e2e585d708c5) (ReplayFast.packedGroup 6 0x1c2498127001e002c1458c32801700142ec8025001e001c00980010ba6002400585f7069615742498127167a19b41458bab02d60cdc1a78059027a504a007c007000a174c2ec8009001617dc1a5855d0022124c01280ff09b24dfa005c0070926049c00285d9004a174c009801d0516138c007800b002a2c941098aae802b19541828689044e45e43fc87ab023604543d0801714f22da4457820b0029005e08a811b041e084c579888b002b199c23e83d121ea134c86383a5075a42d411b400b800a176401280070002174c2498127003a138c145865500262e0c0058b0b17921a24409938d0f520d3c2df8f96801f00142ec8025000e00042e98493024e0074271828b04461954009800f1706002c5858689059e4e346bf834f1ec9003e01281fb18960cdc2319404800b000c007804b000a004c07880d3013a02d411c80b8801f002431480bf001205fc00b80d9003e001400980f1016a02742b99239005e01ec01088128003003c05980090002000c3398b3d00961fdc01181ca801f00242e98015069609d4007819f0005003e00480150c521764012800f0a46318493885211716431c3d3874b1836452410b8ab6802b17642e98013000e000c59e8019002a006c1a781ed04460994286802725021f243e987dd0e6a1d2c03e802d16ee2bfc5d782591672209c7d2827f059a0c5c04a827b08c61694015402d83da143494087d30e961f443d2802505fa18dc3c68076804f30745c88b2d18fa0bac294401b8006006400a85d3235a17ec00d8c1d17222cb455c80fb18f9006e00180190ba614348d685fb002a07b494087c90fba006c5bb81ab15fd006e00185d3003207b400a850d25021f4c3a591ad0bf61764012914905262c7200cc1d7001100560098c68801f02cc2e98c66801b1f4c3a580d68017020c2e98a908013000c004801300960054005835d0bb610d40a5800c8017002c007806900120d32007c009009619cc003802d001e001c00986730012012c00a91ad00163a241a6802d26ae00e41a7801b0d0a009c0f680190c46195c1b68b0b170614dc3b340278446009433988ab066e0f0c7e187a300923efa00dc685000e19cc004804b002a46b4744802d00364d5c1a7865300324a5a00dc127020213cc437401994ee07b4a6f88b8802b00240258013000e1764078804d000a03bc00a91ad1d124a5c1a780dd01aa09f407340158012002c034834d0bb200240258673004623ca005c0090096148400a85d9009a002c00240158d3200240258b3d0ce6004c00380250f46006411185db0d0208ac00a91ad1d121aa41b280270062179428580a70786017c01980b7006a187400d803a806b187c07681a48067001c172944c8063001c2a890bd018a02f2013c699000e14c4a6e90bd0179005630980090ce60064009804b0bb61e8c01288ab0786005200cc0130012012c33990f10bb5003659e80130d020282004c0090ce6000a004c003001a00cc00f80090009003600f8013000e176401287a311560cdc85183c3001a0cf400ac15f034900362ec88ab003e0f0c19b90a300261e8c01280070bca003400c80b708f202040d2400d8bb222ac00f83c3066e428c00987a3004a009c00680e905320692006c0270bca176400a80130f4603cc01380bb001a1764455801f07860cdc8518025167a17dc00981a5006a053c05086a7094a10b401884650885005619b90a31156004c2ec87a3003e1a7413a85d9004a2cf42fb80070a760f0c006802705a2069407480148067007c003804d001f2ebc01988ab001d00ce0268c4d1a06298445586b319d100b602680050172027401680b4804f19cc2f28b3d00f1008e0268005013e023401680c0803b2ea46188a7703f5003617086730bca21b40298874801703bc94b40038016000c006866d000e26e43f589d504b9002e028800c800700342ec800d0fd60034336800b086a074c341801308c600dc00e85d3000643943098023007a009c06388e10c2a00ca01ed41f10dd00ce11180251e2e01fc0a68075008a028c04980f703da0c241a8828f1641008e006800b0006439430980370ba6088c21a81d30026118c00e848f091a121c97b8027018e00cc03f88e080070034336800b086a00dc2e986830026000c23185e5000e39b446582a907fe1a6401e8487004500f628e854500470574063400b801a002c8728023007a0144465403d800e004c00685d307861a042318025055200a60af83d4804713cc006400b801a13cc01b800d0ba6004c11183c308c6009400e86130c2a1a040d287e11e2e002c0118a71087e2d22001c66d00060e9a013c00d0ba60f0c3368013000e00a400c8027016e0bec02a82a9004a02040214037806e17640064037807a001c2fb801d001a19b42f282a901ea213c07480e3006e184c222403d807e00343368013008e1764020803c807f003433685d3002618a42438531025600fc481851900da2762020c07325a500f600685d307860094023803d11460102023c5f7001a4e2430f82db088900f600685d30786009400e803d1e2e010e0d28066807b1e04006829505b61854222401d801a19b42f285d30026024402b8203108e12342438453003a00f48728f970a9e025c1e586130bb200940758041834a286a01ec00d0cda015c115884704be014422286a7250a232c2fb848d074e)) (q (ReplayFast.packedGroup 2 0x343448007001e00041dd88ab024d0006007800b000a00044558b048003000400682cf084a2eba007c00b000a003c4558a8a801f00142e982230016003c4558a72801f0014003804e801b002c00285d30026001c00788ab024e2df461d8c3d16462aac0068e7e801f00243148c2c801700142ec80250ba6) (q (ReplayFast.packedGroup 1 0x118c021800500060cdc0af90a28003000c00285d9004a174c0048013000218a41e183370562428c23180288003002c00285d3000222ac65b4001800a) (ReplayFast.packedGroup 0 0x18001000a174c9ab4003800a176401285d30012004c31483c30562)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31645 : (runProg 6 (evenMask 217) (s31645,get4 s31645 0) p31645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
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
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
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
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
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
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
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
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h43 h64 h76 h80 h84 h90 h93 h102 h107 h116 h117 h120 h127 h128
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
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31645 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,Z7607,(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R (R Z4938 u90 90) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1847 116),Z5482,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2848 u56 56),Z6654,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4151 u84 84),Z7845,(R Z190 u84 84)⟩,⟨Z1103,(R (R Z5073 u84 84) u90 90),Z1103,Z1103⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R Z5653 u38 38) u102 102),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u116 Z3117 116),(R Z6840 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4332,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1312 u28 28),(R Z5196 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2316,Z5838,Z2316,Z2316⟩,⟨Z3443,(R Z6996 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z657,(R (R Z4526 u38 38) u102 102),Z657,Z657⟩,⟨(R u80 Z1644 80),(R (R Z5333 u90 90) u93 93),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2556 u117 117),(R Z6254 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3645,Z7309,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3881,Z7669,(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4973 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1866,(R Z5522 u93 93),Z1866,Z1866⟩,⟨(R u57 Z2933 57),Z6732,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z294,(R (R Z4210 u38 38) u102 102),Z294,Z294⟩,⟨Z1129,(R Z5097 u84 84),Z1129,Z1129⟩,⟨Z2159,Z5687,Z2159,Z2159⟩,⟨(R u127 Z3254 127),Z6866,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4378 u38 38) u93 93) u102 102),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1379,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1379,Z1379⟩,⟨Z2348,Z5998,Z2348,Z2348⟩,⟨Z3509,Z7084,Z3509,Z3509⟩⟩,⟨⟨Z696,Z4559,Z696,Z696⟩,⟨(R u65 Z1700 65),(R Z5358 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6402,Z2613,Z2613⟩,⟨Z3710,Z7497,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4064,(R Z7745 u28 28),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R (R Z5004 u38 38) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),(R Z5549 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z6761,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4262 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R Z5130 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2196 43),(R (R Z5726 u38 38) u102 102),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3327,Z6896,Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4424,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R Z1470 u30 30),(R (R Z5258 u38 38) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u43 Z2406 43),(R Z6062 u28 28),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3563,Z7147,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z746 71),Z4651,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,(R Z5395 u90 90),Z1758,Z1758⟩,⟨Z2656,Z6474,Z2656,Z2656⟩,⟨Z3760,(R Z7524 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z88,Z4114,Z7778,Z88⟩,⟨(R Z1070 u93 93),(R Z5043 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2030,(R (R Z5598 u38 38) u102 102),Z2030,Z2030⟩,⟨(R u57 Z3020 57),(R Z6808 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4294 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1224 120),(R (R Z5153 u84 84) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u43 Z2250 43),Z5766,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3385,Z6952,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4476,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u127 Z1589 127),Z5290,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u80 Z2484 80),Z6154,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3610,Z7222,Z3610,Z3610⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z4907 u84 84) u93 93),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R Z1817 u107 107),Z5448,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2729,(R Z6555 u28 28),Z2729,Z2729⟩,⟨Z3805,Z7563,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3862,Z7615,(R u1 Z12 1)⟩,⟨Z864,(R Z4942 u90 90),Z864,Z864⟩,⟨Z1851,Z5488,Z1851,Z1851⟩,⟨(R u127 (R u120 Z2859 120) 127),Z6678,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4163 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1110,(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102),Z1110,Z1110⟩,⟨(R u121 Z2117 121),(R (R Z5658 u38 38) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6845 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4342,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R Z5201 u90 90),Z1358,Z1358⟩,⟨Z2321,(R Z5848 u117 117),Z2321,Z2321⟩,⟨Z3454,Z7016,Z3454,Z3454⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z4531 u38 38) u102 102),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1659,(R Z5340 u90 90),Z1659,Z1659⟩,⟨Z2570,Z6358,Z2570,Z2570⟩,⟨Z3656,(R Z7333 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3927,(R Z7693 u28 28),(R u65 Z29 65)⟩,⟨(R Z915 u90 90),Z4981,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1897,(R Z5527 u93 93),Z1897,Z1897⟩,⟨(R u57 Z2940 57),(R Z6738 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4215,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1139 7),(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2167,Z5693,Z2167,Z2167⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6880,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4383 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1389,(R Z5233 u93 93),Z1389,Z1389⟩,⟨(R u62 Z2360 62),Z6015,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3519,Z7096,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),Z4566,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,(R (R (R Z5366 u38 38) u90 90) u102 102),Z1706,Z1706⟩,⟨(R Z2635 u52 52),(R Z6411 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3716,Z7504,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4076,(R Z7750 u28 28),(R u1 Z45 1)⟩,⟨Z971,(R (R (R Z5008 u38 38) u102 102) u117 117),Z971,Z971⟩,⟨(R u7 Z1997 7),(R Z5570 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R Z6769 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4268 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R (R Z5134 u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2202 43),(R (R Z5732 u38 38) u102 102),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3351,Z6903,Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4430,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u126 Z1542 126),(R (R Z5263 u38 38) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u127 Z2435 127),Z6086,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3569,Z7155,Z3569,Z3569⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z4660 u117 117),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1762,(R Z5403 u90 90),Z1762,Z1762⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6498,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3775,(R Z7530 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4128 u84 84) u90 90),Z7800,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5058 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5603 u38 38) u102 102),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3033 57),Z6813,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4308 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),(R Z5170 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2259,(R Z5775 u117 117),Z2259,Z2259⟩,⟨Z3412,Z6962,Z3412,Z3412⟩⟩,⟨⟨Z609,Z4488,Z609,Z609⟩,⟨Z1606,Z5298,Z1606,Z1606⟩,⟨(R u80 Z2493 80),Z6190,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3616,Z7244,Z3616,Z3616⟩⟩,⟨⟨Z811,(R (R Z4917 u84 84) u117 117),Z811,Z811⟩,⟨Z1822,(R (R Z5456 u38 38) u102 102),Z1822,Z1822⟩,⟨Z2741,Z6586,Z2741,Z2741⟩,⟨Z3821,(R Z7578 u28 28),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R Z7633 u28 28),(R u1 Z16 1)⟩,⟨Z873,(R Z4950 u90 90),Z873,Z873⟩,⟨Z1855,(R Z5495 u117 117),Z1855,Z1855⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6718,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4170 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1116,(R (R Z5082 u84 84) u90 90),Z1116,Z1116⟩,⟨(R Z2131 u107 107),Z5666,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6851,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z440,Z4348,Z440,Z440⟩,⟨(R Z1365 u28 28),Z5210,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2334,Z5958,Z2334,Z2334⟩,⟨Z3488,Z7027,Z3488,Z3488⟩⟩,⟨⟨(R u80 Z682 80),(R (R (R Z4537 u38 38) u102 102) u117 117),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u1 Z1672 1),(R Z5346 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2584 u52 52),Z6370,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3668,(R Z7357 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4052 u84 84),Z7714,(R u65 Z33 65)⟩,⟨Z935,(R (R Z4991 u38 38) u102 102),Z935,Z935⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R (R Z5535 u38 38) u93 93) u102 102),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 Z2944 57),Z6744,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4230,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2180,(R Z5703 u117 117),Z2180,Z2180⟩,⟨Z3317,Z6888,Z3317,Z3317⟩⟩,⟨⟨Z493,(R Z4398 u93 93),Z493,Z493⟩,⟨Z1393,(R (R Z5247 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u126 Z2380 126),Z6030,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3527,Z7100,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z725 7),Z4582,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R (R (R Z5371 u38 38) u90 90) u102 102),Z1726,Z1726⟩,⟨(R u116 Z2643 116),Z6426,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3733,Z7511,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4082,(R Z7758 u28 28),(R u65 Z65 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5017 u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2013 71),(R (R Z5582 u93 93) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6795,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4274 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1199,(R (R (R Z5141 u38 38) u84 84) u102 102),Z1199,Z1199⟩,⟨(R u43 Z2212 43),(R (R Z5738 u38 38) u102 102),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3357,(R Z6907 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z582 76),Z4442,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1554,Z5270,Z1554,Z1554⟩,⟨(R Z2449 u107 107),Z6106,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3575,(R Z7178 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z4676,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u43 Z1773 43),(R Z5423 u93 93),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u116 Z2700 116),Z6514,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3782,Z7547,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4134 u84 84) u93 93),Z7818,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R (R (R Z5062 u38 38) u84 84) u102 102),Z1082,Z1082⟩,⟨(R u120 Z2064 120),Z5611,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6822,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4319,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 Z1248 57),(R Z5176 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2283 76),(R Z5784 u117 117),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3418,(R Z6972 u28 28),Z3418,Z3418⟩⟩,⟨⟨Z629,Z4506,Z629,Z629⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5316 u38 38) u90 90) u102 102),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6206,Z2507,Z2507⟩,⟨Z3632,(R Z7253 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4926 u38 38) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1829,(R (R (R Z5460 u38 38) u102 102) u117 117),Z1829,Z1829⟩,⟨(R u62 Z2781 62),Z6610,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3830,(R Z7589 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R Z7645 u28 28),(R u65 Z20 65)⟩,⟨Z882,Z4964,Z882,Z882⟩,⟨(R u116 Z1860 116),(R Z5509 u93 93),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6723,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4184 u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1125,(R Z5090 u84 84),Z1125,Z1125⟩,⟨Z2145,Z5680,Z2145,Z2145⟩,⟨(R u126 Z3207 126),Z6859,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z459,(R Z4370 u93 93),Z459,Z459⟩,⟨Z1374,Z5216,Z1374,Z1374⟩,⟨(R Z2344 u125 125),Z5974,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3501,Z7049,Z3501,Z3501⟩⟩,⟨⟨Z687,(R (R Z4546 u38 38) u102 102),Z687,Z687⟩,⟨(R u65 Z1692 65),(R Z5353 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2598 116),Z6386,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3691,Z7388,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4059 u90 90),(R Z7734 u28 28),(R u1 Z37 1)⟩,⟨Z942,Z4997,Z942,Z942⟩,⟨(R u7 Z1984 7),(R (R (R Z5540 u38 38) u93 93) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2948 57),(R Z6754 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4254 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R Z5121 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2187,(R (R Z5712 u38 38) u102 102),Z2187,Z2187⟩,⟨Z3323,Z6892,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z520 76),(R Z4414 u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u76 Z1439 76),Z5252,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2393 126),Z6046,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3546,(R Z7130 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4630,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1737 u38 38),(R Z5380 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2648 116),Z6446,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3741,Z7515,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4095,Z7769,(R u65 Z69 65)⟩,⟨Z1032,(R Z5032 u117 117),Z1032,Z1032⟩,⟨(R u71 Z2021 71),Z5591,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6801,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4286 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u56 56),(R (R (R Z5146 u38 38) u84 84) u102 102),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u43 Z2244 43),(R (R Z5745 u38 38) u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3375,(R Z6922 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z587 76),Z4462,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1577 u63 63),Z5275,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6130 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3593,Z7211,Z3593,Z3593⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4702,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R Z1813 u107 107),Z5435,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6542 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3789,Z7554,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4146 u38 38) u84 84) u102 102),Z7827,Z164⟩,⟨Z1092,(R Z5067 u84 84),Z1092,Z1092⟩,⟨(R Z2078 u102 102),Z5627,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6832,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4327 u38 38) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R (R Z5188 u84 84) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2288 76),(R Z5824 u117 117),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3427,Z6979,Z3427,Z3427⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4516 u38 38) u102 102),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1637,(R (R Z5328 u90 90) u93 93),Z1637,Z1637⟩,⟨(R u57 Z2522 57),Z6222,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3639,Z7275,Z3639,Z3639⟩⟩,⟨⟨(R u65 Z845 65),Z4931,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1839 u52 52),Z5468,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2816 126),Z6638,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3839,(R Z7593 u28 28),Z3839,Z3839⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,Z7608,(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R Z4939 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1848,Z5483,Z1848,Z1848⟩,⟨(R (R Z2849 u56 56) u63 63),Z6658,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨Z194,(R Z4158 u84 84),Z194,Z194⟩,⟨Z1104,(R (R (R Z5074 u84 84) u90 90) u93 93),Z1104,Z1104⟩,⟨(R u57 (R u43 Z2097 43) 57),(R (R Z5655 u38 38) u102 102),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R Z3120 u128 128),(R Z6841 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4338,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5197 u38 38) u90 90) u102 102),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2318,(R Z5839 u117 117),Z2318,Z2318⟩,⟨Z3446,(R Z6997 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z4527 u38 38) u102 102),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u80 Z1646 80),(R (R Z5334 u90 90) u93 93),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2560,Z6278,Z2560,Z2560⟩,⟨Z3647,Z7320,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3903 u84 84),(R Z7689 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4975 u93 93) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,(R Z5524 u93 93),Z1871,Z1871⟩,⟨(R u57 Z2937 57),Z6734,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4211 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1132 7),(R Z5100 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2161,Z5688,Z2161,Z2161⟩,⟨(R u127 Z3255 127),Z6868,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z4379 u38 38) u93 93) u102 102),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1385,(R Z5225 u93 93),Z1385,Z1385⟩,⟨(R u62 Z2351 62),Z6002,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3512,Z7088,Z3512,Z3512⟩⟩,⟨⟨Z703,Z4560,Z703,Z703⟩,⟨(R u65 Z1701 65),(R Z5361 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2629,Z6406,Z2629,Z2629⟩,⟨Z3712,Z7501,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4067 u93 93),(R Z7747 u28 28),(R u1 Z42 1)⟩,⟨(R Z967 u84 84),(R (R Z5005 u38 38) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5560 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z6766,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4263 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R Z5131 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2197 43),(R (R Z5727 u38 38) u102 102),(R u43 Z2197 43),(R u43 Z2197 43)⟩,⟨Z3333,Z6897,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4426 u38 38) u102 102),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1471 u30 30),(R (R Z5260 u38 38) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u43 Z2408 43),Z6070,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3564,Z7149,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z748 71),Z4654,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1759 u102 102),(R Z5397 u90 90),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2658,Z6478,Z2658,Z2658⟩,⟨Z3762,(R Z7526 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4122 u84 84),Z7787,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u117 117),Z5045,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2035,(R (R Z5600 u38 38) u102 102),Z2035,Z2035⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6809,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4300 u90 90) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1228 120),(R Z5155 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2253,Z5768,Z2253,Z2253⟩,⟨Z3386,Z6955,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z592 76),Z4482,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u127 Z1597 127),Z5292,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2485,Z6178,Z2485,Z2485⟩,⟨Z3613,Z7223,Z3613,Z3613⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z4909 u84 84),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1818,Z5449,Z1818,Z1818⟩,⟨Z2731,(R Z6558 u28 28),Z2731,Z2731⟩,⟨Z3806,Z7567,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3863,Z7623,(R u1 Z13 1)⟩,⟨Z866,(R Z4944 u90 90),Z866,Z866⟩,⟨(R u116 Z1852 116),Z5489,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u127 (R u120 Z2860 120) 127),Z6686,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4165 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,(R (R Z5078 u84 84) u90 90),Z1112,Z1112⟩,⟨(R u121 Z2119 121),(R (R (R Z5659 u38 38) u102 102) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3181 62),(R Z6847 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4343,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1361,(R Z5202 u90 90),Z1361,Z1361⟩,⟨Z2322,(R Z5858 u117 117),Z2322,Z2322⟩,⟨Z3456,Z7017,Z3456,Z3456⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4532 u38 38) u102 102),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u1 Z1663 1),(R (R (R Z5341 u38 38) u90 90) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2579,(R Z6362 u28 28),Z2579,Z2579⟩,⟨Z3661,Z7334,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3931 u38 38) u102 102),Z7705,(R u65 Z30 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4985,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1919 u102 102),(R Z5530 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2941 57),Z6740,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4224,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R (R Z5105 u84 84) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,(R Z5694 u117 117),Z2171,Z2171⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6884,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4390 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1390,(R (R Z5236 u38 38) u102 102),Z1390,Z1390⟩,⟨(R u62 Z2364 62),Z6018,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3521,(R Z7097 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),Z4567,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R (R (R Z5367 u38 38) u90 90) u102 102),Z1712,Z1712⟩,⟨(R Z2637 u52 52),Z6414,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3718,Z7505,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4078 u38 38) u102 102),(R Z7751 u28 28),(R u65 Z62 65)⟩,⟨Z973,(R (R Z5010 u38 38) u102 102),Z973,Z973⟩,⟨(R u71 Z2007 71),(R Z5572 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z6772,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4270 u38 38) u90 90) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1177,(R Z5136 u84 84),Z1177,Z1177⟩,⟨(R u43 Z2207 43),(R (R Z5733 u38 38) u102 102),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3352,Z6904,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4431,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u126 Z1546 126),(R (R (R Z5264 u38 38) u102 102) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u127 Z2437 127),Z6090,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3570,Z7163,Z3570,Z3570⟩⟩,⟨⟨(R u80 Z787 80),Z4666,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1763 u102 102),(R Z5406 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2694 116),Z6502,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3776,Z7539,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4130 u84 84),Z7808,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R (R Z5059 u84 84) u93 93),Z1076,Z1076⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R (R Z5604 u38 38) u102 102) u117 117),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6814,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4314 u93 93),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u57 Z1242 57),(R Z5172 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2279,Z5777,Z2279,Z2279⟩,⟨Z3413,Z6964,Z3413,Z3413⟩⟩,⟨⟨Z612,Z4490,Z612,Z612⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5301,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2495 80),(R Z6194 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3618,(R Z7248 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u1 Z814 1),(R Z4919 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1823,(R (R Z5457 u38 38) u102 102),Z1823,Z1823⟩,⟨Z2744,Z6598,Z2744,Z2744⟩,⟨Z3823,Z7581,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,Z7636,(R u1 Z17 1)⟩,⟨Z875,Z4954,Z875,Z875⟩,⟨(R u116 Z1856 116),Z5497,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6719,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,(R (R Z5083 u84 84) u90 90),Z1119,Z1119⟩,⟨Z2136,Z5667,Z2136,Z2136⟩,⟨(R u126 Z3204 126),Z6852,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z446,Z4350,Z446,Z446⟩,⟨Z1368,(R (R Z5211 u38 38) u102 102),Z1368,Z1368⟩,⟨Z2336,Z5962,Z2336,Z2336⟩,⟨Z3493,Z7031,Z3493,Z3493⟩⟩,⟨⟨Z683,(R (R (R Z4538 u38 38) u102 102) u117 117),Z683,Z683⟩,⟨(R u1 Z1674 1),(R Z5347 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2585,Z6374,Z2585,Z2585⟩,⟨Z3670,(R Z7358 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4054,Z7715,(R u65 Z34 65)⟩,⟨Z938,Z4994,Z938,Z938⟩,⟨(R Z1923 u117 117),(R (R (R Z5536 u38 38) u93 93) u102 102),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2945 57),Z6750,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4234,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R (R Z5113 u84 84) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2183,(R (R Z5709 u38 38) u102 102),Z2183,Z2183⟩,⟨Z3318,Z6889,Z3318,Z3318⟩⟩,⟨⟨(R u43 Z509 43),(R Z4399 u93 93),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R u76 Z1426 76),Z5248,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2384 126),Z6031,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3531,Z7102,Z3531,Z3531⟩⟩,⟨⟨(R Z728 u16 16),Z4623,(R Z728 u16 16),(R Z728 u16 16)⟩,⟨Z1732,(R Z5375 u90 90),Z1732,Z1732⟩,⟨(R u116 Z2645 116),Z6430,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3735,(R Z7512 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4083,(R Z7759 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z5019,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2016 71),(R (R Z5587 u38 38) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6796 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4275 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1203,(R (R (R Z5142 u38 38) u84 84) u102 102),Z1203,Z1203⟩,⟨(R u43 Z2213 43),(R (R (R Z5739 u38 38) u102 102) u117 117),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3359,Z6918,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4443,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1558,Z5271,Z1558,Z1558⟩,⟨Z2454,Z6114,Z2454,Z2454⟩,⟨Z3579,Z7202,Z3579,Z3579⟩⟩,⟨⟨(R u80 Z794 80),(R Z4678 u117 117),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u43 Z1779 43),(R Z5425 u93 93),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6522,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3783,Z7548,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z141,(R Z4139 u84 84),Z7820,Z141⟩,⟨Z1083,(R Z5063 u84 84),Z1083,Z1083⟩,⟨(R u120 Z2073 120),Z5612,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6825,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4322,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u57 Z1250 57),(R Z5178 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u76 Z2284 76),Z5817,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3422,Z6975,Z3422,Z3422⟩⟩,⟨⟨Z632,Z4508,Z632,Z632⟩,⟨Z1633,(R Z5321 u90 90),Z1633,Z1633⟩,⟨(R u57 Z2509 57),Z6210,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,Z7265,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z827 1),Z4927,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1831,(R (R Z5462 u38 38) u102 102),Z1831,Z1831⟩,⟨(R u62 Z2790 62),Z6614,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3833,(R Z7590 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R Z7648 u28 28),(R u65 Z21 65)⟩,⟨Z887,(R Z4967 u93 93),Z887,Z887⟩,⟨(R u116 Z1861 116),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6724,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4192 u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1126,(R (R (R Z5091 u38 38) u84 84) u102 102),Z1126,Z1126⟩,⟨Z2151,Z5682,Z2151,Z2151⟩,⟨(R u126 Z3208 126),Z6860,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z460,(R Z4371 u93 93),Z460,Z460⟩,⟨Z1375,Z5220,Z1375,Z1375⟩,⟨(R Z2345 u125 125),Z5978,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3503,Z7055,Z3503,Z3503⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4547 u38 38) u102 102),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1694 65),(R Z5355 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2599 116),Z6387,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3696,Z7489,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4060 u90 90),(R Z7741 u28 28),(R u1 Z38 1)⟩,⟨Z943,(R Z4998 u117 117),Z943,Z943⟩,⟨(R u7 Z1986 7),(R Z5545 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),Z6757,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4255 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R (R Z5123 u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2188,(R (R (R Z5713 u38 38) u102 102) u117 117),Z2188,Z2188⟩,⟨Z3324,Z6893,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z522 76),(R Z4415 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5253,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2396 u102 102),Z6050,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3547,(R Z7132 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4636 u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1741,(R Z5391 u90 90),Z1741,Z1741⟩,⟨(R u116 Z2649 116),Z6450,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3756,Z7517,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4098,Z7771,(R u65 Z70 65)⟩,⟨Z1044,Z5034,Z1044,Z1044⟩,⟨(R u71 Z2022 71),Z5592,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6802,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4290 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 Z1212 120),(R Z5150 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u43 Z2245 43),(R (R (R Z5748 u38 38) u102 102) u117 117),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3380,Z6926,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4470 u38 38) u102 102),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1579 u63 63),Z5285,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6134,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3595,Z7216,Z3595,Z3595⟩⟩,⟨⟨(R u80 Z798 80),(R Z4715 u117 117),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1814,(R (R Z5443 u38 38) u102 102),Z1814,Z1814⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6546 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3792,Z7557,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4147 u38 38) u84 84) u102 102),Z7834,(R Z165 u12 12)⟩,⟨Z1095,(R Z5068 u84 84),Z1095,Z1095⟩,⟨Z2083,Z5636,Z2083,Z2083⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6834,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4328 u38 38) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5193 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2289 u107 107),Z5826,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3428,(R Z6982 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4522 u38 38) u102 102),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u80 Z1638 80),(R (R (R (R Z5329 u38 38) u90 90) u93 93) u102 102),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2541 121),Z6230,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3641,Z7283,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z847 65),Z4932,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1842 u52 52),(R Z5469 u117 117),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2825,Z6639,Z2825,Z2825⟩,⟨Z3840,(R Z7594 u28 28),Z3840,Z3840⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,Z7613,(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R Z4940 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1849,(R Z5484 u117 117),Z1849,Z1849⟩,⟨(R (R Z2850 u56 56) u63 63),Z6674,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4160 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R (R Z5075 u84 84) u90 90),Z1105,Z1105⟩,⟨(R u57 (R u43 Z2099 43) 57),(R (R Z5656 u38 38) u102 102),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6843 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4339,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R Z5198 u90 90),Z1341,Z1341⟩,⟨Z2319,Z5841,Z2319,Z2319⟩,⟨Z3451,Z7009,Z3451,Z3451⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4528 u38 38) u102 102),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u80 Z1649 80),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2566,Z6350,Z2566,Z2566⟩,⟨Z3649,(R Z7322 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3915,(R Z7690 u28 28),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),Z4979,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1893 u38 38),(R Z5525 u93 93),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2938 57),Z6735,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4212 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1135 7),(R (R Z5102 u84 84) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2162,(R Z5689 u117 117),Z2162,Z2162⟩,⟨(R u127 Z3256 127),Z6874,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z4380 u38 38) u93 93) u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1386,(R Z5229 u93 93),Z1386,Z1386⟩,⟨(R u62 Z2354 62),Z6010,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3515,Z7090,Z3515,Z3515⟩⟩,⟨⟨Z705,Z4562,Z705,Z705⟩,⟨(R u65 Z1703 65),(R (R (R Z5363 u38 38) u90 90) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R Z6409 u28 28),Z2632,Z2632⟩,⟨Z3713,(R Z7502 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4071,(R Z7748 u28 28),(R u1 Z43 1)⟩,⟨(R Z968 u84 84),(R (R Z5006 u38 38) u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1995 7),(R (R Z5562 u93 93) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z6767,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4266 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R Z5132 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2198 43),(R (R (R Z5728 u38 38) u102 102) u117 117),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3339,Z6898,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4427 u38 38) u102 102),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1472 u30 30),(R (R Z5261 u38 38) u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2429,Z6074,Z2429,Z2429⟩,⟨Z3566,Z7153,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z749 71),Z4656,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1760 u102 102),(R Z5398 u90 90),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2659,Z6490,Z2659,Z2659⟩,⟨Z3763,(R Z7527 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4124 u84 84),Z7798,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5047 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2048,(R (R Z5601 u38 38) u102 102),Z2048,Z2048⟩,⟨(R u57 Z3022 57),Z6810,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4306 u90 90),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1229 u84 84),(R Z5166 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2254,(R Z5770 u117 117),Z2254,Z2254⟩,⟨Z3388,Z6960,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z596 76),Z4484,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u127 Z1598 127),Z5293,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u80 Z2487 80),Z6182,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3614,Z7224,Z3614,Z3614⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1819,Z5452,Z1819,Z1819⟩,⟨Z2735,(R Z6566 u28 28),Z2735,Z2735⟩,⟨Z3809,(R Z7568 u28 28),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3864,Z7627,(R u1 Z14 1)⟩,⟨Z868,(R Z4945 u90 90),Z868,Z868⟩,⟨Z1853,Z5492,Z1853,Z1853⟩,⟨(R u127 Z2868 127),Z6713,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4166 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1113,(R (R Z5080 u84 84) u90 90),Z1113,Z1113⟩,⟨(R u121 Z2126 121),(R (R Z5661 u38 38) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3182 62),Z6848,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4344,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R Z5203 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2323,(R Z5864 u117 117),Z2323,Z2323⟩,⟨Z3458,Z7018,Z3458,Z3458⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4534 u38 38) u102 102),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u1 Z1666 1),(R Z5342 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2581 u52 52),(R Z6363 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3663,Z7337,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4050 u84 84),Z7708,(R u65 Z31 65)⟩,⟨Z926,Z4986,Z926,Z926⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R (R Z5532 u38 38) u93 93) u102 102),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z2942 57),Z6741,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4228,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R (R Z5108 u84 84) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2173,Z5696,Z2173,Z2173⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6885,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z484,(R Z4391 u93 93),Z484,Z484⟩,⟨Z1391,Z5241,Z1391,Z1391⟩,⟨(R u62 Z2367 62),Z6026,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3522,Z7098,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z722 7),Z4570,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1714,(R (R (R Z5368 u38 38) u90 90) u102 102),Z1714,Z1714⟩,⟨(R Z2638 u52 52),Z6418,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3719,Z7506,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4079 u38 38) u102 102),(R Z7753 u28 28),(R u65 Z63 65)⟩,⟨Z976,Z5014,Z976,Z976⟩,⟨(R u71 Z2010 71),(R (R Z5573 u93 93) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),Z6775,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4271 u38 38) u90 90) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R (R (R Z5138 u38 38) u84 84) u102 102),Z1182,Z1182⟩,⟨(R u43 Z2209 43),(R (R (R Z5734 u38 38) u102 102) u117 117),(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨Z3353,Z6905,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z580 76),Z4438,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5266 u38 38) u102 102),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u127 Z2441 127),Z6098,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3572,Z7167,Z3572,Z3572⟩⟩,⟨⟨(R u80 Z788 80),Z4667,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R Z1764 u102 102),(R Z5419 u93 93),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6506,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3778,Z7541,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4131 u84 84),Z7812,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R Z5060 u84 84),Z1077,Z1077⟩,⟨(R Z2055 u56 56),(R (R Z5606 u38 38) u102 102),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6818,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4315 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1244 57),(R Z5173 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2280,(R Z5779 u117 117),Z2280,Z2280⟩,⟨Z3415,Z6965,Z3415,Z3415⟩⟩,⟨⟨Z620,Z4494,Z620,Z620⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5308 u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2498 80),Z6199,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3619,(R Z7250 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z817 1),(R Z4921 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,(R (R Z5458 u38 38) u102 102),Z1825,Z1825⟩,⟨Z2772,Z6602,Z2772,Z2772⟩,⟨Z3824,Z7584,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,Z7639,(R u1 Z18 1)⟩,⟨Z877,(R (R Z4955 u38 38) u102 102),Z877,Z877⟩,⟨Z1857,Z5501,Z1857,Z1857⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6720,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z247,(R (R Z4176 u84 84) u117 117),Z247,Z247⟩,⟨Z1123,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1123,Z1123⟩,⟨Z2141,(R Z5668 u117 117),Z2141,Z2141⟩,⟨(R u126 Z3205 126),Z6856,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z450,(R Z4356 u117 117),Z450,Z450⟩,⟨Z1369,Z5212,Z1369,Z1369⟩,⟨Z2339,Z5963,Z2339,Z2339⟩,⟨Z3495,Z7039,Z3495,Z3495⟩⟩,⟨⟨Z684,(R (R (R Z4539 u38 38) u102 102) u117 117),Z684,Z684⟩,⟨(R u1 Z1675 1),(R Z5350 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2589 116),Z6378,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3689,(R Z7359 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z35,Z4055,Z7723,Z35⟩,⟨Z940,Z4995,Z940,Z940⟩,⟨Z1977,(R (R (R Z5537 u38 38) u93 93) u102 102),Z1977,Z1977⟩,⟨(R u57 Z2946 57),Z6751,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4246,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R Z5115 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2185,(R (R Z5710 u38 38) u102 102),Z2185,Z2185⟩,⟨Z3319,Z6890,Z3319,Z3319⟩⟩,⟨⟨(R u43 Z512 43),(R Z4402 u93 93),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1427,Z5250,Z1427,Z1427⟩,⟨(R u126 Z2386 126),Z6034,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3534,Z7106,Z3534,Z3534⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4624,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1734 u38 38),(R Z5376 u90 90),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2646 116),Z6434,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3737,Z7513,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4084,(R Z7763 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5029,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2018 71),Z5588,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6798,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z334,(R Z4283 u90 90),Z334,Z334⟩,⟨(R Z1205 u56 56),(R (R (R Z5143 u38 38) u84 84) u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2242,(R (R Z5741 u38 38) u102 102),Z2242,Z2242⟩,⟨Z3372,Z6920,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4446,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1559,Z5272,Z1559,Z1559⟩,⟨Z2459,Z6118,Z2459,Z2459⟩,⟨Z3589,Z7203,Z3589,Z3589⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4686,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u43 Z1782 43),(R Z5429 u93 93),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6534 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3784,Z7549,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4142 u84 84),Z7823,(R Z162 u12 12)⟩,⟨Z1086,(R Z5065 u84 84),Z1086,Z1086⟩,⟨(R u120 Z2075 120),Z5615,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z3059 121),(R Z6829 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4325 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1251 57),(R (R Z5179 u84 84) u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u76 Z2286 76),(R Z5819 u117 117),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3424,Z6976,Z3424,Z3424⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4514 u38 38) u102 102),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1634,(R Z5325 u90 90),Z1634,Z1634⟩,⟨(R u57 Z2512 57),Z6214,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3635,Z7268,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z840 65),Z4929,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,Z5466,Z1833,Z1833⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6626,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3835,(R Z7591 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,Z7660,(R u65 Z22 65)⟩,⟨Z897,(R (R (R Z4968 u38 38) u93 93) u102 102),Z897,Z897⟩,⟨(R u116 Z1863 116),(R Z5515 u93 93),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6727,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z287,Z4206,Z287,Z287⟩,⟨Z1127,(R Z5094 u84 84),Z1127,Z1127⟩,⟨Z2154,(R Z5683 u117 117),Z2154,Z2154⟩,⟨(R u126 Z3209 126),Z6864,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4374 u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1376,(R Z5222 u93 93),Z1376,Z1376⟩,⟨(R Z2346 u125 125),Z5986,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3505,Z7057,Z3505,Z3505⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4548 u38 38) u102 102),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u65 Z1695 65),(R Z5356 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2602 116),Z6390,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3707,(R Z7491 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4062,(R Z7743 u28 28),(R u1 Z39 1)⟩,⟨Z956,Z5000,Z956,Z956⟩,⟨(R u7 Z1987 7),(R Z5546 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),Z6759,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4256 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5127 u38 38) u84 84) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2191 43),(R (R Z5715 u38 38) u102 102),(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨Z3325,Z6894,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z525 76),(R Z4416 u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1461,(R Z5254 u117 117),Z1461,Z1461⟩,⟨Z2401,Z6054,Z2401,Z2401⟩,⟨Z3550,(R Z7133 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z742 71),Z4642,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,(R Z5392 u90 90),Z1746,Z1746⟩,⟨Z2651,(R Z6454 u28 28),Z2651,Z2651⟩,⟨Z3758,Z7518,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4099,Z7772,(R u65 Z71 65)⟩,⟨Z1046,Z5036,Z1046,Z1046⟩,⟨(R u71 Z2023 71),Z5593,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6803,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4291 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1217 120),(R Z5151 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u43 Z2247 43),Z5762,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3382,(R Z6949 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z4472 u38 38) u102 102),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u127 Z1586 127),Z5287,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6138,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3596,(R Z7217 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u80 Z799 80),(R Z4904 u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1815 u107 107),Z5446,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2720,(R Z6550 u28 28),Z2720,Z2720⟩,⟨Z3801,Z7558,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4148 u38 38) u84 84) u102 102),Z7837,(R Z166 u12 12)⟩,⟨(R Z1098 u30 30),(R (R Z5069 u84 84) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z5639 u117 117),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6835,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4330,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5194 u90 90) u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2295,Z5830,Z2295,Z2295⟩,⟨Z3430,Z6988,Z3430,Z3430⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4523 u38 38) u102 102),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u80 Z1640 80),(R (R Z5330 u90 90) u93 93),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2542 121),Z6231,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,Z7287,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z849 65),(R Z4933 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1845,Z5471,Z1845,Z1845⟩,⟨Z2837,Z6642,Z2837,Z2837⟩,⟨Z3841,(R Z7596 u28 28),Z3841,Z3841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,Z7614,(R u1 Z7 1)⟩,⟨Z859,(R (R (R Z4941 u38 38) u90 90) u102 102),Z859,Z859⟩,⟨(R u116 Z1850 116),Z5486,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6675,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R (R Z5076 u84 84) u90 90),Z1108,Z1108⟩,⟨(R u121 Z2115 121),(R (R Z5657 u38 38) u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6844 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4340,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1355,(R Z5200 u90 90),Z1355,Z1355⟩,⟨Z2320,Z5845,Z2320,Z2320⟩,⟨Z3452,Z7012,Z3452,Z3452⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4529 u38 38) u102 102),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1654 u128 128),(R (R Z5338 u90 90) u93 93),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2567,Z6354,Z2567,Z2567⟩,⟨Z3651,Z7332,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3919 u93 93),(R Z7692 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4980 u38 38) u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1894 u38 38),(R Z5526 u93 93),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2939 57),Z6737,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4214,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1137 7),(R (R Z5103 u84 84) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2164,Z5691,Z2164,Z2164⟩,⟨(R u127 Z3257 127),Z6878,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4382 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1388,(R (R Z5231 u93 93) u117 117),Z1388,Z1388⟩,⟨(R u62 Z2358 62),Z6014,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3517,Z7091,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z716 7),Z4564,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5365 u38 38) u90 90) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2634 u52 52),(R Z6410 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3715,Z7503,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4074,(R Z7749 u28 28),(R u1 Z44 1)⟩,⟨Z969,(R (R Z5007 u38 38) u102 102),Z969,Z969⟩,⟨(R u7 Z1996 7),(R Z5564 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z6768,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4267 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R Z5133 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2200 43),(R (R Z5730 u38 38) u102 102),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3341,Z6900,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z4428 u38 38) u102 102),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u126 Z1541 126),(R (R Z5262 u38 38) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u127 Z2430 127),Z6082,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3568,Z7154,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z751 71),(R Z4658 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1761 u102 102),(R Z5401 u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2665,(R Z6494 u28 28),Z2665,Z2665⟩,⟨Z3764,(R Z7528 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4126 u84 84) u90 90),Z7799,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5052 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2052 u38 38),(R (R Z5602 u38 38) u102 102),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6811,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4307 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R Z5167 u84 84),Z1235,Z1235⟩,⟨Z2256,Z5772,Z2256,Z2256⟩,⟨Z3390,(R Z6961 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z599,Z4486,Z599,Z599⟩,⟨(R Z1600 u93 93),Z5296,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u80 Z2489 80),Z6183,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3615,Z7227,Z3615,Z3615⟩⟩,⟨⟨(R u80 Z808 80),(R Z4915 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1820,(R (R Z5454 u38 38) u102 102),Z1820,Z1820⟩,⟨Z2740,Z6578,Z2740,Z2740⟩,⟨Z3818,Z7571,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,Z7629,(R u1 Z15 1)⟩,⟨Z869,(R Z4946 u90 90),Z869,Z869⟩,⟨(R u116 Z1854 116),Z5494,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u127 Z2869 127),Z6717,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4168 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R (R Z5081 u84 84) u90 90),Z1114,Z1114⟩,⟨(R u121 Z2128 121),Z5665,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3191 62),Z6849,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z436,Z4346,Z436,Z436⟩,⟨(R Z1364 u28 28),(R Z5206 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2325,Z5954,Z2325,Z2325⟩,⟨Z3465,Z7026,Z3465,Z3465⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z4535 u38 38) u102 102),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u1 Z1668 1),(R Z5344 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2582 u52 52),Z6366,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3665,(R Z7355 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4051 u84 84),Z7713,(R u65 Z32 65)⟩,⟨Z932,Z4989,Z932,Z932⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R (R Z5534 u38 38) u93 93) u102 102),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u57 Z2943 57),Z6743,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4229,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),(R (R Z5109 u84 84) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,(R Z5698 u117 117),Z2177,Z2177⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6887,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4392 u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1392,(R Z5243 u117 117),Z1392,Z1392⟩,⟨(R u126 Z2377 126),Z6029,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3525,Z7099,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z723 7),(R Z4576 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1720,(R (R (R (R Z5369 u38 38) u90 90) u102 102) u117 117),Z1720,Z1720⟩,⟨(R u116 Z2642 116),Z6422,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3722,Z7508,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4080 u38 38) u102 102),(R Z7755 u28 28),(R u65 Z64 65)⟩,⟨Z982,Z5015,Z982,Z982⟩,⟨(R u71 Z2012 71),(R (R Z5577 u93 93) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6794,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4272 u38 38) u90 90) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1193,(R (R (R Z5140 u38 38) u84 84) u102 102),Z1193,Z1193⟩,⟨(R u43 Z2210 43),(R (R Z5736 u38 38) u102 102),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3355,Z6906,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z581 76),Z4439,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1553,Z5269,Z1553,Z1553⟩,⟨(R u127 Z2443 127),Z6102,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3574,Z7176,Z3574,Z3574⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z4674,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1765,(R (R (R Z5420 u38 38) u93 93) u102 102),Z1765,Z1765⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6510,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3780,Z7542,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4132 u84 84),Z7814,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R Z5061 u84 84),Z1079,Z1079⟩,⟨(R u120 Z2062 120),Z5610,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3048 121),Z6821,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4318,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1245 57),(R (R Z5174 u84 84) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u76 Z2281 76),Z5781,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3417,Z6970,Z3417,Z3417⟩⟩,⟨⟨Z621,(R Z4498 u117 117),Z621,Z621⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5315 u90 90),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2501 u128 128),Z6202,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3620,(R Z7252 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z823 1),(R Z4923 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1827,(R (R Z5459 u38 38) u102 102),Z1827,Z1827⟩,⟨(R u62 Z2777 62),Z6606,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3825,(R Z7588 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R Z7644 u28 28),(R u65 Z19 65)⟩,⟨Z879,Z4960,Z879,Z879⟩,⟨(R u116 Z1858 116),(R Z5504 u117 117),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 Z2914 120),(R Z6721 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z268,(R Z4182 u84 84),Z268,Z268⟩,⟨Z1124,(R (R Z5086 u84 84) u90 90),Z1124,Z1124⟩,⟨Z2143,Z5670,Z2143,Z2143⟩,⟨(R u126 Z3206 126),Z6858,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z457,Z4362,Z457,Z457⟩,⟨Z1372,Z5214,Z1372,Z1372⟩,⟨(R Z2342 u125 125),Z5966,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3498,Z7046,Z3498,Z3498⟩⟩,⟨⟨Z686,(R (R (R Z4540 u38 38) u102 102) u117 117),Z686,Z686⟩,⟨(R u65 Z1689 65),(R (R (R Z5352 u38 38) u90 90) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2590 116),Z6382,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3690,Z7379,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4056,Z7727,(R u1 Z36 1)⟩,⟨Z941,Z4996,Z941,Z941⟩,⟨(R u7 Z1981 7),(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z6753,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4248,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2186,(R (R Z5711 u38 38) u102 102),Z2186,Z2186⟩,⟨Z3321,(R Z6891 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4408 u93 93) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u76 Z1430 76),Z5251,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2390 126),Z6038,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3545,Z7121,Z3545,Z3545⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4626,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1735 u38 38),(R Z5377 u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2647 116),Z6438,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3739,Z7514,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4091,(R Z7765 u28 28),(R u65 Z68 65)⟩,⟨Z1023,Z5030,Z1023,Z1023⟩,⟨(R u71 Z2019 71),Z5590,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6799,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4284 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1206 u56 56),(R (R (R (R Z5144 u38 38) u84 84) u102 102) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u43 Z2243 43),(R (R (R Z5743 u38 38) u102 102) u117 117),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3373,Z6921,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4447,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R Z1576 u63 63),(R Z5273 u117 117),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R Z2475 u64 64),Z6122,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3591,Z7204,Z3591,Z3591⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4687,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1788,(R (R Z5432 u38 38) u102 102),Z1788,Z1788⟩,⟨(R u116 Z2706 116),(R Z6538 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3786,Z7553,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4144 u84 84),Z7824,(R Z163 u12 12)⟩,⟨Z1088,(R Z5066 u84 84),Z1088,Z1088⟩,⟨(R u120 Z2076 120),Z5626,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3071,Z6831,Z3071,Z3071⟩⟩,⟨⟨Z387,(R (R Z4326 u38 38) u102 102),Z387,Z387⟩,⟨(R u121 Z1276 121),(R Z5181 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2287 76),Z5821,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3425,Z6978,Z3425,Z3425⟩⟩,⟨⟨Z647,(R (R Z4515 u38 38) u102 102),Z647,Z647⟩,⟨(R u80 Z1635 80),(R (R Z5327 u90 90) u93 93),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u57 Z2518 57),Z6218,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3637,Z7274,Z3637,Z3637⟩⟩,⟨⟨(R u65 Z843 65),Z4930,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,Z5467,Z1836,Z1836⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6634,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3837,(R Z7592 u28 28),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,Z7663,(R u65 Z23 65)⟩,⟨Z909,(R Z4971 u93 93),Z909,Z909⟩,⟨(R u116 Z1864 116),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6731,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z290,Z4208,Z290,Z290⟩,⟨Z1128,(R Z5096 u84 84),Z1128,Z1128⟩,⟨Z2157,Z5685,Z2157,Z2157⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z6865,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4375 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1378,(R Z5223 u93 93),Z1378,Z1378⟩,⟨(R Z2347 u125 125),(R Z5990 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3506,Z7082,Z3506,Z3506⟩⟩,⟨⟨(R u80 Z693 80),Z4558,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u65 Z1698 65),(R Z5357 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z6398,Z2611,Z2611⟩,⟨Z3708,Z7494,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4063,(R Z7744 u28 28),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R (R Z5002 u38 38) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1990 7),(R (R Z5547 u93 93) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z6760,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4259 u90 90) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R Z5128 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2194 43),(R (R Z5725 u38 38) u102 102),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3326,Z6895,Z3326,Z3326⟩⟩,⟨⟨(R Z545 u107 107),Z4422,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1469 u30 30),Z5256,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u43 Z2402 43),Z6058,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3551,Z7145,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z745 71),Z4650,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1752,(R (R Z5393 u90 90) u117 117),Z1752,Z1752⟩,⟨Z2655,Z6462,Z2655,Z2655⟩,⟨Z3759,(R Z7523 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z87,(R Z4108 u117 117),Z7777,Z87⟩,⟨Z1050,Z5040,Z1050,Z1050⟩,⟨Z2024,Z5596,Z2024,Z2024⟩,⟨Z3018,Z6806,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z341 7),(R Z4292 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1223 120),(R Z5152 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u43 Z2248 43),(R Z5764 u117 117),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3384,Z6950,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4474,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u127 Z1588 127),(R Z5288 u117 117),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6150,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3609,Z7220,Z3609,Z3609⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R Z4905 u84 84) u90 90),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R Z1816 u107 107),Z5447,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2726,(R Z6554 u28 28),Z2726,Z2726⟩,⟨Z3803,Z7561,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4150 u84 84),Z7843,(R u76 Z178 76)⟩,⟨(R Z1101 u30 30),(R Z5071 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2089 57),(R Z5648 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6839 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4331,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5195 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2310,(R Z5833 u117 117),Z2310,Z2310⟩,⟨Z3441,(R Z6994 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z652,(R (R Z4524 u38 38) u102 102),Z652,Z652⟩,⟨Z1643,(R (R Z5332 u90 90) u93 93),Z1643,Z1643⟩,⟨(R u121 Z2548 121),Z6238,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,Z7308,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z851 65),Z4935,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1846,Z5481,Z1846,Z1846⟩,⟨Z2838,Z6650,Z2838,Z2838⟩,⟨Z3854,Z7605,Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31645 ok31645)
