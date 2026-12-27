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
private def s39133 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375485) (lf 8560226090190170095654) (lf 155653)) (node (lf 11068532859376786292748) (lf 981894675969933352) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5302214727) (lf 7527172407557188288576) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 1130534360165761072) (lf 811059) (lf 811059))) (node (node (lf 253963) (lf 119852807700491) (lf 253963) (lf 253963)) (node (lf 11437512780695877238806) (lf 864785694911365164) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2040033) (lf 8265123241897275113548) (lf 2040033) (lf 2040033)) (node (lf 14093884496544902529118) (lf 792723697592205320) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 85232590957989897477251082) (lf 774704904928591900) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115557105825) (lf 105561572507700) (lf 106115557105825) (lf 106115557105825)) (node (lf 9445746397716005126304) (lf 137999715434504) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211559) (lf 7305676342096147333132) (lf 3211559) (lf 3211559))) (node (node (lf 15033958561) (lf 981870487788011548) (lf 15033958561) (lf 15033958561)) (node (lf 12101532530700077023300) (lf 9150503894947532996662) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15638257865) (lf 1130496975293464602) (lf 15638257865) (lf 15638257865)) (node (lf 3260747) (lf 7453367393773962166294) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597603) (lf 85765396856843) (lf 1071961177267748926) (lf 1597603)) (node (lf 8707709976289488486564) (lf 1117009263874179112) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553310987325458780586000) (lf 954868681233039424) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958517) (lf 1130531062570352702) (lf 958517) (lf 958517))) (node (node (lf 1812111379) (lf 1008918473160097803) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 8043735273822407524396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 8486484175180238897236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293443) (lf 1044931877552914440) (lf 3293443) (lf 3293443))) (node (node (lf 1279039888305635340) (lf 7822239228152575868956) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5570617411) (lf 1035944469373550644) (lf 5570617411) (lf 5570617411)) (node (lf 15906414757) (lf 1130484879725854732) (lf 15906414757) (lf 15906414757)) (node (lf 3506477) (lf 6051252713483388846100) (lf 3506477) (lf 3506477))) (node (node (lf 12013887651) (lf 864785690750451752) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 1035927978309894198) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288176132714901618730) (lf 855771897982861344) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3539285) (lf 8781442900588476366880) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221798021) (lf 100059182333959) (lf 8560226103384309628990) (lf 13221798021)) (node (lf 1450033) (lf 819749693805723692) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 7822338331533634011208) (lf 1728707) (lf 1728707)) (node (lf 1693419988264583272) (lf 1044949470611832912) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 46731190509587) (lf 123152416636939) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953559197) (lf 1116987273641803820) (lf 12953559197) (lf 12953559197)) (node (lf 53332690034767) (lf 9150593986731289870426) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260685) (lf 1044942872669356040) (lf 3260685) (lf 3260685))) (node (node (lf 8117414157133615939732) (lf 85770363158556) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 117111747289283) (lf 136347495776308) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798886) (lf 1130488178797658132) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391803) (lf 8560081965106489327636) (lf 3391803) (lf 3391803))) (node (node (lf 10847144912192639614982) (lf 119852807651368) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928551710733) (lf 1008916274136809530) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438324327) (lf 1130500274633703462) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359079) (lf 8560226086891635212320) (lf 3359079) (lf 3359079)))) (node (node (node (lf 42334217805837) (lf 1116987273641295883) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557187603) (lf 819749697295401004) (lf 3557187603) (lf 3557187603)) (node (lf 1728663) (lf 8486511190180933402696) (lf 1728663) (lf 1728663)) (node (lf 208915397509228) (lf 936830091722391560) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10256632915856606773254) (lf 918820090991149084) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581121) (lf 112155286782004) (lf 1581121) (lf 1581121)) (node (lf 193520556818464) (lf 136347898544234) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522841) (lf 7305577262904345001996) (lf 3522841) (lf 3522841))) (node (node (lf 53328528793629) (lf 9150485866255372320796) (lf 53328528793629) (lf 53328528793629)) (node (lf 12027736546106405347334) (lf 8486367065097252634678) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8781695141208057757862) (lf 1130491477466808342) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3547567) (lf 8560199058696801173524) (lf 3547567) (lf 3547567))) (node (node (lf 1400875) (lf 109955995090984) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 116556688949306) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657385143260479568) (lf 936842188833816618) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 3482023) (lf 8781695104366632828964) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155659) (lf 3473789) (lf 7305703380186586021930) (lf 155659)) (node (lf 97318390292621) (lf 1117002666804314152) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 8486403099391829803072) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 107764488560708) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 136347495383051) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091751) (lf 8265042159511796252716) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950537) (lf 981896877409255500) (lf 16711950537) (lf 16711950537)) (node (lf 17249018081) (lf 1071946878649925640) (lf 17249018081) (lf 17249018081))) (node (node (lf 119857237680274) (lf 900805692213329948) (lf 119857237680274) (lf 119857237680274)) (node (lf 141300197630113) (lf 1008916274136809524) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892579) (lf 12348989448) (lf 1892579) (lf 1892579)) (node (lf 3326247) (lf 909828289194442764) (lf 3326247) (lf 3326247))) (node (node (lf 2885984291) (lf 1008892085552283676) (lf 2885984291) (lf 2885984291)) (node (lf 13490512069) (lf 954863183674900534) (lf 13490512069) (lf 13490512069)) (node (lf 61030211084363) (lf 1130511268944838682) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391821) (lf 8560226081394077073430) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483101701) (lf 954848888546885639) (lf 999906881764573252) (lf 2483101701)) (node (lf 8707709976289488437388) (lf 119853881704488) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027423944) (lf 8486484164185122619456) (lf 14027423944) (lf 14027423944)) (node (lf 8121147447) (lf 1130517868833275972) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 112158642372619) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 954857687458938924) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956382669815962) (lf 8486511196778003169364) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3449251) (lf 108863999754248) (lf 3449251) (lf 3449251))) (node (node (lf 88521223397517) (lf 819740901202378780) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624713411) (lf 1008926169741606964) (lf 13624713411) (lf 13624713411)) (node (lf 129757540286628) (lf 1130493675819008012) (lf 129757540286628) (lf 129757540286628)) (node (lf 3244337) (lf 7231844334202947633172) (lf 3244337) (lf 3244337))) (node (node (lf 29139809902627) (lf 981879282806915112) (lf 29139809902627) (lf 29139809902627)) (node (lf 99740291233317385788735498) (lf 900825483422728250) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742765) (lf 936836691275677728) (lf 7315742765) (lf 7315742765)) (node (lf 3473755) (lf 909828290536620064) (lf 3473755) (lf 3473755)))) (node (node (node (lf 581639) (lf 123151745089547) (lf 8781695121958818873412) (lf 581639)) (node (lf 4362477613) (lf 954857684640104492) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 9150503904843137646664) (lf 1744981) (lf 1744981)) (node (lf 16712130793) (lf 1130534363252768862) (lf 16712130793) (lf 16712130793))) (node (node (lf 46731190509573) (lf 1117019159478976523) (lf 46731190509573) (lf 46731190509573)) (node (lf 35738356244535) (lf 864791188308672564) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701855) (lf 1035947769519194202) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244303) (lf 1044949469739221000) (lf 3244303) (lf 3244303))) (node (node (lf 2214846491) (lf 8043645193033766928412) (lf 2214846491) (lf 2214846491)) (node (lf 14295834821) (lf 900819985864540214) (lf 14295834821) (lf 14295834821)) (node (lf 131407277777063) (lf 1130494775867523092) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522875) (lf 909828289731313684) (lf 3522875) (lf 3522875))) (node (node (lf 26940786663461) (lf 136347495333928) (lf 26940786663461) (lf 26940786663461)) (node (lf 12248998395249496195084) (lf 109959619084346) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13503584176538450182222) (lf 1130512369261789222) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3359083) (lf 828753601907441700) (lf 3359083) (lf 3359083)))) (node (node (node (lf 81000834017453136398098442) (lf 109955995041803) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 100067571941522) (lf 900814488306401324) (lf 100067571941522) (lf 100067571941522)) (node (lf 2023623) (lf 1035937872572366920) (lf 2023623) (lf 2023623)) (node (lf 2056381) (lf 882787994900283400) (lf 2056381) (lf 2056381))) (node (node (lf 1543675913) (lf 1035913683047612444) (lf 1543675913) (lf 1543675913)) (node (lf 1441187619047604256) (lf 126450682773556) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025212065) (lf 137999716098084) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293467) (lf 8559955859918876213260) (lf 3293467) (lf 3293467))) (node (node (lf 4362346525) (lf 8486421093999130017820) (lf 4362346525) (lf 4362346525)) (node (lf 126457260597442) (lf 7527172402059630149686) (lf 126457260597442) (lf 126457260597442)) (node (lf 1908841) (lf 1130500273559961622) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 828750302432985110) (lf 3162439) (lf 3162439))) (node (node (lf 10994736881380184383498) (lf 126450682773544) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 121509793800333) (lf 1117012562409111610) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657384043480219696) (lf 1130534359763107882) (lf 1657384043480219696) (lf 1657384043480219696)) (node (lf 3391859) (lf 8560081975002093977638) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548883) (lf 3383707) (lf 882806693846089776) (lf 548883)) (node (lf 103915728511141) (lf 1008918473160097832) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465225) (lf 7822338327135587500096) (lf 5436465225) (lf 5436465225)) (node (lf 2056403) (lf 138003608961118) (lf 2056403) (lf 2056403))) (node (node (lf 2214731785) (lf 1008911876090232839) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841255) (lf 900814491930394668) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 1008918475173527628) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 891803990382395400) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 1008892084880834588) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595480224) (lf 109959619084340) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504007331) (lf 138001863180296) (lf 15504007331) (lf 15504007331)) (node (lf 3162411) (lf 5903633724897170210836) (lf 3162411) (lf 3162411))) (node (node (lf 3422904355) (lf 9150620974244193681436) (lf 3422904355) (lf 3422904355)) (node (lf 15638012103) (lf 981884781439172662) (lf 15638012103) (lf 15638012103)) (node (lf 61030076801099) (lf 1130525562596212762) (lf 61030076801099) (lf 61030076801099)) (node (lf 3178833) (lf 828753601236353050) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630618117) (lf 1008892084880637963) (lf 1071965575314260038) (lf 4630618117)) (node (lf 1958065) (lf 123152416636968) (lf 1958065) (lf 1958065)) (node (lf 6107603027) (lf 8486511185782886891584) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 1130517868967493702) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 1117009263874179083) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115739) (lf 9150566939844758159404) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832853149) (lf 1035944469642133588) (lf 14832853149) (lf 14832853149)) (node (lf 3383707) (lf 130854232637448) (lf 3383707) (lf 3383707))) (node (node (lf 88521223348365) (lf 900805692213379100) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 119855223881780) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616103) (lf 1130507969470382092) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473717) (lf 8560009907512451268628) (lf 3473717) (lf 3473717))) (node (node (lf 11611185285) (lf 1116987273641295912) (lf 11611185285) (lf 11611185285)) (node (lf 13691871426) (lf 1008911876090232890) (lf 13691871426) (lf 13691871426)) (node (lf 1941709) (lf 1130534359092019232) (lf 1941709) (lf 1941709)) (node (lf 3318163) (lf 1071957877122252832) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926016521) (lf 94561490010123) (lf 8781695128555888640080) (lf 40134926016521)) (node (lf 4362477585) (lf 1116987273641361452) (lf 4362477585) (lf 4362477585)) (node (lf 1531287650685190164) (lf 8486457146985404858440) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16712016057) (lf 765688905285599240) (lf 16712016057) (lf 16712016057))) (node (node (lf 85771907383428) (lf 8456585223) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823216705591) (lf 981884780365135924) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664121374) (lf 1035951066711900256) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162391) (lf 5903624713299868942348) (lf 3162391) (lf 3162391))) (node (node (lf 2080595991) (lf 9150449837458353291292) (lf 2080595991) (lf 2080595991)) (node (lf 13758931077) (lf 1035927976698921014) (lf 13758931077) (lf 13758931077)) (node (lf 131407143526599) (lf 138001058529300) (lf 131407143526599) (lf 131407143526599)) (node (lf 3309887) (lf 1071957876316946452) (lf 3309887) (lf 3309887))) (node (node (lf 57727649128487) (lf 918834384642424872) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724082885) (lf 112157300195386) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976881) (lf 1071947978631921702) (lf 7449976881) (lf 7449976881)) (node (lf 3506539) (lf 828755800930730020) (lf 3506539) (lf 3506539)))) (node (node (node (lf 112711552966797) (lf 7113965579) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387172460461588500) (lf 94565114003500) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14161600663) (lf 109959619362888) (lf 14161600663) (lf 14161600663)) (node (lf 1941725) (lf 101165807435784) (lf 1941725) (lf 1941725))) (node (node (lf 153933775536136) (lf 774704901304713244) (lf 153933775536136) (lf 153933775536136)) (node (lf 106115691421857) (lf 900825483422728244) (lf 106115691421857) (lf 106115691421857)) (node (lf 141302345490593) (lf 138002266234954) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440925) (lf 7674521151578461880332) (lf 3440925) (lf 3440925))) (node (node (lf 4362346513) (lf 8043735265026314502172) (lf 4362346513) (lf 4362346513)) (node (lf 40136939708425) (lf 8486403093894271664182) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 1130514567211335702) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342663) (lf 828753600967917590) (lf 3342663) (lf 3342663))) (node (node (lf 26941055131685) (lf 900825483422728232) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 1117015860944044090) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958515) (lf 1130512369932877872) (lf 958515) (lf 958515)) (node (lf 3408249) (lf 909828290939273254) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 8560226095687728234544) (lf 1335429)) (node (lf 130304007577741) (lf 981901273039798312) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436448785) (lf 9150503900445091135552) (lf 5436448785) (lf 5436448785)) (node (lf 1728691) (lf 1130512370872401982) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 1116998268757737483) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 8486421102795223040044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696389844702937114) (lf 1117004865827848268) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227907) (lf 792726996127137800) (lf 3227907) (lf 3227907))) (node (node (lf 18143888187405) (lf 85770363109404) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 1117004865827602484) (lf 4765294659) (lf 4765294659)) (node (lf 15235326117) (lf 138002668584968) (lf 15235326117) (lf 15235326117)) (node (lf 3309867) (lf 8559964871516177481748) (lf 3309867) (lf 3309867))) (node (node (lf 12013838499) (lf 1116978477951549468) (lf 12013838499) (lf 12013838499)) (node (lf 15638077641) (lf 9150593966940080570422) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133265261609034) (lf 1130494776672829472) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391829) (lf 828755800662294560) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 1116978477548142603) (lf 1071984267011932264) (lf 11074117765)) (node (lf 1564839) (lf 126452293746728) (lf 1564839) (lf 1564839)) (node (lf 14698586323) (lf 1035933475868033088) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 1130525565817438282) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 1117012562409111559) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909018) (lf 1008900882987483180) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832804045) (lf 116556689129556) (lf 14832804045) (lf 14832804045)) (node (lf 3260681) (lf 1044939574134423560) (lf 3260681) (lf 3260681))) (node (node (lf 121506840682637) (lf 1008892084880883740) (lf 121506840682637) (lf 121506840682637)) (node (lf 46734412161093) (lf 123153758814260) (lf 46734412161093) (lf 46734412161093)) (node (lf 65428391780391) (lf 1130517865075179532) (lf 65428391780391) (lf 65428391780391)) (node (lf 3408183) (lf 7674593213570546450452) (lf 3408183) (lf 3408183))) (node (node (lf 56628540137507) (lf 105557411659816) (lf 56628540137507) (lf 56628540137507)) (node (lf 1679437) (lf 105561572507706) (lf 1679437) (lf 1679437)) (node (lf 7449960551) (lf 138001058660388) (lf 7449960551) (lf 7449960551)) (node (lf 3473761) (lf 7674728328156437577760) (lf 3473761) (lf 3473761)))) (node (node (node (lf 221195) (lf 1008900880973791243) (lf 221195) (lf 221195)) (node (lf 1466419) (lf 7379517379178834346028) (lf 1466419) (lf 1466419)) (node (lf 14832803989) (lf 8486484168583169130568) (lf 14832803989) (lf 14832803989)) (node (lf 1007723) (lf 936825693675814920) (lf 1007723) (lf 1007723))) (node (node (lf 954848892909928580) (lf 819740897712603164) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11732696719620923899934) (lf 1116992771199516724) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 15034212570) (lf 123153758896224) (lf 15034212570) (lf 15034212570)) (node (lf 3293463) (lf 6493920523659648335884) (lf 3293463) (lf 3293463))) (node (node (lf 6375596055) (lf 8043681221830785957916) (lf 6375596055) (lf 6375596055)) (node (lf 56630151028807) (lf 7379562420672666271798) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143297191) (lf 1130517865612050452) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440961) (lf 7674728321559367811092) (lf 3440961) (lf 3440961))) (node (node (lf 57727112224777) (lf 1035927976698888232) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 1008922871206674490) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315726417) (lf 1130507971483648042) (lf 7315726417) (lf 7315726417)) (node (lf 3375473) (lf 8560081973902582349860) (lf 3375473) (lf 3375473)))) (node (node (node (lf 112161730035853) (lf 105557411708939) (lf 112161730035853) (lf 112161730035853)) (node (lf 65425170161703) (lf 7822284272944942678060) (lf 65425170161703) (lf 65425170161703)) (node (lf 1843413) (lf 8486457149184428113996) (lf 1843413) (lf 1843413)) (node (lf 69826975227999) (lf 936836688792256520) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 50031738740763) (lf 7527046286976412385308) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691323553) (lf 1008911876090232884) (lf 106115691323553) (lf 106115691323553)) (node (lf 17248821457) (lf 137998641561608) (lf 17248821457) (lf 17248821457)) (node (lf 3178785) (lf 828752500785184780) (lf 3178785) (lf 3178785))) (node (node (lf 87046201075363972919820304) (lf 9150539909450900865052) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729796874309) (lf 7822338321638029361206) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032745) (lf 1130534358420930582) (lf 8121032745) (lf 8121032745)) (node (lf 3490121) (lf 1044936278686892054) (lf 3490121) (lf 3490121))) (node (node (lf 59926403964965) (lf 105560230330408) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465227) (lf 126452293746746) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 1130525564072607792) (lf 974899) (lf 974899)) (node (lf 3506553) (lf 1071957877524906022) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 8781587019075087368230) (lf 286725)) (node (lf 11068532857727317475340) (lf 1008916274136809512) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989323) (lf 7822320312737077985344) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 104465953628222) (lf 679987) (lf 679987))) (node (node (lf 647179) (lf 126450682773515) (lf 647179) (lf 647179)) (node (lf 105015777091763) (lf 7527172396562072010796) (lf 105015777091763) (lf 105015777091763)) (node (lf 2040009) (lf 8486484170782192386124) (lf 2040009) (lf 2040009)) (node (lf 14093884496544902529086) (lf 101166075904008) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85232590957989897410068490) (lf 819740897712701468) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115288670369) (lf 918844280247222324) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859683) (lf 137999849668616) (lf 1859683) (lf 1859683)) (node (lf 3227943) (lf 828759097855049740) (lf 3227943) (lf 3227943))) (node (node (lf 123158188531868) (lf 9150566931048665137180) (lf 123158188531868) (lf 123158188531868)) (node (lf 12101532530700077023240) (lf 8043735279319965663286) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16712016073) (lf 1130500273828397082) (lf 16712016073) (lf 16712016073)) (node (lf 3293515) (lf 7674728322658879438870) (lf 3293515) (lf 3293515)))) (node (node (node (lf 106663500726404) (lf 85765799510027) (lf 891820490707484740) (lf 106663500726404)) (node (lf 8707655931444491223180) (lf 116556688949288) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085556937) (lf 9150539929242110165056) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 1130534361105285182) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 1035940071326973963) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184567) (lf 8265096202707324796972) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675162) (lf 981901274113589332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 1071953475719790600) (lf 3318163) (lf 3318163))) (node (node (lf 1279038238836817932) (lf 8043600157037493141532) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5570650179) (lf 116555346772020) (lf 5570650179) (lf 5570650179)) (node (lf 129757943185604) (lf 1130485979237498892) (lf 129757943185604) (lf 129757943185604)) (node (lf 3522861) (lf 6493974571253223391252) (lf 3522861) (lf 3522861))) (node (node (lf 15235113123) (lf 900814488306286632) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 1116992771199942710) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941613) (lf 1130507970812559392) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 855785095008075808) (lf 3359067) (lf 3359067)))) (node (node (node (lf 73735) (lf 100059182333963) (lf 7674737355146901635140) (lf 73735)) (node (lf 35737416605737) (lf 864785690750517292) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728659) (lf 8043699260418551283784) (lf 1728659) (lf 1728659)) (node (lf 206716307161204) (lf 1071971068376105040) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3557007381) (lf 1117015860944044043) (lf 3557007381) (lf 3557007381)) (node (lf 12684992669) (lf 94566456573996) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701915) (lf 1008926171754922074) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293453) (lf 936857579513495560) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615939724) (lf 7379562406379015110684) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13758931139) (lf 8456585268) (lf 13758931139) (lf 13758931139)) (node (lf 128108608643271) (lf 720657312494387220) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440955) (lf 855785094202769428) (lf 3440955) (lf 3440955))) (node (node (lf 127005875298467) (lf 123151745187880) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388872717) (lf 1035937872303685690) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076833871) (lf 138001058676774) (lf 61030076833871) (lf 61030076833871)) (node (lf 3408231) (lf 8781587015776552484896) (lf 3408231) (lf 3408231)))) (node (node (node (lf 80999653353768227677749252) (lf 94566456066059) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959873587) (lf 9150404810258172526636) (lf 3959873587) (lf 3959873587)) (node (lf 1827015) (lf 1008916274808094792) (lf 1827015) (lf 1827015)) (node (lf 2105595) (lf 1044916484389896200) (lf 2105595) (lf 2105595))) (node (node (lf 12282159251) (lf 954848888546983964) (lf 12282159251) (lf 12282159251)) (node (lf 35738356162593) (lf 116553870164020) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457250336) (lf 16845283336) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195163) (lf 7453151215494289850380) (lf 3195163) (lf 3195163))) (node (node (lf 4362346527) (lf 900805695837372444) (lf 4362346527) (lf 4362346527)) (node (lf 12027736546106338197510) (lf 864791191127326774) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076843046387410583718) (lf 1130493676490096662) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178821) (lf 8560226080294565445652) (lf 3178821) (lf 3178821))) (node (node (lf 58827831877675) (lf 116553870164008) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 1008926169741606970) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657385143260479536) (lf 1130517867088445482) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3506545) (lf 828755801064947750) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 286731) (lf 3506557) (lf 936849888971980842) (lf 286731)) (node (lf 103915460059301) (lf 109959619084328) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 900825485704495168) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 114361558278224) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 8456192011) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091735) (lf 8486403088396713525292) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354475966664) (lf 8486511192379956658252) (lf 136354475966664) (lf 136354475966664)) (node (lf 17249018049) (lf 792724797103849480) (lf 17249018049) (lf 17249018049))) (node (node (lf 14631010459) (lf 918820090991247388) (lf 14631010459) (lf 14631010459)) (node (lf 7121298999747529801888) (lf 1035937872303685684) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1859779) (lf 12349038600) (lf 1859779) (lf 1859779)) (node (lf 3408169) (lf 936849886958714892) (lf 3408169) (lf 3408169))) (node (node (lf 6644080675) (lf 9150593952646429409308) (lf 6644080675) (lf 6644080675)) (node (lf 128106595147973) (lf 954863185017077814) (lf 128106595147973) (lf 128106595147973)) (node (lf 61030211084331) (lf 1130512368456482842) (lf 61030211084331) (lf 61030211084331)) (node (lf 3440973) (lf 8781695096670051434518) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630585349) (lf 981870486713761799) (lf 1044942878038360132) (lf 4630585349)) (node (lf 1450155) (lf 1117012562409111592) (lf 1450155) (lf 1450155)) (node (lf 15034097868) (lf 981890278997311552) (lf 15034097868) (lf 15034097868)) (node (lf 8523800679) (lf 1130525565414785092) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 981901273039798283) (lf 10403094675) (lf 10403094675)) (node (lf 16644513974) (lf 8265123224305089069100) (lf 16644513974) (lf 16644513974)) (node (lf 15101305051) (lf 1008922871877861460) (lf 15101305051) (lf 15101305051)) (node (lf 3482023) (lf 114361557975048) (lf 3482023) (lf 3482023))) (node (node (lf 86322065875085) (lf 9150404801462079504412) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 1035947767908483124) (lf 14161584323) (lf 14161584323)) (node (lf 129757942939812) (lf 1130494775330652172) (lf 129757942939812) (lf 129757942939812)) (node (lf 3375413) (lf 7305631310497920057364) (lf 3375413) (lf 3375413))) (node (node (lf 29140078370853) (lf 1008900880973791272) (lf 29140078370853) (lf 29140078370853)) (node (lf 120410282221763) (lf 918839882200645690) (lf 120410282221763) (lf 120410282221763)) (node (lf 893005) (lf 936836691678330912) (lf 893005) (lf 893005)) (node (lf 3490139) (lf 936849888300892192) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2751537157) (lf 126450682626059) (lf 8560226107782356140102) (lf 2751537157)) (node (lf 35737416572945) (lf 981879282806980652) (lf 35737416572945) (lf 35737416572945)) (node (lf 1531287650685304900) (lf 918844283602698312) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 17249018089) (lf 1130534363923857512) (lf 17249018089) (lf 17249018089))) (node (node (lf 46732801187861) (lf 126452293746699) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823350956091) (lf 900819985864507444) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451407) (lf 1117012562409242714) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260687) (lf 1071984262045827080) (lf 3260687) (lf 3260687))) (node (node (lf 2214846487) (lf 8265006121918684200988) (lf 2214846487) (lf 2214846487)) (node (lf 13490495621) (lf 954863182198292534) (lf 13490495621) (lf 13490495621)) (node (lf 135805324288199) (lf 1130496974890811412) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211583) (lf 936849887495585812) (lf 3211583) (lf 3211583))) (node (node (lf 22542605918217) (lf 8456142888) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124497688531386380) (lf 954875276826345530) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958118) (lf 1130514568285077542) (lf 1958118) (lf 1958118)) (node (lf 3391851) (lf 7674593222366639472676) (lf 3391851) (lf 3391851)))) (node (node (node (lf 95118293049477) (lf 116553870114827) (lf 95118293049477) (lf 95118293049477)) (node (lf 1387172460461703204) (lf 954857684640153644) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1630359) (lf 9150620998433449492552) (lf 1630359) (lf 1630359)) (node (lf 2105581) (lf 891795194289242120) (lf 2105581) (lf 2105581))) (node (node (lf 2214780937) (lf 85769020833820) (lf 2214780937) (lf 2214780937)) (node (lf 1441187619047604256) (lf 7114014772) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321425) (lf 138000118751274) (lf 15101321425) (lf 15101321425)) (node (lf 3326235) (lf 8781316788803793485836) (lf 3326235) (lf 3326235))) (node (node (lf 6509830173) (lf 918820093004709916) (lf 6509830173) (lf 6509830173)) (node (lf 1646665) (lf 7822320307239519846454) (lf 1646665) (lf 1646665)) (node (lf 8121032807) (lf 138001058545686) (lf 8121032807) (lf 8121032807)) (node (lf 3211591) (lf 7231844335302459260950) (lf 3211591) (lf 3211591))) (node (node (lf 10994736881380117200906) (lf 7114014760) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130305886822541) (lf 119855223881786) (lf 130305886822541) (lf 130305886822541)) (node (lf 974965) (lf 138001058758704) (lf 974965) (lf 974965)) (node (lf 3473779) (lf 855785095410728998) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 548899) (lf 3408255) (lf 891813893100847152) (lf 548899)) (node (lf 97318390243469) (lf 112157300195368) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 8043699256020504772672) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056371) (lf 130854232694894) (lf 2056371) (lf 2056371))) (node (node (lf 3288473609) (lf 1035933474257109003) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841239) (lf 7822338316140471222316) (lf 105015642841239) (lf 105015642841239)) (node (lf 50033349713947) (lf 1035940071595622476) (lf 50033349713947) (lf 50033349713947)) (node (lf 3187075) (lf 936839987327189000) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236565) (lf 1035913683047710748) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602264933327044768) (lf 981896874993221684) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15906709731) (lf 138001997414408) (lf 15906709731) (lf 15906709731)) (node (lf 3195179) (lf 6493929535256949604372) (lf 3195179) (lf 3195179))) (node (node (lf 6644129827) (lf 1035913684658733084) (lf 6644129827) (lf 6644129827)) (node (lf 14027399365) (lf 9150566945342316298294) (lf 14027399365) (lf 14027399365)) (node (lf 61030076801067) (lf 1130531060154433562) (lf 61030076801067) (lf 61030076801067)) (node (lf 3211601) (lf 8560226083593100328986) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630683653) (lf 1035913683047514123) (lf 936859785516154954) (lf 4630683653)) (node (lf 1400999) (lf 1117015860944044072) (lf 1400999) (lf 1400999)) (node (lf 6107586627) (lf 9150593972437638709312) (lf 6107586627) (lf 6107586627)) (node (lf 2040055) (lf 1130525565549002822) (lf 2040055) (lf 2040055))) (node (node (lf 12013723795) (lf 116556688949259) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 981879285223211052) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305045) (lf 9150621005030519259220) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 882809985133166600) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638229) (lf 918820090991296540) (lf 103914654638229) (lf 103914654638229)) (node (lf 15235375299) (lf 1035951066443415604) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 1130512367516958732) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506485) (lf 7674584206371291693076) (lf 3506485) (lf 3506485))) (node (node (lf 94569074278532) (lf 94566456066088) (lf 94569074278532) (lf 94569074278532)) (node (lf 14631403723) (lf 1035933474257109050) (lf 14631403723) (lf 14631403723)) (node (lf 1941677) (lf 1130494776941264932) (lf 1941677) (lf 1941677)) (node (lf 3375457) (lf 7674701306558673305632) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4899282953) (lf 94561892663307) (lf 8781695136252470034526) (lf 4899282953)) (node (lf 11215908654132547092496) (lf 94566456131628) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14295916693) (lf 954873079279550536) (lf 14295916693) (lf 14295916693)) (node (lf 1153058410315186360) (lf 792710503452475400) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 954848892909928580) (lf 8456585227) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823216705567) (lf 1008906378532012084) (lf 69823216705567) (lf 69823216705567)) (node (lf 12913288357932668928030) (lf 9150621011627589025888) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211543) (lf 6051198665889813790732) (lf 3211543) (lf 3211543))) (node (node (lf 4228112411) (lf 864776898818342940) (lf 4228112411) (lf 4228112411)) (node (lf 14295801989) (lf 100062672142390) (lf 14295801989) (lf 14295801989)) (node (lf 131407143526567) (lf 1130507970007253012) (lf 131407143526567) (lf 131407143526567)) (node (lf 3350935) (lf 7674701299961603538964) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241161) (lf 954863182198259752) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323595) (lf 1117004865827602490) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449944145) (lf 1130534359494672422) (lf 7449944145) (lf 7449944145)) (node (lf 3539307) (lf 7305676355290286866468) (lf 3539307) (lf 3539307)))) (node (node (node (lf 94568470126724) (lf 136347495333899) (lf 94568470126724) (lf 94568470126724)) (node (lf 1499191) (lf 1116987273641410604) (lf 1499191) (lf 1499191)) (node (lf 14966907031) (lf 1117002667207360584) (lf 14966907031) (lf 14966907031)) (node (lf 1941693) (lf 882793492458504200) (lf 1941693) (lf 1941693))) (node (node (lf 1269787) (lf 6715389547731715719196) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 918839882200645684) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305041) (lf 138003608412254) (lf 15101305041) (lf 15101305041)) (node (lf 3473693) (lf 7674539165976971395084) (lf 3473693) (lf 3473693))) (node (node (lf 6509830161) (lf 8265096193911231774748) (lf 6509830161) (lf 6509830161)) (node (lf 57729796874311) (lf 900819988146356278) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500754985) (lf 1130517865746268182) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408201) (lf 855785094336987158) (lf 3408201) (lf 3408201))) (node (node (lf 26941055131661) (lf 954868679756480552) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 123153758814266) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007735) (lf 1130514568956166192) (lf 1007735) (lf 1007735)) (node (lf 3424633) (lf 936849888703545382) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 8781695110963702595632) (lf 1597573)) (node (lf 103915460010125) (lf 1008922871206674472) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223433) (lf 8043735284817523802176) (lf 6510223433) (lf 6510223433)) (node (lf 1126035161941164210) (lf 1130514569895690302) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5436219409) (lf 105561572507659) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 918828889097732140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696388194831515674) (lf 112158642618444) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3252619) (lf 101166478606344) (lf 3252619) (lf 3252619))) (node (node (lf 10477894764999764770828) (lf 7084369465202851627036) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5033730115) (lf 112158642372660) (lf 5033730115) (lf 5033730115)) (node (lf 15906709701) (lf 138003608223752) (lf 15906709701) (lf 15906709701)) (node (lf 3375405) (lf 5903651739295679725588) (lf 3375405) (lf 3375405))) (node (node (lf 15235063971) (lf 94561490010152) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 1008906380545622070) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609002) (lf 1130496975696117792) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424597) (lf 828759099197227040) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 85770362912779) (lf 7305793463174249873470) (lf 13221601413)) (node (lf 1958055) (lf 136347495776296) (lf 1958055) (lf 1958055)) (node (lf 14295916739) (lf 1116998268758081600) (lf 14295916739) (lf 14295916739)) (node (lf 2023607) (lf 1130531063375659082) (lf 2023607) (lf 2023607))) (node (node (lf 7748434236364146507923) (lf 1117012562409111563) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957843482) (lf 1035922479409578028) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832803997) (lf 1117009264277127252) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 891820483057057800) (lf 3178765) (lf 3178765))) (node (node (lf 103914386137229) (lf 1035913683047759900) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926090784102505085681668) (lf 126450951569460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 1130525561656688652) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424567) (lf 8560036929110215540756) (lf 3424567) (lf 3424567))) (node (node (lf 10846928731713944436742) (lf 109955995041832) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 44535388921925) (lf 918844280247222330) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735147) (lf 1130507971080994852) (lf 8523735147) (lf 8523735147)) (node (lf 3490145) (lf 8560172043696106668064) (lf 3490145) (lf 3490145)))) (node (node (node (lf 352267) (lf 1035922479140667403) (lf 352267) (lf 352267)) (node (lf 3691421747) (lf 7527091331768779194412) (lf 3691421747) (lf 3691421747)) (node (lf 14295802005) (lf 981894677043822664) (lf 14295802005) (lf 14295802005)) (node (lf 1007707) (lf 720657306387382280) (lf 1007707) (lf 1007707))) (node (node (lf 116558702747780) (lf 85765799608348) (lf 116558702747780) (lf 116558702747780)) (node (lf 11732696719070832541726) (lf 100064014286900) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1843297) (lf 1117015861346893920) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 828743704692031500) (lf 3408153) (lf 3408153))) (node (node (lf 6375858207) (lf 8265042150715703230492) (lf 6375858207) (lf 6375858207)) (node (lf 12027628456416746422278) (lf 7822284278442500816950) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 135805189808295) (lf 1130525562193559572) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473729) (lf 7674737328758622568468) (lf 3473729) (lf 3473729))) (node (node (lf 57727649128457) (lf 100062672109608) (lf 57727649128457) (lf 57727649128457)) (node (lf 121509793849485) (lf 1035944469373550650) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315726385) (lf 1130511270018580522) (lf 7315726385) (lf 7315726385)) (node (lf 3408241) (lf 8781442902787499622436) (lf 3408241) (lf 3408241)))) (node (node (node (lf 918828892453707908) (lf 112155286781963) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65425170161687) (lf 8043645201829859950636) (lf 65425170161687) (lf 65425170161687)) (node (lf 1745097) (lf 954875278302806092) (lf 1745097) (lf 1745097)) (node (lf 69826975227967) (lf 1044923081459761160) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 50031738707987) (lf 7822194192156302082076) (lf 50031738707987) (lf 50031738707987)) (node (lf 141300197744801) (lf 1035933474257109044) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101206689) (lf 137998775795720) (lf 15101206689) (lf 15101206689)) (node (lf 3178789) (lf 7305649320498383061004) (lf 3178789) (lf 3178789))) (node (node (lf 123708011454621) (lf 954848891365916700) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535120437257) (lf 8043699250522946633782) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047028777) (lf 1130491477735243802) (lf 7047028777) (lf 7047028777)) (node (lf 3162443) (lf 1071957876451164182) (lf 3162443) (lf 3162443))) (node (node (lf 26941055082509) (lf 1116998268757737512) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 136347495776314) (lf 5436465223) (lf 5436465223)) (node (lf 1007699) (lf 1044931878425788464) (lf 1007699) (lf 1007699)) (node (lf 3539321) (lf 7305793449980110340134) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 8781695105466144456742) (lf 548869)) (node (lf 11068532859376786243596) (lf 1035937872303685672) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449731147) (lf 8043681241621995257920) (lf 7449731147) (lf 7449731147)) (node (lf 111830139851395718072385586) (lf 104465953677374) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 647199) (lf 7114014731) (lf 647199) (lf 647199)) (node (lf 101717107957927) (lf 7822320301741961707564) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101239497) (lf 981896876067078220) (lf 15101239497) (lf 15101239497)) (node (lf 14093884496544902398014) (lf 936838887815544840) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 120407060603027) (lf 85765799706652) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197695665) (lf 954873077803057204) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181492323) (lf 138000118136840) (lf 7181492323) (lf 7181492323)) (node (lf 3260711) (lf 7305703363693911605260) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 981870489130188828) (lf 1335331) (lf 1335331)) (node (lf 12101532530700077006856) (lf 8265096208204882935862) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 136355080093896) (lf 138001058578458) (lf 136355080093896) (lf 136355080093896)) (node (lf 3342667) (lf 7674737329858134196246) (lf 3342667) (lf 3342667)))) (node (node (node (lf 872488965) (lf 864776894657298443) (lf 909834889216999492) (lf 872488965)) (node (lf 8707709976289488486540) (lf 1008926169741606952) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123159329734856) (lf 954868682575216704) (lf 123159329734856) (lf 123159329734856)) (node (lf 8523817079) (lf 1130512371275055172) (lf 8523817079) (lf 8523817079))) (node (node (lf 3422773267) (lf 112157300195339) (lf 3422773267) (lf 3422773267)) (node (lf 12886417590) (lf 954857686116761644) (lf 12886417590) (lf 12886417590)) (node (lf 9224371956933029609626) (lf 9150566961834990714964) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3350935) (lf 104465953177608) (lf 3350935) (lf 3350935))) (node (node (lf 1279039888305586188) (lf 8264961085922410414108) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 6644392003) (lf 1117009263874179124) (lf 6644392003) (lf 6644392003)) (node (lf 129757943185572) (lf 1130488178260787212) (lf 129757943185572) (lf 129757943185572)) (node (lf 3178801) (lf 828750302298767380) (lf 3178801) (lf 3178801))) (node (node (lf 8338730055520019054755) (lf 918828887084204072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 100064014712886) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 893035) (lf 1130512368859136032) (lf 893035) (lf 893035)) (node (lf 3391835) (lf 882806692772347936) (lf 3391835) (lf 3391835)))) (node (node (node (lf 188423) (lf 105557411561483) (lf 8560181070686570725444) (lf 188423)) (node (lf 26941055115281) (lf 900814488306352172) (lf 26941055115281) (lf 26941055115281)) (node (lf 14698569923) (lf 8486421118188385828936) (lf 14698569923) (lf 14698569923)) (node (lf 206716307144808) (lf 1130534362313244752) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 5704491029) (lf 123153758814219) (lf 5704491029) (lf 5704491029)) (node (lf 105565801250972) (lf 1116987274044571692) (lf 105565801250972) (lf 105565801250972)) (node (lf 53332690034719) (lf 1035947768177016922) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162383) (lf 1044943972181000200) (lf 3162383) (lf 3162383))) (node (node (lf 8117414155484147122316) (lf 7527136358968959959068) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14295802051) (lf 136347898544180) (lf 14295802051) (lf 14295802051)) (node (lf 128108608643239) (lf 1130491477332590612) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473723) (lf 882806691967041556) (lf 3473723) (lf 3473723))) (node (node (lf 15503646887) (lf 126450682724392) (lf 15503646887) (lf 15503646887)) (node (lf 59928820162573) (lf 109958276907066) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438324303) (lf 1130507971215212582) (lf 69826438324303) (lf 69826438324303)) (node (lf 3424615) (lf 8781695102167609573408) (lf 3424615) (lf 3424615)))) (node (node (node (lf 81000833945388945089052676) (lf 3892740107) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388643) (lf 819749698637578284) (lf 12282388643) (lf 12282388643)) (node (lf 2023647) (lf 9150593976835685220424) (lf 2023647) (lf 2023647)) (node (lf 2056429) (lf 792716001010696200) (lf 2056429) (lf 2056429))) (node (node (lf 12215050386) (lf 981870486713860124) (lf 12215050386) (lf 12215050386)) (node (lf 175926223028272) (lf 119852807700532) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457250336) (lf 137998105485324) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244315) (lf 7674512144379207122956) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293663) (lf 7822338307344378200092) (lf 53330676293663) (lf 53330676293663)) (node (lf 15503794375) (lf 9150449851752004452406) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 1130494776001740822) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195205) (lf 8781587009179482718228) (lf 3195205) (lf 3195205))) (node (node (lf 10994520700901422022666) (lf 119852807700520) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 121510062301325) (lf 1035947767908483130) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657385143260282928) (lf 1130525563669954602) (lf 1657385143260282928) (lf 1657385143260282928)) (node (lf 3539313) (lf 828759099599880230) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 548875) (lf 3539325) (lf 8560226092389193351210) (lf 548875)) (node (lf 95119232770189) (lf 954875276826345512) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 9150485886046581620800) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 114361558327376) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 918839882200645643) (lf 3288473613) (lf 3288473613)) (node (lf 135802505339063) (lf 900814490588217388) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 1008918473831350348) (lf 1794139) (lf 1794139)) (node (lf 17248821441) (lf 101166210138120) (lf 17248821441) (lf 17248821441))) (node (node (lf 119857237680274) (lf 954848888547082268) (lf 119857237680274) (lf 119857237680274)) (node (lf 9445602264933595545776) (lf 109958276907060) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859747) (lf 16845832200) (lf 1859747) (lf 1859747)) (node (lf 3457321) (lf 7674728317161321299980) (lf 3457321) (lf 3457321))) (node (node (lf 2886000675) (lf 1008892086894460956) (lf 2886000675) (lf 2886000675)) (node (lf 14027399367) (lf 8265123229802647207990) (lf 14027399367) (lf 14027399367)) (node (lf 59930565173291) (lf 1130514567479771162) (lf 59930565173291) (lf 59930565173291)) (node (lf 3457357) (lf 828750302701420570) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409392645) (lf 981870486713761803) (lf 936857586492899398) (lf 1409392645)) (node (lf 1450151) (lf 119855223881768) (lf 1450151) (lf 1450151)) (node (lf 15034097864) (lf 9150566950839874437184) (lf 15034097864) (lf 15034097864)) (node (lf 8523800631) (lf 1130534361507938372) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 1035944469373550603) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 8486484153190006341676) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853205) (lf 9150593983432754987092) (lf 14832853205) (lf 14832853205)) (node (lf 3514795) (lf 122058139484168) (lf 3514795) (lf 3514795))) (node (node (lf 103914386186389) (lf 819740902544556060) (lf 103914386186389) (lf 103914386186389)) (node (lf 15235326147) (lf 119853881704500) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 1130496974353940492) (lf 1892455) (lf 1892455)) (node (lf 3391797) (lf 7674566191972782178324) (lf 3391797) (lf 3391797))) (node (node (lf 10773096719422698307588) (lf 1035922479140667432) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 119860459299010) (lf 954868679756480570) (lf 119860459299010) (lf 119860459299010)) (node (lf 892973) (lf 1130517866417356832) (lf 892973) (lf 892973)) (node (lf 3539291) (lf 999900283084193824) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2751602697) (lf 136347495235595) (lf 8781695123058330501190) (lf 2751602697)) (node (lf 4362477609) (lf 1008900880973856812) (lf 4362477609) (lf 4362477609)) (node (lf 1531287650685304852) (lf 8043735289215570313288) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 141303956185273) (lf 666609712007053320) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 117108525670547) (lf 136347495776263) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823350956087) (lf 918834384642424884) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451359) (lf 119855224012890) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293455) (lf 5534689831825006821388) (lf 3293455) (lf 3293455))) (node (node (lf 4228128799) (lf 8486367050803601473564) (lf 4228128799) (lf 4228128799)) (node (lf 14295867589) (lf 981884780365168694) (lf 14295867589) (lf 14295867589)) (node (lf 135805324288167) (lf 1130500273425743892) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244351) (lf 999900282278887444) (lf 3244351) (lf 3244351))) (node (node (lf 57727112241189) (lf 100059450884136) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124496039062568972) (lf 981896874993221690) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449976937) (lf 1130517866820010022) (lf 7449976937) (lf 7449976937)) (node (lf 3441003) (lf 8560036937906308562980) (lf 3441003) (lf 3441003)))) (node (node (node (lf 112710479093893) (lf 119852807651339) (lf 112710479093893) (lf 112710479093893)) (node (lf 1387172460461703188) (lf 981879282807029804) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 2023575) (lf 1035937873914544200) (lf 2023575) (lf 2023575)) (node (lf 2105565) (lf 936831191234035720) (lf 2105565) (lf 2105565))) (node (node (lf 2214764553) (lf 1116978477548240924) (lf 2214764553) (lf 2214764553)) (node (lf 175926222913568) (lf 136347495383092) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321377) (lf 138000521404464) (lf 15101321377) (lf 15101321377)) (node (lf 3375389) (lf 7231799293808627335180) (lf 3375389) (lf 3375389))) (node (node (lf 53328528777233) (lf 9150503880653881835548) (lf 53328528777233) (lf 53328528777233)) (node (lf 44535120453701) (lf 8043681236124437119030) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274569) (lf 1130507970141470742) (lf 7047274569) (lf 7047274569)) (node (lf 3227975) (lf 7674566193072293806102) (lf 3227975) (lf 3227975))) (node (node (lf 11544125602) (lf 136347495383080) (lf 11544125602) (lf 11544125602)) (node (lf 8707854109071898132676) (lf 1035951066443415610) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958563) (lf 1130507971886301232) (lf 958563) (lf 958563)) (node (lf 3252619) (lf 882806693175001126) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 1044936280431722544) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 1117004865827602472) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436448841) (lf 8265060184905422045248) (lf 5436448841) (lf 5436448841)) (node (lf 1859795) (lf 138004682702958) (lf 1859795) (lf 1859795))) (node (node (lf 5435957257) (lf 105560230330379) (lf 5435957257) (lf 5435957257)) (node (lf 100617327796375) (lf 8043699245025388494892) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844703002698) (lf 9150621000632472748108) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195139) (lf 1044926379994693640) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236557) (lf 85769020932124) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602263833815416992) (lf 1008918473160097844) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15638225093) (lf 138002265882632) (lf 15638225093) (lf 15638225093)) (node (lf 3244331) (lf 828744804740546580) (lf 3244331) (lf 3244331))) (node (node (lf 11208532131) (lf 1116978477548781596) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035269) (lf 981884782781349942) (lf 128107132035269) (lf 128107132035269)) (node (lf 61030076604459) (lf 1130534358689366042) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244369) (lf 8781695098869074690074) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630814725) (lf 85769020735495) (lf 1044949475108126800) (lf 4630814725)) (node (lf 1564843) (lf 123153758814248) (lf 1564843) (lf 1564843)) (node (lf 6107586579) (lf 1008911878103760960) (lf 6107586579) (lf 6107586579)) (node (lf 16712130743) (lf 1130534361642156102) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 1008926169741606923) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 1008900881645305900) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305037) (lf 1035944470984310868) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 891817184522125320) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682645) (lf 954848888547131420) (lf 121506840682645) (lf 121506840682645)) (node (lf 8338874188302428700867) (lf 123152416636980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808365607) (lf 1130514566540247052) (lf 61029808365607) (lf 61029808365607)) (node (lf 3522869) (lf 8560027921910960783380) (lf 3522869) (lf 3522869))) (node (node (lf 1368103) (lf 100059182432296) (lf 1368103) (lf 1368103)) (node (lf 119860459299010) (lf 105560230330426) (lf 119860459299010) (lf 119860459299010)) (node (lf 15906480301) (lf 1130496975964553252) (lf 15906480301) (lf 15906480301)) (node (lf 3408225) (lf 8560145022098342395936) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79791760605864921497911300) (lf 864785690750451719) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12953460909) (lf 819749694074175532) (lf 12953460909) (lf 12953460909)) (node (lf 117112149942421) (lf 9150539933640156676168) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056315) (lf 882782497342062600) (lf 2056315) (lf 2056315))) (node (node (lf 116558702747794) (lf 136347898544139) (lf 116558702747794) (lf 116558702747794)) (node (lf 11732417495893935570974) (lf 1035927976698888244) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 12913288357382577569822) (lf 1035951068054077536) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227927) (lf 6124985642184786214924) (lf 3227927) (lf 3227927))) (node (node (lf 6375596059) (lf 7527172387765978988572) (lf 6375596059) (lf 6375596059)) (node (lf 7822338331541218279556) (lf 1116992771199549494) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127008828350631) (lf 1130512368053829652) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375425) (lf 8560145015501272629268) (lf 3375425) (lf 3375425))) (node (node (lf 26940786647049) (lf 981884780365135912) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082829) (lf 112158642372666) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449944113) (lf 1130500274902138922) (lf 7449944113) (lf 7449944113)) (node (lf 3285391) (lf 828759099465662500) (lf 3285391) (lf 3285391)))) (node (node (node (lf 112160656171140) (lf 8456142859) (lf 112160656171140) (lf 112160656171140)) (node (lf 34638307680295) (lf 94566456180780) (lf 34638307680295) (lf 34638307680295)) (node (lf 16577716375) (lf 8043735291414593568844) (lf 16577716375) (lf 16577716375)) (node (lf 1810621) (lf 891800691847462920) (lf 1810621) (lf 1810621))) (node (node (lf 32437673631771) (lf 774704901707366428) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691389089) (lf 954868679756480564) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101304993) (lf 138004682154094) (lf 15101304993) (lf 15101304993)) (node (lf 3490077) (lf 828750301761896460) (lf 3490077) (lf 3490077))) (node (node (lf 6510092321) (lf 8486457122796149047324) (lf 6510092321) (lf 6510092321)) (node (lf 44535120453641) (lf 9150485880549023481910) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273269289) (lf 1130525562327777302) (lf 57731273269289) (lf 57731273269289)) (node (lf 3424585) (lf 891813891356016662) (lf 3424585) (lf 3424585))) (node (node (lf 59926672416811) (lf 981890277923356712) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854107422429315212) (lf 126450951569466) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 936845487368699952) (lf 974947) (lf 974947)) (node (lf 3449251) (lf 999900283486847014) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335443) (lf 774704900767711243) (lf 936853188446388286) (lf 1335443)) (node (lf 130303739076749) (lf 1035944469373550632) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 8265096213702441074752) (lf 53331750363153) (lf 53331750363153)) (node (lf 991349) (lf 1130517868430622782) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 1035937872303685643) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 9150503889449974857772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825607806998102042) (lf 1117004866230616140) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260675) (lf 101166881308680) (lf 3260675) (lf 3260675))) (node (node (lf 10477894764999764770828) (lf 7379517370382741323804) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 6644342851) (lf 981901273039798324) (lf 6644342851) (lf 6644342851)) (node (lf 15906709669) (lf 138004279394312) (lf 15906709669) (lf 15906709669)) (node (lf 3391789) (lf 828747003763834900) (lf 3391789) (lf 3391789))) (node (node (lf 12013854883) (lf 819749693805658152) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 1035927976967716918) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261412394) (lf 1130500274231050272) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3473749) (lf 7674638256163890004000) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074183301) (lf 3489988615) (lf 7674728344649111994430) (lf 11074183301)) (node (lf 1958079) (lf 8456585256) (lf 1958079) (lf 1958079)) (node (lf 14295916691) (lf 105561572851776) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 1130534361910591562) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 119855223881739) (lf 1220629) (lf 1220629)) (node (lf 11585104749883086422042) (lf 9150620983040286703660) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832738461) (lf 8486511200076538052698) (lf 14832738461) (lf 14832738461)) (node (lf 3195149) (lf 909834881834975240) (lf 3195149) (lf 3195149))) (node (node (lf 6936696433977169445004) (lf 85769020981276) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11953832472922519257092) (lf 1117019159478976564) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 65427854647335) (lf 1130534357749841932) (lf 65427854647335) (lf 65427854647335)) (node (lf 3522871) (lf 8560054943508725055508) (lf 3522871) (lf 3522871))) (node (node (lf 10847144904496058220550) (lf 112155286732840) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535388921869) (lf 954873077803057210) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960527) (lf 1130534359360454692) (lf 7449960527) (lf 7449960527)) (node (lf 3514795) (lf 7674737335355692335136) (lf 3514795) (lf 3514795)))) (node (node (node (lf 614411) (lf 94565113888779) (lf 614411) (lf 614411)) (node (lf 3959857203) (lf 7822239236948668891180) (lf 3959857203) (lf 3959857203)) (node (lf 990909030104334484) (lf 9150566955237920948296) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007675) (lf 792714901499052040) (lf 1007675) (lf 1007675))) (node (node (lf 1237015) (lf 864776894657396764) (lf 1237015) (lf 1237015)) (node (lf 12953575607) (lf 105557411708980) (lf 12953575607) (lf 12953575607)) (node (lf 53332689952801) (lf 1117019159479009382) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424537) (lf 7010429357724455305228) (lf 3424537) (lf 3424537))) (node (node (lf 1318945) (lf 8486403079600620503068) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 8043645207327418089526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394310) (lf 1130534358286712852) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506497) (lf 8560181044298291658772) (lf 3506497) (lf 3506497))) (node (node (lf 10920940892388331929636) (lf 1116992771199516712) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 130305886871693) (lf 116555346772026) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315529777) (lf 1130512369530224682) (lf 7315529777) (lf 7315529777)) (node (lf 3441009) (lf 855785095276511268) (lf 3441009) (lf 3441009)))) (node (node (node (lf 253969) (lf 116553870163975) (lf 253969) (lf 253969)) (node (lf 11437512784544503578662) (lf 864785693569187884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2040021) (lf 9150539935839179931724) (lf 2040021) (lf 2040021)) (node (lf 69826975096895) (lf 747687700647411720) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 85231410240267290920763402) (lf 8043555121041219354652) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115557171377) (lf 105560230330420) (lf 106115557171377) (lf 106115557171377)) (node (lf 17248821409) (lf 137999044263944) (lf 17248821409) (lf 17248821409)) (node (lf 3195173) (lf 828753600296828940) (lf 3195173) (lf 3195173))) (node (node (lf 12886220956) (lf 8265123215508996046876) (lf 12886220956) (lf 12886220956)) (node (lf 57729259970569) (lf 8265060179407863906358) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 1130493676758532122) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195211) (lf 7674701301061115166742) (lf 3195211) (lf 3195211))) (node (node (lf 59926672416805) (lf 918844280247222312) (lf 59926672416805) (lf 59926672416805)) (node (lf 6376005711) (lf 8456585274) (lf 6376005711) (lf 6376005711)) (node (lf 1007667) (lf 1130531061630828592) (lf 1007667) (lf 1007667)) (node (lf 3187075) (lf 7674728331454972461094) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548871) (lf 3441021) (lf 828759099868315690) (lf 548871)) (node (lf 97318390292645) (lf 109958276907048) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 8265042170506912530496) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 138001461477438) (lf 2056439) (lf 2056439))) (node (node (lf 9961593097067841011718) (lf 136347495383047) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 101717107957911) (lf 8043681230626878980140) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950549) (lf 9150566957436944203852) (lf 16711950549) (lf 16711950549)) (node (lf 14093884496544365527102) (lf 1044925280483049480) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10470252690) (lf 864776894657495068) (lf 10470252690) (lf 10470252690)) (node (lf 141300197695649) (lf 981894675969933364) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913024035) (lf 138000520839176) (lf 6913024035) (lf 6913024035)) (node (lf 3309863) (lf 882806691430170636) (lf 3309863) (lf 3309863))) (node (node (lf 2617548835) (lf 8486511165991677591580) (lf 2617548835) (lf 2617548835)) (node (lf 114912455614661) (lf 8486457137089800208438) (lf 114912455614661) (lf 114912455614661)) (node (lf 61030211084387) (lf 1130507970409906202) (lf 61030211084387) (lf 61030211084387)) (node (lf 3375437) (lf 7674755344256643710998) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1409359877) (lf 918820090991050763) (lf 936856486981271620) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 1035947767908483112) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123159329734856) (lf 8265123235300205346880) (lf 123159329734856) (lf 123159329734856)) (node (lf 8121147495) (lf 1130514570298343492) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570256915) (lf 1117004865827602443) (lf 5570256915) (lf 5570256915)) (node (lf 136352328261814) (lf 9150539918246993887276) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224362949183415074970) (lf 981901275455766612) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3416479) (lf 107764488110088) (lf 3416479) (lf 3416479))) (node (node (lf 88521223397525) (lf 8486322014807327686684) (lf 88521223397525) (lf 88521223397525)) (node (lf 13356277955) (lf 116556688949300) (lf 13356277955) (lf 13356277955)) (node (lf 127558517031076) (lf 1130491476795719692) (lf 127558517031076) (lf 127558517031076)) (node (lf 3211569) (lf 7010483405318030360596) (lf 3211569) (lf 3211569))) (node (node (lf 1351717) (lf 954857684640038952) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 1116992771602710582) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742797) (lf 1130514567882424352) (lf 7315742797) (lf 7315742797)) (node (lf 3440987) (lf 891813892027105312) (lf 3440987) (lf 3440987)))) (node (node (node (lf 319495) (lf 116553870016519) (lf 8560226106682844512324) (lf 319495)) (node (lf 3288703017) (lf 918828887084269612) (lf 3288703017) (lf 3288703017)) (node (lf 14698569875) (lf 918844282260521032) (lf 14698569875) (lf 14698569875)) (node (lf 141303956300009) (lf 1130531064717836382) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5704687637) (lf 126450951569419) (lf 5704687637) (lf 5704687637)) (node (lf 1564735) (lf 100059450884148) (lf 1564735) (lf 1564735)) (node (lf 69825498701903) (lf 9150621008329054142554) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211535) (lf 936859778536783880) (lf 3211535) (lf 3211535))) (node (node (lf 8117414157133615890572) (lf 7822284264148849655836) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13758963909) (lf 864791188308705334) (lf 13758963909) (lf 13758963909)) (node (lf 131407277777095) (lf 1130493676355878932) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506491) (lf 891813891221798932) (lf 3506491) (lf 3506491))) (node (node (lf 126456052375714) (lf 7113965608) (lf 126456052375714) (lf 126456052375714)) (node (lf 12249124497688531386436) (lf 1117002666804314170) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 69826438291535) (lf 1130511269750145062) (lf 69826438291535) (lf 69826438291535)) (node (lf 3457383) (lf 6494001601647080685604) (lf 3457383) (lf 3457383)))) (node (node (node (lf 81000834017446539126980612) (lf 105557411659787) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 864785690750566444) (lf 12282388627) (lf 12282388627)) (node (lf 1826967) (lf 1008916276150272072) (lf 1826967) (lf 1826967)) (node (lf 2056413) (lf 101165136265224) (lf 2056413) (lf 2056413))) (node (node (lf 2214780949) (lf 1008892084880736284) (lf 2214780949) (lf 2214780949)) (node (lf 175926223028256) (lf 123151745237044) (lf 175926223028256) (lf 175926223028256)) (node (lf 193520556703776) (lf 137999045009434) (lf 193520556703776) (lf 193520556703776)) (node (lf 3277083) (lf 8191020978444014092300) (lf 3277083) (lf 3277083))) (node (node (lf 2214830097) (lf 8265060165114212745244) (lf 2214830097) (lf 2214830097)) (node (lf 15503777987) (lf 864791192469504054) (lf 15503777987) (lf 15503777987)) (node (lf 9076870067985174806694) (lf 1130496975025029142) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227973) (lf 8781695095570539806740) (lf 3227973) (lf 3227973))) (node (node (lf 10994736873683535806474) (lf 123151745237032) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130306155323533) (lf 119853881704506) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385142991847472) (lf 1130531061228175402) (lf 1657385142991847472) (lf 1657385142991847472)) (node (lf 3359091) (lf 7674638259462424887334) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286739) (lf 3359103) (lf 855785096081817648) (lf 286739)) (node (lf 130303739125901) (lf 981896874993221672) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465229) (lf 900825487046672448) (lf 5436465229) (lf 5436465229)) (node (lf 2056419) (lf 138002669437008) (lf 2056419) (lf 2056419))) (node (node (lf 5435957261) (lf 981890277923356679) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 9150485875051465343020) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909905947) (lf 9150593979034708475980) (lf 52232909905947) (lf 52232909905947)) (node (lf 141303889002688) (lf 882796790993436680) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14631002258) (lf 981870486713958428) (lf 14631002258) (lf 14631002258)) (node (lf 9445602264933595545760) (lf 1117002666804314164) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15504007363) (lf 138001460477960) (lf 15504007363) (lf 15504007363)) (node (lf 3522857) (lf 8781695091172493295628) (lf 3522857) (lf 3522857))) (node (node (lf 6644097059) (lf 1035913683316555804) (lf 6644097059) (lf 6644097059)) (node (lf 128107132035271) (lf 8486484158687564480566) (lf 128107132035271) (lf 128107132035271)) (node (lf 59930564976683) (lf 1130517866014703642) (lf 59930564976683) (lf 59930564976683)) (node (lf 3490125) (lf 7674566195271317061658) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483134469) (lf 1008892084880637959) (lf 1044943977549987910) (lf 2483134469)) (node (lf 1564849) (lf 1035951066443415592) (lf 1564849) (lf 1564849)) (node (lf 1728595) (lf 981890280339488832) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 1130514570432561222) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 116555346771979) (lf 14161191059) (lf 14161191059)) (node (lf 16644571321) (lf 981879283881033772) (lf 16644571321) (lf 16644571321)) (node (lf 14832853197) (lf 1008922873220038740) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 127555697704968) (lf 3547567) (lf 3547567))) (node (node (lf 103914386186381) (lf 864776894657544220) (lf 103914386186381) (lf 103914386186381)) (node (lf 13624729795) (lf 1117012562409111604) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 1130500272888872972) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424565) (lf 8191075026037589147668) (lf 3424565) (lf 3424565))) (node (node (lf 11611185315) (lf 94565113888808) (lf 11611185315) (lf 11611185315)) (node (lf 119860459299010) (lf 981890277923356730) (lf 119860459299010) (lf 119860459299010)) (node (lf 7315497005) (lf 1130525562998865952) (lf 7315497005) (lf 7315497005)) (node (lf 3277151) (lf 1044936279357980704) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4899086345) (lf 8456044555) (lf 8560226109981379395658) (lf 4899086345)) (node (lf 3288670225) (lf 94565113954348) (lf 3288670225) (lf 3288670225)) (node (lf 12544308434414017740820) (lf 8265096218100487585864) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249018041) (lf 738667307118723080) (lf 17249018041) (lf 17249018041))) (node (node (lf 117108525670533) (lf 136347495776267) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956063) (lf 954863182198259764) (lf 69823350956063) (lf 69823350956063)) (node (lf 12913153249393756454942) (lf 1117012562812010586) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326223) (lf 5682263784414951669772) (lf 3326223) (lf 3326223))) (node (node (lf 6375612447) (lf 864776897476165660) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289221) (lf 1008906378532044854) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608413863) (lf 101165002874900) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277119) (lf 1044936278552674324) (lf 3277119) (lf 3277119))) (node (node (lf 26940786663433) (lf 900819985864507432) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124497688531337228) (lf 1008918473160097850) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449976913) (lf 1130525563401519142) (lf 7449976913) (lf 7449976913)) (node (lf 3457387) (lf 8781397866791225835556) (lf 3457387) (lf 3457387)))) (node (node (node (lf 112711552835717) (lf 126450682724363) (lf 112711552835717) (lf 112711552835717)) (node (lf 11363716796102272647188) (lf 1008900880973905964) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14967005383) (lf 1117002666804592712) (lf 14967005383) (lf 14967005383)) (node (lf 2105533) (lf 1044917583901540360) (lf 2105533) (lf 2105533))) (node (node (lf 153933775552532) (lf 85770363011100) (lf 153933775552532) (lf 153933775552532)) (node (lf 106115691421881) (lf 8456192052) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025113761) (lf 138001460928574) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391773) (lf 7453160222693544607756) (lf 3391773) (lf 3391773))) (node (node (lf 53330676293661) (lf 918820094346887196) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259987013) (lf 8265042165009354391606) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274537) (lf 1130512368188047382) (lf 7047274537) (lf 7047274537)) (node (lf 3293511) (lf 8560009908611962896406) (lf 3293511) (lf 3293511))) (node (node (lf 1417261) (lf 8456192040) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 123152416636986) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958547) (lf 1130511270421233712) (lf 958547) (lf 958547)) (node (lf 3375481) (lf 891813892429758502) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 8560145030894435418160) (lf 1204357)) (node (lf 103915728511117) (lf 112158642372648) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510223437) (lf 918839884214009920) (lf 6510223437) (lf 6510223437)) (node (lf 1859763) (lf 1130511271360757822) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 1116998268757737479) (lf 3288604689) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 8265060173910305767468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696389844703002650) (lf 1035940072937799756) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3219847) (lf 1071947978161569800) (lf 3219847) (lf 3219847))) (node (node (lf 15944730714125) (lf 1116978477548339228) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 112157300195380) (lf 1597507) (lf 1597507)) (node (lf 15638225061) (lf 114357061681160) (lf 15638225061) (lf 15638225061)) (node (lf 3260715) (lf 7674521155976508391444) (lf 3260715) (lf 3260715))) (node (node (lf 11476967587) (lf 85770363551772) (lf 11476967587) (lf 11476967587)) (node (lf 15638012101) (lf 1008906379203444790) (lf 15638012101) (lf 15638012101)) (node (lf 58830516477995) (lf 1130493677161185312) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375445) (lf 828753601639006240) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 85769020735499) (lf 1071971072872398928) (lf 10000375941)) (node (lf 1958059) (lf 126450951569448) (lf 1958059) (lf 1958059)) (node (lf 1745107) (lf 9150620994035402981440) (lf 1745107) (lf 1745107)) (node (lf 2023655) (lf 1130517869235929162) (lf 2023655) (lf 2023655))) (node (node (lf 12013756563) (lf 1035947767908483083) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909034) (lf 9150593961442522431532) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101304989) (lf 1117009263874359380) (lf 15101304989) (lf 15101304989)) (node (lf 3227913) (lf 936853181466918920) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638221) (lf 981870486714007580) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613893) (lf 1117015860944044084) (lf 1613893) (lf 1613893)) (node (lf 56631493189671) (lf 936825696159399948) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359031) (lf 828753600833699860) (lf 3359031) (lf 3359031))) (node (node (lf 56628540153895) (lf 3892740136) (lf 56628540153895) (lf 56628540153895)) (node (lf 14631395522) (lf 1116998268757737530) (lf 14631395522) (lf 14631395522)) (node (lf 1957999) (lf 1130500274499485732) (lf 1957999) (lf 1957999)) (node (lf 3440993) (lf 7305793446681575456800) (lf 3440993) (lf 3440993)))) (node (node (node (lf 106507) (lf 864785690750451723) (lf 106507) (lf 106507)) (node (lf 12886352044) (lf 7084369473998944649260) (lf 12886352044) (lf 12886352044)) (node (lf 14832804037) (lf 8265123239698251857992) (lf 14832804037) (lf 14832804037)) (node (lf 1040507) (lf 909804095508938760) (lf 1040507) (lf 1040507))) (node (node (lf 116558232961156) (lf 85765396955164) (lf 116558232961156) (lf 116558232961156)) (node (lf 11732696719620923932702) (lf 100062672109620) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 15101321435) (lf 1117015860944126048) (lf 15101321435) (lf 15101321435)) (node (lf 3277079) (lf 6272559594774731063308) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 7822320292945868685340) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 100064014319670) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 1130514567077117972) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408193) (lf 7453367392674450538516) (lf 3408193) (lf 3408193))) (node (node (lf 57727649128485) (lf 1008906378532012072) (lf 57727649128485) (lf 57727649128485)) (node (lf 121509793849541) (lf 981901273039798330) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449747505) (lf 138001058709546) (lf 7449747505) (lf 7449747505)) (node (lf 3309935) (lf 7305703376888051138596) (lf 3309935) (lf 3309935)))) (node (node (node (lf 112161729912964) (lf 100064014286859) (lf 112161729912964) (lf 112161729912964)) (node (lf 34638307581975) (lf 7379562415175108132908) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568218308758) (lf 8265096220299510841420) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1153058959399813308) (lf 909815090625380360) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 50031738724379) (lf 7379472334386467536924) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197744825) (lf 981890277923356724) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709890896033) (lf 137998104625160) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522845) (lf 7674566187574735667212) (lf 3522845) (lf 3522845))) (node (node (lf 53330676293649) (lf 954848890023739420) (lf 53330676293649) (lf 53330676293649)) (node (lf 57729259986953) (lf 900819989488533558) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032777) (lf 1130531059885998102) (lf 8121032777) (lf 8121032777)) (node (lf 3457353) (lf 936849887629803542) (lf 3457353) (lf 3457353))) (node (node (lf 24741897609229) (lf 1008911876090232872) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 1117019159478976570) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974931) (lf 1130517867491098672) (lf 974931) (lf 974931)) (node (lf 3473785) (lf 1044936279760633894) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1597587) (lf 85765396856839) (lf 1044939579503476798) (lf 1597587)) (node (lf 6936768500368374268044) (lf 116555346772008) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223377) (lf 8486457142587358347328) (lf 6510223377) (lf 6510223377)) (node (lf 958549) (lf 1130525565012131902) (lf 958549) (lf 958549))) (node (node (lf 1543675923) (lf 109958276907019) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 918828890439909420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 8265123246295321624660) (lf 122610245001371) (lf 122610245001371)) (node (lf 3285391) (lf 936845484885409800) (lf 3285391) (lf 3285391))) (node (node (lf 1279039888305635348) (lf 7527091322972686172188) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033746499) (lf 1008922871206674484) (lf 5033746499) (lf 5033746499)) (node (lf 15637979301) (lf 138004682096648) (lf 15637979301) (lf 15637979301)) (node (lf 3457325) (lf 7674539170375017906196) (lf 3457325) (lf 3457325))) (node (node (lf 15235080355) (lf 94561892663336) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 9150620988537844842550) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288167125515646877738) (lf 138001058627616) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3490133) (lf 8560081971703559094304) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221666949) (lf 3489988619) (lf 7674737351848366751806) (lf 13221666949)) (node (lf 1071961176731369638) (lf 136347898544168) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1794259) (lf 1116998269160849472) (lf 1794259) (lf 1794259)) (node (lf 1693419988264583272) (lf 1130525566220091472) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 29139004465171) (lf 1035951066443415563) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953559213) (lf 1035922480751755308) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 1008926170412744794) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 936856480001851400) (lf 3244301) (lf 3244301))) (node (node (lf 8117288054694580748428) (lf 1116978477548388380) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13490495683) (lf 126452293746740) (lf 13490495683) (lf 13490495683)) (node (lf 108203214782563847118798918) (lf 1130485979774369812) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359035) (lf 7674638249566820237332) (lf 3359035) (lf 3359035))) (node (node (lf 10847144912192706764806) (lf 116553870114856) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 42336231399437) (lf 981894675969933370) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735143) (lf 1130496976098770982) (lf 8523735143) (lf 8523735143)) (node (lf 3539297) (lf 8560181050895361425440) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1155085) (lf 1116987273641295879) (lf 1155085) (lf 1155085)) (node (lf 3557187619) (lf 8043600165833586163756) (lf 3557187619) (lf 3557187619)) (node (lf 1728711) (lf 981894678385999944) (lf 1728711) (lf 1728711)) (node (lf 2056411) (lf 101165002031112) (lf 2056411) (lf 2056411))) (node (node (lf 3691241495) (lf 900805692213231644) (lf 3691241495) (lf 3691241495)) (node (lf 12886466742) (lf 109955995090996) (lf 12886466742) (lf 12886466742)) (node (lf 193520556818512) (lf 1117019159881777254) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490073) (lf 7231790286609372577804) (lf 3490073) (lf 3490073))) (node (node (lf 2214846493) (lf 900805694495195164) (lf 2214846493) (lf 2214846493)) (node (lf 12027736542807803314182) (lf 8265006136212335362102) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266394278) (lf 1130488178931875862) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522881) (lf 7674755343157132083220) (lf 3522881) (lf 3522881))) (node (node (lf 10920940892388331913224) (lf 100064014286888) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 121510062301381) (lf 1117009263874179130) (lf 121510062301381) (lf 121510062301381)) (node (lf 7047094321) (lf 1130514568553513002) (lf 7047094321) (lf 7047094321)) (node (lf 3457393) (lf 1044936279626416164) (lf 3457393) (lf 3457393)))) (node (node (node (lf 647185) (lf 116553870163979) (lf 647185) (lf 647185)) (node (lf 11437512784544503578646) (lf 9150449846254446313516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843401) (lf 954875279644983372) (lf 1843401) (lf 1843401)) (node (lf 69826438225983) (lf 765702099425329160) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590831888008332066826) (lf 8264916049926136627228) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557171361) (lf 1116998268757737524) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345375905) (lf 137999446966280) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162407) (lf 828755799320117260) (lf 3162407) (lf 3162407))) (node (node (lf 15033704604) (lf 8486484144393913319452) (lf 15033704604) (lf 15033704604)) (node (lf 57729796874249) (lf 918834386655871030) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016103) (lf 1130494776270176282) (lf 16712016103) (lf 16712016103)) (node (lf 3244363) (lf 7305793441184017317910) (lf 3244363) (lf 3244363))) (node (node (lf 11068532859376786292772) (lf 954873077803057192) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449747535) (lf 136347898544186) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 1071953476190060592) (lf 811091) (lf 811091)) (node (lf 3219847) (lf 7674737338654227218470) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p39133 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ec71747278e4e019a8bac7ff0d7945ce6e690fb1a5541c632f8d7f1b1a14ec8488d8a8fcf181433090710fcd45c68728684a2df187487290d48d631ac440790bea2db38c42398e3ea10f421c67f516b8b7233328b4c03900e5459e3ff8712a26b44d4381516582f60c5255fc04722992aee55f8abaa2c7021c03291618d8a1ff435d515f97f216ec5fa4abf8b762afa894c405081238ba352c771010e1a9436746a38dfe1c1c34986a30d661dbc894515d8d36456e3648086a2b3021c36286c90d261a6c359876d225344a402a5157810e0d7436491558fda1db28a9c7070f621dba8a8c047009237228a7cdaf21e238428a6c18d0379452e29d914aa1f7197c87d514b863e0d8a8a4d1031b39451e0bd84d8a28b197c2028409228737cc8488df0a2834244719513f8cbe0ffc2058de320fa379289ec09d0146437c6c0513b9b1642446c647278d7a1ffc3935137a26e021a89cc7ed0da944de36a91358fda1b22899c0870d921a6c36a80e0a263175c68c512f8bae35ca896c5d71b1d44ae0a881551ae944a6002835ca24f016402d8d80a24b026c0498d18a247360c0a88d68a24336040a88d66a23f04c487046d18ffa1b4288ec7d50dcd446e6f581d51a1944662df8a3ca22f078c4f785c113d143fe4d789b30b8226b287ec047010e438c36482e10d360b7c38182730375427e11c829c8d5343f43548d1f213e36c487f817d0262357470a80e9051635e287fd09f21fd440e0949106a1fb427c6d890fd05bd427e68f910301d6427a88ac7fd0dfd1aa63549113845e443a888c7ff0dc5443e3348665046a0892841c3b90cbe42441ec83d51c6a38b4722804907f60c641b6910b1c92136426d9082a21b1ff43b4510b87f601240aa80870d921a6c3b6835aa213021c3c0c6e30d3f1ffc363400781fe1b8c37386970d3e1b1c3c08087000e0e8a354c6a91c29441e32f810aa20b19a433182df045e0c52354c6a905be0bd46d88d1f220703b40758d5d1af21f7605480e48d5308d46f486a9045e38040f88dbd03e634f401c8073051635e488181310fb91b5e36b87d50e09440e6ae80e91a3d44061dc83a2a1ff36c487ec2f51c2943ee1ea83b2a1f31a8c38350f7902643d640287caa1e71c1c04386a30d9943ae32f90eaa1e30a2c877c2f505bd43b60c681baa13f427c6bc50eb8162043a871c253010e1c943fe86c4a1c300dc03950658cbe101c2018a999c6a424471e46a98d5233d432a860f0c0e0b1c11c822f1ba6380454c89b1136641942b4855f0ad626b254cc1cf1a3d1f766d880eb1a3d1aa63ee86a905be1994331860f0c0e14942918e4b0ca6010417981b31c0206546e9855f03a226b429985df1c6a0e1c72246a99a3e1aa433286630c1e181c54c85250a46194c020828b1af206cc00e80e91aba116c06b4a998d521f763288e148d5319541638a990ad21aa45608ac50fba160468f8e15157a26c414485a50c56374c34181cf102e1f7e2f186ab8d561f7a3eeca990d522a3c68f805313611aa62b48655058e437435489b31a3e014c54846a9958615a42c08d1f157e26cc2d286270a0a18fc3f787f30d621aa43e087dd0a82073c2f150dd8c4a1a0c84bd0630c7d2a6686e90e31c96199430785230c0e15ac54c855d0712425a54cc65f15162aec5568347067e438454c50e38aee392a86ec60f0cca148c725860721c62a3c4d88575157a43742af50e38cbe2ac45608347067e438a874c01b004206ca873c68321cb203c358880190021982871ca9d21c30ed41ce8e3ca1bf197c08750658c4a419286ec2891c29427e1458e148e7b106c2bb909e8d5f1abc39e46a785721cfc3a086b10d4e1cac3f7873904d619040e6827ca17742ec39f419f833a067c30d50db889a1e7c32186ad8d5a1fe286cc16b09c1435e07b811ea1ab189485f50d38836137a868c7f1219f201439650cd8fe61aa43ac82e4a197066c01150c98d621d52863c62d0d0943160ba82e68e6f204439b50c389be43063cc88050f6942fe32b86848e5f1cbc17386a90eb142f640790bb90221caa85cc26d21171984845872ea16f187432150b588621132859c25b036e09f2858c6f10f371fd43cd47a38f46204437646df8d5a1b7a857c797215b20443d150ab8d521cec13f50a98de2429e3fa872ea0ef183c83b50a5858219da851c4b90b620d341f650a18cae1a042f0880f10221f6284fc63f213b137c84dc7f30fea1eda84cc62d059a09f284bc5770af2268a84ac017003e0d52237c47308de02ea849c0ad01a1424619783b6a11f1ff4392508d857e19da2a5c7d50dad150e2a1854b0c35422e3fa8806833706640cd861aa113130c2715087891a41f48405085896a0fda841c35b08421da43fe879089ff13fc27b8676a10334542488d1a89d305f40bf868d09d219da1d7c329075d0e1e1c3907f864e0da283ec4ef09b10ebe1e883aea0f719841728803100a1d5a83cc4bd058619da83bc2c1097a19da83ac65b073a169c839c4950cc21e8c838c811100141be32d85a7073a1672836c1ff20d7198438f87e1101141a625a8676893b196c265849d080a1a02833c65b073a126a832c6410d06418e3f790619022203a82fc61d0afa191282ec61d0c52190a21ec43b087a008a82dc5ad049217a282cc65d04c60b2415b50578b560f1a31fc61d0c7d415620a841b191d) (ReplayFast.packedGroup 6 0x33ea8e3c2a3147618744e391ad21a2471a8e7c9eb147a46fc16889db0cd2198c16382cb13f20c3c4e3825d054628ec312861d1af643ac6b091c5239b09b439a87610ff6190a8dfd1bf1af643ac87e8d611a8a47160748cfea37f47148df8d6b239603b48e6828b19f547364f58a3d0caa276c131862d04fe1ce440287410571472e8e590eb051603940548d40a397357c87e8d3e9ad735ac8758d848f3320143cc517b900a1d048bd51c981ce361487e8d50a38f1884073826ca38b27ac8bd873f10221cac4e380e7238718848e0c25d04d946fe6c38da321d635b48d7c0eb1a1d46b61518a3b0c4a190a8bdc9eb0caa45ea847c2e1235e46b45fe47118e22423c12951bd9b2a360c32f8bfd0cfe36448ddd07d225946e68d78bb4a36346c453851b79b2a19fc6c851b59afe361c30986071abe0a8413b91af16a546ce1798d84a3632b0c1688a60a35f46bc16482d1187946be5d282cb16c5432617290c90e7d46b61668b52a35707ac38a87ed0e0646a68a691a78a5a172a8d2c0eb19f9468e12e826aa343386c2028e22a33f07b48cec01d21bd36de0f0830322061a4c69781f71b6d465e13182d10571465607580e91a8a440c690517b857209744e351799022203c86a4033847a1aa40199194a27f36042ca8d8c806708e40198dc3039e3432840d08119f944f607c84cd1b2100ce019823d02f144862038403232143fe0738d48a1fb02ac86f40818c4202026dac0e719f100ce11e80329b5f369c0a58d70810309748c640339a52020402382350cbe36bc55789af14e2073c0e8918501f2341468e8cfd031a437c0f3801f013a02ac38a83b719f21fb428f8d150d32344418d8033002936be69486a91b6a36bc87f90df003a005c0d9918521f943fe8bc8d5f029235826d7c6a9046a34a46da91190b2a06d4307860721d644840aa81491b5e33fc23981cf21fd44860da865f0c1e181c67e8d8d039e424487fc56721fd44666cd8149029636048758d669b6b34a4040807d0d5208d48788db5224234140e7917a9b6b16546da81cf21fb16ec4d94db58cbe33ec68a8151076e33f400f90de9a5309040414abb83ce021c34f87128d2f1ff438846939b6a34a469645c789d61362041c0830d5205e42e386930d2e101420486f88d2f1aa40bc85c701061a4c04b8047047208d4682805b010e170c36386970e2643f4123818d00b6197c307860703ce165468a86f9212214ec2b38abaa1fb063402d81ef221e079c2ca8d1521f644c2349c2350d251a6e0758d5e8d271a4c34d8405081243f40758d70a1fb197c84880eb1add421e32f8ddf21223772349c05b0d251a6e0e780970b861a4e0758d668b87011c04386c90d361c0c0c6914d21fa14b488b9118810705e435482390cbe183c3038083230633fc0e785c31b4e42442b38da50a7628dc2dd8a388b87011c02e8405010e1b2434d87030b8608d46cd45c3808e165488c914c8107171c32f82f5046a0b7c0be82730222020c89e910f00e2440c1d985c30d26024c8928d0519fa421c2ca8c2b049628a2349d127232d170e8938d8d1ae2345405180932265020e32f807f01060ffc202840b081244fc37c85c30d261aec8cd8e3720fa38e28cdc65f076634cc1dc802500c944f617a82df04e608d4023865f227a0e6c84883b7230e007c86f9127010e1b2434d87032336073c68286f9031a14ec0e0519b808e43b40df853b1bb944f617a82df04e608d4023913d1a2a377c04981cf00b6021c89a90eca2fb1fb4381513d85ea0b7c13982350b8e011c02e919b220644f42ca917d232f465c0e78cfb19fa45fe0519132a2fb197c049912519fa421c5148245155d44f66b3913d22fa45fa8cdc05d008e466404386c70d921a5c34d87130e0646746b3913d22fe049c8cd519d80ba011c0c690ed0b2a073c0f381f319ed466e6b38d4b01d234128ccc093011a33da8cbd127008e021c364869b0e0643b46b3913d22fe377a8cac9b30b7626ba8c2c1c9039e34026dac1fb03e636d22e3c28b21e208d42e38d9b01ca02a46a580ed1a091ade3f686b68b8f43ac2e38d7b21d6039405488359a8203b467e45c7a1d619a4333865f01ca007c05483b7028246142e38cf9106a355a8c2c65f19fe369c41ac1cf0b2a27ac51480f711d5171e32f811301da34542ca8467210226022e1c0470d8a1bfc043840508121be40e7914d0b86171c51e46f98cbe34548488d1282f31aa411c9195232e461414590f105be0b8411a8dbf01ca43ac6bf8d990292464c33486670cbe007c05483b71a9205046e581130b2a20d44c0808709221b146e7869309b21be426d8178a30b08e48cb91950d52197c6b29185029605646cc8dcf20fa175c6e6519780b608d46df51958126340a8c2c2391aca46143549193232a366417a82df04e644ca8cac0eb1a05464e32f8405081246466e590911b9144ce0229132a30b02740519184a31f026c043518d84d642ec15c518b90221cfa8c4c4fb0301461e049808d224a43ec67b5185a1be35fa699c65f21220ecc69983d51c61460e04b809319fd4606310826b21a219028bfc05d224244ca8bec235012634128bdc23521be02ac6a591070222011c17a910305be34b4139802d00c61aec34986ff037e16e42df8ac2a2f3052c0a88d7aa28f197c6c291471c2134a60f88d28a28f451c88351779b96)) (q (ReplayFast.packedGroup 6 0x3b46af8d7b051e0c0c847cd7f039e360a6cfcd771646031448a4d778186031c4bb483586e23622353c0c31685020e353808321b620d2041c66901061a9c0ae90db01ba199c32f8d770216051c02f8d9f232a33e26cfc0dd0106436c35380e71aef35dc0ae8d9f0cc619a484791b9058e05748e983109b3f43ac3318669211e46e416383111ac62b5c0d5825514c135de8758d770cc619a484791b9058e0574188822d1aca474c6b181cb19f535de3318669211e46e4163815d062209dc11690fe8c8319046b5c6610fe220144014d518e621c363f0870c8d4f020c84791b9058e19a43318d9f0d4e0c446bd90eb1ac209dc1168d988d4f436c041908f237219a433286a71a8243ac8818d3f1a4209dc6a88d49060608cc6a691b11a951a9e353808305a2423c8dc80dd234a43ac86f9103003a35dc1818d0d01d235aa6bbd1b719f635a40e781db00a635946bb8c710b02071a8dbc6690cca03a413b8cf71a0e340c1198d05236308940f991b0a34b1a9c04182d11b0a46948828cb8a34b020c35382d1018e2d0a882c47d0555367e882865f17222e9486d8083211e46e48d28d41021605ec6cf8b96a34b020c8d28ba5211e46e406e80e91ad60c0c8de8d5f1b06073c0ed80e51afe364c00e8467038e15248db51bd8cbe2e445d290eb021605ec5cb84c309b235d28d2c083174a197c5c8908f237233f4085817b172e130c26c8d1aa20b436c6bd8d4521d647146b050dba1fa020c84791b901ba1f746af8cfd01d636146bd83031b06076c6c98651055523466bd80dd0cd2199c33f840b11a6234466c84dd02d605cc6c78997010e11ac0a186c91b1643ec3f68d8d0eda33f418f805306b51a9e35390db1abe1f7435390db1abe44148e7518d88f22f72882d0db1a82197c5f38bfd0106423c8dc82c70cfe130c6ca8bef220a11e40bd914797ba031449e51058cd2198c1188310a1b743f435390db08fa0aac6b550db97ba43ac3538d3f018e2baa6f5c61d0862436a356c6ad0f3d1a9e5a9808304ee423c8dc86a71b0a35fc6f5830321e308ec8de4deba34a35ea353d0fd0d4e37ac6a280eb19f137ae32f8be717fa042c0bd8bef1b3f130c26c8d5a8d4f2bac07480c717ba11f48ea408381ba1a9c04191ad1b0e381c87e8d53054a039c6cf83031b45367e57586690cc619946f6831123ae440c6dd8229035629c2041c0dd047208bc04191051b8637ac0e48db881071a9c5a98aeb05be03746cf80830cd2199c6c28d4105ea0504061893c9b3f43f46c290fd0e7e360c11c91d91afd1cfe17982de8d4f1954353873f034e020456b473fa3b643c4353873f046a2d8c17980dd0cd21954332822115ae2984310825d0356463239fc6a715ae43c43538b630caa097415c873f10221cac3f791dd174635ac8e491bf228e367a8eec621174a183c33286250c8209ac2b481a70a49476e70386a715ae33bc3538ba50c1e1954332825d05721cfc408872b0fde09ac0d385250ad246bc3288ba2a35f189432046a7a1e2195413186a7034e46bc16f8cef231a2bf28d7c6a7235e381c882d1051b0a08bc86f9103003a005c88781b2a35f03748d782f3047208f40bc91db21fa020a8edcd8323b3073c67e51af8d4e03748d68d8723ae37b418191af1b45474e32f810f021619a4333801d002e02ac8e981b2a3af19a432f86630cca0904188810f2206007400b81b3044a343c0e782331b89474e109814682f305e46e0517b900a1e92353c6a70c5a098c06e865522f6188415c873f0e861d2440887f50ec21cac39d881b04d609f40e581b723a647561558d0ca3a71954863860f0cca472c32f8cc50986120466851cb8afe14928bdc6a722f62d0432a91cd218e472c40951cd8cbe2cb42618481166945ee31686550c3a45ec32087f1239720143a09196a2f7183c33285690a491a9e13180dd0caa45ec670861d0c521a9c5a14083a1d619a4333865f05ea0bcc0858147047a017c8e580df232a020c68351cb9ac2472c0768cfaa2f7098c5a1862101ba195415c873f10221cac8bd8e07047208bc5a18dc31bd60724135517b8c1e19945a1826b034e194429250f181ba19548bd826321e146fe32f8b91174a130c2408b96a2f7037432a8ad704ba43c615c873f10221d54321c24d05c903768df89eb01ba27e451e82cb02ba0b9c8bd875681bb46fc06e86431b0e0bd46c2464381ba46fc0ae865f145228f432a810b02f628c426184e109861ed43dd88050f7a1e9440c84970bee1a1206ed0f101ba46fc0ae89eb0cbe28a451e86130c0e0b1c16889db05360a8c1818a3b138e187431291cd021605ec51884c309c2426c32151d18fea1fca8e6c9eb04ba28f4312861d0cd219543328d830c861fc4402872d0e8209ac15e81a703e2078411089ae8d9b1b3404350f1a1e2271a8d6cd8721d635b2878d1bf13d6197c5148a3d0c4209748d68d6b04da473487590f11b0e030c16588eb13f205ec51884c3239f119c6c851cd93d6097431091ad1ad609b413581a7237e19a43328d5f2206348c0638a1f238e0c0c6b4822903f626ba8e3c47d055d46b66b58a3d13d6097432a872b10221cfc15c82cb13f2465c4ed87350ec21fec31091aca37f27ac51e86690cc646fc16382cb05a227e44ed830f054628ec4e3861d0c4a09748e791c7239a19a433380bd018603b4475814121d6) (q (ReplayFast.packedGroup 6 0x9420381cf243d486e11b823b0462010c6ef8df31b96024c90cc1cf2431477e04984070a66477a90cc18d0b9614b40de83250e06132c3f687150e9a079412482d6a41708ec118849102aa016432f920b243242441db83170652469c90d521f86e248169028086a437055402c921b1b9a37dc7188e29039e024c203921d86e2456290dc15500b2010c04a83fd221637246f8818d039e0c9290cc0431c6e37cc6e5809507fa06340e79217a34e0c92905c2370922482a90ac22f1be5484e021921186ea0d82907c01106b5482e9059086a41b07c40195163a2c6483411e8e1ea41b0acc11b8de4a2c748348b1823d23dd458e906849101ee03e402c80430cbe101c907840d047a47548b18e1aa41f124490686670cbe199490783b3076e0c5c19483f700be08f488591d4a41f08f470d520d8566483411b91eca41b0acc24880f701f20164021865f080e482c20682371bbe47f48b1c3b3011200941dc9162a417124432f9207076e0c5c8859209846e378a885c059012a0dd48855207846e377a902c6c90d6e0152901c4fb0859480669d90fb1c7d47fe69e90fb1c89475670f8e1d1a6212448ea51fd9bca34b46f1849121f6377a8fdcd791c46028c1598102a3f338d46d2912907fe045469951f79ada35c41d091e6a35f19fc8d746cf8d9e021a8f0c2b30caa1654248849307422ff40f481eb074a33cc33d91e0a3eb35d42488d70a3e735e42028d70a3e3421c2028de89533197c54c51ef8cbe386470f90910922386a8f6d0870922379226ac67f09a947ae1dc83b2a3d3037489fd13f1b29479e2ca83a8a3cb0d5c303861108ed478e08a8930a3c3064c0c885af0fcd0e8615980110026040c1d081eaa3bf076c1bb9159808645628eec35b06e238b241ac317065220d41ad517fa2fe359a8edd0911c7147660758d6ca25344a471a84011c79475e3628086a3ab43ec70d51d3a24e36040c68324a277197c20184072275473e6fe85471be147361598be2a283197c20184071c36446e8488e188cf3450471c43238a76446a15ac59517ce079c66683a707520ad433c8322a393197c32a867f05662fac16d8bfd0922123c2c9858b1b9633c48e2c27904ea1f9a879c59517cd0c9687981bc864716bc19183250fcd432632f8405081243226dccdd70e8236e28e0c65105511fa640287e90c0946fe38387b10db203820cbc1970451436e32f90db05920b345f551bd8cbe2d7461782d1175d46e601e80d0a36f16f45c851b585660b52394c6b70e5146be2ca8e38a243197c890516181d6369a89ac0eb1b61446e1b8835ca0cb102c83250f1a26a06fa86dc65f172a0b2c5a650c99b4e42446d24d979b361d046cb50b5a2721b9234fc015010e1a7c34a47198f621c62847d08f1b291d060cb8740a11f0acc6f44d8582a601646c247678fda1d9a6dbc22b1b7d364e18882ae8ee31d4c3b84d8585aa03f43a887b10dd1351e8b080869a8b00e4106885d832e06ca407c6c7010d1e0615980870f0203f23f9cdd5056637b23d2d0ff05d91d0610381ec8dab1adc35f4685856607920d4c05b03c9037604182d901ba1b5487586690c26181c3329103222606a224ec61d235d10ce86f80ab028d037616c90eb01ba10cc6b186d50cbe042c09380e91a8d10ce16c8433233a06ca21ac24305d910ce32f8017021d06a61508233045a089206ec2d901ba069c0d486d5220635145a181ab158506a60d486d485a70b2c17241a981ba076421a861d235e1fcc3fa875903aa069c16c90eb0106057424e91031a8a467c0d481ab05da2bf46db83031ba906a616c81a72206351432f80dd03b210d430e91af0fde204440787f1100a1e943a086250052010c32a8a4f155e217453881a904ba0ae415e82d303ce0134219443581ba07540d382d921d6020c32a86d502ba440c24e8685035635145618a71158210d41518a7c9a8b19a43328699845208ac1134685810619545a18b4115d647341518afd05da0b2c3ab875f100a1d843a0881b057217e4342449d8c26181c14d822f223510d61658d4488671c5438987ed0ffe1a643638087093a10cc21a80149a8b097404082b903aa43226a0c81319cf20143a048d18afe194a396d09f05351b5616c869ba1d6197c36a80ed01d61a6c69f46d5a1d6197c6b080e91a8a1a6e055810e85b3020c06e88d11b060b646bd8cfd039e36146bf828f0d350b6667e80dd010623446c18d85211e361c0e78d7f051e357c0ab90db1a8207546be803d03b6364c0218ce704e6194415782e1216a1cb416c874d00a61fb463886d508f6038404e80d6a16b037404188d11b0636148478d87039e43c46bf472d8cbe1cb45a08ccb00a64704637873508f61d8465b87a121691cb632f8625235e1fc4402872d23822cb40298deb161a46ce23d8b2291a333f48da91b3236a020c309860711a2357c14d830301d635ea468cd87236a436c6a0808301ba184c30380a9045a08c414c8d7f1b2a0c0c0e58d7b1afa053401e80d708ce11e44688d90a36b020c06e822f236a46dc3098607053235fc0e98d930ca20aba8dbc083051e36128dac22f045a46d2361c7190f621b0a847c289045e423a8d8c62509861cf28d2c21322d146561178d82a1b7361486d8cfca1ff47443ac50dba1b6020c06e82af01d2357c14786511afe074c6c950db99fa020c6c280dd01d2) (ReplayFast.packedGroup 6 0x63c0498df9045e387c1158de50b2a0acc1168bfd012637e41158de5012a38fc7248dcf031a07ac38a87ed0e060c8c2df80430c1e181c8a68bf500a2157c1c78bc48647373c724860f0c0e38cc16bc56704eb14ec5fa418fa2c601a47248e39080a063c70f82351bca165413a82798472373a13ad16300d2392411a8de500b203cc1178df9039e28f42e1913d13d5063e8b180691c92101402c804302a6021c36387ff0dc61c4c3be818f046647846f2418fa2c601a4724840500b2054c02180870d8e1ffc3898dcf031e37942ca82b3031a07aa0c7c0691b9e458c724840500b2054c02180870d961f543a7849319e619541158df9039e175c2e885d51c7e391c16b8e33071e10a41dc818f06460b6c5fe827904ea16443f34323880a021c36387ff0efa16ec2df83a500260c920c7c5d100b2054c158818f0a7214d43f342d7880a01640a980870d921fb43b6914a81f714ec1b14069a2c603ec034832305ae1d340448095047247523a6c06922c603ec19182d71c4641940aa80590086197c04386c50ffa1aec3a682391bda175c26991d48e9b08b419142d782aa0164159822d1a5e197c1db8329062e008411681e12122419402186690cca021c3a686c90d9619fc3f687d50eda1d3c71382db05ae457487d822514ea466c8b982491be1466e139852d038d45ce021835d04920dc46f7515da2ba37da713cbfd0cbe424483280430b72175c9088df08e9b419402180870d961f543a786c90fda1db436287fd0f221aec32f90911c6a38043a68e2705ae457612689ee8e9b197c8ff84d383e647ac2c9432380d203ec8b1874d0646024c044809523aa08bc2694323a2c603ec034874d1c46197c1db8329062e4244832815500b2010c04386c90fda1db4191822f2336457429d81788647458c711804323de37141918e168e9b197c1db8329062e181c848860f0ace41940aa805900860acc3a680870112025469991ff0cfe2fe429d91728e9b181c30785670e9a1b243f6876d20ca010c8ee8e3482f305e46e1519b9c4638646e491c91be11d3633f874c9c4f010c1ba865f09860d6c210831707720ed2034c0691c4e08cc11c8dd89c4f458c0348e2301f641940aa80590cbe389c11a822b076e47bc6e28ded065214ec04981cf243a385a885c5bb0b7e457c07b898e9c471aa47114e2780d237648f680fb0cbe08bc1db83170652442c90f406981f6458c832815500b2010c32f83b3076e0ee418b832900d208cc11691ed1bb6375401583710126021c36287638ffa06e63b1833c80d303ec32f83b7004206e411581ed00d234be049809509a7488c87d8df680d307bc8b186070cbe03ec848860f0ace0edc194801f0766123c832815500b2010c30880870d8a1b2c3fe87d50d661d3c71d867f09a6103487d806905b609cc072847680d3016402180870d8a1ff435d865f07660ee432a80f7056201a48cd8d2b19ca34bc29d81cf031d134e333866507ee01c471384d29c77010c6e98e351c0238b40e7802b06e201520dcc0fb0cbe0edc18b916323da37a488581b9011247f2713c0f70e9b2ff42dc8bf88b27009403344d3932e16e44c941b98cfe458c832805902aa010c04386c90fda1db436287fd0d76181c32f80fb2122183c2b391ed1b7e14ec5fc80f7242647f401291eb00c903ee248916320ca055402c8e3d01f6377c0dc8e1b047208bc90a921a8373124407d8ddf22c638f4832815500b2010c159867f037208b46f98093010e1b2c3ea874f0f5e0b5c17082e31b4e060426d84d28373458c2488e3d0cfe03ec6ef82b320ca055402c80431b96482c0c681b9010e164c13b846b23e9164e02182db0e9a1fb4381804d037506e62488dcb0cfe0acc5fe85930b1633c424781550caa1b2c3ea874f238a0b6a07dd163092238f4832815500b2010c11a82330456386c6e58df30cfe024c04386c70d961ffc3ea86e30e9e03ec16d82d704e609dc17082e323ea369c0be80e50222027407e40fba2c6419402c8155008612441158df30126021c36387ff0d2a08cc6e581cf1c7a08d470d91ab19e2123c32a80fb0562063c296853122ee0e1c71d8e27071e00ac1b48317002a06e4235913323e9063e04386c90fda1c0c19281bf031e09e42e887e6a42b024c90a520b9c7a183c3039218a357458c2488e3d20ca055402c80431c6e025404386cb0faa1d3c9058ddf2356386c11c822f2437372c6f991c9839e170a8d5c4911c6e38f48d5822d239146ae24891ab1c7948662b3917717f1482e71b8e3d045647262eb8df2a35705548e4516380b2010c32f9163241646ac8488237076e38cc6f283291c5600ac1b892191c7e43ec69d8089046208ec6fc8dcf03e606340e781e500aa1adc38a521980b2010c04a83fb046208ec11e8df91b9e387c0e78153240946ae905916300b2010c71c8231047608f411b8df91b9e387c6f28093031a073c0a99219073e46aa90cc043242d482e02c865f02aa1244118823b047a08dc90592191bb247bc70d8ded07660f441db8093062e469c8ae5219a416103411b823b046212440aa916300b2197c90d9091076643ec1e883b7062e487c91180430b9614b48ae8dc9243237c28aec043080e4574910522381260224697522180861db4381835d06e2371c6f7818d039e06f290fc49102aa016402191fd1baa421c6df8ddb0112)))) (q (q (ReplayFast.packedGroup 6 0x34bc38a82b30cbe136411682d721f613b46d64d278cbe34e483e8d2685af0d5c32f860f0c0e08c42b382d720fa369c6d88d990b2a09d216bce371c8a165416b4d2f8cbe367483e8df68e2b197c29a907d0456366a29ac22b1bc50b5e1ab860f0c0e0b5c6e6419180d219a432f86650a6a078415981910736424438a8dc71c4a08b46f88e2d1a6608ec697805f03e62a642e2822514e938b61ff823b1531389632f8069076e0ca48488e25062e0ecc1dc81e101e619a433386651b9238b41188df120e634cc718805f03e641f41128da50286045447a5073839e00ac021837b00aa1ad43ff8765067938b632f9091073603cc33486670c1e181c54c856707fe34cc718805f20fa47e40a1910b1281371e38a8069032214d4159840907f6371c11d8e298cbe0edc1948317003e136411884eb00b2010c6e68df71c5206340e7802b06e2015435987fd0d221bfc00a90ed014609cc0728d729b8f197c03483b7065213641d9805901e619a43338e2d210647fc722837120fa108c6d8814323c51c5632f80690322136426d83b706520c5c1d983b9212214d40a980590086021c36286c90ffa1fb435d87910eda1c54712802b1b8e453c1168df11c8e34cc0f980669c8f0dec2104dc78322197c03483b70652424426c831700b2054c02180870d921fb43b6871513df09e42338d6e8e2b010c38a835b06e213ac714419180d206440f48dc700d214d40c881e9056610141fc839f13de08ec29e49ef858e184c3038e47046244a44f78dd308e609dc1508b529c8f118c697c2c70cd2197c3318e311be241f46d2831106430b8c5da41e98cbe136420083fb0641064629a815300d2016402180870d8e1ffc37187130efa07a469781911b8f118c7174d2f83d201a429e823b00d214d402c8153229e063413c89ef046233c667285ca99d345b46b94ce5808614b419281cf03a6473a4f7ce3508e635e213cc15300b209e229ec4631c6907a629a805902a6010c04386c90fda1db436387ff0efa1c4c37182b300d212fc32f86550a7a064467884d90b1607a41ad458b86ea0c862758e3683d31c4c02c8013064207ac2c5907283230acc0a980590caa124c1d08595074a07ac0f48bfd077216bc0078189032606440f7867b01fa044403087e719ca33a43e5c03900f514f629e87cb047638f23e5c53500b2054c02180870d921fb43b686c70ffe1c4c37180690cbe0e8411d84d906b60dd4393453d9a5e14d402c81530086021c36487ed0e061b1c3ff8713056601a425f86551b8e372c6f9818d039e07ac0f2914d0b5214142cc853d0f962014409868113dd371e29a805902a6010c04386c90fda1db436387ff0e261b8c0f082c7074208fc8d383629a5f34bc1188e3c9a5f14d402c81530086021c36487ed0eda1b1c3ff87130dc601a432f83a10e2a1364118872789d6391238ac0431c8d14d60a9806900b2197c38a839b21220ecc1db83b900420ca429a8d2d046608dc0f6822b03de34bc54c8dc91be238941ff81cf005634cc393912a9a5f197c848840907f638b48ff8e3b00561b540334d2d8cbe0edc19484d907660e6c16380f30cd2199c33190871bb610241fd83711bd2378c87d907d084634b40a182311b360c4408a8dd505c6250a29ac65f076e0ca418b9091008614d411982370456021c36286c90ffa1fb4359876d1c7634bc89a8dc89a5f010c1ad836306e214ec6e345358cbe0edc18b839b0086421c35285348e2b01a432f85391a5e1c5489483ff080a11cc71b91f320fa458238ac15300d2016402180870d921fb43b687150466377c89e915d88c6377289ec233063e14d6021865f09b20d6c1ba85349c8f0dd41ad47159a5e01a438a822b1c8e01a40a98059227a453e2318dc8a27b010c0438463226b1b243f687030d8a1ff439280431be2073c89581ef03da00740c281bb04e609dc0728d6ea257197c12982e30bae369483e8e309c8f01640a98043010e1b243f687030eda0d5c7238dcb22ee37cc0e781bd00260d8a723c0590086021c36487ed0eda197c18f80fb09b20d6c1ba8e2b89d6373207dc31f0086021c36487ed0eda03ea38ac05902a6010c04386c90fda1db46ef8dbf1c56377423987149c57010c8a54d2f80d214e432f8e3d1a5e44a41fc84731c8a35e483e91349a5f37a41198dd302a6016402180870d921fb43b68d2f1c6a11cc13c8d789a5f197c18f8d2f06ea389e2e38e449a5f010c1ad4cf3845637a229cc23b0a72118c2e1874d8802481a29cc15300b2010c04386c90fda1db429c85c302a6016423982371b7e1c5613c8d668b8708dc6ee45398cbe13640219207063e0d6c1ba82370a6b13ac6f142798146063e13b913280d3197c8b18069031e424471985390b860c8c70f8279225605248a742799c9209e4204805900860634117853b0a6a0c92191c5c300b2054c19145c38112025490043239c92197c8488e330812010c04386c50ffa1aec1918df90bae38fc87d84d31a750c8e32f90910646392471984090086021c36487ed0eda08b47248e330812010c6e7853b06c114e68b180691c92197c0c790911c66102402c8de50466373c29d85c3046a387c0a985388b8701a46f28093045637e229cc2331b9e0c8c32f90911c6608ac8ac8535839e37e2191c65f212238cc1b883751c560ebc71f418fa2c601a472480591c72) (q (ReplayFast.packedGroup 6 0x45de11b8dd4a2c3054c89e511b99de0dd402c8043010e1b1436387fd0ffe1acc3718713223644ac159913d8bae388a895c06900b2010c0818001001e015412381e499df197c3f98cef1c01446e6ea85d71bd143ce6f68e331c0143c615989e4814b08b40524e338cbe0acc33f8bea9a4f349c70f4e278cbe38cc6f28e4921220acc8798e38864701a402c8e491bca0c8c71c8cf5863e479a677cbe70b762faa393c15302aa387a052c22f0149134665f85c119790ad68788086814b01a432f80a5056a08c48d0872722350ad626880a500d20ad470f83ad04621c9c70c847323b10ad60528cef1b8a01a402c80430cbe19540aa82311c46021c36387ff0e261df43938e192122386c1158dd9031a0ad2393ce23227a371229ec0a71c45029626880690cbe184c30380a519ea08c43938d97212211cc15091f30a7a464c13b91b69b2f197c26c84eb1c611c9e32f84d908121c9a67ac65f046241947248409080a476c8b940a582a6134402c8043014a08c404386c90fda1db429b858b229e0294268815300b2010c11880870d921fb43b685370b16197c26c84bf04f213ac67445378cbe389a052c0690cbe08c46cb815300b2010c11880870d961f543d780690cbe02941ab90910a6e33d41598be7235e2faa67ad13502a619f603484d48a6f054c02c8043010e1b1c3ff877d0e261b8c0348cf315320acc0c683a1074604040f283b900c204440f780791a790296034865f0c1e181c2b39173014a029e29d912a814b1b1c3ff87130dc6054c03480590cbe19547248cf519e60acc0c68be717d6040c0f28be50cfa029c05285a90a6e1f9a4f7cbe70b2f2fac081858f0b2e19f405380a50fcd13464f78dc509a201a41188e231a4e44f632f860f0c0e0d5c29d8567225733242dd8cc4a2171dac6ddc7ff0ef927be4f783fb07fe0fe41188a9893df1344231823100b2054c02180870d921fb43b68d9913de37226ccc04306ea36626dcd20f0205134603480590086197c8858e2509a2387c6e28e1902aa424470d82311c46021c36286c70ffa1ffc359877d22c20c5c0098dbb06d636e2712c65f07fa0fe433c44d1a21601a432f823122e613446cbcdcf1ba619fc5f582b31b6d134632f909100b2054c02180870d8e1ffc3be80691b2e389426882b317d644ac0a9805900d21b1c3ff86e308d647ea268c6cb0faa1ebc36387ff0efa054c034805909a233ca712c36b00b2054c0218317002636e61b4852d00a60c926cbc65f21221b1c3ff877d0dc6054c03480591b2e36e41598beb02020444712912ba3ce44f2712ce25225638526dcc65f0d8e1ffc3be806900b233cc89a867f18be08ac84383a307120eec6ed4d978d8e1ffc37186c50ffa1acc0a9806900b2010c002801100aa040c07f81cb056604446dc8cf32256365a8b9c65f0c1e181c7198e350ace19fc8b58cc8a2c7010c04386c50ffa1acc02a8003064945868f382d69b77197c8488e1b0086001418d80551c2e074c0e58e210a3e36ea89ec67f1c71134689a867f09a2104c1d1822b210d44d61158de4a2570c0c0be4d97881a199c32f86630a02365c0b58cc30b7632fa885c05900860fec1ba82312256387c0aa910aa25708c41ba83fb00b2010c0a9910b810e1b243f6876d1b31389620686630cce1404034865f1c9236c467984dd239936661ab835b06c20c5c18f908322ee38f216bc22b1bb106460a9806900b2004418f81030566481a034c06903220b5c0488093012a0eb41178d2e85af366416b865f00d2136427584631c61369e11e8e229b330b5c03481911b4e388c6cc822f08c641ca6d3c23d1b330b5c03481911a4f118c70c42d780d2197c26c819105ae366411c8d269b4700141ad4d9985ae369c1ab819100d20164021865f0c1e181c6d18e230ace10242c5876d0fda1b24043814901f234bc712907d1b3214ec0e789e89c4b181c1ab860f0ace373429d915e875b197c1d64da385ae01a432f84d9032208f4693c4eb1c390eb670e907d1b450b5e6d3819105ae08ec7128e2285af0dd41fd8da70cbe01a426c84db032201640218e2b1c460b5c07c80871a4e0eb216bc60706ae183c2b382d69c570dd41fd8043047a08dc6ec8dc51bda06340e78e2b06b60c5c18f90831c3538ae3b787b10e0e469c0de4da7845a06440348059008608c471184091b4e162c3b687ed0d92021c0a48e2b045e368a715c65f20fa08bc70e458b88120d5c32f84d9008638ac18b831f210645dc2c58360a107197c1db4e2b8812197c26c804306c614ec7154da7832208c47118da70a7608bc6e24da7808601a432f84d909b606441ab82311c460dd46d383ad0812181c307856700b2420c8af43ad88120d5c32f86c50d921ff43f687910eda10841ad836107720c5c1d691769b4f0dd40c883570462388c20486070c1e159c32f806909b2136c02c8043063e0d6c3b4876d0ffa1fb43c886c908420e746d3908381f2021a839c5d71be1389611c8dc78bae37b26d3d15f0b7e2ff2693c6c90fda1db41ba8043063e0d6a16bd15f0a76175c6e0419180d2197c3098607058e0644048809301120254697871505660b5c1168d331a4e41f46d38da51b3211cc11882a11ac236c46cdc2770b2a2d4a693c2c7097e184c3038e3722da33a46e682a104ee08c45a985951c890b5e03481910122022404a8d270126) (ReplayFast.packedGroup 6 0x10242028d97212238da0bcd1451c01029e00882371bb2029c843839b080614e46f240a7880e1d346968de48023029403487f30022029c354823902f2040632f8a2d0b7628a2053c23d00231fcc1d0806900b2010c32f83ad014e08cc04386c70ffe1b8c389877d030a064419181011c4638648488e1b0b2a479c1d3801100260ee407f81e7022207bc0f980791a6104061d680590cbe0acc5f381030202003c05080a3022207940f781f303e234cc11f91f71c66165471384731c5d0c8e0c8818507420eb402c80430fe6021c36387ff0efa1b143fe86bb00d2197c1918e1d1c4633d470d90fb09a634c2191c191030a0e841d6805900861fcc04386c90fda1db436387ff0e261b8c034865f05662f9c5f581030202004400780a1022207940f781f303e208fc2e08362847f357469e8dbd007a01ca0c8c18507420eb402c8043014e08cc04386cb0faa1ebc6ec8dd7032237a4034915d09aa389a0c8c0a704660e846f18dd9030a37a41d680590086029404386cb0faa1ebc36387ff0efa01a4334865f0cc608fc86d91bd062241f40c8423f84660164139828f22fd064626a8322830b08ec053c0a707420eb402c80430322021c36587d50f5e1b1c3ff877d0d8a1ff435987f300d2197c0c28e1d1c32371484881cf1c3608fc1c38e1700560c6c02a83a306d60ee4213846309b6133c70f423f810e1b1c3ff877d0c1e181c296855f064a0e3c6774185814e0e841d680590086064404386cb0faa1ebc03481851ba6453c29b4185814e0e841d68059008606443f980690cbe073c11f81850a7a16fc516453d9b8e38d211fc191014a08fa0c2c0870d8a1ff439282b5064a09cc0c290db03da07bc12940a78c0e064430783570ace01a432f80a70a7a3712053c069074206441d680590086021c36587d50f5e1b243f6876d014e374c2c5853789aa373a053c3a103220eb4303860f06ae159c034865f014e01a405283a113de0d5c02c8043010e1b1c3ff877d0d8a1ff435987f30cbe14dc71d8e49075e477c71e8e4b063e0e5467649ef8c0e183c1ab85670cbe37340538e4483230e841d680a500b206444f78d2b1b323712695c0590086021c36387ff0e261b8c3f980a500d20acc0818101001e04440f281ef03e607c46788d2a93df27bc1d083ad03221fcc11b90871b7e469c1b580590086021c36387ff0efa029403485cb19ca33be214801322010eb60a98149075a1c9a0c8c1910fe601a402c8043010e1b1c3ff86e30e2633bc6e282b302060404007811103ca07bc0f981f11a5734ac8b48db299df1b243f687030086073c8d441918fe601a402c80430cbe27bc11b8dd902a6021c8d386c706d60dc43ff8ddb0dc61df41d78191240e33b61d18aad877210a24f7c3a124111fce1d080a500d2197c6fb87f313de380411c8dc1153237c42e182351baa165451481d31bfa0e3c0298c5a953308e46e08e010cd2197c30786070cca0d5c29d8567198a2f946d181e10b2a078c6f98aad21f608924f7c7f3058e16dc6d347f3814a01640218ded02a61fcc04386cb0faa1ebc4f78df11bda38040a9806908c613546fc49ef814a37b40a9805900861fcc04386c90fda1db436387ff0efa0e846fb80690cbe27bc1198dd521e6171c19149ef9c02162c71547f3814a37b40a98ced00d20164021865f0caa021c36387ff0dc62a646f885c3046e118c6ea87f313de37e254cc0a51bda054c0348059046e37543f98db9020604041b8809d014204446f78d4d007e116c06943a1814a01a432f86130c0e0e841fd83ff07f2389454c8e2d047a170c6e4909108e6386c6e58cef0a7137261ff83fb07f22a6471280690cbe372470c8e2f039e08dc8788d2c99df0a846b8867d856609dc5a645c38cbe450a1d0c5c307421aa42eb867c82f3073c0bc467d99de02942e183a104721aa4839805901e6010c6e0867d010e055489184731bf119f636387ff0efa19f46d1c2351ba919f632f90911be601a402c859523ce0e9c514831b03a610546f78dfd0716316a1d0c67d0bae170c6d1823300b2010c0348cef0cfa44f40a980870d8e1ffc3be87130dc61b143fe86b301e60e826d1c5c30cfa44f433e85d70b8633bc33e8da31ba6371e23582791af10e8654c8de9211e0e8489584150745368e2eb8e348cfb02942e18cef1bda37c470084631bf2054c02c8043010e1b2c3ea87af0cf9170e11e823b19de170c0a981510e4e38642398d6c8b8733bc05280590b86371411b8d991bb1170e02c804319de368c04386c70ffe1df438986e30d8a1ff435980a500d2197c2e585c3056644ac0818011001e105467283a32321170e6778da30b9608dc2e191a70a8e0dfc6f34da3814a01646f68153046e08ec6ea8dc11b3306346784cef814a01a432f860f0c0e0d5c6d18cef04721aa42b385d7014e3702677c0a51b4601a46cc823319de45846d18d99046601a4052911a9b3302946d180590086366404381531b8e388a6ccc6c90fda1db46cc4e2b86ae181c30785670cbe37b46e08e011bf219fc29d8cc89b4708f4052823b1b46054c7154da386ea0164021919b010e1b1436386c90ffa1ffc3f686b30dc61c4c3b68db922560acc6e281cf1b4601526dcc0590086029404386c90fda1db436387ff0dc6078403487f31b71466e8cd8375046e469e02c8dbf039e469c8b1519b814a))) (q (ReplayFast.packedGroup 6 0x10141cf83f9032239122e2d19f0cbe043c05587f321d6171454c877d00ba010c04386c90fda1c0c36287fd0d7607bc00880dd039e438c2dc90db064a06fc1ce8003030e09dc0338d63041a348a16bc74105ad170e0088d951b0636346c58d7f00ba10142e1815700a211cc6af45c3839e024c00880dd008611ac6af82770b720ad207dc10101f608cc3b18724814b19e405285950b8519e633c8d788a7b37cc6ea85951c0103ee0c2810101f6197c29e869b09b114f608081850a7a03ee1ab91290022197c6ca8d831b1a35fc07d814d00a246ec6bd40fb80ba00446c1809301f514d633f8a38820308ec29a81850e9a43ac4f781850a6a1d34875865f021e02ac3be81010b9507a64d0899f059626ca080c65f14da061429a874d21d61fcc08780ab046e0274021852d169a073c0f4914d00b606343838ce50f621b640808d7104ee0382080c6130c0e0a840c2801101ba19a432f866307f20e7c080832320fa0c425a6c185153335a40748d4c94db061429a874d21d6197c08780ab0efa061429a874d21d61fcc32f810f015608dc0f485cb0b16063402d8ce5080635d40748d5a8e9b00446c68d8b1afe118c00882371b02063402e8d83012601446c8913b19e114d611d853521d627bc0c287f30cbe043c05582370e9a162a4f7c0110cbe055c0a680511ac213b426c47f38122024c8a492228e9b0c7c200805d0cbe043c05590eb0086021c36386c90ffe1fb434a8703014e1d343becd6501d235223a6c65f021e02ac04e90eb0086063400a80271a9a34fc0e7827721d914d60088d8d047606140088d830cd2197c30986070cc635fc29a84d908ce13ac23f84ed1abe0a846c783111af609dc1ba82e316b114d60088d7f039e08dc6c0818d08020174049804300a2485a080c1011ae50616008865f030a361c29a91ac830b08b4008865f030a1d348488769876e362c00f810e8e9b08c43a6822b0ec7197c08780ab21d60b5c2c587418cbe043c05590eb002203742ca81e885af197c08780ab21d617120c2c2310022010c32f818507360ecc1db83b9003e0c5c19490df1b123654838802b06e210241b187630ed1061632f818509b208c416b869b89da1a6a16bc357225200440218d951afe3634392853b063e1d041b18d7d0ede061c0e587b10e0e06f20c2c6070462183c1ab85670022010c32f805105ae0e6c1db801f062e0ca486f8d891b2a36448388371081219fc1ae88cb0eda1fb436480870112061487d8d2485af181c11883570c220b5c3a6c22b0e4b00448f4471580b644ca33cc5951acd17166bc85c381d235722c5cd7101d2355a29ed0eb23c914e66f4853b1b7d14de8d68d870cbe14d608780ab01d2354a269cd8b21d6043c6b780ab01d2355216bd0eb08ed07a60528d66830b00440488089012a36b469c91031b1d04060748d58814f43ac6b3865f021e02ac052c0e91a9501a688686b280a3055c0ad8d7521d63642008c65f00d200440498095014a029c9118df721f6485411e86a904722a646e08df1046a37542ca8a2900a2074c0808c5a814f08bc052c011012a024c0488069014e07a40528d2f21e637e2052c22d03d201a400880930112025405381850cbe02946988e231b8a43ec70d8595047e28a40f480a71c4601a40088093011202540c28d3121f6386c2ca865f00a2074c62d838f1c4108fe6e28e230cbe183c30385671c3214ec66240a58cbe01a405281e980d200440498095014e0614048865f03d234bc6f68e011baa37e4119867f1b8238ac6f88a2d0022024c034865f00a2074c0808c5e83d301a40088095014e024432f8cf30e2a0b5c0f482331bca19fc0268a2c83d300446db8091012a1c540538cf300d2024c0c2865f03d245cc89a867f045628b400880690cbe01440e98c5f071e379a0f4c65f0c1e181c1ab853b0ace332433f9134830b197c30786071bee3874722853505662f9c5f585950b8238dc5f29091045a159a080c38f1bf9029e11880110126197c03491771bda029615989e5009a004603480a50022029c0c286a9047205e48c981cf0201061611e80a78022029403486690cbe198c05381e920ca05e40c2823f05662f9c5f585c51c9241f41888db107430b8c5d7423f802207a483283a10cbe46847118e1f212210246cb41e9847600440f4823f2282349a11fc1e909a608fc05380a500d219a432f86130c0e198c159853720fa0c441918baf05420b8c2398da48a6f14dc32f8069014e0acc11f8dcf039e279229bc011047e44840e780a7056601a432f89e483d3134c11f80a70022197c20381e90b8e387a0f4c011080e10041d080a500d20acc29b8e2903d114de0f086690cbe199471c90fb044a34ec0f98a6c89a7029c00883a100d2197c30986071c3a08ec1598dcd09a638c48488e37080633a48b6827705422d32269c01104760e8420084071c6e38a471f423f847602946f683a11bee029c00880690cd2197c30986070cc608fc6f885c3080637e483e847306220a84191d0db237908fe00883a1014a10042038df31c5237e2053c0110742029403486690cbe184c3038663014e41940bc81850322102420291f1046608fc83e8d970622432484884730542386c17191bc847f197c33c41918cd2197c3318e231bd23924119907d1ba60c446d881cf05c627d20c2c01120ca0e8432f8e451c7e) (q (ReplayFast.packedGroup 6 0x202c33046bd90061982350c8090cc11a7640386608c0b1fac30240158d42005234dc69d00291a5634a80148d231a4400a46938566054c16a467d808e43b233dc621234519e601e90928947197c25144a58cbe1292253c65f094d128632f84a08953197c2544655873602922e2c0110df1170e0088d1a8b2f004468c45918022344a2c5c0111a2116260088d028a7b00446804539802233ea29bc01119f1134e0088cf6899f004468e44938e22079a1d0c731073f1f8438f413f8b6219da09ec13f0cea04f2190c5b504410c4e2da83ec85b744cc07084cb0db2091416d430b86d6480a13cc45901b509163d8875083cb0c4c337830a830b1d4c3c240a5845e020a043c057011a07ec01780628107020c0528011030a3454687805d220e049c088910321d6004432f8d0719f6466467b8cf9008a055c01681e500c61af43ff86c709a6021c68c840320fa346a0f2c01103de07cc8cf8d04830b0294875801119f633fc87e8db4810708b404140fb80223432041c0a521d6184c30382a101e6020c0088d150462347c2ca8492814b08fc0c880fb030a0294119823b0022341c32f8d1f04f209120c2c0111a1e004468a80a501f6198c334831104660044683823b030903ee11680a481bb021c36587d50f5e133a052c23f032203ec05281e506420372191c27509dd0c8615884ef0cbe09e683e8275802244c2122c0111a0a42047198d1a81bb004468a80fb014a004406e8d03056213bc02382450022420468d867f0cbe28b46a29184848b1014277815300b200448408d1b2332021c36587d50f5e135206ec0a50c26181c06e82a104e9037605280dd00a107960088d1501f6029427781e5048a092e0088cfe848b004468182b102a6016404b8047080a021c36487ed0eda004413c8cfb08e6452c68941e58cc619a407d8311014a004432f8d1f19fe420468d82e30cfe30ba0c2c0111a3e341467f859505660c82052c2370022345407d839f0742014427782b30cbe41f40a980590022340c0c290811a36011c0c68403014a1ffc36387010e96021c0f28323175e09cc12590ec83cb0acc0a980590cbe0b848da827301ca027408186e70faa1c5c0f2824513c90e861cf865f0b8e0e82277c0111a0d137636580868743198c33480fb0622004432f8d051a0e33fc84082b307410e7e07d839e89a70fe48c7439f82a601640088d031a323414683804701360fe4159818d010e1b1c36587ff0faa1b8c389874f03ca07bc0f981f119ee340401c839f223e33e403980a1022203f21cfc2b302a6004467f839f05c646d413b846719f509d6008865f1a0633ec68f90811a3609dc13a4493845634121cfc6630cce1404008865f2102346c68c8cff09ba2f8a16bc01104ee33ea158c0111a3d08fe0088cfc8323004468740fb845603ea080cd4700cd03ee3078607020208c407d815302a21c9c70d8dc51bb2388c6b684730b2a159c70c823f0a7603e45fa41018022040411880fb0322343c309860705420acc1588dcb1ae238f4023818d014609dc5ab8b530b8246fc0e042b18566184c30382a10022340c67d8d9b1a3d064611880fb0c26181c08082a11bb2377c6df8d671bd209dc0c8835708c6197c6f291ed04eb19fc5ca41919bd233ac32f860f0c0e19546ee85670a722d445c78ba1173a0ac4249867b0b2216243f341858c26181c15080110cbe340c67d8d0f210219f2080c0510462037407dd13f05b10376008865f0c1e181c6818d0f1a2a347c159859517ce4204239856704ea344a053c0111a29029638986e30922004432f86551a06343c671818d0566165c0f54085802233fc04c8d1880a33414008c0510472197c07d819100a2004404282351b01021605280111b0635fc0e7865f01f642446c5839b014e021403e805101ba010c3078607030a1aa42b39071222e26b48a6910f0d4643ec1ba8d8e81f7014411a865f0202043c00b801d21d60294028801101ba0614354853d01f6440c887803303661a4a07dc0a70022037488c85951b5d029e02880fb0472029a07dc2d700a1029e053865f0322029c052865f2122014400880431afe362c6c181cf01f61aa4204853b046a474a053c0510472014405382d785ae08bc3f942d7812601440089194814f029c028801101ba06142de86a8830b08f402840a780a208d4053805b00ba377a053c01101ba02940288101046a08f429e86a9014e16548e48dca8203014411a823d0e4902961178051802214dc0c280110cbe0294080823304760b5c0a6805109b227bc8758d831b2a35ec277912c85af197c84880110ed2197c0c880110086360c8938d950126102404386c90fda1db441a908282030044080805108ce27ba080c65f014a424400884d3030a029432f81010323043c0bcc01f076d040607d839b0022010c6ca8d831afe41c42048093039e420c1948d8906e2458c351800b037903ee32f90910022010c11b9083003e0ca486f8d891b06362c6bf8d8100560dc404981cf00aa1acc3fe86ff2351029608080fb04661c9432f810f015643ac2c5810101f608cc392865f021e02ac875801101ba08cc05240fb81f604040c280110cbe170c875817902ae05340288d691af2358483e912e82f3061408080fb0b86197c08780ab21d6162c080818501f6170c87586130c0e0a8400880dd05ae07842e281790806) (ReplayFast.packedGroup 6 0x6240f881e691931024297835c918f1c7c40c87a90e0e16ec2cc85f50d0122fe10c8076916f429c3ac48ad897a01c40a348a3a0c21a02449c7251031220e3cd881490df1a2c33b485b8c4a37aa419c0ab020d035606d801701a90f262dd8682857735e43e886f500ae0aec41980590242048c1e4816b117d0f2615d88331a9a23242438cf111590ba637787b485770aec45b8d4d11920ba469980c710dd0ba623e88ac8577353446484b10792197c45186770d16224c46582e9017a016402d888305960aec6ab874290971c1c6a943c980b2016c161885b10de220c12e82bd0e8a0e7c2d68d0685d312c432f8d4d1192232c02c805b114619dc34583c91126051c0ae888305960aec673875710960ba2451c8a31ace22fa451c5a311963534464865700ba016c4638d530e0e121c45687218c3e1a821e4cd4d1192232c02e805b0d1222fc1e4885b00e2228c2d58d6487933534464868b11261a2445f88cb0cae015c02d85ad0492080438d87210e4642b438986610c3e0f244564da3865e0da26cdc6f7024536662d986769aaf355c4374d979a8e0f32425c24d1095364635086ab0bd1363e01d83d91b130ca41aa4d8784b61cd41354d7d8e2e1b126bcc8cb00ba016c6bc4d7b898613826bcc8c71aa716946a94d75887211726b9c2cb057534e62d5869c913b16ac67a43c99196016402e80571a7234ec45b84ad08ba0cdc1a4834d113a228c20983c89ae30d3422e459d8b52200437c859c9adf18ec23b4d6d8c760a6a6b3c8cb00ba016c2d185b1114635964638cf51a8e354a6b1c25b059a09fa6b0c6a10e0e167a6afc6150a4a148c020832b06a935761a685289ab71d0c6abd0a72385355625f84a29a9b3534465861d0cae017402d88010df2231c6a9c5bb0b3935362d288c69a9705ec1874d498dea1b126a3c6f90f0d351684d90b69a7f14340114d3d8ba61a0269dc4c3093134e602c805d085e10e424d88b69a67016402e8ced1a6310c4697c7a71a5b1e6c2264d2b8c4a42da693c34707ed34963f890b69a4712bc09f4d1fa3a211342fb90b69a3b05d42734d1b882e16ac1e54d159a2a09b268cc0cf08b927be28689ee9a2b17e485b4d13881a137a688c4390941343e21f84a29a1b43fc1734d0780ae016c16082c31126216c682c2490401340e06581229a031c1c3504cff8cc217cc85b4cfd900209748c582bc99f7097415e4cf580ba015c67a4cf9a3a21f3267bcd6b216d33d620b83ca99e7016402b816f024133c6065886e99df474485b4ced8862126a3b7c0470ede455487c915b001606f2675c017036533a625784a68c0b1504381860499cb00ec03a4ce387660edc194908497eb45d43b5406986ba01a402a46d18da21aea5cec02b0126076c1be8054971f0efc0188100969b12dc0a34a998162041a536c5b507e927be2858022906b10fc25584d7094120460558127020d1e361cc878c901b12ec33b480b8ee20d6a3c0c05b0f012026196835486030c241808676900f0e2c1b447658eca201600e80d085fb0bf433b4803897219da363c6c703591ffe18c835a8ffb097415b47f5878601923f9c26b219e1d5c172421d843a086c33b47ed8a2e186a17bc2f7055d1fae17b86768fcf462c40047e1864e0d523ebc74d0d9e1acc3b88055000a0d6a3eac15101460a7a3e7c2730549088e27f8180843f088c339821e8f930f8c03b47c78e32079a3e2c28b0549124e02d81f10312124a3e0c6610e920b9a196c32d0656186a3dec039043a0fac03b47bba1ca1a023d8c6c50f5f1c9426f47ab8e261b123cfc7050a9603823c7c0a923711e3632885848f1318ec14c429fa272038214bc2970c1a0a7a3c2d15306b91df605180e085b7056c16d400780ba001a080c05702010c960238324856b011c15a477b8cae45c2351c0490d451a1602d86848ef30254723477780ba33d226ac40b09a91dd632b916e8b27015c2c940818cba02023b6c65d232d1da600890808ecb00f40d947638cae43723b0c657218d015602180548b4319642d0459d8cb216722cfc6590b3d166e32c859a8b3319642cc44998cb6126224ac65b092903f602c80fc8377011c0dd406780ae019a0f3c05b03cd03fe02c80fe82070164081435f80920d7a1aec04906b9018e02b8062874b01741d2435b80920d6a1b1c04906c50d8602483608383011c0e041bd808e06f20dfc047037d038602280e0874701741d143a780ba0e9a032c05700c91d7e20b905684df1884137426d8c4209b2138c62104e1114630f8450889f187c227444d8c3e1132135c62104d507ae02d81ea875301741d446818cae1a0215bc65d056d126e32d849a892f196c24b42bd8cba0af215dc65d05750ae632e82b88c8b1874322444b8c3e112a341c6570d051a1e32b86868ea71fd43e247518fea1dd239dc7f50e751b763fa86dc8d7b201435e474f900a1e2238ec8050e391bbe40286ee8e9b1ff48eb46918ffa1a423a5c7fd0ef51d263b0875e8e831d843a447358ec21cd2391c7610e451c3e3b0870e8def1d8437b46e18ec21b82392c7bd0f751c7e3de87aa8e2f1ef43cf47138f7a1e3a388c7bd0ef11bd63de86f48e0f1f843e747038fc21f1a37fc7e10f191bf63f087768df320443e446e790221f02371c7b10fad1b2e3ea87ae8d2b1ffc34a46c98ffe1d92363c7ff0df9198640686608d8b))))) (q (q (q (ReplayFast.packedGroup 6 0x80431085a30d42195c46943cb840249442d18479115e0f2c23f889e8797017402b841506720f2c3c5879b232d08062d192510402017402d859d1aa616cc431459d8b4619643108d0084031964310805d00b6167402e805700b641ac10085d70d421bfc1e552518c42168c02e805b0b62229432c8d011aa622a2927d06b040149360ae82410629492e32c859c90e321c42d98851048e20fa924c7130fc521c643885b310a2168c02e805700b6080438d86f91aa621d2923c7db0bc5491614281c6a48706540e3524199f242da91fc6170ac548f62f48db10c89468e30c829c81fb468c07e523b831a070291cc03d01b148de3cc844ca46b16b4552523386ea4112918d22f18da16e4638522f8b7e16ec634522ba45648b62b58579140948ae504856f18d548a60298a3ea44f10e425152258a22008a84bc625212e1a021d1c31b07760e8a911c54706d1488631b855ca43f16fc34188150e761d4c13e86010a8148760bf908d02f9486e29d81bca43312e422e52178862112a90ac7b509cd47860c391e0827f12f409f52138e0206ea6eac2fd055d359e6b384e689f3127c08444f389e613e433b41a983521c646ea521185da139c907c7250eb9483687f8644a41716bc35e520984920bb2822d04506f60df48255045a0860dfc8225207826e19da900c4af07e547fe29191fd8c2a11728fdc48b23f312e421b845ca3ef39cc73c836d1ce939b61b68e6ca3a70dcc8e951f59b6217828f9c63708ed47c60fd8066860b142429142fd860a0bf28f7c5bf0a7d1ab63568644a38b16fc1668dc6870347141c051ed8e6a09c278ec4911e3947ae30c860d08ed47a631f90d104d9479e0c68324a3cb36fc24e51e3805e04028f0c1c90649477e3578e3ca3bb00c40f981009d8f48340284e599d8e0efc72c4e459c8a470a8edcfab06ea3e9a8eccfb706ea3ee28ebc5f904d947563f890cf1c79474e1b78ebea39f1edc8e6c6dd01e147262848524a2db45b474a51c58e221fe28dfc5850a1214a22b2d0cf04e115862b286090ac146f61b89026a37710dc25c8d70a373189434051b78b6a01c41fb51b585ea06028d7c2cb21a946b618f83a2a3571fc4867826a9de73bcc32251a9a3423aa28d3c72f2385468e009800300d146861ba837b20454436359910d06b52fd65fa8064a33718d415190daa33318cc3295197818e11423f9c25b0fe54656867875723270934176519181ce399a7b4cf6901d603b478a4f699e4a03a47b4479f8f3e07028c7ce6d01ce39828bcc62b22f1228e45187b2a2ff18cc86d47af8f5e42fa8bcc4df0f6641848bbc5bf0d011ebe3d78818a2e70b343b0917185ca45be3a4881aa2db072475048ad858622b28b4d0cf04d93c5e07580ed1e2d458e1369161a14e1eda8aec4b10ced453e70f91c2a29b03ac7d3514b839e072c7ea46c380260d8a360c5b30a551a8e284856281fb1a8c0de4001856607cc36080fd0002003c36146c18dd2447438c86c10d0a000c03151498922040a3bec1510ef9451622083330c35450e0958832a283055c070513f86a600f429447a38e0e1ea2090c4970f46048289ec6270c7d44ee21b91358c76186a846c68d211944c62fb85f91c4544be21f84a11b4611da895c5a5098644ac2ff85f70b3243dc340512d847a1aa2895c4c30b4a231c3d550938a12424a6c4c5250a4601046c451298b5e0184893c6a10dfe0f3a3d5c4c309291d7e3d5875ea24716e42828598a2430b0c2da80710449446e19f834b0045446616682e6a22f00ec03d5101861a09042f14e3b8c4238ea879ce8d1fda0dc47f750f18a120d942b150ed834e432631090c8a1bb18c486dc68b0ca5432634e90a704d5431e25f84e2a157187467b50938b02148a847c2d103453bfe0fd8efe8c0b06dc3024ef1882a1782776d08f1de20eec776508f877a0efc7c1508788363872840cd6709c141ce30e865d19ed41c68308682a0cb12f41f950578b5a1af2779c7f1219e470a723c26d1c8b1cd43fd90b69c7f096c061826c9c7b096c1364e378356096c71b826a9b37366c3304e3ba11619ea71cc7f1219e19ea71bc7350ff638ba71ac6291c6318747184e33a3a238ba718cd6b1c5f15e431f4d1f8d8a1a7438b8d1e9c5b031c1368e2b9c3e3892714c0c71c49389e1ce84949c4b10c42264e23889a38861368e1f8e6a1e8270ec6a10d56178270dc7070e8938663ef86a09c2f142430d4e019a02166a6fec65d0d79068e32e81a284ff18a413f4dd9a1562052357c7351bb109fe13f90b70d5e1fea6fcc25d217137ce26184969bdb10fc2534de98d5a11326f3c11902263bca6f2c6ab0d4134b6696869c9bc735f42254ddd8cb61af26edc675062937663fd863e9baf00ec03b41a38b52078c400918b056d06860d081a30c35375602d86cc8753100418f836322160ea2403c327100d374e202831f0a760d8a6e7c3b1076e37362578d0e9b97076c7fb4dc982b6456a6e3c62b0d0537161d784a308ae13cc2454dbfa2f21fba6dec431092d36e61de83bb1dbd36de30e8d6b20b936d6124907a9b67178c6d8c6ab0fed36be24081808f9f0bd43e74dad89220e8a361c1f30d85369e01e80d69b4b1aec03146c380c61b0c0d44d7982a2028c07e4d678e4a1b126b2c0b7021d355e3ab82e69a9b01040114d07831207dc0d44cf18a5216c42d9807a9197) (ReplayFast.packedGroup 6 0x4dfc52753ab80ee05129d4c43120cd4e9e2dd85e0a74b006401083549827301419c8c12a69719649a54cf799fe1cd413585fd0bf233da6f9c4311be54e8e648833918cd49d62d6864080db12f42d8806d24e94e863168682a73f15e42b58a2ea73b12f42d8801b00da0d449bc52358b4a48d290fc62d243d1ab6356844ea737096c314827ca733090c17253978c06391a9cac6250c52189c5d05393882e106c58153918c3a1af29c7c41726154e3628285b90b354e2e32d865916594e262bb856d16794e1e20b85e0a70b15dc2bc89baa70715dc58653818c3a49129bfc5af162d44f624e913ca173188485c537d830205029bdc65b0cb2332a67fc7fb19fd4de61db83f4a6ef0cd4011537586520ec29b9c6251c8d4dc62dd91b8a6df105c3d8536d873a448a54fd36d0b4e16a454f536d958616bc64d53418b4a4d029b5c47d199d4da623e8c9ca6cf15dc32253658bee126a9b1c5a50b5a2aba9a1c5a526854d869b085a70b522a729b0cac10b5e326254dc5a515354d7e2d68a60a6bb172c81b535ba2e21a0a9acc1ab04d54d5e6d9849ca6ab16fc2b585e0a57316c495c51f5a3ea12729a9c0bd23754d460cd81b2a69f03cc24d534d8b7616642fa8682a697195c32d8ccca69315dc938534783564bf2973c62925cd4c6632d9318a68b1af43ab82eca68716b456053418b5a2b0a99fc32907692a6e2d585ad15354cf623e8ce0a67718943148ba4a4f749ec2f985fd1c8d4ce60b784e0a66f05ac08f53358c421bc437b90a70cc217f4136472f818605a439753338c72144430d533180a603c2997c6590d394cb61a783f6a4f7187493d532b8826137a320c61d0c81495e30e9256a4f74b9c34e85f924f54ca63128627192d4c9e04b91e0a64b05bc88c5323895a10e4020803d08b9361e3108d86a6430b3483d531b8b521af2866d0cd0c7d4c0e1209302a5f34be487b931aa63f031c2b253158e6a4c5298ec62725cd4c6e2e0862b0d014c662188de2a62f429c98ac5f904d54c4e06392b4a62305bc3974e219c421142987c6e70fdd34fe295852506a234fa986d17121a14c2e0ba8d66a61318e414e44358e9210d2983c3791e6147368e687589c2f18ec70b4de38c3e378a8d5d1ab20b94c163d086e101e14c0e0ae82eca603120c58652ff8c4a195c97352fd84b609aa8f6d1ed0cc14bee350870725f314142e08598a5ef16a42d38a469b0f361c33052f581964ad2979c03900e94bc60b787c0a5df090411052b5a2624ad2397c2cd0e5d4bb60798d0ea5d71ccc39a87170cc217ec22752e98196496e92d844ea5cf188467b4d7d9afa114295bd2b716854b9619783b0a357096c8d552e38a124b8631b861a8acb159485b52df8cae359a96ec16b1acd494e01180d124a54b6e0b492d49a3312e41a78d1899df1d0c3128ceea5b30afc43752d78836139a96ac2cd1a194b4e8df852a99f703cc67d52d1803e006c06b513da27a2cfa719ce330f994b3e20d857b0bc14b3612d826ea5970d1c6c652c9818e09b2963c6251bd54b1634486768f4b1e9485b4deb818e37aa961c6f90fb1434631682cd0d0542ee31b85669bf342ec3fe4d618cba33d63108df88f47470c868849c8bdf33d42f685ef0b3e1e8c24d4cf5900235848568cf4a5830ccc1948522a483189c9208d8aa57f15ac93fd17724fe205295ec56b22794aee2bb863ea5730d1c84952b7859a2b5a95ad0b725671fc492ed0cf0f324972958c60308991cbe3978e3ca55f031c22652ad8d7a1a743f890a723ae18fa955c57f0a124a8a182c57f06094aa66be844ea54f43d43ed85e0a54b194473851778c5645da951c6310ab94a862df8cb0a53f429c13845658aca1fc23d5c4310f554a4e0659292a53b110c30d50af886233b4857844aa53702c423b52998886038c6b752978c2a038c05d529581c6110c05d528fa51e335a949c16f1c7a4a4645b82eca51f130c665509b89ce426c322528d99f642ec33d528b8b7232d2944c4e70bba0bb26dfcdbf216d168628285c10b414a1e2dd8762a50b1c5c2d286c4a3ab475482e4d0d9a1a4172941c351250306c4294527fa3a2127293ec74324f7429c13652798c3a187c5924dc78b7e371a93bc601057949d61a883f69ac319646b0527385960202938c65724df1af43f8849ca4db195c3128e309a03354c2d28d00a4d709346c84cf999f2354a934c4511c3e09c2933c41b0bd149960b7811ea4c705bc27382e9023d49861cc838d0ac1497e5f685c117e535066a08682a4bb113492dc60304d933f632e8cfc9b37187c0658d9aa4b3195c92bc62519ed49166b58644a4672a6423b51f18cae19645a151ef82de359a3c0c1530f01474e31591ee9b93011c6e451b7881a48ca8a4c02f23e144ae1bb91d2a24716ec8954d9582aa4522463c5a5118d1fd604787f48eef10043bb44d582b613520cec19d24890e8e1fc83a29b1b12f48db4d8b8b4a448a6c0c2cd0ec135fe05880e48b2702242c9459d80b2197c02e8d8d2122362c02d8d81046635fc11b8d950c1e181c2ce525187ba083c9288076a4ab0ecc1d8843924a70ca422e525180360ec2835c53b01f933d62ff849a90e3016402d8cfa8b3b14ec2b382ba840321c42ce82008797105c26f4201840249442d18cf50796230245ec6570d41227e32b865b1179167637f859c8f17188432e86a08b3b)) (q (ReplayFast.packedGroup 6 0x16d412b469b863600d434d5205808648120cfc19f038d13e6200831f06b50bee05884f885e30bec1788676aa1f05640704f1381da03ac7895505aa0a1d5a913c4ad244d54360498054aa1716ac3af5509a152047aa83c2c92a0154166739500aa07032c71e550184ba0ae2a7fc0f30ed953f61b89046a9f712ec85254f99b6218faa7bc0e901ce39ea6f4cde90c7d53d6120830ca9e716cc8fe8528a9e315e412385ad26ad530e1a49092a8b301c4a2c52838b6a4a0a6aec5b11ab945260469148a9730e3c214519189564642a25c4b12895454e2d994c29b8b195ca5c42db808a0b6a1f8c3931b890fbe1f8867107dd06fe29d8dd322a606fa3c2c53b0f0a486a948d291238535f630f8d7c81a700fc84a80d2a9df05a485854ed8186470aa75d09528c953a606591c2a9cf00fc1aa54e58bb60bb2a71d0d729c342a48e154df84ba53760618e46a16310c4062844d2162435aa0ad4152929536e2d285ab1931536612a8228a9af130c3b054d585964d6aa69c0e305395216a409484a9a3182c30680ba8fab1f5437254cf8a160d142914001811a0002a66c52b0a4a142c1aa54cb85962b7a732c0ed01ce3992a64c6170c120a6a2abc5570c352d36160817b1699531e31c8562a98b0ed404154c38a1a06bc29254c1828e050c0558da6a92f099c08753f1a92e30fa3d5c63b27e11e9e3d387aa83ff078c0ff519189ae343a7b4cf691ce2464472f52458afa4912019c4ef0066134aa5fc25d296152f61a683f6a97707c417254b98cba19645fe54b78cb619745f554b5868a10ec22e54b383c21ff294ec6372539401e33781469fa30b2c9cc4effa00e3bfc7e854ad8cbe52b252ac2cd05962952a58c2cb05713b1e27780831d8e14f2a57c2c915b552b6a409134a8970414a255135887e44d2a55c4330ced52a60f182b6a94f0b1c3b154a58082148a019c235006607cc02847f580621fd2a01c6170332500a675c01d19d510ce2198142a9470ca401154a18c3a49c2a4fc3b50a160ca4294549d943606dc6545489a9122942763c2351d8d079e2ca81e6a937420c041448f99ce1fa424782b8a4f3188493c4d8585663612a4cc62d1ac5525e5ff82c9174d525616582e6a3b7476c73854938962111c08283b1094d52465048a3308262852a3dc6392902186aa30d46128f5523e1658b488b5f16bc102546783564a328a5d4671d06452c7e441dd83560772a46c1ab0cf5522e61182cb17bd522657681e31681521e1b9837f1d51521631d929ca9030994a4047c980761f22a41c2870c3551d623684610c35515e21f9456a8cf51d4a33548184ce008a831c62520c551fe34086870c562fdc1658c36a8fb0abc07d547b976e0b445b254798826139aa3bcc91073a330a92fd25f17dd4ec62d393b0a8eb07540e48e8ca8e7104c1c250159d5e40540e78ff6a8e3446c31d844304ce186aa37cfaf1d5e03ac7bc546d80e2419267ec62119f951ae16582b6a8d309344e154679fca452c74e5465807e035aa31cbad05a22d6aa30c2cd05962d52a2fcc2d098630ca40ac73b1029517625b92c4a8b702b4057861aa88b51147f281d31d39516625e8a6ca8af12c4250433588820cd26fcc67b059637e2a2ace39093942f685e90d0a8a709348b954518596371aa27c415288d51362d58660a897111c2515449859626daa23c5ab1b2151160e881db1d19510e2d58e309887106c20b8c429c33093470c41e585560792850c5bb21413e0e2dd8c729eff18dc2af4e699f0639a41ba8f7ea88318e42af543f8cae196465c543d859a0b92a1dc2a50ca54fa69f48800a87336ec3c95437859a43946e35435897e1ac2a19c5050b3536160508d84a86318dc30d92258a1e48921a0c34108b950be30184969b7f18946df542d8136438aa15c5bb0b354f26220850f25c143de2dd93c921ee166a910c617244141c60c681a88fb341c43ec530d859a16ec98653d58b764f52964c25b259150a60798140a84f187c84054258bee125aa11c4171acd508606392b18d3a42e43cd92b0a83f09249d9541d8d7a1d5c90448a391461382a0dcd81217b42f497e541982ea4842a0bc24920b65006a0082e4a82b22dc1365413a19e1b6aa08c5050c5e16e4a07c1b70a810f1e1ce83c6a81b105c6c8540b882a0f1aa04c141028600dc06b540784b638b2a02c0c71c41500e29180410365418e85b90630d055006355875a9c67189c7198d8aa7ff15e4126923ca7fb15e44e753fb8c3e4c2a9fcc24d14ed496630e9258a7ef092412389f4886b05d421a8660a7eb091c2f153f3866e46fa9f8c4410c354fbe2bc824724794fb62dd9356a7d7092470c53e9a15a125a9f3c3390826430c90b47a78f4e1e6c90b53e5883631029f1c7250fc54f8612689a8a7bf00ec0a253dda236148a9edc5bb21a14f6612485e2a7af0d2c29353d58b7233529e9c79b1c514f4612d93cf818e42e29e6c0c704e14f2e12389c8a79316ec3168680a78f474482e53c58cae196467053c3887e186a9e0c6590d794d569aa8db125794ede28493b6a77f49645a153bd847648829ddc25b21711a460d58a2883731a440dc53b98a12149a9dbc36524414ed61de85e4a76705d417653afa75e112a9d8c431073a0ce4209844b078e4ebe37f879ca75b1964973509da13a42da9bfd37f0b5e169c552537f98f616a454952f7a5ee) (q (ReplayFast.packedGroup 6 0x154e0588ecf0a9a3b641178edd04563b5c159822d1daa0634ae9809d003e459c88881eb020616542ad454d816a02cc00e8d210d863b542a68ee10aaa038c0e3454d8d863b54adc8e4d003a02cc05a854d1db602c476780b3016a00741478553038d153669081db1dd23b6c14781c70a9a54aa361d5932b72119c773840b2ba6011c0588ecf00b2456c8aa86cd21f211ac770853b0d86486aae9c0b11d9e05542338ee6a2b3040c200855b891a0edc7714557816602c420584091dce11bc77045558aaa156c30d45539a42154c77584090a5a016431b861b0a8a3ba41bb8ba122b1154e2a98556aa1b3b740ad8ee71dba055c76681531d9e02c40a68ed10606060426b810e8447073ca864215842a084411155d1a6ea3b8aae7ced91dd2175477555cda1f248eaae5c4631dc1572604a8e4cab8f00ac76f55c586da1ffaad0d5a11da1570e2038ee10816100c7758ee3065e488aae0d2031da156fe2358eccab7b0f4421455bb871a368aadcc0931c9956de0758ecc933f3b5c7698ed9043e07c44cf55b58812102c77095b388c63b9aad8c46b1dc156be1cc9202ab5b08cc76b41c1845e0702ad5c09524091e7e1fc831b074907062ea8ed8801f0dac1be8369064e3b7a005c157008a09dc004915b226645f400781c080130024005879e864b016c0c69593064956a6116822f1daa3b740c682772b4f070436b877cab4b087c0f881d51345568e0c481cb037956860758e4cab3f039476642918c720a442aa861aab3b0dd42758ee4ab37016c8ad4d4d865a3532accc5d71dc9565e04a8054a3cf016c8f355958baa3ba2ac9c1cf1c99564604d81cf06ea41aa9bac3d126e9563e1e88edeab1b127c84853999d9a11cc77350ef8162127c0874ba197423b6a85ad15506c135e62eb8eea974335fc767814902a63b448778edc96c314ec18c840906c52d466ad950095031df485a8d7894eb16042d991be87170e2c9114a67a73222dc9ac4a6596c22fe41648ba094af2d8416682cb16a111a6234845f0c35295652a8a5714ce0b445404a5594aa29941648a74a7e351849f8558b96be0b445d85589984625440658afe949352046b648fb949223ec06388f09493030c0628a489b7336e47ac5587ab0e3d7c1df8ee4ab0f0f0c1dd8ee291930c6446440d9807e03627efd5871fbe3fdc0e58eaeab0f561c0e981cd1d05561e7e481d91d1956167cb8f7101d63a3227bc4f7084d560e4ba80c712254056a2290149d0f031c06289189d0307340e98e889a5f10c469784949cfb0b2c1668b4e91bb39f40ba816b11b939f64fb816911cd394605b810683a33a1c73e8e5103a23a1c73e8e511d01523e166948e9d172e2c5f082c9184939f674381d703b2073474541d183a239f2ac0c1751e4155fe44192169d830dd41b68ec0aa9f0b2caa7557d82de435a970c43725c155ee13182c9034555e620b84e6aaef032c85c541588620314226523f818649ea88cc25d1c59411688c8d809f8f16d483c4db58b5a36d2790c25d28293a662b483772089394e0b480c31e4139460e981db03b23f1a727ce511d32393c0f88e529d3307cc0fb8e809cff183491f4e519ca239fc0fd8e98aaeb10fc2544d3f8b6234faa78c5bb29e155ce010801f04d155c62d88522a3fb12e41a691fd1ab955be32c85a70d7933a600f8445020e33a20cbc2c300e216d4082802304aa065c890556d8cbe2f9a940c5b306a64a02ab5c075044d55a628681af1ab9559e32c85a5215502fe13080bf04d9559616595052929558e116855eaac318a435792fcaabf0f54214555d830e06f25fac08f09f20ef45fa555b92f2031c48b5559818e2cf2aabc62d0cae0b44873540f8c5e503a80fcff71ef209dc80f41dd9aa20772aaac6e70e55554e164905905ca55460f092eeaa9f197483d480d85862032779c0bd1de5521601b807aa2db196c34e4fe98b6614927ecc4150bd13f36a4280229d0f3f348b68e869f9b3f340e781cb1fb13f367e681d51fd1097e12f826caa9b19a433282211d8d0bde32782f6aa9709344d355498cbe12b433b5547898646e2aa2c6710cea0892aa1c03900ed55061688263056d54fe3148e2e8d8f1b1c380553d8b6214aaa9dc0ab015e128aa9cc4bb08b92d8661c8bb305a22d82835c40920d550960448054902f19642d288170e0e16649a685ed21c9205e40b86a10bd61a0a8b7c4c320c242b4a1286808bdf19642f75119a2de4462a9bc61f0d7953e6a7c85e8aa6b16b46c855338b664232a98c02500c554be05180feaa5b0b040a147299ec60dd47ae4109891a0422129c72904a554ae2a2861aaa53516c0684f13a20e08fa732c263057139767898e651cb9549e02083450045124e76c8ed309263b5aa92c05b03e2438a4a6c98702ea2532a91c96312b6130c4ac51cb8a12472aa90c19f016a0392009c76f06ba00360068013064945c66e3824d22e1547ea8f8c3502d6254aa8fc17502d22632a8ec40b07fe137a140c045008e0a02854d0a921ad546e0628450aa33197c33b450f8a1e0d9c2b143338c2a129c19983b0a2030b1c3ed9100a9eb0f2416394f4a85b0ff40ad942ca94f1c0c40b4381870218fa9abc5bb294e0c441209356a54f4a9c2cc55178082528aa8ac3d5085534f63da88131a7a137a509c5a50b56284a6ecc62d1bb21d82a89d0c10895481e09c9206aa23) (ReplayFast.packedGroup 6 0xd8400785310169003e72681d304623bac2b4800f045a3b542b0822b1dae0134117805b157e3b748be84632b6a3724773400f86c208c47758e4d04563b5c0268abf222a1acc0078ee108120e2a007ce4d001e393402a802b1dbe0c9c1c4836887170ddc07e41d383a60d861168ed486b308ac76c428f9db60a3cadb4303805256e402a86b30d2e0c0a0a6ced7029a566a181c8cb20d63b5c1198ed484870394230846d2905002612182311db23ba41818edb2b5e3b44adc83990ca210b42c284eb0a5a151c7738ee10012053c00643038476564c76a424384763b520dec51f1da5063e193838a817310a425a842c809b39340488ed12b723b64ae48ee506063b6a00ec10f1d9d00262038ee1071e570a001c04d1d9a000c77080091d9e0074203840107f63b9c7718ee5093e41f4ad0401d81723b540018ee1009a3b3400e81bd031e3bac29d800b1dba08bc11a8ed91dae564c2eb8abf1dca1c243b88dd316c23b8c1d78ede837b02e476a80031dc20134766809d00fa56e476c81bd046208ac0708eeb1dae1b6429d95cc831f02e476a804d1d9a027411e82371dba3b5c0ab82770e29007605c8ed5003a3b9c0048ecf009a3b3404e849f1dc6017412183591dd608f476e8157031d0d6612180091d9e0074773849f1dc6123405c8ed500063b840268ecd0a76002c1d48edd0b2a11ca121c01d1dce0134766809d00fa56e476c81bd046208ac0708eeb1dae1b4c6dd846e817339341ac852d009a3b34022822d1db256e41198ed700b608e476e815722b645540048ecf017202dc0018ee11a420d8431b8377048511be0048ecf00063b84246849f0eee3b8a1acc22d1db256e40268ecd04723b740ab82331dae016c1ac42438c361514774401d813a0134766801d2a1e44e41218ed502b201142a5959b2b5900761218ed504e6013400184bf00123b3c05c801d23e6071a121c2431db2000c77085571dd614ec0268ecd013a08ac1178ed71dba09dc237950e8aaf090c1188ed88487090c72645538a76564c0064243ab720134766815900063b840e7800d0a7614cc7758ee90486016c1b1c2371dad090e0268ecd02b23b6c04e913301d609cc13b8ed11dba0bd48e0400d8ede00341b140098486002476c4243848602d61188eea801356e41218eeb00123b540268ecd02a2000c770809d047a08dc76e8ed704ee0acc05a85530206101c1fd848d1dce171c772424380123b540268ecd02a2000c770853b0812156c76c95b90486155c726455b80063b840048ed50a760134766822b2b523b5a121c0030ab63b82004c54b00121a4c00e82430aa51a4e0018ee1081208ec7754009847200222a5d5b9045a3b62004c52d1dba002477485490a95156e2048553809a3b3402c8151013a44ca2a5c0031dc23bac204804d1d9a054402c8045013a007c1168ed92b7208cc40786cf1dae44443b882b3020612341db8ee3063e0d8a004c0f3000601342b4823b29a248842ae86150175000e001804d1d9a037c2a98ed50a9600242968e4d009a3b34001855784ee3b7411782351db23b5cadc81cf23cd154e00485590a9e08b4ae7454b8006013476695b51dd608ec76a827709bb08f476e44759dba11ce11a8ed6837b0134766822f1dba08b413b8ed4801339340018273009a3b340758edb1da2002476a82770f9e3b72004c01d038d000e72680091dca000c0268ecd00ff03acae04009ab66572400f800306d214b4221804d1d9a0274690815907fa44cc02c80091d9e3b5405b8554800711d42a586b91c9a000c76a822d1db20e241c881bd1dbd000e72684750a961ae436c90f906d613740018ed900fe11ca001c36b0006074c2a6c3911dd1000e001805489bb073c1118003800606ea23ac04d1d9a11d40ac95b288eb0134766809d01c111ce0268ecd008a027400f822d045e08ac76a8edd1dae055c02d829f22b65724772838d06d214b48a0846f8dae48ea1acc09d003a44cc121c273038d06f65ce8ee8816b1ba412287190dca45f40c682770d0a06ec1218692809b027400f80b11d9e0164ae9804d1dd608c411e823704763b6476e8ed71daa56e41598047016a3b842398ee71b9e3b8c6ca8403221102d60268eeb04763b5423782371dae06341188ed92b2606f42998ee9008e02c4767823d1dba0accadc80b32ba6016405a809d1a42267c1ac8103223a13742038ee708ea1fb21acc04d1dd608ec76a82311db2564c11b8ed708de06340de8e4d008e56e4ae980b11d9e0164246854d0d6a203c20083fb06b23b8c7728223075e571a2a6c48d009a3bac118823d016208dc7678edd1dae0acc76c823b1daa564c4cf846f031a06f42998ee91c9a007c8b386c903d60edc28f8ee31dbe0c7c1ce837100560cf2237c04d1dd608ec76a804701623b3c11e8edd046e3b5c15982311db256e4ae98059013a007c380917d222245648ad404daba602c47678059016a02cc690854d1db208ac1168ed71daa154c380804d0a5a2afc7268edb03a63ba423785431dc111be76a80470812203cae480911dca3b44181c303231101362a987010a9a3b641168ed5008e02c4767822b1dae0634ae980590aae203c2378ee124360134726446f8a9a3b641168ed5008e574c0588ecf00b2154c2ab880f2b923b941178edd04563b5c15980b3003e0da4237838f1dce3ba433f853117f1)))) (q (q (ReplayFast.packedGroup 6 0x17cc9c0431f803e006c068430b818a031c488430385c625c40618b1c85c70314063890e856b0e442a78da2854f108c842428f9eee3d2c0748eaa84ef173c2ee85d92035090e34682c11a95088e2b58b3a83d7096ca6e41e7819607068a78450837f16949c641bd8b7215b42f041bb8b6614a20ced08b268d053639a85ad0cc103f60f1954081bf07541c240b98b6a51b205ac6170c120a6203fc3fd02b61d32034c0d51ed101361ec933e803b0b04188400f8cda401a006c3d91bad00260ca8d4c800b120c1574003800a3b8423580051dc201fc0048ed700063b9400782371af100260018ee5001a0014770800f00d23b5472681cf2b72010c02d91e722b614b435b80091dbe0c9c1b48e4d001e01a476a81cf00063b9435b80091dbe00141c48ee0801300ac1bd9596800700340028ee1001e01a476a8e4d039e56e40218003001208dc76b805b003a456c8f386b70a5a2e741c38ede803b000c0028ee1047a03f2001c0051dc2393400780691daa073c02680fd046a3b5c001877f22fa037c33e40038172001477080030a5a0da418b80b51dc63bac02680fd046a3b5c2ca800d155a0e92001c0b51dc63bac0028ee10172013407e82351dae16540348ed5031a00340078e4d039e000c55f870122ce36ec0f5842907720e9c24680f90039013605a8ee300ba003400780691daa39340e795b9009a479c0a68474809b003cadc80b51dc601747268043001a1b3c0c28eeb000a3b8405c852d06d20c5c2358ecd01d60134768414d801a003c0348ed51c9a073cadc8003056a09cc0a640fd9dba055c0ad939881733bac0028ee1001e0e3caca40b5800a3b84add852d00d20014770800f1dd602d476e800d1daa56e400595be816b0014770800d001e01a476a95b9046a070476b8ee9071e368c296832508d601fe2318ecd02b23b9a006c00d1d9a00147708e4d016a3b9c1fe8ee5071a01fa05ac0052b950036ad88005800a000c0dd82732b3e00340dd80b51dba393400780691daa073c05c8ee5033a56e407e815902963b9c7688edb2b3a46d206fc2730006037cacf41bb81723b94726800f2b7201a476a81cf033a0e2c0048eeb01fa0dc476f8ee9037e1534771419d8a760672006c00d000b10042038ee3000a3b9a006c0b91dca003c0348ed51c9a073cadc800d0aa6067629980091dd5001605c8ee51c9a00141b583712b3a563c213400581723b9400780691daa39340e795b920d63bac00482370a663b5c55f8709222a1dc4359835f000a088a05cc00f00d23b5472695911dd60d8c0348ed51c9a003cac88eeb09ba01a476a818d00b60fec7268375001e073cadc80430fae0fec7268375001e01a476a81cf016a06ec38491150d66088c002880a816b055c2374069801e08ec7759599001e393403480b503b60e6477440b586d608ec77595b91c9a1754774838f072a3b8476f8409063200ac886805480d308ec775800f2b2a08cc76b823b1dd6003c69080691dc2153c1b48da306623b8c2ca80b524861eac0ce8eda816b3b5c1208e4d1da6087c0ea80b880d301a4ae882331dae08ec775859500d208e476e800f2b72090472680b50a3e3b4c249830305c60c2c76840b59c9a07540de40699c9a3b7c1b8806904663b5c0078241016a490cad28ed2816b39341478ed11db6194427d91fb084d01a611d8eeb081208cc76b805b04723b7400795b91c9a14b42a281e71dc6153476f802b06320dc405a806883cf3bac76b805b048239342ca831f016a281c1b88edf0a3e3b4c10f80b983e226ba05ac52d081256e47268043000634840ea8ed31db6147c76f837106ba4554121915b02ae3b32026c4fb0b7210941dc83a4801f3b641b0800f1dca3b6402683ff0169013676c804d06b23b5c0078ee52b92393402180b900b6456c8be923b04e6000c1178edd029b09dcacf40b99db611b476c400f9db2003c774814d045a3b541d4822b1dae06341c7842d0172002477594b9009a095ca88822f03de3b7415387010e0a459c36581e70d0a3b8c7678eeb2122563424684d51dcd0a9e12b8e4d1a42568c91d8ed304e6084476d92c5054d0ea60078ee9029a0e3c0048eeb04563b5c05c94b9077201340c6822f07523b741e983e11dc63b7c202859506360e943bf878322fa1c64371923b03d60b442e4414d809a003c7748ee1075e0024775814d073210a405c847307721024726822b1dae0ea41e983e11dc63b7c2ca8371074a442c1ae4473863e0c64771854d1dbd085621480b9085a16d4846414d86c2003c77483af1dc239342a58ee30a9a3b7c1b88ee1001e3ba41d7854b1dc6153476f831900123bac204804d1c9a010c1ae847322aa08bc10a8edd1da208ac048814c8a9b0e54ade4215875e393469081cb04ae0854769454b9dc2003c1d780091dd610240268e4d063e152c0488ed106160d743b5916704ae08ac0f78ed7031a079a239c4090f0a0634239454b80ba003c1d780091dd63b842048e4d008608bc12b8edb045607bca868ed70d9a13ae2ca818d0f8d11ce1158ed688df09cc5d08ecc88db08bca8643af9dc23b941fd8e4d06ea5724026804304563b5c76d822f2a1a42d4acd43a99a420bf476d41d386ea565a026c22d1daa14b40078ee904623bac29d8ee1100e3b7c0268da303a63b94a5c80b90b620fd20e9ce4d06f648c2026c54d001f) (q (ReplayFast.packedGroup 6 0x2d0416c8b350b56047448a94570736120c23e8b0d1646187c19c875e870716ac30e93be823b2d0c1c18b411bd204721c1c3a905b22cd46908483023a2c343db841b0ea20e0a1d4c2d9166a04743da87b90f661aac8308de9168234846ec8b1707522b5e315862d16762afc56b43a98dde0b6459a816b07521a0459684bf095e343c079811f017a03148dd8b229a4334849804de98f6e474464b849c823b0b6459a816b09c2139c25f84c3081a106c20b8b2d161a2c5c257847b1646120c5a086251bd21fc48e886ef0f32047274bc39124453a0626187ae9cef16fc3f641b595ae4adc73b8b430c5a0b6459a84c3165a197c21f8e810eb21d548e8873b20c21a0c8e285b7167618dc284861b04b242640da8f7f0ad215fc24e8b409d032e741724e77938e2b5ca298b429c9b18c4955823b0d4538e62d592b9162d386e25f8b430c4a088a6f4d2bb257a2c3495c8b3a9b9f3f043288faa903305bc822422396860b6459a88191682088c2b4927f167616046e74dd98b564e1a111c81916822d0c6ec8b3b044649fa6ecc819168218dc6ec855d8a121a8c11d855c9bb30b6459a83651b9f1cf458648199686373c59d917710321c9416c8b350906434c5864dd382ea13826e7c63308c614242bf86a304764a8a0d2c1c3034936ce151824285b30b642408b40974303dc9f442d985b22d0a5b0cdb30c7d0b6664b861d16c212fc24e91e50fe20b1c57582cb15fa1a3416c817b003a49c42d68255149d0b6630e82d9174237f26bcc4311c4a125c6b1c0bd28512fe62848d5c96c32d843448b41168618943468afd138e093471787fb0e920b4c5754b6196862d842408b410c4a2fe42d185ad0b56293c58b84b515d611fc23c8b0d27062c8c95d87f10fee1fec3cc86fd0e9235e448a8d6315fa371e0b494949af341e432f8011165a0e147128337017a363427d88ac9a9b014c1c24bf99686371c2408b411a9a2bf45fc8b4309022d045b08dcf138e16cc6a68afd057e371c24e87f70d5617842db85e9048212dc0bd86771af20c5412585c3029e34a26e7c48116822d8452793ef138d371e2408dc69a9b12045a08b611a992e862d58ba1096a2c5a1c1c5b70b7e2cec4e3805307060d5c9554bf985b22fe26e4c0c51bd12fe630e8dc9149e16cc84684b517f249c26e4c5ad2941371e64b8b409b5b4e0c95c82229af309041238311057e293a6b1d1f105b22e84a9b4d4da7fe271a6a4c5d105c92d865b0840d1686352458b84b50a020574240847f16822c3431292bb0fe21fec8e886ef0f321d2408e891502f62bf4217d49515d5047630f91f1018a352c2268e2508a2293c2178b2d066e16d425183f701e6017c08e4d4b8b5a1a726a4cb4323e216ac20a8b0d0912495c5a04d218af6271a64bc579138d2fe62d58b169743168c2d6908d149d2e7612689c685b3245432f910705b22bac07b8b2c96c311e45914abf8afe466a55dc5a527d92ab606584509513237c2b7895c933f032c08f471596162bc456587151375232e2dd85bf19b9232666f85b919c1228e7d88f7b01d63ac2407c4af0b620eac1a183f48a8314142e085409017309406589528fdb1f642f047d782660bfc0c147cf80b62aea3e3d2e30b091e162df8dc7294e15023bfc56f2821035e01f845b212a035a3bbc25d04dd1dc62408a888edf16aca1147398c3e34b238ac2cd22e11c2631486408e0b105ca2347018c5e09f2374c65d04c61fa2371c657286d1b66539848314d11b5e3a494948d973764409881b219e1d2436591c28d9f18b412d86210cae1af485c87390eae358c365c0e729291b0e71c8d2a8d731704a1946b38c4250821d3c049074d1a9e1cc84248d2f033c22d93768d27030c06389468d0b19ec13885cf8186031c49a45c9868e54f22e3d0d50ae3204c2b0cce722f650bc15c455b9d7e0ef475e45579dda3e022a9c05f03e63bfa2a6d583018a030c59043ef87ee12bc1db83ee80ab015435991150cfa152c5e482cd1751152e16482d1181d15162018dac89ef050c01b814089bb00f401c814489ab078c0df44938b36386c15b44758a46142c9bc4473906637b2237cd4921ad11b601b807487a712b425c846d08de4da41e9839d26d50f4e25c846d26d20f4c22c84ad096611f466d847b18e6104c23983b309ee3d7c0618b4488e70ecc66d816b18e648a473b446fa67a11b61e984ad097212cc2368cd9193633340b5846f0f6a1bbc5fe86a721ad11bea3c847b18e111b61e984ad08ae12e4259867108da51dc2398c8902d611ec625846f0c8a1fc43fc86ef0e4a436424884b9023e030c58d4473873a169c256923f166111b61e9846d097211cc23d85a7247e2c42239c47b189511b6256934b08da169422b84b9095a322430e867108de1b14320871f0bee126c07b8bd488df15a42b885230a12325a236c61d095a4d2c2d3846d08264b72236c5a7096618749228a3487a712b49a5899707a611ec4b143d388fa266430e84b912de169c92288ee875f51845d343a98986228a1d3c8c908121a921d2c9ef0a4d0e56310907a871f0e3c8028fe103963b2a1c7ce811d2e07647e7434f869e48621c5c5090b024f5a1c3c16901864a421b1c2c302810d863128cc30c4a2cc43128a2d0af219143f890cf08f2329c06391d686bf014c757435da802178a1acc0c321710cc619483b6864b) (ReplayFast.packedGroup 6 0x1cec13680e72931386e0b489249b7f0afc161805504f6355412e8b5f087e19d417387570eba433c673872504da54040799191094612fc2708dbf0196263436589249b7f32bc3658b849aab2d7c15f82c300aa09ec16f8dbf15b6240c1658d5515a605bc4818ee3159d35564818acf090203546aa4dbf96be0afc161805504f60b2470d8d0d1b7e05a448c4e1b96be0afc161805504f60b2416f80d51c36120448b8d551649386e16182bf03060b0c02a80d516be0afc13d82df0cea372c1648ee096bf0afc161805504f60b7c5af8b011592241c57a82d11c362bfc24080d503062be4062816b1e4d386e15f8b5f15922c04161805504f636fe31682d10cea36fc85b84bf0fe2343c67394fe9aab0aa40628f4296bf0afc161805504f610fc33a8d55057e0b0c02a827b04ba386c5b2891b16b612040658b5f02d63b9425f916309c13b962418633057e19d41618dcb0cde44bc76ec57f2875386e15f82c300aa09ec70d8ee5090230fca308edc9dcb19d470d8d0f01e60b0c02a82bf04f60b7c6e581831dca30944a980c72a3e3b9ea70899e9dcb0b0c15f82d101aa3b861528de89c370b0c02a80d5057e09ec16f86751b96135c0c182a51c360b446f44e1b830630940638e1a9dbb0afc02a82c32b122d9412e86751a1e03cc93e8e649aab355448d92f516b5355631490b71c8a1fc43f7880b19ce4184168876d1aaa1d8213dc6751b9609ec5dc8b470c5a2eb456e892f0196096c06a94dd1c7a2edc399848309022ea45d8818302d63b84563cf250ca23cc213dc2df04f63b74577890515ce2b8c56382cd02de3b8e06a8183018a3c9a76ec2df01aa060c2e78edd0552120c3288ee316ae2fcc5e4951f1c7a3cc477087329dc7173c76f8f271e62523c73e8ee10eba5392770c6df0e4a03c41bf84e69dbf05d40b489389dbb060c16f8f251e86547c0ba8e7c84f70b7c24082a904f62b1c5a58b551af3173c95a427b84f62bbc48292db15d909ee06a825b0b9e3c547a1827b059a35e45ff4edb8b4a451a76cc5a517dd1b2e16482630d96360276bc5a5132d3b562d2811c9da312fc97645558aaa0a726f4cf431f46039c7b9420b963225b45e98c19191e37a464e405580aa19d4161847d08f2372c22d82bf0586060c1578f6880ab10fc161867508ba015430484651da1015633a847b058611f421f845d08f2372c02a820b1da70b0c33492812a51082e284858480ab0b0c18f82bf030619d4334866f0ce614ac291821d0422082c33c86090a120abc396836905be490c80a88dd1f4a3bd47cd8f991f4e39c47d18f9700620dc404680549da34a04a9d80d09d9f0a0c16f4ecd834e49ca760c11329293af61658dbe9c9311dc1c883890a4538e65738af9235e2ce270dd51f1e4937a60b78f209b97119c54c8d0e9aab03cc6aa4dad8cb6310c7064d878c2e183411982370abd35e67238aee9a43041c2534d11816e04321c0c577070133fe20d8415190133de2d693d88a8318ac2a04ce982ea088a1e9c4bb07a5325e1b98ec0973b0eac6744b438b4a50aa0ffc5a903fd00060a980009683073c6e54401880246b2214c38d08511e7e1dd879e96770fecae2434189720d02019d10f00652cd601294248a1f18dc2874b2d895a3442236c13108d92c8e303860f0b96158c32f9091047a020a58bc22f2935123e32e848e961b195c6c34afda37251fa575c2bf29b12b5e3108cf6949f169487b49c78c3a33fa48ac5a52699224e30f92ea886719a421947b98b5a4fba3b9c65f22691d7e13293328ea318743108b2e8bcf00f4865450783e654c2217c60b2345108e8d4902c85b312d42d88423068e0fb2111d49521fe34aa0dac16f2421047616c81b5023a2d0c5a08b3515fa05d464b86450ff61d2421741b584462d0c28385ab0b5a2c5c52781b5161a160c71c8b3b0b96271c2df856f0c9e40e20dac2d9166a106c0da8b3b0ada2d0c2df811d15fa1d445ce85e68ea30b6459a811d15fa1f8c3928d1c836b198c335811d15fa15fc284830522a64a0c1a18023088651ec0da4507a6020b6459a841b23e2047457e847d27f62c8a111c2d9166a088c58b841704462c5c2d5847d164647c430f82d9166a04749858afc8447120c1118b0d05b22cd420d8aeb0b62047457e81750a0e293c83c865f16862cb484486d78dae1efa283cb0d23e216b416c8b35023a2bf40ba841b0b62139c9fd87b916461aac1a6905b060a15b459d42238906245416c8b35023a2bf40b78b0d0836139c3da879908fa2c8c0629415089a498c59685f701e612bc68784bf04450ea64499338870709349a241b98a0e06e20cbc5bf1c3904761c183a9168236b41d48b410c3a47c45a1849d0fe2047482b8a4e823b0ea45a08e1b023a24541608383168612743f8879922f61fe43928751165a10fca2b83ab097a128c2da807104aa065c0d882288ea3189425e82d9166a130c270873d02ba2c346bc91b28753120c690868b023a24541c184bd05820b6459a8b0d08fa2c8c1d483370b6219dc182865f1676172c5a18b2d0c5616fc26182231c910ea616c8b3508361a2c25e82c107521dcc3da838509ce0044076886f0b4647c46be43a98f32485c59685b12a310e0e58b838316822d0c1d484bf15ae088a1d4cb4323e22c5c1c18b4105b22cd41d48b2d0986120c58693e708fa2c8a1d4cb170706))) (q (ReplayFast.packedGroup 6 0x1884400918b16422544a5f893e9643195c1ac4833947e093461f46d18cea0b0c54c912f106610fc23b8217057e1b4415785548da30b0c72840678da2019a2aac6690aa925963f3876c92770b247324833857e0b0c0c18217055220cc54c8f6890fb1f9ca8044c985960b24496421789020b0c10b847d000a0afc264887d15ba24145778ae315ce195ca9b816f0eae0bb412689b690fb0afc1618005042e132423e893b12ca2f8431082c30cea11f400286570d8a1c9433086f7057e2eb45ec85cf10f9259623e84c9127625945d58bb91762195c08c84831751259633a847d099224ec21f86b301964cd432b85fd17aa2fcc136816f24ca1ccc449812501e61c941e190c7094524ee4a089350cae1aca264c675099121f699c8ed124c917c660a8339180d132632e847d10fa17c448695370eae13222f8c65d1276120c2f895370eae371c58d8b1102322ce22f8c65d164e2c7c165816f292a1f043ab87550bd617c46739061217e3b44a58493b95e62be457a811909062bc208cd5370f6a187c19c84131afa139c08c912690fb11f412e86210cba24ecabb887c9277188432e83ef12ca251c9c7897287df097432e93ce842f18cc00282c3057e19d4334866f0ce6120c608847d0ca612046e58dc5042e0fbc49d89771c76069c8e549778c3e54dc3ab87b50992198437b89771672371c57c49778cea05ac06290d91da2047a264c91912221324483493b830610fc49d8af5164e2c7c0ba82cb0f82368416f8ecf1c2d24ee310887d99ea19843a480c312f6251c4b984c98596431220ec16f29290fbe0c180d507de24d45f08bad15c62ef443f8bd910fa030c76f872f0c424c2c99a90811e22047c3be83fd083a132489b43ef8306035430f821b15ba241456f8ae7018a3b7c98593071af9086e30f85cf2561085e161847d057e001424186330cea372c240912f097e085c6f6839b1b8a086c4bb83ef018618846e288010d8a42e483087250bf2097486c925f0d010fbe6e283ef19de24ea4bbc11d16424be44bb4cef84ba4f3a10dd51f04362464359897a8437086c5938caf093f1884840421b8c3e09ec8408b38842f304424086330cea0b0c6e58005090644bc6e2847d01e6127c70d821b042e54f41f185cb057e0b0c0c180d519de394c6bb824d1cb93b867988e5b03b63c8a729c18301aa23746bb4e1b893e19cc70d4cef897e19cc6778e1b885a4802677c2bf0586017c10d8cef2a7a241c4a383370d2635f26bbcd771bd33cc4a7b8f6e9aef35dc7ce85d51f8535de2ef85d31f4133be6778d558c3e188457a4cef8cc21b1437b8725024643640618af898230afc161867508fa372c240865101aa060c7b44b5fa03a403c2eb902096432c0457d92f9023925de5998b21122605bca13493b92ee4be44ba43ef927a4be449d43af84ba0d6213dc62101964ac213bc0cb19e9082e30f8621137d01562df9556800b09dc241800509ae12fc16180550b560afc1f7820b19de15a41d78d5504f630445e5896502de2d7a6aacc151aaa2f3a13dc569075e4bd46bb420b87de09dc00284d7097e0b0c13d80550b5610fc15f91531bd2082a6dfc5a518f5082e6bb820b265242dc3f887f9219e1c946df8bab29da2bca6f4c6690ce6424c70b8267223536fe6aa9339179d35566aa8ebd0d950fbe161867504ee09ec31d82bf0ce637a41a383ef0a52185c6e58dbe87df09dc1a386690cea0b0c5ce866f0ce608741cc83ee9bd30afc161827b0cea19cc70d8de91bda0f442918dcb0c2e392631d8dbe9bd318ec6f44e1b84ee19d4334866f0ce60d1c2e4821d07ed37a654c8e511b7f0abc3964d7792662514485896f12da09746bb4d89811a04026bbc6251d7a391c5e580cb126535565708ebd163509de00284d700aa09dc2454cef92da082e63e8b190196082a5afc2230d9725bc97a8c7e875f2bcc5708b1b16320b2c8f242778cea0b0c6e5800509ae015421f82bf0ce603540c18277003e142c5ce8d21075e362213bc2c300aa035400284d70cea372c13d863b0b5610fc15f86690cde19cc3659481295a27bc70b872d01761944079849f04ee069c10e851907ea169408e8c1717a249cc64d42778ce614aca66833705860afc33985cb16be1034900821704ed2d7e2d2818301aa04746bb8b5f129e2ed40f38c2096bf2d7c49e89892b02265a5afc1691ca6498c7988e5b03b228c2365c6750586372c13d863b087e005c0d88d210d96185c39683b10ca20d44a9e46cb857e001426b82c30306015406a86751b9619cc29283af8ca23da215ac24d083606d2002c27b0c7610fc33a82c30cd219cc68784a1153235bc1978005090644bc70b86cb23950016002843f0cea128413d82c31a1e2a646b782bf075e0ad41578296875f10fc33a84a10586343c54c8d6f065e19a433983af1c2e4724365c1b129010ebe21f867509420b0c6878a991ade0cbc31d82bf0ce60da472482af29910a7667794be800b09ec33a8d0f058639443b98a990c760afc11c829d087e12846b7832f0a1200141b4427b80aa0b0c15f827b16be355436582c9059624b474580cb256a0ebc24080d50306547c1528f248d970afc161805505be19d46e58dbf02ba1b2c24082a901aa37a2365cdbf057e0b0ca8f8dbf1aaa2d7c15f82c300aa09ec33a817504ba386c36584bf1a1e03cca838743214e) (q (ReplayFast.packedGroup 6 0x339c3cc87370e4a0a0413b80c10196032457c8af710ce2bc407b8431242e1cf420d82bd0dd20c7426084c509ce064c0b6869e84ef0b0c15f894e82e3013c00282bf0586039c32e8629017a19d485585ab02e210dc3bb827e82e309cc60e8c1b128e09dc0b847978b4a308213bd463098609da3bbc629216e1fc467382630eee1db4a6e8b008eef03dca6e8af684ff251c6b8894481cf098c1648d0d01ce09fa3bac169023d1b5e2d295368d0309341694623849a23b22e8c2e721fe127210fc233045a087a2e7cb2f21ae245a2e3ce8712f6030c593458d8b56422a24dc5bb0b4a387224ac617252d0ebe2d290b885b703dc0658ee6859f454c9ee427781ee171a0b3d48102cd05c66178b01184a202c0b141678c76427c524415f95ee42c457a40f981860314571408d9d0e058a027c005058607bc240847924f2057c13b804f011a03e44c184c912f2058c49f40f98c4a42dc3f890cf0d0a03e46bc893481f3189485b87f119ce433c12e82cb23860a741118ebd056e031c18180f902e2132c0c48829091e4bfc2c687ce811b195c48b89050c4a42ac85b82cb0ff6418c3a485d105a5013e13b815f090211e423f8005009e05a404682cf15da059c57242cf82d242c41118b2e811b2c941118ae2809f05a40618f21075e1cbc167804f17be21fc5eb8625216e4dcc3d287f10fde1fe430182610dde45ec83086df024a03bc04682db226646e42028494809f0b3c39780c302d23c8495a913111122f1c5f48e250f2e1e8483086e10e6a03c407780bf009e0b6c8998681080a34ba1d7c0c302d2126c1d782e717d21d5c1d4c7991c4909de0af84790902001413b83a90b9e032c95a86228da303c40298a2a8c472ffca778cce8b9f030c5f08ca70aab470c0b490a8893705a406183af17be538c65243af85ce1d5c3ac90cf23a234521d4cb2715de53bc59842778586246424082c308f2001413b897a85c715dc9c0427789b609dc4c1893706c20b8c722427784ee35e449f427782c64c4c2644163a29e38920afc4790902001416182bf02be0ebc23c8b0102c64bd46124163890230fa0afc2bf0586058c0f7815f15ee2bd457f8167818a216a0afc1630cae49e413b8c2d184613245db889701ee10c4a0a90b11a5a1e5c3d0815f02ce42b437b87350936125c681877708060f048f1427782c618940618e45042f4ad45d641639292251c4a892c7120d001616182bf000a085c1d4847902c609dc1d7c95312a224bc483825d0d264dca13bc47904ee195c93c869d214e49645ea427784ee48fc5804163875211e48c880f309b60b0c002848d075e15540b180c501864964593416382c6173c063829d12f515561d783a9042e11e493c80050aa9058e48c89051042207c1658ebd0446418c205816302e203722aac47924f649645778b270cba347a24fd1c302d254221d7c2c3042e19d41d4847908fe464454c84d7057e001421f8277075e18ec6b7912f055e127a264d55b018a030c592449f953239442aa43af81aa0b7c15494611e862a647b980e91d490ea624f82bf0586001410b83a90c7649641d7449f857e0b0c0028217075218ec1d78623093e41cc5f9449f857e0b0c24f89530da22c0224fc2bf0586001410b83a90c760ebc24f86cf0da213244a046d1875218ec15f82c3000a085c31183af20e607ac5ab46cfa95e2bba24fc61d05be1b3c48c849f16011b3e3688bb90d9e2d9a368c61d05be127c4a0892d0d9f1974973449fa5e20aa470243af875e266466d8b45187e2ffc5d3816f0c421b5a1d7c3af166e262c619872f17310ebea30865705be1b3c368849f12a20ebc5db449f8cae4bc424f46d1922e4bc457f46cf8552380a24fc93f0d9e24aa1d4c217057e0b0c00283a9093e09dc368923f12820fbc4bd46d195de2c9c32e8976893f0ea433a843f0da2128c25f8ded042e0afc1618005093e1874a8f8775247e2ce443e8aee8eeb547c30e839b131a24644a089530cba4e3c4b7899726a6470c9488e450e621ccc2fa87070e4a16642eb84e48daf197416487c0893f12fc59043a98cea10fc36884a3042e0afc16180050dae304432b8675087e128c25f8217057e0b0c002849f05961dd42f58621217e2cdc1d489168eeb195c3bd85f90eea2cdc1ac898a9823195c25f8c3312a22bfc31086bd0f6a43625eacc11176d1dd635e87b51ba51b5e36b86250c3a195c33a843f0da2128c25f80050d7a34f4a5046d78dae189415f82c312962ec4a6f8af88daf187432b8675087e1b4425184bf057e001436b877521ca38e23bac6d70cea10fc36884a3097e0b0c0028bd505961dd25eac61d0cae24140b790808daf001497f46d18da21b5c00292588da31b5c16180050da22f5457746d18dae187416186d1097e0afc002865d182a30d4a8f9080982b001436b861d0586197435e87b50da212fc60a8b392672246260ac65d0dae187416186d1097e0afc002951f210248fc4c646d785861b4425f8217057e001436b8b219332336c5a28c3f17fe05bc310887d8cba420236bc2c30da212fc0798217057e001432b849f0dae2bfc12e8b208daf21f459b8917267205bc36b487d8596195c310887c893f2fc45db893f15da05bc24f4c11ab12470c57f427793322d145ff8cbb0cba09da368c2c315321b4423d82bf0306085c157806897ab48fc4a04b218cae) (ReplayFast.packedGroup 6 0xb0c027808b023e0a0415c8917120a240c24182c902ea2424173875d0e4a4b5a15cc2bf0586013c0458281023e0ae449f892b0592501c0ba90c512f21d74392847b25ae258215cc66f057e18dc76e4281927224444c5847d032744644b9411f925e241c4a8825d120e38b407fc47d128d030631491e8811703fc060811f23861cd43fd936701fe047c06080050586022c0c98281057211ec8e190cf0eae431416589628573470c86787570e661bd420e957d053b11ec62f428181fe030408f819323861ccc37a808b000a0b0c140957d05390a0606080ff05864ad408f82b923861cd43fd8957124205944ba828111c50ae68e187350ff6417214ed2b52386433c3ab8971083a329a10bc4170bd1064e00282bf0586022c07f811f0182085c23d89430326301210bd2b523861cac8c590ad04ba197485c8c1b128e03dc14e408b81fe047c12e80c1009e001416182bf03de085c6038c271296224423d80f7183a10c48e182db0e561ccc856918b0dea1c5c67684970572048c227840302b6022c5c7421781fe047c12e80c1000a085c1e080f706c2391a1e0c0ff0182013c161895b08f64ad44b9421781fe030408f91c30e56462c02782c3297e0f0410b898c878303fc060811f23861cac8c5825d1276013c0028c5706c22e348f48165273d085e07f80c1023e470c395918b04ba52fc39986f5215a197402790b90246017c633847b042e0f046768cae842f03fc060811f23861cac8c5825d297e42b400282c308f61b2c33a8673068e11d4536856907364d948f4411f842e03fc027811f000a2f8c32d80c108f62f042bb8ed904ef1874956421781fe013c08f80c1256a2f6208fc0ff0182047c10b82c3256a09dc49a4217823e03fc06082bf042d047e07f80c1057e125408f91d5168d047e16180c101fe0afc24a927b125e07bc13984c51766189c2b290b70fe21fe437786df0e4a019e0b580f101de047c09284e7012a00a43be83c500cd131631d82bf0586013c24a892f018218f40c1816b093213061578f24893314247694495800a0b0c02780ff0182125449b8edf0932391c3128940893317e485b87f90e4a35ec4a0449581fe030413bc16f04ee0bb43d28757091f17e48b44277a4f6176c0b7927b0c8a1fe439284c08373523c5e440ff857e013c00282c301fe2b9c56e8ae51dbe09dc3db81b884ef03fc15f8add000a2b94060879b1c4a09dc23d8ae281ff03fc0278005057e03042478af9165205a486b86f50eba525459c448f81fe001415f80c103262bdc6748b3088df176c0da419382d6197430e90d708de1bc437b91d10f7e19142ec84e681ff0b0c002890f009e244448282bf091d03060608005058603fc24a830281ff0b0c02780ff01820af40c982bf15ea33a4593449581fe0b0c02780c1057a064c15f80c5091f241c2628918857b0c2c58f40c18cd219d415f82c3000a013c31e80bd0182064c07f82a9886e1174a5a8353056e060c5698ad10552240c564816f01ee042c7c640ff818202f400282c3057e19d433480ff091e10dc22e94b506a60adc061891a856f520489d89ef0216125214ec2bd056e0a7424c448f857e03fc1618692856f163c610429d8986309207fc0c301fd0a0631385730c7d062e0b7919282ef16048e441658b0205da07fc19304ba197430e804f000a0b0c0f780ff02ca20bc4c682cb0c4a088c75e8d2b20c6132c361829d02921fc43fd8ce70d7a123c3a482b70316161c16980970f9d05961618005009e064c07f82810182131449681650c8a42dc2b48627132605de334867322a6424c284947082cb0b0c0c98005009e03fc262865d0c3a1fc43fc87fb0d7a1c943a492890586013c15f951e81ff20ac416897d130a088c75e84c7053a05940bb80a1221203fa34fc509037513162618ebc87e354141734281850205d406181930cba0fc431387a502ea189c85b87f90e4a4c74260c5dd09cd0fc60ba82c30326197406080bd0c7a187402780050cea19a4245843708ba52d48dd8353098214241f892e12902248a260c969271e169c4c743f18cea10dc22e8353296a0b0c15f804f030600143348509055e4b847b48d1108ce11ac7c68fad09223ea41f8947b23b6247218ec41b23dd0a0602782c3018e064c32e80c1017a0afc33a8669018624944b9843708ba0a041a994b5069a52044b38e17129a4c742d389888503088c4c6427f8b4a4e020c9c04f05860afc064819308f609dc13f80c3127109fe16182bf0192064c23d8277050215dc13f4281818624c213fc6450ff21c940ba80c309ce106c49842778586013c573890515be05bc20d8577213506e66bd8aee832700140c98ae50cb60b0c482804f15ce0afc064861d03721a748f791d1082e106c95e8ae115be4ae457441b985863b6a0c9c2c3000a064c06589370cb6236c2bc93810b4a24f20c9c2c3057e03241618935009e2f640b789e30af248348c940c1857e0b0c06080c9009e064c49c817525aa25020c9c2bf058603040648273009e030c573816f1a1a4b5436741718e925392073c505281d032649780c315b90306314861d000a0afc32e826301ce05c40c9836b215642dcab385ab0fe21fbc3cc873704ee0a0406080cb01922bdc4338af30862485c95c86e9063a06e457d4193857e013c0738171000a098c314861d216e559c3f887ef0ff2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x188c1698998811b013c045800500ce032408f808d17e2030c2aa8cc0811b022c00280670192047c0b7808d01fe04848ca8a2a81ff047c064816501ee022c033808d1c521e643da80fe82cb047c04680cb019205bc045800500ce267c37890a70f363894090d4e917d103fe0b78d7b17fd0236064816f009e022c1618067057e023407f8183055e27b4738805308f62f1a07fc0670192022c002811f01fe28ac126838681ff047c10880c8811b03240b7808b000a019c08f8ca517be03dc0b840678192047c046804f05860afc0f7847d01fe05940c9816f0cb6030c108818301aa3c94152827302421acc71487a10f321b8437b87350f6a019c342412197b6278c24181211779084606183a88327059407f82c308fa032408f819306d60f1408f80c9058611f407f81650422064c0ba80531c52031c982421191b644644714193832638b412e84831261064e241895682cb032407f8005009e0b0c046847d023e0afc0b2897f11ca064c2418958832725c40c180d502ea031c090416581fe11f408f800503262f5c2418c4d02ca28620c9c0ff0192001402782c3011a047c15f80cb02de11f40c180d50906064c185816502422f920c9c0cb02de2efc7908c5e81ff001402782c3011a11f4064811f057e03fc5f18a2512fa327ca7490cf0eae057e0b4919281ff11f407f8bed12722f64065818301aa05a44f3848302422f0207fc19301ee030c24f40c9823e022c027800505860afc33a867301922ec4613894b186603dc23e8c1d090653a406584310e561ccc85686f50e2e33b4681844f0736017c19b83f50be103260648005057e0b0c0458c2d175e2524140811e81930afc045808d019203fc6118c370cb6047c310847b181a15b420d815f1c3a16e461d415f8b4a30ea07fc2bf0586022c06480ff009e001408f847d175a03dc061816b030603540858f1a81ff03fc4a840c983de0afc161811f2232032471287a10f321b843da94070cb6188471487a10e2e1bdc39a86c5018e470c1388067125d047e027800505860afc08f847d02be2bd457b890715f22b740b590b082bf0b0c08f847d009e001415f815f042227044db89bf11ba42c2108c21115ce05bc24182b915bd0846126816905da1d5c37781690436120c108421b96520af486b421182d20ae41088b0682bf0b0c46b82c3009e24440ba8905011a244c12682ed0eaa4184a288918824315d4563411f809e0014161808b057e19d43348673023e2bb448b8b2f01ee2bfc59b816f02be1ed4271840d0836105c5878b1908f62c94218812100be349a0afcaed122e2cbc07b8aff166e05bc3778ce722f6173c49d8dbd017a0aa4592411f809e022c0028b2f04362cda046c08b009e001408f815f166e2cbc046821b89862d12046c08b023e057c576808d000a2cbc07b82bf15fe013c59b816f043615846ab421b95da2bfc1658b4482bf013c04582c3000a047c04682bf02be2edc61680f70436562461182b51a6236f215ad45f187d086e15f808b023e057c5db808d000a30b407b804f186618dc61f821b0b56306424c91ba84370afc5db865d0c4233f436288010e3e45bc69d85951875057e027808b023e02340af82b517e2086c5aa931117fd086e002811f01160ad45f4808d009e2fc40b7821b02be19a45ff846f0e661c946bd446f886e09b412c8e16856b057c027808b0586001408f808d057e0ad40b7846f1e42333a237c08d057e0b0c002804f0116047c0af82b507535384abe42b5856a330210dc15f009e022c002811f011a086c5f88be917be05bc1d4875705da09344f6421ba3861cac39990cf23161bd43ab821b01ee330420e8cce843752fc9328cda82e3559465d415f8186023208fc17102be023408f804f057e086c061831d08fa058c60e431da3861ccc37a816b21ad086e08f808d02e2057c02782c3057e086c15ad1c301ee1cac399918b0dea52fca8f90d684370234061815e82e3057c046811f009e0b0c15f8673056a030c18e857f0cb611f406a8bd90306086c71281690f4205c4798431d8c42196c241816f0afe11f406a81831e620c745de9415043605c43d0431d863a106c23742b581920ad21e0d51d21c50ad68e5830508fa069c19b92691759057e046804f057e057c5738add02de120c56f82b9136d08465848b0502de42c20afc11f011a120c02782bf02be2c24578816f216211f4582415f811a013c00282bf04222be423e816b02bd084615f82c3009e023408f867307820ad42bf91cb08fa084406a8183057a05a477042b5809e023408f82b50783270c0b790b108fa26fa08fc08d009e001415f811f175e2bdc613828193ea120c602816582d6030c8e194132661047e046804f000a0b0c15f8165030605a40618281023e0c2e4f28f2114590a06241867323960c1423e81a7066e49a4626411f80a6047a0b2cb2902de270424182b9160d023600282c3011a239404589830906256415f8949009e25f40ba80530306047e23e80d50606396a046c08b009e0b0c339808d1222262c8e5830508fa069c19b8973061649a2046c28102ca0afc161808b023e02344b082c302ea0ae4476408d858619cc15f808b023e0f04046847d078b238c16d8956811b02343da8799242e0cdc182408d9ba6130c04689408783245c241890911ae0b6e0ba82b9849a106c9084281857e) (ReplayFast.packedGroup 6 0x2f5262bc5b51005306e284838a982b3a648958ebb06f23b0a608d4871d560ddc81646838c4a1a0a40fcad7034e207c19b93b897b700ec5a64bd5822a4ff25d9c5a50b5a2a325d3c11523564ff251cc56908b603341d249c79b6a266a4acc65d0cb229c23f5c2c31b311b861a195708bcf08cc51c45218b5636fa238c039007a051a1c5c34d2ae10cb625d85690b6211bca9e80cd174d0cae25b868d21490aa62d285ab1925045629084790af2045214ccda728ca149a08ac1150aba11fc29041158a4211fc14c85210c7a4e1419582af022a168c33886730b6216cc4ac817b2a86530208ac5210c7a0cac157868d053214242b48523008204549d281b308e20afc32f84ab1b31045614c85690a12148c020863906865204238811505510cae9c285090ad20cac3f5852286570a6407d85090c7214842b4838b06560ca419392d1065a1a8c14a84711ed212ac27684a088e34e142bb89ff140210be88c89e0822b142431c81150dc21a8c591846887170104a40856901f651ec1c581c3056d0e2e238842e853315a48e493b90cca0a641c5833f2902142431c856906ca0adc0e186a2815f02bca3242998c7a0a641578569239216c42d193b90c7214849c294eb12b214247f493b9169a05ec3e485e6853315a49dc91c90cca14244e3838b067e520414c82b68bcf4724338866b0bce14024e3d3850fd7168c3f549598aee48fc46f42998c72070c370823d05311fae2bb92ff14151486290855d08f615e44e385790fd60cdc2908bb30cb216944ac47eb8af215a429585a30a422ecc32c87ea859f16cc1674bbf8a320ada4e3c521176619640d385a5138d2ece2b58a369733196451e49c7a15649644e34a39845a08824acd25917311fae92c90ab0c4e28e22aec5772459148629086390ad20d942ae45218a422ee42b485091fd206c42d994cf086e51eca568523069a0ed40418639047a08e42af45e788c61572290c5090c7215a45d98ceb21d22ee421b85e70a420104a93947b022a25622f3c5690a46199433885e685df0bbc3f54bb38a1215a429293b90cca2ee41a292e104ca2eca5dcc63d09152ece2848353158d2c865908ba78ad2533c29186150c1e18242f34ac99592020a5ccd0ab0bee189c6f18cb4967f2b9c1658af8938f271c2fc86270e6a09ac59f4b8f81c60a825b3c16912992d5e9798224968f520489d4b2d89863162590c5690a56149457dc35313dd2bbe2d3839d25f52ba60d0822095c712ac33b4ae1802e01da27bc4f700ee54b2239c4ad08e52b7632f84390c352b260528032958f10f4a3d499f8c320a5423b4979800a089a4bbcf7701d63aaa4bac297053211ac73f49658c4a130c84e44718c2a11c4a6345e78bce11724adc39b1659256659186e0916f19ec45b82d292a716ac8b6494b8386531a4a3cd19019a008a4a2c65721cd110622094308f3f1e7c6204943848253e24a0c241125924ee20b8c44925f16ec6ec492d858e00722b8c2d129ae130c07b85708d631ac4395492b8586246e03884bd02852466168906123161d8425f8e6501e6489a405c0f712c90076346817b0039152e25e880a837306e45ac81b90a962ea20dcc1b90592523c5bb408d811a0ec2489c1a103d90efe6008417180d0ef61df8913077a0eec7834913a04a0f0c784455b8ab639641dd83c31cad0efe7859033077e409a488c10f02892376087952c9193078c2dc81bf258633da44bc8ad26061552449c2410aa91eae16187aa912335fc9be487d83f6268a1d7c25b075d216e87a87c2905f05a4176482d82d2030c8d3482b85ca0784120912090531df49c0481f9bc617dc85548178b6a4b62405c2c300e251640a2839b269d1efe1638db48f5716d403882268f3f105c627477d8cb2195c638477786a644fc22e46f1a7c63762374c12702f91b860e194408d9f4aec2bb8db10889156e2ad8e548d97387c96646c386e23ff2342c337232d188e34682c122c917c60db856f243d176e2d593808b9f0dc47de45bd895a35d22abc56b0aad163e2d9880c8b0f135c8974561859252ec82c45578c4e16942dc8b608183096c0604555858601c42da822889f30b0c2d9945c85d7483c17544e388b65192263c5a50b721782262c03f27bd125e24b8ec929fa412a24fc6270c52276224cc6170c1a158c11d9220892f46dc64b8ec4892b106c20b8bba88eb098c12e8ad288df16c41a684b923fd113e449826d0bfa180c95444118b7a10442f044458b563bc20cac1c7022b14340ca85248227044c08b81151e59044e00181131ded000608a800088031fec24e43f58472020a1f8c1f11df10f161aa85b123910ea632e85ab1c750ae61b682b8870f16ec40b430b8b2a1e7a15ec43d08b90ae618c82b4856f1eac7e642b5809210248ab42a98cbe186c22384450045086e77685571dde0f0c7c34211a25a020a06cd23901b214a20c9c45b01a905c631080cb23d9059646588c88243100488584f8823f35440ef40ffa1be007c84140c98c1a185c2af408d863e4952045c1a70cf5019e2d58800809f03cc1f84005858619d43348005009e022c08f80c900ce02344c5893f01fe25e40908175017a3c844cc412182ea11ec4b0843708ba24fc8dd94b506a625b415b947912561efc1648749218903fe033808b05861124264808b0586019c046811f127e03248e190cf0eae)) (q (ReplayFast.packedGroup 6 0x1a345714f558b4a4d7a7a1c3431a9d137626e93aa9e4f2fb4791cf1b17dd084e01c82128c0b098c3024d8b817a0af242dcd8b10b61dfa78dd53f261e1dfa15ece2905793c66116823902fe0c42378c6f12af126962d685ab13491e9612687a49e2f16b49f54f158b7235da784c41b082a259a2e9c5d30b3139f678b918e9cdf43849bc41d38052074a61cc61d29421904313932918724e3c66a46e78dce20024c9c61d29421a74320879b0c4e332465a9415132536b6212865b0cba36b45f14b9b973639f4ac54db99e1236e40ba898a8e531ca4731496598ee259463a4db99e1225422e7d1f723b20dec2e74c5d98de31241ce8c5c9107220c712455b80c2493a10dcdb90ab603a410d4de99bd239bc7314eb99d723ed40768f549e1b3c342dd92a09e23197c8ae4b9b97e630d41648b9a9e1b4a2c65c47bb8cae1eea785c5bb19753a2e745946305960b345a54eb5a0aa3ad2784c16b02d230ca571c65f15c539de3158e769e0f1f7426c84768723183430c839108ed3be69ca863e9def05ec125814b003a13bc778c23d1a51052e0a4814b047e43ac29c4eef8b960e3a759c45b01a516be03085ae9bd337a407680eb1e310db6759836d06e20dec81f4eb3a07a3acc1ba903a88834a7422080229b73561c6dc8f569ddb0bd40414eeb87da368c24b4ee78836105450848a3a462228a75acc49082e3192737d4f71cdd0db675a836d1d6d3b7e7738e8c9cd703a47ba4e699cd23b7c7354e6d8a12385c33285229cd739b473544b389664232298ceeb0a6214cc8184eeb9fde14bc7fc4ee79fde0dd47f94e91845a08e41884c159f923bf40fb8fe28d871b0c60a4e8f882a0ce40308f0c982b3a4c747836d1d211b0e361837b06ea3fea361c6c31ffd125e60a84969dbf0dec1b88f849dbb165c2c5836d0b210de676e8edf06fe0de47534edf9d5e0dec8154c1198223b9a3f6c5bb0fd9108e2118edf237a3aaa774c34d0849200e2d888029dcf3abc81a8375205d3b9650a839d14553b8e0f18d769dc315fc86e4edfa3420db47534edda06a3aac1be90269db7106c0b58053018a3b668e784e69da70c54768c22f061d3b3e9528e7a9d8b197c2588d98968f27bc5a34ec186a6033c2de42bda3fa0d3425c85b1296a4de401c82bd2ad201ca75ecb9d29013aee2d58b7e9d3352fc76091c293ab06ac4ea4e879202032c5524e7fa87e1902732d1fd069a55a40d882bc8a97389490b80bd0a95397628285c1281d3966002881e9c9b18f42c24e3b8b761112714c34d0b79378e32c931a9b4319642d286409a9f16c48df953c974b0b449434b638b4a52825a9d4a1171527ae32c85a50e111586714856116c62d4c2ae89db0c8a1fec3a4868117492246a81811c8ac3158471488910aba18a431f87ef0e6e1fc4867811d1c7e23ac72682cd1bc522462b0855d0c5218fc3f890cf1c5236844a74561912238ec2ae86290c7e1fec3a487ef0e6e1fc467390cf1c52047497e855d0ac239349a38d4e8ac326bc2b089ea912338a408e8e3b0aba18a431f87fb0e921fc48678e292592224450f824d287a32e2448c63d0aba18a431f8e3b0fe2433c3fd8749055a396423c88909cb3157471486290c7e38ec3f890cf0ff61d2497e81a70586339c2d9955313d538ee2ae86290c7e1fc48678e2913f238ec53e9347023938ee71489f90aba18a431f87f70dfa1fc4867811d259238f497e8c21017a069c25d94f323fa0cdc1a48c171c76302a72bc61d1cab16949e04e538cb2187434e4e518a124b82726c62925fa43340e4939a9c8f155411587aa94cb16045324891a5fa38f40d380bd11213916347858e912312ec16185b311223da40ae82ed0482452c11982209c77014c20a83849c7354dc4df4e298aba09fe32c827e9c4f19643844e1fa3fa357470dc0cf019a27ba702c1cf201d380e6c694a30171380602994729bdb16942dd8abb250e4dc4a1685e09bc738fc4cb4dc980c237226e9c5a50d39372620a83ce9b7f106c2634b3f967e2ce26dec5b91bb136de1b88eae9b63031406389089b4338fc08e4d838c4255ba4cfc60d133d141e04485068ae716942b94d3f887634fa22ac581276d02be22a80ae8dc3007ca4944338cce10ca21dc50b0dc10d0621d83409ad305246c1814b21d635a26bcc6211bf91a5e2298696974319745d04d778cb238026bac689287535c62d292a69adf18749a44d578afe39320dec5a5037907ae31481ea8aa709042a9469b80ba1a6a2b9c5732941354632e8e3a9a9f0b245384d458b621492239c3b108e534f61b385669a5f17ec32c943f1b92265a198c3310105347e6e293809a33092416949d98b761f6c40994f50bc5207e34795488ad705ec25b8b4d015654b22a5c3370a9515762b585791a3204544ec81151a32327c2ae85790ad215ac68f847b13a6207c4da4d2da6260472693c2d1079134662ae856b0af2346468fc5a5146e4ae45094d198af233d46db4213842601da68ac9a7049227ca688c0cb1a9e55da686c0bd0b792e9e0b584e694cb0d9428493bd174d295e52b8a6489cb35142724cf58cba19644f54cef8862389a674c2d111e5327e32b865917492e9e31b90f08abb2e9c2ae432d869a0cb25abcb5704412f560658e20974f2f542bb85690a123fa40d38ba72709325e15580fa92b712fc4ad4bd58aee2ecc3be8db70aee) (q (ReplayFast.packedGroup 6 0x18f41558ed28d0b169432c8e3087830b44a6b427f836e32d213bc0cb22624acc31f41eb8aba4e0206fc0df0aba09fc1e081eb193e176c2b0855d0d9e09dc4da8acd023a157413b8685148253c456d4685857e16cc7ab8ad108620e743428e3315a91a162d9850902ee06ec3428aca84ef032c13b46cf993e176c2ae861d1252240c48f88d90d9e23cc34e864103564c5a367c561057e16cc7ab892308620e743678e33124d1b3e2d9850902ee06ec48e8685866e4ebca0543c184fe176c06f855d07822d4a2edc5a51d750f061e0855d25ea3e121e0c27f0ac2157431e8929123e249446c85a5082e191447f923d0fe21fdc15f85b304821d3c35583c1098e05dc493427f81be157430e86290c7e474413f8521287e1a7213fc55d0c5218fc3f890cf042e540c2ab82170aba18a431f87f1219e540c8e8861d04fe4cbc475427f842e1574314863f0fe2433ca81856104fe1a348e8825b0c3a4d642ed8901057e16cc571916d1301176e2ae8e2684ff157431480df04fe148473f427f8aba18a431f87f1219e085ca81827f0aaf16942d5896a84ff085c2ae86290c7e1fc486795030fee1aac381825b04fe23844b3896b26b21dfc47c89690b6605dc4aa92cf0b7625ba13fc2170aba18a431f87f1219e540c13f956711d509fe10b855d0c5218fc3f887990d0a1574314863f0fe2433ca8191d104fe142448481bb10521b3c19c884284ff394c4c4898f082e4d544cb4217823a16942ae862923e219020f5cb790b562d4a0e7c6450fe21e647bd897a82db10540b040df81be0d2448484790aba18f42ed81bb0c2a183c304819f039e1bf412086450fe21fdc86786ab03d6155c0b6827f16fe3e0410b416d82da2df22abcad50aae04720f5c6450fee1aac3f890cf107e21044c385a51e36085c0f58968930f3dfc4a1c5ab042d21060f589871e36262241fc27f0239073e06f8349121211e42ae86450fe21fdc0e786ab107e21044e88d8313b521062ae80df0692242423c86450fe2073c3fb86ab107e433c7c093ad03d623aa41fc9bd023a36f44e245db8aba11e406f834911fe18a431f87f10bb62104339866b0ac218f441f8f190df924262c093b891ff2a6c30e86450fe223fc4848fcd14c2360c52d49099482378c08e48ff933a378c4ed484181be05dc1a485290c2a183c304819f08f2157431e86290c7e1fc42ed86fd107f0904314863f0fee1aac3f88a9b0d9e3f047e685e9082e07ac47c46fd8556452a367c61d0d9e3f3455a8d83152d1b3e58a956f0239176e8678629153618747d08e3d0c8202f432d86591f45073e4e186cf142105b66c18b9682c318f42ed40df91fe16cc2b082bf0c7a4b4c1a9956b04660cdc23c842502c2157432287f70dfa037c0b68b7d16d2073c2d28b7e82db037c2ae86450fee1bf447f85b30ac20afc31e92d306a655ac119833708f210940b68161107e242442081cf88360e1491e81d5039e3f2a484c9090b4a311a484c55d0c8a1fc486792fd0fee1bf431e85b325a60cdc212841b070a00440ea81cb1fe63fec7f3483f8c52037c23c95671919037e2ae86450fe21d3c47f85b30ac20afc0b0847901be20fc2d588290c8a1fdc35587f10e9e18f420983c1048217a241fc63d16de105441f48438c8a1fdc37e8e0081bf16ac0b680df10831df497340df8c7a23fc0b685b325a6157432287f10b561fdc37e90cf066e058431492fd082a037ca7c416d82c2158447f82bf08f205b45668ad31596417c20987f10e9e16cc2ae863d107f16ac91e8241078105b62ae86290c7e1fdc37e847902c223fc2d9863d25a60cdc0b689091e1235320b6c16d0aba18a431f87f90e4a4e4c5d345db92860f06114822100be08cc1e793f303a105b62ae86290c7e11e40b088ff0ac20afc58a87f70d561fc43a785b30aba18f47da8fcf247a090408e82290442131c02f823316660f3c0e8833714e9058647f83c1107e07bc23c856105c215742ed8ee70c8a3e743fb87f913a2210c46c88410d561c942d59479265637642f4816102da102c87145db8efa176c4fe4f9d8aba18a431f87f70d560f0441f8f9d0482284c7e1926713f93f0e2ae86290c7e1fdc35582169f3b18a41e0825b08f223fc2d98561057e08a402f8a131f3a53744704f9d8aba18a431f87f10e9e433c8e8861d1c7a360c414916d017a3b9c7d18337079d20fe23c855d13ae2844314863f0fe21b3e6c18a30878311e447f81ef0ac20b842ae89c3107a20fc4dd88d7136a26f432286290ff21c94a3c816102da19143fc8725082616ac91e83c10d9d23fe2ae847915363e747e1842511fd3e767e18f9d0b5a3f32357c6290d5e4d1a7fdc45705f93f3e20a9393161123fe47f8829083618f49c082ab1c1923fe23c923f11fd3f360d58ad69f8715747e0d2f71f093ed62d58b149f4716f45144f9d8aba11e47ce4fa1a3e23e827cec63d055626947ce4fa19336482c4de4f9d884a4e044148ee71c193e662d982289f0f2c4420a8b1a9f0b47c49c04473863e11ca5ccd4a117324e027c0c5a50b563dfe08e896b1c7e2dfa6e4c61d0d7a528432c8c9a92f71e643a7861d0d7a52842fd877d08962aa44bd8dc918fd3dee9bf85ab0b5a23e45568a469eef319c20a8c909ee7197449b4f6f8cea08a22cdcf0d0a42166c5c48cb1281e287a7afcce515d5149e2c285269eaf) (ReplayFast.packedGroup 6 0x376a203cfef080e3fd25a9c1150ec52d0e2e385bf0a992b860238ae095f717dca894aef91fe1a72571c2c701052b860c687ce95ab0b0c2da8071097a52aa089c1131f1e044c6f38f1e95a316cc34c4acd82fe0c3a54cd153004606c469f4a978b6606c40378aea94eb160c8cd43c18c7652041e0802282cf038c0b34a5b8b6606c41a992d2948316cc28681af0a5110f630a9281087928e626190c31c49276e32f84af102d27366bd90c11c490d0631d83408f0b18ac3c249af84ce4a524cec56d06a9264e2d68a50930f0574a3c497b8a0a35da07bc0cb1a6203da4b7c5ad1add25a621c896892d70d346a749698cbe4c8c9a8495b8f62256ca85496783ee40224acc5ad0ade16fc4ac49658b5a25666f293f492ab187c3108b04924f2bec37e49258a2a1bf248fc5a50b5a29f215bc5230a4a010415b43f3897a16c4a5540d98b620fcc06c866728b523fe2d685a5135d23e61a18351290123ce4ca80cb196d1e9e6c680b9066e0e6c3d3434184ce534a18fc31f06810c5633586730629131625d80cf098a54e23ecc7d919ed065e32b819691bb16ec08e48438daa2cd2420c3970732363229ed1c31ac6540227bc4f70a7a043a414d2fd023903de07b8df29017196c7b948098cae1a720d2c511034900ce32f907d0106029401991030ed11db632c8aee8e5b16ac9b746978cba202a30cc0cd0d2d166e2d29356874f0dbc1d34587819e28e2239c2e116cd10462d2841086070444181444584b609744e643558b7e11120e7c23d062107161608f1081bf18f406f81cf0552166c0e28509250206ec1a2948128fa39420e2c2a90a12166c0dd85b302ee037c00286390d3200ec30c835504420c9c11881c50acd0c961618ec485530c94154859b08e60d243b643c181c61cb2154c3c1064a073c31e868f0552166c25d85b30586161429342a98c7a0f040e7855d064a1a3c2c382c31d8a19143f88799269616cc9c082a90c4e202419b92d29013148490b95670b5632121e0c47908fe0f023f4c6250c810f06192855d0c7a161c2d992d30b661fa416184b7212a51941e089108fd30b0c2d984b7106a3b1427e92d301ae363c0a34325864a11ec40481cf0aba0c943f4863d0d1e19143f88dc90c8a1fdc35585a315360aa400295491052326c6488dbf189520a62d28c8d188e46c464247e99012073c2ae86450ff21c942d588291082547c3f48c389083195c61c480988f20c923f4c65928f233623cfc60f0a510c962ae879f06490a3631d84ab1b960a323cfc5211daa0aa413b86270b56559c4b541cf839e11ec23946fd8c2a386ca9c44738aba11ca192c3252702528469746af86a60d145a3453d95c20cca239cdc508e513de0bd84b7058213da239d3810a424c4c76a41cf839e09542cd41cf81be073c284863908e60b042cd85b3044208a40dd806b0c320d14119948115ba4cfc35784250a7a1bf407d913a8dfb0c1c17a80830b1d14f6296913b09de14f4053824b0b12165c02e814b07f24c9a357c2350039186631c8355064e08cc11b856688e7073c284859b0b660afc1148ce503750d8e23985bc834b09940d242178882008c30c836708ed073e06f863d039e085c160859b0b660884114806b0eda0d14a4082330b0a3fa43048363046a2e3a10bc63d0b3616cc10b459b8aba161e54d8d1e8a4f149430786768897527c04143c18b0a4b4c01d94cc842f3d7c96941cf977218f40e782170b0a4b4c2d180df0c460074144855d03a22e62199c17b096e15ac46e430981c60a3210bc21706124d2c2d1855d13250c2631e81cf0a4e182410b867106662a64146c4ab0b0d085e0e78e4d0a55073e06f9095039e0b0425b862302f60074a048283051a519486f8bdb1011073e0e785b31ebd073e19b855d039d037e06f85db193e07aa0b6c5a51085037e6e280df0c521574509864082c30924aa540df8612037c2b082c102da085c314855d0c7e1fc43f7874f20c2166c2d9934b0eda0d2422581611c624d2c31485a511e6326c1e08c848897037c10b816d089615742cd86290eda0d2435785b30ac20b0431e822104661bf23b6c4bb0376386ca7941618b56105c0b046af84821abc6488bcf174a3232357c5ab247a2d847bb84150b76318a2cdca9b0d5e256471a444b88f205b6420816d03761424281855d0c5218fc3fb87030fe243d418485b301be0b0c9a5844b0a42166c78681e125de2d82225c55d0c5218fc3f8861d042e096c420816d0376140c3f48509061210c42258c851e36320a0b6c3370612037c2b088410b66085ca4f855d0c5218fc3f787370eda0cac9a5816d2392454c2e581c70f3e14847868b611fc20724802479f8c5218fc3fb87030fe21e6490b844b19061dfc642444b8c52510a0b6c55d0c7e1fc43a785b301be0b0c225852111f205dc0b68c4118fe31dc20d896482db05840b6879e91f318f41cb858488970cdc2ae863f0fe243d43cc85b301be0b0c22592170bfe23e46428c89157655445a148f9a696510a3b6c083058e4e6c07d91850e7e13ba1b1c5b313de01ac5754309842e157406f884109620b0c76285b30ac20c246e286290c7e1fc467391df017a0d8c07988f90eda38c4ab385ab193523e66e288f39c62559c421c5ab17a10c261618309044208cc18483072295210610b86291c6e085c54d895925cd1b3e0bd868d0582)))) (q (q (ReplayFast.packedGroup 6 0x2142e2858905660fec83841fd84760ac20a5d1a50645026632f86670a3e0fb484891a5220e167411e86a90472052c6f88df71b3a35a46f78dc10a76026415c414b84ea1aa20a4c14b0495025e8d290fb01063c4c02884ef0496029c11e8149012e0ac411c8595080a2b842c441bb858601c424f83f3093e22b4161891b015601c40fe81bb0cc6127c45682c3123602ac038835918620d0c40794591aca45121acc22b0aa906ee331849f115a0b0c48d80ab0c161834304928306b234fc0dd8647068e50c42c24359893e0d620fec1fd0f55127e24f84e50042007c00d84fb1c05139624f8071058616cc27284ff2226526a272c0710b66419424f82c30b66338c78884f1289630c434c449f830202e605c8e470a3e363424f817b108210b224fce4706b301c416188ad123602ac0fecc31101e043a05cc0710b662bac21d82c3153202e445680ab123502e605c8255224102e60ae807108762a642b584bd058616cc0f08207046a08cca4d813f102e0c1c80a80b9076e1d8c082944b028a12fc1a087dd03fa4b2c24541fd881a0f4421685232572140c0fe8a3b147e293c4ee41fd893e1574272901f13ad02e605c9459068e10b2040c08117ed07e61ce838683eb0b0c045c6210cba16ac03387c10cc2462c0ae8cb2809f013c05e91c30e56433c8c5875710561ff2027c4bd00e20b0c456814502ba013a040ccdf167a0d6461b82cb03ea09040fc867b1bf2020439a90cf214e078407987570116334c6358c951a7a44840fe41f983ea0d6461b8d3d03f207f61248abc83f30d6461b82cb03f21ff40fa918b034e0904310865d0aaa019c64a41f9834e07d412081e103e22af469e82c30b6608820fac359186e0b2c17287490c420d6461b82cb0cba0b9445b8757034e339c3fe81e10cc207e455e81f50f5634f2045c359186e188432e82d3083a2644330808b1bf207f455e82c3198e07d62d58c948117168c1ac8c3705a609040f081f5157a0b0c66382210116325432e8b3d0c421cd433085a719b931ae59e86210b5645b46354d3d86b230dc1658b3d105a2642663d49505a60574120891b0aaa03cc766444f8c3e113a659c7350a7931ae8c88cc6973f12e4732435986b22fda465c5a50c5a130c850480582d627321accb3d19be188432e8359173e33742d2862d05a2232c87347cfaafe535a07ec62d01f91e3685c85a31e210d665fb865d167a18841ac91c3214e1a742d28cdc86b3337c05e955919660d6425d843708ba1e3466987cf198e2cf431084c3100a0d3464a480597ee197439647cf8f1a334c05e955919662fdc59e86210cba16f419b87cf192a201402f847b18d6104c2d59126900b02f4aac8cb306b212ec1608145020a16f432f86ae8f9f02f4aac8e2919651e36aac847919650d664c88b3d17ee097466e865d0b4a0d62393c6210cb235dc30090b88a9f195c99044718a52199430d43f58b4a16ac62340bb8c2a185c05d42d7803220120dcc4710365011e12e82631369000607d81b90036007c01082d7008e172c591823d046e151c0c8808300a2437ca51823f04623b74277955f09a656bc000824a808f0b5c0dc801b0cbe183c303801f0042011c05286552122528c2e285671dba162c1b783f4808f0b5c2c482b1008e06e4277854f0106029c16f823505ea1014028954d0496460c0c6859521d2052c0f787ce8a9f0ac432f860f0c0e006c00f80212122528c2b38edd0baa0fd63c684ce85af06e400d865f003e0084119822d047201442778191010608ec8c3839b2122528c86f83b30562171476e858b047e0ee402484092abe054c8ee84d2837319a432f8663062e007c010855f05ae08cc0e3823b045a08e42a780510a5a0ac427783f50322164402d85d7230e06e486f8597056a3a4411f907d0e4d0b5e00f85891a7a08f411b819100a2437c11f82b301ca0b5c5a44d3d8c1e181c1588d3d2461157e3078607099e353459182b10abe48c26a6c22d09de08ec2ea82b09a8b18f47a180de9a8316b49fa4d318cc24c5432048d1834e353a40ac63111a11d860c18f2484fb18b413e88150ec10c76061831c83bb15bc12381b703ba4d1a249c2d1092533de12381fe81fb03f41688d40996b351406f43a18b4a15749f641ff835607fc1d0948c858b04cc1624c9b8e921cd43a08e98990b2c4433d8bc898ff31cc60682cb178d30e6a658af0986306c40d78022929b0a9431a82ae88e72534239816b18612f6e2bf8fe8825f04ec09789ae9773010401d8698974b2e941b7837d1ce9281612688b6928f188432e85a50b760e1c6fe88011026462c3438491297d210e2bd8fd88ec701c440784391cca55a44a345e18d1a2e622a4c62123d90fe63bf95551c790eee1dd94390745004e1fc8bb9140e210c2b483f9141214b42d28a0b093a16ec9f687f71f62425c3b186ab0a8e15240ad85e11f4e3e5c1fe809b0025210e1fc8a090aba3eba1fcc3f911be11f461c89fe87f3120450291990d160fe45ed83b903de01c477a8e711086164a61cc0c501aa3c92502c57f14092f6e5ed89f0940b281450585bf0b963ec25edc257134609247cd4bd1a8b6369a5dcc58524563eba1fcca0313fa109420b8faa87770fe41dd877889bb087426e4ba59f6e0ddc7394b998b6241a25cbcf2d1cf203a47b642a985522e3e1a6953c96cf47f41544b618cda) (q (ReplayFast.packedGroup 6 0x19dc0aa80431fda00ec3de83eb117e01dc0e9820f0d6e566c7f14043805a02447cb81291f2204c479b8e8d09da3fd40aa84fd09b6009c018840d1dbe01647f7804300c63fc424883ba80c7370c0488f97005a04e409b86771d1a02540988f3702523e44050811100623fbc1fd804907ba494426e8fe322961e041178fea808702541fd9204806300b420680911f2e370c746803100863cdc2368131223e16d403183db2439018e88f8037026211b413c83128087010c7464031805a02447cb80311e6e010e07483b6806304c40c9402d80c600b47b880451dfa023c0488f971d1a03a479b822f1fd600c40be81810dd204442768f911fea028c021403180623fb4031802d1ee23a340748f37045e116c01f80850486036a042c06301223e5c0168f711d1a03a479b822f1fd6011477e808f02fe04440938f91014602147fa804387fa010a042c08f08c63fbc1fd8042805b11ac77e802d00c609d40478fef00921f7479b8d7f1f22045c072809d045e3fac021c781015100b677e80311fda018c04380bb02223cdc016808f00ae1034746804308d6119c7f78edf1fea101c5fa8ff1065208ac1178feb010a056c020874d182a369205dcf37068209cc0488f9702fa0b8417c8feb020e3e4408b8d85015308ac7f14087806201fc7f64063881a02ec7b8806308d63b7a031c0a902223bf474680251fca018c7e4914b010e1b54acb40638152044477e80311fda3a340128fe5011e010428f83590d6a45d4283815700c502ee05481111dfa00c47f68e8d004a3f9404780911f2e03a479b803f026602ec7fb901506fe565c35a9175010e141c0318fc902af3f8c0f7885c81770d0c1cb840d1dbe3f9477e851f0a363f248a5822910f902a60188fed1d1a3f9477e840d0bae177c7fc8ff7031e3fbc76f839701523dc40748f371d660ee428f83ac81530e5c0488f9702fe01fc79b8479017501fe05484e280630c8c77e8031045e3fac13a8e8d0086023c02b82fb02221fd435d874b045608c43a6807f1fc63fe40ab81531fea0c2c7b88f9121de3fc217dc0911f2e08bc7f582751d1a010c1e1808f00ae0c843c987911b7608ac118874d00fe3f8c7fc815702a63fd41858f711f220bec7f843218ef2136c0bf40319d1a3bf47f283210ece3a347f28efd00620c861e186bf0b26175c0f983211ff100c67f28e8d078600c48aa86b706b22cec7f785d71ff23a5c18b833c85731b6c078427587fe08c47fc40919d1a0574ac2846b07da057413a80ed1e6e56147c884071fde3fd40a780910152016415c43ed82ba09d42038ff5029e03b479b95850122450c77e8fef00ae02a415cc04309c60ae47f6915b07cb45543ff43b788d63dc21d6cfe51f92074c36a914883a73a348a581d31f910d665a08b348687063c7f285d71ff10c8e1bd8e8c864308dc7f142b988d602a427190f284eb119cac2424b9fea119c7b8421f8a3e452a106c7571fa1081e31782cd0b7e4d6a0fec5cb207106c60a281e119f506b6164804e835329048a985832749067e0d38892832316c431a865f060a142447c93c2816301342d98677005206c48a980b10a12148c1f484411b0e0954aa240b1817a11bc0dd85b3009a19dc2578b99017610ec54c81910a4602c41f28369092d02ee6d8895701862c12058cd9f0a9a16e42e5854d033e3c3c7659049017602c40d440bb817a02ec7ca846708d6045c829904d06e2548a0c8c1bb017a11bc2a6819f1b3e16e4026843b153200a428c81910b96110c30d80b31d9606a60748f8a833f15bc2b68db10295064602680bd08de2e64319848a805316cc02681bb239254f45c780290a9a367c32c80050cee179c1f4822703c2172c5a185a5037e0e3c383820b0d41052e47180c3137d00a6a9e85b3009a00a415f867707d22baa014c5b3009a10ec7f491c92a7a0da40dd8b8f01aa0cdc3048615029609cc0c8953d0b66472479a8e63033e3cd4731802903de3d740d48f3b030e06b437d9115243619f47b382371e7906a611d821f1ece0f8c3949230833f07540e58f41045a3cea0c8c1910af615bc5448c511786079c5854191841633d40c881a9033e28742b689fe8353237c2b688e8833f079c2289285023906464f0856d13d1052e06a819f054a15847ef865313da272451d8a2111da011c2d28d10813316946bb40978596251a042d4810f11013630781bb0b66013421d8fe90a4602148d283e309de165c2ef84ce810b197c1db8ac8809b199c32f81bb077216cc0f7808504660134103851f041a08d411b8a6d07ee0e6c848840d0b8a45442c58f1309de134c158840900620eb46c4404d810a19a4309860f0c0e18442d984710686013458b8228809b197c02683e30412020c2cb84ef0bae44b2042c60f250619a432f81bb0b6602141138cf10642013405240858cd2199c32f860f0c0e06ec2d9851f010a0894536823121220ac42c8822d1e26014411785890ace064429d82b322bd021628f865f03760ee40f78085012e43ec83e80830b163c4c02880a70b8608f411c831b0a8a1aa42c484eb0f05025e0dd91a50b66199c28f81ef07da025c0fe865f212245441cd8f1300a213bc2cb85c5224a162415883fb031a08f40c882b302a606a204bc1bb029502160a481bb0b6607bc04b80990cbe199c28f83ed21220e6c0a581fd22a23c4c02881910b2e) (ReplayFast.packedGroup 6 0x6ec5e784150b56065c5f940d395ce034c49c81a7044e2fc4129822a81a70864047893901962f042d985b104f229bc5e780d3290a10947474279927208640478bc10b6616c45378bcf084a018419c84150006445c7ac42539782472c5f6857513cd08ae10c808f1272032c5e0822b04a6279c13ac0531cc5094e49c822717e2086404780cb045619444f38bc10497014c72f422f8ca23d2a115c21901a9089e10c808f0aba09dc573421988fa2fc410c81a712d6037a10cc22715ce11f45f88bc113ce15f410c8bed0c4e18fc3f890cf045609c405e8ae708fa2fc45e089e70afa08645f686270c7e1fc45f782bd1b062f3a115c1bb179e11f45f88bc113ce15f410c8bed0c4e18fc3fb86ab06aa2fca113c47d17e22f044f3821917da29bc123857d0c4e18fc3fb870d00a6077a10cc47d17e22f044f3857d0c8a1fc48678ae708fa2fc45e089e70afa191423e8bf10a1206c40d382190c7218748e8826b04e217f412c80bd15ba2f8c4a98d4b179e2e7c537421988fa2fc45e089e70afa2d3c314863f0fe2433c1138bed0a1208640d8422788fa089a114ce9d0ca23a82113c9e717e23c8c5a7421f969e14b410f8f2717e1087e5a7847d011e031c1fc8bee843b031c36591968433069c97e8ae6841f29440638aa68413311c5dd8a8319ee2c0a0edc693120d074e7df8fbb06e239ea0e8c4170c424f145fd895b04ba0cdc68690b8837f030c4c541b19aba037a0ced47b0549063e126954e82fb1b5c08e41578196113a0aac2ab0506364a0a9c03d0ec904e6a528524826f38147524079a11e17b403c413387160d3437e4117818a030c56741078b4a16ec8fa40db836e001a05dc9691ab902a6218854a812b12f4161807103621eaa048c1150121023e58f808f1546286c3108087183a2f6432e8095049a20b483d89730b56013c63b409597b2021c60e82cb195d024e3ef878a810f1884049808723362afc53a85691952313c657809518ee16ac20a8196812b024c0478aa3010e0a8c53a8c4f143606ec4b980d500a6030c72f4093963e023c5518b851436024ca4e80870906313c02980a90352071c04a40a994362e140478aa31956024c65481bb12e6030c1fc409598ee313c21284151d25024e0498087011e2a8c04a85b301430c148e58d5700821f8204aca1b0126313c2bd8095010e18c40478aa30b6a0c148e5857f010e1a2c0478aa3009a313c15f8a1b00a602c4013c0271cc502761c48d56812b2e1450d8c1d049a025458f808f154616cc04387f304b6069c17291cb0eb232a4a4e873b0e0102561668cae8127120c043ccad0aba021a048cb53093a1fec3a48d48810f32ac2d28086811f32ac5ec8b1f19ee286a044c6210339021ea508cae810b16942d68ab480fb1f6c6a040798b52078c131849280e7172406f848300f211ec510861f1476299404085b90a0a01cc4d894db1dc627b203cca650b92037c241816500fa172c03c407d846208b41c7407980f201f476581d51fc101f60ed81d71d1101e680d8ea303b23f6a039c4830b92037c8a980050d823fa42d9833706960d2488d85030a1202042f3807900be01f4ab586e100e6536c51d8a151dca16e46cb859880fb017ca6d81e10412074451d8a15037e1f4438983cd079e0e6c7728417106a28ca03cc5b3000a3fa428485e701be140ca6d822703c201cc510861f14763c54040407382ca3bba032c5b312f1018e339866b1da20c52024c0051f31010e2df85bb146d00c6511827f171500b62ab890b1aa224ca013c51917a100961189562800f00b47f980911f2e13ec0bf80911f2e00b47f984fb085a00b47f983931fda0e347f7831907323fdc1b5811101223e5c27d80071dfa3a340448057004a0d647f2822f004e3fac7c88231024e3fe479b83a701d2056c1254025800e3bf47468025011200b47f986b522ea01941dc842a804f3fbc0038efd1d1a022402b822f1fd608c40a98ff90a620ad2003ce8d005a3fcc01383d51fe20f9c1dc80911f2e00c40948f9102623cdc05081390222370c0748f712312021c23383011fea3f9420184910126001a013c043005a3fcc21280911f2e00c40988f371d1a03a47b8802d1fe646242338ff508520e647fb802704620be41098ff90a6249847f58fdf0a69009e0168ff301223e5c01881311e6e3a34214839906d603a47b88467080e04a47c88087004e01647f2901501264812021c0911f2e00b427d8ff2806300b47f980911f2e13ec0bf402d805a010c0488f9709ea05fa016c04300623fbc1fd802d081a02447cb808509b605f40248edf00fa018c02180911f2e02140be804900fa1a341708dc3005a00c47f781ef243a087410c8fe52296094c0e94049810a136c02180311fde0fec016840d1d1a3b7c04a804900c701e403983b9007610847f683e50f2901266e180911f2e00b402180851d1a025434682e100623fbc1fd8049043a48747e4820f0432018a042c0911f2e05fc021c0311fde0fec024802d081a02447cb8131025204e479b8f911d1a3b7c04a80e9004e3dc40218181010e02147f6831906b60164352408782aa119c7fa408585c23a3404a80591b86021418095ab043e4052042c03b0f7a0fac7e48dd7117e083c031cfe5229654947f14043805a02447cb8e8d012a04a47c88137027200c47f783fb0092370c27684fd1fea))) (q (ReplayFast.packedGroup 6 0x1344014399849a0e82173c2d12741052e0a580c5018e235a128c51528b5036632b86bd10261d5c34e873b059a153c173825101b10e5e25b87ea8727069c05e91fd01bd0e4606f8b8f17f211ec2c241d3974a074a1c7ce2b1c790e36288894a871314245ed438382a254ba10bc637042d0d6e2d289d886b33bdc311435586d63baa1a1c5a7078d0d062d68d04864716943f6431381864cda171c57f277109ee2d682e2844f09043824013802627c41138a0b05962782009c9bb00260c543be868b058211f44f089ff04ba38b4063878d1401089e18a827b1376004c0638313140212c411384bf141627848e191310d610c4e21789ba844f26ec687822713c109ee23e89fe8003197c00094c480270d044f888df0686280c0b78323062a1df423e818313fe004c32889bb04f6168c189852a8687120418a4341862a120446f89bb068227fc0658a0b062a1df45018805140209ec1a189db0b5627f21a1c5ad13450c8e46f89bb034e1df41a0832313fd0d0623e831486470c8c0b8433d8b4e0ca630e8d30864716945034315941215745048a0b093a474430e877d1ba6281a189c3370b4a257c62981e717890b962d685ab151e06ec62442b58b5a2a42154cb77055215a415a8b6906262dd406f849d0fe2433c17243138b5615a4310857f16e212045b78417032d0ad62b489cf0c420ad448e83130afe2dc42df832314b20c545ac824d16e616943ef88bc864718843be8964862b1a2c15f804d10062dac065832286270ad448e856916ea161424e85090fe2474486787990626069c6a781b1066e4ba45b54313923a18843be8271017a032c5b58b9f1a96296215ac315139d0aa65bb89cf056a2dd415586250af238bc3f890cf0552037c172c1a70cf62d22154c2a9037604cc52c8b6b03564c7a154c91d01863d3c13880d5034e306c15442b596ee273c3be82b505ca0c4c18a891d01860c8c1908a588647276c02682bf16da315c5cc8b6b100a2dba190c6211a9606ac94f4315837629645a48cf716e50c4e4e782e516ee0a9440a8b710b7e15bc0fe42e58c421df4345868916b22dbc0ba91930eae1af42d28b72856b273c310877d16d216ac15a868b0d122d645b7817507050ad65b485ab0efa0ad448e80c3217209745a442b596d2273c15a8a59035616ac6a88b48856b1884192855f16da163c4a993d316d509fe08a849c81b3096c8688d81161a4264205814f23c102c608e80b104f2036455f82b5166d036603c80b10b4a196413c82bf166616e44e1856f01b22cdc34582a31672172c3158e130d7a276206ccb33138615bc313827e8163270c0588b3715a618a434240b180f216cc23e80b11386036404ec305013a028206ccb330b720b9423e8079016206a456981b70ade071c06c42e588fa01e405881a9162a2b4c2bf85831666071c7e78425138616e40db85cb200502c623e808f0c3e09e4569865900f2276c59489c3086202c42b4857f166614142dc862f0c0a009a058c079138616cc569915301620c1459981c70b7206dc2b780d8816301e48a982e5073611f413c89c315a60d1c584857b01622ccc0e385b9036e03662e5900481631a2c026881707d20f7c1a380b9057e18c428480d9016209d2172c2790d1601e44e1804d102e02e423e8ad3057e0b9442d834707be0f5c1f48b33161218c4284857f0af603640588f6085cb01e42d98ad3060a2ccc42d89c284f32be408e8b39138609341d08b37090609e4599811d15f2270c1268b3907422cdc2bf86310a120b9458a8b091f9e10942bd802520310c2e0748f8885f717ac9ad42e585ca270a054c79922f602a2172c2e504f22ccc2bd92b916110b9659c811d0b76169457c82e5167e0d72172d46915f109e613c856f138509e62968279166e44f43f7906116720b9457c427996722be413c82e5a8a2009a13cc81308fa023c59c865702f901f631785bf05f501e603e82e5166e0c2c57c8279149a04740138abf15a611d403c8b3880fb09e452689c3023a2ccc2b7802709aa43d403e430b949a270c08e830b166615bc46480268617270c1728b37061615ec2418b0886170474526827913860b9459b857f05c2095c12386591bf6259213cc27902390bee16687d885f315d40298e9485cb293408e85a924b22ce215aced5022a2ce424e82b50fe109fe013863f0fe23b5413f42b5804e09fe30e8dfc84f316ec59c42538c4208ae2d686c4844f03cc5a8421f8722161210ccde905163ae208fc43b1531034e12381ab023e4d62013c0d317e2120c01340d381a611ec01340d3811e4c4c57340278432023c5e080d3004e2fc42bb8ae704ee24e456b85ab0b5a2f3c0dd8a6e804f034c10c808f1782089c4f3802714de091c02981df0e16433c9e68ae6804f279c1138219011e2f042d9821f0c6215fc8e5830515ce014c06384cf004d087e1158bb115ce0afc3458bed13ce089c0698219011e2f0402980c7043e18d4151919b17e616fc1298241061a44b47418e5f0a2e2f42129c219011e2b9c0638bc100a6034c0ef8e5f0e1e03543f281bb06aa2f3a115c9e7044e034c5e0824d00a6077c387870d0fca1d6c417893903762f3c2d58842844f089c5e040d39782034c113c57b13cd034e57380d3034e089c5f6850913ce06ac5378bdb0376037c5f8422795ce034c4f38219011e187c5e081ab14de) (q (ReplayFast.packedGroup 6 0x2960528155026223540528155026222ec02c805d1a76130c467805d118d04c60e881450262017402c81851a7611f445941858f5a1d044388184828b080402c805d00b633b485787a9066e1c1c0a2811d10ea168418282ba83a321b423e88ab018e22040c6cd5b10e1055605288c3116a11f40588087028b031c69940a5816e1a2c052888b0cae05140aa818588fa21fa0aac86500b2015c6cd8201038a208a0a2c5ad0b56214c4ed887a814b1a2c02c8057028a08040e280a5016220842418869018a10a41748122814b016402b805b10e21d143a386ff0dea340c418889d19fa16b4052414580ba016c09888710e8a1c1c23e88af1aa622ca098c47d10d504ae42587448253017402b805b1a36351c6a940b790e6188446a865700ba016c68088ce814b209c4ed881c80df188496e4065a49a5032024c3f7016100b6005847d005a01bc02484bb000a01940a2807108f610dca9c814108f211f405285b30a12109407d830125c202dc05981291d6a0a3a094c0df0a3e15747578f4f01d23de2052c47d014901be23e800b055601bc02484bb000a01940a2807108f6050423c847d001616cc212858501f6454c18081c7202a004c7738c11022711ac147402d855a03ec016410da14216ec2fa8d7080cb16cc0248005086e131406689ef08b60194066847d086e001402484c508f6002c5208523004609a49e48584816f002c00284370c6e4b84134819915d10196024847b001610dc23c845b0cbe181c783858b047e197c088835708d6118c84885c50a721da4a2c8383084e1bac2cb81850745012623e804902560334067800b086e029405b8637244a03ec97082690332068403240b7822602940248127001635fc23d80b70219044e23c847b085902de23d80b70b0a02941bc410d8b96228a05bc45b0091029600582aa809310dca9c834508f601bc21b953908fa11e40058d7f037602942128049035e30c428f8519016e0aac07d92e108d2071c6089015002501262d9800500920884094823503c9042e73e8b96814b12ec23e800b055603ec2d983011ed101be005856108fa0ab416f93f11c0e00b623e84791c8900ae1388ed4801700b423d802b0b66002c07186af0149002e00285b3001600b4015806f0c76042c22b8d990bce0bdc150410b88f600ac2d980a588fa4b4a015c00b005a44ec28c850b014a00ac2de8c31021626ba052c5190df900ae037847b08fa0abc005802d2276146423c8517086e4b8c2d9863b000a1e3c22c8dd505de0a842e58233042a2d5c1aa9231245600aa037c47b001600b489d850d0a1611f452d83c0805b03ec23c847d00de020c026802d1592029423684ef00eb0524778406f80de11ec026865f0b6611f41da8585258101be23c804d0cbe11f429683b301f609cc041828b051214e42c4802d21fa08fc11a95a7031a0142016c0fb0106029c32a84ef051614e402e865f04e614dc04f82af05ea05248c19133080613642e1400b88fa11ec30b82170b66148c940806f08f2099c30980050b0a002c5a383670876207c1d9400b842e185c2d9852908f6148c2c2852d250215a40d3806f08f204c413382590c2610dc0169539017a2d1c6e2836708760ecc00580751d6a536c086826f0e621aac9d38c9903a2335a086d4db1d6a109408e8b0f139216ec0298d171c3901d632287f1219e09bc058811d2726041a005c42504b201d432287f10fee433c3558c8504de108c2e780b1023a0a1c142828302e6104473486c300160db203ad4db168a35445ff402d842e185c2d9852908f6148c9408569034e01bc23c813104ce0964002843706c60344086845d0cda01d401683d280eb19b40aa8b60805b090403a81130c8a18943f887f7219e1aac227859b12860474a6e802c8227109475a811312da262c4ca936d130501be10b826704ca087c03791f9004603441979458843f085c098826704ca185c03791f90046034419a892b0756525a10bc2670c261aba037c005086e16d4037834f007a1a62098c1310c2e4a02098c4790b66085c3098131101a060a10bc6170b66099c30980050262163c1328023299e11f42748293042e087a098c479290205fc33694b5060e19b4335861303020c04132847b05e2099c30b8005026220441128233052e10b4701846b08ce343c1d98618860f0c1c8e3429385260a1c566444f84d602c2224c0e304ce3922220c8f9177d10ee2858334871b198485c873504ba09c44f681ab14e50d969899234869751d46b6433f86960cfca4083650b0214241c68440885f536c0dd9342885703546d38ceb009a3f1a214c41b174d108616885f0822f045c49080c7120510260b59330880f106c49d44058cae25621ffc657128a1af488043fb848e16ba1fcc2d114d50c3611c822d06190fde8e1802687e70c7c73743ed848e093453e43e98026091c9fc422b8cba08aa1f2c1b716f90f767b58e7301d23ca213ec25b28360b348b981c904f90f6e063844e87af19ec013433ba7aa3342015cecb09161124824842d20a20ee4015904d08d63e2c8fc84b91c9603ac7e29039067616c41fb433b8fae447c0988c57060e060a015c31916761dac3648ecb00560cea1eac1150c7d0f3e72b86251a490f1e15180fa878706ac6a843bb8b5a02221dbc621072a35443308241034e1d04a598220875b169492b43a7857e) (ReplayFast.packedGroup 6 0x300c1e1808f083627cc2bd8b5b184a18b46108e8b06450f0e2bf86311ae90f062b0848318450eae867948d15e90ea62d683c287470b1c29e437984b6031ca038c131c410db685c86030e7109e65b8895d161631446309293181107060478279004e031c0e0435589e6108a1a7d0cf238602f425e8ce7058217845a6817b07b22b8c29e4341896a0134a99433f94a6291c71d8a44867b01c43f881150c3a1af4a5094b6866b27041cc811c865f0cfc8494329848a0a5a183c17b05820cac0a0919d03710c062d894bc85f3069c17bc3290be617f48c042f1a10e023a174cb1105a22b7a06cc29d2425015e02b80d88577015c6f640dd80ae037214ec0570d290a5e02b86cc802b015c00a429380ae438a145c20900250a0e24a802684ff326454e81e317a509be7a080ed1d4108fe8158db7205d01d61ab90830b8a526c32a8ac9051613bc29c8075047e05447784075a20601d208dc5ab0c42105c08d4265a486179a11ac5b3009a112a10fc6210af6106c10f422583560fea10fc2472a6908564c092f51945083631f87f1219e08541388d8b0419085631f87f1219e19ec49b92f517ad08362ae863f0fe2433c33d8be71b062f32101c56f1a8107de9fb93e114f507760fb8ccf03ba120c62f41f7966215740fb8ab30b5a4d2c9c041f783ee15e451641f783ee329c10181bb04ee2612101c0df034e32249a5833d199907de14e81dd945a0774667857d0c8a1fc486781f70406069c97e8b30840707dc51681dd199e15f432287f1219e037c5989347156606ec71f898483ef28b40ee8ccf0afa2e540fb8b310406037c2d8820d130a09dc65381b116ce0d3425c850b001639ba106c1dd199e080c06f81f7199228b42be86450fee1aac0dd8ab322d63502101cb31145a0774667857d0c8a1fc4867820283ef2cc451681dd199e15f432287f1219e07dc101c1a70cf62faa0fbc509145a0774667857d0c8a1fc41b580df0362353c6538337018e1ab4247939683bb28b402981dd03ee2afc5988b9504b6080c2d98ab301a715ec069420383ee2cc40ee8abf172a096c182833708fa501465341dd83ba19445168053199233342e585b91d61080620d941883bb07745ca919b03ef30bc240847d03ee2cc20eeccc9145a06542d98ab303ba2cc20cac1b704e6065417c41f7994e330c0ba841b242a0796063925c83a316b40b7941c831b07cc0fd8fd282f33bfc2a981f71fa90556235902c828b11ac7de41318c6e1a8a095c5b91475048e4ca85bb1331046e6a88d791c3a1f6c0eb85e4816f069c1d44095817a0252054c61f0cc1029605487a70f6a344a030d24f0e42492c35593b480bb2c6448b806114a1016e05584e280b316a435c4057814a017402b82e10ac2016402d88d304fe1fc4673818c80bb02942ae805d0f9a4744322405d8cb2029402b82e10ac2187402e805b0b4a167c2fa8d6b07a9015e05280b700ae18a4312887680af029402b90b6816f029402b8071822a191202bc145016e046c3f8812b023a1fc403880a50c3a015c0aa95330956227c35e40578dde016402b85ab026220dc6818123017a22bc5cf88a482ab1fc43a786ef00b2017402b88c11a3604c41898836826306ec452412b8cb216949c880a482371fc408d90f500b601746a990cf10c621d4427934710ed046e3f88ce7023504a63f8861d1bb9046e08d811c80e301c409840b78fe202dc09487f1016e0472094c7f119ce046e4388884816f339c05b887510e2222a05bc0a500ba016c67c827e814b046c445811b025220ec08d80b7014a04ac24388c48257046c02c8057116604ac3a386f51a0621d2095c11b03c9029608d80a519e61bb48c581e4814b029444d411b8252017402d811b02aa20dc095817882ab016402e805b02aa33cc37986ed0e0e462c6a9818d9ae622120aac0a5028b016402d8879112a16940aa411b823605120bcc129014a016402d88231ae6209208dc05d00b6354c3e98741025201640bc8d730236208a0bcc0a503a1046e02e805b1aa61f4c3a086f700b2015c6b9886502d2046a0a2c0b70902230208dc0c3023504a60948889014a04a444c88730c420514430805900b61974438818d251a339c8c580bd034e1d5c44b8067114d05160a28129814a12040bc812900b2080c106885310a20804ab242038252215c43c805900b6080a106c17900b2016c10a80271ae6339c1068848842b08543ab941e842b015c02d871d0681080e433928d03562112100c85902ea215a0bcc12910c6222c02c805b10ea519c4274129837611f40bc812900b2016c45088c5004e023c2d586571ae6187c3f341e590e221d20e8c87910e2219a0bcc05900b6223443c85ab02ab33f4433412982aa016402e805700b6346c3c3918b0252221444a8d7311a504a602e80571a361e1c37c918b0b56016402d81290b3e49dc445415580b2017402d888d115222946a987d30e8235cc43d407180ba015c32f859d00e2055469a40718cbe01c40bc8235030b0ecc04141798b3a017402d80ff1bbd05560bc90de8263441c2ce40a5814a1204052813102aa11e44584131919e017402d87d1026105560aa883900b2015c37a8d0310e505564678155014a1a3402c805d00b60c9421785ef117505564308145919e213443985a900ae016c0d581450e36080a0a2c05d00b61be4098cd5311a9))))) (q (q (q (ReplayFast.packedGroup 6 0x2a2c1048e2d18b1082615f80991616084c044877d13b63c442038c4512ba16ac03741e1842611f404c8c6d16e230241668c610efa314430f8db51516004c126871504f209f41928b2c8133026410482130d160a2c11283a712a9026604c81e10b82084c29682250b962554243839e844b0a2c04c862b0412004c0f082bf04261a2c72a856f0f860d6c3bf82e683c3026408e8621002615bc0f083f5188e065c20b839318c507861098209023a07844af828b057e1a2c04c804d0682348c1d38c6318b6314c26180cb110645da104c1e101320894158895f181608245e2431381e60c4a158c0130132169411286211caa1df43ed87c30a5a48c42b785410bc638640e48d511751089604c8225002507860f0852d0516026431582130b9648c4009856f07fe0a8c11282b1002615bc296923105161df43108e1903760fd2158c1e1042614b414580990c56172c91880130ade0ffc151808905860ac4a2e8397084a0efc1f490510c9a3c421ffc0130426022416182b128ba1df470981bb07ea109481b8e19077e1a2c1ff43e998163014603936d18010e7e2128621062a390a1cbc1bb0515078614582c3013214b4044801304ca078415483970be20b346054397813217040db852d0efa172c2d2877f1ba21b9a0f0c0890a5a0a2c161826500260264109868b038a078408e8acb160e06dc2c494fb1f8e25543b68b0283c30aa4310821301121a2c0e2852d05160b0c13280130efa06dc2c494fb1f8e07841fa93d083c302646298c410eda313204ccc710a0a0a2c29680890efa2c443108013246215bc2d28e55013219843ed81e10e6a178c120824d181e0afc11081a719090b9e15182a885170a2c173824905c214b43be85cb2462004c2b7896504ae37fa173c28b05c22a442df801307d215bc5228621151a2ecc72a924685170b9c4aa8397148a0a2c5884397872e084c009847d0a5a15bc1cf86210efa48c44b2439f84261a2c044877d150a031c1cf844d1c4a180c54381c511ee2eccabb439f818e084c31e87a10e6a470c36c439795e229dc6078621051710140094263836e036c3288f3a844b2bc461c917083ff0924a6a40898b6602240ff85a30b62004c12b83e9072610945788adf16062c447e78df5031d07fe0448225181619cc33586650ce2366453b801307d207fc5d4422584c619c43398665011219ac6cc85b10c42168c3be86610e92004c1f4818f232605741cb822505150e5e339866b0cca19c46cc8a68844b18842d186730ce21df4350839f03560894102854900be02f40a389308413514464d881a811316cc0098209089e168c3be839716e60224546439784120472173c47d0425082610485bb04c7004c2d983968413084c0098457089e19cc338866b0cca1df41548d990b62098c1cb820905ce0b444098ce72952291408d877088af004c22786730ce219ac33285a31b321df45a48adf011229a2227c5b3089e084c8cd8569054619cc33585a30efa004c40a922f0b96384c4b283ff0c562a2a227c013072f31c45888bc919ee2a421c9c48104250c569c980b085cb55841c980c08427084c172855d0c3a1df45d986bd06290b96109861d0efa0e5c2278b7300e21fc435e83f50376257c21382e4889f04742ae877d0e12558406083f5034e02f40dd91fd12be109c62943978aba18743be85a51caa0c5632087f10c5201c415442e58016314a109c213161d015e31086e300ad084e1cb896105ca084c606877d062a0b0c2d98bc718fe0eda18aca8f062a0e5c4b082e51aa22f1a18ac1ab0629112e2c28132872f084c60686210efa2f1c6398c9b289a31245e38c730426303464d881b28a2020463f85090026281432181a70eae357486794e918a9084e5878bc704262a3c2258c6e842731bc1098961161e18843be85a50cc21cd45e394e918aa31cc2dd955700162dd2109cbc704263194587877d00260e5c63781bb18923e0c08d439787522a3a109cb0f178e1a346378c7308962a3c192834118ba0ccc00e82c7070d00761a0868d064a0e5c00e82130469112e67b8314887738fc8b08428884f157497a883e8843157441f441181621ff401344038b5a169453843fb9daa1af21fbc0710fe21e6408a8365270217ec957943e87e7069c35e816d9daa19ec0b643f19dce004a0dfc1bf016105e677f817907e23c0a185cf6306163b221ecc2bd02a60f5e2d88bf909722d9c1a683f28263142409887e10a4508c630e823087ab0f5c05842319ad601c20e7c231039d0f4e2d582f687873b548d58f54878312c4a60437986f22bc457b8af32762047203ac5090ac601d423443ab8a16454c2d98c3100462ee4295432380e23be2154c2a915950196032876e825304a40384275864607f46118115184a195c31287970c8107f63cb8af504ea07f460f8bad1aa2069c1c4427594f227cc13a8af483fb07f42df8c2484eb0ea45d641fd93e615bc1e08c230756355461286570a5a30842e585a503fa1944725827505e2120c601427593e62bd424484f918060354349827483fb30842d2852d0b9627cc2b783c118460eac57a8d55184a195c0fe8e150b06300c17884f901aa1a4c7a843ab94f22eb44f9856f1a820eac3ed429781360ff414b432986520b521e0cc250cae0eb461043238646307c6128b5b175a10844f943238646158461143238782) (q (ReplayFast.packedGroup 6 0xc0c0e28af7165e05a41b090b703ba1fc43fc822325aa1bbc36f877501de05440518102838b064406084db038a0cdc0f3836103ba34aca6f87f10f322ab45eb41e7838a0cdc0c8830302e6012c6168ca502d238840f281e7155a096c13086db0f4203bc37b877502a2040e3ea8102838b06441818173009607146168ca502d2079436d86d0841b16941b641c583220c0c06084db06c205cc2b281a706d6353c06f419182e6243c4c1818b01ea4ad44b8418b88f203020b9c481018105be2ae8ef323f903060ee80c100962ebc57b825d129205bc616862529b905be02580c103222ebc4a4828115ed03060ee81910182243c0b78ae527161074165875520c205cc3a88b2f00ea17442e6868282e703044878ae5032210743ae8725121e0406241821c818306440b98101032205cc49b81dd101603044b886b30b4a2602060c2cb0016030447e417383ba062c2d2817317cd062e310865702de01d435e8757031627920c8c0b10096009c613897d03ba05ce165882c822b1574172410180962524472824d1246260498681dc8183243c310804b1292195c6da404b822a040402580c100e21fc43a88e54822b064408a81010096077432b80c100e21fc49b1821302e504560e281010096077432b80c100e247443a88341022a34e458941158202012c0e2834101be069c0ee86250182045410641c5838a04043a880c1009601c43f88e55197d084e080804b03ba18940608115041a069c1eb80de838b0644080804b03ba195c0608115038a002420d810704f608540608101009601c43fc8725001610a447e41c58202012c06080710fe21d4472a847b0202085402541918202012c0ee86250cae030408a8ed50c81040606082a3090611f406a810101ea0644004824b11c90646004824b143206440f287b50851040623e890f090202c424181c5001103d606180c712e1012e0258be926f6070c4c18b2f0ea2030c8e18735289a0d04643404b965e2fa412e937b038607bc4c180c100163294abb8a2b194a53a439987250dea1b7c2d580cb198222e499b8ba702d6436407880f507fa107c092804b0201070e0e181dc83c333dc51541c394562ac42d687511012429c597948d17d103060e180c1165e2e4c3a881e1156216b45159347214e20240ee41e183ba070c06081e1190e16ac2d98b2f1726096c4c187510cae202435090a70ea61aac10980cb194a28ac13581a719961dfc04094c3239200242b48e3a8427070c06081e1190e16ac32b8b2f27762e4a0f0c1c30182260c597821303c20772109c0bd01962e7c65241e18cae070c0608b93165e0ebc66540c18182078448784271639078606081dd0aba189432b86410b4a0852060c1e103ba189432b855d04262e7c1a080bd0c82169411280c1172108960ee855d093a1fe4392890f016211ec10ec4290011084e06f81a70c8216ac589956116f508262d98c97096507862ae81dd0cae07842d681c30ea249ba0f0c1e114964c4c55041e183ba078423d800883c3189432b857703c20b9493a8a5e83c325bc52541c38902120c004847d03ba070c058897d171a023c18192c904b61cc43998bd50e061c5c19b8339089a32042ff85b1144a0c142bd82091979070e0ee847d090600240f086570906002410e81c3124625c4964825b018e07941b694050e661f0c2d183370e2e113418285ff042625fa10ec8e509060024214843b0f6a07945c142138aea08262df940e83c3243c0e2cb1d1db627020e1c30308121b6c86781e51c7a2e0a0c8c481144905cea9b8ca28137026c0b984e6826315b42bb8080814b023c06380b081333c2c65b408997fe16ec5fd40878b7e333203ac2cb0f8100261098481042611f4004401389860292004c191013200245858c5118b2031c0b18bc28013021c1098089239601d40988ceb0112084c8e58abf0c6a03ec2bf83050026095ca018009202904c604482132396021c284807501f60c14020857f032206bc15b84410fc204c426c899e80eb022410991cb010e0c14020857f032218d403a828511f204c203ac50900ea070c1448331056d01d628780748323021c04c808904261df40c8868b157e07145858c511786004c4ae825d075255dc54585ab03c1064610980870112082418291cb0afe142402081910fc24aac11d94c68413255404c8c6116163144604801304122574063809916161df41908a8b037631142d586b2841302640c587571caa31a20f0c9db1889021e109820903c218c404482a9060a472c2bf85090272355c19b847d08be1f840438b1101622c1417487cf160e197c4ed9350810f084c10481e10112472c2bf847d0a1204e41828d570fc2069c19b82a900261df41dd821d150a276c3be821304120784044857f08fa0aa400983bb0a1204e41828d570fc2021c6268a8503762ef418e8956841308240f082130112472c0d38ba915e235442d28c0a841308245888c67044a258c13c820916ee096c0f0808904261df487691ca84f316ac15a81bb1895089611285a518e10896310877d0d7a1d5c0c5801284130aa40f08013059a084c044824d0c864c343ab90cf2396069c41441e18426078423e809904261a2c585809918da2dc460482cd0efa314430f8db51516015c2d58c450376004c126827883c3084c04c8c6116e21df40f0847d1616004c628825b0776) (ReplayFast.packedGroup 6 0xbe2098c0db034e06ec19683c31a3d036e06f80db0262056e0d88925171d04c606f80db037604962ae8dc527020d9476a4103a46a1af206dc0df01b62fe47268b8e81b7037c2d8855d0c7a0024969833701b6040c09286590c8a1b5c3f841258012157431e80df0b624b4c19b80db020604945b18a22824b00242ae863d01be16c4969833701b6040c32c85610c3a04945c585a50b7653c4178834114b90496004855d0c7a037c2d892d3066e036c4f581038ac2037c2ae811d267618fc3f890cf02062e2450f8cb9268e2a941a0808f2362106c39e800d070212fc1ab8dcd0c6e10fc91941038aba4cec31f87f10f32465a06dc55d0c7a16149ca8cb50a06036c08e863f0fee1fbc3818737020609dc494899711d6263ca0790b30cfe4afa081cb89143e32c4786940e81b715749ca8da081a712bc00640a18bf21894314826b15b5026e1e595790136053c1494087801215f431e82ab06bd01960988008809718d4329400d801a056c0de819102b600340928c27020601945ae847d03fa012c2d883788097040c0258191001a056c23e80a1239606ec0d38a7b175e16b46a88af6801b00340c8800901a60ce406d81951382021c4d44195801a064400480d306720ee40928425038a104c081805303ee15ec2bf8ec881a7036c081847d032201940048b83163a2a8412d80d31431036e081847d001a064402582c100ca00240ca833706722e0c2d983051432099406d8ca0832b040c23e800d0772064400485b30142065450c89c1144e465c3ce86ab133a07720cac191001a0ee4081847d014207da06dc0db0ca206520fbc1910012014c00681c5082615ec1c287110fc637640ee85bf1c7633120e2c125020611f4006819100ca00245c680b1011e096c06383391c41034e02980d2810f0194063940524d2096c4ea400d82061204081868b00960b040fb8087097a04fc0dd85b1273a183c07d86510a46149c2158ceb036624448ce800d1dda50220d4c4230011021e5e6865d03220024640810303ee2c4c621842500ca2dec507857b043e2a542d981a90142071c64180db036e194480040658096040c0c881c5078e0b04345813f0546084c2128dad04021884032852d233615a40048cff03ba126c043421385821a2c09f84f909ed08060258103032207141e382c10d1604fc032919b0ad20a8c0048b130b5610540ee8e77133a0b1c3f18db3061e1c944c380b080cb012c08181c5078e466c2b482a30d160b0409f857f19062cac5f285ab0c4219740328cbd05ba36ca0e2c15b038a06f6614819115ee00240818125184e07dc0fe841b03ca1f6c0de8c2a838b040c0ad81c503fa064400489f50af614242bf8af70c6a014c06384cf1cc6516c6d3946505c507160ad8103032200244fa857b0afe306c243842519fe014c764415b820607140ad812501620b6c4e041f788fa040a0f3c56d0011078632884ce83870b2c1db415b820612040ad81c30322002402581bb03c232040ee86570c422894126857b289d0786025802d009606ec0ee81911886195c31081751a3a1dbc3da81e518e9021e2e58cc5010e40da0e1c10303860716241800883872aac17081f70401056e092815b00120646241810282b716b412481dd02b615ec32b86210cc21d249d98a2482b7077432b86210f7e056c0ee82490cae07bc17082570322405a0adc1dd0cae040c2b485830afe00240ad81918596009c10f89e482b716b4124941706ba106c26841258902040e0928103009615842ae80710fe21fdc3fd90cf0e1a1d240c881bb01be069c0ad8c2b023a28a4126919304e205ce07681de82b707742d281910206012c0dd80df034e04942b080710fde41843fb86ab0fe2433c139855d0c4a2aec9b883c9274e070c33d817302b6223c16a8245052d070e0818125066a2bda0c8c1910386040c092856100e21fc4867867b1cae2f9a0e1c191024a07dc08181dd07421a4455741918206049457b811d149609241d081dc82e7040c03887f1219e012c0dd80df034e05cc4e0867b13c905ce081804b037605cc19a81dc82e7040c06f81a700e21fc4867826b0cf617f42fc94431799049608181dd0aba12748e881250c3a4d8c40441258206077402581bb01be069c2ae817328aa04920b9c10303ba157424e87ef20c21fdc355862500960474589892f15760f244a080b0824b040c0ee855d093a1fdc35585b3009606ec0b98125016204744978b1282e70b04346817b0656166cab64125809606ec5e68027020607742ae849d0fee1aac497804b0376037c0d38625005a4c7c65141038206321c2d58be9199628ac597937b0ea2070c2d9804b0586040c64388010d3a35448c590a7034e049461681dd0b76046c66084b7211a05ec1d18234824b063c0ee410397d2012c0dd8ab11996078459740f5882a0022060c55d07a5012e0608103001212140ee81910c3a195c0b980f50096037c0d3931304e2163463a404b82060644060800900960b6495c839b12fe49044c0404b82e603d402580c10322040c0ee800902d24c4c3978b83068e16c403882a70fe2017c377812482e7012c06084db03220d84487816902e5012e02581dd0322195c1d68c2a8323040c00480c109122cbc0ee804b185a260c06181691e422fa20c5c29f0dc9040e0c5810282e71e944e04103832205cc06084db0096))) (q (ReplayFast.packedGroup 6 0x157419187f70e06172c78680c10aba011c31e80d505563d442a68d9f0b8e397408b40c182e601c43f880c102ce433c30e8e5517ba367c8e1417380e21fc406081670aba187413b81731b8a3b5c35e417380e21fc40608167256a0f3c6cf41679b8a18741fd40c1884203041fb401f802e007c0b340dfa6821af2060cdc500e21fc4867861d03760fcc06f408781be069c0b640398072021c9a080470c3a03043f890cf0d7a17f432c8ac326b247c2060c55d0c89021e04383410ac201c43f880c1037615740fe80870682158403887f1018200e40dd855d0c3a3b5c76a82770253395465c40878aba037c0d3808700e21fc48678dc502da4e02043c47f010d02de54f833c80db16ec1ce90670bfe166201cc06d0072157424e87f1219e011ca5084031daa523405b87a30b4a3a1a036c06d0682037c0d3855d093a1fc4867816d294101b62ae86250cae190401c855d093a1fec3a487f119ce433c76a85a5041a01b48c680b71d3209d2036c55d093a1fec3a480390b4a083413b8ed48073011c01c806d08fe002400e855d0252037c0d3849d0fee1aac1cc8e3b15e651545d5412981be069c2ae811d28aa2ed424e87fb0e921fdc3868625049a464c0b9856480db00e40238a9b24d900e601c85ad24b100e623f8111037600e423c855d093a1fc4023863d00da1a34160817b0b3629c408e9455069e2342036c00d0aba12743f790610ac201b49b88a7d025246bc201406d80da1584139800d0aba12743f884cd099605f41cc83a10b4a2154521824f1af20ca20bec625023a37ac552406d8aba12743f790610c4a0f241f690cd14f900e632f855d093a1fbc83087f1219e011c2d880390ac20cac0368625079253c467488f480db240408e948d127900e623f863d007235146a7835100da1454a56406d8b6214948e48609061234fa01cc5b10cbe18f401c832b055e33ac0d385b10cbe157424e87f70d561fc4867843f0c7620d40cd81b32a2e01b4050840d0a2e1dcc12c826b1daa4e9c08e4039887e16c467581a70cbe157424e87f1219e011c31d88350336545c0d98039210a10341468e1704b209ac3dc88f082e303040b7c47b022618ec4b4811482b753a408e41158c7a0e42083c15b01bd030623d816e808f011c67a8a3d0b4a07aa023c1150aba011c5b1847b143d011e02380c10aba0454004841b020e287c0b7c00b0225045669591d10c3a04545098808822b34ac3f88657022a4bd40be4115818206ec69587f10c3a0452060c8ff24b102de33d81a7016d024676a9380808f024402380710fe2433c06080b111ce030c02440c188f2030208ace5511d50306060804700e21fc430e8e55143d03069898cf5008e01c43f88ed51c710246060804700e2474430e8091003a33d45774091812206ec5098cf50462011a048ccf50c3a011c03891d10d3a16b44d089b303d20242060c04700e21fc430e8e55146102de0b780de808f158405b80470d9e02c44d589d7004e28d422282d1278e1d0ca548a30808f02dc30e80c1136a272c4cd89b7008e423c08e40c1888a05c4060847b0229030606f89a5018105c600480db0aee069c13595610e6a10044ef4115a5724e542ae814b23d102de2b080b7022a0afc67a861d0b660d047ab80df001a069c0b889b51396235c4de89b70b561a5a0b8c61d088a09ac39a8a130cc1045608a80b78ac2007405880270376037c05b8a10822b02c44eb88e7022a023c06591d48183069c06089bd142e23844e88657022a05c45064213aaea0032106c8eb132e24f4340894e841312e49964201894200320fec61d0d7a52842f98d2e83ef033ca9c4185867200220a4d361278a2944a44891716324f2c2ad40018002199416082550442155433184ef01f606140a48311046e34a20c2c65f05ea0612000c0fb034e06ec00081f701060bd41798239029213bc69485cb0b022c8a0fbc65f0765000600e84250b2e0c54141867b0e6a1fec0fb8001054601c475a41f78cc60b0417a82f3029213bc0e78d28803b12dca99868d064a0ccc00e80fb05e60d620efcbdf1ac22c920eecb51238603cc3959435094507163108800837b2e8c5fd82d119c106be3388f6e812b19ec8e181a70129026e1e58dd91286102c04d4199818e28e20cac659041903e607c8935018e2412098cb4504ba2ffa050c0090a4608fc285850906d1021e06d80a10c7a0aac07d80090afa158408981a7010e1914029851d0fee1c3424581df02620cac12380d511f6397a050c0090aee044c06d81a7032a19143f890cf0cf602848d58b4a814319143f890cf01424c7a0cac0090ac206544e5865704f6266a0cac6450fde41843fb86ab05c207bc41e89cb05760472098c1a700123abc0ef848b0a3e1614002835509e6151c75585d71d61044e23c811303322a6c31e82ab0aba187421281950c8a38346b541138c7a0aac07d8561033204c406d8009041210940de851f0b0a108c0d78195022506be0d78679087a150a0dec4250aba065481a41998262036c31e8009069a0c7c2ae82bd0cf2114c15580fb25c616141b4823e832b036c0d383150aba19143f890cf2356028464f85db0c8106460d98585033250c2098c02d02622a6c2ae85610322047432287f70d560cfc0ca8f870f72272a0cac6450fee1aac55d93a7250e09044968314832304c454d80db0aba) (q (ReplayFast.packedGroup 6 0x7e403682b320dd00160b98005068209640dd84791daa195c93c86bd0eae040c6e38254800b06ec08180b1000a11ec5cf8009017a10a43db86dd081203da002c173016206340068047002606ec02683b90cae3b5493c800504b210fc12a8b9d152e555c6fe8801049e1f0c3ed86f91d7a52b470b850301ee02042cc92cf0ade04848e9400582e602c40c6800d009a0b8434780051a45018623c80b080b30b54009825502e6018407e824f00f20204101805880c30b5400982d104aa197493c824b01ee091c03082790b6241b44b2897b034e15a48e4808080f311e4009817300f202ec006912326da0e6c13c847b085a428a05dc0130cbe02ec10b41ff83fe0b2c2f585f90345080e87a87db040603da10bc4ad0872142470b875f04ce085c690925306c616c43bb40bb85aa05cc023825501fa093c07b80bb01020164961820281773b0432c84ad0872197c2848e170ebe18e4a3d8267042e07b40d980bb296a0e9448485870d4e0aec6f08964831b06340094235865e02020c6c4c30b4a4db40c6827924f2092c21881bb02062e8412a418da6da09e423d80090836002c12788cb0ad2306c9c4405d8c42017469b40d981b2063478081f11e0906360c68966846319447d341d383a600220f9cc8d02ea305a0e2c19b04d1052606a814b1e89041e12e825b033104161278255022a55ec12c40d99fa63bec0f98fd68183104c00440b7a19205ca043c1050019004e04380b70b66030400984791cb1021e0608479016e03040098245020e08d414f808704c2206400582368183071414981c5002609140838091059a09840a48273038a168c11f8013048a041c11880c1214e1e6c3a9811d057a02fc92d826d04e2097c19b86010bf2069c01a852b0d3e15a404081650f0a14fc8b8831901b105260e28149047d071614b8013047e187c0438661048a0984083811d19360712043c11d020e004c12281c50596021a166c2cb0389052611b8013048a041c16680910182098485388908183004c12287590c860302015c02b0291077e01581de813300ac04c4131805604c2044c02b011106fe01581be84ff00ac13f405d80560172091c02b024504ae015812a85c700ac1c6420f8056083a16dc02b1b710206015808085b300aca4842d580565222168c02b13250af601588f2857700ac75a42b780563c2a15ac02b10650ac601584c882cb00ac0b242a980564fc2153c02b29150a7e015928e852f00ac9e2429380564d0a146c02b26c10a2e015885e851300ac5db4283805630ca140c02b18f909f60158b8084f700ac54e427980562c6213bc02b183109ae0158c8e84cb00ac4b642618056265212cc02b15fd09560158aec849f00ac56c424b80562c92122c02b187508fe0158cb6846f00ac5d142358056335a118c02b119908960158b64844700ac51f422180562a9a10fc02b156d08760158a7e842b00ac562420d805630fa0fec02b193907ae0158bfe83d300ac66d41dd805632ea0e2c02b17f506f60158bd2836300ac539419980562d520bec02b17bd05de015888682e700ac5a241718056298a0b7c02b12a105b6015893e82cf00ac4f6415b80562662092c02b142904560158a50822700ac4d8410780563382081c02b122d03de01589c881cf00ac4fd40db80562772038c02b1441004e0158071002632da038c47b00e1004e01580b701b6335c0818bfb00262654670861f1012429c0ad40db8056036c0068013132a01c45fd8ce108f632dc07b811c80e300ac5fd811d04ba188405b8ce101ce01c466b81031012429c23c88f304d9040e1a080de80e300ac0738bfb01b6136c03840e780560474310800901b602dc67093c5003a10bc66b928f08361ec206fc02b29b5004e015811d01b6003405b8ce1003a335c0168cb70332004c20b8c9881b700ac05b82bf19c22fec06d8cb701be265408e88f301ce168ca6d8f57173a12bc54b8cd7087e53a4898873303ba1bd40de94ad13de035418989ae81cf00ac06d80df023a23cc5fd825d278a42e204ac69d1002429c8c5809481bf00ac06d842f196e2fec1f7811c81b702dc016802b016e265406d8cd7001611ec5d180090876047206dc0b7095a197ca9940b78056047456080b717f503060158a3a816f0ea451d4091805610ba043c02b17f64f14310842f1b6a1f040e28661158205748c5873505860edc338853c80e300ac66b800d001233849e289950ae22e8c08e80f7196e002c560821f1475011e01588dd168900e6a25800c805700e4023802b0a1206c40d380911b8a002c31c80710fde41843f890cf0c3a25a41ea800d01be551c2db845523620022015c04702e2003404880470056041c0d3863d010e11ec225408780e21fc486791d10c3a05b48b6402b8122011c005804702de00ac0608091016e03041ec804680574d2c04880710fe2433c023855d022a069c3f480871b1600aa060c0910016011a048c04708f6044a023c0c1008e049407386590aba02440608047024a039c2d980db034e15742d282f681cf16cc06d81a70aba4cec08e863f0fe2433c17b956104e22e242ed80cb037624a206dc17701b5011e2ae83230fe2011c30e8e551a59011e2ae861d06461fc4023943f0205011e2ae803906461fdc3558703011e03040238f0d02e6059c0dd8dd918f2039c63d417397162e1c2b98b8882cf) (ReplayFast.packedGroup 6 0x4b4c00c84bb2376339200dc1212a15006623e847b001600642d8834d0036008c15580a08047006400d834d08f655c423e82f08037006c011867908fa11ec0058437055603ec3e34023803211f400d803d08f6002c21b802d019a04cc1558266803311f400d845908f600dc066845b00462c84493866500320192011c47d08f611e415d8425086e00dc0668023003600f401590351c1e064201bc01b02a6008e23e801b08f6002c21b85b3005a19e415580fb25c602042c281e708b6028200dc47b08fa25ac23c847b08fa10dc21282bb0056383c00d92e3006d006e00d82d7001602b4134401b9c3e11f423d802d0016004c048847900360ab42128e1f057602f4705865903c2041200dc0cf019a00b423e847b13de11e470f84250576116c02a802b00de008c294866b058210dc01b863703423b4c88f801a80df11f40059573279200de0b2935c8057002c8824019801610dc31b8e5128b60712005c47d001610dc00c802b08f20d34146834506920b9415d8597006e14243af8ac6806f0aec0098659010216140f38ec91c82014c0958e1c805700ac23c80190c76002c21b803700aa01ec33885b108f61174068952901561424046891300de065a03dc437001618ec00c802b006e11ec96940558cca1e7a01bcceb036603440cd866708b900ae0058297012210dca9c80bd003200ac0d3854900b100ae02a847900160b0423d8091002610dca9c80cd0c764b4c6a785870cca19ac21282bb024a244c1d285130b0a186c0d2802300560d9c1cd821f050e0a148f590bb097e16dc0e7815d0de204340f4402b819a008c1b38618803310dc1a981f708f60d4c00c803d1a9e11e40058293017a00dc0098659084a0aec02e82e30055006e10f900b25ca0ef413f4019801600640f6801308f20d4c00d84372376117421286710cce03dc101806f0a12394429481250f960ef4143821a80df004c32c82930b0a01bc15f4055801601ec23c80c1006e033c0c182db08f6030c2068055055e0b640298e7081870b6c00986590526030c2d8842d0411030e212805d0cc21d2409840c180f60d4c21b84792a720b6c0c191bb08f610940608fb91cf2042c166814480f710dc23d81f108f246ec03d9539084a0aec2cb84490d5d01ee0f891bb08f211ec005818305b601ec13540c185b6060c26080c3018206fa135c425057636ac796805d01861dbc0df41f1889211ec005843701a207c470f826b0265087e10f902684d70abc133c0fb0321087e75582cd205907c605e847900261964005828d00b207863108d610cc206c401382890e92507a0e1c6dd01dd04c66b3826f043d037e173826a816f05b4065817c80e712f406f813101fa196c25d9279100242b403980b719de004a05bc131097649e403980fd02fa09d40ee82cb016d04c607e865b097649e433087491002462c25e8279037a09dc0fe8d5104ba19d4338946b05a6070c0f8827a816f1dec2fb82dc80e712dc07e865b097601cc261808f0c3e12f41358671004e16ac400918b05060b2c33a80b108220e541db8d5103e2087a039c4bd03fa16ac25b84bb03ba03f4098861f041a12f40fe865b016e069c179822300e6099c0f042f383ba061498c42dda0ea004a092c27b024a09e467b81bc857f004c15d8425201a413c1ce827e8543085c07a85e884df48241414267882e07a2121c26b04fa232c0fe421184ee093409241e18ad249aa090c39d002503fe14b820d055236d2053c0f3039101b672f82cd1e8d018e1a1924900d9005e23c801700c501de05e8311057e23ec123826f1f3d018e24082b080a30ac40a580fb042e078200bc0bd00a20074346817b096e0b040a08b4d0a021f2423f84812abe018c19583e700ee005c1794063803a12dc332830725a5014605e817b096e0b040a0812109020074160817b096e1a34028806305ba0aaa028d19f01fe084402880a70b2a004a090c48102f61a341608311017a12dc0a0822d0486119c155846502420a84133810e85e7043c16840c384f2030c132406380c619da178c1e70a120202174c5910012165a037c1e7042e28bc47489c5046e01ba06cce4f04da0362173d129043d0b961a48ee885ab0af481a4059822a011e02380588207001408a81031daa05cc32b86610e9205a490442d181760802004c37300110b361b88008857b0dd400442b386f6002214fc37f001109b61bb800880a7014c00442618aea0022122c36f001108fe1be8008846f106c00442178af60022101c48d0769043e246810e801b128c00641c9894a00320cbc4a700190636254800c8243135c0064119888e003207ec4b1001903de256800c817710fc00640798cbe0032036c5a5274d01860e4955c80ab12e4180404d974e4304a8d4005809a197c12a81731daa018493c8005095654cc0364005800a09e4030824b24f2013432f82550b6605cc32b8ed5016201e408181190012105c02a832f0102065c2b780f680ab3b541278a6500aa020203cc061009a001413c817324f2195c76a80b1117a1bfc20b82c324f23b543968d67097e0574a2b839b1a36017c1e08ad080c300b423c80b1009a09540b98103001611ec127800912321ecc214404d801a01340b9818d00c101361259279000a09e4006825502e6195c76a87210d8a1c1c38f804c80db09640c780f6809b05cc76a8013008e)))) (q (q (ReplayFast.packedGroup 6 0x4c00c8049042e01da019c0d50065012600580d50032004c019c053042e398a00cc0050016000496c886f05fe004c06a919b0296006401988e311b2235c89881e5102623bc69388ea80671974005820b006626ac0a680488067002c0b58f311cb608fc14f826d1e523cb4795842508be118c1e88f2f040242c418e84c3164d0066002800b029603548cd802711b6278c4db816b088a3cc472d823f17a90006002848300f2133c028800100be00642c882450b161f249ba80330865014600580d500a214da02fc0052336181c86d835700f219a433384630b8a170c1cd84910ed2020c789919d0e7e0bd400081b91d8d017611f82451d85016682582cd1d91006617484ce801300247548009003240ba02bc5a300f5013e8c98a30808f031c0f282b8807300142418216805b1ed42fb923680573a947ee81d5201d0076004902e80330a7c8164017824e060a009c483000b002c002801300b1001600280138032004c05b80168033004c01582b11ac1005626f8afb0f5d004e00b8039009e005c0098297002a00740dd80c7011e026408d8280802f00ac0ef829706d9004e0168013052e188400a802b002e1af402387db0b76013c02b81b1048e10144b285e50102085c95c801880af33dc107404f805601c41f78166808f085411183a903d500e6063817c805b0a5c310802b05c500660138417037900560098047002a00b432c816f04b2187c01586610e6a53a41444015805600b401c8047002a187c0168102802b187c00986590cc21d0439a8e551026006402785bb0029013ea7481ea802b187c32c86610e6a032c13886a10e0e1bdc02782cb02ee55dc0ab80bf04be1c9c30080350b320c6c34d8015223a1c6468385f91a0636543dd404f8c3e25142fc95768033004c0ad816d0246099416594bf012e0e1c34380f301a60e6c00c4047808e004a01cc0130072011e0ee82b704ea00ac0be82a700e2093417d818e8073004c016861f0072011c0b68e550eae057c0b34047851200e6009802b005a00e430f8659101202a439090a70e821c1c023816f29d20962023c0131caa204c2dd82cb079224540fc86870bf20e6c25f94b101e6084a01cc61f00261964106815b01521cd40f58039042a53a400240398cb209240f1855a805b00ac02b802d03ba07f40f58039042a011c1114039856a07ac0b98d61017a35440d3820d058601cc14b80a90e92187c03390ad0e421bfc176815d028e050402f806b01e633f400993a9010e16cc4f78fe90a5215a419b80930b2a0f32016c01300ca013c02b8073005a092c0be828104420a9c0fa402d8b7649e4032804f00ae01cc015803904f206f413d8091012e52fc16580f3005a15a4108835c805b16cc02e802d2582065a01cc5bb0cae01cc033906123161be401c8063059624544a281f90d0e0e6c2fc84bf014e52c2031c6570e421bfc054873504aa06c403181a7279900e632b87210d5616ec70e85e3125e103c20c80f5049a059c32b806720c216ec165807528a207e4343814f010212fc06e85810a1200e4167828a80cb00ac13a828907de0962031c5b30b760b0c2b48fe90a56472428183ab066e2bf404680aa809f013c12c806f0511013e02780630c4200ac32b80570cc21d24904815d0e4609241ca82cb03de01cc15381bd01120cdc0c2816705c606ac20280bd040a020402f806521250226015865704920e5416580a10cae094c38b86210056198439a925b017a09241ca82cb0e9248240ae86bd0fb61c8c102805f028e19cc33481670542101411a406384aa092c68c87490cae00ac0544057a4f2018c015808900ae0012044c01324f2018c0158089008e08540c7821c808f004c67b80468113039c11181130b7607fa031c17d05120a5c0dd81b10112018c95c808b042e059a031c0890512187c14b8f1700c60202045c61f1e2d015e32e8094809f00ac060810701860aa4027808b00ae05c453380da80af041c154808b0c42015c07f82148117188410e81a30025013e15480c10c4200ac0278225041a18b44a285bb0025013e15480c3018201cc066808b009e09f2045c2c300e6022a066c2c3005606b402b808b03f9030e060802b0512066402b81ea818309540028259049e49e432e82c91b6a0452055c4bf007102860d58166812309dc673875704220b4a046c39d0ba60d0a03dc2c101fa19da037c3a901cd0196339814680c715bc0b3405d8b66185408c82cf1abd015615e8e6b1e8d00f629785331d6208ec0034009807a09b40048eaa807b0b54757403780da3d12016c3b1032d00ae2d28012803312fc0e4400b88fa002c1558018803739847b1826d1eb5006623e801b08f6006423c91bb0576109481a828f1d5609b40aa401b88fa002c155847d0032006c21b845d0a2a11ec23c91bb057610940058e0f051e008ea3a80b301c9006e23e847b003211e48dd82bb084a002c00d851f05560a3c235821e803719c42b4847d08f6008c00d92d28047006423c91bb08fa03dc23d82bb0016090c009401b805615a4011833708fa11ec00c80f70cb611e48dd82bb0b56006c058862101be364412081ae803711f423d801901ee196c25d847923760aec212801b000a06bc31082268037196c02e801a805711f423d801901ee12ec338856908f246ec15d826525a60cdc0ad80630025008e23e847b0ce2) (q (ReplayFast.packedGroup 6 0x12419b93a3037616c455c830519aa079c0218001186a188478b85b919b101260188049011e0f6c05840498b5a16ac55c81bb192100c6058898d0016006406580308087196466c4031832a3362014cda925bd009e02991cd232500660028019090612040008275049a023c11b81b48033001400c89d30416052c2408001000a120c06a827502d2009c0478183046e350c9318f2d036a074407984250ca2552c4d7811e804f001400084810ec100665118005003212040474019800209d4992875520c24f6c50f4001800a009c328800100861a2c160813f0032002c035808f0062278c5e58417005100c6002800b0032009c328800100861a2c160813f0a42013402b825b0c421e2c6bc8d510dfe1c1c35587b5034e00c450f8049134e423c5114049800a006401386510002010c34582c1027e002c506884700d6023c17081ef0fd63fa4360809b01fa140c19b808c80630014026800b0032009c328800100861a2c160813f0a4235440d3878b0e0650fc02b83bb006231ec549877f071231e2018c00500160064a1f806b011e015c02683bb0c42009c328800100861a2c160813f0a4219843a087351aa2069c151811b0ede05747868031071219c4024853c80af001401386510002010c34582c1027e0064005806b011e0a8c02689d316f22d2c32e811b171216ec5c54029890600a2021c0050086009c005801900d6023c3288013046e10b403140478906014a021c0050032002c035808f004e0a8c026814b13a6238c71e87330e4a0402014c00500d6009c328842500c500660268019018e17f42fd8e230099006602680c7000a009c15180430b5a1694035802914c200142d180270ca20004026868b071e01ec54d80d3003100a600280270016194400085a325b201342d285ab00520e3c07e80d501a60a8c8a98031038e324c0328a128053013402380d31c4a1e8439a8271034e001401386510d1617240144047800a009c1518b7e80870db40264031800a002c04e4027800a015c013800b01aa1a2c31984830ca6397c0298031008608ba018c0270016035401880471cbd015e0028483004e002c0a5805300622d0c2e58eb0808f0acc02f88070291010e033800480633b840024027800a002c037815d009a188401380470cae010c018876f179602e4201805680630014037815d001605ec02380270062010c32b804d0c421dbc04180b9246a120c03b4083800a002c53a8a0d00a6022a02bd2df090608da023c00b009a011c5f080c7032a2ff2023c005004e00c4037815d05820134310868b0cba29d41e3813f0116014c3b78a16804f0014005806f02f60574160804d0d16023c013825d00ae031c0238e210022120c09f93a280af01bc0bd815d000a0134005808f0c421a2c06380470106470c008807b214e168c4044043800a195c026868b018e011c4e6836d0022015a018c00500623b842e54031800a010c043800b00de05ec0ae804d0062023c023858300a628d2018c0050086021c005806f02ba0b04026868b0b063b8418680fb000e04fc018808b03ca014c3da9579142d01de005804d0c420fbc044808e8087021c002807700de05ec160868b0b063b8407d813f0116014c1f88043206d022e03b800b00de05ec0ae804d1d56011c047841727c9022611b92de810f45fc0024083809a002c0528163011d01de002848300de05ec2164075821e110c94d406f800a0b043458ed280db11ac0d4406b89020012032c56f04c501360028481090602c411b804c80bf397c15e8f46809b00140328467090202c4037804d00f200044e584c30ca23842026c005090202c4037806500be272c03589c5001645e426182a3233626fc235848300ea035446b814b00da013203ac0050d160b0409f807b084a146c10f406b957e001202fc00500de0194235846100be27142bf806a80bf001408e806f00ca35fc00589bf00be119c23084830b7214142638d710fb60e6c3cc818d1c4a485c03a814a80df001402f806508c21204241863300a601bc03b919b1d92109407287dd0166398c30d8005233618cc005868b0a1216c4a9090771d2a15340db811680ef0014328848300a601da037c0050002194407d405f800a15a4000806508d61184241805f00d712649714065800a01bc2b4800100ca120c035821700e901ae0028481016201ac0ae806f00ca120c27387b50f321c9410b80050ad20004005868b041626fc90b80fd0fd6266c11589b68103014c11f8451137d01ae002863300de15a40008483001601ac085805f0a12516c14c403f807e0f12037c005090601bc029808100d63b22040c0050ca201de0358eaa80df0014241848100de10b40394075800a002c4df82c10d16061409f89bc80e700146e789770ca23b240758f8880df001403780650582057409a806b0b2e21bc2d180050016082c24080b125be272a037c06f00d60a3a038c4c3017501be0028651061601ae002848300cf12042164065800a12040bf8005090202c4032865100160354241810b1bd2019c037816b00d6085c0a5406f842e235a035ce5b047e0f72033c0050ca2120c240842507c20f7c00c4065800a002c06a8483090210b4147406380a6085c764405f83ce085c4e24051800a18cc25f84c308ee03f46d18200809329741fc8aa880330014000800b0d160bbc17e886f05fe) (ReplayFast.packedGroup 6 0x2d42358566800b001c008800900de0074046829b29920014910866b06ce04e45244009801e001c0378011000e002400e808d12e90026003855900260022008c013085a007407d80070022002400d829108d64c2411e80c88037004422f8008802301bc003c0110026002c00380211cbd003e009842c800f0074003800b003e369a003c011002600740038ea90036001475780090cda19bc1228091084a00f47538e7101660f8c007805b0285006e00380fb0026006c0338042803715a400d40218042029200dc0111cbe00442e58eb100163c34009803f1a16342400d80c7009a018c76a823724d5006e2e58eb111ba031c78640078022118c23580131d0641fc00e827300da0da418b8ea71cce3ab472f8035008a056404f80e10da60a740c38189000e08cc74d401181260044009801b06d2002c968846b24063da200dc01100260194159801b08c640a4235800b009a00ac05b401b802641fc008c0130016006c16682bd04da0194048802301da00447048059006e009406a842500162b5405b81750116026c6be40118122004c00e842507c60f441ef801108ce038c03f804905a23d247a681091e3900460088f6900ce51ba024c01d011a119c03f82d100ea04f2011c0910022004c00e808d00ae3ebc21283d107be019c7d48f6908ce3eb4168849100ea3e3200dc01b08ce3dd401180912299008e008801300ca00240d4806700a9006e00e92990026008c00d801d09c63d1c00888f906a227bca3a8e6a8047004c021401d802601ac216801d08d6004c07d8009035214540114043885a06a2020c7b52766177468e402b80a2017200ec01300d600ac058801d0082275c00d825b0a1201bc02185b10a460cdc0244041803a010404e402b802600aa020c02500bd0076009806b003a0102028c07100a10106212806500e6001c11c822d0476020200ec06b00d200ac00e80b113ae28bc0f3804d008216fc03e8207217a067c4d5402b80d6008611b842d00c9007603484bd00d603ec0418099046608b492181c7224200ac010842d06d2025c04a81a904c205e41f5801d004a01dc33b813b1ed102660dd80070106011c09b9445202a452c04a90e90a3e0da412380ab20260b34808408180ca08dc04c8b5e80e703d400d823707ca322a034c00b00d1010e284806f071500fe01f804280d301ac02ec08100d10166815902304da3a9a01fc5bf0675006e1f8842500c9000e02e801b00ca004c001803b007e004c032803b00e6016405c407380ca006401d805d0006117c9dc8da7015a39b202ec0030026006c03680650076016405c845b25a201942cb80a70076016405c845b29ce01740f380190326138c057842b037604fc4898047025e036410b89ac80bb116ca738597032601fc0dd813f014601ca02cc05d00b102e675f904704da410a01fd2d101ae10ac01f401b80360192000c00103b5012e00081f2800b012c00240b780020702059c00108e502ae11480048153000468a40a780022532051c001058902860008180813b2054002409b8002247a04cc0011735025e0008a56812b000452a409180024622046c6350009022e00082748113000460b408780022bca041c00105bd0206000818280f300044dc406380022c02030c00113f1011e0008256808300044fb403b8ca20012017c001148500b60008c3c804b192c002401b8c9e0012001c0050906001404585690036000c0128f3e803715a400d400380c200040018f33005a3d6402083271ab2019483f855108be0672001c0031eb200b611f8e608007075c03081a70ad241fc023855900763ce40018187005a00ba030c5d51ec9011e193907f00160f12017c1e700c100b601781fb0d8d0096002802d0c621424012402d800a120c7b18e61003608fc83f8f58805306ec290401980020a9200bc01911c500360028017001a00a47a9848301063adc81f80e908d63df2014c0050002019432884830052018c4dc4029800a019432882cb00c626da00bc01700021f140324017801a023400084db0302042a006c001011a02f4009800d04ea26fc0ba80531db100360468029058e035405e8a3901fa005c05d800d097e137c01687ae8053000400280bd011a00a451c8275137e05d40238ed8805300140008065010e09cc06a8111017a023400b86510052020403c8ed902ea26e4241806280f301e416581751a3a3e3c3db8a81038501e600080790009020600080051f6605d475b8079808e26e2014c01701aa09cc08880bd011a057427387b70dba03bc01481510146062c1c14029800a01940ae808d09ce1edc36e80f10f6a1e643288f930906020200bc0d501fa01e404684db025a450c00b94c1000a019432786770b4600a4000800500ca19440ba89b901260224742809103ae08b474f4093808e001200bc001002d0246048900103b23a4a048c1cd03963b22046c06b01610226002808900c9022e1178f6281131944764408780020a940324083800a0194328904104da3ada03dc019121901de1f5920680df15fc002406d86d2002c968406789c60014324825080cb001400080651b5e3eaa032c0131d5603b44bb8f4b00fe01b202fc05300723aba02bc00503a615a432882311d9e0b347d2404d809a33d44e58a3d0b4a1aca026c00b1445012604780b1014a3882021c00b0063001401880b1011e))) (q (ReplayFast.packedGroup 4 0x2c9c031804d0b5a187c8f88006800b01ac058800500c601341268023082e06ec58d400580160b0c001806b016202f4002800f1d021ebc00680fd017612fc10095150142051a007c06b005a02c2002c0110bd601ac05884bf098603f416880a10016195c161800300d6003c05880bd115a051ca8a8005001a177c2ec80188023002c001806b016202f400b815d02ea22b40458011010e00540098184802f02c427087b320c223743434009808e014c10b802500123a82001c01300d6002c00b80b1046e10b40014025805e01e41238026802f002c0158017011600940ca85ab00c2022400981bb006500ae00580170116026c012402780a6085c0554017801601ac00b808f03ca1d5c0128195009e05a404285ab131206ec02540178016009c32b862102ea1dbc01893b3232600ac054801703762832018c1750eba1c94273802d802608da015c6b303ca0102013c02b00d6013401681750026009a016c00b002600c2015c00b01160654016402586da17ec2fe8e22804705d41758d1c800b086400240218076001200ec08b003a4d1200fc06b014100760b0808a8037171c07c80c50596000200cd07b0023105c043400f80320012004c249049a266a003c43501490016035801101f6001c0048005003a003c14a850906960072007c01d011a) (q (ReplayFast.packedGroup 3 0x1c0018001018e022c0528175000a195c3108009049a052c0dd876f14190026005800700060004063808b014a05d400286570c424d142d2800b0052367a003c00b00060004063808b014a05d400286570c4248d400e40058016000400180c701161884511824d00d602949d981290ead0006005806b0162000c05e8007000205740ba8063002608dc0068425115a0012000c0010012007c01c801300a639ea004c04d289201e2003c00b0002000c00d807a800b011c01240018016000c03580b1000a01ec0a580c5000209340168022800b000c0358005000e195c00780130011003e005820b138e01e2003c00b14a6) (ReplayFast.packedGroup 0 0x10806b0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39133 : (runProg 6 (evenMask 217) (s39133,get4 s39133 0) p39133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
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
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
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
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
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
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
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
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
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
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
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
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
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
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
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
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h56 h64 h68 h76 h84 h87 h90 h93 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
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
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s39133 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,Z7625,(R u1 Z5 1)⟩,⟨(R Z1100 u30 30),(R Z5130 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1990 7),Z5587,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),Z6532,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4391 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1365 u28 28),(R Z5246 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5725,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R Z3232 u64 64),(R Z6795 u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z623,(R Z4933 u117 117),Z623,Z623⟩,⟨Z1646,(R (R Z5351 u90 90) u127 127),Z1646,Z1646⟩,⟨Z2504,(R Z5976 u68 68),Z2504,Z2504⟩,⟨Z3500,Z6975,Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R Z5032 u117 117),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R Z1839 u44 44),Z5462,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u114 Z2695 114),Z6248,(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3666,Z7266,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4059 u90 90),(R Z7740 u28 28),(R u65 Z33 65)⟩,⟨Z1124,(R Z5155 u84 84),Z1124,Z1124⟩,⟨Z2052,(R Z5613 u117 117),Z2052,Z2052⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6596,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4527,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,Z5269,Z1393,Z1393⟩,⟨Z2342,Z5763,Z2342,Z2342⟩,⟨Z3325,(R Z6837 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4956,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1674 1),(R Z5377 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u114 Z2605 114),Z6032,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3533,Z7068,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z854 65),(R Z5060 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,(R Z5502 u127 127),Z1888,Z1888⟩,⟨Z2745,Z6313,Z2745,Z2745⟩,⟨Z3715,Z7443,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4129 u84 84),Z7789,(R u65 Z71 65)⟩,⟨Z1182,(R Z5193 u90 90),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5653,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6681,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z447,(R Z4659 u117 117),Z447,Z447⟩,⟨(R u126 Z1542 126),(R Z5308 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2403,Z5821,Z2403,Z2403⟩,⟨Z3376,(R Z6861 u68 68),Z3376,Z3376⟩⟩,⟨⟨Z701,(R (R Z4978 u93 93) u127 127),Z701,Z701⟩,⟨Z1743,(R (R Z5413 u90 90) u117 117),Z1743,Z1743⟩,⟨Z2635,Z6108,Z2635,Z2635⟩,⟨Z3591,Z7126,Z3591,Z3591⟩⟩,⟨⟨(R Z943 u23 23),(R (R Z5080 u84 84) u90 90),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1934,(R Z5525 u93 93),Z1934,Z1934⟩,⟨Z2836,Z6408,Z2836,Z2836⟩,⟨Z3784,Z7481,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z267,Z4247,Z267,Z267⟩,⟨(R u57 Z1245 57),(R Z5218 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5688,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6743 u68 68),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4910 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1606,(R (R Z5329 u90 90) u93 93),Z1606,Z1606⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z5871 u117 117) u127 127),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3439,Z6894,Z3439,Z3439⟩⟩,⟨⟨Z762,Z5000,Z762,Z762⟩,⟨(R Z1790 u43 43),Z5438,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2662,Z6176,Z2662,Z2662⟩,⟨Z3620,Z7161,Z3620,Z3620⟩⟩,⟨⟨Z1023,(R (R Z5103 u84 84) u93 93),Z1023,Z1023⟩,⟨Z1962,(R (R Z5550 u93 93) u127 127),Z1962,Z1962⟩,⟨(R (R u56 Z2899 56) u64 64),Z6473,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,⟨Z3830,Z7566,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3877,Z7636,(R u1 Z12 1)⟩,⟨Z1105,(R Z5136 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z5593,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),(R Z6539 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4415 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1372,Z5251,Z1372,Z1372⟩,⟨(R u108 Z2285 108),(R Z5731 u127 127),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u126 Z3302 126),(R Z6805 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4940 u90 90),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1652,(R Z5356 u90 90),Z1652,Z1652⟩,⟨(R u121 (R u114 Z2535 114) 121),(R (R Z5989 u28 28) u68 68),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3506,(R Z6995 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z817 1),(R Z5038 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1846 108),(R Z5469 u117 117),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2722,Z6264,Z2722,Z2722⟩,⟨Z3672,Z7285,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4081,(R Z7745 u28 28),(R u1 Z38 1)⟩,⟨Z1128,(R (R Z5168 u84 84) u117 117),Z1128,Z1128⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5627,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z3022 57),Z6612,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4551 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5276 u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2347,Z5769,Z2347,Z2347⟩,⟨Z3333,(R (R Z6841 u28 28) u68 68),Z3333,Z3333⟩⟩,⟨⟨Z680,(R Z4962 u117 117),Z680,Z680⟩,⟨(R u65 Z1692 65),(R Z5390 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6048,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3547,Z7074,Z3547,Z3547⟩⟩,⟨⟨Z866,(R Z5065 u84 84),Z866,Z866⟩,⟨Z1897,(R Z5509 u93 93),Z1897,Z1897⟩,⟨(R u62 Z2781 62),Z6329,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3738,(R Z7447 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4163 u84 84),Z7817,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u56 Z1197 56),(R Z5198 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2136,Z5661,Z2136,Z2136⟩,⟨(R u108 Z3105 108),Z6708,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z458,Z4703,Z458,Z458⟩,⟨Z1554,(R Z5314 u90 90),Z1554,Z1554⟩,⟨Z2411,(R Z5831 u127 127),Z2411,Z2411⟩,⟨Z3385,(R Z6876 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z707 7),Z4983,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u114 Z1752 114),(R Z5419 u93 93),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2646,Z6120,Z2646,Z2646⟩,⟨Z3596,(R Z7131 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z971,(R (R Z5086 u84 84) u90 90),Z971,Z971⟩,⟨(R Z1946 u46 46),(R (R Z5531 u93 93) u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2851 u23 23),Z6424,(R Z2851 u23 23),(R Z2851 u23 23)⟩,⟨Z3801,(R Z7491 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z271,(R Z4267 u90 90),Z271,Z271⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5223 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z5698 u117 117),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3199 126),(R Z6756 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4916 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5335 u90 90) u93 93),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2484,Z5898,Z2484,Z2484⟩,⟨Z3447,Z6899,Z3447,Z3447⟩⟩,⟨⟨(R u12 Z770 12),Z5007,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5443,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2666,Z6192,Z2666,Z2666⟩,⟨Z3642,(R Z7192 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R Z1047 u23 23),(R (R Z5110 u84 84) u93 93),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1968,(R Z5564 u93 93),Z1968,Z1968⟩,⟨(R (R u56 Z2904 56) u64 64),Z6492,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,⟨Z3835,Z7586,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R Z7689 u28 28),(R u1 Z16 1)⟩,⟨Z1113,(R Z5141 u84 84),Z1113,Z1113⟩,⟨(R u56 Z2036 56),Z5598,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2959 121),(R Z6560 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4441,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1378,(R Z5257 u127 127),Z1378,Z1378⟩,⟨Z2310,(R Z5737 u127 127),Z2310,Z2310⟩,⟨Z3317,(R Z6811 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z652,(R Z4945 u90 90),Z652,Z652⟩,⟨Z1656,(R (R Z5362 u90 90) u127 127),Z1656,Z1656⟩,⟨(R u121 Z2548 121),(R Z6000 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3517,Z7038,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z828 1),Z5049,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u108 Z1852 108),(R Z5484 u117 117),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2731,Z6284,Z2731,Z2731⟩,⟨Z3689,(R Z7322 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4095,(R Z7753 u28 28),(R u1 Z42 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5174 u84 84) u117 117),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u57 Z2089 57),Z5633,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),Z6636,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4583,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1459,Z5290,Z1459,Z1459⟩,⟨(R u126 Z2384 126),(R Z5779 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3341,(R (R Z6847 u28 28) u68 68),Z3341,Z3341⟩⟩,⟨⟨Z689,(R Z4967 u93 93),Z689,Z689⟩,⟨(R u65 Z1701 65),(R (R Z5396 u90 90) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2620,Z6068,Z2620,Z2620⟩,⟨Z3568,Z7080,Z3568,Z3568⟩⟩,⟨⟨(R u114 Z909 114),(R Z5071 u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5514 u93 93),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6348,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,⟨Z3756,(R Z7452 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z160,(R Z4191 u90 90),Z7848,Z160⟩,⟨(R u56 Z1202 56),(R Z5206 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5667,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u108 Z3117 108),(R Z6719 u68 68),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4717 u117 117) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1566,(R Z5319 u90 90),Z1566,Z1566⟩,⟨Z2425,(R Z5843 u117 117),Z2425,Z2425⟩,⟨Z3422,Z6886,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z716 7),Z4989,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u114 Z1757 114),(R Z5426 u93 93),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2651,(R Z6132 u28 28),Z2651,Z2651⟩,⟨Z3611,(R Z7136 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z977,(R Z5091 u84 84),Z977,Z977⟩,⟨Z1951,(R (R Z5538 u93 93) u117 117),Z1951,Z1951⟩,⟨(R u56 Z2882 56),Z6445,(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3808,(R Z7502 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z293,(R (R Z4299 u90 90) u117 117),Z293,Z293⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5231 u93 93) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2230 107),(R (R Z5704 u117 117) u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3207 126),(R (R Z6783 u28 28) u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z4921 u90 90),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1635,(R Z5340 u90 90),Z1635,Z1635⟩,⟨Z2490,Z5930,Z2490,Z2490⟩,⟨Z3454,Z6912,Z3454,Z3454⟩⟩,⟨⟨(R u12 Z775 12),Z5013,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1822,Z5449,Z1822,Z1822⟩,⟨Z2674,Z6212,Z2674,Z2674⟩,⟨Z3651,(R Z7217 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z1077,(R Z5115 u84 84),Z1077,Z1077⟩,⟨Z1973,(R Z5570 u93 93),Z1973,Z1973⟩,⟨(R u57 Z2937 57),Z6508,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z3859,(R Z7591 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,Z7725,(R u65 Z22 65)⟩,⟨Z1118,(R Z5149 u84 84),Z1118,Z1118⟩,⟨(R u56 Z2046 56),Z5606,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 Z2963 121),Z6576,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4463,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1389,Z5263,Z1389,Z1389⟩,⟨(R Z2319 u46 46),(R Z5748 u117 117),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3321,(R Z6818 u68 68),Z3321,Z3321⟩⟩,⟨⟨Z663,(R (R Z4951 u90 90) u127 127),Z663,Z663⟩,⟨(R u1 Z1663 1),(R Z5371 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 Z2596 114),(R Z6012 u68 68),(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3524,Z7051,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z845 65),(R Z5056 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1861 108),Z5492,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2740,Z6300,Z2740,Z2740⟩,⟨Z3708,(R Z7424 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4115,(R Z7768 u28 28),(R u65 Z67 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5186 u84 84) u127 127),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u121 Z2115 121),(R Z5646 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),Z6664,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4641,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1470 u30 30),(R Z5297 u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2391 126),(R (R Z5785 u117 117) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3355,(R Z6854 u68 68),Z3355,Z3355⟩⟩,⟨⟨Z693,(R Z4972 u93 93),Z693,Z693⟩,⟨Z1723,(R (R Z5402 u90 90) u127 127),Z1723,Z1723⟩,⟨Z2631,Z6084,Z2631,Z2631⟩,⟨Z3574,Z7102,Z3574,Z3574⟩⟩,⟨⟨Z932,(R (R Z5075 u84 84) u90 90),Z932,Z932⟩,⟨Z1924,(R (R Z5520 u93 93) u127 127),Z1924,Z1924⟩,⟨(R u56 Z2826 56),(R Z6364 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3761,Z7463,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4227,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,Z5210,Z1235,Z1235⟩,⟨(R u108 Z2175 108),Z5682,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6726 u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4906 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1578 u23 23),(R Z5325 u90 90),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R Z5849 u117 117) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3428,Z6890,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z723 7),Z4994,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1771,Z5431,Z1771,Z1771⟩,⟨Z2658,Z6152,Z2658,Z2658⟩,⟨Z3616,Z7147,Z3616,Z3616⟩⟩,⟨⟨Z986,(R Z5097 u84 84),Z986,Z986⟩,⟨Z1957,(R Z5544 u93 93),Z1957,Z1957⟩,⟨(R u56 Z2890 56),Z6460,(R u56 Z2890 56),(R u56 Z2890 56)⟩,⟨Z3826,Z7520,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z4371 u93 93),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1359,Z5237,Z1359,Z1359⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5712,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3228,(R Z6788 u68 68),Z3228,Z3228⟩⟩,⟨⟨Z615,Z4926,Z615,Z615⟩,⟨Z1640,(R Z5345 u90 90),Z1640,Z1640⟩,⟨(R u108 Z2497 108),(R Z5960 u68 68),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3469,(R Z6949 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z782,Z5019,Z782,Z782⟩,⟨Z1830,Z5454,Z1830,Z1830⟩,⟨(R u56 Z2684 56),Z6232,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3658,(R Z7255 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z1083,(R (R Z5123 u84 84) u117 117),Z1083,Z1083⟩,⟨(R u7 Z1981 7),(R (R Z5580 u93 93) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z6524,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3863,(R Z7596 u28 28),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,Z7626,(R u1 Z6 1)⟩,⟨(R Z1101 u30 30),(R Z5131 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1992 7),Z5588,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),(R Z6533 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4403 u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1368,Z5247,Z1368,Z1368⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5727,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R Z3233 u64 64),(R (R Z6796 u28 28) u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z625,(R Z4937 u90 90),Z625,Z625⟩,⟨Z1649,(R Z5352 u90 90),Z1649,Z1649⟩,⟨Z2507,(R Z5980 u68 68),Z2507,Z2507⟩,⟨Z3501,(R Z6982 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5034,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R Z1843 u44 44),Z5465,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u114 Z2706 114),Z6252,(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3668,Z7267,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4067 u93 93),(R Z7741 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1125,(R (R Z5156 u84 84) u127 127),Z1125,Z1125⟩,⟨Z2067,Z5615,Z2067,Z2067⟩,⟨Z3018,Z6600,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),Z4535,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1427,Z5270,Z1427,Z1427⟩,⟨Z2344,(R Z5764 u117 117),Z2344,Z2344⟩,⟨Z3326,(R Z6838 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4958,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1677 1),(R (R Z5378 u90 90) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6036,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3534,Z7071,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z856 65),(R Z5061 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R Z5504 u117 117),Z1893,Z1893⟩,⟨Z2772,Z6316,Z2772,Z2772⟩,⟨Z3733,(R Z7444 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4131 u84 84),Z7798,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1193,(R Z5195 u90 90),Z1193,Z1193⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5655,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6685,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u12 Z452 12),Z4667,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u126 Z1546 126),(R (R Z5309 u117 117) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2404,(R Z5822 u127 127),Z2404,Z2404⟩,⟨Z3378,(R Z6864 u68 68),Z3378,Z3378⟩⟩,⟨⟨Z702,Z4979,Z702,Z702⟩,⟨(R u114 Z1744 114),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2642,Z6111,Z2642,Z2642⟩,⟨Z3593,(R Z7128 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z958,(R (R Z5081 u84 84) u90 90),Z958,Z958⟩,⟨Z1937,(R Z5527 u93 93),Z1937,Z1937⟩,⟨Z2837,(R Z6412 u28 28),Z2837,Z2837⟩,⟨Z3786,Z7482,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z268,(R Z4251 u127 127),Z268,Z268⟩,⟨(R u57 Z1248 57),Z5220,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5689 u117 117),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3195 126),(R Z6746 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4911 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1614,(R (R Z5330 u90 90) u93 93),Z1614,Z1614⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5874 u68 68),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3443,Z6895,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z764 12),(R Z5001 u127 127),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R Z1791 u43 43),(R Z5439 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2663,Z6180,Z2663,Z2663⟩,⟨Z3632,Z7165,Z3632,Z3632⟩⟩,⟨⟨Z1032,(R (R Z5105 u84 84) u93 93),Z1032,Z1032⟩,⟨Z1963,(R Z5559 u93 93),Z1963,Z1963⟩,⟨(R (R u56 Z2900 56) u64 64),Z6476,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3831,(R Z7568 u28 28),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3878,(R Z7647 u28 28),(R u1 Z13 1)⟩,⟨Z1107,(R (R Z5137 u84 84) u127 127),Z1107,Z1107⟩,⟨(R u7 Z1997 7),(R Z5594 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R Z6549 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4419 u93 93) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1373,Z5253,Z1373,Z1373⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5733,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨(R u126 Z3303 126),(R Z6807 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R Z4941 u90 90),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1653,(R Z5358 u90 90),Z1653,Z1653⟩,⟨(R u121 (R u114 Z2541 114) 121),(R (R Z5991 u28 28) u68 68),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3509,(R Z6996 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u1 Z821 1),Z5040,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1847,(R Z5472 u127 127),Z1847,Z1847⟩,⟨Z2723,Z6268,Z2723,Z2723⟩,⟨Z3674,Z7292,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4089,(R Z7746 u28 28),(R u1 Z39 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5170 u84 84),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5628 u117 117),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z3029 57),Z6620,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4559,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5285,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2377 126),(R Z5770 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3335,(R (R Z6843 u28 28) u68 68),Z3335,Z3335⟩⟩,⟨⟨Z683,Z4964,Z683,Z683⟩,⟨(R u65 Z1694 65),(R Z5392 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u114 Z2612 114) u122 122),Z6052,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3563,Z7075,Z3563,Z3563⟩⟩,⟨⟨Z875,(R Z5066 u84 84),Z875,Z875⟩,⟨Z1902,(R Z5510 u93 93),Z1902,Z1902⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6331,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3739,(R Z7448 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4171 u84 84),Z7825,(R u12 Z155 12)⟩,⟨Z1199,(R Z5200 u90 90),Z1199,Z1199⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5662 u127 127),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u108 Z3114 108),Z6712,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z459,(R Z4707 u127 127),Z459,Z459⟩,⟨Z1557,(R Z5315 u90 90),Z1557,Z1557⟩,⟨Z2415,(R Z5833 u117 117),Z2415,Z2415⟩,⟨Z3386,(R Z6883 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z710 7),Z4984,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u114 Z1754 114),(R Z5421 u93 93),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2647,Z6124,Z2647,Z2647⟩,⟨Z3608,(R Z7132 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z973,(R (R (R Z5087 u84 84) u90 90) u127 127),Z973,Z973⟩,⟨(R Z1948 u46 46),(R Z5532 u93 93),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z6428,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,⟨Z3803,Z7496,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z290,(R Z4275 u90 90),Z290,Z290⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5225 u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5700,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3201 126),(R Z6757 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4917 u84 84) u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u108 Z2485 108),Z5906,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3449,Z6900,Z3449,Z3449⟩⟩,⟨⟨(R u12 Z771 12),(R Z5008 u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1818,Z5444,Z1818,Z1818⟩,⟨(R u56 Z2671 56),(R Z6196 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3644,Z7194,Z3644,Z3644⟩⟩,⟨⟨(R Z1049 u23 23),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1969,(R (R Z5565 u93 93) u127 127),Z1969,Z1969⟩,⟨(R u57 Z2933 57),(R Z6496 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3839,(R Z7588 u28 28),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R Z7690 u28 28),(R u1 Z17 1)⟩,⟨Z1114,(R (R Z5144 u84 84) u117 117),Z1114,Z1114⟩,⟨Z2041,Z5600,Z2041,Z2041⟩,⟨(R u121 Z2960 121),(R Z6565 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4451,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1379,Z5258,Z1379,Z1379⟩,⟨Z2313,(R Z5743 u117 117),Z2313,Z2313⟩,⟨Z3318,(R Z6813 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z653,(R Z4947 u90 90),Z653,Z653⟩,⟨Z1657,(R Z5365 u90 90),Z1657,Z1657⟩,⟨(R u114 Z2587 114),(R Z6004 u68 68),(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3519,Z7042,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z830 1),(R Z5050 u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u108 Z1855 108),Z5486,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2732,Z6288,Z2732,Z2732⟩,⟨Z3690,Z7390,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4103,(R Z7754 u28 28),(R u1 Z44 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5176 u84 84),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u57 Z2100 57),Z5636,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6644,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4587 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R Z5291 u127 127),Z1461,Z1461⟩,⟨(R u126 Z2386 126),Z5781,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3351,(R Z6848 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z690,(R Z4968 u93 93),Z690,Z690⟩,⟨(R u65 Z1704 65),(R Z5398 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,Z6076,Z2623,Z2623⟩,⟨Z3569,Z7090,Z3569,Z3569⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5072 u84 84) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5516 u93 93),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6352,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,⟨Z3758,Z7456,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4199 u93 93),Z7852,(R u12 Z161 12)⟩,⟨(R Z1203 u23 23),(R (R Z5207 u90 90) u127 127),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u108 Z2166 108),(R Z5668 u117 117),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3119 u122 122),(R Z6720 u68 68),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4719 u117 117) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1569,(R Z5320 u90 90),Z1569,Z1569⟩,⟨(R Z2426 u43 43),Z5845,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3424,Z6887,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z719 7),(R Z4990 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 Z1758 114),(R (R Z5427 u93 93) u117 117),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2652,Z6136,Z2652,Z2652⟩,⟨Z3613,Z7140,Z3613,Z3613⟩⟩,⟨⟨Z980,(R Z5092 u84 84),Z980,Z980⟩,⟨Z1953,(R Z5540 u93 93),Z1953,Z1953⟩,⟨(R u56 Z2884 56),Z6448,(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨Z3809,Z7505,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4307 u90 90),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1341,(R Z5233 u93 93),Z1341,Z1341⟩,⟨(R u107 Z2233 107),(R Z5707 u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3208 126),(R Z6785 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z599,Z4922,Z599,Z599⟩,⟨Z1637,(R Z5341 u90 90),Z1637,Z1637⟩,⟨(R u108 Z2491 108),Z5942,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3455,Z6927,Z3455,Z3455⟩⟩,⟨⟨(R u12 Z776 12),Z5014,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1824,(R Z5450 u117 117),Z1824,Z1824⟩,⟨Z2675,Z6216,Z2675,Z2675⟩,⟨Z3653,(R Z7248 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z1079,(R Z5117 u84 84),Z1079,Z1079⟩,⟨Z1974,(R (R Z5571 u93 93) u127 127),Z1974,Z1974⟩,⟨(R u57 Z2938 57),Z6512,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3860,(R Z7592 u28 28),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,Z7732,(R u65 Z23 65)⟩,⟨Z1119,(R Z5150 u84 84),Z1119,Z1119⟩,⟨(R u56 Z2047 56),Z5609,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6580,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4467 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,(R Z5264 u117 117),Z1390,Z1390⟩,⟨(R Z2320 u46 46),(R (R Z5749 u117 117) u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3322,(R (R Z6819 u28 28) u68 68),Z3322,Z3322⟩⟩,⟨⟨(R Z673 u30 30),Z4953,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u1 Z1666 1),(R (R Z5372 u90 90) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u114 Z2598 114),(R Z6020 u68 68),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3527,Z7053,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5057 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R Z5493 u127 127),Z1871,Z1871⟩,⟨Z2741,Z6304,Z2741,Z2741⟩,⟨Z3710,(R Z7434 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4119 u127 127),Z7769,(R u65 Z68 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5188 u84 84) u117 117),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u121 Z2117 121),(R Z5648 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6668,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z436,Z4643,Z436,Z436⟩,⟨(R Z1471 u30 30),(R Z5303 u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2393 126),(R Z5788 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3372,(R Z6856 u68 68),Z3372,Z3372⟩⟩,⟨⟨Z695,(R Z4974 u93 93),Z695,Z695⟩,⟨Z1734,(R (R Z5408 u90 90) u117 117),Z1734,Z1734⟩,⟨Z2632,Z6092,Z2632,Z2632⟩,⟨Z3575,Z7105,Z3575,Z3575⟩⟩,⟨⟨(R Z938 u23 23),(R (R Z5076 u84 84) u90 90),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1925,(R Z5521 u93 93),Z1925,Z1925⟩,⟨(R u56 Z2827 56),Z6368,(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3762,Z7466,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4235,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1239 57),Z5211,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2177 108),(R Z5683 u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6733 u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4907 u84 84) u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1579 u23 23),(R (R Z5326 u90 90) u127 127),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2454,(R Z5852 u127 127),Z2454,Z2454⟩,⟨Z3433,(R Z6891 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z725 7),Z4995,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1787 u43 43),Z5433,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2659,Z6160,Z2659,Z2659⟩,⟨Z3617,Z7153,Z3617,Z3617⟩⟩,⟨⟨Z989,(R (R Z5098 u84 84) u117 117),Z989,Z989⟩,⟨Z1959,(R Z5546 u93 93),Z1959,Z1959⟩,⟨(R u56 Z2891 56),Z6464,(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3827,Z7521,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4379 u93 93),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1360,Z5239,Z1360,Z1360⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z5713 u117 117),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3229,(R Z6791 u68 68),Z3229,Z3229⟩⟩,⟨⟨Z618,Z4927,Z618,Z618⟩,⟨Z1642,(R Z5347 u90 90),Z1642,Z1642⟩,⟨(R u108 Z2498 108),(R Z5964 u68 68),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3488,Z6952,Z3488,Z3488⟩⟩,⟨⟨Z800,(R Z5020 u127 127),Z800,Z800⟩,⟨Z1831,Z5456,Z1831,Z1831⟩,⟨(R u56 Z2685 56),Z6236,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3661,(R Z7256 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z1088,(R Z5125 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1984 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2943 57),Z6525,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3864,Z7605,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,Z7632,(R u1 Z7 1)⟩,⟨(R Z1102 u30 30),(R Z5133 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1993 7),Z5590,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2948 57),(R Z6535 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4407 u93 93) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1369,Z5248,Z1369,Z1369⟩,⟨(R u108 Z2279 108),(R Z5728 u117 117),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R Z3234 u64 64),(R Z6801 u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z632,(R (R Z4938 u90 90) u93 93),Z632,Z632⟩,⟨Z1650,(R Z5353 u90 90),Z1650,Z1650⟩,⟨(R u57 Z2518 57),(R Z5984 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3503,Z6985,Z3503,Z3503⟩⟩,⟨⟨Z811,(R Z5035 u127 127),Z811,Z811⟩,⟨(R Z1844 u44 44),Z5466,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6256 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3670,Z7273,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4071,(R Z7742 u28 28),(R u1 Z36 1)⟩,⟨Z1126,(R Z5165 u84 84),Z1126,Z1126⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5616 u127 127),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u57 Z3019 57),Z6604,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4539 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5273 u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2345,Z5766,Z2345,Z2345⟩,⟨Z3328,(R (R Z6839 u28 28) u68 68),Z3328,Z3328⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4959,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1678 1),(R Z5380 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6040,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3545,(R Z7072 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z859,(R Z5062 u84 84),Z859,Z859⟩,⟨Z1894,(R (R Z5505 u117 117) u127 127),Z1894,Z1894⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6324,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3735,(R Z7445 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4139 u84 84),Z7801,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1194,(R Z5196 u90 90),Z1194,Z1194⟩,⟨(R u121 Z2126 121),Z5658,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6688,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4671 u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5312 u127 127),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2405,(R Z5828 u117 117),Z2405,Z2405⟩,⟨Z3382,(R Z6867 u68 68),Z3382,Z3382⟩⟩,⟨⟨Z703,Z4980,Z703,Z703⟩,⟨(R u114 Z1746 114),(R (R Z5417 u90 90) u127 127),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2643,Z6112,Z2643,Z2643⟩,⟨Z3594,(R Z7129 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u87 Z961 87),(R (R Z5083 u84 84) u90 90),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1940,(R (R Z5528 u93 93) u117 117),Z1940,Z1940⟩,⟨Z2839,Z6416,Z2839,Z2839⟩,⟨Z3787,Z7488,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4259 u90 90) u93 93),Z269,Z269⟩,⟨(R u121 Z1276 121),(R Z5221 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5691,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 Z3197 126),(R Z6753 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z4913 u84 84),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5332 u90 90) u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5878,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3445,Z6896,Z3445,Z3445⟩⟩,⟨⟨Z768,Z5002,Z768,Z768⟩,⟨(R u107 Z1799 107),Z5441,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2664,Z6184,Z2664,Z2664⟩,⟨Z3633,Z7166,Z3633,Z3633⟩⟩,⟨⟨(R Z1044 u23 23),(R (R Z5107 u84 84) u93 93),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1965,(R Z5561 u93 93),Z1965,Z1965⟩,⟨(R (R u56 Z2902 56) u64 64),Z6484,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,⟨Z3832,(R Z7578 u28 28),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3879,Z7680,(R u1 Z14 1)⟩,⟨Z1108,(R Z5138 u84 84),Z1108,Z1108⟩,⟨Z2030,Z5596,Z2030,Z2030⟩,⟨(R u121 Z2957 121),(R Z6551 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4427,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1374,(R Z5254 u117 117),Z1374,Z1374⟩,⟨Z2295,(R Z5734 u117 117),Z2295,Z2295⟩,⟨(R u126 Z3306 126),(R (R Z6808 u28 28) u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z4942 u90 90),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1654,(R (R Z5359 u90 90) u117 117),Z1654,Z1654⟩,⟨(R u121 (R u114 Z2542 114) 121),(R (R Z5992 u28 28) u68 68),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3512,Z7011,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z823 1),(R Z5041 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z1849 108),Z5481,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2726,Z6272,Z2726,Z2726⟩,⟨Z3675,(R Z7297 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4091,(R Z7749 u28 28),(R u1 Z40 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5171 u84 84) u127 127),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5630,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z3031 57),Z6628,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4571,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5287,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2380 126),Z5772,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3337,(R (R Z6845 u28 28) u68 68),Z3337,Z3337⟩⟩,⟨⟨Z684,(R Z4965 u127 127),Z684,Z684⟩,⟨(R u65 Z1695 65),(R (R Z5393 u90 90) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z6056,Z2613,Z2613⟩,⟨Z3564,Z7077,Z3564,Z3564⟩⟩,⟨⟨(R Z887 u50 50),(R Z5068 u84 84),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R (R Z1918 u103 103) u117 117),(R Z5511 u93 93),(R (R Z1918 u103 103) u117 117),(R (R Z1918 u103 103) u117 117)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6332,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3741,(R Z7450 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4183 u84 84),Z7832,(R u12 Z158 12)⟩,⟨(R u56 Z1200 56),(R Z5201 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5664,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3115,(R Z6713 u68 68),Z3115,Z3115⟩⟩,⟨⟨Z473,(R Z4713 u117 117),Z473,Z473⟩,⟨Z1560,(R Z5316 u90 90),Z1560,Z1560⟩,⟨Z2417,(R (R Z5834 u117 117) u127 127),Z2417,Z2417⟩,⟨Z3388,Z6884,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z713 7),Z4986,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u114 Z1755 114),(R Z5423 u93 93),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2648,Z6128,Z2648,Z2648⟩,⟨Z3609,(R Z7134 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z974,(R (R Z5088 u84 84) u93 93),Z974,Z974⟩,⟨(R Z1949 u46 46),(R Z5534 u93 93),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2879 56),Z6432,(R u56 Z2879 56),(R u56 Z2879 56)⟩,⟨Z3805,Z7499,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z291,(R Z4283 u90 90),Z291,Z291⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5227 u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z5701 u127 127),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3202 126),(R Z6759 u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4919 u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5338 u90 90) u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2487 108),Z5910,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3451,Z6909,Z3451,Z3451⟩⟩,⟨⟨Z773,Z5010,Z773,Z773⟩,⟨Z1819,Z5446,Z1819,Z1819⟩,⟨(R u56 Z2672 56),Z6200,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3645,Z7197,Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z5113 u84 84) u93 93),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z1971,(R Z5567 u93 93),Z1971,Z1971⟩,⟨(R u57 Z2935 57),Z6500,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3854,(R Z7589 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R Z7695 u28 28),(R u1 Z18 1)⟩,⟨Z1115,(R Z5146 u84 84),Z1115,Z1115⟩,⟨(R u56 Z2042 56),Z5601,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2961 121),(R Z6568 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4455 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1381,Z5260,Z1381,Z1381⟩,⟨(R Z2316 u46 46),Z5745,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3319,(R Z6816 u68 68),Z3319,Z3319⟩⟩,⟨⟨Z654,(R (R Z4948 u90 90) u117 117),Z654,Z654⟩,⟨Z1658,(R Z5366 u90 90),Z1658,Z1658⟩,⟨(R u114 Z2589 114),(R Z6008 u68 68),(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3521,(R Z7043 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z840 65),(R Z5052 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1856,(R Z5487 u127 127),Z1856,Z1856⟩,⟨Z2735,Z6292,Z2735,Z2735⟩,⟨Z3691,Z7397,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4105 u117 117),(R Z7761 u28 28),(R u1 Z45 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R Z5177 u84 84) u127 127),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u57 Z2102 57),(R Z5637 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3048 121),Z6652,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4623,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1464,(R Z5294 u117 117),Z1464,Z1464⟩,⟨(R u126 Z2388 126),(R Z5782 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3352,(R Z6849 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z691,(R Z4969 u93 93),Z691,Z691⟩,⟨Z1706,(R (R Z5399 u90 90) u117 117),Z1706,Z1706⟩,⟨Z2626,Z6080,Z2626,Z2626⟩,⟨Z3570,Z7093,Z3570,Z3570⟩⟩,⟨⟨Z917,(R (R Z5073 u84 84) u90 90),Z917,Z917⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z5517 u93 93) u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u126 Z2818 126),Z6356,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3759,Z7459,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z164,Z4201,Z164,Z164⟩,⟨(R u87 Z1210 87),(R Z5208 u93 93),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2171,Z5670,Z2171,Z2171⟩,⟨Z3124,(R Z6723 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4731 u127 127),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1574 u23 23),(R Z5322 u90 90),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R Z2427 u43 43),(R Z5846 u127 127),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3425,Z6888,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z720 7),Z4991,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1760,(R Z5429 u93 93),Z1760,Z1760⟩,⟨Z2655,Z6144,Z2655,Z2655⟩,⟨Z3614,Z7143,Z3614,Z3614⟩⟩,⟨⟨Z982,(R Z5094 u84 84),Z982,Z982⟩,⟨Z1954,(R (R Z5541 u93 93) u127 127),Z1954,Z1954⟩,⟨(R u56 Z2885 56),Z6452,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3823,(R Z7512 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4311 u90 90) u127 127),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1352,(R (R Z5234 u93 93) u127 127),Z1352,Z1352⟩,⟨(R u107 Z2234 107),Z5709,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3209 126),(R Z6786 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z602,(R Z4923 u93 93),Z602,Z602⟩,⟨Z1638,(R Z5342 u90 90),Z1638,Z1638⟩,⟨(R u108 Z2493 108),Z5950,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3456,(R Z6936 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u12 Z777 12),Z5016,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1825,Z5452,Z1825,Z1825⟩,⟨Z2676,Z6224,Z2676,Z2676⟩,⟨Z3654,(R Z7250 u28 28),Z3654,Z3654⟩⟩,⟨⟨Z1080,(R Z5119 u84 84),Z1080,Z1080⟩,⟨Z1975,(R (R Z5577 u93 93) u117 117),Z1975,Z1975⟩,⟨(R u57 Z2939 57),Z6513,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3861,(R Z7594 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4055,(R Z7736 u28 28),(R u65 Z31 65)⟩,⟨Z1121,(R Z5152 u84 84),Z1121,Z1121⟩,⟨Z2048,Z5610,Z2048,Z2048⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6584,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,Z4495,Z387,Z387⟩,⟨Z1391,Z5266,Z1391,Z1391⟩,⟨Z2321,(R Z5752 u127 127),Z2321,Z2321⟩,⟨Z3323,(R (R Z6829 u28 28) u68 68),Z3323,Z3323⟩⟩,⟨⟨(R Z674 u46 46),Z4954,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u1 Z1669 1),(R Z5374 u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u114 Z2599 114),(R Z6024 u68 68),(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3528,(R Z7058 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z851 65),(R Z5058 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,(R Z5499 u117 117),Z1879,Z1879⟩,⟨Z2743,Z6308,Z2743,Z2743⟩,⟨Z3712,Z7439,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4125 u84 84) u90 90),Z7771,(R u65 Z69 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u121 Z2119 121),(R (R Z5649 u117 117) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,Z6672,Z3071,Z3071⟩⟩,⟨⟨Z440,(R Z4647 u127 127),Z440,Z440⟩,⟨(R Z1472 u30 30),Z5305,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2394 126),Z5818,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3373,(R Z6857 u68 68),Z3373,Z3373⟩⟩,⟨⟨Z699,(R (R Z4975 u93 93) u117 117),Z699,Z699⟩,⟨(R Z1735 u50 50),(R Z5410 u90 90),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2633,Z6100,Z2633,Z2633⟩,⟨Z3579,Z7116,Z3579,Z3579⟩⟩,⟨⟨(R Z940 u23 23),(R (R Z5077 u84 84) u90 90),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1928,(R Z5522 u93 93),Z1928,Z1928⟩,⟨(R u56 Z2828 56),Z6400,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3763,Z7469,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4239 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1242 57),Z5212,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2187 u122 122),Z5685,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6737 u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z493,(R Z4908 u84 84),Z493,Z493⟩,⟨(R u87 Z1584 87),(R (R Z5327 u90 90) u93 93),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2463,(R Z5864 u117 117),Z2463,Z2463⟩,⟨Z3434,Z6892,Z3434,Z3434⟩⟩,⟨⟨Z758,Z4997,Z758,Z758⟩,⟨Z1788,Z5435,Z1788,Z1788⟩,⟨Z2660,Z6168,Z2660,Z2660⟩,⟨Z3618,Z7156,Z3618,Z3618⟩⟩,⟨⟨(R Z992 u28 28),(R Z5100 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1960,(R (R Z5547 u93 93) u117 117),Z1960,Z1960⟩,⟨(R u56 Z2894 56),Z6468,(R u56 Z2894 56),(R u56 Z2894 56)⟩,⟨Z3828,(R Z7522 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4381 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1363 u28 28),(R Z5243 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5715,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3230,(R Z6793 u68 68),Z3230,Z3230⟩⟩,⟨⟨Z620,Z4929,Z620,Z620⟩,⟨Z1643,(R (R Z5348 u90 90) u117 117),Z1643,Z1643⟩,⟨(R u108 Z2499 108),(R Z5968 u68 68),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3489,(R Z6961 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),Z5029,(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨Z1834,Z5457,Z1834,Z1834⟩,⟨Z2686,Z6240,Z2686,Z2686⟩,⟨Z3663,Z7260,Z3663,Z3663⟩⟩,⟨⟨Z1089,(R Z5127 u84 84),Z1089,Z1089⟩,⟨(R u7 Z1986 7),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2944 57),Z6528,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3866,Z7607,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R Z7633 u28 28),(R u1 Z11 1)⟩,⟨Z1103,(R (R Z5134 u84 84) u117 117),Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z5591,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2954 121),(R Z6536 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4413 u93 93),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1370,Z5250,Z1370,Z1370⟩,⟨(R u108 Z2280 108),Z5730,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3235 u64 64),(R Z6804 u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z4939 u90 90),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1651,(R Z5355 u90 90),Z1651,Z1651⟩,⟨(R u57 Z2522 57),(R Z5988 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3505,(R Z6993 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z814 1),Z5037,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1845,Z5468,Z1845,Z1845⟩,⟨Z2720,Z6260,Z2720,Z2720⟩,⟨Z3671,Z7278,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4079,(R Z7743 u28 28),(R u1 Z37 1)⟩,⟨Z1127,(R Z5167 u84 84),Z1127,Z1127⟩,⟨(R (R Z2078 u72 72) u103 103),Z5625,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u57 Z3020 57),Z6608,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4547,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5275,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2346,(R Z5767 u127 127),Z2346,Z2346⟩,⟨Z3331,(R (R Z6840 u28 28) u68 68),Z3331,Z3331⟩⟩,⟨⟨Z679,Z4961,Z679,Z679⟩,⟨(R u65 Z1689 65),(R (R Z5381 u90 90) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6044,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3546,Z7073,Z3546,Z3546⟩⟩,⟨⟨Z864,(R Z5063 u84 84),Z864,Z864⟩,⟨Z1895,(R Z5508 u127 127),Z1895,Z1895⟩,⟨(R u62 Z2780 62),Z6328,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3737,(R Z7446 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4149 u84 84),Z7810,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u56 Z1195 56),(R Z5197 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 Z2128 121),(R Z5659 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3102,Z6704,Z3102,Z3102⟩⟩,⟨⟨(R u12 Z456 12),(R Z4695 u117 117),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1553,(R (R Z5313 u90 90) u93 93),Z1553,Z1553⟩,⟨Z2409,Z5830,Z2409,Z2409⟩,⟨Z3384,(R Z6869 u68 68),Z3384,Z3384⟩⟩,⟨⟨Z704,Z4981,Z704,Z704⟩,⟨(R u114 Z1750 114),(R Z5418 u93 93),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2645,Z6116,Z2645,Z2645⟩,⟨Z3595,(R Z7130 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5084 u84 84) u90 90) u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1945 u46 46),(R Z5530 u93 93),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2842,Z6420,Z2842,Z2842⟩,⟨Z3789,Z7490,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z270,(R Z4263 u90 90),Z270,Z270⟩,⟨(R u121 Z1277 121),(R Z5222 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5692 u127 127),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3198 126),(R (R Z6754 u28 28) u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4914 u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5333 u90 90) u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5890,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3446,Z6898,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z769 12),Z5005,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u107 Z1805 107),(R Z5442 u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2665,Z6188,Z2665,Z2665⟩,⟨Z3635,Z7172,Z3635,Z3635⟩⟩,⟨⟨(R Z1046 u23 23),(R (R Z5108 u84 84) u93 93),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1966,(R (R Z5562 u93 93) u117 117),Z1966,Z1966⟩,⟨(R (R u56 Z2903 56) u64 64),Z6488,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,⟨Z3833,Z7583,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R Z7688 u28 28),(R u1 Z15 1)⟩,⟨Z1112,(R Z5140 u84 84),Z1112,Z1112⟩,⟨(R u56 Z2033 56),(R Z5597 u127 127),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u121 Z2958 121),(R Z6552 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4437,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,Z5256,Z1375,Z1375⟩,⟨Z2308,Z5736,Z2308,Z2308⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6810 u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z4944 u90 90),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1655,(R Z5361 u90 90),Z1655,Z1655⟩,⟨(R u121 Z2547 121),(R Z5996 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3515,Z7036,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z827 1),(R Z5047 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1850,Z5483,Z1850,Z1850⟩,⟨Z2729,Z6276,Z2729,Z2729⟩,⟨Z3677,Z7302,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4093,(R Z7752 u28 28),(R u1 Z41 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5173 u84 84),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2083,(R Z5631 u127 127),Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z6632,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4575 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5288 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2382 126),(R Z5773 u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3339,(R (R Z6846 u28 28) u68 68),Z3339,Z3339⟩⟩,⟨⟨Z686,(R Z4966 u93 93),Z686,Z686⟩,⟨(R u65 Z1698 65),(R Z5395 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,Z6060,Z2619,Z2619⟩,⟨Z3566,Z7079,Z3566,Z3566⟩⟩,⟨⟨(R u114 Z897 114),(R (R Z5069 u84 84) u117 117),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5513 u93 93),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u62 Z2792 62),Z6340,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3754,(R Z7451 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4187 u84 84) u127 127),Z7835,(R u12 Z159 12)⟩,⟨(R u56 Z1201 56),(R (R Z5204 u90 90) u117 117),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R Z2161 u46 46),Z5665,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u108 Z3116 108),(R Z6717 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z484,(R Z4715 u117 117),Z484,Z484⟩,⟨Z1563,(R Z5317 u90 90),Z1563,Z1563⟩,⟨(R Z2423 u43 43),(R Z5837 u127 127),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3390,Z6885,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z714 7),(R Z4987 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1756,(R Z5424 u93 93),Z1756,Z1756⟩,⟨Z2649,(R Z6131 u28 28),Z2649,Z2649⟩,⟨Z3610,(R Z7135 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z976,(R Z5090 u84 84),Z976,Z976⟩,⟨(R Z1950 u46 46),(R Z5535 u93 93),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2881 56),Z6440,(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨Z3806,Z7500,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z292,(R Z4295 u90 90),Z292,Z292⟩,⟨(R Z1312 u28 28),(R Z5228 u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2226 107),(R Z5703 u117 117),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3203 126),(R Z6762 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R (R Z4920 u84 84) u127 127),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1633,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1633,Z1633⟩,⟨Z2489,Z5918,Z2489,Z2489⟩,⟨Z3452,Z6911,Z3452,Z3452⟩⟩,⟨⟨Z774,(R Z5011 u127 127),Z774,Z774⟩,⟨Z1821,Z5447,Z1821,Z1821⟩,⟨(R u56 Z2673 56),Z6208,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3649,Z7200,Z3649,Z3649⟩⟩,⟨⟨Z1076,(R (R (R Z5114 u84 84) u93 93) u127 127),Z1076,Z1076⟩,⟨Z1972,(R (R Z5568 u93 93) u117 117),Z1972,Z1972⟩,⟨(R u57 Z2936 57),Z6504,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3858,(R Z7590 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,Z7703,(R u65 Z21 65)⟩,⟨Z1116,(R (R Z5147 u84 84) u127 127),Z1116,Z1116⟩,⟨(R u56 Z2044 56),(R Z5604 u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2962 121),Z6572,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4461,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1388,Z5261,Z1388,Z1388⟩,⟨(R Z2318 u46 46),(R Z5746 u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3320,(R Z6817 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z657,(R Z4950 u90 90),Z657,Z657⟩,⟨Z1659,(R (R Z5369 u90 90) u117 117),Z1659,Z1659⟩,⟨(R u114 Z2590 114),(R Z6009 u68 68),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3522,Z7048,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5053 u117 117) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1858 108),(R Z5490 u117 117),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2738,Z6296,Z2738,Z2738⟩,⟨Z3707,(R Z7413 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4107 u117 117),(R Z7762 u28 28),(R u65 Z66 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5183 u84 84) u117 117),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5645,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6656,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4631,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u30 30),Z5296,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2390 126),(R Z5784 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3353,(R Z6851 u68 68),Z3353,Z3353⟩⟩,⟨⟨Z692,(R Z4971 u93 93),Z692,Z692⟩,⟨Z1712,(R Z5401 u90 90),Z1712,Z1712⟩,⟨Z2629,Z6081,Z2629,Z2629⟩,⟨Z3572,(R Z7097 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z926,(R (R (R Z5074 u84 84) u90 90) u93 93),Z926,Z926⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5519 u93 93),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z2825,Z6360,Z2825,Z2825⟩,⟨Z3760,Z7461,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4203,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5209,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u108 Z2173 108),Z5680,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6725 u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4905 u84 84) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1577 u23 23),(R (R Z5323 u90 90) u117 117),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u107 Z2428 107),(R Z5848 u117 117),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3427,Z6889,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),Z4992,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,(R (R Z5430 u93 93) u127 127),Z1765,Z1765⟩,⟨Z2657,Z6148,Z2657,Z2657⟩,⟨Z3615,Z7146,Z3615,Z3615⟩⟩,⟨⟨Z983,(R Z5095 u84 84),Z983,Z983⟩,⟨Z1955,(R Z5543 u93 93),Z1955,Z1955⟩,⟨(R u56 Z2888 56),(R Z6456 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨Z3824,Z7515,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z4367 u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1358,Z5235,Z1358,Z1358⟩,⟨(R u107 Z2241 107),Z5710,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R Z3210 u122 122) 126),(R Z6787 u68 68),(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨Z609,Z4925,Z609,Z609⟩,⟨Z1639,(R Z5344 u90 90),Z1639,Z1639⟩,⟨Z2495,(R Z5956 u68 68),Z2495,Z2495⟩,⟨Z3458,Z6941,Z3458,Z3458⟩⟩,⟨⟨Z778,(R Z5017 u117 117),Z778,Z778⟩,⟨Z1828,(R Z5453 u127 127),Z1828,Z1828⟩,⟨(R u56 Z2683 56),Z6228,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3656,(R Z7252 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z1082,(R Z5120 u84 84),Z1082,Z1082⟩,⟨Z1976,(R Z5579 u93 93),Z1976,Z1976⟩,⟨(R u57 Z2940 57),Z6516,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3862,(R Z7595 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4057 u90 90),(R Z7739 u28 28),(R u65 Z32 65)⟩,⟨Z1123,(R (R Z5153 u84 84) u117 117),Z1123,Z1123⟩,⟨(R u56 Z2050 56),Z5612,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6592,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4499 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,(R Z5267 u127 127),Z1392,Z1392⟩,⟨Z2336,Z5761,Z2336,Z2336⟩,⟨Z3324,(R Z6834 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4955,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R Z5375 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2602 114),(R Z6028 u68 68),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3531,Z7063,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5059 u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,Z5501,Z1885,Z1885⟩,⟨Z2744,(R Z6312 u28 28),Z2744,Z2744⟩,⟨Z3713,Z7442,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4127 u84 84) u90 90),Z7777,(R u65 Z70 65)⟩,⟨(R u87 Z1177 87),(R (R Z5192 u84 84) u127 127),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5652 u127 127),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6680,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z446,Z4655,Z446,Z446⟩,⟨(R u126 Z1541 126),(R Z5306 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,(R Z5819 u117 117),Z2401,Z2401⟩,⟨Z3375,(R Z6858 u68 68),Z3375,Z3375⟩⟩,⟨⟨Z700,(R Z4977 u93 93),Z700,Z700⟩,⟨(R u114 Z1741 114),(R (R Z5411 u90 90) u127 127),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2634,Z6104,Z2634,Z2634⟩,⟨Z3589,Z7123,Z3589,Z3589⟩⟩,⟨⟨(R Z942 u23 23),(R (R Z5078 u84 84) u90 90),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1931,(R Z5524 u93 93),Z1931,Z1931⟩,⟨(R u56 Z2830 56),Z6404,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3764,Z7472,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z247,Z4245,Z247,Z247⟩,⟨(R u57 Z1244 57),Z5214,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5686 u127 127),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6738 u28 28) u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4909 u84 84),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5328 u90 90) u93 93),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5868 u127 127),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3437,Z6893,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z759 12),(R Z4998 u117 117),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R Z1789 u43 43),Z5436,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2661,Z6172,Z2661,Z2661⟩,⟨Z3619,Z7158,Z3619,Z3619⟩⟩,⟨⟨(R Z996 u28 28),(R (R Z5101 u84 84) u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1961,(R Z5549 u93 93),Z1961,Z1961⟩,⟨(R u56 Z2897 56),Z6472,(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨Z3829,(R Z7529 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4383 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1364 u28 28),Z5245,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5716 u127 127),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3231,(R Z6794 u68 68),Z3231,Z3231⟩⟩,⟨⟨Z621,Z4930,Z621,Z621⟩,⟨Z1644,(R Z5350 u90 90),Z1644,Z1644⟩,⟨Z2500,(R Z5972 u68 68),Z2500,Z2500⟩,⟨Z3498,(R Z6972 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z5031,(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨Z1837,(R Z5460 u117 117),Z1837,Z1837⟩,⟨(R u114 Z2694 114),Z6244,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3665,Z7265,Z3665,Z3665⟩⟩,⟨⟨(R Z1098 u30 30),(R Z5128 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1987 7),(R (R Z5586 u93 93) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z6529,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3868,Z7613,Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39133 ok39133)
