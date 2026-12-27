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
private def s13064 : Store4 := (node (node (node (node (node (lf 155653) (lf 12953559227) (lf 3375413) (lf 12483035194)) (node (lf 3288604689) (lf 7449862223) (lf 3375485) (lf 134701180911652)) (node (lf 6375858207) (lf 1892455) (lf 7084387479601361141788) (lf 7305604284502109274124)) (node (lf 11068532859376786243596) (lf 8121147495) (lf 7527109346167288709164) (lf 11068532859376786243596))) (node (node (lf 1089541) (lf 175926223028256) (lf 3375425) (lf 14630469704)) (node (lf 1252017190627065862) (lf 12544308434414017740820) (lf 94561490010123) (lf 16443179088)) (node (lf 12013838499) (lf 130857723248810) (lf 981870488727535644) (lf 127555698065428)) (node (lf 1564843) (lf 2007229) (lf 837769590141796404) (lf 1564843))) (node (node (lf 188423) (lf 98531217785703672605851654) (lf 3391829) (lf 14630469716)) (node (lf 1515681) (lf 14832853197) (lf 837769590141796363) (lf 1044916486537379848)) (node (lf 125355399856260) (lf 1957999) (lf 12214255656) (lf 1044931881579446308)) (node (lf 3959873587) (lf 3211529) (lf 688180) (lf 3959873587))) (node (node (lf 95118293049477) (lf 59928551710733) (lf 3506533) (lf 1103473177297993736)) (node (lf 1279039888305635348) (lf 15369789603) (lf 688139) (lf 1044943974328483848)) (node (lf 1342096881098178570) (lf 811091) (lf 119854821228584) (lf 1044943977012838448)) (node (lf 9076653869361651925158) (lf 3211543) (lf 125356540198966) (lf 9076653869361651925158)))) (node (node (node (lf 548875) (lf 12953559197) (lf 3506485) (lf 918839882737614912)) (node (lf 5570224147) (lf 6510223433) (lf 3473789) (lf 134702523793446)) (node (lf 53330676293649) (lf 131407277777063) (lf 8412553052910864777244) (lf 720652911562194956)) (node (lf 103915460010125) (lf 16577781943) (lf 8412580083304722071596) (lf 103915460010125))) (node (node (lf 4630585349) (lf 106115288670369) (lf 3522881) (lf 983112)) (node (lf 1499287) (lf 1826967) (lf 94563637493771) (lf 16442327108)) (node (lf 29139809902627) (lf 893029) (lf 1026906485001322524) (lf 828753600967917590)) (node (lf 1958079) (lf 2105536) (lf 1026922976333217844) (lf 1958079))) (node (node (lf 9740205138888510980100) (lf 40136939708425) (lf 3359067) (lf 15301640276)) (node (lf 102814874558611) (lf 53332690034767) (lf 981886979388424203) (lf 828753600028393480)) (node (lf 10846928731713944436742) (lf 7315529777) (lf 1026926274868150312) (lf 891813892429758502)) (node (lf 12550824099) (lf 3326217) (lf 125352379449396) (lf 12550824099))) (node (node (lf 94568470126724) (lf 12249124496039062568972) (lf 3457393) (lf 134699301863432)) (node (lf 103914654638221) (lf 1859779) (lf 15301640203) (lf 6124985642184786214924)) (node (lf 12550774955) (lf 2007267) (lf 15301640232) (lf 12348686404)) (node (lf 9076653868811560468630) (lf 3391773) (lf 864793391090106426) (lf 9076653868811560468630)))) (node (node (node (lf 77978150488493595035746308) (lf 35738356244511) (lf 3522871) (lf 12885590080)) (node (lf 1220629) (lf 5704933395) (lf 774704900767711243) (lf 134705745051690)) (node (lf 12953329821) (lf 15638249700) (lf 864776898415689756) (lf 693635711039127572)) (node (lf 8707709976289488486540) (lf 206716307161204) (lf 8412634126500250615852) (lf 8707709976289488486540))) (node (node (lf 9463472261) (lf 15235342531) (lf 3162439) (lf 119860458373196)) (node (lf 12416376969) (lf 1108007568218308758) (lf 11543085067) (lf 134705745281094)) (node (lf 55528357437477) (lf 7315693613) (lf 864785690750451752) (lf 127553415806998)) (node (lf 4362477613) (lf 3252619) (lf 105561169854516) (lf 4362477613))) (node (node (lf 221195) (lf 13758980291) (lf 3342687) (lf 126458467762266)) (node (lf 102265051635858) (lf 53332689952801) (lf 12482723851) (lf 7305703361494888349704)) (node (lf 127005875298467) (lf 202317387923504) (lf 5637734440) (lf 127555698212902)) (node (lf 1387172460461703188) (lf 3162383) (lf 837769592691966006) (lf 1387172460461703188))) (node (node (lf 9961593097067841011718) (lf 1062970472097464460) (lf 3408249) (lf 1103478675124649996)) (node (lf 8117414157133615939724) (lf 13134604257418382426180) (lf 94568469331996) (lf 7010429357724455305228)) (node (lf 1417261) (lf 1859763) (lf 918828887084269612) (lf 15570763856)) (node (lf 11585104751532957909034) (lf 3162407) (lf 112162668904506) (lf 11585104751532957909034)))) (node (node (node (lf 1335443) (lf 12953575607) (lf 3244351) (lf 12885884992)) (node (lf 10537312403) (lf 14698569923) (lf 85769960259595) (lf 134705745100848)) (node (lf 2886000675) (lf 1908964) (lf 918820093944234012) (lf 7305631310497920057364)) (node (lf 1450151) (lf 1007725) (lf 11543511084) (lf 1450151))) (node (node (lf 11074117765) (lf 55531042086981) (lf 3342663) (lf 1026932873280389196)) (node (lf 1220745) (lf 999920078253867210) (lf 119852807651339) (lf 5682227753418909384712)) (node (lf 125905692565667) (lf 1941677) (lf 11543085096) (lf 828753601639006240)) (node (lf 12886352044) (lf 3514795) (lf 1026932871938015284) (lf 12886352044))) (node (node (lf 42334217805837) (lf 1679437) (lf 3514795) (lf 15301804132)) (node (lf 18143888236565) (lf 6913040483) (lf 1026932871938015243) (lf 891813890416492552)) (node (lf 26940786663433) (lf 974899) (lf 1026932871938015272) (lf 127555698294832)) (node (lf 34638307581975) (lf 3293455) (lf 112162400469046) (lf 34638307581975))) (node (node (lf 5435957261) (lf 6376005711) (lf 3506553) (lf 134702523744288)) (node (lf 4228128799) (lf 1099008067021611234) (lf 6863008536317934354460) (lf 8191020978444014092300)) (node (lf 11068262641749675245580) (lf 958565) (lf 11543150636) (lf 127556637032518)) (node (lf 855787295844221098) (lf 3457321) (lf 12482936890) (lf 855787295844221098))))) (node (node (node (node (lf 286725) (lf 12685107373) (lf 3391797) (lf 1026922977675739194)) (node (lf 5436088337) (lf 53331750395977) (lf 3391869) (lf 134705745002532)) (node (lf 1318945) (lf 61029808136231) (lf 7527109337371195686940) (lf 693631313797922828)) (node (lf 97318390292645) (lf 8121147447) (lf 8412553061706957799468) (lf 97318390292645))) (node (node (lf 872488965) (lf 175926222913568) (lf 3408193) (lf 8053850184)) (node (lf 1252030384766599174) (lf 1531287650685190164) (lf 819749693805658123) (lf 134705074077790)) (node (lf 15235063971) (lf 130857723052202) (lf 119857237147676) (lf 127553281490964)) (node (lf 1958059) (lf 1941693) (lf 1026920777309929524) (lf 1958059))) (node (node (lf 319495) (lf 15503777987) (lf 3424597) (lf 125351037239380)) (node (lf 1515657) (lf 14832853149) (lf 12214255627) (lf 1044917586049024008)) (node (lf 125355869642884) (lf 1958119) (lf 102260219002920) (lf 127555698196516)) (node (lf 12550856883) (lf 3227913) (lf 119853210615860) (lf 12550856883))) (node (node (lf 112710479093893) (lf 59928820162629) (lf 3457383) (lf 1103478674856214536)) (node (lf 1279039888305635340) (lf 1892579) (lf 1026940568519524363) (lf 127552476282888)) (node (lf 1417387) (lf 811059) (lf 14630469672) (lf 127555160637488)) (node (lf 9076653869361651925142) (lf 3227927) (lf 126456051843126) (lf 9076653869361651925142)))) (node (node (node (lf 286739) (lf 12684992669) (lf 3522869) (lf 918839885153534016)) (node (lf 10403111059) (lf 101553310987325458780586000) (lf 3506557) (lf 134701315031078)) (node (lf 10625612834976808796176) (lf 128108608413863) (lf 837755300651417628) (lf 828753600296828940)) (node (lf 6936768500368374268044) (lf 2023607) (lf 864785694508711980) (lf 6936768500368374268044))) (node (node (lf 1409392645) (lf 4765294659) (lf 3547567) (lf 112156629172300)) (node (lf 1237141) (lf 2023623) (lf 981879282806915083) (lf 8255045700)) (node (lf 55528088969251) (lf 893005) (lf 125354795368476) (lf 1044931880639922198)) (node (lf 1450033) (lf 3187075) (lf 12482723892) (lf 1450033))) (node (node (lf 79791760605864921497911300) (lf 44535120453641) (lf 3391835) (lf 983124)) (node (lf 120407060603027) (lf 53332690034719) (lf 1026922976333217799) (lf 1044926382142177288)) (node (lf 10847144904496058220550) (lf 202317522370640) (lf 105561169854504) (lf 909828290939273254)) (node (lf 12550824083) (lf 3178765) (lf 15301640244) (lf 12550824083))) (node (node (lf 112160656171140) (lf 121509793849485) (lf 3482023) (lf 134705744773128)) (node (lf 6936696433977169445004) (lf 1859747) (lf 983051) (lf 6272559594774731063308)) (node (lf 1400995) (lf 2007251) (lf 983080) (lf 15570763844)) (node (lf 12953526455) (lf 3440925) (lf 918836583665827898) (lf 12953526455)))) (node (node (node (lf 1204357) (lf 1432179320012849182) (lf 3359035) (lf 981890279936835648)) (node (lf 46731190509573) (lf 1794259) (lf 837755296490422283) (lf 134701986119728)) (node (lf 12886220956) (lf 15638249700) (lf 105563585773596) (lf 7305604288900155785236)) (node (lf 8707709974640019669132) (lf 25233924212) (lf 112161729380396) (lf 8707709974640019669132))) (node (node (lf 10000343173) (lf 46734412161093) (lf 3227975) (lf 1026932871938179148)) (node (lf 1237129) (lf 1794139) (lf 102258474123275) (lf 16443572304)) (node (lf 55528894308389) (lf 7315497005) (lf 1026915279751708712) (lf 720660607338283034)) (node (lf 4362477609) (lf 3318163) (lf 12885426228) (lf 4362477609))) (node (node (lf 352267) (lf 14698520779) (lf 3408225) (lf 14630715482)) (node (lf 119857237680274) (lf 193520556818512) (lf 12885426187) (lf 792708306576998408)) (node (lf 15503646887) (lf 1007735) (lf 125351037042728) (lf 1044931881982099498)) (node (lf 11363716796102272647188) (lf 3211535) (lf 8412553067204515938358) (lf 11363716796102272647188))) (node (node (lf 1140957193) (lf 129757137707148) (lf 3424633) (lf 1103490769752735756)) (node (lf 8117414155484147122316) (lf 13134604257418382426148) (lf 85768349843484) (lf 666609715228344332)) (node (lf 26941055131685) (lf 1728691) (lf 1026915279751774252) (lf 127558248497246)) (node (lf 11585104751532957909018) (lf 3227943) (lf 102261024522298) (lf 11585104751532957909018)))) (node (node (node (lf 1597587) (lf 12819325111) (lf 3277119) (lf 112158239719496)) (node (lf 10537312389) (lf 14698569875) (lf 3489988619) (lf 127555160989744)) (node (lf 3422871587) (lf 15906463915) (lf 112160655638556) (lf 720657309608706068)) (node (lf 1564849) (lf 208915397509228) (lf 1026915281094344748) (lf 1564849))) (node (node (lf 11074183301) (lf 97926681079912863791333380) (lf 3391821) (lf 125358016593996)) (node (lf 1515669) (lf 999920078253867162) (lf 125351036878859) (lf 5903588682303826657288)) (node (lf 125905692565637) (lf 15906676941) (lf 105557411659816) (lf 127555698163744)) (node (lf 1466419) (lf 3547567) (lf 112158239719476) (lf 1466419))) (node (node (lf 80999653353768227677749252) (lf 44535388921925) (lf 3391845) (lf 15436021862)) (node (lf 18143888236557) (lf 15504023779) (lf 119852807913483) (lf 101164197216264)) (node (lf 26940786647049) (lf 1007715) (lf 13690830888) (lf 891809487940780080)) (node (lf 11437512784544503578662) (lf 3326223) (lf 1026920777310175286) (lf 11437512784544503578662))) (node (node (lf 2214731785) (lf 7449747535) (lf 3539321) (lf 1103473179177041956)) (node (lf 6375612447) (lf 9003074085041039229092) (lf 8412535038512355262492) (lf 1044916486805815308)) (node (lf 11068532859376786292772) (lf 958549) (lf 6863008545114027376684) (lf 11068532859376786292772)) (node (lf 855787295844221082) (lf 3195179) (lf 981886981401952314) (lf 855787295844221082))))) (node (node (node (node (lf 548869) (lf 12685107357) (lf 3424565) (lf 125356808634426)) (node (lf 5436219409) (lf 5436448841) (lf 3416479) (lf 1103512761596231716)) (node (lf 53330676293663) (lf 13208400242012121219110) (lf 837755298235498524) (lf 720652910756888588)) (node (lf 95119232770189) (lf 7986798647) (lf 837764096744439852) (lf 95119232770189))) (node (node (lf 1409359877) (lf 106115691323553) (lf 3440961) (lf 786504)) (node (lf 1252030385236402182) (lf 1728711) (lf 837764092583575563) (lf 16443572408)) (node (lf 8338730055520019054755) (lf 129757540335786) (lf 85769960816668) (lf 127553281589268)) (node (lf 1564839) (lf 1810621) (lf 12214255668) (lf 1564839))) (node (node (lf 581639) (lf 15436669122) (lf 3490133) (lf 8053850196)) (node (lf 1269787) (lf 14832738461) (lf 918836583665713163) (lf 5903651732698609958920)) (node (lf 1368103) (lf 7449976913) (lf 102262634922024) (lf 1044931881713664038)) (node (lf 12282388643) (lf 3260681) (lf 14630469684) (lf 12282388643))) (node (node (lf 112711552835717) (lf 44535388872717) (lf 3285391) (lf 134699301765128)) (node (lf 1279038238836817932) (lf 15504007363) (lf 14630469643) (lf 5534689831825006821388)) (node (lf 102815948431523) (lf 679987) (lf 786472) (lf 1071984266475061296)) (node (lf 9076626847213796245654) (lf 3277079) (lf 12214796342) (lf 9076626847213796245654)))) (node (node (node (lf 548883) (lf 1564735) (lf 3359031) (lf 112163071557696)) (node (lf 12013756563) (lf 6107603027) (lf 3539325) (lf 134701315129382)) (node (lf 10625756950164884652048) (lf 131407143297191) (lf 102265050841116) (lf 127555697999884)) (node (lf 8707709976289488486564) (lf 206716307161204) (lf 105564659515436) (lf 8707709976289488486564))) (node (node (lf 4630618117) (lf 5033746499) (lf 3195205) (lf 112158239785036)) (node (lf 10805764233) (lf 1630359) (lf 1026915279751708683) (lf 16443572292)) (node (lf 55528894275619) (lf 892973) (lf 1035913684256079900) (lf 127555698081814)) (node (lf 35737416605737) (lf 3195139) (lf 918839882200645684) (lf 35737416605737))) (node (node (lf 1122436) (lf 44535120437257) (lf 3277151) (lf 119854821277786)) (node (lf 120409073885339) (lf 1576312102422429726) (lf 1026922976333217803) (lf 828759097586614280)) (node (lf 88859811120682653817520134) (lf 202317522370608) (lf 12885426216) (lf 101166210482214)) (node (lf 837769598262853778) (lf 3195149) (lf 983092) (lf 837769598262853778))) (node (node (lf 918828892453707908) (lf 130305886871693) (lf 3252619) (lf 1103512759717183496)) (node (lf 8117288054694580748428) (lf 1876069) (lf 85769960357916) (lf 6493920523659648335884)) (node (lf 1532075) (lf 2023603) (lf 819749693805723692) (lf 108863999836230)) (node (lf 12886417590) (lf 3490077) (lf 12482838586) (lf 12886417590)))) (node (node (node (lf 1335429) (lf 106115691405495) (lf 3391803) (lf 119859653066816)) (node (lf 46732801187861) (lf 1728707) (lf 918820090991050763) (lf 1103490772168654896)) (node (lf 1335331) (lf 15638249700) (lf 85769960620060) (lf 693635711844433940)) (node (lf 8707709976289488437388) (lf 1007707) (lf 11543412780) (lf 8707709976289488437388))) (node (node (lf 11074084997) (lf 55530505183301) (lf 3260743) (lf 112158239883340)) (node (lf 1515671) (lf 12765696388194831515674) (lf 112155286732811) (lf 134706148212846)) (node (lf 55528894341157) (lf 1941733) (lf 1035922479140667432) (lf 7305631313796454940698)) (node (lf 3288670225) (lf 3449251) (lf 589876) (lf 3288670225))) (node (node (lf 614411) (lf 14698504387) (lf 3440993) (lf 15301640288)) (node (lf 119859250946194) (lf 193520556818464) (lf 112155823800331) (lf 1044931879700398088)) (node (lf 26940786663461) (lf 974947) (lf 589864) (lf 101166881472560)) (node (lf 1387172460461588500) (lf 3244303) (lf 837769594302578742) (lf 1387172460461588500))) (node (node (lf 2214731789) (lf 5436465227) (lf 3449251) (lf 134705744805900)) (node (lf 8117414157133615890572) (lf 13134604257418382180388) (lf 85769960456220) (lf 7305577262904345001996)) (node (lf 59926672416805) (lf 1108019663920054450) (lf 1035922479140732972) (lf 127556636950596)) (node (lf 11585104749883086422042) (lf 3309863) (lf 1026922976333430842) (lf 11585104749883086422042)))) (node (node (node (lf 1597603) (lf 1581121) (lf 3309887) (lf 13690830920)) (node (lf 85771907383428) (lf 1531287650685304900) (lf 5637472267) (lf 16443179076)) (node (lf 11208532131) (lf 15235375275) (lf 85769960718364) (lf 828753600833699860)) (node (lf 1958065) (lf 2007277) (lf 125355869110316) (lf 1958065))) (node (node (lf 738671712145571973) (lf 97926681115941660810297348) (lf 3244369) (lf 126457528238156)) (node (lf 12416458889) (lf 999920078253801626) (lf 425991) (lf 5682263782215928414216)) (node (lf 94569074278532) (lf 15906676909) (lf 8053489704) (lf 127554086895648)) (node (lf 3691421747) (lf 3383707) (lf 13690830900) (lf 3691421747))) (node (node (lf 81000833945388945089052676) (lf 44535388921869) (lf 3424613) (lf 1103458883646619656)) (node (lf 15944730714125) (lf 1876195) (lf 125351037141003) (lf 127555697967112)) (node (lf 1333091880732508196) (lf 1007699) (lf 125351037141032) (lf 96762392510512)) (node (lf 11437512784544503578646) (lf 3195157) (lf 12214501430) (lf 11437512784544503578646))) (node (node (lf 3288473609) (lf 5302214727) (lf 3187075) (lf 1103478676735262756)) (node (lf 4228112407) (lf 1099008066820260004) (lf 819740902141902876) (lf 8781316788803793485836)) (node (lf 11068532859376786292748) (lf 958517) (lf 7527091331768779194412) (lf 11068532859376786292748)) (node (lf 855787295844155546) (lf 3391789) (lf 119859250413626) (lf 855787295844155546))))) (node (node (node (node (lf 155659) (lf 12953559213) (lf 3473717) (lf 12483231802)) (node (lf 1543675923) (lf 6510223437) (lf 3441021) (lf 1103478676869480486)) (node (lf 53330676293661) (lf 131407277777095) (lf 8043618171436002656284) (lf 7305631306099873546252)) (node (lf 97318390243469) (lf 2023655) (lf 102266124582956) (lf 97318390243469))) (node (node (lf 2483101701) (lf 141300197744801) (lf 3473729) (lf 15301640264)) (node (lf 12282159251) (lf 1827015) (lf 918828887084204043) (lf 134703462531140)) (node (lf 1351717) (lf 1941613) (lf 10469769244) (lf 1044923084546768918)) (node (lf 1958055) (lf 1153055660864929980) (lf 864793387331960884) (lf 1958055))) (node (node (lf 9740061023700435124228) (lf 44535120453701) (lf 3539285) (lf 786516)) (node (lf 50031738724379) (lf 1826911) (lf 102260219002891) (lf 1044925282630533128)) (node (lf 56628540153895) (lf 7449747505) (lf 12482723880) (lf 101166210383910)) (node (lf 12282388627) (lf 3293449) (lf 786484) (lf 12282388627))) (node (node (lf 112711552966797) (lf 12249124497688531386380) (lf 3408241) (lf 1103490769484300296)) (node (lf 88521223397517) (lf 15504007331) (lf 15301640199) (lf 5903624713299868942348)) (node (lf 11611234467) (lf 2023669) (lf 125352379449384) (lf 108863999754308)) (node (lf 9076653869361651826838) (lf 3293463) (lf 864793388674187322) (lf 9076653869361651826838)))) (node (node (node (lf 548899) (lf 35738356244535) (lf 3424567) (lf 105561170018368)) (node (lf 7748434236364146507923) (lf 5704933443) (lf 3383707) (lf 134705745018918)) (node (lf 10625756967207516225552) (lf 9076870068535266394310) (lf 7527136358968959959068) (lf 127552744718348)) (node (lf 8707655931444491223180) (lf 206716307161204) (lf 11543314476) (lf 8707655931444491223180))) (node (node (lf 4630683653) (lf 13624729795) (lf 3227973) (lf 13690896460)) (node (lf 12416458903) (lf 14966907031) (lf 11543085063) (lf 134706147213380)) (node (lf 29140078370853) (lf 7315693645) (lf 10469965852) (lf 127553415708694)) (node (lf 3288703017) (lf 3227907) (lf 1026926274868150324) (lf 3288703017))) (node (node (lf 106507) (lf 1663051) (lf 3318163) (lf 125358956118106)) (node (lf 120409073868947) (lf 1827034) (lf 12482723847) (lf 792708305771692040)) (node (lf 10847144912192639614982) (lf 202317522141232) (lf 112155286896680) (lf 999900283486847014)) (node (lf 1387172460461703204) (lf 3244301) (lf 837769591886659638) (lf 1387172460461703204))) (node (node (lf 253969) (lf 129757137707210) (lf 3375481) (lf 1103473177566429196)) (node (lf 8117414157133615939732) (lf 59930162274341) (lf 10469310492) (lf 828743704692031500)) (node (lf 12550758563) (lf 1859795) (lf 864785690750517292) (lf 127556637884486)) (node (lf 1531963) (lf 3178785) (lf 8412634134196832010298) (lf 1531963)))) (node (node (node (lf 1597573) (lf 12953575611) (lf 3522875) (lf 125357211287616)) (node (lf 10182981046450943836164) (lf 1728659) (lf 85769960259591) (lf 134701986218032)) (node (lf 2617548835) (lf 1908966) (lf 10469572636) (lf 720657308803399700)) (node (lf 1450155) (lf 1007675) (lf 119858310889516) (lf 1450155))) (node (node (lf 10000375941) (lf 55531042054213) (lf 3293511) (lf 13690994764)) (node (lf 1319061) (lf 122610245001371) (lf 5637570571) (lf 5460866824533992112136)) (node (lf 55528894275589) (lf 1941709) (lf 94566053412904) (lf 720660608143589402)) (node (lf 12953460909) (lf 3482023) (lf 112156629106740) (lf 12953460909))) (node (node (lf 1155085) (lf 119860459299010) (lf 3490145) (lf 983136)) (node (lf 1286173) (lf 193520556703776) (lf 981896874993221643) (lf 101164197117960)) (node (lf 22542605918217) (lf 974931) (lf 112155823800360) (lf 101166881570864)) (node (lf 1499191) (lf 3260687) (lf 102266795671606) (lf 1499191))) (node (node (lf 3288473613) (lf 5436465223) (lf 3473785) (lf 1103512759985618956)) (node (lf 2214846487) (lf 128108474425509) (lf 10469408796) (lf 666609716033650700)) (node (lf 59926672416781) (lf 991349) (lf 94566053478444) (lf 15569911876)) (node (lf 105015911211163) (lf 3326247) (lf 102262635135034) (lf 105015911211163)))) (node (node (node (lf 106663500726404) (lf 175926223028272) (lf 3350935) (lf 688200)) (node (lf 10256632915856606773254) (lf 1531287650685304852) (lf 327691) (lf 134703463465030)) (node (lf 11476967587) (lf 130857723248842) (lf 10469670940) (lf 1044931880505704468)) (node (lf 1400999) (lf 2007261) (lf 11543707692) (lf 1400999))) (node (node (lf 73735) (lf 12027628456416746422278) (lf 3375445) (lf 13691191372)) (node (lf 1319049) (lf 990912328639266970) (lf 425995) (lf 5903624711100845686792)) (node (lf 125355869642914) (lf 15906480301) (lf 426024) (lf 1044926384021225508)) (node (lf 3959857203) (lf 3178761) (lf 6443139124) (lf 3959857203))) (node (node (lf 81000834017446539126980612) (lf 42336231399437) (lf 3457381) (lf 1103472077786349576)) (node (lf 18143888187405) (lf 15369789635) (lf 688135) (lf 127552476184584)) (node (lf 1400875) (lf 1007667) (lf 688168) (lf 891809488611885104)) (node (lf 7010591510958326464662) (lf 3162391) (lf 119858981978166) (lf 7010591510958326464662))) (node (node (lf 5435957257) (lf 7449731143) (lf 3219847) (lf 1103490771363348516)) (node (lf 6375596055) (lf 1099008067021611172) (lf 100066027552796) (lf 693631312992616460)) (node (lf 11068532857727317475340) (lf 2007269) (lf 100067101294636) (lf 11068532857727317475340)) (node (lf 846779546229620890) (lf 3457325) (lf 102262635233338) (lf 846779546229620890))))))
set_option maxRecDepth 524288 in
private def p13064 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xdd2414c0a90716209a2abc35706b2155a413c293057208bc1584825865208dc3f1482385ba118c410c1a3063d207e1298270903b0b740b183209037082c19f8067032120661988131035a060240bc12710130df440448158d921d1c12487489027111414e4811865a10ea407c4710806104a120c24103a12036179840788a2101a405c1bd03a1202609187aa900f11c420187aa900b0e0c401c377071d2006146829e8aaf0a7c0e884478816111a1ddc397087507761c181dc8483102c2ab41dd83ba0e341dd847a8047008c02487b304811ffe1dc829e8e07037c06c87028ffb0edc24347d98fb20eba3f2c7e5053915761bb838d08e2116c21d835b05e5155e23d838c8aa315742ab82350aa11fee1108423084a100c239877e8fd30ca43f447f983621e223fbc34d0feb0edc23b47f382320582244c45709111fc619b8320876301041d8406d85fa0cec19e806c8fdf08340af81f88fdb08540e181f88fd70b1403380f48fd30b64179422f845e09123f3c487076e0d423f2c44509111f8e220845b05e20d8414e4269847209a23e0c32b0f811f86054838b0561078e1c581e28fbf05a43c747dd85ba0c7a3edc2c104a60ae23ecc443053d1f5e238838c84cf0a1c19582668fab094400f47d3819a1f4614982ba8f9f1ec4110417d836205f23e6c09501c91f2e10682208f9305a419047c787360d4c1c647c582d207e23e1c1bf03e91f0602a804f050e099a3dfc10701c51ef614682b4891b004c09e448b85820afa20dc03b028108fe11f841b00951216015804100ea016c04f83df0795016e06f805a89070dfc0a0425f80ee097c01683f088ff00a4124823f08360122018c03100d5022e04580d088fb0cfc138405f80f200b4132805e88c70cd4231447585d61ef2236c33706490f8e1ef83e288d70b7417c446584560532231c2dd064907c60df81f080bb099402e400580160f441df8439009600140a6418f845608fa0c5c18f0746062a22ec1a906450fd619c819083d30a34119829c83cf0e2c0f441df83be0db40f343f1809e0fc21d5c04507550f6e03f83f4813f03dc04f40a181ee0282120c04f07b5012e01f804a808f00fc0234049807e012202fc04f00bd05860298160847f0114120405b809e016a0a6c045047d010e021814c829f010c0a7414b8086052a051c04101450176027805c83a70df40e941d186fa07420eac37d03a90a8e1bd82a285430dec150429f86f60a7a0e7c37d039d07c61cb81f0856b0e5415a41f5872e07d20f9c39703e50a761bd829c85e30de417842f386f20bca207c475081d116623a845c88771214241442b890a10ea1fec48507f90fa624283e8802311b4008400b88fa002a214c42b0851105e2158416881710ac205445788b2115a222c45908890fb622c83ec88bf11ac231445188d6117a20fc41f08a11136232844c885b11fc216439b891a0e6a244c48b0735120e241839a890f12241cd43af890e0e6a008c3af00211eae1be87aa85f70dfc17d42f986fe0be217fc37f05fd0bf61bf82fc8f7b0ba400f47bb87520e9a1ffc40701db11ac1ff40eb81da0e94075444f867e063220ec2cf05260afa20cc44f08390fce1f9846d0831027e043809e8f4304740a043d7806a0132038c3d700e10fc61f8805e883710c41df43f5849a0a2a000c1d900010f6e011805e87a30f6c03840a1807e02821e3c3c3087905260d781b10a99002e1e88070800300fc000844f07ea052400580030f41000601f83c707ce0002052c03f01490f4e232841a875b004403883d3075910be236842e8873107c21c43f187e201c23dcc039030a1ede08f813c8f6b1ec411147b387860f3a21bc199031910562428414830f061c21b47b188e610921c7c38f0f5f0e6c238848509050fe623583f887730ee4222445588aa0b52225c48508951eb60d9821e88e711d423943d987b201c2220c4850881104e1be81bf03a10ef610f83bd08251eae0df81ce8f5300c402647a788da0fca1e1c46d07851e9602080a0891f123c20943cd88fe0f3221bc03900d10fee23f83fa87e30f4423e83ca876700c403443ab87e20fd41d583b3077e10dc3d243d587aa01c23d2c7a5009510ce23684328003011c000809e8f4b001412043df88fa0f7a3d1c1330af111a623e83f0886311f421843d388fe0f4a1f1c3ef0219042e040810b00e211a41f743b180e20f541d883e301411e8604f804707be11f41df43dd88fe0f720a1c3b307e904fe09f8015028511a623e83d0876f0edc2344411802e007409e43bb877610423ccc79908250ee61dc847883cb02a40f2479f818e03823cec2c705120b4a201c48508050ed623983b5084a087a210c1ab043d0ef61de8420881b123c206479b888212142294799891e1002202c1d102470e6c0918404888711d42214449891e11223cbc47508091e5619b82c104a609ba3c9c38d05a61156239847508a91e4611782568f1f080c0ff478d886a0f9623283e485eb0de417a878b87361174091c475090d0486090812306e917a62c582030bd11e261cd821f090612142114787858a082c1d34785858a0e9a240c39b0892123c240478386ee0e3c179847108b7121422d478182f60e6c1ff846b09110e4e1bb839287230ddc1c183908eff0ddc1c88359039d1df61cb81c1041e07c21c6c37707191dee14282890c69) (ReplayFast.packedGroup 6 0x45e08b811b039d010e08b8157008523a60cf81a706410d8e1b181ce91cf0dfc18c47e386621f8a469c07f11a5239619c88d585c60c823f1c1350d751f5e3f187d68e7f04cc35d4733872a0eba17dc2fb003d1b2e12982bc8d8f1ccc36586c68e671ccc0ac81570e811cce39f815b0e890ade19c816903fa07e41b8808d056e0c9217fc33b05fd000e13f8002870b0e140a388d4877b1df410783bc8e0b1d0c3ac81550ea11bfe37f80dd01b21c1237fc6ff01be1cca389c7130de9237638880db0e2d1c4e38c80db0e2514f62b3853d026a14da2e4c12f026217223fac7f506a10b4e09981310ad9009e013804882d70d0c0b5832085670acc0694281850209ec1694839866a2372245c25309151aee35d835510711aee35d838c91c70ca4470c3790aba0d541a9887c8573095415c48df81fe1e92116c27d045a053246ec2dd06412196144832910c9236e17187c891b303341b981fa83e7083c0f948d7810a088a0f9c1bf03e51dde12487769133040c44c47f58fea0e323ffc7ff071923560e0820f03b51f1610187c491871f240b4889a8f930ce43e448bd80ce230a42fc2c3117920ae19f885e903f080c40f405d866e0172015c07500550b86161882a80830cf417040078082001a469c24d00520122449c3791125233604a841285f7232c46642e185c204e417d48af803e032445748b7871622da1dac3b503cd234612282cf056121861c38860807b026c01e48bf91961d7a415c0cb117d1d7e149882a80b7065c0ce8320805b00b402d448d803212323aec0a903ca06940f146d38da61d74124875e919f0094024418186660602466c38b10c1232e0e281c7003d0a0e14182d6852f0e2c14b81c706e9232606a80f283cb0e2c0f248c78bf21eac2e048c58152077a461c2c508f917460df81bd0ba123060df886a917f0a6c15d42f982d20b7419c832105f20d0c18b48bd819a0afa177c2ef108920e641c82f2909b0e1c1ba82e585ca2132423c43f053d1fa6031884688b311643f44889826a22242bc4865904a219245dc2870fcd213e144884e917306bc1a648b7852a0dd23f6c33b05f1117e143835088ab06c41a6430588aa0e4a10ac47708be0c120f0c1eb03c1079e05481e683c31fb40cf821503c11f1e1ab87e4871f1f1c20581cf06be0d641c748b5858a0cec031827282f706bc0bd48b3915a07e22f1c3830702178a458c28706951ebe1bb87ae915f07ec456c1c90396007a202c37d08091f1e23d87c683c30e2c0f048ab8376073a454c12f039d229e06282b4914b04bc44147358e6a0d4c1af82408d771e0c23883630d7520e61ac8838876b08341da48a3820e0b521c4c38905ce0dd2450c135026614da44fc19f03f11cd61bb8734913b1d340ac86da91370dc40fc489988aa0e3244bc1310a7d18f61c0863c912b070c10d81f8876b0ed41c648878356221a449c3310875204e40984608a6304d409985309123102c445488f846e0a72446c2390fc5222e1ac81ce911304cc29c47cb82061f2a210c20d0841101e20381d48fcb0dec3f246bd8d7a0e421b5c205019a0daa443c103044522161c0838c910706f40e7485b8586081442d480f901e0e6a1b5c2bb06d60e9a440c201038608540fd487f812a155a425c03900d5155e2ab884a85431024205844507360d74150487d8f160bca35ec1bd0d7921ee16d838706e921e620981d1037a174a43bc1bb10d521d614482d68e0f1c1c17f4873818a1f0a438c3290f5d21be0de81d28f6b1ed41c6448189021ef2425c38d08e2100c220884a90db049c17e486b8d7a0e4a39ac43b075e11c43cb87350719111e223829e90d302540ea486785121222432c4670695218e3cb81d490c30a5c1ba4017802e05023ccc7c30f321eaa3e7c7cf0721217e09d82fc90bb06cc3f34447888e0752429c10701c1212e14f836503a11ebe3d783928b4b0e0c2d248238652214a40fc339109501e61d1882280bb0b0440f405b80f20172015c02b00b50af616182bc8d7f0b1435f481d867220723e9c2c30fa5027e020809e8fbb0cd43ee40038606000a15ec0cd0579216e06682bb06e607fa42cc05100a61f0a42bc28705a5215609a817e83c3070c0f0485382660bca009c01900260502428c32905e1213e1a887f507250eae03e800380060eaa08cc119029d027601d809c8eeb092c3ba454f847208dc2a7484d85ce007a18fc33705d2094418f484b82d20632424c32f05e1211e16280f4908b0a3414e448989120b5a15bc2b701a51b5e12386d6908703dc3d2c0870f491ec63d883928eeb1dd4126877890830ca41cd483785b60be21dcc3b90725203e20581d486db0dcc1b682b08ed303340e181fa8e6b0d640e84007886a10cc1f283d5000e1e92365c8370d951c1e18c831705b60bf2380c40303a91b6612487688d8b1b1439a80dd0e0d1b1606f80d90e011afe19f806704e51af623886bb8806073a35cc80f072508fe11f86bf0d6e036c35e423f847e1aec06e86c4847f037c06c86b8801f1d9c36c4003801e000c11f4835840a20d241fc029009208ec21683c08ecf092c1268766907b100c211883b8366088a23fc22b08fd20e620381ce906f055436a47eb84161faa41ac2c3019a03ba419c40303a120c6223841287570eac0a5482f822e052a3c2c2050f0920b63e783928fdb08043f6482b8716)) (q (ReplayFast.packedGroup 6 0x93c1c9847107d20eec072805704c211f42db40e38116171403b809301c6041c2ac40e38f3e0fac22188010b81024e10584f680ef077410580770a1213ca03bc1dd0116171410381dd0b6607040ee85c1041605c427b84bd0126031c0838393105a11c423c847b04220fa422584570852038c3de82d7044601dc12e41dd83ba082c103831e83bb07040df808b0416077404a85170a460a340f9852b10d607d609382ae83e70ee444741dd8416147c0458641038207740638107037e0e4c435847108f6049c1f4841508521efc0fa822300ae144a0eec20b0912191a0edc34905ad070610185ab0406082c0e084f901160e840ed80950a0e0e540f984530f5e0cac28182dd052e03f441581390faa01e20edc2030416081c0ed8203041614142f981070a861ec441d41c18382080c105854e83b714042d380950bcd0706045820704160fc40e0838302e2083c1c887cf03ba11c42378843082a10341f0877d03b60fec3f945cf836613b22d6c1a903cd144e0af85128b530ca419585ee8b43153c0ea4559840e16ca2a9c329052115460a988c48a4f183c2d8861311e2149a27cc5a109f202542e7454f8b56143628680950bf10fc630a85b30c220c7c293425d84ba09d41f8452790622002289c1ab0315022e101808b0a260e4c238851b0406082c200808b0545146e1bb83bb0b55144e10382030416022c2e6837d0a5e195c30c86070c52041c1cb886685470e5c3d741f386fa0254438850a811b0b8c122408b8f2a07cc046808b04160b1c19582070c7218d428c862d0c1616ec30d82370546228a0f9c32b04161e5428785bc81a311542e5408d81160e94101820b03e60cac10383a107460234149825305ba0a5c06845098b8e21fc323408d8c7e0234163850905b618f41c6847908ae18dc451851a8a131d7c2de886d0a11143e28d887f0c5d142643b863e811b18242d6887f0a1d022e0f9820b04060e943e8808b07160e84046875f05c6209a244c0950a4d100628685f910fe181a0f9c1f3040e0cac20083a308fe1832200c20304160cac1d181f3080211fe16e8253062507ce195820b0406081c0f944018c5e146c2de85f10bb202540de820f03a2100c2118221020e18da0f9c3290c76185c14986490a5618142e585e1012a122c43c80c50802123c0f9446b86560ca431d42a38f360a8a22ac64910fe14aa229c5a90bea142443f860281a3034415f4407865a11521eac32f1119029607b80a4856f080c15b408184ee02020b5c2e702d50f0e10288ae871f0df41c742a186f60a821d6c33110a90e260e2838886d70b0c1b5400f801e1db21b1c2390fad054619588b0824b054409243458fee0e3219ec32d075d05ee196817a8547025415140e1812a038218fc611012a144a189c82106490c0e246809c85fb04cc203882285eb0dec3ec42c1866e1e12157c3350e0d0a4609981a4851f0b04414427f836614e213dc2930fb506961be84870736114420581a483b30cc409a845b080606961b182f2830b0b74025833b0e0e017401c818500d104de09b85590aa204dc1198552826f153c2a8403781e200dc077412d807600e4079410586fa0a2411b8329104a219417a87e50912114c140812d026e0a3c1488109020a0eb20d1c1a3063d065e175804a83071b343ab824d0ea9053619c81690406064a091c35b0f0504661a283490ec903f619e82fc817b0d0441c40b182462292057c33508d501f619c81690649012e129846c807f081403188ae800b060c0dc400180021bc437386f6800302c400086eb0dee02bc0d181a480031bdc00080af017a1ba447b86b702b201f401f805307aa0f0c37980038052093402540018dee02bc05e86e900fa23dc35b815900060004378827b08fd000e00186f5055e1be413c86f680071bdc05780bd0dd223dc35b80030dfa23f405e86e911ee1adc05780030dfa09fc05e86e900a609dc47b86b7049602bc0ac807d007e0014058c0fd016102f605781a711f21bf2057c6ed029a1bdc37688fb0dda065c47f86eb0dee02f447b86b7007e02bc02983d50f4e0464377819b0de2076405a86e4815f1bbc05786ec816302c437240af833602ba0ccc2ed0625065e0cc86e906021bec0ce86fd032e0c0c37a8313045e118a47fc1970dd9063e13b8247031d000637280fd000123f60d186ea91f7067447d46e7833623f437640af8de203f437280f9015d05360cc86e8800f001c0a640bd80fe020c05e4081848e119203ec08100fa02f637380bd0d6d23f61a3847e91f709ec37e48f9868e1bda025c07f009502f605e86ee91ef030c3774003810a0564125800284ff06a4378400180021b92058c6ef016202ba0d2c3470df902c607d80f90df21bc405881a50dd102c615786f501621adc13f847f83521bf213fc27f060623dc23f86f291ef01ec057c0af0dcd23d609785ca86eb178430b820f0c090aae15582a506e923ce1c885e091e3183c28880950b6123be162826e80e70dfc3d0402380e6008a1d8c3b1000e00340a6453b824e207a046c08d01a10cce29d85310a9105fe199817e91db0e5c2f646df8496091c36f47f9850e0b5a3c3c33f0f0d1c4e19687f88d8b1b14389478f803605a40e584630f1e033c12b434d86520d32358c66b0d621aca475c1a906411aee12686ac8d63092c358411b865e1aea051c0870145) (q (ReplayFast.packedGroup 6 0xddc1b9843a841f083c061836a846708cc14e447d8656164a01ec06100790d3610d834c88eb0d5c21d4373872a165a14ec377053a11c41c683530f8d0a76220829c856308944624125838a049214ac295003e0dcc12182b084830e0c120446f865a0cac2be445f8656117a236c3950f5d1176195832d0ae110fe2da82850b790a7614e843a85a70c1c3c887dc826304c41cb880306aa0e0c169843e8263175c2c3838302621572229c32d065616020edc1db0366114a1a2c32d06891166195863288a706bc2c54423849e118a1a2c1af06890fb6369842307d90eae22c83ae86470a141d540018dfe2374000432186420c8c174825688a30ca4196858288870e5432941a385d2068c128440d8ef6103221fc37910f910de184832084a309442364427872e1812212c32d06560ca42c842358c8608cc3194181846a08dc315405980b20602207c2dd066a0c4a204c4090d850926171829481b71b1411f82490dfe000420780db0e210a564308295003d108e126824b0eb5103e38b82490e31103630d82870c451026398824d0e5d0fc60cf81a710710fb636782470da10fae3b883618dba09343b5400f801e0d8436c86da86c31d9c36b435186f6121c228823705e20d843f2410b850e0cac0a887f910ae0d4414080fb02150ade4008091056d0ef63d486c8848306f412043bb8266220a1dcc8a509e10ec62988333026215ba1d5c2890c65048e1a98122844f080c11342df85be1fb21d3c37d0775048e1cc8122870b0e5c404436b8ed61dbc123877086c71eac44185d280f306f404a823900f10a6e14d818c853b0d7414e40f5833e10da053c039007603d2047c0a70132023a1acc37f05ba0a5a1abc3970bf10a6e425819081970244065829a869f0cbc21d434d8386227c0f34349831a07440c840cb8f9620d2047c0cb011d0c7e10188c2852b0a5442640f18416019c16280f08637189c2da83290e7e1552120c09504810ade16282b685730d0415c42fb81221fac44382908327082c0c942bd88ea1f2215cc1ab0699098611c826106aa0d5c4098848856f082c03388bd01e6093c4534193867e019c0c9427b8652200a108c2030421089e0b4889b00f9074e11383950c4223b40e9827b04a60bec0c2427b8c4a1874143827b058e18941a987930c5109ee30f83950c4223b41ae83530c521f4c28b82bd0ffd074e30f8627057209ec4768227072a188412982fb056e163c28b835f07320d6c2da8095026a20340e942fb840a236442f427b872a09ec31042bd812a16d20fbc2bd03ee122a15ec33704a6117215cc6270c3e189415c861c844f18a431285b5044e0b1c30f83950c4223b41a985570122025428b88991069089e30f85b50c520e5431088ed0aae024404a8517057a20d411383a885730a1c17d41dd83ba0ae400f42bd857a0dac18d885a817b057c05e42fb84721aaa150c339074d05560aa8660853708143b44077837a01da148c20b00ce0cfc0ca406f80de0122130c32f06c5085616c821484bb05bc0ff421182d21f7c0fe837103521f22107c20f0dc61ddc3bc420f8eea1b7c370418b85120a1c2f540dd833e062a06cc0d901ba036c38d40d98002036438442078e7a1c3c242872480131c3406f873a800f0ec4004800683f3080c0fc420186e607ce45b82fa83bb0a6c14c801e83b714dc0d8854a83a300e40a04189872e181a07fc20302d20fd207ec37d012a203a047c29b011d03ae12583aa81c7201c1c640e1840207e206ac0fb01fe1c9a049c8890a7e022e09887a2808f03ac07a82c301a90096012807b008d01e615081d080db05a441c40578406082c02b808b0a160e5c049806d00f214a414884ec80f301b4101820b00ae022c28583970126205c157406d8416015c04580e10116015c105832b0a320ca429482dd105601b429682030a1603f41d0813900f213b4128801f03120a5c27e40e186520abc294408b80ae022c07e8093040603842ff86450c9a031c04a88cd08120fb407140e180ae022c07e80930406041c0ed80e103ba20f42b040e181c2031c07e810700ae080c2a2883d0126080c07080c700ae15140ed8095041607540938133055e114a070c09303b6025407e810700ae022c10180e107d61e5c221880103bb23342fd41db80ae192a0e0c1f5110506261078385081e10943d64105862e02ba07ec2070416022c0b880570a4e17a2072c37906520eea049c0570b9901b602b85cd040e015c30c809300ae022c036820301ca17fc2fd85f7020e03f421182230366151207ec44110010396209840907da038c063865281c7214c32b409380ae01b404a864a80db022c105806d00ae1482036c057041614941d182070416015c1d083a50a22024c27a837d072a126424b851505121474082852905b6173c14b87e706561464415806d01fa09c409c87d480db20ac105818900d9024e10580570a4a082c02b84fd0416015c10382030a22142c10785cf077a087c0af842711ca0edc28a834105120d3a03bc3830481015e02b80770d72015c101809300ee155c2f9409381c601dc02b820b0406155c28281070125038e101805700ee081c2ab85e68127024c11187b508460d644194093820e1cd41c9847908ae076a02bc2030b56022c03b80e30b8616fc02b843f1001015e1d2808b00ee024c07185c30b7e031c1bb84490f7a) (ReplayFast.packedGroup 6 0xb14105806701e6064a014c0610321009e1be80b0804b0cb41be812f05e202f43c0400d804e0094471800c804f024c012c165001a04fc0dc839308f610a401482350446009c18887590d3607b405d80b50186075c38f872b0daa027c1f083e507f60f143d78025065a1b1c2b9819f025205843a9402782ca06e401383190eb1009e1808165001a0e4c23d8429005208d411181b903da075c18c869b017602d4061871f0e561b5404f807b07ce0f940a183c50086009c3a287af0ec60464125830d0ec100a60b2813f0571003609f81db08360ae2003c00d0e9e1d1c01886c9000e01241f283c511a61d32006c2a7000f121401487390e9a00bc003807f0149001e003874b0e9208b421c83c900521ce4017800d0e3a233c052402f801a1c7439480070e961d2413e874700621b2440a802f08ca10d421c83e5079201bc3d24031805202fc39c40298e8e00c438580810e9a0b44003874b00520ef2040c74f054e020401888150f521c2a040c74f054e1d24003874b001a1c74154822d015a1ca2003c0a10e72001c3858031801a1c7406f8088800f028439c80070e9e03ec018874d01421ce4003874f05a202ac041826d04d61d1c34480b701ae043c10e8081077e234c36483b300ae1eea003c007054e1d2205bc0a10e72020c3a780ab05a20432003c0b70e9a1d1c123827701421ce404182a90e5203dc00340b780621d343a3824704ee028439c808304b21d3c168828a80631d3405087390e8e003438e8031054e0aa43a4872904ee091c23280ad8f1a210a018c0a10e721d3404187470e9e03ec16880ab021a035c01886c911a602041df40ab81020fba050c74d0e8e02041df88d3017e1b22040c74708620f7c04080a10e91029605686c881430a9c024874e81131d343a380a101121d22050c43300590226153874f00920f841e6802d0e8d0126006871d055a237c394402991a60f1c12d400d8e8e02e43648029016e1ce403d80ab0e5202442798049077e0f041ef842d014a0284006808909ea0bb441f823d04b20a7c222874d08f20e4420644f38e8e13cc3a644f586321d42279c24d01721b2221ec7b300bd0a2e21e828a886710cc1e7443d887a10ce219808087c7037c1f18842890b1d343a482470e8d1186129840e81e703cc0af88728423033410842fb837e0e4c35c886b05f611ea138c06304e1110e02d829a85f7049c21482fa8847057c21182b4886f04bc0bd421587020854442441b8a7a106c2e488a10aed106e2b385c90b350ec61bb83b087b70cb445c43b18736224440141af8e261fbc3c0416582ca15240d78588875716d43d585ec86e704ec09c801e866709940ccc247079e10bc219822b031e08ec1808198846b08d419985af025e16220d4c329075501b610182dd00da05a44158123035222ca13ac1270709096e13a825b07b50bfe0d0819b032105960d981b10a6504960b2812481b3036439b80d90e061c52020c041003e04ec17f4207840e1cc21a7c32d0aed0c761bf81890886070c16e875e85e30cb43fe88b885d30b8c0cf843685c314ac2e580950c910ae60dc83190e810a761bc834e85230e5c2c3409b8412044404d427b83861f120eec2f106ba077423042398c7e08e4325423585da0ec210bc3430fe10776222888e813b004c04e40c9819207fa0dbc163032504c61208131007e07b417683190d4a0ea43c34131865209040988373083a06da098c329026106de40183970b561f8c2c34131872611c413d829c81df0b0c17081dc8133032404c80ee807f0904088803e81c306dc07f403f8482121401f82ed0fd606dc40d8291023e106a01fc0e1090a09040988217007d04c624280e102621214070839308ee0edc176813f062213cc0d382e905721c1411a42e985da0c4424280e109e6069c0ce82ed027e0ba406186c685d30bb411a4131868613ca04dc09b0fd103861768329026208d201fc2eb05d20dc419b82c501c200fc18e827089e705b43f8441d858a094c36580cd083913be2e087e30b29005e00e8016890b022c09388e2821711e422b8477076e11c421587c102150f0e24283c289db04fc045414d840605a440f814d024601940cd88b2893311c41c9448582de22ca1b9c3830932169213dc7e311260e542e2424184820ca41b942418482121413d832903ee11b42e24241848215e4198889711c109063f1857f0b2a0904278427b8b4a16ac1cb827a89331f8c2bf41f784a601f4113836f03ed12161768484892f0d0c46d448b846e2112242c48b0546049c12888e085470a8c15784850c750a8e19582af090a0a8a244c1c306a90a8e29586490546172a242c2e70652108624285bc86ab1f14210881e85cf12241794079865e01e2128c32904a10a8e04a873484a30cac2dc40eb82b203aa092c2e70249048e174825081d709dc075408b85460d540458123092e12242ad85f102660e12244c48904c2157a24bc32f0ab617c409988c08917143c24484ef10fe157a244c32f0e7d121639f855a86e71cfc2a084ef0482157a151c08b055e11ac09182a30c090dae12b807c86ab0abc2e585bd05e709842e04123836e207a045c2af06d6022c21287e30e7e14e2045c2af06d614fc0458123084a0ddc3c5812305e60d54401436b855e10942e585690b3a04bc1c785ca846b14e42b487e30a7d06060c08234853b)))) (q (q (ReplayFast.packedGroup 6 0x74c408415d8b1e18a41c98471080607d417c83aa829f0cac13a82ae81cb0e4c238840301ca1eac22841498392097204fc5c70c02027c1d3413586521eba098c39308e2100c157812702360e3a004c0c3001104ae35e846f071d04a604a884680830c5c02041198f6e0462092c2a3024e100c1bb843b04a21eac2d4411b88ba1eac2294107820e171a024c39308f610a423c845708e2112c220840307d2031c01688c7022e171c2d985ab09ee12f40248844822f1eac2d040d581aa0b6c0e1837f016607ca03ac08504f201d207cc2050785011609a8044816f0cb405b40f7880a0d9417a40e5865204a206ac1390249032e196847c818f0e4c238837708760e5401640b382760aba056c2af001902ae32a81430b31020609f82a2806700cc1a8404380860f42038c04300e1002e021800a80eb010c1ec405583161802029c14904fe1632026c48f0892031c21187c2808b0cc40d24033846e0d6c1cc81dc805b158c329839308e211ec20184290066193c01685df0b8a04cc38087ab03b202442fe8597038601fc3ef827b0c2a08341aa811b0ff6004c31881030fd6034a016c0330c9e158c3298393005a11c2019c653072611c42018033055e049c44185c480670abc2b18653072611c420185c5024e1eac2fe80330ca2177c0f086150366158c329839308ee0fe40ae81450bbe11c420187ab0bfa070c1c083b48067177c180804500660aba022c6150b8a158c0d98653072611ec214847707f211c4201883b0f5a03e40fa815d0f56045c10983f3029d00ce0938653072611c420185c50f5607842fe402d81021712008c05701ed00260048773009a00cc39087a90e1a02cc05f872d01aa1cec03a83e305a21dc2004c7a9009a00cc0088721017e0022008c011054e1dba008c77100861dac1158045009a00cc39083d70e8600843d4870d04ca00b412383cf0aaa10bc11d80b30e5a04ac043801080a3171c2e8810e809f0244017404389d612640218127009e014440f84eb029a0a8c0ce819280a3010c0938051082a12dc42c84d08087010c20184eb071a222c25f405180aa014422587bd009e0abc029817909c9014e02a805108961ef4027842b082a13ac15181d104360642027c3fd02fa013c02980ab015a12a40b284b6815b049c157842b07fa05fc10d80ca815702b4021840309d61dfc2504043882a02ac0bb804309aa08b426381f701ca01b426e40e5808602ac26a817708f610a426d84b70896100c0288055030a049c0e783650569010e0558177089613ac02880550f7a010c11a80e509c607040b48203112a04c2072c1f701ca07dc12988bd03b508d602a805108961ef420a83e9009e135c25a88590f9a131410884948323135c10884c510b212d20c2c4eb02fa0704244813082f307dc07281b703b5039607284ba80870154028844b0f7a05dc20a817905da12d426b8859008505e635f806d030a07020bbc17f055e049c0bc8177032105e61fe817d009e014c2548179035a12720bfc3fd02fa013c0bf82350952206424e423582fe0ff40be804f00a606441d688190935064625384a100aa014422587bd095610541f4804f10b21f34252841d092105de027817702f905fe1fe80cb82fa013c029817e815711ec21483fd02fa013c0298191046a02ac06582af02ff02b425640cb80aa014422587bd082a100c1fe83e902fa013c093817f0956128444188590f9a075425184a501961242055c05500a2112c11a87bd04b210540e881270155074627582af0546138c10881d0815712fc2758403039e0d7c0554235882a0ff426e82af024e05fc25484b710b20be4263417f809e014c0bf4193867205a41088320832310ac10d84e082fb13ac0c9838d097e13ac1c184c302fa0644269417d80a2014c42c84170f32049c1a982af02fa13a2116c859096d086e02a804f065e09a20edc41507d20144027885903b5074625d885909990706225841500a201540e0821b10b2074210dc44b082a131c42c81c083a31ef426441c180a201540e8419389a6064c275803f09d212fc10d847105f2105442c84030382130207bc16900da03da10dc471080612c425f849f114a130a0edc7cd0925074625b87bd0971064e0c984d281cb03942594193897e11c420a8859032307842684043898a010c26c417d86f221020bbc05307fa02b20b2c12f0939037e0b080df04c2177206fc2f3065e050c13086470b2a037c40286bd035614ec1ab4161865204c42104063858a0cdc477827300c61f520a1c2ed028605c403d414386622382094c32d0ae5007600e833905d6059c08cc2570649043e0e785c6821b0e6c202840b037e07542a2812f0b090426199805e80d704740e8406980d201ac02b844e820f1eac30040f785ba110a079c20b0541037e1bb828711760d4c3fa40b98366117a05bc12f070900a61058028816b0b141384099840a0262058c3870529011e1048046815b0cb40be40ab86560ec2052c37d067a04bc43140a1843609ea018c441089600c204fc32908b1010e02182ae81270b7402587b900b90226392824d0e45010616f804081070bf41ad85528103100c1dd407f83c200fa03ec37f10f501ee049856911ea1672037c10911ae0b5a024c0c71146041c3df87bd05920b2c111817704bd010e16e807d027204ec3c78255003d00c614682b6805f) (q (ReplayFast.packedGroup 6 0x5a00cc167032d005e03b82ed09da005600a879500590056194846c8013005418c8008802b057400a839308e2100c054838b03ae00641518127001a0c6400b8171005e083c15280f30072081c21f87ab00aa070c04681548033057400a80a90716075c006831900ae0fac204820f01760a9404480a3010e0f841ee8021007a00cc00c801b038e023c0ad88d0804300340b8831901ae05741c984710882075c0798021014e018404b82c3040e00b42458322806705740548319041e0a94153800d007a00cc117824504620ce4189403385ca0474058402f813a0a8a00ac043002a00cc01782190aa100be0178112808700bc01981eb022500560178113008600cc054802f03d6013c00a81c503ca05fc0cf87a100d20372027c03303d6010c1c9847908ae11c4201802f0206013c3ae81bb00de049c01a810f05ae057418a836080df07ac02b82a3067e019407a82b10329013e01981eb0086015c017814105460cfc07a82191189010e019802f0086013c163828f005a03441c984710882050c27885790b2a0254400404f872611e422b810305aa02aa021c02f010100ce01782410b9600bc1208454805f017c01780e9069a171c3008647072611c420a84030066050c1ea8599009e18da019c655005f040c08880e900ea0e4c23d842908f2115c2388441082a100c23981d706ee0b5c18282790066172c27386170aae088c1108091010a04040218071083e0f4c16682130e6621143d58263024e05d431d802f0b3900ce088839308e2040c182814308f2115c16b827908f610a4220840303ae00cc2bc84af0b1a01bc110810100e20f4c2268213059a1eac17783a68067040c18282c7015202fc14982c301820aec414815d01ce00cc0a9832705fe077a03ac6110c8e04543248305072611e422b82d708f610a423881d70442088c08085c109be01d420c8213072e0bec14e862e822b13bc32440e9872611cc1bb83a3074a081402b80e902de050c148811482df0e4c2398377084e04561d78273084903ce08a814081130224360404f8f56104c093804e8007000c07940b1800602c20adc0030491056600181f282af000c160415580060aaa0a5c003052d051600188b6826f000c3af4121800622fa08ec0030711045600181208213000c1b7820081e303ac1eb800301d6049c02f82dd072611c420180f111560aaa078c00f02b903ae157805e81c70ee427b40df8b82220c2ee40cd90060e0c2ee82330bb1017e06f8030807f0cb40d8884e806300fc0ae803100be13ec2d1887f0bb500c630b85cb001a0ce4105803106ea23cc238847b080610542148363043e049c0d5818d02be07c4302403191e611c43248441042200b40f480310c7500fe0be80cd01d600fc22a40cd81d600fc2f0839308e2100c07181110c921fac0788031012200b420980cd0c09038e0ae8655072611e422b84710882100c1c1808b0c76049c14180e310de040c3028091106a19240f4802c81d700fc2e54023866a069c01140c7825e06b41be81ae81870a140ae40bf8652031a03bc2ed001901ce19680c680d707ac3ae404b85d600640b781490096034a02fc05f03ae01dc12082e080bf075c02dc2410b95008e0cf88d480070dfc18c800300b61ad434c83470d65000e00180c300060e7c1bf839d02ba1a9435080230d3e0c1c34e822f054e09bc05f86a303020b4433c40238d420574123869c8007016c1bf802306fe000c02f83190d65017e0ae837f06321aea001c003073a016c1d0837f021204fc1a4811500be01cc180806b0cd219841a381570295017e035837f00be03ac18c866a81d70dfc0ac815480bf016c08e402386321a62001c05b06fe051409f87b902e2000c34b86630ce2008c3494003800605141bf813f02e21ee4035805f02b21a34337868b00470994126802280bf05143dc811f090600841bf813f02e2017c0394003828a1ee408f848300420dfc09f817100e601ac0ad800300bf19a432e8665068e017c132866b0cda0664183866680070e741cf827306fe000c09b86a880070c041a380030d5a1a2c35780eb060e1a9a001c30100060efc1e08431079a063c02f86750cee0c1c339415b80b61a5c33186710d2610f4001414580b6042408ec8e70d310426035810900e60c0408e81450cd219841a3882f02af19ac33683f7060e10e4333818f0cc90516035837f028a055618c868e828b01cc0358109023a0c041bf882f08d20efc18c86b300061ab208ec30100d6197c33d868101d60d1c33f8683060e1a12084c109023a197c0ac867a823b056c0aa410980b6198c33e81570d0d01ce1bf831102f501ae02d837f07420e740a2806b0622067c33586990d6601cc0848683031a056c20d85350a660d1c10a410980b60dfc1d0839d023a0612039c37f02e204fc02d86990d0605cc348406b80e601ac185830d0d660d1c35a407380e60c24358815c80e70dfc1b4836706320c3a035c05b07420e7434c869706161a540358073033e0632039c05b0d320c2c34a869700d619f41bf807a80d7016c1bf807300d604fc34980210ce205c40844185869204fa0bfc229044a078a0bec03f0bc201ec35e85ca80b70da41ce805a82f71acc33586bb02b905e60b1805b07e905de066802c82cb07d435e415d8c520c6c314815d0726059423840bd87b602f40bd416586ee) (ReplayFast.packedGroup 6 0x9c00b82f90002061c002814d0022005400480790035009e013819b01fd009e00b816903f2072c18f8227040607f419c82b3033a014414d400f8016009c003800f000a00340188021004a0292013c1e1001f009c002837d001e0cb41d78797004a202c004400f801e009c0128005014a001a013c399004a00140038015004204bc02e402580ae0052005c029066a002a011c2c500360cac00a804306f60074162801b072a0084061885c80170084027800b0012005c02d8037072a009c002400b809e0cb400a837b006e0e540e18205001607ec106804f002e22040ff815f0046014c3c44023872a0cb424380ed0059002e01181c3028a002a011c2dd0051002e014801703c2014c01b8395009e00ac0118025001500ae00b80290066078402980c5006e00540278041007e00aa020c37b072a12043c4824f041a010407c4033818a00dc00a837b072a00a40278047090e12041db824f0fba0d042038029049e118c0af8037072a00541bd81e1008e121c076804f005b008c21b800a805300a41028111008a05dc021802d029200ca022c04f00020e540228004809f005c0034047802e032a01fc205006e070c1ca832d018e008201bc177040a05b40ff81fd06e223aa019c0370132007a016c047009e00b2014c00d002f125c17c800100be006c197803b05b2005c061802908ce116c0198850805305a401f83390696117c1a081ab00520af202fc06702ae03841d4405d81ee0d74223405b865a001a02bc057000901661ff805880af02540084055800204cc002402d857e00b2028c2530059013e12a802c8093033c0164047853200b2021c2c30059010619d80b4807f081401f403586f206a2015c03506561afc0154013837e06f4009403f83960322000c0010cb100f6000810c8077000432d403580020d3a019c001047100c6000831c805f00040c4402b800216ea011c0010b610086000856a803b000430c401b800218fa00cc0010c0d005e0008656802b0004325401380021752008c0010a5d003e0008536801700042a5400980021792003c0010b3d00162e68001800200240034001800e001400086bf055e049c00880d7002e0e4c238847708060edc083800b0f5617c4267800e80170004003839308e2100c00880050d7e0abc093810708f2115c23b83b7088210ac09c80b302e2005c25e85bd02a2117c42b87f906820a040da82c701f61f74077800b049e00b41e5826700562002003c011002a109c002800106ee0e4c238800708d610ea003c20b058a019c0db80070026050401d80191191001e19c82eb02f10006008801500420014003800100360e4c238844b08060abc0088461005a0b14207824f024e082400e85e3002e00243de80c5025a1edc41c8341068a161c3d5857880130e4c2388403055e004409388c6800f0074000839308ee0edc238840307fa0abc09383f10022005c0f68007017a00242ba81470ad900760088015003a0086213839308e20ddc21d807b01c9007600d8005116a0abc00d81a3066a0b7447488cb0f6e16b441c401b80360046008805f0142004402f81e1001900460008104801f02e4085400580020c5c0578005002a1152002c0150b96001419c80010022003c1c9847106b2146c19580410b79003e000810500b5002644187ab0af5001600b839308ee0edc238840307fa00141578127017a13c42bc88690b29001600a85cb05c201ec0ea400180020054018800503760e4c23884030002005c00780090002005435f80d0801f00542ce88a90b95002600281c3072611c42018001002a027c213812501ae002410e808b024e003c3d585ef0996042a007c0150b950016002800f05c6058c10b400f85c604dc000801500e61672002c00505c604dc0a28001002a00740ac80d105c60dac0a580610012022c01d8111008d00260008008800b0004276800c800302bc00082e300420abc002813b001e04dc0e1801b872611c420182af024e046c098851a801f00841578005006a04ec00082d302ba003c0f581b900a60fb2002c021055e0cd400082e30046001400d811880470abc093815d072611e422b847108060d6406a813906e6041c08482430f3a1f82010c001066a008423f82e903ca231405482cf03420db4183883880430cd4000835903d600840e181c508fe018c157812700910086000833505c60ba40f381a1042d001620882ae8003005c01180eb02ba00040f680f10b8e0a2405783d7001e22741838183000a20e2000c335106e00cc19a80eb0042000404d816b02790006010815d072611e422b8471080603ac09382e30002040c10b816d10ea0142000c0eb024e05740108093005a00f4181848d072611c42258403005e1ee43db8035007e0c1c3ee824f00860314000823f049a0362021c7bd01bd00fe0ae80d301b500f600b839308e2100c07184fe804300bc075811f00421234149807d02da0732010c0eb024e0574010802d072a0332019c343103900be1a18838804304ac22e401b85ee104409040178aca057400b80210a7200fc2a681e10035005e00b82f9004300542b482af024e14fc1c9847108061eac2a3401b802e14fc0b28540802f15a400ac2e702c2008400d8017002a01fc13085f080430054176800880370e5c09a4017802e0ca41c9847106ee11d200cc01900ba01940a040178142))) (q (ReplayFast.packedGroup 3 0x9c0178003080a06ec03580128013003c0038021016e0062001c01d000600141be802700160034004802f0736102c08b400d815a04fc0058015000a000c01383350022001c07e81b1072a007c014801a8017002c0fa800c8017000c0088005004e00240178015012a03da001c003000e002c00c8005016e0082001c0230752000a014c2dd0051009e195801b0652000416e8327004e00a60288312804f0ca4000805b00da006400a83290002016c00286bf051a00440268128803f0d7c02c81ce80130284013801705f205a419c80010406002440f829b024e00e40258123115a007c3ef8497009200ec1ca80348013) (q (ReplayFast.packedGroup 1 0x2005c171000600241be802700161434017803c801705c4007400383de002401280028013002400b801900420024013838500aa1afc0a7801a8007) (ReplayFast.packedGroup 0 0xa000c000800908010006005800700120094010808305f2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13064 : (runProg 6 (evenMask 217) (s13064,get4 s13064 0) p13064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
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
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h63 h64 h76 h84 h87 h90 h98 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u104 := (R (R (R (R (R Z2081 u72 72) u100 100) u103 103) u112 112) u120 120)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s13064 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z1530 126),Z3563,(R (R (R Z5571 u63 63) u112 112) u127 127)⟩,⟨(R u7 Z342 7),(R u7 Z1997 7),Z3873,(R Z6382 u104 104)⟩,⟨(R u7 Z725 7),Z2613,Z4966,Z6925⟩,⟨(R Z1102 u30 30),(R u57 Z3020 57),Z5224,(R Z1102 u30 30)⟩⟩,⟨⟨Z35,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3614,(R (R (R Z5686 u63 63) u100 100) u127 127)⟩,⟨(R (R Z515 u12 12) u43 43),(R Z2161 u46 46),(R Z4191 u90 90),(R (R Z6550 u28 28) u104 104)⟩,⟨(R u65 Z845 65),(R (R u117 Z2767 117) u125 125),(R Z5034 u124 124),(R (R Z7135 u28 28) u52 52)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R u126 Z3206 126),(R Z5313 u90 90),(R u87 (R u71 Z1169 71) 87)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1788,Z3708,(R (R (R Z5767 u63 63) u106 106) u127 127)⟩,⟨(R u108 (R u76 Z591 76) 108),(R u126 Z2382 126),Z4315,(R Z6746 u52 52)⟩,⟨(R (R Z914 u84 84) u90 90),Z2825,(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z7520 u52 52)⟩,⟨(R u57 Z1248 57),Z3352,(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),(R u57 Z1248 57)⟩⟩,⟨⟨Z290,Z1934,Z3782,Z5978⟩,⟨(R (R Z675 u30 30) u46 46),(R u121 Z2542 121),(R (R (R Z4587 u63 63) u106 106) u127 127),(R Z6867 u52 52)⟩,⟨(R (R Z1046 u23 23) u53 53),(R u57 Z2945 57),(R (R Z5170 u84 84) u124 124),(R Z7716 u52 52)⟩,⟨Z1389,Z3424,(R (R Z5498 u63 63) u127 127),Z1389⟩⟩⟩,⟨⟨⟨(R u1 Z14 1),(R u126 Z1542 126),Z3569,(R Z5598 u106 106)⟩,⟨(R u1 Z402 1),(R u56 Z2047 56),Z3877,(R Z6410 u28 28)⟩,⟨Z778,Z2646,Z4973,(R Z6941 u104 104)⟩,⟨Z1119,(R u121 Z3059 121),Z5241,Z1119⟩⟩,⟨⟨(R u1 Z39 1),Z1649,Z3619,(R (R (R (R Z5707 u63 63) u100 100) u124 124) u127 127)⟩,⟨(R u107 (R u76 Z529 76) 107),(R u108 (R u107 Z2222 107) 108),(R Z4215 u106 106),(R (R Z6610 u98 98) u104 104)⟩,⟨Z866,(R u62 (R u56 Z2783 56) 62),(R Z5045 u124 124),(R Z7217 u28 28)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R Z5334 u90 90),(R u87 (R u71 Z1175 71) 87)⟩⟩,⟨⟨(R Z163 u12 12),Z1822,Z3733,(R (R (R Z5778 u63 63) u106 106) u127 127)⟩,⟨Z631,Z2403,Z4391,(R Z6808 u28 28)⟩,⟨(R Z938 u23 23),(R u56 Z2894 56),(R Z5121 u84 84),(R Z7590 u28 28)⟩,⟨(R u121 Z1279 121),Z3359,(R (R Z5406 u90 90) u124 124),(R u121 Z1279 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z1949 u46 46),Z3829,(R Z6010 u104 104)⟩,⟨Z692,(R u121 (R u117 Z2550 117) 121),(R (R Z4691 u63 63) u127 127),Z6888⟩,⟨(R u117 Z1058 117),(R u121 Z2951 121),(R (R (R Z5182 u63 63) u84 84) u127 127),(R (R (R Z7743 u28 28) u98 98) u104 104)⟩,⟨Z1393,Z3452,(R Z5519 u124 124),Z1393⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),Z1556,Z3579,(R (R (R Z5616 u63 63) u106 106) u127 127)⟩,⟨Z440,(R u57 Z2093 57),Z4055,(R Z6486 u52 52)⟩,⟨(R u76 Z796 76),(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z4989 u124 124),(R Z7060 u98 98)⟩,⟨Z1126,(R (R (R Z3094 u28 28) u44 44) u64 64),Z5262,Z1126⟩⟩,⟨⟨(R u65 Z62 65),(R u65 Z1701 65),Z3642,(R (R Z5731 u63 63) u127 127)⟩,⟨(R u76 Z580 76),(R u107 Z2241 107),(R (R Z4251 u63 63) u127 127),(R Z6646 u52 52)⟩,⟨Z877,(R u62 Z2790 62),(R Z5060 u84 84),(R (R Z7285 u52 52) u104 104)⟩,⟨(R u56 Z1197 56),Z3322,(R (R Z5350 u90 90) u124 124),(R u56 Z1197 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u117 Z1903 117),Z3757,(R (R Z5831 u63 63) u127 127)⟩,⟨(R (R Z646 u69 69) u79 79),Z2463,(R (R Z4419 u63 63) u127 127),Z6832⟩,⟨Z958,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R (R Z5128 u84 84) u100 100) u106 106),(R (R Z7595 u28 28) u52 52)⟩,⟨(R (R Z1311 u28 28) u30 30),Z3382,(R Z5424 u112 112),(R (R Z1311 u28 28) u30 30)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z1975 u98 98),Z3859,Z6058⟩,⟨Z702,(R Z2581 u52 52),(R (R Z4936 u63 63) u127 127),Z6892⟩,⟨Z1076,(R u121 Z2962 121),(R Z5197 u90 90),(R (R (R Z7761 u28 28) u52 52) u104 104)⟩,⟨(R Z1469 u30 30),Z3498,(R (R Z5541 u63 63) u127 127),(R Z1469 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u87 Z1584 87),Z3609,(R (R (R Z5652 u63 63) u124 124) u127 127)⟩,⟨(R u76 Z467 76),(R u121 Z2126 121),(R Z4115 u124 124),(R Z6526 u52 52)⟩,⟨(R u1 Z823 1),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R Z5010 u124 124),Z7075⟩,⟨(R u87 (R u71 Z1161 71) 87),(R u62 Z3181 62),(R (R (R Z5297 u63 63) u112 112) u127 127),(R u87 (R u71 Z1161 71) 87)⟩⟩,⟨⟨(R u65 Z67 65),Z1729,Z3651,(R Z5741 u124 124)⟩,⟨(R u108 (R u76 Z587 76) 108),(R Z2342 u125 125),(R Z4283 u90 90),Z6715⟩,⟨Z897,(R u126 (R u117 Z2807 117) 126),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z7413 u28 28)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z3337,(R Z5367 u90 90),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩⟩,⟨⟨Z267,Z1924,Z3763,(R (R (R Z5862 u63 63) u124 124) u127 127)⟩,⟨Z653,(R u57 Z2509 57),Z4531,(R Z6841 u28 28)⟩,⟨Z976,(R u57 Z2941 57),(R Z5142 u84 84),(R (R Z7695 u28 28) u52 52)⟩,⟨Z1358,Z3388,(R (R Z5463 u63 63) u127 127),Z1358⟩⟩,⟨⟨(R u7 Z338 7),(R u7 Z1986 7),Z3863,(R Z6310 u28 28)⟩,⟨(R u7 Z713 7),(R Z2607 u98 98),Z4952,Z6898⟩,⟨(R Z1097 u30 30),(R u62 (R u57 Z2970 57) 62),(R (R (R Z5207 u63 63) u90 90) u127 127),(R (R Z7825 u52 52) u104 104)⟩,⟨(R Z1495 u125 125),Z3512,(R (R (R Z5550 u63 63) u106 106) u127 127),(R Z1495 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u126 Z1535 126),Z3564,(R Z5575 u124 124)⟩,⟨(R u7 Z343 7),Z2041,Z3874,(R Z6394 u52 52)⟩,⟨Z758,Z2632,Z4968,(R Z6927 u104 104)⟩,⟨Z1103,(R u57 Z3022 57),Z5229,Z1103⟩⟩,⟨⟨(R u1 Z36 1),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3615,(R (R (R Z5691 u100 100) u112 112) u124 124)⟩,⟨(R (R Z517 u12 12) u43 43),(R (R Z2162 u44 44) u46 46),Z4195,(R Z6558 u28 28)⟩,⟨(R u65 Z847 65),(R (R u117 Z2769 117) u125 125),(R (R Z5035 u63 63) u127 127),(R (R Z7150 u52 52) u98 98)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R u126 Z3208 126),(R Z5321 u90 90),(R u87 (R u71 Z1171 71) 87)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u107 Z1805 107),Z3710,(R (R Z5768 u106 106) u112 112)⟩,⟨(R u108 (R u76 Z592 76) 108),(R u126 Z2384 126),(R (R Z4367 u63 63) u127 127),(R Z6762 u52 52)⟩,⟨(R (R Z916 u84 84) u90 90),(R u117 (R u87 Z2864 87) 117),(R (R Z5105 u84 84) u106 106),(R (R Z7529 u28 28) u52 52)⟩,⟨(R u121 Z1274 121),Z3353,(R (R Z5390 u90 90) u112 112),(R u121 Z1274 121)⟩⟩,⟨⟨Z291,Z1936,Z3789,Z5986⟩,⟨(R (R Z676 u30 30) u46 46),(R u121 (R u117 Z2544 117) 121),Z4627,(R (R Z6876 u52 52) u104 104)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R u57 Z2946 57),(R (R (R Z5171 u63 63) u84 84) u127 127),(R (R Z7725 u52 52) u104 104)⟩,⟨Z1390,Z3425,(R (R Z5502 u63 63) u127 127),Z1390⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u126 Z1546 126),Z3570,(R Z5606 u124 124)⟩,⟨(R u65 Z424 65),Z2052,Z3878,(R Z6418 u98 98)⟩,⟨(R Z779 u12 12),Z2649,(R Z4977 u124 124),(R Z6961 u28 28)⟩,⟨Z1123,(R u121 (R u107 Z3060 107) 121),(R Z5245 u124 124),Z1123⟩⟩,⟨⟨(R u1 Z40 1),(R u1 Z1663 1),Z3620,(R (R Z5710 u106 106) u112 112)⟩,⟨(R u108 (R u76 Z576 76) 108),(R u108 (R u107 Z2223 107) 108),Z4223,(R (R Z6611 u98 98) u104 104)⟩,⟨Z868,(R u62 (R u56 Z2786 56) 62),(R (R Z5046 u63 63) u127 127),(R Z7246 u52 52)⟩,⟨Z1182,Z3318,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1182⟩⟩,⟨⟨Z164,Z1825,Z3735,(R (R (R (R Z5788 u63 63) u106 106) u124 124) u127 127)⟩,⟨Z632,Z2405,Z4397,(R Z6816 u52 52)⟩,⟨(R Z940 u23 23),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R Z5125 u84 84) u124 124),(R Z7591 u28 28)⟩,⟨(R u121 Z1280 121),Z3372,(R (R (R Z5407 u63 63) u90 90) u127 127),(R u121 Z1280 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z1959,Z3830,(R Z6022 u52 52)⟩,⟨Z699,(R u121 (R u117 Z2551 117) 121),(R (R (R Z4731 u63 63) u124 124) u127 127),Z6889⟩,⟨(R u117 (R u87 Z1062 87) 117),(R u121 Z2952 121),(R (R (R (R Z5192 u63 63) u84 84) u124 124) u127 127),(R (R (R Z7746 u28 28) u52 52) u98 98)⟩,⟨(R u76 Z1426 76),Z3454,(R Z5521 u100 100),(R u76 Z1426 76)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1579 u23 23) u63 63),Z3589,(R Z5630 u124 124)⟩,⟨Z458,(R u121 (R u107 Z2121 107) 121),Z4067,(R Z6502 u98 98)⟩,⟨(R (R (R Z808 u72 72) u79 79) u112 112),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z4990 u63 63) u127 127),Z7061⟩,⟨Z1127,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z5267 u63 63) u127 127),Z1127⟩⟩,⟨⟨(R u65 Z63 65),Z1723,Z3645,(R Z5732 u112 112)⟩,⟨(R u108 (R u76 Z581 76) 108),Z2295,(R Z4259 u90 90),(R (R Z6682 u52 52) u104 104)⟩,⟨Z879,(R u62 Z2792 62),(R Z5067 u84 84),(R Z7299 u98 98)⟩,⟨(R u56 Z1200 56),Z3326,(R (R (R Z5351 u63 63) u90 90) u127 127),(R u56 Z1200 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u117 Z1905 117),Z3759,(R (R (R Z5837 u63 63) u124 124) u127 127)⟩,⟨(R (R Z647 u69 69) u79 79),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z4467 u63 63) u127 127),(R Z6834 u104 104)⟩,⟨(R u87 Z961 87),(R u57 Z2938 57),(R (R Z5132 u84 84) u100 100),(R Z7641 u52 52)⟩,⟨(R Z1312 u28 28),Z3384,Z5425,(R Z1312 u28 28)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1976 u98 98) u104 104),Z3860,Z6074⟩,⟨Z703,(R Z2582 u52 52),(R (R Z4945 u90 90) u112 112),(R Z6893 u98 98)⟩,⟨Z1077,(R u121 Z2963 121),(R Z5202 u90 90),(R (R Z7766 u28 28) u52 52)⟩,⟨(R Z1470 u30 30),Z3501,(R (R Z5544 u106 106) u112 112),(R Z1470 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u87 Z1590 87),Z3610,(R (R Z5661 u100 100) u124 124)⟩,⟨(R u76 Z477 76),(R u121 Z2128 121),(R (R Z4127 u84 84) u90 90),(R Z6527 u52 52)⟩,⟨(R u1 Z825 1),(R u117 Z2755 117),(R (R Z5011 u63 63) u127 127),(R Z7077 u104 104)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z5301 u124 124),(R u87 (R u71 Z1163 71) 87)⟩⟩,⟨⟨(R u65 Z69 65),Z1735,Z3672,(R (R Z5742 u63 63) u127 127)⟩,⟨(R u108 (R u76 Z588 76) 108),(R Z2344 u125 125),(R Z4291 u90 90),Z6716⟩,⟨Z909,(R u126 Z2815 126),(R (R Z5075 u84 84) u90 90),(R (R Z7451 u28 28) u52 52)⟩,⟨Z1235,Z3339,(R (R Z5371 u90 90) u124 124),Z1235⟩⟩,⟨⟨Z268,Z1925,Z3776,(R (R (R Z5868 u63 63) u124 124) u127 127)⟩,⟨Z654,(R u121 Z2535 121),(R Z4559 u106 106),(R (R Z6843 u28 28) u104 104)⟩,⟨Z982,(R u57 Z2942 57),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z7705 u98 98)⟩,⟨(R Z1363 u28 28),Z3390,(R Z5467 u106 106),(R Z1363 u28 28)⟩⟩,⟨⟨(R u7 Z339 7),(R u7 Z1987 7),Z3864,Z6350⟩,⟨(R u7 Z714 7),Z2608,Z4960,(R Z6899 u52 52)⟩,⟨(R Z1098 u30 30),(R u62 (R u57 Z2971 57) 62),Z5208,(R Z1098 u30 30)⟩,⟨(R Z1496 u125 125),Z3519,(R Z5564 u124 124),(R Z1496 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u126 Z1536 126),Z3566,(R (R Z5576 u63 63) u127 127)⟩,⟨(R u7 Z344 7),(R u56 Z2042 56),Z3875,Z6398⟩,⟨Z768,(R Z2635 u52 52),(R Z4969 u106 106),(R Z6938 u98 98)⟩,⟨Z1108,(R u57 Z3033 57),(R Z5233 u124 124),Z1108⟩⟩,⟨⟨(R u1 Z37 1),Z1640,Z3616,(R (R (R (R Z5692 u63 63) u100 100) u112 112) u127 127)⟩,⟨(R (R Z518 u12 12) u43 43),(R u108 (R u107 Z2217 107) 108),Z4199,(R (R Z6562 u28 28) u52 52)⟩,⟨Z859,(R (R u117 Z2770 117) u125 125),(R (R Z5040 u112 112) u124 124),(R (R Z7165 u52 52) u104 104)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R u126 Z3209 126),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u87 (R u71 Z1172 71) 87)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1814 u67 67) u100 100) u103 103),Z3713,(R (R (R Z5772 u106 106) u112 112) u124 124)⟩,⟨Z599,(R u126 Z2394 126),Z4379,Z6764⟩,⟨Z917,(R u56 Z2881 56),(R (R Z5113 u84 84) u124 124),(R Z7586 u52 52)⟩,⟨(R u121 Z1276 121),Z3355,(R (R (R Z5396 u63 63) u90 90) u127 127),(R u121 Z1276 121)⟩⟩,⟨⟨Z292,Z1937,Z3823,(R Z5998 u98 98)⟩,⟨(R (R Z677 u30 30) u46 46),(R u121 Z2547 121),(R (R Z4647 u63 63) u127 127),Z6884⟩,⟨Z1054,(R u57 Z2947 57),(R (R (R (R Z5177 u63 63) u84 84) u112 112) u127 127),(R Z7732 u52 52)⟩,⟨Z1391,Z3427,(R (R (R Z5508 u63 63) u124 124) u127 127),Z1391⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1553,Z3572,(R (R Z5607 u63 63) u127 127)⟩,⟨(R u65 Z430 65),(R u57 Z2089 57),Z3879,(R Z6430 u104 104)⟩,⟨(R Z780 u12 12),Z2658,(R (R Z4978 u63 63) u127 127),(R (R Z6999 u28 28) u52 52)⟩,⟨Z1124,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z5246 u63 63) u127 127),Z1124⟩⟩,⟨⟨(R u1 Z42 1),(R u1 Z1672 1),Z3633,(R (R Z5715 u106 106) u124 124)⟩,⟨(R u76 Z577 76),(R u108 (R u107 Z2224 107) 108),Z4231,(R (R Z6622 u52 52) u98 98)⟩,⟨Z873,(R u62 (R u56 Z2787 56) 62),(R Z5049 u124 124),(R (R Z7255 u28 28) u52 52)⟩,⟨Z1193,Z3319,(R Z5341 u90 90),Z1193⟩⟩,⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),Z1831,Z3754,(R (R Z5821 u112 112) u124 124)⟩,⟨Z635,(R (R Z2427 u43 43) u63 63),Z4399,(R Z6829 u28 28)⟩,⟨Z941,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R (R Z5126 u63 63) u84 84) u127 127),(R (R Z7592 u28 28) u104 104)⟩,⟨(R Z1282 u90 90),Z3373,(R (R (R (R Z5417 u63 63) u90 90) u124 124) u127 127),(R Z1282 u90 90)⟩⟩,⟨⟨(R Z298 u69 69),Z1960,Z3854,Z6026⟩,⟨Z700,Z2560,(R (R Z4919 u84 84) u124 124),Z6890⟩,⟨(R u117 (R u87 Z1064 87) 117),(R u121 Z2957 121),(R Z5193 u90 90),(R (R Z7749 u28 28) u104 104)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z3456,(R (R (R Z5531 u63 63) u100 100) u127 127),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1580,Z3591,(R (R Z5631 u63 63) u127 127)⟩,⟨Z459,(R u121 (R u107 Z2123 107) 121),Z4079,Z6506⟩,⟨Z811,(R (R (R Z2716 u84 84) u100 100) u124 124),(R (R Z5000 u100 100) u124 124),(R Z7063 u104 104)⟩,⟨Z1128,(R u62 (R u57 Z3130 57) 62),(R (R (R Z5276 u63 63) u106 106) u127 127),Z1128⟩⟩,⟨⟨(R u65 Z64 65),Z1724,Z3647,(R (R Z5736 u112 112) u124 124)⟩,⟨(R u108 (R u76 Z582 76) 108),(R Z2320 u46 46),(R Z4271 u90 90),(R Z6710 u52 52)⟩,⟨Z882,(R u126 (R u117 Z2803 117) 126),(R Z5068 u84 84),Z7300⟩,⟨(R u56 Z1201 56),Z3333,(R (R (R (R Z5362 u63 63) u90 90) u100 100) u127 127),(R u56 Z1201 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u117 Z1914 117),Z3760,(R (R (R Z5842 u63 63) u112 112) u127 127)⟩,⟨(R (R Z651 u69 69) u79 79),(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z4515 u106 106),(R Z6837 u52 52)⟩,⟨Z971,(R u57 Z2939 57),(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),(R (R Z7689 u28 28) u98 98)⟩,⟨(R (R Z1314 u28 28) u30 30),Z3385,(R Z5429 u124 124),(R (R Z1314 u28 28) u30 30)⟩⟩,⟨⟨(R u7 Z336 7),(R u7 Z1981 7),Z3861,(R Z6094 u52 52)⟩,⟨Z704,(R Z2586 u52 52),(R (R Z4950 u90 90) u124 124),Z6894⟩,⟨Z1089,(R (R u121 Z2964 121) u125 125),(R Z5203 u90 90),(R (R Z7801 u52 52) u98 98)⟩,⟨(R Z1472 u30 30),Z3505,(R Z5545 u106 106),(R Z1472 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1606,Z3611,(R (R (R Z5662 u63 63) u100 100) u127 127)⟩,⟨(R (R Z491 u90 90) u106 106),(R (R Z2157 u44 44) u46 46),(R (R Z4151 u84 84) u106 106),(R (R Z6538 u28 28) u98 98)⟩,⟨(R u65 Z840 65),(R u117 Z2764 117),(R (R Z5019 u106 106) u124 124),(R Z7097 u28 28)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R u126 Z3204 126),(R (R Z5302 u63 63) u127 127),(R u87 (R u71 Z1165 71) 87)⟩⟩,⟨⟨(R Z87 u98 98),Z1736,Z3691,(R (R Z5746 u63 63) u127 127)⟩,⟨(R u76 Z589 76),(R Z2345 u125 125),(R (R (R Z4309 u63 63) u90 90) u127 127),Z6732⟩,⟨(R (R Z911 u84 84) u90 90),(R u126 Z2816 126),(R (R (R Z5086 u84 84) u90 90) u124 124),(R (R Z7481 u52 52) u104 104)⟩,⟨(R u57 Z1239 57),Z3341,(R (R (R Z5372 u63 63) u90 90) u127 127),(R u57 Z1239 57)⟩⟩,⟨⟨Z269,Z1928,Z3778,Z5954⟩,⟨Z657,(R u121 (R u117 Z2538 117) 121),(R Z4567 u106 106),(R (R Z6846 u28 28) u52 52)⟩,⟨(R (R Z992 u28 28) u52 52),(R u57 Z2943 57),(R (R Z5151 u84 84) u106 106),(R (R Z7707 u98 98) u104 104)⟩,⟨(R Z1364 u28 28),Z3413,(R (R (R Z5472 u63 63) u106 106) u127 127),(R Z1364 u28 28)⟩⟩,⟨⟨(R u7 Z340 7),(R u7 Z1990 7),Z3866,Z6358⟩,⟨(R u7 Z722 7),(R Z2611 u98 98),(R Z4964 u124 124),Z6900⟩,⟨(R Z1100 u30 30),(R u62 (R u57 Z2972 57) 62),Z5211,(R Z1100 u30 30)⟩,⟨(R Z1497 u125 125),Z3528,(R (R Z5565 u63 63) u127 127),(R Z1497 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 Z1541 126),Z3568,(R (R (R Z5586 u63 63) u124 124) u127 127)⟩,⟨(R u1 Z389 1),(R u56 Z2044 56),Z3876,Z6406⟩,⟨Z774,Z2645,Z4971,Z6939⟩,⟨Z1114,(R u121 (R u107 Z3058 107) 121),(R (R Z5234 u63 63) u127 127),Z1114⟩⟩,⟨⟨(R u1 Z38 1),Z1642,Z3617,(R (R (R Z5697 u63 63) u100 100) u127 127)⟩,⟨(R u76 Z522 76),(R u108 (R u107 Z2220 107) 108),Z4211,(R Z6602 u98 98)⟩,⟨Z864,Z2772,(R (R (R Z5041 u63 63) u112 112) u127 127),(R Z7200 u52 52)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R u126 (R Z3210 u125 125) 126),(R Z5327 u90 90),(R u87 (R u71 Z1174 71) 87)⟩⟩,⟨⟨(R Z162 u12 12),Z1819,Z3715,(R (R (R (R Z5773 u63 63) u106 106) u112 112) u127 127)⟩,⟨Z609,Z2401,(R Z4383 u106 106),(R Z6804 u52 52)⟩,⟨Z926,(R u56 Z2888 56),(R (R (R Z5114 u63 63) u84 84) u127 127),(R (R Z7589 u28 28) u98 98)⟩,⟨(R u121 Z1277 121),Z3357,(R (R (R (R Z5402 u63 63) u90 90) u112 112) u127 127),(R u121 Z1277 121)⟩⟩,⟨⟨Z293,(R Z1948 u46 46),Z3827,Z6002⟩,⟨Z680,(R u121 Z2548 121),(R (R Z4689 u63 63) u127 127),Z6886⟩,⟨(R u117 Z1056 117),(R u121 Z2949 121),(R (R Z5181 u84 84) u124 124),(R (R Z7741 u28 28) u98 98)⟩,⟨Z1392,Z3428,(R Z5511 u106 106),Z1392⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z1554,Z3575,(R (R Z5615 u106 106) u124 124)⟩,⟨Z436,(R u57 Z2091 57),Z3881,(R Z6442 u52 52)⟩,⟨(R Z783 u12 12),Z2660,Z4980,(R (R Z7029 u52 52) u104 104)⟩,⟨Z1125,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z5257 u63 63) u100 100) u127 127),Z1125⟩⟩,⟨⟨(R u1 Z44 1),(R u65 Z1698 65),Z3635,(R (R (R Z5716 u63 63) u106 106) u127 127)⟩,⟨(R u76 Z578 76),(R u107 Z2233 107),(R (R Z4249 u63 63) u127 127),(R Z6626 u98 98)⟩,⟨Z875,(R u62 Z2789 62),(R (R (R Z5056 u63 63) u124 124) u127 127),(R (R Z7270 u52 52) u98 98)⟩,⟨(R u56 Z1195 56),Z3321,(R Z5346 u90 90),(R u56 Z1195 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1871,Z3756,(R (R Z5827 u63 63) u127 127)⟩,⟨Z644,(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),(R (R Z4417 u63 63) u127 127),(R Z6831 u98 98)⟩,⟨(R Z943 u23 23),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R Z5127 u84 84) u100 100),(R Z7594 u28 28)⟩,⟨(R (R Z1310 u28 28) u30 30),Z3375,(R Z5421 u106 106),(R (R Z1310 u28 28) u30 30)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1971 u98 98) u104 104),Z3858,Z6050⟩,⟨Z701,Z2579,(R (R (R Z4920 u63 63) u84 84) u127 127),(R Z6891 u28 28)⟩,⟨(R u117 Z1067 117),(R u121 Z2961 121),(R Z5195 u90 90),(R (R Z7752 u28 28) u52 52)⟩,⟨Z1447,Z3469,Z5536,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u87 Z1581 87),Z3596,(R (R Z5642 u63 63) u127 127)⟩,⟨(R Z462 u12 12),(R u121 (R u107 Z2125 107) 121),(R Z4113 u124 124),(R Z6514 u104 104)⟩,⟨(R u1 Z814 1),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R (R Z5001 u63 63) u100 100) u127 127),(R Z7074 u98 98)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R u62 (R u57 Z3131 57) 62),(R (R Z5291 u63 63) u127 127),(R u87 (R u71 Z1158 71) 87)⟩⟩,⟨⟨(R u65 Z66 65),Z1726,Z3649,(R (R (R Z5737 u63 63) u112 112) u127 127)⟩,⟨(R u108 (R u76 Z585 76) 108),Z2336,(R (R Z4275 u90 90) u106 106),Z6713⟩,⟨Z884,(R u126 (R u117 Z2806 117) 126),(R (R Z5071 u84 84) u124 124),(R Z7302 u104 104)⟩,⟨(R u87 Z1210 87),Z3335,(R (R Z5366 u90 90) u112 112),(R u87 Z1210 87)⟩⟩,⟨⟨Z247,(R (R Z1919 u69 69) u103 103),Z3762,(R (R (R (R Z5852 u63 63) u112 112) u124 124) u127 127)⟩,⟨Z652,(R (R (R Z2480 u44 44) u46 46) u64 64),Z4523,(R (R Z6840 u28 28) u98 98)⟩,⟨Z973,(R u57 Z2940 57),(R (R Z5138 u84 84) u106 106),(R (R Z7692 u28 28) u104 104)⟩,⟨Z1341,Z3386,(R (R Z5430 u63 63) u127 127),Z1341⟩⟩,⟨⟨(R u7 Z337 7),(R u7 Z1984 7),Z3862,Z6098⟩,⟨(R u7 Z710 7),Z2590,(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z6896 u104 104)⟩,⟨Z1092,(R u62 (R u57 Z2966 57) 62),(R (R Z5206 u90 90) u124 124),(R (R (R Z7810 u52 52) u98 98) u104 104)⟩,⟨Z1487,Z3506,(R (R Z5549 u106 106) u124 124),Z1487⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3613,(R (R (R (R Z5671 u63 63) u100 100) u106 106) u127 127)⟩,⟨(R Z514 u12 12),(R (R Z2159 u44 44) u46 46),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z6542 u28 28)⟩,⟨(R u65 Z843 65),(R (R u117 Z2766 117) u125 125),(R (R (R Z5020 u63 63) u106 106) u127 127),(R Z7126 u52 52)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R u126 Z3205 126),(R (R (R Z5312 u63 63) u124 124) u127 127),(R u87 (R u71 Z1167 71) 87)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1787 u43 43),Z3707,(R (R (R Z5752 u63 63) u124 124) u127 127)⟩,⟨(R u108 (R u76 Z590 76) 108),(R Z2346 u125 125),(R (R (R Z4311 u63 63) u90 90) u127 127),Z6733⟩,⟨(R (R Z912 u84 84) u90 90),(R u126 Z2818 126),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R Z7499 u52 52)⟩,⟨(R u57 Z1242 57),Z3351,(R (R (R Z5375 u90 90) u106 106) u112 112),(R u57 Z1242 57)⟩⟩,⟨⟨Z270,Z1931,Z3780,Z5974⟩,⟨Z663,(R u121 Z2541 121),(R (R (R Z4585 u63 63) u106 106) u127 127),(R (R Z6861 u52 52) u98 98)⟩,⟨Z1023,(R u57 Z2944 57),(R (R (R (R Z5156 u63 63) u84 84) u106 106) u127 127),(R Z7713 u104 104)⟩,⟨Z1388,Z3422,(R (R Z5487 u63 63) u127 127),Z1388⟩⟩,⟨⟨(R u7 Z341 7),(R u7 Z1996 7),Z3868,Z6374⟩,⟨(R u7 Z723 7),(R Z2612 u98 98),(R (R Z4965 u63 63) u127 127),(R Z6924 u98 98)⟩,⟨(R Z1101 u30 30),(R u126 (R u121 Z2996 121) 126),(R (R Z5221 u63 63) u127 127),(R Z1101 u30 30)⟩,⟨(R Z1498 u125 125),Z3531,(R (R Z5570 u112 112) u124 124),(R Z1498 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13064 ok13064)
