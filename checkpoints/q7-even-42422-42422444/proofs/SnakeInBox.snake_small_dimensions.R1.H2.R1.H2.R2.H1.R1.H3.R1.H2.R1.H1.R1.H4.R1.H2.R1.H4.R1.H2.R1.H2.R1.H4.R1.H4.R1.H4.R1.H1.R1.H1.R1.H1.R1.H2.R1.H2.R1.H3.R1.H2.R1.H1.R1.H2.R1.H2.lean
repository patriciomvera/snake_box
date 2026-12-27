import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s29880 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136348770959412) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 8264979109117012951084) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044949476249731208) (lf 16443179040) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1153058410315284712) (lf 891802892078989348) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 900799099506311300) (lf 1117009263874179083) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318457409680) (lf 954875276826345524) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085556937) (lf 675614716802023432) (lf 123709085556937) (lf 123709085556937)) (node (lf 3178785) (lf 130857454403694) (lf 3178785) (lf 3178785))) (node (node (lf 10403094675) (lf 7084387477402337886232) (lf 10403094675) (lf 10403094675)) (node (lf 855787295844155546) (lf 8486367067296275890234) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332287299617) (lf 127555161128972) (lf 53332287299617) (lf 53332287299617)) (lf 3277145)) (node (node (lf 12617678988) (lf 954863182198259752) (lf 12617678988) (lf 12617678988)) (node (lf 55530505183301) (lf 9150593976835685220424) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108541542600) (lf 936831191771381782) (lf 128108541542600) (lf 128108541542600)) (lf 1008889888475185176))) (node (node (node (lf 1204359) (lf 1116992772206690358) (lf 1204359) (lf 1204359)) (node (lf 837765199746654346) (lf 9150485875051465343020) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436448781) (lf 134705745018918) (lf 5436448781) (lf 5436448781)) (node (lf 210014640521278) (lf 891813892429758502) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 9887797121270329483274) (lf 1117019160485757030) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 169328347856932) (lf 125351439925300) (lf 169328347856932) (lf 169328347856932)) (node (lf 5704818709) (lf 792727002032717832) (lf 5704818709) (lf 5704818709)) (node (lf 3375405) (lf 127556906319946) (lf 3375405) (lf 3375405))) (node (node (lf 1237015) (lf 9150449835259330035736) (lf 1237015) (lf 1237015)) (node (lf 4228341815) (lf 954865382698156090) (lf 4228341815) (lf 4228341815)) (node (lf 15369789603) (lf 828753600833699860) (lf 15369789603) (lf 15369789603)) (lf 3359079)) (node (node (lf 35736342749209) (lf 1008911876090232872) (lf 35736342749209) (lf 35736342749209)) (node (lf 125907571875973) (lf 1026932872340865100) (lf 125907571875973) (lf 125907571875973)) (node (lf 909415) (lf 90165859352608) (lf 909415) (lf 909415)) (lf 125351036780551))) (node (node (node (lf 4630618117) (lf 954868683447631936) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577765) (lf 9150611975841031946284) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 16443179096) (lf 1695823) (lf 1695823)) (node (lf 3211529) (lf 855785095679164458) (lf 3211529) (lf 3211529))) (node (node (lf 1302673) (lf 1026904284635398168) (lf 1302673) (lf 1302673)) (node (lf 105015642841255) (lf 864791191127326774) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769417) (lf 127555697967112) (lf 66526963769417) (lf 66526963769417)) (node (lf 3473723) (lf 127556100227134) (lf 3473723) (lf 3473723))) (node (node (lf 48929945346057) (lf 9150539907251877609496) (lf 48929945346057) (lf 48929945346057)) (node (lf 21475369022) (lf 9150485886046581620800) (lf 21475369022) (lf 21475369022)) (node (lf 130307766132901) (lf 1044949472692011028) (lf 130307766132901) (lf 130307766132901)) (lf 3506545)) (node (node (lf 12013854883) (lf 1026937269984591912) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 9150612004428334268512) (lf 127007083520195) (lf 127007083520195)) (node (lf 679987) (lf 909831583300042784) (lf 679987) (lf 679987)) (lf 1026915279751708679))) (node (node (node (lf 188423) (lf 1117002667811340360) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 1035930175722176564) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 828739306377019400) (lf 14966972619) (lf 14966972619)) (node (lf 3178773) (lf 909831590145245246) (lf 3178773) (lf 3178773))) (node (node (lf 5435957261) (lf 918817891967991832) (lf 5435957261) (lf 5435957261)) (node (lf 1116998273120780440) (lf 954863183674900534) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101321423) (lf 1071984263790706696) (lf 15101321423) (lf 15101321423)) (lf 3227975)) (node (node (lf 1270031589404983306) (lf 94565113888808) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1153027620096901296) (lf 9150611986836148224064) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 131407277777063) (lf 882802294054748182) (lf 131407277777063) (lf 131407277777063)) (lf 3383707)) (node (node (lf 125905692565637) (lf 954857684640104492) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852041) (lf 1103472078054785036) (lf 48933703852041) (lf 48933703852041)) (node (lf 974951) (lf 891809494249029668) (lf 974951) (lf 974951)) (lf 116557292929076)))) (node (node (node (node (lf 155659) (lf 864791188308672523) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 7379562415175108132908) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893214411) (lf 16442392608) (lf 13893214411) (lf 13893214411)) (node (lf 1153058410180968632) (lf 1071984265669754916) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 106507) (lf 1035951066443415563) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 112157300195380) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 101164196823048) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3326241) (lf 936853188446388286) (lf 3326241) (lf 3326241))) (node (node (lf 12013756563) (lf 8264979098121896673304) (lf 12013756563) (lf 12013756563)) (node (lf 12685107373) (lf 7822320309438543102010) (lf 12685107373) (lf 12685107373)) (node (lf 15101313232) (lf 127555697999884) (lf 15101313232) (lf 15101313232)) (lf 3277151)) (node (node (lf 6375612447) (lf 1116992771199516712) (lf 6375612447) (lf 6375612447)) (node (lf 97926681079912863791333380) (lf 9150620998433449492552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630363545429098570) (lf 6272640667264605274138) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 83572212711448))) (node (node (node (lf 1335435) (lf 864793392365174842) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 9150503889449974857772) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 134702926528574) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248821441) (lf 999900283486847014) (lf 17248821441) (lf 17248821441))) (node (node (lf 13758472325) (lf 136348502524010) (lf 13758472325) (lf 13758472325)) (node (lf 1499191) (lf 136347495776308) (lf 1499191) (lf 1499191)) (node (lf 14966907031) (lf 882802293115224072) (lf 14966907031) (lf 14966907031)) (node (lf 3522861) (lf 15570763864) (lf 3522861) (lf 3522861))) (node (node (lf 10256632915856606773254) (lf 8412616101106624823320) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691405487) (lf 1008908578226700346) (lf 106115691405487) (lf 106115691405487)) (node (lf 1876069) (lf 882802293920530452) (lf 1876069) (lf 1876069)) (lf 3539303)) (node (node (lf 53330676293649) (lf 918844280247222312) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377182341) (lf 1117004865827848268) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040902862) (lf 891803990382395424) (lf 16040902862) (lf 16040902862)) (lf 136348502523944))) (node (node (node (lf 9463472261) (lf 1035933476472012864) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 900819985864507444) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 1103490773510832196) (lf 7449747535) (lf 7449747535)) (node (lf 3326217) (lf 127555698245674) (lf 3326217) (lf 3326217))) (node (node (lf 1433739) (lf 774702702281457688) (lf 1433739) (lf 1433739)) (node (lf 7010591510958326464662) (lf 8265042165009354391606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210304249880) (lf 7674728314962298044424) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3408193) (lf 936856480538820676) (lf 3408193) (lf 3408193))) (node (node (lf 48930482233353) (lf 1026904285038542872) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691421881) (lf 918839884214009920) (lf 106115691421881) (lf 106115691421881)) (node (lf 9003074085041039229092) (lf 7305604289999667413014) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3252619)) (node (node (lf 8338730055520019054755) (lf 123152416636968) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503843527) (lf 1035953265735155812) (lf 15503843527) (lf 15503843527)) (node (lf 2007219) (lf 936857579513495584) (lf 2007219) (lf 2007219)) (lf 94567060553772))) (node (node (node (lf 1237127) (lf 112157300195339) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 954868679756480564) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 792714907404632072) (lf 16040845519) (lf 16040845519)) (node (lf 3326229) (lf 107763951403076) (lf 3326229) (lf 3326229))) (node (node (lf 9731940489) (lf 1035911484024455192) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 1008906379203444790) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 8781343810401557757964) (lf 1827023) (lf 1827023)) (lf 3457353)) (node (node (lf 1269907) (lf 105557411659816) (lf 1269907) (lf 1269907)) (node (lf 5570601027) (lf 8265060189303468556360) (lf 5570601027) (lf 5570601027)) (node (lf 131407143297191) (lf 1071953478404653078) (lf 131407143297191) (lf 131407143297191)) (lf 3539327)) (node (node (lf 125355399856260) (lf 94565113954348) (lf 125355399856260) (lf 125355399856260)) (node (lf 128106595147973) (lf 1103472078591655956) (lf 128106595147973) (lf 128106595147973)) (node (lf 2040055) (lf 1071953479344177188) (lf 2040055) (lf 2040055)) (lf 125353386082356)))) (node (node (node (node (lf 548899) (lf 1008906378532012039) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 864785693569187884) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 134702523777060) (lf 1679437) (lf 1679437)) (node (lf 2007277) (lf 882802295128490022) (lf 2007277) (lf 2007277))) (node (node (lf 1155211) (lf 1117015861950873696) (lf 1155211) (lf 1155211)) (node (lf 3557187603) (lf 1035944469373550644) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229322158224) (lf 792723703497785352) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3260711) (lf 936856486981271620) (lf 3260711) (lf 3260711))) (node (node (lf 10268876947) (lf 9150422813661565763608) (lf 10268876947) (lf 10268876947)) (node (lf 1548461) (lf 900822187169611834) (lf 1548461) (lf 1548461)) (node (lf 1859683) (lf 792716007721582612) (lf 1859683) (lf 1859683)) (lf 3490145)) (node (node (lf 4228112407) (lf 954865381221548072) (lf 4228112407) (lf 4228112407)) (node (lf 125907571876035) (lf 8486457149184428113996) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906676941) (lf 7453250302382673575962) (lf 15906676941) (lf 15906676941)) (lf 94567328481320))) (node (node (node (lf 1597603) (lf 1035930175722176523) (lf 1597603) (lf 1597603)) (node (lf 1351104630041640972) (lf 954857686116761644) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323589) (lf 134704134488144) (lf 130306155323589) (lf 130306155323589)) (node (lf 3260675) (lf 891803991590617126) (lf 3260675) (lf 3260675))) (node (node (lf 647185) (lf 83566373699608) (lf 647185) (lf 647185)) (node (lf 11437512780695877238806) (lf 8264979114614571089974) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16510402710) (lf 96766150770696) (lf 16510402710) (lf 16510402710)) (node (lf 3473717) (lf 7305793463174249873470) (lf 3473717) (lf 3473717))) (node (node (lf 12282224791) (lf 7822338305145354944536) (lf 12282224791) (lf 12282224791)) (node (lf 105015911309471) (lf 9150620990736868098106) (lf 105015911309471) (lf 105015911309471)) (node (lf 1603336999258325028) (lf 855785094202769428) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457387)) (node (node (lf 2617548835) (lf 1035937872303685672) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 9150593983432754987092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 24696963152) (lf 11811880992) (lf 24696963152) (lf 24696963152)) (lf 819749693805658123))) (node (node (node (lf 10000375941) (lf 1116998270033264704) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 1026920777309929524) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989319) (lf 134705745281094) (lf 6375989319) (lf 6375989319)) (node (lf 3260685) (lf 104465954111550) (lf 3260685) (lf 3260685))) (node (node (lf 1695879) (lf 7379472332187444281368) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651826838) (lf 9150485880549023481910) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14899822746) (lf 891787498916200456) (lf 14899822746) (lf 14899822746)) (node (lf 3547567) (lf 1044949476047454278) (lf 3547567) (lf 3547567))) (node (node (lf 101715094446217) (lf 94561490010152) (lf 101715094446217) (lf 101715094446217)) (node (lf 141300197744817) (lf 8486457142587358347328) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892455) (lf 882787994900365334) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 24741763391493) (lf 1117018059967332392) (lf 24741763391493) (lf 24741763391493)) (node (lf 48933166964805) (lf 1103463281693196296) (lf 48933166964805) (lf 48933166964805)) (node (lf 135256306630834) (lf 15569977376) (lf 135256306630834) (lf 135256306630834)) (lf 1116987273641295883))) (node (node (node (lf 40134926016521) (lf 1026937272333533268) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040452267) (lf 1116998268757737524) (lf 16040452267) (lf 16040452267)) (node (lf 5436448841) (lf 675614713043927048) (lf 5436448841) (lf 5436448841)) (node (lf 3277079) (lf 999907980739330118) (lf 3277079) (lf 3277079))) (node (node (lf 14026940553) (lf 7084369463003828371480) (lf 14026940553) (lf 14026940553)) (node (lf 1414164371814629402) (lf 9150611981338590085174) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510338129) (lf 7305649320498383061004) (lf 6510338129) (lf 6510338129)) (lf 3244363)) (node (node (lf 10403094669) (lf 123151745187880) (lf 10403094669) (lf 10403094669)) (node (lf 15235326147) (lf 9150503904843137646664) (lf 15235326147) (lf 15235326147)) (node (lf 9076843046387410583718) (lf 101165136805910) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 83572212269080)) (node (node (lf 56628540153895) (lf 7527091331768779194412) (lf 56628540153895) (lf 56628540153895)) (node (lf 128106595147913) (lf 1103472078725873686) (lf 128106595147913) (lf 128106595147913)) (node (lf 2023607) (lf 936849888569327652) (lf 2023607) (lf 2023607)) (lf 126450682724363)))) (node (node (node (node (lf 1204357) (lf 1026920777309929479) (lf 1204357) (lf 1204357)) (node (lf 102815948431523) (lf 8265042159511796252716) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 134701986922534) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986733119) (lf 127555161341990) (lf 7986733119) (lf 7986733119))) (node (node (lf 1155085) (lf 125351439925259) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 1035951066443415604) (lf 12282388627) (lf 12282388627)) (node (lf 5704933445) (lf 828753600028393480) (lf 5704933445) (lf 5704933445)) (node (lf 3457321) (lf 936857586492899398) (lf 3457321) (lf 3457321))) (node (node (lf 14295441557) (lf 8265006119719660945432) (lf 14295441557) (lf 14295441557)) (node (lf 4362592315) (lf 918836585679126586) (lf 4362592315) (lf 4362592315)) (node (lf 6778806307) (lf 81369766297620) (lf 6778806307) (lf 6778806307)) (lf 3424613)) (node (node (lf 14966579355) (lf 102261695397928) (lf 14966579355) (lf 14966579355)) (node (lf 117111747322053) (lf 8486511192379956658252) (lf 117111747322053) (lf 117111747322053)) (node (lf 1957999) (lf 7674737332057157451802) (lf 1957999) (lf 1957999)) (lf 109960491499560))) (node (node (node (lf 1409359877) (lf 1116994971498381370) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577771) (lf 1008900881645305900) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062963875027697860) (lf 134702926594110) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3482023) (lf 101166882308138) (lf 3482023) (lf 3482023))) (node (node (lf 647215) (lf 900803493189976088) (lf 647215) (lf 647215)) (node (lf 105015777091751) (lf 7379562420672666271798) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332377) (lf 882806691161735176) (lf 53332287332377) (lf 53332287332377)) (node (lf 3522871) (lf 891817185730150462) (lf 3522871) (lf 3522871))) (node (node (lf 13745439023113) (lf 8265096191712208519192) (lf 13745439023113) (lf 13745439023113)) (node (lf 864796144299262110) (lf 8265042170506912530496) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 128108474425509) (lf 7674728321559367811092) (lf 128108474425509) (lf 128108474425509)) (lf 3408241)) (node (node (lf 11476967587) (lf 1008918473160097832) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 9150621005030519259220) (lf 56630151028807) (lf 56630151028807)) (node (lf 3014736) (lf 114361557975072) (lf 3014736) (lf 3014736)) (lf 864785690750451723))) (node (node (node (lf 13221666949) (lf 1026930675263766600) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 900822184887795764) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 16443572312) (lf 14027448519) (lf 14027448519)) (node (lf 3244303) (lf 114361558761552) (lf 3244303) (lf 3244303))) (node (node (lf 7600842271574581133446) (lf 9150359763266782461976) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136901614297241) (lf 918834386655871030) (lf 136901614297241) (lf 136901614297241)) (node (lf 696397) (lf 1044949471886704648) (lf 696397) (lf 696397)) (node (lf 3260741) (lf 1044957173300052048) (lf 3260741) (lf 3260741))) (node (node (lf 101165338640520) (lf 900814488306286632) (lf 101165338640520) (lf 101165338640520)) (node (lf 9445602264933595545776) (lf 1008911876761583680) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13208400238163494748198) (lf 738672808166719510) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3187075)) (node (node (lf 55528088969221) (lf 819749693805723692) (lf 55528088969221) (lf 55528088969221)) (node (lf 48933166964745) (lf 1103489669972656136) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023543) (lf 765702102512386084) (lf 2023543) (lf 2023543)) (lf 105557411659787))) (node (node (node (lf 79791760605864921497911300) (lf 116557293109332) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 106114751783085) (lf 1026930672914726964) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553310987325458780586000) (lf 7010438362724686807048) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195163) (lf 127557308907600) (lf 3195163) (lf 3195163))) (node (node (lf 5570207763) (lf 8264961083723387158552) (lf 5570207763) (lf 5570207763)) (node (lf 105015911276699) (lf 7379562422871689527354) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332689952801) (lf 8191120057635816423436) (lf 53332689952801) (lf 53332689952801)) (lf 3244369)) (node (node (lf 10335977612) (lf 136347495333928) (lf 10335977612) (lf 10335977612)) (node (lf 1017924579749298371) (lf 9150539933640156676168) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 136904835915977) (lf 882787996242837526) (lf 136904835915977) (lf 136904835915977)) (lf 864774700399067160)) (node (node (lf 88859811120682653817520134) (lf 819749697295401004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035209) (lf 134705744887830) (lf 128107132035209) (lf 128107132035209)) (node (lf 206716307161176) (lf 7674701308757696561188) (lf 206716307161176) (lf 206716307161176)) (lf 7113965579))))) (node (node (node (node (node (lf 286725) (lf 837769595309211702) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 8412553061706957799468) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 134703328296992) (lf 1663051) (lf 1663051)) (node (lf 9445854497302812360888) (lf 909817290588504100) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 900803497552822404) (lf 1117009265149542484) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 864788446912544912) (lf 1008918473160097844) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724066449) (lf 792718205939564552) (lf 114912724066449) (lf 114912724066449)) (node (lf 3211553) (lf 882809992917844030) (lf 3211553) (lf 3211553))) (node (node (lf 12013707411) (lf 7379535382582227583000) (lf 12013707411) (lf 12013707411)) (node (lf 846779546229620890) (lf 864793390150582330) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12986944728738332016672) (lf 855785093665898508) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3342681)) (node (node (lf 2214846491) (lf 1008906378532012072) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 1026930673317609544) (lf 55531042054213) (lf 55531042054213)) (node (lf 136355080093896) (lf 8781587010278994346006) (lf 136355080093896) (lf 136355080093896)) (lf 1008889888743620632))) (node (node (node (lf 1335431) (lf 1116992771199516683) (lf 1335431) (lf 1335431)) (node (lf 837764100167843978) (lf 7822338316140471222316) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12248998395249496195084) (lf 1103512761730449446) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 210014103650366) (lf 909828290939273254) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 11611021453) (lf 1117019159478976523) (lf 11611021453) (lf 11611021453)) (node (lf 169328347856916) (lf 1117018059967332404) (lf 169328347856916) (lf 169328347856916)) (node (lf 16376307908) (lf 765686709349597192) (lf 16376307908) (lf 16376307908)) (node (lf 3391789) (lf 114361558040656) (lf 3391789) (lf 3391789))) (node (node (lf 84022336846697872777953286) (lf 7527172385566955733016) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228341807) (lf 9150539925943575281722) (lf 4228341807) (lf 4228341807)) (node (lf 15504007363) (lf 7674593213570546450452) (lf 15504007363) (lf 15504007363)) (lf 3408231)) (node (node (lf 53328528793625) (lf 1026926274868150312) (lf 53328528793625) (lf 53328528793625)) (node (lf 125908377247941) (lf 9150611993433217990732) (lf 125908377247941) (lf 125908377247941)) (node (lf 909391) (lf 127554354970656) (lf 909391) (lf 909391)) (lf 125353654517800))) (node (node (node (lf 2483200005) (lf 1008911876090232843) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511117) (lf 1035922479409578028) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465227) (lf 16443572408) (lf 5436465227) (lf 5436465227)) (node (lf 3227913) (lf 909828291207708714) (lf 3227913) (lf 3227913))) (node (node (lf 1433745) (lf 1035911484024356888) (lf 1433745) (lf 1433745)) (node (lf 105015642841239) (lf 9150449851752004452406) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287234073) (lf 855758701897170952) (lf 53332287234073) (lf 53332287234073)) (node (lf 3522875) (lf 7674737355146901635140) (lf 3522875) (lf 3522875))) (node (node (lf 18143619751945) (lf 8412724187497681911832) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926223028256) (lf 7822338327135587500096) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108474179749) (lf 999880487445659668) (lf 128108474179749) (lf 128108474179749)) (lf 3539313)) (node (node (lf 15235080355) (lf 116555346772008) (lf 15235080355) (lf 15235080355)) (node (lf 13893181639) (lf 1035951066711900256) (lf 13893181639) (lf 13893181639)) (node (lf 1666396739890462770) (lf 104459510726688) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1026915279751708683))) (node (node (node (lf 319495) (lf 1117002668079775816) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 102261695397940) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 630578720528236552) (lf 16040714443) (lf 16040714443)) (node (lf 3195157) (lf 104465416519742) (lf 3195157) (lf 3195157))) (node (node (lf 2214731785) (lf 954846689523826712) (lf 2214731785) (lf 2214731785)) (node (lf 136351858475160) (lf 9150539923744552026166) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101321375) (lf 7305586270103599759372) (lf 15101321375) (lf 15101321375)) (lf 3260743)) (node (node (lf 12550660251) (lf 1116987273641295912) (lf 12550660251) (lf 12550660251)) (node (lf 1597507) (lf 9150620994035402981440) (lf 1597507) (lf 1597507)) (node (lf 135805324288199) (lf 891809493309505558) (lf 135805324288199) (lf 135805324288199)) (lf 3408255)) (node (node (lf 94569074278532) (lf 1008900880973856812) (lf 94569074278532) (lf 94569074278532)) (node (lf 12101460473106039095364) (lf 134701986709516) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 974903) (lf 936845490522816548) (lf 974903) (lf 974903)) (lf 123154362794036)))) (node (node (node (node (lf 286731) (lf 900819990360948790) (lf 286731) (lf 286731)) (node (lf 162730472685604) (lf 7822284272944942678060) (lf 162730472685604) (lf 162730472685604)) (node (lf 13758980291) (lf 134705073340448) (lf 13758980291) (lf 13758980291)) (node (lf 2105589) (lf 828755801064947750) (lf 2105589) (lf 2105589))) (node (node (lf 221195) (lf 123154362876000) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 1117004865827602484) (lf 3691421747) (lf 3691421747)) (node (lf 8265082710607389065360) (lf 855758700152094728) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3162407) (lf 104465953390654) (lf 3162407) (lf 3162407))) (node (node (lf 1220629) (lf 8412553050711841521688) (lf 1220629) (lf 1220629)) (node (lf 1548475) (lf 8265042167208377647162) (lf 1548475) (lf 1548475)) (node (lf 17181712606) (lf 7453340366678639755276) (lf 17181712606) (lf 17181712606)) (lf 3318163)) (node (node (lf 2080595991) (lf 864793387331960872) (lf 2080595991) (lf 2080595991)) (node (lf 97926681115941660810297348) (lf 1117002666804592712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1630363545429098538) (lf 828753601236353050) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1116976279532273688))) (node (node (node (lf 1597579) (lf 954865384644313146) (lf 1597579) (lf 1597579)) (node (lf 1351104630041640972) (lf 8265096202707324796972) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130305886871749) (lf 134703329181764) (lf 130305886871749) (lf 130305886871749)) (node (lf 141303889002688) (lf 127555698212902) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 112711552835717) (lf 136347495776267) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638307581975) (lf 7379535399074901999670) (lf 34638307581975) (lf 34638307581975)) (node (lf 16510599366) (lf 891809492369981448) (lf 16510599366) (lf 16510599366)) (node (lf 3375413) (lf 130854232637528) (lf 3375413) (lf 3375413))) (node (node (lf 10671562903) (lf 8486403077401597247512) (lf 10671562903) (lf 10671562903)) (node (lf 106115691405471) (lf 9150593969139103825978) (lf 106115691405471) (lf 106115691405471)) (node (lf 195719848542276) (lf 891809493175287828) (lf 195719848542276) (lf 195719848542276)) (lf 3359083)) (node (node (lf 10625612834976808763408) (lf 954873077803057192) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8412670172896167502018) (lf 8412724220483030745172) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040902830) (lf 999892582073188384) (lf 16040902830) (lf 16040902830)) (lf 136347495235595))) (node (node (node (lf 10000343173) (lf 105560230330379) (lf 10000343173) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 918834384642424884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214727) (lf 134703328460868) (lf 5302214727) (lf 5302214727)) (node (lf 3178765) (lf 7453340383171314171946) (lf 3178765) (lf 3178765))) (node (node (lf 1695883) (lf 6715389545532692463640) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651925158) (lf 8412616117599299239990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14966939803) (lf 882780299661443080) (lf 14966939803) (lf 14966939803)) (node (lf 3440961) (lf 1044949475913236548) (lf 3440961) (lf 3440961))) (node (node (lf 84122774184073) (lf 9150611964845915668504) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691421873) (lf 9150503900445091135552) (lf 106115691421873) (lf 106115691421873)) (node (lf 9003056068993060733092) (lf 738672804677025814) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3375481)) (node (node (lf 1351717) (lf 1117015860944044072) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 9150621013826612281444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023651) (lf 108857557303328) (lf 2023651) (lf 2023651)) (lf 94565113888779))) (node (node (node (lf 1368199) (lf 1117004866834595916) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 1008911876090232884) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 7305577260705321746440) (lf 1712209) (lf 1712209)) (node (lf 3162391) (lf 1071964475265761348) (lf 3162391) (lf 3162391))) (node (node (lf 11879456909) (lf 83569997676568) (lf 11879456909) (lf 11879456909)) (node (lf 34638576115755) (lf 9150593966940080570422) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826975) (lf 765688905285763084) (lf 1826975) (lf 1826975)) (lf 3490121)) (node (node (lf 1532059) (lf 109955995041832) (lf 1532059) (lf 1532059)) (node (lf 5033746499) (lf 8412634141893413404744) (lf 5033746499) (lf 5033746499)) (node (lf 135805189808295) (lf 855785094336987158) (lf 135805189808295) (lf 135805189808295)) (lf 83571943604235)) (node (node (lf 1026915284114751620) (lf 1116987273641361452) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514274869385) (lf 134701986775060) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712130743) (lf 855785095276511268) (lf 16712130743) (lf 16712130743)) (lf 125351036878859)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008906381149601846) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 9150449846254446313516) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 1103496268921569316) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007229) (lf 891809494383247398) (lf 2007229) (lf 2007229))) (node (node (lf 1269899) (lf 1117015860944044043) (lf 1269899) (lf 1269899)) (node (lf 3959873587) (lf 116555346772020) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229187940496) (lf 738665111585325064) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3309863) (lf 107764488273988) (lf 3309863) (lf 3309863))) (node (node (lf 117108257235091) (lf 7379562404179991855128) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564735) (lf 9150485882748046737466) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 7010438369321756573716) (lf 6913040483) (lf 6913040483)) (lf 3514795)) (node (node (lf 6375596055) (lf 1008908577555300392) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 954875278302806092) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676909) (lf 101166882177050) (lf 15906676909) (lf 15906676909)) (lf 9328558120))) (node (node (node (lf 7158066364012550996100) (lf 102261695397899) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 164929764360204) (lf 9150539918246993887276) (lf 164929764360204) (lf 164929764360204)) (node (lf 114912724033677) (lf 16443113560) (lf 114912724033677) (lf 114912724033677)) (node (lf 3318163) (lf 936839987864404006) (lf 3318163) (lf 3318163))) (node (node (lf 253963) (lf 819738698689347608) (lf 253963) (lf 253963)) (node (lf 105015777091763) (lf 8412553067204515938358) (lf 105015777091763) (lf 105015777091763)) (node (lf 135254830006422) (lf 127555161096200) (lf 135254830006422) (lf 135254830006422)) (node (lf 3522869) (lf 7674728344649111994430) (lf 3522869) (lf 3522869))) (node (node (lf 6715326495144419672198) (lf 8265060162915189489688) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7084410014100092207262) (lf 1116994970223198266) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 195719848296484) (lf 127555698065428) (lf 195719848296484) (lf 195719848296484)) (lf 3539307)) (node (node (lf 2885984291) (lf 109958276907048) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 1026937270387376212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 3014766) (lf 15570698272) (lf 3014766) (lf 3014766)) (lf 837764097751072812))) (node (node (node (lf 11074117765) (lf 918844284206678088) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 100062672109620) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731143) (lf 1103503968455868496) (lf 7449731143) (lf 7449731143)) (node (lf 3326221) (lf 107764488994884) (lf 3326221) (lf 3326221))) (node (node (lf 1433759) (lf 7822194189957278826520) (lf 1433759) (lf 1433759)) (node (lf 9076653868811560468630) (lf 7822338321638029361206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1654938) (lf 1044943974328483848) (lf 1654938) (lf 1654938)) (node (lf 3178821) (lf 127556637098054) (lf 3178821) (lf 3178821))) (node (node (lf 828746454143238280) (lf 819749693805658152) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115557171377) (lf 954868681233039424) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029808136231) (lf 891795194289324054) (lf 61029808136231) (lf 61029808136231)) (lf 3473785)) (node (node (lf 55528357437477) (lf 126450951569448) (lf 55528357437477) (lf 55528357437477)) (node (lf 40136939708425) (lf 134699301470216) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040053) (lf 127558247759904) (lf 2040053) (lf 2040053)) (lf 1116987274916986924))) (node (node (node (lf 40134926082057) (lf 1026937272601968724) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819226791) (lf 918844280247222324) (lf 12819226791) (lf 12819226791)) (node (lf 6510223437) (lf 6051207670890045292552) (lf 6510223437) (lf 6510223437)) (node (lf 3293463) (lf 127556637818950) (lf 3293463) (lf 3293463))) (node (node (lf 14027202705) (lf 7379517368183718068248) (lf 14027202705) (lf 14027202705)) (node (lf 1414164371814563866) (lf 1035927976967716918) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510338081) (lf 828753600296828940) (lf 6510338081) (lf 6510338081)) (lf 3342667)) (node (node (lf 12684845205) (lf 125351036878888) (lf 12684845205) (lf 12684845205)) (node (lf 13624729795) (lf 8265096218100487585864) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 127555698081814) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 819738704125280280)) (node (node (lf 30239724199971) (lf 7822239236948668891180) (lf 30239724199971) (lf 30239724199971)) (node (lf 128107132035269) (lf 134701986791446) (lf 128107132035269) (lf 128107132035269)) (node (lf 2039929) (lf 127555698196516) (lf 2039929) (lf 2039929)) (lf 126453166161972)))) (node (node (node (node (lf 1335429) (lf 1026920779659116598) (lf 1335429) (lf 1335429)) (node (lf 102816082649251) (lf 8412616112101741101100) (lf 102816082649251) (lf 102816082649251)) (node (lf 5167996941) (lf 134702523793446) (lf 5167996941) (lf 5167996941)) (node (lf 7449862207) (lf 1071953479478394918) (lf 7449862207) (lf 7449862207))) (node (node (lf 9887652990688889487364) (lf 1117018059967332363) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550824099) (lf 123152416636980) (lf 12550824099) (lf 12550824099)) (node (lf 5973385285) (lf 7305658325498614562824) (lf 5973385285) (lf 5973385285)) (node (lf 3522857) (lf 108863999901766) (lf 3522857) (lf 3522857))) (node (node (lf 117108257235077) (lf 8412580072309605793816) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362592311) (lf 9150503897146556252218) (lf 4362592311) (lf 4362592311)) (node (lf 7181492323) (lf 792723704303091732) (lf 7181492323) (lf 7181492323)) (lf 3457381)) (node (node (lf 12819095703) (lf 1116994970222805032) (lf 12819095703) (lf 12819095703)) (node (lf 125907840344261) (lf 1008918473831350348) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449960551) (lf 8781559990880253329434) (lf 7449960551) (lf 7449960551)) (lf 112159246352424))) (node (node (node (lf 2483101701) (lf 900825487919087680) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 9150593961442522431532) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027697804) (lf 134703329247300) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3547567) (lf 855780697632653354) (lf 3547567) (lf 3547567))) (node (node (lf 81605370723245044590002182) (lf 918817891967893528) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091735) (lf 7822284278442500816950) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 891813890416492552) (lf 66526426865737) (lf 66526426865737)) (node (lf 3359035) (lf 1044943977952362558) (lf 3359035) (lf 3359035))) (node (node (lf 48929945346069) (lf 8412670144302153367576) (lf 48929945346069) (lf 48929945346069)) (node (lf 864796144030826654) (lf 8412616123096857378880) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 130307497681093) (lf 7674737328758622568468) (lf 130307497681093) (lf 130307497681093)) (lf 3441009)) (node (node (lf 12013838499) (lf 1026932871938015272) (lf 12013838499) (lf 12013838499)) (node (lf 12027628456416746422278) (lf 1117009263874359380) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 974947) (lf 12348751904) (lf 974947) (lf 974947)) (lf 900814488306286599))) (node (node (node (lf 13221798021) (lf 1026930675532202056) (lf 13221798021) (lf 13221798021)) (node (lf 4228243499) (lf 954865381221548084) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 134705745477726) (lf 14966989007) (lf 14966989007)) (node (lf 3260687) (lf 12349472856) (lf 3260687) (lf 3260687))) (node (node (lf 1187857) (lf 819738698689445912) (lf 1187857) (lf 1187857)) (node (lf 136902151184537) (lf 8265096208204882935862) (lf 136902151184537) (lf 136902151184537)) (node (lf 1826911) (lf 8781587002582412951560) (lf 1826911) (lf 1826911)) (node (lf 3342661) (lf 127558247759960) (lf 3342661) (lf 3342661))) (node (node (lf 101165338624136) (lf 954857684640038952) (lf 101165338624136) (lf 101165338624136)) (node (lf 1153027620231151800) (lf 9150593972437638709312) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13208400242012120989734) (lf 792724803948953622) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3219847)) (node (node (lf 29140078338053) (lf 864785690750517292) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933703852101) (lf 1103490769484300296) (lf 48933703852101) (lf 48933703852101)) (node (lf 991351) (lf 101166882258980) (lf 991351) (lf 991351)) (lf 105562444922932))) (node (node (node (lf 79791760605869320014209030) (lf 116555346771979) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 106114751766673) (lf 1035937872303685684) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912858317001) (lf 7231799291609604079624) (lf 114912858317001) (lf 114912858317001)) (node (lf 3244315) (lf 122057602613336) (lf 3244315) (lf 3244315))) (node (node (lf 1812127763) (lf 8412535036313332006936) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 7822284280641524072506) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288977) (lf 101166882062348) (lf 6510288977) (lf 6510288977)) (lf 3342673)) (node (node (lf 12617728148) (lf 837769590141796392) (lf 12617728148) (lf 12617728148)) (node (lf 1613893) (lf 8412724213885960978504) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 7674737329858134196246) (lf 136904835899593) (lf 136904835899593)) (lf 864774695634010123)) (node (node (lf 88859811120685952352403462) (lf 9150404810258172526636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 936859236700815496) (lf 134701180551200) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 25233924184) (lf 855774095059959844) (lf 25233924184) (lf 25233924184)) (lf 9329000500))))) (node (node (node (node (node (lf 548869) (lf 837769590141796363) (lf 548869) (lf 548869)) (node (lf 1035927981531652230) (lf 837764095804915756) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12175202411205714526218) (lf 134703462531104) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1153058410315284664) (lf 936838888352776228) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 900803498022609030) (lf 1026943869403299936) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 105564995960976) (lf 1026932871938015284) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085556881) (lf 738665108095631368) (lf 123709085556881) (lf 123709085556881)) (node (lf 3244321) (lf 891817192172601406) (lf 3244321) (lf 3244321))) (node (node (lf 10403111059) (lf 7527109335172172431384) (lf 10403111059) (lf 10403111059)) (node (lf 855786745484361882) (lf 9150449853951027707962) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 141302345490641) (lf 891813890684928012) (lf 141302345490641) (lf 141302345490641)) (lf 3211615)) (node (node (lf 2214846487) (lf 1026920777309929512) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 9150611991234194735176) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355080077512) (lf 765696601867157530) (lf 136355080077512) (lf 136355080077512)) (lf 1035911486239457304))) (node (node (node (lf 1597575) (lf 1116992772475125814) (lf 1597575) (lf 1597575)) (node (lf 837765199679471754) (lf 8265060173910305767468) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724082885) (lf 134701986955306) (lf 114912724082885) (lf 114912724082885)) (node (lf 17249018081) (lf 936849888703545382) (lf 17249018081) (lf 17249018081))) (node (node (lf 13758505101) (lf 1117019160754192486) (lf 13758505101) (lf 13758505101)) (node (lf 1387137825643986964) (lf 126450951569460) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16376307860) (lf 101166882029576) (lf 16376307860) (lf 16376307860)) (node (lf 3440941) (lf 127557308973136) (lf 3440941) (lf 3440941))) (node (node (lf 10256524826167014998022) (lf 7822320290746845429784) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4228341791) (lf 8412724206189379584058) (lf 4228341791) (lf 4228341791)) (node (lf 15504007331) (lf 8191120062033862934548) (lf 15504007331) (lf 15504007331)) (lf 3424615)) (node (node (lf 35736342700049) (lf 105560230330408) (lf 35736342700049) (lf 35736342700049)) (node (lf 117111747289221) (lf 1035940071595622476) (lf 117111747289221) (lf 117111747289221)) (node (lf 909359) (lf 96768163627040) (lf 909359) (lf 909359)) (lf 126450682626059))) (node (node (node (lf 4630683653) (lf 1008911878976176192) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577741) (lf 9150620983040286703660) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 134702925807678) (lf 5436465223) (lf 5436465223)) (node (lf 3260681) (lf 101166478983210) (lf 3260681) (lf 3260681))) (node (node (lf 1695889) (lf 83569997578264) (lf 1695889) (lf 1695889)) (node (lf 100617327796375) (lf 7527172402059630149686) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769369) (lf 8781505937789120135176) (lf 66526963769369) (lf 66526963769369)) (node (lf 3350935) (lf 891820484265033796) (lf 3350935) (lf 3350935))) (node (node (lf 48930482233365) (lf 8486511163792654336024) (lf 48930482233365) (lf 48930482233365)) (node (lf 175926223028256) (lf 8265060184905422045248) (lf 175926223028256) (lf 175926223028256)) (node (lf 130307497435301) (lf 127553281654804) (lf 130307497435301) (lf 130307497435301)) (lf 3359091)) (node (node (lf 12013887651) (lf 1117009263874179112) (lf 12013887651) (lf 12013887651)) (node (lf 15503794375) (lf 9150621011627589025888) (lf 15503794375) (lf 15503794375)) (node (lf 2023669) (lf 891820483057057824) (lf 2023669) (lf 2023669)) (lf 1026915282369413164))) (node (node (node (lf 581639) (lf 1035940073541779532) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 1116994970222805044) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 5534689829625983565832) (lf 14966972615) (lf 14966972615)) (node (lf 3227925) (lf 127556100948030) (lf 3227925) (lf 3227925))) (node (node (lf 5435957257) (lf 1008889885857579032) (lf 5435957257) (lf 5435957257)) (node (lf 1116998273120780440) (lf 8412724203990356328502) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101321423) (lf 6272586616372495335436) (lf 15101321423) (lf 15101321423)) (lf 3293511)) (node (node (lf 1302683) (lf 100059182432296) (lf 1302683) (lf 1302683)) (node (lf 4765294659) (lf 1116998268758081600) (lf 4765294659) (lf 4765294659)) (node (lf 128108608413863) (lf 96767090294806) (lf 128108608413863) (lf 128108608413863)) (lf 3441023)) (node (node (lf 125355869642914) (lf 1026915279751774252) (lf 125355869642914) (lf 125355869642914)) (node (lf 12101460473106039078920) (lf 134702523580428) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7986798647) (lf 96768029818916) (lf 7986798647) (lf 7986798647)) (lf 123154631229492)))) (node (node (node (node (lf 286739) (lf 954863185621057590) (lf 286739) (lf 286739)) (node (lf 162730472685576) (lf 8265006130714777223212) (lf 162730472685576) (lf 162730472685576)) (node (lf 13893198019) (lf 16443572256) (lf 13893198019) (lf 13893198019)) (node (lf 2105581) (lf 101166882275366) (lf 2105581) (lf 2105581))) (node (node (lf 352267) (lf 123152416636939) (lf 352267) (lf 352267)) (node (lf 3959857203) (lf 1008922871206674484) (lf 3959857203) (lf 3959857203)) (node (lf 941365585509941392) (lf 882780298318970888) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3211559) (lf 127556101013566) (lf 3211559) (lf 3211559))) (node (node (lf 46732801155093) (lf 8486340027006813945880) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953559213) (lf 8412616119798322495546) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668560) (lf 7674737324360576057356) (lf 140752589668560) (lf 140752589668560)) (lf 3342687)) (node (node (lf 4228112411) (lf 900822184887795752) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342723) (lf 8265096220299510841420) (lf 112713432342723) (lf 112713432342723)) (node (lf 1630363545428901930) (lf 828755800259641370) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1116976278524854283))) (node (node (node (lf 1335443) (lf 1008908580441292858) (lf 1335443) (lf 1335443)) (node (lf 164929764409380) (lf 8412670155297269645356) (lf 164929764409380) (lf 164929764409380)) (node (lf 112713566560397) (lf 134703463399494) (lf 112713566560397) (lf 112713566560397)) (node (lf 3195139) (lf 1071957877524906022) (lf 3195139) (lf 3195139))) (node (node (lf 13758734477) (lf 136348770959466) (lf 13758734477) (lf 13758734477)) (node (lf 11437512784544503578662) (lf 7527109351664846848054) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14899789974) (lf 909823890879496200) (lf 14899789974) (lf 14899789974)) (node (lf 3391797) (lf 127558248497246) (lf 3391797) (lf 3391797))) (node (node (lf 12282175639) (lf 900803495471939608) (lf 12282175639) (lf 12282175639)) (node (lf 106115691372703) (lf 1026922976736215098) (lf 106115691372703) (lf 106115691372703)) (node (lf 195719848542244) (lf 936845489449074708) (lf 195719848542244) (lf 195719848542244)) (lf 3391851)) (node (node (lf 10625756950164884619280) (lf 1008916274136809512) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 7822338331541218279556) (lf 8486511196778003169364) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040706222) (lf 104465416306720) (lf 16040706222) (lf 16040706222)) (lf 94561490010123))) (node (node (node (lf 11074084997) (lf 1116998269764829248) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 954863182198259764) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989323) (lf 134705745264708) (lf 6375989323) (lf 6375989323)) (node (lf 3195149) (lf 8191210146121038413866) (lf 3195149) (lf 3195149))) (node (node (lf 1302663) (lf 6862963498122637312024) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651925142) (lf 8486403093894271664182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1818826) (lf 1044942874816839688) (lf 1818826) (lf 1818826)) (node (lf 3473729) (lf 127556502880324) (lf 3473729) (lf 3473729))) (node (node (lf 101715094462613) (lf 9150620972045170425880) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115691389105) (lf 8265096213702441074752) (lf 106115691389105) (lf 106115691389105)) (node (lf 9003074083391570215076) (lf 101165136347158) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408249)) (node (node (lf 55528894275619) (lf 1035953265466703912) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646665) (lf 1117018059967381604) (lf 1646665) (lf 1646665)) (node (lf 2023603) (lf 127556636950560) (lf 2023603) (lf 2023603)) (lf 1116987273641295879))) (node (node (node (lf 1630343) (lf 1117004865827602443) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 1026926274868150324) (lf 11745452199) (lf 11745452199)) (node (lf 5436465225) (lf 666607517547266056) (lf 5436465225) (lf 5436465225)) (node (lf 3211543) (lf 936857585956028486) (lf 3211543) (lf 3211543))) (node (node (lf 14026940557) (lf 1116976278525083672) (lf 14026940557) (lf 14026940557)) (node (lf 34638576050203) (lf 8486529194683838267446) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 891789696731185164) (lf 1843297) (lf 1843297)) (lf 3162443)) (node (node (lf 12550660251) (lf 112155286732840) (lf 12550660251) (lf 12550660251)) (node (lf 13356277955) (lf 8486421118188385828936) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 891813891356016662) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 83572212170776)) (node (node (lf 125355869642884) (lf 6863008545114027376684) (lf 125355869642884) (lf 125355869642884)) (node (lf 128107132035271) (lf 134702523645972) (lf 128107132035271) (lf 128107132035271)) (node (lf 2023655) (lf 882806693040783396) (lf 2023655) (lf 2023655)) (lf 125353654517812)))) (node (node (node (node (lf 1106053) (lf 1008906378532012043) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 7527172396562072010796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436448843) (lf 134701180977188) (lf 5436448843) (lf 5436448843)) (node (lf 1941693) (lf 936845490657034278) (lf 1941693) (lf 1941693))) (node (node (lf 1400971) (lf 1117015862219309152) (lf 1400971) (lf 1400971)) (node (lf 12550856883) (lf 1117009263874179124) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 1044925282630533128) (lf 1744981) (lf 1744981)) (node (lf 3408169) (lf 127556503666756) (lf 3408169) (lf 3408169))) (node (node (lf 14295408787) (lf 7527136356769936703512) (lf 14295408787) (lf 14295408787)) (node (lf 35738356244535) (lf 7822338323837052616762) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 675621313871790100) (lf 7181475939) (lf 7181475939)) (lf 3375461)) (node (node (lf 10671579287) (lf 1026922976333217832) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311491) (lf 9150539935839179931724) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906480301) (lf 909828290133966874) (lf 15906480301) (lf 15906480301)) (lf 102258474024971))) (node (node (node (lf 1089541) (lf 1116994971229945914) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 8412724198492798189612) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 16443572400) (lf 130306155323533) (lf 130306155323533)) (node (lf 3350935) (lf 8781587019075087368230) (lf 3350935) (lf 3350935))) (node (node (lf 385035) (lf 837753097467265048) (lf 385035) (lf 385035)) (node (lf 101717107957927) (lf 837769593363054646) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 1071953477465128968) (lf 53332287332425) (lf 53332287332425)) (node (lf 3359031) (lf 882809986475393086) (lf 3359031) (lf 3359031))) (node (node (lf 1253401) (lf 8412634115505134338072) (lf 1253401) (lf 1253401)) (node (lf 864796144299327662) (lf 7527172407557188288576) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 130307766132963) (lf 855765298966937620) (lf 130307766132963) (lf 130307766132963)) (lf 3285391)) (node (node (lf 2886000675) (lf 1117002666804314152) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167501956) (lf 9150611997831264501844) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 24696963152) (lf 104465953177632) (lf 24696963152) (lf 24696963152)) (lf 837764092583575563))) (node (node (node (lf 13221601413) (lf 954873077803057159) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 1116992771199516724) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 134705745363024) (lf 7449862223) (lf 7449862223)) (node (lf 3162383) (lf 108864000622662) (lf 3162383) (lf 3162383))) (node (node (lf 1695903) (lf 8264916047727113371672) (lf 1695903) (lf 1695903)) (node (lf 106115288719513) (lf 8265060179407863906358) (lf 106115288719513) (lf 106115288719513)) (node (lf 794709) (lf 909801897425715208) (lf 794709) (lf 794709)) (node (lf 3195205) (lf 999913472794493008) (lf 3195205) (lf 3195205))) (node (node (lf 84122707067016) (lf 837764092583575592) (lf 84122707067016) (lf 84122707067016)) (node (lf 141300197695665) (lf 9150539929242110165056) (lf 141300197695665) (lf 141300197695665)) (node (lf 13208400242012121219142) (lf 82469277925398) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506553)) (node (node (lf 29139809902597) (lf 1117019159478976552) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933703852103) (lf 134701986676744) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007269) (lf 792724804888477732) (lf 2007269) (lf 2007269)) (lf 102258474123275))) (node (node (node (lf 79790579942186610048679940) (lf 1035944471588290644) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040452263) (lf 954873077803057204) (lf 16040452263) (lf 16040452263)) (node (lf 6510223433) (lf 792716006916276232) (lf 6510223433) (lf 6510223433)) (node (lf 3326231) (lf 1071965574777389126) (lf 3326231) (lf 3326231))) (node (node (lf 1543675923) (lf 7527091320773662916632) (lf 1543675923) (lf 1543675923)) (node (lf 1414162721943142426) (lf 9150620988537844842550) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690018385) (lf 7305658327697637818380) (lf 53332690018385) (lf 53332690018385)) (lf 3375437)) (node (node (lf 12684845197) (lf 126450682724392) (lf 12684845197) (lf 12684845197)) (node (lf 15235342531) (lf 8412670170690432434248) (lf 15235342531) (lf 15235342531)) (node (lf 136904835916005) (lf 7305766419586253045782) (lf 136904835916005) (lf 136904835916005)) (lf 837753097467133963)) (node (node (lf 88858040197222780681601030) (lf 8264961094718503436332) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455598217) (lf 134702523662358) (lf 114912455598217) (lf 114912455598217)) (node (lf 206716307161176) (lf 7231979450987862016036) (lf 206716307161176) (lf 206716307161176)) (lf 7113965575)))) (node (node (node (node (lf 1597573) (lf 100062672109575) (lf 1597573) (lf 1597573)) (node (lf 6862972516324592599178) (lf 8486403088396713525292) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436448837) (lf 1103486373450989606) (lf 5436448837) (lf 5436448837)) (node (lf 210014640652382) (lf 855785095410728998) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 9887797105876965343236) (lf 1117018061242564708) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550824083) (lf 1117015860944044084) (lf 12550824083) (lf 12550824083)) (node (lf 5973385237) (lf 7674593206973476683784) (lf 5973385237) (lf 5973385237)) (node (lf 3162411) (lf 127556637884486) (lf 3162411) (lf 3162411))) (node (node (lf 14295408773) (lf 8486367048604578218008) (lf 14295408773) (lf 14295408773)) (node (lf 4362592303) (lf 8265096210403906191418) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 7674584206371291693076) (lf 15504023779) (lf 15504023779)) (lf 3506533)) (node (node (lf 14966579351) (lf 900825483422728232) (lf 14966579351) (lf 14966579351)) (node (lf 125908377215173) (lf 9150593979034708475980) (lf 125908377215173) (lf 125908377215173)) (node (lf 909419) (lf 96768029392928) (lf 909419) (lf 909419)) (lf 116557292929064))) (node (node (node (lf 4630585349) (lf 954868683179196480) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511141) (lf 8486529189186280128556) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062962225558880396) (lf 134703463465030) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3383707) (lf 909823893161197610) (lf 3383707) (lf 3383707))) (node (node (lf 1187979) (lf 954846689523728408) (lf 1187979) (lf 1187979)) (node (lf 135802505339063) (lf 8265006136212335362102) (lf 135802505339063) (lf 135802505339063)) (node (lf 48933972287513) (lf 936849886690279432) (lf 48933972287513) (lf 48933972287513)) (node (lf 3391803) (lf 936853182003937342) (lf 3391803) (lf 3391803))) (node (node (lf 18143619768329) (lf 8486457120597125791768) (lf 18143619768329) (lf 18143619768329)) (node (lf 860289795624386718) (lf 8486403099391829803072) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 125909316706469) (lf 891794095985967124) (lf 125909316706469) (lf 125909316706469)) (lf 3457393)) (node (node (lf 15235063971) (lf 112157300195368) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 8486529217773582450784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974899) (lf 15570763808) (lf 974899) (lf 974899)) (lf 1008900883591462956))) (node (node (node (lf 1105927) (lf 1035937874518523976) (lf 1105927) (lf 1105927)) (node (lf 7449468971) (lf 1008908577555300404) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 134706148212846) (lf 16040730831) (lf 16040730831)) (node (lf 3293455) (lf 15570763952) (lf 3293455) (lf 3293455))) (node (node (lf 1140957193) (lf 837753097467363352) (lf 1140957193) (lf 1140957193)) (node (lf 105565532897432) (lf 8412670160794827784246) (lf 105565532897432) (lf 105565532897432)) (node (lf 1576312652513787934) (lf 127552476348424) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3162439)) (node (node (lf 1269787) (lf 1008900880973791272) (lf 1269787) (lf 1269787)) (node (lf 1153027620231151792) (lf 8486529200181396406336) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 128108608643271) (lf 828753600967917590) (lf 128108608643271) (lf 128108608643271)) (lf 3416479)) (node (node (lf 55528894341157) (lf 900814488306352172) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 134699301928968) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121147495) (lf 855780697230000164) (lf 8121147495) (lf 8121147495)) (lf 109960223064116))) (node (node (node (lf 684626317392527492) (lf 116557561544788) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 864788446912544912) (lf 109958276907060) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085573325) (lf 7305586267904576503816) (lf 123709085573325) (lf 123709085573325)) (node (lf 3277083) (lf 15570698328) (lf 3277083) (lf 3277083))) (node (node (lf 3422773267) (lf 819738702179123224) (lf 3422773267) (lf 3422773267)) (node (lf 855787295844221098) (lf 8265006138411358617658) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510288929) (lf 855780695619387404) (lf 6510288929) (lf 6510288929)) (lf 3178841)) (node (node (lf 12617728140) (lf 864791188308672552) (lf 12617728140) (lf 12617728140)) (node (lf 42336097181763) (lf 8486511190180933402696) (lf 42336097181763) (lf 42336097181763)) (node (lf 1117020816129425608) (lf 891795195497594902) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 900803497686532120)) (node (node (lf 127005875298467) (lf 7379535393577343860780) (lf 127005875298467) (lf 127005875298467)) (node (lf 1044945627757707400) (lf 134701314785312) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 141303956300009) (lf 1044939578160955428) (lf 141303956300009) (lf 141303956300009)) (lf 136348502523956))))) (node (node (node (node (node (lf 155655) (lf 837769595577647158) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 9150422824656682041388) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 134704133701664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1121531563521933496) (lf 1071946878650351652) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1138699) (lf 1026943869671735392) (lf 1138699) (lf 1138699)) (node (lf 105564995944592) (lf 1035940071326974004) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085524113) (lf 96766150311944) (lf 123709085524113) (lf 123709085524113)) (node (lf 3277089) (lf 909831590682116158) (lf 3277089) (lf 3277089))) (node (node (lf 12013723795) (lf 7822257240352062128152) (lf 12013723795) (lf 12013723795)) (node (lf 12953559227) (lf 7527172404258653405242) (lf 12953559227) (lf 12953559227)) (node (lf 140752589668560) (lf 101164465717260) (lf 140752589668560) (lf 140752589668560)) (lf 3244383)) (node (node (lf 4228128799) (lf 100062672109608) (lf 4228128799) (lf 4228128799)) (node (lf 97926090784102505085681668) (lf 1035937872572366920) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076604459) (lf 909811792090497050) (lf 61030076604459) (lf 61030076604459)) (lf 83571944275992))) (node (node (node (lf 1204363) (lf 864793387331960843) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 918828889097732140) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 16443179184) (lf 130306155323595) (lf 130306155323595)) (node (lf 17249018049) (lf 101166210547750) (lf 17249018049) (lf 17249018049))) (node (node (lf 11610988677) (lf 136347495776263) (lf 11610988677) (lf 11610988677)) (node (lf 169328347742228) (lf 1117019159478976564) (lf 169328347742228) (lf 169328347742228)) (node (lf 134154714382484) (lf 855780695350951944) (lf 134154714382484) (lf 134154714382484)) (node (lf 3457325) (lf 1071971072872398928) (lf 3457325) (lf 3457325))) (node (node (lf 10256632915856673923078) (lf 8265042148516679974936) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 106115691405495) (lf 8486511182484352008250) (lf 106115691405495) (lf 106115691405495)) (node (lf 1035953273856082082) (lf 855780696156258324) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3457383)) (node (node (lf 53330676293657) (lf 1116998268757737512) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907840311429) (lf 9150621000632472748108) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449960551) (lf 101166210138144) (lf 7449960551) (lf 7449960551)) (lf 136347495235591))) (node (node (node (lf 4630814725) (lf 1026926277485690944) (lf 4630814725) (lf 4630814725)) (node (lf 103915460010125) (lf 1116987273641803820) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 134705745215550) (lf 6376005711) (lf 6376005711)) (node (lf 3293449) (lf 999900283755282474) (lf 3293449) (lf 3293449))) (node (node (lf 1302667) (lf 1116976278524985368) (lf 1302667) (lf 1302667)) (node (lf 105015642742935) (lf 7822320307239519846454) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426767385) (lf 7305793433487435923464) (lf 66526426767385) (lf 66526426767385)) (node (lf 3375425) (lf 1044943978355015748) (lf 3375425) (lf 3375425))) (node (node (lf 48929945329673) (lf 9150593950447406153752) (lf 48929945329673) (lf 48929945329673)) (node (lf 21475368992) (lf 8412634137495366893632) (lf 21475368992) (lf 21475368992)) (node (lf 9003074085041039229124) (lf 6272586621870053474326) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3391859)) (node (node (lf 15235113123) (lf 1026943867054456872) (lf 15235113123) (lf 15235113123)) (node (lf 15503777987) (lf 1117015860944126048) (lf 15503777987) (lf 15503777987)) (node (lf 2007267) (lf 107758045659168) (lf 2007267) (lf 2007267)) (lf 1035922479140667403))) (node (node (node (lf 1122439) (lf 1035940071326973963) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 900825483422728244) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 666607513789169672) (lf 16040714439) (lf 16040714439)) (node (lf 3277077) (lf 891820490170613828) (lf 3277077) (lf 3277077))) (node (node (lf 5436088337) (lf 1026904284635496472) (lf 5436088337) (lf 5436088337)) (node (lf 136352328261784) (lf 8486511180285328752694) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101321375) (lf 7453178237092054122508) (lf 15101321375) (lf 15101321375)) (lf 3342663)) (node (node (lf 12550627475) (lf 102258474123304) (lf 12550627475) (lf 12550627475)) (node (lf 5033730115) (lf 7822338331533634011208) (lf 5033730115) (lf 5033730115)) (node (lf 127008828350631) (lf 127555161210902) (lf 127008828350631) (lf 127008828350631)) (lf 3473791)) (node (node (lf 1026915284114751620) (lf 1035922479140732972) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614661) (lf 134705744805900) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712130791) (lf 127555161325604) (lf 16712130791) (lf 16712130791)) (lf 125351036878855)))) (node (node (node (node (lf 548883) (lf 954863185889493046) (lf 548883) (lf 548883)) (node (lf 162730472669192) (lf 8412580083304722071596) (lf 162730472669192) (lf 162730472669192)) (node (lf 927853687049044106) (lf 134701986906148) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2105533) (lf 855780697364217894) (lf 2105533) (lf 2105533))) (node (node (lf 614411) (lf 123154631311456) (lf 614411) (lf 614411)) (node (lf 3557187619) (lf 1026937269984591924) (lf 3557187619) (lf 3557187619)) (node (lf 1008921229322190992) (lf 74772696530952) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227943) (lf 891820490707484740) (lf 3227943) (lf 3227943))) (node (node (lf 10182981044251920580612) (lf 837753100688637976) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1581245) (lf 8486403096093294919738) (lf 1581245) (lf 1581245)) (node (lf 17181712592) (lf 675621310113693716) (lf 17181712592) (lf 17181712592)) (lf 3473761)) (node (node (lf 6375596059) (lf 918836583665713192) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853827) (lf 8412670172889455689804) (lf 117111478853827) (lf 117111478853827)) (node (lf 1630361895557480490) (lf 7010528444612839030810) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1116976279800709144))) (node (node (node (lf 1597587) (lf 1026922978950807610) (lf 1597587) (lf 1597587)) (node (lf 164929764409356) (lf 8486457131592242069548) (lf 164929764409356) (lf 164929764409356)) (node (lf 130305886871693) (lf 134703731834954) (lf 130305886871693) (lf 130305886871693)) (node (lf 3252619) (lf 7674737338654227218470) (lf 3252619) (lf 3252619))) (node (node (lf 7527046280383705464964) (lf 774702701744554008) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512784544503578646) (lf 7822257256844736544822) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16510599318) (lf 936845488643768328) (lf 16510599318) (lf 16510599318)) (node (lf 3424565) (lf 130857454469230) (lf 3424565) (lf 3424565))) (node (node (lf 12282159251) (lf 9150485864056349065240) (lf 12282159251) (lf 12282159251)) (node (lf 105015911309487) (lf 9150611983537613340730) (lf 105015911309487) (lf 105015911309487)) (node (lf 1603336999258325028) (lf 127555161194516) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3441003)) (node (node (lf 87046201075363972919787536) (lf 1026930672914726952) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8412634141899923931268) (lf 1008922871877861460) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407076245678) (lf 108863462883360) (lf 131407076245678) (lf 131407076245678)) (lf 94567328546860))) (node (node (node (lf 13221568645) (lf 1116998268757737483) (lf 13221568645) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 1008906378532012084) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731147) (lf 134703462678598) (lf 7449731147) (lf 7449731147)) (node (lf 3244301) (lf 936842186887659562) (lf 3244301) (lf 3244301))) (node (node (lf 1433735) (lf 7084324427007554584600) (lf 1433735) (lf 1433735)) (node (lf 9076626847213796245654) (lf 900819988146356278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1818778) (lf 7674737322161552801800) (lf 1818778) (lf 1818778)) (node (lf 3522881) (lf 936857580050448454) (lf 3522881) (lf 3522881))) (node (node (lf 101715094462601) (lf 1116976278525526040) (lf 101715094462601) (lf 101715094462601)) (node (lf 141300197744825) (lf 8412670166292385923136) (lf 141300197744825) (lf 141300197744825)) (node (lf 9003074085041038983332) (lf 855766396733489174) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424633)) (node (node (lf 29140078370853) (lf 125351439925288) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453701) (lf 1117019159479009382) (lf 44535120453701) (lf 44535120453701)) (node (lf 1859763) (lf 127557308121120) (lf 1859763) (lf 1859763)) (lf 1116987274648551468))) (node (node (node (lf 1122313) (lf 1008922874092453972) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 105560230330420) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 8191020976244990836744) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227927) (lf 108863463030854) (lf 3227927) (lf 3227927))) (node (node (lf 11879456905) (lf 6863008534118911098904) (lf 11879456905) (lf 11879456905)) (node (lf 1414164371814629418) (lf 1026920777712959542) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338137) (lf 7010501415318493364236) (lf 6510338137) (lf 6510338137)) (lf 3195211)) (node (node (lf 12550627475) (lf 116553870114856) (lf 12550627475) (lf 12550627475)) (node (lf 13624713411) (lf 918844282260521032) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 936849887629803542) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 774702701744422923)) (node (node (lf 1368103) (lf 7379517379178834346028) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 134705744871444) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781943) (lf 891813892295540772) (lf 16577781943) (lf 16577781943)) (lf 126452897726516)))) (node (node (node (node (lf 1138821) (lf 1008906381418037302) (lf 1138821) (lf 1138821)) (node (lf 102816082665643) (lf 7822320301741961707564) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921869) (lf 134705745002532) (lf 44535388921869) (lf 44535388921869)) (node (lf 140753864851644) (lf 96768164036646) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1663115) (lf 1035953265466703883) (lf 1663115) (lf 1663115)) (node (lf 12282388643) (lf 1026943867054456884) (lf 12282388643) (lf 12282388643)) (node (lf 48933972369477) (lf 792724803009429512) (lf 48933972369477) (lf 48933972369477)) (node (lf 3424553) (lf 1071964475802632260) (lf 3424553) (lf 3424553))) (node (node (lf 10268876933) (lf 7822284261949826400280) (lf 10268876933) (lf 10268876933)) (node (lf 35738356244511) (lf 8265060181606887161914) (lf 35738356244511) (lf 35738356244511)) (node (lf 6778806339) (lf 891794094777696276) (lf 6778806339) (lf 6778806339)) (lf 3391845)) (node (node (lf 12819095707) (lf 1035930175722176552) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 8412724216084984234060) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307430383788) (lf 101165405241370) (lf 130307430383788) (lf 130307430383788)) (lf 105557411561483))) (node (node (node (lf 872488965) (lf 1116994970222805003) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 8486511174787770613804) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 134706147754094) (lf 130305886822541) (lf 130305886822541)) (node (lf 3449251) (lf 1071984265803972646) (lf 3449251) (lf 3449251))) (node (node (lf 647199) (lf 864774695634141208) (lf 647199) (lf 647199)) (node (lf 101717107957911) (lf 9150422830154240180278) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769429) (lf 855785093397463048) (lf 66526963769429) (lf 66526963769429)) (node (lf 3424567) (lf 7674737351848366751806) (lf 3424567) (lf 3424567))) (node (node (lf 18143619768341) (lf 9150503878454858579992) (lf 18143619768341) (lf 18143619768341)) (node (lf 864796144299327646) (lf 7822320312737077985344) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 128108474425541) (lf 1044939577087213588) (lf 128108474425541) (lf 128108474425541)) (lf 3375473)) (node (node (lf 11208532131) (lf 954875276826345512) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1035944469642133588) (lf 1630279) (lf 1630279)) (node (lf 24696963152) (lf 108863999754272) (lf 24696963152) (lf 24696963152)) (lf 864785695515344940))) (node (node (node (lf 11074183301) (lf 1008916277022687304) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 864793387331960884) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 134705073340504) (lf 14027448523) (lf 14027448523)) (node (lf 3211535) (lf 111063023878218) (lf 3211535) (lf 3211535))) (node (node (lf 1695919) (lf 8412490000317058220056) (lf 1695919) (lf 1695919)) (node (lf 136902151184567) (lf 8412634131997808754742) (lf 136902151184567) (lf 136902151184567)) (node (lf 794701) (lf 936823495189987336) (lf 794701) (lf 794701)) (node (lf 3227973) (lf 127557308186704) (lf 3227973) (lf 3227973))) (node (node (lf 101165338640532) (lf 864785690750451752) (lf 101165338640532) (lf 101165338640532)) (node (lf 869299194305118384) (lf 8412724209487914467392) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13208400242012121219110) (lf 792723704437309462) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539321)) (node (node (lf 55528894308389) (lf 136347495776296) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120453641) (lf 134702523547656) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007253) (lf 828753601907441700) (lf 2007253) (lf 2007253)) (lf 102263909990452))) (node (node (node (lf 79791760533807327459983364) (lf 1035944469373550603) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040583343) (lf 1008916274136809524) (lf 16040583343) (lf 16040583343)) (node (lf 5436416017) (lf 828744803935240200) (lf 5436416017) (lf 5436416017)) (node (lf 3162395) (lf 114361021169744) (lf 3162395) (lf 3162395))) (node (node (lf 1812111379) (lf 7822239225953552613400) (lf 1812111379) (lf 1812111379)) (node (lf 105016045559963) (lf 1116992771199942710) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690018337) (lf 828755799320117260) (lf 53332690018337) (lf 53332690018337)) (lf 3211601)) (node (node (lf 12684796045) (lf 7113965608) (lf 12684796045) (lf 12684796045)) (node (lf 15235375299) (lf 954873079279550536) (lf 15235375299) (lf 15235375299)) (node (lf 128108608659657) (lf 855766398478565398) (lf 128108608659657) (lf 128108608659657)) (lf 837753102903230488)) (node (node (lf 88859811084653856798556166) (lf 8412535047308448284716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595131529) (lf 1103490770423824406) (lf 128106595131529) (lf 128106595131529)) (node (lf 25233924214) (lf 7305766427282834440228) (lf 25233924214) (lf 25233924214)) (lf 9060565044)))) (node (node (node (node (lf 1138823) (lf 100062672109579) (lf 1138823) (lf 1138823)) (node (lf 783720904639398026) (lf 900814490588217388) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388872717) (lf 134701315194918) (lf 44535388872717) (lf 44535388872717)) (node (lf 210014640652350) (lf 882806693175001126) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 81000834017446539126980612) (lf 126450951569419) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837769598262853778) (lf 1035953265466703924) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48933972254741) (lf 747672310840082440) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195179) (lf 111063023157322) (lf 3195179) (lf 3195179))) (node (node (lf 954846693886673028) (lf 864774698452910104) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362592287) (lf 8412670162993851039802) (lf 4362592287) (lf 4362592287)) (node (lf 15369789635) (lf 792724803814735892) (lf 15369789635) (lf 15369789635)) (lf 3539301)) (node (node (lf 14966841503) (lf 954868679756480552) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853765) (lf 8486529206778466173004) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449960495) (lf 891802890870751264) (lf 7449960495) (lf 7449960495)) (lf 123154362794024))) (node (node (node (lf 1409392645) (lf 954868679756480523) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 1026915280154820652) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027648652) (lf 134704134553680) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3178761) (lf 127555161374762) (lf 3178761) (lf 3178761))) (node (node (lf 1187975) (lf 1008889885857480728) (lf 1187975) (lf 1187975)) (node (lf 101717107859607) (lf 8412580088802280210486) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865689) (lf 101164197281800) (lf 66526426865689) (lf 66526426865689)) (node (lf 3440955) (lf 8781587032269226901566) (lf 3440955) (lf 3440955))) (node (node (lf 48930482233367) (lf 954846691000483864) (lf 48930482233367) (lf 48930482233367)) (node (lf 1581121) (lf 900825485704495168) (lf 1581121) (lf 1581121)) (node (lf 130307766132933) (lf 8191246162823429537812) (lf 130307766132933) (lf 130307766132933)) (lf 3482023)) (node (node (lf 11476983971) (lf 1008922871206674472) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106405347334) (lf 1026943867457142880) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 811059) (lf 891817184522125344) (lf 811059) (lf 811059)) (lf 1008900880973791243))) (node (node (node (lf 73735) (lf 1035937872303685643) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 1026922976333217844) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 792710509358055432) (lf 13893198023) (lf 13893198023)) (node (lf 3326223) (lf 130854233178222) (lf 3326223) (lf 3326223))) (node (node (lf 2214731789) (lf 900803493190074392) (lf 2214731789) (lf 2214731789)) (node (lf 136352328261814) (lf 8486457137089800208438) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843423) (lf 1071931485487562760) (lf 1843423) (lf 1843423)) (lf 3211591)) (node (node (lf 10404224882845061103626) (lf 1026915279751708712) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1153027620231119024) (lf 1026926275271098432) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407277777095) (lf 7305676347593705472022) (lf 131407277777095) (lf 131407277777095)) (lf 3359103)) (node (node (lf 125905692565667) (lf 918828887084269612) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 134705744773128) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147447) (lf 882802294994272292) (lf 8121147447) (lf 8121147447)) (lf 109960491499572))) (node (node (node (lf 7379382255801213173892) (lf 1117009264881107028) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 105564995961004) (lf 1117002666804314164) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085573321) (lf 7674521149379438624776) (lf 123709085573321) (lf 123709085573321)) (node (lf 3326235) (lf 130853695766616) (lf 3326235) (lf 3326235))) (node (node (lf 10134659219) (lf 9150404799263056248856) (lf 10134659219) (lf 10134659219)) (node (lf 855787295844221082) (lf 8412580091001303466042) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510223393) (lf 891809492638416908) (lf 6510223393) (lf 6510223393)) (lf 3227993)) (node (node (lf 103364428988556) (lf 900819985864507432) (lf 103364428988556) (lf 103364428988556)) (node (lf 46734412161093) (lf 1008916274808094792) (lf 46734412161093) (lf 46734412161093)) (node (lf 136355080093924) (lf 8191246163922941165590) (lf 136355080093924) (lf 136355080093924)) (lf 954846692946640920)) (node (node (lf 819750800901554310) (lf 7822257251347178405932) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044949476249747592) (lf 16443113504) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 141303956185273) (lf 7674737337554715590692) (lf 141303956185273) (lf 141303956185273)) (lf 136347495333899))))))
set_option maxRecDepth 524288 in
private def p29880 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x152a2a6c5d50a99128e2eb84a2894f175c253408180ce0202301c5d30c05181e2e986068c0b174c3024feb829a3faa781c04d1e053c1e0788f06840f01ac10350398b22185a7f3cfe700e9057e045815ea06f10cc24650358c56185a819c6b10d4f1cfc353435f8c520c34774435786be183c1ab46f38d8a1bca03ec04b00f919de3ac8676a06303d409b8122a05f094c816c0eb050940ae0498199203140a61f784b0a04f075c776502580620eca384c1b703d1196e1e284b0817702ec32d87350e12137277ac04f1de9408e033804d01014086232857282bf03dc0af501f81de008c00d901d87e2020280dc0f308b2036280cc0f308b603627cacf95013d01f60a5807c8ccf1cd433350178dba18fa31ac05f011e18d47fe50158e861b443678346a02710442464f6b84b23daa808c1490359403e36f86ef8eb61bba806c09504ca0362805c06b04ce0362804c3dd08f118be7d281ae831b0634045862ea00f031406b8280a00b11a413a85ac8c8f0aac323462f81f60aac3175003806e027a800c0c505093ff6221805f06d63ff27ffc05f1ffb0f5c1de4ffb88c616b27fcc2710b59197e32f80ba824b017c09e81249f9f190c37c46558caa02ea3a3c75d0e8e170a7c6c31912f53dde09e8fce8e17017c104803b00e91a4e06a80d30b59191e02f86470e161a4c0fa800d00063dda323c05f0c8e19cc7c64ff780be04f40934ff58e6a1a1c0d54ff38182034c1424ff18642209a7f7c66f0cf53dee00980bb1ef618b27bec0951ef91b5e3a486d69fdb06e41284feb81fe3ea2373c6c50dcd3e567ca80ba8477014c11d81b903c5195e32b80ba9fd303ac13e4fe79f4a06aa7f2c2b906b93e160db8f849fc7017c06e809b00ee3f86321864e9ecb01ac7b24fdf832e3f7613483389fb70cdc7ecc20b0d321d4a356c75d0d593f5e02b805303013f5618c83409fa71b3c2fd86d10ead3f463b186bd8eba1af27e7c05f01c606140d581230cde1a127e2c0eb1f893f3637d86c50ca53f2e075823f04f93f26085817a9f8f1d3c3654fc5847e0a027e1c26703fd3f0635886998e7e1a627dfc28d05463ef635986d10eae0cda7b2c2671ec91d3e3a8874e8cbb197405d4fbb9f360a8a7dcc28d05453ede14682f09ec3178c7b04fb5851a0a827d9c19706793ec6149832105e1117622e85ac8cc7198c3ad86409ec30a347b04faf88ba03627d6c2770b593eae029817c9f5301a40cd82bb02653e7e1468f9e8d3b1d6434e4fa78b3a274a347c7490d1d3e9634286438e92190a7d1c06102493e8609e81aa8c5f01843174f9f85423ce417846bb8ec21aea7cec2a11f373d4c2fb46ad8d5a0a82326c75b0c993e6677187149f1f023403181b51f1e0854346869f8eb61a7a7cbc0631f1d3e5632a87590c9518d637380bb0c6a197a32cc65901753e4e05d83bd0cb21b863a486e09f231a4c38586e49f1f06d40fb4f8d80ea00040914f07809a3c1a7c5c09708ae03627c4cf8901753e1e7c380ba8cdf1d243374f898cde1d2432c4f878cb619c4091462f81761964317866f025119ae3ac866a83a307440ec81d513c93da605d8f690c7d3e16139806b057207fa33ec7350cf93dce0a784b08d173dcc3454f838316048a7c0c7590d153dfe033807c8cf31d6c33c4f7d8372089236ec7590db93dee3ad86569ef31a040d64f77824601d47bac66b1ee71d6431f4f718d063dbe3ad866283db02540f646338c661a4a7b6c7630e5b1d7439641ed84de08820f2c1e5003607b27b5c1b503e93da63ac86549ecf0304061833c9ecb06dc0ff408380ce020a39ec5b30c7318e439e4f638bb63d3430f4ef7803a00c40f14ee7809e3bda3afc5db1dcd18f63af863d0e960cde2ed85f6866b0cdc0698334859b17c416a812d052e0b3235cc5d70732128a31dc63b0d713d8617886bb0c7a1d2c2fb4f399e721aea7afc5d70c0907060e081c30ba13d7618780a49eb7174c2bc86009e9b3d343af4f59825a0b3a7abc74b0c7a1d7c7aac5db0c413d4e3a68f518eba1ab231bc74f0c6e3d3e36583409e9b18f43a585f89e97042c1514f498bd6174c31382d70c093d1e2ed85f89e8b3c540194f4389aa28b27a0c5e30c413cfe0d383428d6b1d8435a4f3d8bae046425246af8d5e0d0c31b86ca9e771d7c79cc7610d553cde14582a283cf015c0f34f358c6e1adc1574f3385fe0c0414d821e9e631d4435740a5814a05f2797c1a5068d3cb6136821e892718742d8875f0ec21cda244c489018a124a795c5d509453ca600c802f07593c9e0dd81b906053c9617f8303012a06e4137821e9e4715742e846098c4a1822790c30906053c7e2f486069e3b0c3430b4cd387aa334a78dc6e30ce31cd43384f198796158e2ae85630ba13c5e06580d100653c560dd81bd0ba13c4e2f684ad00da117c1e54f118bd21802787c46901b13c362e584ae9e17189c3044f098bce181a783c06707f20202782c45b09213c0e03380ef01013c0603383f701013bfe13585ae9dfb141430b4efb8c52185a77cc45900da0f9c1b683ca9def019c07883f501013bd603380f107ea01fa779c3110c2d3bc618786169ddf06fc10e4eed8bee14b4775c74d0e2f1d7438b4ee98b2a185a23fc47f090e0362773c5f70c3e3b963a58ee38ec21d7a770c5df0bf13b7e149831505dd081e0df826d040d3b7623884751739) (ReplayFast.packedGroup 6 0x108e88588a30846189437a47a586e60f2a37ac8890dea4392211c423219e1f1a211c7a52216228c2e98423112e434e2c986168847217c3d2910b1146174c04780890c2e1654433889f0702108a867c08f0112023411786a10e1a43ca3d2d1110216022404687a50fe2434c35886ab0d4e1aec86787c7039e08c2869cfb9054e20c40e790da8deb1bd486988770746225c1bd889f0a2a431c88dc52b0dfe1cba869c85f09aa434444450c3811202340ee82310d4a3cc437f82a50b7e14c237ac37b10be442c4518089011a219c26b88890c4a1fc437a87c721861a8486950c38e1a440a37ad10b1146174c04780890622185c2c98897113e108e23890c70dea108a1dac089011a430a1d5c3ab003a0ed2888c4a510ee444426a8888a23318e42dc511781da02ba88ac055085a444e1b783aca223217c252887721a3136443390d12192164444f872f112e145437f83830a55434688588a30c4a174c044808d0c2e0c4486887c70d82443e353822ea21b16fc295510b866e1d343969102a1a34334868510986320bca883c089011a08ba882c4a510ed440e047808d21e54406056816b02fd43fe1d184a6a1fb18a428350fb851643e618d82aea1ef0e8c2a650f58d7e3cc47dc50f3913e43c62ce858ca19b022c04690cca1df0c4c17f46f58e1a1bd2876c37b094543ae2f8812d095d43a62908032a1cf175481c50e589aa128c43b50e3823a129a870c5210a3e00ca86fc16b099d433e045808d0612433a86ec3090c2d436e18487c6a1b33f1c1a150d781120234188822f0f8d43561ce84a2a1a708c40e787a4a1a30c2c41850cf906243363f890cb851a0bd2864c591113e225c863c08f011a42fa862c08f0112023426b88670b2a16443e3889f112e14542c787330d52430e11881d30f4943063a7872ea17f14542c74fb384de0bec7d950bd8032078a85dc05703d142e632686dea02f405c03c50b78baa07a285ac03d07a60ef4859d01700ed42c67348e6f07be399a734c3d307b239a2857c4e9099942b62ca843ca157031406185aca0db026c83681aca15303bc780c04f1e01429e0ca90a5829a04ca091c1910556048a851c4df099942860708041083e027a84fc28101ae123284ec0c10501426e0798280a13302b40be5097807601e21bac3750ba14256134834d2115424e7ca83aca12311641e55047848a411a847c31104f942360d8870b03eb1a2c0fa4f919f2207e2845c0f305094226034819b01b1421e2a18584a10b0d4c30b50839fc20272840c19d026541fe077904f8096413a83cc33906760c2c83c507d84d609f283dc3510c2d41e614a8302a0ef0cac06c507584d2067c80c4f0f833e3c3a839c50108f141c61b283baa0df06b404e906d8c9a1a0a787c2771e1d3e467c883bea0d7199432746778cee0582834c28d05dd419e20f809ca0cb0a84831cf510d920d02830c5010359092622c848a848f09241238616869f0d3c30b505f80620eba82ec6450d0e06b282dc005077541663188411071141460739050a0af09dc2d75055893e043a829cf2703c541462808f798caa3de2827c1511efd3fbe7d18fef02c1004e3338012a09b008c0f1504b9e2a07aa7b5c68b1ed541261b283bca08f10d405750458336410e07f8132a083062c07d8fa2849f00fc04d424b849e1854125503186da0fa41d8501d8a860ec280dc0ed086602ba804c36d0761400e3278fff8cde3e8a7f1c6cf06853e561b885d09f1f014c1248437015d3e0e03a8f751f053c7e13b833a9e33012c7bf41298d2219c40944f138be20b4a168c5f105950b2616485cd05a13c460448f9499a701b478c4635889618d23b0cf13095d1d760729008831b097c0c6475b81123f8a3acc5d31e3d1d460c290308e9301b480e474580da406a092c18502491cfe2228ffe8e6b0224801473184b23e3a395c05703c51c961f08cd280f3017c03c407580be01d203bc05f00ed01ee02f807a83eb018c0fa409f8112027a10ac08d042905860458160877b01941de409b8112026a203c08f080d0eee03283ba877f01941df41f980c607e20fdc06303f507de03181f682530184094412780c2049a091c061024510160478404813b022404e40a18112028238cc5d31e2101f6034807c8e271d4439246b78ea21ada34bc7510d2d1bfe3a887188d471d7435146ed8e921bfa332c7490cc919563ac86548da31d6437646cf8da21b3a361c6d10d851ace36886b28d531b44354469b8da21a6a388c7130e211bae38986ea8e4f1cfc39847218e7e1c9a374c73f0dd11c6e39f871a8b871d842e1470d8ec21caa381c7610e411b16362870c8e031b1438146fb8d8a1bea36dc6c50db51b5639a87008d0f1cd4343462d8eb618b2318c75b0da9170e3a285c2802718c4009462d8c5a004a7f3c0e300be3f9a7b5c0631ed53e0e07d80611f05057e0c1815ea07f03a40248f7e9f8701ac7e1503d8bce3d6a7afc5e91ebd3cb604a8f2c8c13174c3044f098ba63c22785c5d31e1540ee02d8f00815f024405745498baa15220ffc06b03fd103e04b840e840701ac101420180d60802102c06b0409089604a8224843b025410e421f812a087a110c09504413bbe04a8eee8447025411146018ba61802252c5d709490f2e03683ca826701a4099407f80ce01fa042c0670109151e2ea85468a9f17542a7454b8baa)) (q (ReplayFast.packedGroup 6 0x2fc03692249a8311d46a09222a44b12447675223879a034405f806d09223b426a0c3d908ea0f3406880bf09223b5a3cdc475079a034405f879b092235023cecf51054d1e6e23a83cd01a202fc036879b092234ea3cdc475079a0f4c8e98d390f3a1e6c910d1f70b091e6e0358d230746150c68e820909ae1e6a3cec3cd07a6474c69c806b1a46407468e82090f39487e75483d91d393a4674c83d31d2148761e691d2a03b009400a901ca3bb476c8ee51d58a86475268bc06d00d2354c09c8d16a437176c30e4243848609f290cc595015a10fa90bc3191ea948561b58404a4271ab43a6521183ae3ed2907c1dd0a6541ae04e906b021d483618591e4a4170f5c1ee8e8ea17342e404e52098bd60b5c8c3520788ea1e02832c28b20c942d61b290b4a40b01b40358e12993701b4035806707aa0f8464d479d89aa1e72901c4d510e948061048cb0a3ff22248fed16f054147ee1428e76a3f301b403484b09cf7422c73d51f780da01a42f484b0a3e747cc034806723eb32fc09f8c76a3e7019c6444129825207ea010c021002a047a8f8cee323df168430e51ed867e47828f5c31b1e8247a61a091e78d9e1da2862c311218947960b5817aa3c73d4415151e1819e02fc14251df860e0d728eec06b1c19476e1048ddaa3b3164c2a751d78a3a15c26f7c06d00ce32ec1048deea3ab005401181e8a3a7034405f8490a3a3191437183d70776001403b51cf8212040c0bd51cd852a472e18482fea3930d941e883baa38f0ef405c81f6a38b0124074807e8de3110c2098405070e1b5c37851c388ce0f2a8e0c1c103fd46fe1858616a37b09640fd51bb80b20ffc1d750af881242ba8dcc0e9010146de1d480570a9946d6283911f08fd46ce0ae840309a1432618390c8a36301a40338154a35f1d3438b852aa35b0c1c30b51ab8be2174278ec6291e3946a60258082a34f17ac2c08600a34b16fc15251a38706468628a852aa33f17c4257519d899a1e94259519b8c2a46660be817b00a202ba8c1c51d2305444e2a4854700b6444a8cbc5f10955443679886ff221a0a8a88dc59d0a2a446c2c451958b36146c2c45193862216540568250a3230e441d08032a31f382c71185871c59463637f873a8e33189c38c518b8a3a46261e28570a30f189c30151859ea20a928c1c5770a8d46060e98532a2ff11c42d84f7b86d63dea8becee30c3d45ee0869179854645de35987570bf145d62ea90d2a2e7024404a82510496164c8a951718a5a45be38d86b08cb717b432d516d839e3e761458f9ca2d73cc47da516986421d7a67ec22919f91e8e3a68f511f691e4e3c981cf03ba1e8a3c9c79303a61fb28b3c74f0bed459628a852ca2c7024401380170126047c0bf5161861e43e28afc0170052078a8aec03700e9456e142824aa2b31c9c360515784a2032405e8284a2ab14742e85153802e00a40f4515190a217da8a7c6390b693cd679a87649e9f0abc428c63b0ead20a6248843a904b025c04984d2901f00dc03b8fe10e69201e4038027018e04cc0908091012621444128f4f1052203a7a7c0c70192024404983331c8b0c3c0be480f901e3906187835a9b2f024404988458c2a05f240bc31121f1203e6cb8f3d012e203c40b8841096e428c42248178bbe0a4c18a82af0d6e3d3a407cf3d012e203c25b90a3102d365e04a80931b2e39141768e8a904b009c063813310a2201c06490f90c1e0c441878333104921460488093029a05e2412c0952296209442887d3062a390410988aca1f30244049817c900f009c06381330122024c8a6814d100e20e48a588298c1e05f2403c091012605f48a687d7100e177c145810b02420c3c15188290d561ad487c514d8122024c0bc514b8bd218128a4c0c9017a0a028a3c5e90c4e181289dc2672275451602a80aea28727044db838113554506305913f838a071c2e8513d8ba2071c181513b836e080289cc051226944de0a08126a26b03ac11b80aea267178430f51319d260f74751512f84ca0a02896c459091944ae29991299dd617da88fc069223d449e28a8530a24b442c06c80930605448e2d991218c721d4a859d0b30775447e03684aca02f11141eb9017077d447601b84170139444602b811ea0ab011482a510b812a09bc06c510587be127c264466387be127c3318076a2070be419a50f384d20cea331c663021d439629185ef0ba11e9622f87a49f1306147c48126a1b7162c86bc31304220bf2868c5bb0c39433e19c82f920f10a1e07580ae84ff0a1c061827ea19b3cc436550c9864e0a5417e50c5815a0602861c2690679225e44b83609b2316842d948a38b42227e23a8492912f41d428748898a2614b243bc7030e29219e313861690bf167430f48318c4a1c62211c57b0e310ed688588a3219e174c1da86170c4a222421184d709aa219c35c88768fe31c9c87847c784de0cea1dac089011a0ed444b859322061f1c39986a9045d0ed6045808f011a0ed42ca889f10ce43c42ce87330d86431426c888910ee43344188423094605ac1c78d91099e138420743b58f8e217c08583b52192219c26c887709461fc41bd90c2a19f022c046830b0fe220c414682f50d821a9c86b485f90be222426a910490bf442c4518625094a21dc86884d910be219c6cdc4810a1d36466c88d9b04e216aa1dac7330d520ed237ac2db0c09) (ReplayFast.packedGroup 6 0x35ec67184750c2a033c036806900460c2c188821d0f7a357c1148e3085ef033c066806d00d234140c28183030e35b46a48d7517ee0d2417b833897ef34140c2806900da06246bf8bf70042042c1e6921d1dfa39bc0c04d05879a034405f8d05092138c6309806d1da238c46f04243819e02fc1214ec780da48141048de09a0b2f6c0108ec71a0a042c1e680d1017e123406780bf00da4314219828121613416010810b03022f6c01080e300721a0c32683cd01a202fc682901301393b4600a904c9c63033c05f8cc504f93416309861500da033c6828e3119fd3b1e2768bdb0042050c07181ac97b701b4033802119762f6c6684d3f811a06d43164c7d81be02725edcc7d092a01b4033849f17b6331a448d1f711212f6e1e68d3f00da019c5ed8d3b195531f6033806d00d231f409d810b02aa12943bf4e8f807e043a73dc0150046091c0f14e77807e037c8354e6f81a202fc21a848c9cd344842d84e31998a422a624c13d1891380628e85469b971d4c2fd4db189ba1b1433a4d3ba3c233161aa908499730d348f04cad84263b7a641c5a10aa9313e1ec83d1197100860108c4b89b6447a409cf5305451e6e06780cd0c520cea2d6c6290a15141603685ad0a0a0f642d7c3d71d45141674d828387c23a620d7c067031a06bc1ea8cd8831b0f640c641af80ce33720c6c3d71dad0086409818d0a0a00842d7850f079a0f4c1ec81af0a0a033c05f879b1ce2185c188830f05051e6e0d780d1019e02fc749908b195a12322d7c18d004239a40c6802107b239f40c6802107b201a46b2879b031a00841ec85af00d6008c70b8db12446038c09e81851a763792624d05d00e91ece0ee82a70e5745bc29941afa2ee312a010c813031a1414287806d004206bc769425984b23e5a0d7c18d00d201b40108d7d10261e6c6e5813d01c6313c0358e311d3614142d780cf00461ecc0d7870b1c021cac85d90b10b26320c30b41af80d201b46be8dcb030a04f407180cf035d1ece034806d004235f43cd818d1b96061409e80e300d638c42d780cf0046488c700870b035f191434381af067e422c73740218f3606341e6806d00d2019c1ef8c49243e3a3c0ac80210f66034405f848c989306341ef88130a0a0f340368c49198a3b1a738c0d1017e3b42662c06d18a2034406780bf1ce61234218861706a6423a650c209211931260c683df102614141e680d1019e02fc036848d19423124858908b195b0d4c7748280994302fc1e680d1091a1044409879b031a14140119177244610c42198617061e01b4035806923c2384c6b18daf19fe37840a080e3006e420c3854505819e01b43148ca1195a14148458e70995b01b48f08e6d07c239ba650c629019e0f5c1ec8bd90a0a478473b4bd99cf63b520c6c81300da019c0c68bd90a1e18a48f08caa97b32f6428780670c5247846584bd980ce0f54287862923c232ba3e4cf57066d16b60368067197632fc1ea8cbc831b204c88f806d00d601a40338505031a32ec64c815923e6452c3c585db066e1d2c77192250c3a154c3c2418d879a034405f848d1026447c0c685ad00da019c5ee8bdb07a22f622d6c505019e02fc03385ad0f92185c2ca828119611f2603380cf190632c22d6c505019e01b403385ad0f923bf46558c8386a6422a3e4c06700da033c05f8595050232aa2d6c0cf017e019c1e885ad0c2e16541408ca88b5b019c06780bf06220c3c1418ca8831b204c88f8431079a45dc0c685ad019e02fc1428067196516b60338efd06a632ca0c6c3cd22ee10c4219842510261e6c88f806d00d601a403385ad1dfa0d241a98173194e32ac64b8c8718ea32b462f8c830896037c0c645ad879a45dc2188813223e3bf418585ac8f6f3e6c79b45ad8f360f348bb84311026447c77e80cf2116008c91184330b591ece1d192208b5b0344067806700460c4410e85ad0f66317c648822919411ece06780cd0672019c3d987c90f6e0c642ce8cc4a2ef009400a85d70baa0ec2768c4310919351606780bf0501350e0b5829505fd35068bb8fb89a7f009400a83b10b220eb269ecdb907ae36da69dd05d0e1534e66a08e04902716bc8fb889123f21f8c2f883371026348e3a68d1d9ea23cda64dc2ab1d6d31be036806b1c62326c7174c6b9da20f84769479b8f3601b40338c6b18de34ec1f08d3c98df01b43cd8d3f09be48723cdc79b07b235143cd85af079a31bc8e983d307ae34e469191d51a39348e0358d231a8308243cf4c6f8f360f6426f8d428f3747dc2d7806718de46c43cd84df0f02131c448479b80ce31b22d7c4ed0f3611d41e680d1017e01b403385af0922333a2d7c79b079a034405f84910b5d336e28e85489143172c25845af88ea47dc06880cf00d6019c64e8cd70982489445085530b5e336a3d4c5850b0614742a6479b9a821e6c23a83cd004647c41ec87a909aa17ec3a687551ea21c4428191fb0396488c15384a30fc1489e289852a8c8f038c03580691b0238cc702813d030a00ec7f3834104be191a8fdc0d1019e02fc0358069092236047198e05027a061401d82091fce0cfc8fd47a9a3e20f641e98d410f3611d41e691f701a202fc0358023092238cc76492231c0a08243d452238a8642ea8f8d1f7244a488c26088a123f21ff42ec85f110423cdc8f886aaa44711d41e69222a44b17b48fc522381a2))) (q (q (ReplayFast.packedGroup 6 0x35fe2f4862a9afb06fc13682249af70fb42b9857e9af307c40d74d758b3a45a262bcfd10c3d302e62b84f50a02302a62bcc0909f2315a6b6c0df20d901ae06f806a990717846414d5f81ca4742378c3670de133f667e8ddc9aa7038c8084d4981ca405a31ac0e50c6935162eb91aa9a7f03848334d3d861644023adc0370eb531f601f8c7c9a770c6c7a04d39833e3c7a68bc105214d343607690468ea301843a8474981de1d2239ac0dd0e69341e312914a9a0b01248dc4cff85b6451a678c26d1ddd327e64f8cf1015d33d6207836f094d33c600d801d043e035c2074ced82d61342671c08b011a432a65cc60d0a0d327e06180c5043e00c42074c9b88d209c406c4c7f83ba08c263bc7cb0b262262637c5750c0131ae14a82ca98c3075c2964c4f8e7231262ce85b097ef1c348784bdb8e5a2f6639c85b2970f074c44447bd84ce08123cfc02d003207a205cc0b9077d1e6e2dc91210bf51e167ba8076836b06d48de47819d423abc2c38e488ed70e1489347558b4216745c3472581de0a12385c303046a3c920c6c18d19b21c9466e418d831a31aa323c385070626a22d5d18d0b6516a602483f9237114162e88f9507731494019406d8bb601b219ec33d06760c1c181437d8abe470a199c1bf1e59090e0828fa8848303fc15b90a4847b17b42b641f38b52035c2d541af8b42187c3b286b70e260ab42df855682a70f6c20f804101c211141b291c90dbe1b8431886f9070e12e423c40d186ca1114850864f0dc20eea05fc04f07ee01fa04dc5dd0a2646bc2fb401580d2005404d80bf07b20f341eb8d8107a635e411e8d64817f01a403383cd19020f541e88c7f18f608f463a406d9e9a1872035c03f20dd009608584a4804318dc2fd40158042005462584df0b5a026c1eb83d9019e2f62010c06b002a008409c810b00d2019c8fb802480d70f3406880bf0922008400a809b07ae0f4c1ec810b079a01b403481af1d9212b426d84a5203a01ac2fd87550eae1c44367815280d701ac719901d1a71054e0358e331c0a0824323850280bb1894287402582aa1e2a00ac021002a04ec085806d00d2019c0aa84ad09be1e048fb84c10f150056010809b021601a4033802502aa00541dc92250f09005601280670042042c0348155191e01ac64f80150136017415482ab1986054c0338021021601a40aa8cd708ea1e043cd850e82a7019c84a8cb080bb1dac0c2806700d6327c07a83cd019e02fc02e87510cda054c7c380e701be335c6318cb103e6332c1b280451a7e328c11b828082a701ac0338c9f04be32c465c8cc2804b019c0108137191d00560108067002a009409c813b197d009604d806900ce31dc1ec8d70802b14140338153013600546278cbe802b0054208802100ce054c1e681f318c200fc0348c7701ea32240c2900318f90056010810b079a009400a812283e7034405f903682a7054c06e809b07a60f641e680d1017e07cc2468d0708663a4a0f9c06d02a6038c69e415381360f5c036806b02a607cc7488e251d4a1c2c8ea8df083e7054c04d83d3079a034406780bf00d607cc61d8e1f0e1637b472982812116090478e849083e7008401c815300ea0f340f9823d23aa477211ece7122ee034406780bf2116124478e828083e701b490f4153848618fc3358641004200e404d83d902160f34035806900ce01740a9876b066636ec6b88e27047a1d440c280f51d3e112c1b581f286670084034863f0cd6026c1eb8db91ade0bde0c2827d81ea3e8a0f9c62d03e61952121c09b07a60f64749423d804a00540bac425024712941d6409b97b6008403681751b6e36bc04d8d45048a01b46028d3a813701b40348d5301ea01ac6d4810b1a2e00e41e6805d004a0054676808901ba048c327809b013a089c2088ed11b3e1c2c0d886410c5a3dbc1be810f1b8a12541d6412380da33b406e80691aa603d40358da90216345c01c83cd0c861994337870b021e048c6cf84951b7e373480e90951b8a0f746e4417597b601b403482f702ea08f40c28d7b07c235f211ec06d1cda2f6c010814301c600e41e683dd08ea06b434286430cca01d4763806d00d2399c7398d63203a03d424a810e82eb05d45ed80e3004200e4036810b019e02fc0358069047a11d41218c3d1c4235b45fb920b030a31240c08def1f1e3bec7e54243847a11d45ed83e107ba00840a180e30072042c1e680cf017e01b40128015066603d40c28243069a06b4342827d0cca43140878495075a3b12121c3cd00422f6c11e83dd05ee31bc1f0833301ea47b4121433380da01a46be42438286038c01c806d030a3ddc0d58fe705561a141048eb11d7619946fb810f092a407211ec2f717b60084036806b00d23a647178d7b01ea478419f834d19363dda0bac2f70c1e143c17b8bf702ea0084085817902ea184c307861517b6008473d823d08ea1e7c7638cc5048508f60a180e30072033c066806d00d601a47178d7b1b3237fc0c282091fce3e0c19f830b05520aac1998eb682eb2f6c03681750f7a343423a8cff00d601b467a86130c2a033c05f8cc50f3e09f4104823d19e12fde17b8bdb0042050c085806d00d2019c74c8153240d1ef601081750f7a2f6c0a1803917ee11d403680cf017e0c44187827d1cd92fde0c280e3019e02fc8368c49044e0c3c13e8ed11d8d1ef603680691ada) (ReplayFast.packedGroup 6 0x466c04880c31e6641e464f84d2a5af135c54052d3a5124aac3a792cf951a1364541474fa5564a243a790efa5a64b3a7e4c59d0bc618723a7d0ef21be136c955874f061605ac898928909aa135c5c98ad325020a2c3b18f511f920a8a3a7d2d702d643bc89892ab09b22e6c56a828b0bbe437c26d859d24361d8c3b28f510e9e0a8c24e85f8a5af4a245d790df09b64b462ce863d8c7a486a877d0ef25a24aac94492d389aa4b4a96ac33b1e654b4e26b8b94a5a343bc9559289259f2ec426c8b9ca59b118420750efa5564a2486f84db21de135426b8b930bb6167490d87650ece1d3c31c85f909f616d2877c30b02d64b3426c8b9b168a167490d91eb0ed243bc56a52cda5120c2c5d78b4d0b3a486c8f5876915b643be367829521de0d02965c4db21bd444e88984d2a57f147495f52c9a522470c14d829d232146262f69188a58f08f413a81fea58b18342a752c38372087a960c51d0a954afe1e2823ca57b069c1a34f13825a3c4a939d0c906660c9c93952bb803600c41d65291a5523c942a451558baa45525b3cb6709ae2dca793c30b255216442a38549072a3c9c94852b1a5623b6a95cca8d1dbe29d295bc4b7097612fc49352b5936a073c51052ab861605ac954859125560e6c2a690530152015c0bf52aba55605ac7ae830b2552164494490af09a612446db90530a9a44540be4db78b2202a46db52b38bc6187a958c4b9097a2e020d7c5e3035d4abe57584b515a14ab614585df05594aae3159268a553173c2909240a54f26fc0e78a2aa4d72b6c25d8ac89db7251c49784b5128120a6063926a8197024404b80bd019620a200fc093003e4a526e8ced71ba213e476d52a5a51e0bf2951c0230392086c06c52a1812600a4920529f88e611d4539529d8a36166c2c5529b89ae2a2294cc4730b61227e2ce85e3113d4a5e185817aa52b0bfc1808095251d4a4e049809506014a46185928f0066059c920528f85360a740194ca184be328210fc265043d4a361088300a517043c7b881aca513437c0b584d308c24a1e25183a3250b0dbc20752839e760a8a940c59d243549fe2ea829b0a42174293ec6b9092139a67348f46a4f7146c2d390db226549e626284c11e7a24b293bc5750c0d49d6313903ca4e717c46354f4b823206022e0c5c11e9549c68f4861ea4df073c15051c38a8e470c2a7526d9dc647ca935c0d3033e3cca7a9c5911ea549a62ea8591237d499e08590fea4cb1674931d123066d3d2e7a584a6a4c33c540f146ad8d5a1d8a92fc59d0b1249762dd861ea4b713645cd5259839e459a92bc5990b654956019829b0a09494e31391aca4a328e45df924f83ba492e2ed924aa49b0e8c251524b866e3bb43a685bf0d593a4e74985faa4930464253521f80b2487a923c1dd03ae2572922c5ef0a4a1742921c1dd03ae258a920c30305fe09bc10f51e38216478a91fc2951a8948f679886ff054a488c298523b894648e61bd9128a46f3bac2fa5235894612941b7923380b20eba918cf1f232948be0858f36a45b0dec0859228a457073c4e35229a3a6449a912c5ed0a09488e1bd810b094d45c68b882a6a4430a5419782fca43f17bc282521d80b6015c25352138b4e46547b69132a417174c14a85eb0ba1481e0e7822c8c6f18dc2fb520586364192894d129234147ee8ca8f6d23e5255e0ee81d712ad47ce2d385e10c3947c60e98eeca3df073c4e051ed852a432419385eb05ae0ccc1654fc380363f0a8f0c331221547762f582d705951c0e381874aa3ab144c2ee8eeca1d3153c2a483a721d1474e8b782a6a3a347a47cb51c38b9e3c928aac5f122a946f628a828b0bc6459c35886ab0e36170c24c9126a14b429477051b983ba0a2c90985f8894317e43a687171ea2449c25082a6a1af435c30f51b18bda0f1425551af8bba17da8bbc1dd22cf0a2c1505131860e0a5419382fea20345bc15250cb88ae1432860c3770a4d42c60eb8888a14f115c2074ebd852a439275cc37308be103a75acebd1d720f3c75a4fe39fc61da2852c28b2425425628e908f8bda1742846c4250945421622b8490a0db3ee4151828b1565419e74985f8a0bb025c25184a506de0454019504da08e2dec2638942a08f13042628928a06f035419d43a5874a438a80ec30d10cd218600a8860a02f1ea42a7501384ca0892808c26f032e0ce2801c15d21953f9e14582a48907120c06c4fd3821a0a8a7e5c5d30c4a185a7cdc2e718213e5e2f1831b0c3d3e26085815d02fd3e1e2f684aa9f0717b42b94f77838e06e42a44f758c7a3b527b1c4b709762dfa7abc5cb09553d4e1cd91829e9b0c6c5294f2d824212b278fc5db22ce1cba700c5751c013bbe3968ee98e7216c276fc4750b613b562f091ee9da714546304ed18bd212aa763c5e70ad93aee2d08bb69d3f3cc415344b3826612ca74ccfd3068d3a4e3ce874c9d2300cc14e85d09cf743341a34e738a2a409a738d131197d39be00e81e89cdb171430b4e678046033c1124e3384f60952433c5d310cd38c68658f391f6938be7ab85f89c0b16740364dff86322cba6f8c59d1ec537be02d843e9bdb1acc1514d239a463b826e6d0f10b3a1c9c3b3861e9b930e9c6e2c1e10a9935e62f1831b1af136fe2d091329b6f0e9c21f4daf80c23e223eec0150fb936a62ed8eec9b3f17a42e84d998d663ee26c0d0c121e1)) (q (ReplayFast.packedGroup 6 0x2a740e381dd052a46f457541c7838e4bdc44788952519071e97b888f16b62a7451d889511060c2c0b591ed05fe0c0c792924115d60cc419981c709b22e74052928325454bde26a8882a51b0c2c7aec16b06063c949208333061605ac18181c700620bfc19590df09d2134c9518f5d081d3db63fe880106163d7406c8329251a3db297ac59d0b154b8635186c8a5b3148c8474883911e2ec496c888315c64b7e0b5913091072eec28a830b02d6220c180821121be136c7b6488382d621fc441832b0652135c5ca8f5d215e03627b6c59d1f923db42c552d9911e2ec454a8b5510fe28cc185816b09ae2e548f68ae3052a0bfc1818331014a442c941c40909a547b60ee92cb25b13bae5e084d51769372e2e7823c9b2f1c6c6e544a18942126c24e9228971b17d47759164911f223c9708623171a47b46cb8baaa3db4b84311888f171a47b45728bbf152e178c2ce828b21be33fc26d89430c3a0434941517da2fa1cda8e8c31b0b3a4742447cb8d111e47b42e9830b02d617a486f8cff09d6134c89e829d02664b7a972c073041d223e5c691ed25c24b9454d8a3902d63d741858ae905160774445888f21be42bc27580d905420ca435883010d4e4bce108822ca5e31674977c5ab22c94bb60548180a5cb4b842e9830b02d617a441290df227a136c27484eb09a60a2414a829d23ee100c5c68627235a33fc09992df1eba10bc06c817f0652042c1808211217e1cbc3938f310ece0a8c7e48a4ea55305ac185840b25524a3a970c623171a4b9497091ed19fe174c31385e9061605ac86f913d235a13ac269829d02664b7c21584a325d713545d94d978c4e174c31191f7235a365c2cb52e18c46174c5c6862725ca33fc2f491ed061605ac41290df227a46b426d84e909d6134c144829d23ee100c09992df1eba10bc06c817f0652042c180821125c20a8c3f886b09fa70a2c7e952e5971a33fc2f491ed0c4e174c185816b104a437c8d684db09d213ac269913d23ee100c144829d02664b7c7ae842b085e0364251817f0652042c180821125ca0a8c35884d50d4e1c9c85f8a3103ba08b2972c4d51526278452692e512dd4ba60ae817a9b2f174c8df85e90d72128c1d28601094a0e4c2c081151b2e4952973c0730dd64602972c5e303a64b72971d16f18c14b865508a5121e23db47e452df8bd23ae425852dd8b3a187496dcf9922c94346868858aa45b128c91684a4a5b334ec969cf3b22cd4b2628a858aa54f075c95346a98d5245925c6c5d3061605ac5c685e9104a437c27584e909a644f42078295003a4b5406192b9815e05f25c6c16b0ba60c2c2f4882509a647dc205913d171a4a3a89ed13d24814aae16c86048d531aa438f52a9822e02a40bf48b183a622c2953d16722de4592948c1dd23fb47f48b25015a02a16e2936c5b924b746141a051fb9e7e433415151c389aa2a4a8e0c51b0bca166c73fc1f10aad120e1cc924888f711ec241471d82d6134a375c71d0dd60f92735c1d7051647fa451c17b02fa1f8e028811e8d5b09d48e046238c4605ac356928925561f8454990df1146136c73f859d0aea15ec95c8a9124da1cda311c16b0d5a0c2c26a92ab15361f8c3f290df1146136c9348e7f0b3a189c31148a3861605ac95490df1cd64a2486f92ab061605ac95485d50bd233fc27485d109a60a74451518789862de28c2c6390d99444e25e8a769e171684931474f8b661ce43a787369267100c1bd8438913f3dbc36f474f8e5a3b8c93d46ada5120c2c3a789330d5a189c934816b21be3c2c9209297003600b444f811e9e1705ac18585cd053a134c8c3846105b6228e207801d023e05ea44fc2db1e151ab695589330c4e49a48f686ad251215ec2ba90df09b6135c45184d516ce227c56948a396de2e9456c85e31145327e02a817e92674aac944830b126605ac86f882923ee39fc64f87c70b9a134c04b8f272225327e0b5830b2556437c8fb8e7f052a327c948514fa322151a86dc59d1f2d3c9e306860092670c2c499816b21be4aa4735c4d308c2103c00e836f20a6327c2a64b8d815205f23e3c3030f8e0bfa499d2ab24d217fc499857503e62e325dbc59d0b652e3613f859d1cbd24ce35692891266135c26a8b9292671ab494492ab0aea49a42ff84d503e609fc5db85a11cbd1ab694492ab02d639ac313926921b63c9c8f690df09b6453c2f3860305b61ab426c893314491ab656d92a705161ab47e44933971a2b544dc893305163f240e7810d230a1d8a8a7d14f09b22eb48fd840309a5436e95585751cd6189c93491ed2512437c26d8f27229e136486d8baca29f28945cc8ad5137247cc14581cf0d5939ae735816b06164aa495590df09b6453c26c8b4523d6482c56a514f89b60c2c94492a9169a47ac9058adaa2274aa49649112a1b716748f991fb0ece10548a74f27a4b62eba735d2ab02d6436c96990df09b60c2c8fb8e7f0b3a39aa73fc5910616470c1cd83a701963c9a735c59123ee15ec06586238aea07cc13f86231cfe126c2698e6b08160e9c94752d3a1b60c2c9448b4d21be136c311829523d62b6a311c59d0c4616ca86dd2ab061605ac5ac90df09b6436c8f58ae8a1b74aa49054e7f8aea09fc0f98e7e8c471ce439b872d1dc6187431185bb21b54aae969928925561d3c8cd52d78c1a0d828cdc4d525ad327e185882902fa) (ReplayFast.packedGroup 6 0x2a425b4c31911dd2d9e5b384d509b22da2935d26b25454d1629081df0a913dde7bb8224a68706040be810122214d064128f1700654cfe5dc85a717753d6614a8f58a67b135c4b6533b8426442299cc21304594cde26d850aa66b137c285533389be133a998cdf31a1208a4724532f92d613044b85327851a4c9a996c41b0b114c560e79314a657024c04a8302a6530c6498a4e3b8c1e060267eccfd1c75345604b8d14a64f0c641785325931e13644c8532394161354506532189aa4c7e26b8b429e270b2c78982e6a63b136c266531ba5ee46aa984c169099d0876132821ca17b016c2a34d3f808234fa082c195020a04ca68cc02d217934561b780329903320458584bb1639320625b930898db320468c8c6d027a3452987c9bf03e22eb26aac4b7120d320609c8c810286355209cc1370272323a137c26f04494bf697e89ea842b161c10a526ba4d6130498746af8d5e0a8298cc465079543ee2f190faa62f0c641a15315868243347da4f1782d23c5c989d2cd09a53c5e26684cf081e05a478b531182ca133a987cac7159212dc56852798bde4bdc2e84ac3a4f22b0a986c3191555461e01c80769f1b073c718497da30e3e344be530b839e082a984c4c116114c1e0e78fb4a60b2d5418c8b22a607067c25653018186030419c52ff856e12c297eca6504262aa297dca19096e285a97bc29725ed406e02a901aa5f3288451d84b514654bde14c8032a563116c245518786360c844c5427584ea08025b9d187124a13145b95187897e12dc4934ac3960a0c845614edba5623b6c8c38bb0a5ab05a42694621863218847e882f2a5a717c414c85d0a57300cc08a84a49eb317c47ac52af815a10ea164c12d05914aa618c8c5705e54a8e9578ae2a3b738348ed8ca4a5430a7c7ca529780b2047a941cafb06422aea93cc31b06322ada928c16509a5040e08185d0a4830b6416551ed851a0a2c55847a38f460cda8f2d2d31f2d478e051817ca3c31e7439c51b9862a419283bc32920ed45ee18880a304f609428bcc59d092545c618987c8a27b493c53451258e2e1ce45db482988d6143a23ec1dd22e10a7614a81c7061605ac14e80a50606490417f847d0046478214ec30b02d60c0c920882904360a72825c5db2475411e24085089edb167418d875e9eb71d8c38b91a09dd3126c8944427884e185a414c1c7061620a42844e078bda15ba395c72b0541380e21884a29bb312c484084aa99eb43b48d04ced8422100c2c74b9d85ce0b3a454cdd91c06161c70348958a2a1622447c01b023e0602443c5ef0add221631c8bb691070c6c1a0487d8b3a448c7a3487986f6026a439c1c710e3137c86f47cf8e2e3ba23c4c6290a1d1e1e2ce86f583a64bba311c31b1fc63e5a198c5e70c450cbe19783310539188e3128f5a8733189437a429d86164a840e3816b2482029401180d90812138467641c78c460a740e388850f0e05ac1cc84a509a60a6c08e905c8f0f1e1c14e8623038e2214443888f17822eac25f84d912862e5c0b584d3255244923c3c29d0c46071c4478bc106161e1c1448295152e2b942ef9179021647923c3c399053a188c0e38885110e223c5e08bab09b2176c5cb816b224a0a242698a97255245ec4a141c7853a223c31181c7179a1e2426a878717651e2625b84c517663cf44a447878c46223c14e81c7179a2a848dc8399973a412a0e3c29d0c46071c89284d70f0e13143c48f3d0946411c1cc89348f13135c26a887310e22e3c49d816b2552134a3c3c7cf038f188c14e888f154644f41448295053a188c44781c7061605ac86f889509a613a43b191e319e90a9626b8ba2853b0a741528a9b111e2f1c3119250854b4994447829d224a0a5457582890a2a0a9454e8a3b03ba48f43b2888289430e4c25142a5854a071c14e84a0854b071c14e9125052a278c52785df23d90a76892829d0536223c152887910fa12942518119023a22a493c84c5071e1e1c3c4928e915322b4454894f0066130c1c78b8a90fb21e4892887d1eda46e6144830b02d6437c269846119ea042c2ed91789edb0a9444788a9115a21e4892829d05360c2c0b590df09a613a467a811d0066135c2058ba890fb449415287f70ff621e414e829b061605ac86f84d309d233d408e803308164a6a43cc2a5224a071c7b684c5096e24fc43e887909ae05ac26992a917253db68928295038e0a942ed8f6d09aa2b848dc8a309edb470c152d265054928a60ee9101224d1f3e86f84db1c090a9694181c7224a0a5414e829b0512223c18590df02d6134c26d84eb09d233d4085811d1eda209415287cf0066102c26b8a28854b077415286b10e3643b48934f6d8a2a29547b6928d89ae2a2a941c1c7224a0c2c87c8295053a0a6c86f816b09a613ac94b92d5023a033c061803308164ae267ac4a702fe10b467a50278bda17441dcc5230771128628a85db204e491c25089bea3e305ac17f51ed92e214548f84e2f8bb638ba892cb9d2249365e6cb852ca24b3d74185816b21be0bfc92084d309d613a419780230062103c05291249ebb0c2c0b58f5d21bd46f62dc84ff068d44f65ce81c72097175c185904b0be205ac89e504b82d60c2c3e3882921bd3d7627587c69e4b016c8254b9d86164a847ae41c7911e188c0e38eea912b2bc45e68883a1be136c7e441c7911e220c97b8bc71476)))) (q (q (q (ReplayFast.packedGroup 6 0x7a40dc84b10e93184c30883f10e92341412852858c1613b4287938d250a30347838bfaa50b03c45e981352722408c682808118222f8401a814f01be4a145f8538d8c16143c2768bd30baa174c021938d272234142c2813518862f9c0a780df250a2fe29c8cbd3026a0f341fc84c918861bf40a7866b05ee2fe29c6c5d50ba630341fc858497a72f4c9c6538f8baa175c5d589bf03ae2a325e9c147028a042c2e98bd305ce30025e9d347207e2f4a9c6d38d0ba6175c24e8940a71b175c9c6849d11c54e362eb938d093a4d9c45e538d8baa175c24e893aa71710a4076845709194df66418ed5076e136c25551b58c164df406c42778c163c3c13b91b4a703313402d938098a7098461b4c0b8c9a31f2603cc0b18a6301a9c4c4ed091d1b4e36e86d298a713dc2808c52a70f10b41d950b981c21e2c20b90b8a167039485953858c164e0e273850aa1b3177c86c53818baa175c804537f8ba6175c571832116454df627291b4a6574cac305850b0a1e139c23f493d975a131449e537b91da07744a54945896e12fc4a248078b92184c403532b8b8a47e2403d32b100d4de64a6810d154d4dde3058487890e143a3b9c0450ee50b4e2f782d2a6eb0a3410982f49c0f381c7c19373878a161296dd2db10bd4dc60eb87a29cff179473f536f9f824c2a354c6a926714db62eb8ef2a6d7074c8b253698ba215cc0e093689e430864790505f8036417a9b4c273058207fa9b3c1d724954d962c98548a69b11c42dc4851804a3ee2156c3210bbe0ab44288336855b07c41565349996638641048de6851f0a3c1514e75888a112473a4023806200a4011801b06164a92950c5f1025a12c2945c5d70c2d4a1607a81852515480e024934ca3ef129402c84a2a3eb0c8414982eea3d3177c2fb4fad88d23eb28f3c5910a9d46fe2d085e109250de62058378a31b037403c465f830e039c32f427184e20892890c9d112f207744b150cb839e074c55149d9a24216e244ec89d14a2073c4fb489d83ae074c4ec47d3913a1f4c0ee88009ae300ec03b4d65a3ea052409e8d7098e731cc0a4813d1ac931ce8658c74867731cc0a4833aa19704fc6584c73992604fc63950739e2a42ea830c0fb02c1409632286d509913d7601b80769e77030406a848c9e6b115c9424f3388061332178c29305e13bfe018802f25411b6e36d86529ddf039c830426d8a3a15d42a441bf837e09b40ff4d598096047a210c421046534768f48dbe989709ac8008efe91ab0f54839488b86de4b3243fc06100c60ac243ac4e121961332435c307099e134c230836f20ee4a52432c12d02b107ae02d902503d50dde26784d306ee4b32430c5cd095d216642c88d5096e234a42eca33147612e446c4859898a12fc515470589ba058433c870490a716743e79164909b16842d58888909311c41c0883d8b62463429548359b7e3e64444482b85aa0d5a410ceef0b11206e02d8d149027189430045538aa63a72406c5e31e6a3d02401c30b05fe17241808095237e165479942038382080a3c8c0950122092c3c847fd807203dc0718161269201da3f7c45123911f7622291c88f17112c1b583ba8ef313dc0c48d528cc700e4331477386ca0f4424f83868bf31f74364433b827a3562067c1d723fd033668e8762802b17a444580cd019e131425b8015067620f479e87788677222c06680cf098a12dc2f8911f09b60cec2ecc31b1a761da436784fd06850cee4068f3d0ee5033e06680150b9a222c03480670bf21ff406784f7034e1e2c0aa810b0be23d7441088351a763cec7dc40cf802a17e42e6911f09b617c47ae8821106a34ec8f39316819b00542ec85f923ee033c06685f110420cec18d82df1d1517e62f4884c8bb3312c2ec85f90e963b8c00a85ed0fde3b5442447ef8be200542ec85f90e963b8c2e68e2f1a760c647ae88028fd305ac3f0c30b05fd1f7635e8fb6855b0a4c156477f81c606ac7d2807680db05747d8401580da00542f4888b10c21ae426b886a802b01b42f6888b002a1dfc42e86b909ae21923bfc5ed00da1dfc25180150fba222c3f084d710a51f861bd80150746026c42c47dd8be2129408584a306f60e743ee828b102646ba3eec09b10351dfe3f784a306f61f741ce809b0fd101b644587e10bda222c43f88752406447c26d882b0efe12dc2d0806c9057447c26d85cd00d2019c0aa810b061e13543e48fbf062647c44154875911621fc88f84db0bda176426285f90e963b8c26a8ed510e921fe2f4888b09aa21fa3f0c4d50fc1448689085f69123173c2e582ce8b833d4414685c10b85222e4458890a6c71cf43b3488ba4c616744455183873a460a6afc4451abd0bde09b82f6a6c302b48564dc98b2a372287bc59121ed093e06f824ea68b164c9a252ab8bd618949554fff82763ffa835c03f20d531be2f38c6ea6bf127c1c550b387ba00f403b4671827a357c1eb8671024a003c00090b29cf739ec7dc535d84f609e406c535b9e524a5a9acc05907594d5e10b8300a1b343642fb4f639ec62ddc2608baea6ab09541298279044938ce0518e32a6a7013c0415351863249c29a7c091012e10f2063c12f09624c64257401f8616024c04a80c7019241e400f534d81d202ba42bc31914b11e0e3c184c1098a1df23c1c783098e215a9a5c5f109614d2633c8640a68f0c3c0c052a38b4e) (ReplayFast.packedGroup 6 0x4a2a33fc595255d005600a91f88cfb2da418d832112011016187835c800b111c070841702c219fc33e86f30ca21014002809c9c7f38fc1148de6a74f10a488b801d214d4e960758237225d21760c2885ca397115c8e552b7891a0d7c24851cb87e64c0a345c1bf1eca094a0fcc1f900761a2a8e4c04f1efd412613291c89f5f11141e790488ad70db495b428181e6422c662859505010cce0798fae821304241994003800607ea2b3c14f1efd0cce2b3856b0ba10c168e583330609491614b9244a747112413186589f5f09ac7d753a181c6052403b421584ba0852838c3cf20e14e7e33a86fb0e0211e426c84c8a73b0fe406a80c101a60a04845849106be3cea9cdd13f04494c0e212848c8337066c98153998cea1b9c1df51c9846a0a02094c367080d002e22286f90dc24722004c009001604a2345c68b00f14e5e027812280cf019c07780d8a72b0fe4042539188a60efa7e1cfc301014e3e1f591709e6b109479a538d861606029c3d0f51f6d4e0611f901aa56f0fa41be50cd8622028c0c04edb868243349374dff9bfe332c1eb8ec89bff0f3c1e98cd696e73b6c49ccb73256e131c26089389b7712fc2628baa9a9b37fc5b04abf9a9a2afc1908afe9a9b0c6c18c8ab2991336ec64481411a993e8655e832115f9343e0a081470292343a42ec0e31f41216642c885ca6ff04c48cf52b180fa4ac462047098baa1c229bbc01d07954cfe60a806917d14cae0c28126a62f016c1d9480f81ba203a5f2c5d305ce2f927cdc5d31f354c3e02a85d50bae0dbc9c3530da2222fb62e982e717d94ac60348beca54701a462c52958ba60b9c5eb52859be638ac1048cc096d32da44785257949e27d40ee8ae4a48f0c6418d8ab0a46f209406c522b86364c324d1c96912ae268a8b8c04f01014546077808499fb0c6467e511b8b220e8c9a750e98c1e43e2856c091012a18343078252a11b16547794f7b88963dea835c5d50b263c7267ec091012a33f2818c09501260c241805029860e0c02812c59121d1402e018802f053d3f862c885469bdb4684894871f0b7a37b2733c25304aa399c8064f9da46e46827b9c309046e09a4181819701b110ee21f843b06f6100c88d4f5589de13ec2494f03823243126e2c3091b8a08649524dc5806605bc94a4c5b8726102c8564c5182d63912611c40909c21332609c59307523712603c52103be43da601c3a3243242349b0434589ee0d122fcc3190bf24c5a5d8cbdf1762315239acfe10e692f4e1eb83dd270231425d8c3d718a1201e1f884b08e93039461841f9836208240fc47298bbe3e7231dc971152e074c4f14559a48e48ac51a4069893a01a213bc5bf054101a65e9810b0e9205540348277025a175c4c085d515ba075c2e98ae3066e1d3438b916515c109de2eb812d149901a62ac85c70b8a172430985d30bae0aa40348a950956177c26d85f70e963b8c13b8f55064218f452d859905fa06fc7c192a3152509de2eb85d322e22a52034cbd302161d240aa815b04ee156431d87290b8a12ac26d85d30bae27142ea8bb503ae04ac14582a9100e0b7c034812117620c4c4064bb18b8a12ac26d85d30bae271415485c70b92184c305835d176220349bf82fd037e3e0c99f8bb903e2308a5d8c5d508d209ac9ae901903ca304c2808bfa8e530a2c5e9810b0e9205540ad82770ab218ec09085df0bee1d4c3a586390d6a0ac40f785c70b8a1ca443792570ae521be2ea85d30afd1ca627e8c0c8c7701a409085d50b8e1714309860b0ba6175c4378bb117562a34095812d09560b7c56d828b0bbe454415882af03de4c3c1898f8306ba11a431d455984ee2f4c085874902aa01a4090815b0baa184c30585d30bae0edc601812b025a0b7c4038c0717622eac5468adb0bbe0a2c2ac83c922a20abc189835d0c774d749278a2a8ab32eb498785130ab20ac431d8728980f17542e98c0718b63a3c6064c5b980e17542e984f718b63a3e1f6858498072f4c08587490952055213bcbd302161d240aa860b0a1613b42ea85d3095209dc2c2874917a604d46068bdf18a200e407183d917e3409403b427797a6042c3a48155025a201c2e9815b05be182c28584a90a1e116c0ce84ed00d204d41e693772656132436a864504ee30345ef803901c601da13bc5d50b8e184c30585d30afe09dc1ae900b04d63e0a13bc5d50b8e17142e9827704e635ea3a4cbd3026a1d2424f8bf11806310c626814f1dce2fe462a82f7030a19bc3428eee98072f4c3a4849f0b8a2f841f883f71ee630ea5f8c5d50b8a175c6008c0d1806053c027903109611d265e985d50b8a174c3a48c01181a053c25883f10b091d269428749271e2f4c2808bf1029e310c61f83f917c12fc69c7850117a604d42e284b1095e2fc46828be117ce31545fc80df01e24ac407a841120d52fc61f883ef18a92f862ea85d30b091d265e98135271a1d2460b8c11029e2fc407a82f70cda19d47b787011e0634147478be09e070f341fc84c90a02304a3a4cbd3026a171478183cd0e92310c0a78bf905ee19d438084c90a0240a462a47499e06175402681e903720794783874927213c0e2ea804d03d206e40f286130c2234147818250a7232f4c09a83cd07ee4e440a78c3b187e30f42808445099247249c9c6dd0df94e462e284b0a71b17542e28c01181a2fec0a781e5009a)) (q (ReplayFast.packedGroup 6 0x133c205815d1f62294c26a8a930bae0e948d7d2f7204d43364bb8aa90346437a4f4c97715523c2c5524977a3ae0e6454d89e912ee4334549497787322a6c53e847519fe23ac8eb830f09460dec1d18aa112ee4b9c8d78866a3af2a241cc84d7153544ee100913b0a4215228e1c1b904e146061cc8a9b0982130c802d21f15513c462d083449d9f0cfc2b682dc991f1a9c119426184c207ea0d1c4db0bb6068a3fac30f27711bae1cf84a68adb0e6454d84d51d9d068e1cc8a9b03462a8426b84d51512493454941d98a3a475c802856c83470e6454d87f512ee433454991c314fa11d424985a30b4a135c5448f3d074a23ac04184c300e6128c0d1837b0dd5068e2518cd706f63c1421991810a66323c06d8c6303b2068c788521f99fe23aa8e1c399153646fe35c929aa24707f40e450cd8732135454d49e98d72470a1ccc977060a2aa48918aa5066229f42f393d309b646fc23586250c0215d48668a53243e29bc1cc88eb00e62a8422d85d30b721cec39b86971dc6083c7a081d306260c844f4840514c6437407993aaa43f34ec88c8766a19b448c55283051552179c31293d3237e18042ba8aa108b611ac4bb833114fa174c3fb87fb25563d244758a6f00e616e439d87430d2e1b3c1078fd503a6298c4f4830b052a43742ca93ab1512028c86680f101e60e040be8ca902ce487a8dfc30500ba2aa2891c3051552448c235805ca2474f4c26d91be9ef716842494f4d8b424d8c76a442f885e4b3244bc629061e225c72047f98b2a4db232fd1230bed18f608592e8860b0cdc3a9863927a6136c31e87c90b72168455287570d9e1a6418985a50b4617cc3fa87f927aa29bc18f8f4d06320d1c2f78a630cbe039c14a86fb0caa1a049888f7b05ce0b2c0b58304a623039c4bb84ed262211e29eac3370ea618e42dc846b0f114f4e28586251552176c2fb87530c7216e49e8c46b0a114c4614a81ad026a01cc17382d103de0832929d34304a9482686f8a62a3ff165486e51af8b2a27a28bec5131cfd3dee26c8ecf9e7a2a4a668ccd11d9d3c262bc8f089e5f15d49044f2781360dec8d7874d0b821d2a717c1dd23fd22262ce85a1179d10f62c8840b072a10f23e7c5ed09611eee0c481871c5d187627593108aab16743e791a0868b45f42d842d78b4220f213ac4b101fe37620d0c95904ea3d4436481a113de0b5c4418a0885af0b5c13a86b10e4206844f78a1f068a470450e43458c4e179c30042d784ea1ac438d89dd05ae18740eb9165143d0b5e13a86b10e4206844f78a1d2382287a147c5d324a509d64ee81a1245e27ba0d0c27513ba0b5c468828f0342042c8d48959067e09fc1a28a1b03ae38246488de50d9205241a343458aea287468e8319241627f216bc28f02320b649558a19068a0cfc13f8e5a851f48240d085eb13ba256413f828f14363c9c2a4428f83ae379a0ead1d3111106860d092ab14323cf426a8a16834327740d08a1b021614449e789588343042c46881a10b9e45542908a1d143e166c0ea82759e9228220eac33f12b246a413f91db04ea397a0d0c5cf0a2227743dd82d7141225649e78a1b22aa287450f859b0b661ce439d87431ea21cb438986cf05460a9c1479195253a3cbc1a383410b7a0a440ea81a104b63dec2aa53cf83ae474c63042ed9c160bb470e53cd8a7e1602120c4a5094601641d7802f06e20db425584b1033a053409982411a890d1626a83449eb3070413a461d8aea15e450d43458c3a0d1450b857b0af228b44ad8a2f0a263d6439c871718c227827acc4fb0b71187630e84b713c218742ed8345096e285c7aa8a2f0aee256c9b38a2c9eab16847aa48d389ae288a30ec4d5146516de1908a06868b12d427684c1079a4be426188d319fe282c23a85b70c3a28bc4ad827f0b721cec39b87430d2e3b8c367834513e63f544ff8f5903de159410683d91ca90d1618d83451a7516de16c89f313c2256c2db8575145a075c8b385b90c721ac22dbc95b13e628bc2f281f10b4216dc39d86970e2608341ec855a8c3b33fc50585e10b4216dc39b8ee30c3a3e5c26d90eb13e51b6e02083870db602729e5c1dd0e2e3d4413b852ca7933ee48b791a0a78f13147a353c589b6140a8a5c2d922954f0e9b3898c96472c8c26a8b2a8ce311143385143830a06b24ddc1451ddd1ff60a187fc8e570a3439542e18c52189417046478c8e450c4dd53c194e64efe1c28a74a287450c323837f135d191e3239142a77b18a48d653bb8b3a4b229dcc2d506b51bf626486fd0dda1b7434283bb016e02c40d6539388a213dc1dd939309913e961ef87791f4a4e827b8c1451dde3dc482a466381ee198a9dbc17d00a205ea7bdc08f1ef54ed6109929ca76713942848459095945662c5915905dd369627193108a5f075c29782a6990f367464382091b494ec625484cca34b013404145ab8b4216ac5c34e37a1c2152a704c7171ea246942964ce19c6e38241048ce09fb33f642fb53af8bd6181a971c31102f5496e97182a08a5f45bc2975185a4b616ca71fc30b05f925168c285b2927b251449e4d019c7e34029d6c30706b539063148e4099a337fc1ee8cd0a7571654246483d8a2620f26b2c0f31e0932266b28c88a753057417684d30806484a957c22b20660a828fcc5930a993fbe07d8feea3eb0dec201936096d3084c8fa46f38616) (ReplayFast.packedGroup 6 0x493c7df8fb713de042c0ae92e2a7df31fc55593b915f14fb63148404990b072c64253eb8e9a136c35e8fb1255b057426747318e624ab29f4ca4926e225fa964c4df0b59330e56384bf11e5225e8b088970b5931fe9158ab924560c8457c458f9aee330c09e8dc2844744fc11145318a2a1afc36086ff0d4e1c9c2988c7f0832163a908c5d71de13c9e90889b49b43144c2ee8f269a971c5438692c8990b0dec8954437886e128a19dc33b190a36840a08d4a990b0cec64253e7851a4a429eed3dd12d54f963119218a7c7042c86253e189ae2daa5edc2130b362f6c94e53df9dfe0eba9eec1dd12b14f6e89f9394a7b329dc26b8a72a72b0c449ca53c3961a2e1459d93c3159540be817824ca7af03bc03f41038b0a316200ac0150205326e00a8c9aa4ff005493f507b802a41ea475c01511d5044e00a81129f8700547e14439802a10e2387c0150e1d225e00a88969c6f005471b43b9802a0ee2813c015204d3e2e00a8f8a9037005440d4333802a0cca7b9c0151ee546d600a91b49b8b00546e25279802a49e2870c01521c148de00a92369d23005474852a5802a4a929aec01526b921ae00a886aa68300549a04d15802a345298dc015263541de00a9076a573005495c52f7802a4bda23dc01508f54a3e00a928ea4ab005492a5025802a409282ec01520b9141600a8504a32300548c8500d802a4032885c01522153c3e00a8f0ea0eb005483a502b802a40aa80cc0152031036600a80d888ff005423f4033802a00ca391c72d0e4542168d0916506f6072c8424923870a248a9e9d1ff10e54f1626a8b38a7870c549dcc5df0c6d4ebe9e18a58a733165480e53958b2a02b41295085a4324d8495580f321094d8e185935f82d60c024a2c945068d4d56185831113f9221e15c81be83fb07f4443532b8516042c7dd53118c520c3c1b04d41821a3502981c4db0b59321e0f881ae98e731cc64352e98b3616ca6a1c30b1a854b9e2c9936ca33b137c8ce52c58bba4b127bac4db1ee909de38b8f5104ee3182962c59b0cbd433614590cca5570c44056859504a9447e18885931f95005600a84df223d4a8e0c481ac8c0b179c3024dcb8bbe197a64fc059193d1ab62e785cd0ae21ab46e5454b8af64b142bd86010b96152a7fbcff70b6149fe2ea927f1d21040e2eb8102a53712dc4f0463b8302185421f45598ab218ea76cc12d02ad374e6e985011db148960a89224a4934a8c5f752258c26060290fc4d916e11b4e20f8041079e0d947d786d30711475e8eb812699cf02240478ce69e373c6c6bd521586120bf27c9c36500ca114c7c9438b893e01141c55209808a0d949af51d788a64e628dfc05303d146be7ab918d9d72133264dc0951935460606080d509213fde20985889dcb0c1c17e4ee19dc23b947cb4f0d9fee3c3288cc4bb096e28626e7d1191b9e13d46e8515da196266a8a7c95d09aa256a88cc4f71ba1154e75785531c55403e0798490998f260c4c484b713011e2e663900f0f153f067e0820e9fc73f8c6df511383963ed2875c1d70e5536666cc871e896b12d48759113151912d646f88e5096a238a875c4c3097229d2866c5df1f7541f625192a121d60db498c507b894a4a84089836d094541c69b3899ea00b14748fc4fff89ce4dfa632c13f18c93f1e7e383369fef4c644504103820623aa7e1d345229d3e9606e915c9ebb03c49ca4f5586264e1a7a2c4d7128d3c5e0eb91fc9e130a348fe4ecf962a12dc58b4ec586323472761c10d1a69203626d8121101901b635e806d2665096e12f825b1c1538ce28e85829bff17342e4939a82370c847a041138226046c019474183061d023fec1830ff936c601e8fa49af704fc9954cd1830a3fda667c5d7211d0066016801899930c3c7194cc788964852554c2d9275d2a962229070954303bc7e14a9b81e641f2549c0dd1eb92a2601b918c88c7118c7fc401f8056007a53ecd7b0b0903461e780d094df03d47ff4a63861a4d5200cc0191e2d294e3079334827304ec09c401f802e007a4f4cdb104f909261f3824891d7015c7a2474181be06b2388c45726051c3e0cb910a86970d2c83d456d8ada37fc1ec83d507a233222b6c56d0e1e0f7c1ed8cce8e1f3b0c1f08cc68adb33447624439823a04541dc43998b2212041cd843885af09cc10241a38ada0e6416b81a315522a6c53781a7098a3a62311c46b0b71140e1208f5e85af0e6454d84d51526135c54486b914fa298c5528f3d11d611d416b81a314de188c28184db0c3627a486f8ecf066a3a2a281c3991536135454984d715121ae453e81a314de3cf447581a708ea0b5c28191190e1d188e1cc8a9b034629bc0d384d71512188c2d88a530e8227a438893c494c70e6454d8475034629bc2d085e109260d1426d831924111fee8ff81c68fef0e8c92442d78bd2174c1cc8a9b0fee1fec8028a6311d612e454986b9094a128c54490d506f60e7c2398aa105ae2a941e28579096209d430380ff056e4892531d00507322a6c5318f09154a17847aa500587322a6c53e84c30adb15b44754a63834629bc16c8ece93d30e6454d87f70ff6135454985d7099a4c241d2840b235d25de294857e83470e6454d81a3230229f44bb91bf152525de0d18399153612dc25c9004834727a44bb8aa923ae0e6454d87f70ff6068c7a3874d0d7a433453184cd2612))) (q (q (ReplayFast.packedGroup 6 0xa4c18a82af027e436209dcf37027643ea48ac5df122a246e2fb874b1dc6436a48ac91d122a35d44804915923a0f9448a8917096e21c448c4915923a177c2fb87530c72246c60189150b3a45fc86a89129237128c91c891a923b177c1f284bf123a24c44c38a6915f63eec2fb832102763d3a4c3c91d07ca131c2ef89870bee177c3a58ee321aa31fc42f4987923a177c2fb923b0e963b8c55f49318516295a48ec3e5097e177c4c389db14d224c42fb87530e4239cc5a792c7238224724edc98707ca131c2ef89db0bee1d4c390801f21aa4704a188b3c93b70c442ef89da930f0f9425f899f07ca131c18885df133a43544c349db860a261e2fb923b13b6128a1f2c87d07ca261c56088fd156a27e4a2781a2956b21f41f28ac1250e505455a5287861221f41f281a3250e2b8426c8ad928a705ac84c528790fa0f9456088fd0bf61d5c3679453068e069c9438ae8a8a721f41f2898726ce2bba1f2c87d07ca220e9dc891e87cb0f942ef85f50eae1b3c44143e590fa26942ef85f50ea61ba43a68f5128a6068c7e98f3716a6042c25390ff06f60e745a483e5167d514e4d285df0bea1d347a88b5f034651460eb9166a89f17ec3ab86cf0ea61a641a381cf041e050c7495287a1be1c742709286a89b260c26a8980a8971474667544992e213544b749a1934213544cf5447a4b2267a963c577258d508e23893d8a7d74fac3a643e580e611c41f2501384a6404c12a52fb962a11cc58e52f9a38a4afe8d48180a4f743fc87b8b5d823a045487049db908e1d2c771874d0e5a466c1c7839f16ba4a3c93d495792ae268c0e989da8ec3187485184df20861d8292bc4d524ad4a965c984d7175d295e1498a56a3e32d3c505917714d10f4e1e98cc09f3b293456e924f13e52e365c685151f3a478e0e5918b86f633b289dc82523e13c3628e8f0c816b0c348f14009816a00225e9c3cd17a5235607388d48ce3038c3385025a2324092853c577257d14962bb918a83fb2094853402f8a4a07f200cc02f0031446628f942299cf022c673486b904a21aa281c5e90a053dce0488f728e0b063c382466384ce44ea059c1470cc50026059800883f308240fc4005831e001246ac44511a940c688c92f89b8b40c46e25293a5264a92676d39519da4d8288cd2fb223213045154931926212fc25d89129263245c2638b368967428c75c84b28b870e0c1c089308933145489484990b85511641290269e872b7426a8ae4946b3d0c51a4dcb805e0f1c6ec4abf957e372aa21c8971e7a0b8aa20c11925c5148e5708a4d13e64dd455743c189aa271a1bcc52307820e341bc4ee18b3a3b82a1fd33d12e15036a0689bf09ae26daa1eca8709b22a42a1dc16b0f8d12ce26f84b2850f08fc1434d9b8c52366a56dcadb096e131447b541b949e12dc52652c7878a4d1428e92c7231535ae6b58141196d2bb62ef85dd15d91ab62e486aca8232d5c26a8b4e972f506c8704adb91f212fc56d42cd971e0b345cb491d96a212fc48e52cf95ce12dc56f4dbb9b7650428cdcf3d15ab17b41e28275094923c68cd92ce919f233c4784ad395a62b5426c8adaa8732ba426a8ae095a7135c26a8ad28967187498484b2a86f04ac32d51f186164a3c8f848cf923e233c5b48900a31717b48c5543596fa135c5b643058be60c12a19c595251550c628e85ed23ee128c1cb927ea85f0094691542d8a3a5072a15c5d7204d50a62ed861ea7a3136c9e845d982ba026472244ef89de176249dc4c7097624eaa13c397257150961889174a8470e547f05421a6ba0c341ae541fa1c246aa71bc115023a38daa03c397280d50761d18fe0a7fb13544d651b38baa46ac29093408b1b084c9ba91b30b192eb63148ef09733428c75c93fc97232e445cc84d917593cce26d8f32a0cf043425f90669f87336c30692c10a1e142c1f381d8869f164c7e1434986920d3aa03c51d0752501aa0dc115094d506652e831914d5031e2f880c6a82f4bdc6a2454fa34a4d4c2a74f0d8a3e3c32a0acf4728271d5c3678fd49723135426b8b90a14f129485384a2a823250c25b893aa81f0e3c95c4f4b861e3d2a166c4d917550806166820082b3055c0ac81170101503626a84d91371502e2eb85d0a81347dc01954078bae49e2a02c31104a5500e21c84a4a80347dc1d784a2a7ff11fc28753fd89be465a9d6c3272759429e1c7811298470b5444b440d89c2133461190fd081a429a9fdc3131a8542161d2811500652e3e26b84d5171d372e42f8b5e8de32b2426a8ac6860b0c146e58f2727aa071a182c3370ea618e43a6872d0e2e4fa47938dcb060a421424a86f127f202b462846f18bb6167489491650b62225402386f0a7f32dfc26b8b6ea10b2d9c8428b7f09aa2dda182d265060a4d9c4d953f785c63aa29fac59d25314fa619b87530c722edc5c14dcba7d24ee459f859d1b954fce79b81a2a7d73d4491784a4a7730c6c9dc53e98bb6197c2ce8acea787137c25753af9e6e299a956c2e3112d3d8618890989a8312fc6a04f279ec22e145688a7f16260bc43558f2685e30c8477186bb1e82136c95682f09ec34f0c9d78f6127d20c8419b93eb0f914fc626b8ac89ec30c3c5658a7906423d8431e8fbea75f4ebc58653ef9616135c58353c398fe4f0c19b874d0d7a4fbc9f882f102ba1f2426d84cea7e30cdc3a686bd1492) (ReplayFast.packedGroup 6 0x169c43f4cc399aa13542ce8cc299ab167475d494da5060c6418d8aae8b5f3b742d74835929a20d44a54ccd9ad63a2a430d31910c1331e082904505fd330e2d08bc2997f05246de4cbb8bc23c42656c4a306da5002601d007201d2eae4448eae972f3fd43284b4583e62e5a1e5d31907962d142574b978eaa3aba356c3c70d592e3e287850b171b03cc5abc45b09192d362f68f2304e92c5658a8b4d07be0f6c66c4b4d999a0f847654b4581aa410a110c1572389072611081c8962b3b3476b83dd19b916be5b8847317010a0e14185ae95bf2b7c64c46058c4e1812579ce2702823572573cea51d2a107c68445af9d3616bc65f4adf9c420f5c7124ac19c2e48046f24abf80b20ec255ecdd719e608a47054235846a4b0a2c3cca319be161c66a4ab581e6427a52dd35d049528467528cc107ba3a521a2c59d06890a0e1418cbd07aa32ea141c3d9050528361d18488934b330475283d71d39260e1b0835b218609a484e49339062247625285e909460fa413a491b8be204b49e1481fa1c2505a40ec3a921c5205688d83a3172d204625190a309be3cd428447f78e2e1cb48d0893311291bc61b4836f09a5167e8728523877249e223bd2ab272a09949cd4317a32a3ccc8f941cda80648fa09dcb45070a2d32009c013039a04ec23b85db09da207440f8ac1026a0cdc3a987570c721b3c2d985b9068e16942d1831688ef004c0e6813b1e7a50e20e6c1cd066e1d4c3a586391dc6167448e928088db137c48d90a2862f039c5088636839b26940e68013027617cc18b8f3d24d63d4c96292ce862f26940e68013027617ec3a68f510fee11b40e3831708ee13545064477949a3ed45574317802607344d287f7027611b40e385fb0e9a1af47a88135062e135452789f5039e260a18bc9f315762934557852303b60a347dc821305de03dc18b446d826a17ec3ab86cf0ea618e49f2839b0f3616cc378846d08ee167c23a8abd102a20441a383411423061c7bc47f78fee04ea506ca4f1f6a2ac24d2c013027626945068f3d1e86506c7ce9257249528364d2801302763cf47a18f9d0a2a495c6cb4317821e0c5c33049a5839a004c09d85f3134a3cf47a1941b26ce331a4d2cf3d0bf61d3439687171e8614546cb91e323410736009813b1e7a2b4a009d3b90026068c14585df0bee1d347a881cd142249bc4d2487fa54a136443f49db812a02448ab41cda772073248cc16b06ed21fe26a8b9a839b004c2ef81cd002604ec79e8b5309b22d223a3cb5309aa2d620e6c1cd2189004e7b680128cef0254048825287cb072c39440f9951e135454b401393b604ec79e80130bbe17dc3a68f5101f213545358677141903e62ef85f70e9a3d44505867714d1004e4ed85f31232276c09d8f3d01f2177c09a85f70e9a1cb400987471dd22e32009ca690516177c2fb874b0d6a21fc3a68f5114d22d3c5a68fbb22ce004c1f24a238a2a44a48f191648e8f13545ab4497892e1d1a4f0d0a309be4e9c28440f981f2276e2ef85f70e963b8c3a986390b3a3f2448ed3d10b61246e75c8f8681f303e448e85df0276071c79e891b0bee1d3435e8a2313b613644f08a2493b728ac65689da9447177c2fb874d0d7a12dc26b8a2313c332b476740f9827604d448e8f3d01f217cc48c40f98bbe17dc3a68f5113c223c407c8f37093a2eaa4f0c8f101f22e3a48ecee1123704ec79e8915922a135426c8b449233164c18885d52069245698f8b4c91fb278426a89e291f33414854825491ef135c58a48f58b064d12467ca5b09aa2972441c59d22fd21e62c887a923cd1d861908df08cef49644d046618cee19821f2c5df0bea1d343968f51171a13548f84369a626133a09dc3e502760da447e84c7097e2b3c57084a315aa43541bd8af301362bba1b4c13b11060f9426284bf02760da45a98baf123a21c459043698276177c25281cda656068a09dc3e5027607341b488f7097623cc56d84d911ea12ce26f904686d304ec0e683e506d2129486a84a311e60e5c260876111f10da609d81cd11f61294251836911b507361f284bf098e04ec0e68adb198621e44678adf0bda3d4c25948cf866e1d3439691950806428a43cc13b15ba29349b38980839b0f9409d84c7098a073443c90d5094a29240858fbf10e22aaa43cd0d5159107361f2813b098e13140e684a50216128c1bd887914a23efc4388ab290f3176c894436982160dec6f641cd95ca2b2456a84a310f22b9a09dc5df123604ec1b483e5039a245419b874d0d7a21c4467413b922a0da448c83e5123a177c2fb874b0d6a1d347a88873097e04ea4edc1c7163924661f284bf06d224542ef8a0b0bee1d347a8944714d10da648c83690bbe17dc3a687531ea218e486a924d094a042c79b88e1269a237a48cc3690bbe17dc3a687171ea21294251810b06f63cdc4ed43698bbe246c1b483e5098e177c25290d5021617dc3a68f51275d0da62ef83690bee1d2c771874d1ea21c5c1f284c7094612941bd810b23423cdc53c8ad51f2e169c54f43698bbe17dc3a68f510e2e128c252837b0216468479b8a6c839b245c25b891881f3177c2fb874d1ea23cdc394874b0d6a0a2c43f8013808617dc3a6872d0a2a431c89481cd0e8e03e41b4801320a9295e47184b711c9276e8d088e6930f177c498d3eb0bed04ee09d8a5a923b177c2fb874b0d6a)) (q (ReplayFast.packedGroup 6 0xb4159827104a6147460991f9072e3adc97b944a84e30cf41598271056b2094a0384a284e30acc15a8f2304e20cf215ac2b5056611b429d42b585660e8419e802d0bde0ad40e38ecf09b23b721d0c2b3067a00b428e85d50bf61d4c31c91ab052a2e645b3887f0b3a45fc76e42c19a2a1332159c2b305810e460e78dda85830cf41608019104a0af425142c187220b042fd875319861cf2160c2c124c50e465cc833c8697168432f42c199aa12ec3aa42b58aee3f0a016c02d056743541294271904a09c2129c33d1732094a138c3a10722260a129d26510fd07b62a683f70a9100b6138833d0be607b418782c1056a164c13d901722e21d841a583a9072e094c0488237257200b415942b584e207b4160833d0baa14ec15a8783094617c425283a9072e045497b8eba8a7749947b142c18f122e342d640c7872e031c15ec3a9072e207a0f6c33d03da0c3c15e8593049a095404a80a717360e5c95c92f70a42351215ec271067a17cc15a82bd0f06128c25283a9072e045440f42bd85820af215ac2d502323d2c901815a83db09c419e85f303da164c1868255056a332405380810ec107b6138833d0be60ad47b18b732062071c64082d51056084c0f68e38856b4fb42d6831309b61f22138c33d0be60ad44c7827085671edc01993650a76160a129c59304f2094c15985831eed263e2c99017072e0ea41a585d5003220943db9279149509c615a8271067a45244c783970945263e40e8983a5ee46ca15ac98320d60ad24c1c2b504e22ad43c442b590fa21fa159c593061a094c04a851d23f217bc609839725ee502a138c33d0baa260c28e830f0566164c126825523f245cc0538271072e505a138c5ef25760eb41b68ebd1afa09c42b942b3861e17cc15982b525ae405a15ac33d13060ad41aec825280d0ace19e8983056a17cc4129407202e183418785ef0a3a17541ae82b30ba10b062f7851d26224fb4159940a856b0c3c2f982b5202e18341b085f3067a260c15a901705821834a0682d5061e0d7415c8ac124064afa160d31127da0acc8aa42b593060cf428e85d5056a0c3c2f78357131e0604160935a931f451402a90ab075a0db49b442c19e524aec18785ef0302045c2e893591a2a0b041b684cd1f5a15ca15ac5d5067a260c794830f0a3a0b5494b81810bde451402a90ab075a424c1b682b50ae514ee14b9122857b0c3c314931122c24fb415982bd0b06263c29d8e37094d14ee2ea853b0ba1292e2c19364931f175430b49838be6160c73e486b864e09ba432c12f23391d865b982d510c917d6314830f13050cf619e85f30bea004c4c794430ec20d2c435833713eb1d347a888508697164c18785d50695263e19e898f0ec2071c009830f10d60cdc3a68f510d7a3ee4085817b02ba27d426b8ad926ea27c24facae926ea27d24c7c5f30bea510c009486b955a135c55847619496135c52745f5867a4994570434ba6da42b45cd839707524ae410c824d06964a4a19ecf970032004c1889175215a17d443587b723f23d3c1ce833d0bbe1d84498932e8ec3298c26b89bd0ec2263a435c59319920c440b5837710d647e27cbcf4f0bea0cf42ef85f70e9a3d447cb84a702163cdca1f4f978bbe071c2fb87530c721d3435e86f102ba3ec44cc898f27ea264a7a7c5f5067a5032512c4d7131d17d62ea8a250be928e660994268beb17d419e80131e9e28e400988970bbe17cc17185f71e7a1d347a886bd1eda3b3424e8f369b8b25a47ea89668beb17542fa8a258b2628922fac5f5285e3db22fac5df0bea004c1878f4f14721d347b686bd1ea23cdc085817b02ba3ec419e9324973747e45aecb5d094d0cf619e89871ed9298e2ef8a63162e1d845cd4a638f36197c23889e18b3a2dfa3dbc5930a4243840538a62867b3db44f08dc5002617cc19e85df0bee1d3435e87b702164b8c0ae8fb10bee1d2c77187530c7221fc940859d0b624bec27884d9162d0cf62c98cc9062205ac19e901710d7327c4354dc58b261754512cf1d002527867b685df22da2784469c8d309b228924f0cf6d0bbe17dc3a68f5100263cdc08589e1268d28e60e3830f02d621149db91170f11289626a8a24946328c426a8a38867b0064412816b06ee47e41d083912322437c6e2928f0432067c194833c9edb49940d14f4f8baa2eb2791c5772581323e64786b09e23164c12a4f058b2617549de4ee989e216c239ac7351f493b860cc80d89d2317b47484edd8bf61d5c367926516923f5458c4ecf8bf61d5c3678ecf1faa3b5e9328b529d9f49945904ecd9302256c4c88b69138527a610f834d05f9064e0c989e89d9711ec21f4ebba1c21742243c04b090d3ade04a8091017a03248ad4eb5805200ac2934eb384724fb2758c47311753a6e11692e1068108ae970822a9a97352c8b24a2b872a21e21c6c38d1e09234e4698a2a9ce72c9c143c7031651014e02982869aab13146aa4e17897e2422570cae109b22b62391d1950e464702381d1e90e064702243c4871efd1fde23587f69be313545924ded95fa135457d4d9789b22c726a7d2471f41322e07d870498f3322c0a4813f18f1322e64581411a9d24a66d280d8924b16744a74923924a248c4944d7587e6143a5abcb570a1535ce75a8d731d660f547584d7387a20f6c75b4d6b9d5236f409f8d7299bf035c81b4cd99722) (ReplayFast.packedGroup 6 0x2b6c0828178963b0fdc9a94ae39d82051469b4adb95b604dc09f8d3495b7344c0a28d7694af398c0a28dac940b15d49b249bf945a47bc54749899cde4f7249fcae309aa2baa49eca051da924e6056843d21fe301c842485983a62622262c62921cd12de0ee828d0a2a05749ba923d0d7d125e46c8213122100b69648a572592125c56d84b7066e1d347a885f3005a216498384c4805b4b2424b8adb096e24e46dd893d163a3efc3d1810b03964314016493d8baa4b2424b8adb066e1d2c77187530e4217c414a91ab22aa14449be893c92734dc4262d2df1639125e9648a5707ca125a25bc4b7098a12fc4df4497855202846dd85d50bbe24e42f987b70b220e6c7a982e314ae153449e828b0a22172c2fb82030e9a1d4c3908497098a12fc5d791c1137d125e2ef84b703e21c0c70f8497127d12de45e84b7117d1d7622184130eb904e66368d0f18ca04e40a28c7098cb343c6328c668b1f31e42c74f7d81ae40024d8c99d1fc626c27bbc3a323cd3dce9bd88d88e8b1d142b94f5b88d24082301c5750c053d3e18892529e970e745ae85469e53164c8094f23a68a00cc0f090248a43164c29081df0a99124e26d84929e3b13645dc4b79a43e2de25cdc3a317353bb606384a28227044c290941c8227446408990fe856b128c15a80c69c0b3d1c3a6872d0d7a381271bce3720f93816702859d09b61632774c5d7243a498276ec53716b93b3e53681a711cd3b360f988891d013af62bf8de69d6709fc2c28de693972eec26a8bc6938b272c26a89c49cdf075c0e989dc9cdb14542ce8848904315548fa88209c7316746a54dcf8346075c6e74def8a52156426a8e3903a637ba71cd14f03ae23f271bd24520f5385e14b8d549bdf07744b74dcf834607744b04853917e22e442988c4919322ec1c288bc916322c445781d71191176635886ab0d4e1aec11985d91f6d36862448ec890d7094412a81b910d5367e306861506c1355637587f69a2f047464f84a68dd70474375432d861e0cb41ad4d15978a135c5d34cf587062a02645c59d1eb6187a609c4a1074a4ae25cbca9d09aa2a525adcb5509aa2d6a08bc30f022d28167cc922690a711d442948b183ba22c24abc52912ad27e62ce81a28a63084c298937492473414040804f087d0866078843e8047086401143a187425032137c26f1afa0b2a3fbd40f09450ec61d88abf25d917067a886bd0e6113460508012815302a46f74355815a0c44862835502f911b62ce885f068a1fdc3b14197832e067c0be842d09a1028649180a10bae17042ca8f1d124602842e083370e9a1c5c1879161218a11b4085811513f20dec1c991a100663d440d1879d03ae3ee40e59395043226624fcc0a11246170419b874d24324d8422b8403218a042c0568e4522c21cb44fc816326ba464c9558211039642fc3ce81a293f348649b084570d72403c24891932556030c7be45f588622eb22e0c5f30b8218a405085d712464f4c79e82e30be9170605081c7172e0cdc1bd874d0e2e468429981a32796075c50285c113f12e5e25180a088db0474976435582024a5a050c0a10b96171c491846d218a02b47228101012614a41aa816b08ed0d5601888ea8143248c23680ad1c8a02840cb8fb3232605ac86140a1924611b40568e4502d6248c23680ad0b2a431472281010126089c208830f067e17cc2948c13026a0d541ab82790d161a4c703857f1b7a3424746818701be2e5c05046938d260ccc7fd867e86ab02b472290c50b2a0c3c68b8c8b04f609e41aa8e6d096212bc0cc8465246d322e8c992ab037242ea609d343023e006c8094a8d9f66464a236d3d5182621f4236874d066d11b60e385290e2e1af48b2855908da12dc7664117822e4bb252bca57097e131454649239916248c3db4c8b8f6e072c2ed8c819dda14540d14031806239ba58ecd551c2e2c72398cfb90c7a3eda2e0c3370e961ad43a686bd0bb60c842e08da10e6241a2610c2472685090e7f5824302f5304e0d1924f14612ece0f287b6971b085c06c49238396492a0fec5d7248a07f22e0c5f7225214542e042c9852a502a100c2010591170e2e1892295d3174c6cf4ae1817a5082298c1dd0a612b6626d8dce937b03ac7b949b983ae1ca24bdc28b051a25ea2e0c74d0e960dec2e0485181324d1a3dbcf6d04a60cdc3a6871727aa1edc4de885109ae2b62428c3370e9a3d4438b89b910a2264c7698b28937b0cdc3a58ee30ea618e44de84d717422ad62ce8ee9250126f69328bbe8f6f4f5419b874d0e2e3db41298ae115d21edc4de81d70a66488c70447b7866e1d4c31c874d0e5a176c55a84d7066e1d343db89c895d30cdc3a58ee315d22e84965928095d3499426b8bbe95c34f547b68ae9066e1d345708b8d13792b8619b87530c721d3438b84d915c24fd419b874d09b2270c5c6c1d71c12042c9064ae984a60b32494d161081a24a24dcc71715c2136458b937113712b865d78ed3137d2b664de937103ae459458c49bda4ca26f255ac515131e44a2556cfb310891bce31486f314c70c9c75990c894970b549d649d399ea068a4c7c59d1fed260e9328bb28f6f075c0128e088f072a1426b8a968ec316848bf445588aa322a39ed16f241d14ee20e80e50db511b62ac81d303ae4a6a1d0c2cd26ce23c219ecc17184208245ef42b38346075c4e94253867a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ee0eb8fb521d61ac409d8639127127fe0eb89ff0b1223dc6a1831325b621fa500c8f103ae27fc96e887e91ef23dc6cb8b1691ef135447b49ff83ae16ec2de925a914b503456988a511e127568f58914927313c42dc48a583ae514490286b10e3614cc990813a90570c8418d8dec8ff3221436683408d271afc13586928d7f4aac8e191928d3728dc26a8a2e8bfb27fc26a8a008bb30e9c98d429183ca09fc6f3406ba4de0a9c14886cf0d360d041a3806b041d11ee0e787390e761d0c3518f510d2e1b3c119926f054e083c1a08347052201ae0a181871cee1354035439b94d21354535435599c2312c9a442d1a5ee0b42177c5d5211a431418890990202024c0568355218a0c4484c8101012602b417792ab04ca0c4484c839b0baa05ac9cd439ba18a0c4484c8101012617542e685cb1b9211ec81291f90bfa0e6c81385828b1b19fc81584cc88f7431418890990202024c05682ee86ab0bbc9ca4117815a045c8b090c50622426408082ef887a18ea08bc2ef22c217541888593272a2e6c862909902020d5408b90e10a9a0e6c1ca803327320714a22858286ab0c4484c80ad06aa14840b58f2885df458488c83111e4643140809098848b091459882ef038e08041778bc508f613545dc862b0ff111ee68a82ef848a21c459842aba18a042c8318fb8848b2a9c1008b6306320d0499486c91ea21af47dc9069021608440e58245272a29141098bce848b2e9c26c8d36840f0c640568fd50d923d4435e8fb91f123eda100c47b05de08042c68b31042e0c349af420188f6163459882ef061a07cc2ec80c101aa058c1228bc521322e9c24784730b1a2cc423d8163205208041038af5111238d475f82ab1b06067486f45d98b1a2cc417788a502d602d486f84e901b111ee2c68b3105de080457a831306520cac2f185d9179617542c98bcf1112217c3b38639175a2f1435f82111b9a11ec76f8b8888f7100c452847b25322e9a35fc58d16620bbc2c988a522f6036435f846121bd1afe2c6871d166111ee23d867e8bb3080457a85e306262a9c5e7885f0ec61c5c6bb458d8bb22ee4177858d0b2617544528bad127234522ecc2ef0b1a164c2ea830d1df635622c6cbcb179e080457a88890bc60c8430f87630d7a1cb444a840309a605747db8aa6890749640e78c8e85df2a9c2418a450b1a176435586bb090629145e7887305de2cc22ecc6bf179608048bb8af48b1b2e9c78e84830402510a241ca4504022bd45e781c7166222242f18a0e8403120c3148bc525be2cc42c68aa713aa080441583130bb22914601815d1f3e072c9558d14980751046b945d9851a073c1a8c5d924dd08064ea8aa725be2cc41008279148a25dc5e7420189060d442c682d50401120e2c682d5061e0d846118bc5180634542418d7389aa2ee2601cbc51712160c23a8c431d4a300c84684889847308c2c6c58d17724b246acc4d5178916366ac8d73148a4b7c5988aa71f721aac35d8ee30d621c9c5e788890426163426d90d09ae735cc6ac92df16622a9c7dc86b10e36229468a893917962f3c6bbced313a935ce5538d591ae62f2c5e78515279e27526b9caa7179e35dc52285931ae535de96f8b311f723ce41774d738bae2eb26acc10b26f234de2528bb89a6b0c6474d46bf954e18a45e7926916620a3417786bf1e6249bc4ea42ef851a084c9ba82ef02ba0c4c69a4245a7da09145534d35a7da0916187817b021605f40758099276e18a41228a45015e439c5e581dd191e0a9a122d3ed061e05f4314823f048a50944ea8bcb0afe075c60b8bac9a6317542e84d279b9e468c4c44c2198420792286c31b12fd11a619984690a19343e8908d0f2196490c4f54d1385de1b0c3b4925d22b1343e4e890cb148128ae2f98a2b04a51ab6356908e9a07067c8854cef8bce49da63cc5d5283d294e0e592671d25141e1449214884f428c26f8a53084e141a638cb8f27d9180e2f3860298cf17a41e5c4a3094a0e5c1e5827498cb15d44184c578b422e22571c1cb0f6d2b6e0f8936f24b1295e9e58bd88b13075c99444158b6a10542c44a0f96d20c8462b49a383ae08b43528f310dfe49bc2df8c6092ef073c99c9033260d215e5a0831916251fde42b8a668c7707840ef80328b6f0b742f582e68a9716dc4fd4389a63604ca078c41f079e193c36b86e106ca3ebc1c4855112ed013609a903f009a18ec0788e8b028a34c48d4854b0eb118ee02681351efe012c69881451d15152e1f88b1d1d16340c7448e8302a63a12026c04d026a152c2bc91a9010a03bc52b8d268a97399483f8ae2809b04d481f8adb0bd63d2431d80851efe413c027804d1c76152c3008f5d07e2143c6338a0f0622060231dcadb1e9217ac2e98135207e02f407780f10c761804306860f0c4a38ec63691a900963d2c3fb8f1504aa268c0d389571bf214046fd49a38ab237f231dc13515b602f4062903f01e2319406080c31e9217fc58e863b0af6268c2518c6c941f283c0d3855898db06040be81011ab1283e0f2895718cd268e18893ff03ca319c2ac81a712af255c4d18a6d039e283a633cdf91bee33bc6fa81531bf518ee0788135163a35cc28780f1207e46a431d84a716cd31962f58c650c020fc49bb808298cb40fc3078e3b02fa46a408083eb0946356256dc135207e2b6c83f82dd180f189c2024adb826a) (ReplayFast.packedGroup 6 0x1bc0538227038e09bc0b29449249e1e8c1e089be84df03e403780a7044e071c19b874d1ea20e847b640f981f20cb428e85d5104a0c3c053822704de3bdc7eb931a84df0cb428e8f530b22175407c882500de153451585d881f301bc050826f01f210047a140f980de0cb40538227038e17cc7a984fd09e203e41c6926b1c0913c60538227038e01bc2ef84f10e5217dc0e7874d0d7a2da40b244fd84de01bc09d9169287109be03780a1065a029c1378f530b3a068ca1c8f63214a073c0b4426f8b3a09ba278c0a7044e071c46783210526068c204c21306b110060538227038e13f4190806f28521d8c13786bd16d10e860539367260e13f2196ccc324c601be0378b9700de23c418788670b220cb403780a703460e8426a897101522a5a1d0ca8f015225ba1c6ca4f09aa2932196c06f014e089c0e388ce80df0c3c053822700de1754196838d0c4e40e40e388f6871b029c11381c716450cb6037832d1396029c037832d12ee2712196c5d5061e029c313903910fe25dca06406f80de0cb21acc59d1a250cb613780a7044e071c27e897707822702137d2eb177d05a64e484d5138505964c984d51321045e99c916b0d4901be05381dd044e01bc0e38b231e12272a037c0a7044e071c0ee81171e9201bc8b2871f0d6605948b3944c82cb029c0ee92a70d5203e2037c0a703ba04eca1c816509aa2f0c4e492590d621cac34c863906f60e0c10785b916fe01bc23585790801059609d80a703ba2ebc4e1925909061ac4395871b0d3218e4296820f0b72145c23a853a8277029c11381c7164213545944117814e077442640f9955e135455840a983a61aa2053c0f9014e4b7c09d84f10b2a045c1d0882502d2182c2e285c704de0b540b2919325561afc6be81b903d202a41968a7d19863172196c5c71c0d05960568595061e09ec13c9099268605942c684091ccd09be0568595061e0cb413790af26b909be435835882d3209407c80a725be04ec27880ad0b2a045c1878521071a173c2e584771e2a09bc8c982791c8a16340b48fd70b3e43021c6c13b215e029c278813b0b2a02b407c8521104a4b7c349811707420e3420585f10c3a4c6c23b935d0152464c6be8e0714fa330c757452185aa33147a7438d81f213c409d80a726c219fc41292df099a49449ae85f12356464c955913f1bfe016c061838d0b4d03e61d080a701f2028449f85e3139617f459183210a4205747d886c30ed2217a2fec16b0a4304ec27880a7061e426207cc0a7027613c408b80f91e8513f66f88b1e81f30e84053813b09e2045c77590c50216433407c44f1874213c49328a3087430e8409d80a70c4e174c1879039146a1fec2fe8a3111fa0a346f791fc874304ec9cc80a68277029c46984fb15a60c3c1d0862722ea0b3443f813b281913ee7a483a1a1de13f43a68f51074223dc4788ae31f690e8696f80a115a60b34129820783961ca447840a7814e081c87784fb09fa1d2c77183a11a860c4c43f85db10bd0e8610388f7014e081c27e83a10e9913f619b90ee82ff05fc108900287433d4487788f11f6a072c12983a089f7081c053801321dd081e05384fb040e13542908b970d362c8c14684fd138a075c8fe8bba89f7081c053852109fa135427d8a6926ce2682103c0a70a422294103869b1655081e5ad8311040e2e5a452c521058222949328b58914b029c29084fd114a233c47cd36713252296a09833689fb0bbca0884fd05822c9454b8311040d13f626a88a489f713f427f84fb1d3113f63cd84fd2029229617789831dd520ae7dc86ab0d760a34188939504220bd40ae90988d370b048774315862a0aaa2d3d2d50065148605384f1038e17f499183190ebe167451844f19466135451d41d9851a0c642d3851b226645643b186bd27524c9a053c0a7264623f446981c70bfa07640e58def146a16441368ec50d3507660e393290bf9029e05382c1014e209417783110a4200c43cf84f1014e0bbc41285210f3e00c40e581d90ba6006c0de81bb1056330c98d8f4325de50e2415c5d328891c8e2f592408a43174c29041d9814e174c16081d90a4317a423b44f19fae00ca0ecc2a9058207640e584f11a9e1654177852128222d642f1846c8a4346e40d192f1152d13c646792051bd90b06188945283b3178c26a82c1055225342ca81d908da2d4a0ecc2a903b10b06177831128222c7c1038a8e83b313544a681af86821b3431c85b909e247aa09dd2a711e1029ea06813b059a164c0ec8ad3014e38045c881f1035e20ac38e887f08061c8a053c1d915a604ec1668521104a0b044529191014e0dc457442c183b22b4c16088a5a612136c4ea42c183b204ec1668521104a464416080a7875a4d64053938d13fd0b062e685d306de1c7477f41d982760b3429088250ba617ac45288f71272173c14c89ff0582076447842c1a84a164c700854719b207cc2bd85ff16ce12247538e9707b63aaa0ecc8250a4200cca128311058246441b684db16ce122447c81cb0a863ed43558ee31daa07645c848f98b2615242ff88f9050527fe18880a703c23ca249cc5d30bd62294290831113fe05a450089391d75148629093450af64aea500c1e11d7527fe2f585d306ee174249cc0a71e512296188816b052a00641bb8ebb03c2327c8fc413ba81a229450084db11e227fc09d90df1bd9)) (q (ReplayFast.packedGroup 6 0x2a4c0a986451c521a1c951403782d2362c0b98da7016e32640208e1f017e389c04980dd09da002c0008037031638841ec8a930c8a1a1c0d68779030e38a470e90751c19062e1f3912c806f00dc06e8c1b082210c404e8efd0ca238a4343877882d3369c05b8c99006e037404c80bf09da002c000815d0e8205f434286830c1e190c3268a93013a0f342088b570a1d03f67128c9901f30f8471340b79b4e03e471280bf0082387c05b80011c4e0264276800b0a12143c307817d01fa38841ea844502b3041c092c07d1ab9041e0c2914302b21a0207ec05907d612a407e811900fd03e605f80411c3e02dc00084ed00160fd40838ef51aba04646d391430d0a19bc07e80f88083010405bc0df1b4d010671380010316357402081251b1602fc276800b07be2a4c32286870e82369a020c18b1aba00046d380b71c420f4402084191c4601f464c8db10253132c71440418082002c0008249024b01f464c40b79b4e062c6ae8041017e13b400580b7082202743288687035a06240b440b79b4e024c02080bf09da002c0008125013a192c32886d10d0e06b405b8189030e38a470e846509961c3c7878e23231e04a2092c41f083238940928e22831702fc44b804100160be4371865104de34fc04e8e211c4a104420c8e23024a362c0c58fee824b116400084cb1c52369c6d8812509190be605f84ed00161a1c161d1431b4d09be1b283d1008213b400587dd0776389405b84531c5a369c6b6822715363832124ca9301ba420a0b4c4a91c51056636e866b0776003c7d1415381ce002c54986410c8a1934343911d0e820f0209dcfc5250902fe05f800481fb01640808159023d02fe00580fd1c4a389c05f813b02a60464493415381fa38940a98e26827700041ed83e11c3e326402c8080817f38ac1e68e2701fa389424a800b000204ec7108f3d094602fc64c8d5f0daa13240a9c5011b4d04ee1f484a281fb03f4251412587de326207ec0fd0002049422b848e824b04941e680fd000209247108e27092a388c09d8e2908b6123a09dc36b00164e4c6d34125891203f600080fd1c42116493e40fd81fa128a083c14b1de903f62128e231c4e1044000878b1c5604641ec80bf193103e68208d8a8017002c6d340eb88220eaa005c135000203f464c800b1aba04dc78c8d20818b107c36d400b801634840a28e26801703f464c807d0003369c07c8e25000238a4223800b01b6030427c818901d638740628d5d09ba1b1434481ad027e389a075c0011c52186c8558e2c818b041c0c482c30266137409a86c50d1206b205ec0fb1ab9000607c8e25017a387c07580c5193242cc31f86450dba19ac3438aa51c4212a47138d5d000238740c88da70a02354a062c0eb017a387c07c8e2501b603a40928cf31b4e38842548e271aba140406286510d0e450a075c0eb1b4e049471084a91c4e04fc6ae4125817a387c0748cf3008203e4712841f154a1b7c326843a81d702f470f80f91c4a32640758e211c4e054c19640eb89522bca05ec0f91c4a02f42248445027638b205ece2701d602f464c81250292369a05ec00b0b9a02f4027816909620db494792f71ecd05a60748cf3009e002c2e6826f01f2389405e82c3020e12a46ec8e210296348401f90b91c460dbc9478f66824b03ac00580f91c4a32646d381251aba0b0c2548e211abe1a1c77781831b160be47b3412581f238946d3850104de036c9cf80019b4e0614005826f01f2389406d8cd1024a410415480011b16440c19f83a081d7369c70e8169030e03ac679826f01f2389401b8e270a024e8432286871aa50e8628081490c5e4e82005c32d0016369a1c6c4431c45002e0058c99006e389c1c6826f01f2389428093a102921904322864d0d0e1d046c58401082e0e82062c0f91a7e3892005c0e919e603e471280c51c3e107c0058e211c4e369c280838d04de036c69f86510ca61a1c37d8479016e3bbc09f84f189523572062c00b1c42031460d836d07d6334c715400b81d233cc713838d01f238940058e1f09e2104420b888b1c4513c607c8e25088a369c713826f11aa1be437b86e10c9a416c21dc0e919e6100606d809c8017369c0748cf301f2389420f800b11a90f066c583a18996388a1c6c0f91c4a38a41c684f51c4d0e3671480eb19e6369c0b4818901f23894223838d0e0e13721c6c03704de190c1c6439b8dc24e421c6d3a11c4d0cb667980eb81d63832137c0f91c4a389c1f08169993203bc706416587be0f6470f813b9c5615ac71040fd8292389a07cc0f31c19029e5f7861680df1454056843b08d62082002c0f9014e089c0e3806f0822001407e8ded027616742d9847b119d00160538227038e01bc002816481fb029c037826f000b268418c83410d921b3436386a30d7a1cb431c8ee302d2084c2ce933b24be0d6411790d10b6a03f4002426f84de0cb40538319262a068a196c0a7059b084c2ce831906b216f4938426f814e0b344bb826e859b01bc3a342718d923f52137c06f073501ae0e7874d0eae1a8c7a8806b046503e6053940d01f2073c47840f991e2029c037891501f22b4c103932911ed081e185829502d6350c181831304223a6a07cc0a700de2454a0692592372419435888f706261a9c185816b25e60c02037c0f900de029c113826f01422b4c166820704e109be27d80f981f2) (ReplayFast.packedGroup 6 0x854705405580be0f7c0718f6900f9014e01b8e2900a638348a6907480a7389c71480771c4600dc690800b0002389402080e70a0233cc0488f0f1c5a025c64c8039016e0f849d08e1f0c7e192402a869d0df6383407c80af226a014c1138e0b1bae06cc10a4097808233cc7138e251c5201dc71180371a4202fc71080971c3e104c09280c4812f38ac1fb8096818b104c3b940978082025a05fc0010122067c23280d904d2383204ece27006e0f341ea91c50326388204bcd0519e501de01b80fd19e601dc0248097013a387c21683eb01c102760628d8b025238a40c780371a4203dc713800b0cc2415204bc1291c52389c71080371a4203146c580f701fa33cc00580bf012e387a03bc1291c5203146c580fd19e6100c00080771c4a115c214809d1c424e2407d41298252387c6d380371a42389c0628d8b01ee002c82a866503063dc4712815f033a054a094c0fd012e33ca062c0c50251049636b86f911a903160928e251c4e002c27a8da70312039c0d686850dda052c70f82570189052e07384f5001606240d686850dda0f6c06240779932039403b412581fa33cc2658e290852115c7138da7081e13dc01b8d2100160d8c1b783731c3e388424f83d10df903f66d380fd1c5204942658d8a824b369c07e8e29006e34840208e2701ee060c0a9819d02be19940b486830cf2058207ec403024a00dc690803f1c4e002c00080df031213dc8378041035a10440ba86851c3e1b843f78e2107de03f2092cc9901ba01da07ec45f091902769c583ed1c5501de7138e23006e348464c80390016027471283e100ee191436a80c589ea00dc690800b093a132204ece271932000422b809d091e00dc69080390016031204ece27006e348464c803900160274062c411085210946798e1f07be092204ec4ed1c4e00dc6908c990072002c04e80750c8a1b5406291051c3d031600091cb1c55027664c8001013a472c3888e5d250a0f9c0298e2119e6052c0928d8a813b13b471380371a4200e40058e1f07be127c5f84041818a03f40628c99006e348404e80f71b16389401f800b0492105c71184cb1c5201046d340c5818a07ac000903b1c5507ae71581eb018a000478041eb8246326400580fd0eb5027606280371a4200fc00581ed06de095c04e8c9904922a4c3ad84110c82089c7b7810f092a09bc091805b03d60eb42a183fe84df00dc690803f001603140f68257013a326412484111d71048e1138099000238348978abc813b0314000938f013903861b78122813b38940628e2703da095c01b8d21007e002c04e841101c2043c3348701111638a427a84c881c307b4062836f013a1044027849504fa0eb204ece25018a07b407080371a4200fc005809d0c9e1994087849504de09f61fb8e2a83db389c0628e25006e348401f800b0002388c20b81ed193209f41e6917084fb031400580371a4200fc7128e271c46105c0f68c99000242e49c78e2083db0f8412440c59c4a387c06283db1c4d03167128e1f001600dc6908e27001f34fc327866501c2127c82a800f0189064e2548156812f00dc2528001006e09f402a842d06de0ecc79a8e251c4e025c8a282c31c5213d42238e290b2600dc690800b1836187498481930c7643846ae81ed02b60e22161c42d1115010627c804084fb129488a426fa22a33cc1b78e21006e348402783ad0822389c6d38c7d1f9a235212bc3cd06de000412b826f0e223892137c46b079a00dc9cb80fc84af0f34000842522e203f211fcd5d006e348417b866d0c9a106c63e417785ee35720b4c0371a4203dc0058e2702d2415464c81751c3d057e0008f8b08ae00dc690867b02be3834806826905d905d61b7804f07ea05d20b4c0371a42054c3bc8e29095238841ec87fc82a7060c01b8d2101ee3574537867b02c1052e2768da70112114403280371a42002c000818901be3de40d682570d0a3e2c337819504fa3572092c4ed01f700dc69080f708a21c1205fc7ef113e415205ec00b033a0b0c6ae40b7a1663f3c3ae407d807a4e8201bc00b016e387c03e8e25006e33cc6d381711b16060c05f84ed01ce06b4342864321663264341867900024184092407d816e387c01b8cf31b4e05c46c58183017e13b4005807d193200f407181ad0d0a190c03b83df1c4d01f601b8cf302e2362c0bb8051017e000403e845907de01fc0a58d5d091a03ec2768c1b085210d47118efd1c521134382407d806e33cc0bb8051017e000460d8e2100fa120421a807f1dfa052c256407d816e387c1b28e2700ca00dc67981711b16022c0bb8051017e000460d80af1c1a343411f91351dfa375c7058e29008e06cc3f786df0c5a01f405e40b7806e33cc6d381711b16060c05f8001016e10cc0c5815302b33b9c64c41539c4213b400580e3035a1a1432181531bae35c41ec8e2682a74e0470640b7806e33cc6d381711b16060c05f84ed0016389407381ad0d0a1a2432186fb016e054c64c8adf1ae203e46eb80531c19054e71280b71c4211146d380bf09da002c07380011c4e0f540ac40b7800202dc9c78c98816f00dc6798da702e2362c0c180bf09da002c71280e7035a1a2437d86850c8605dc00080b71ae2375c7c78fcb01f2014c72e83e9210d03e6208842d071a11e205bc0f91c4900de05f84ed016e32646d380371c4a03e4020c0dd0016))) (q (q (ReplayFast.packedGroup 6 0x4e840fc863f0cd601f42b08d7b1ad101f66bd8d5a80eb15442af8565196a07e470d4065879a01840a681350aa2019463a818523ae0f146554065829a04d41e68551274207e431f866b00ca01f403a856519a2356a03ec4531af642d46b04075a74218fc335807480cb19ac1e6814d07d2019403accd11ac5019636e8551272101862a881e51bb6329401d80e3274207e431f80010dba15842b28e5f27223952023c1e50552177c16f85f71bb6056c65287530eae255c085805f0076038c9d086390d9e433432183410fd6061c32f93a30b71010e02a8585079a15fc2a881e504fe0fdc1fc83f1008e0b7c1548042808f376c7298e591caa011c3698faf06ca33ec36f90592405010e02a858507ee00840f2827f02a2053c0218d571a22358424f84a7137d010e13f80550b0a0fc40a883f907ee15fc2a8802103ca01943a886750dce010c6ef8de31f5e3782021c7510cda3dbc07a81350042010c03040659a5234ac6968f1b1f5d0156010800303ca09fc6f38e5d05ce0b7c154806500aa01f46b3809702a201d4697409783ca397403e8d67030a379c0e882a9026a32cc0aa80e3023226fc25d8785226d01f615f814f269101d60e8813501ea1d443368f6f00c312740874055855239740f28de712be25cc0ed8055196605440a78d2f1ace1d440c2866f0d0a176c0304055855204d472e80e300aa01d46b380778c7e19ac668406584fe36ca030c9bb13b1015615482bf057638646508e64804309fc01082e71cb50086001805512ae04d42fd87570d9e0d1c01081870ea618e434c874d0d461e6c2d984ff0892098c0309107012e018c3f3930b0f41018607387c10f863de202ac1e504fe3792001c27f03ca343c7598ebd00c2019413f8ddb1bca0b7c15483cd0aa201dc4f5896314261f443e682770d2a1b2439c820f04160d1c1a085b30b72038c12f81870b464e8c02a868f000501de13f8ddb05be0aa41738135079a154403b89a714e24f2c03e86950e723e0410785b90c7e039485991870f6501de276813500ee1e9c4bc87ab2796295c3648739068e0d042dc85a50b46061c04bc0e71ef101f69e589a30d2a06d4105407789da04d403e93cb13461a54107808d00be01da03ecde5181e200479e8a9509b2127424d8a8b1a36377c1bc80590222148a03bd3cb14ae268c34a86c90e7209741078347068216e4072818708923de2032c1e51a1e09fc6ed82df14822a8c5b09329040e2cba030c27f03ca343c6ed82e71d660b7c75e81fd0009014e4bd82a2809f3dac5444049a6923d64740404586223c42020c0ef1cb900fe56c8dd31ba100de5618db4801b16847d3400ba1aa0012003d0d510620012000cda70002136c03b84cc800301dc71180371a4238a471380070896113c7108e2d0002002c64c8039274218fc33584a902ed002e71480771c46001c2258e210886389401b83ef001a387c25480371a42389c24f80771c46002c6ae815701ea471405b8cf28003389c01b8001079a059464c8e2b06fa12a400e815700fd00360c98ef4800f389c71480071c5a00340b28c99007e3894020809d19e500fe0038e2d1c4e00340b28c99007e3b9c70f403f800e38b4713800d02ca326471480771c460f44710809719e612a411f400d800e38b40298e1d030e389c71480771c46023c01b8d210002003464c803901c64e8402a86410c8a096c32686871c1a326c01f80bd033233cc2808d8b046e3894059901b1c3d00360038e2d00a638747148001183601f4024804504b6383464d800d273a38aa006c0371a4238a40038e2d0002014c70e807d0092011412d8c9b0332362c07b819d1aba061c713800b1c4a01042808f7119e6041c70f800d1c41012671480651c4201842784045800e38b40298e1d1c4e061c03b8e23011e195c32686550d0200fc679800b1dde0124712403f830e00dc690800b0082093c0d582271c1a0cfc54d400780a638740c38e2700ee388c04780371a42098c0038e1f008a33cc01f80df0082013c0ac805580be02fa027c0371a42011467980df00a6387413181871c4e38a403b8e23011e013c64c805f07b219647108a6f09e1013e1e6804519e6010401b8d2101be001c70f80531c3a098c0c38e2900ee388c0478001009e01fc0ab84a91c42019432b8e2b0c9a3c1c091824e808b001c70f8e271c52000460d8045079a031464c809d1c4a116c80d843300a9031600083e107b238947108433031501160298e1d04c6061c71380771c46023c01b8d21008a326402f803901c602fe7b493a0808b001c70f80531c3a098c7138e29006e000460d800d1c4201940228e2508b6406c21983f500ab0c449d58efd091501160c380771c46023c0059050801b0fac2548220800f014c70e8263030e389c03b8e23011e00dc690800b06f6127c02a8c99001a001c0328e21016e33cc04b80450826389425383ef10a9011603b8e2306ce00dc690804500160e1c36c8667021d02de20c8e76801b01dc711808f1c4e014c70e818704c6015464c80371a42003404b8cf301be10646058656812f0f34682400d80ee388c0478e2700a638740c3826300aa3264006807d81ce037c7128cf3009316a4715400d80ee388c047818704c6015464c8367006e348424f80450016196432b86650dae1a7c1c38411083233cc0249203044e4154706800d226a) (ReplayFast.packedGroup 6 0x220c54141ab800a063c0738a970b26067418686272515039e0ce80a1153a14a45278cff01ce29dc0d58a83284612241c081ad075612d476441ad833a189c28141ab833a189c2e9818f0b2a00148d684a3019e0dec19085e31915039e0ce80a1153a189c527903d12e22a642cd80e706f606620d4c6b900090676535819d149e47440d1419d834616740c78a6b24ca16cc8c28a9d0e720c4ca0c85d30e5a0c2414a82fd04224bd428891aa8333128c002419783ca379a0c7c1c7032e3db454e818f14d6278c4b881a3019e02a454b862718dd065e4b88a991eda2a740c78a6b13f2068c7a48a4f23821c4c39d85b2831f278c0d1818f15322f6c0e380ce831f068c4f189f912e21bd454b8f6d153a15d419f827f000a50b486a8a83091229dc2388e7881c3176c53b85f70ea618e417780e11505062e19b87530c7214742ea87e505de2a0c0d1888314ee15dc969834e830b0d2c54c4183866e1d3438b89d3000905fe75785531f4d05d68e2808526a608620b6cfc11f690596005816c819f264c0b280cf164905960b08165000e2caa0b2c00b02ca2972067c00b02c205d459580cf24ea05b20bbc1d7220214ca0bac00b156226e452e400b82d2002a017c4a50009002e0058b1714ba058400290d5164a264c0eb879d054e1ce435885b90e361074299400b82c200bc0058b24805f001452e817516560584416899303ae38240ea8739164e16cc60985790b3200ba0bac00502c205d486a8b2482eb23e452e4169804a00120b0c161000905960b28992825305a40ba8afd19fe3d24094417582ea0cfc0b6416182ea05dc59581691e7a04a62f48909105a264c0948161164d05de0ba8ab102d2493412981cb0e5229720bac169105a0ad20b4cb2514ba05a452e8005245a2ca20b2c5f302ca2c9c558851d000a0f94091416596560a1c5584161956215440b08e731655058655881611af22bf20b0c007161601cc00280070bd204d40b284a726a60582067c0cf132505be38b87391b2105b65588afd23a22ca2067cb2714ba47b4067416983ae264a0b2d0d5026a46a44c98b0b00e63d242f48161a49a2c5c558899321aa2c2c2eb882d02522c9c24481f108e2080c64e415f82be4434365872f0eca058418b8b0082c30d1c18b8b27034e24320afcaff12162c940d3859d1289056e5948b03121e2cb40d3910d0d960d1a0acc789175a34349f6415389a610ac378414b8bae0d2418984a50216128c9c3815d099e134c722836f085d04965b78b07142a25dc539409d813a27ea091d0f704a5043e3a58ee30ea618e455a40fd9dfe48ca07dc94309ae24d207cc0fd021e0494472862501f6239c41480f881f70494472810f21aa03ec926812311bd04962f4810f0ee20494470847301f2239c86a812911d217847bd84db1da212bc3d293b08253175c2ba8cef0a3a1804795862707520e5c93c82dc824b043c35c924d11be239c23a80f8824711c447041118f1216b42358492821f238c08784d911c1001e2bd8006821f03f42e980050c4a109a083c30b1f96071a07ecf6d11d903ee86a87710bd2128c41891f7072e14dc2ba927f11d2237465d83211dda236a07cc4a306f615540d140f78c4a4cd207ad4330009039e8be8877244d038644181a281bf42f42a440c5842634d2027c2a91d4a33047548d091c9200041f0804e817f0cac8ef40bd940e0c6450940b98436488205bc5d5212902ce44e896512a607744c2403d916200f2057cd0f1be502ae30b85c905f9027642c8af0812f1284a04406f8b3a1654037407d874e0e54185816b251e44ec052830319be065c8854077a83a0e8c88d8b5c80eb47146364065860e085c1948300803b0a5489890c902de05b410b8c790b2200741d380ab1b923c8c7658e3280c316442ea82ef038e2eb414e801280ab167473440519dd243da021c311015a05fc9ca4021935a12e44d5401184fe07940218ddb05ce09fc0f2804300a2000c0088eb31d7a00842ed912a8043493c01085191b51008609a8ddb05be0aa46f38c810b7614b438b87390b6616e40108c9107e2053c9a540518086079413f805500060044021924b03ca000c008804300a2475413f89e71bb63acc16f8fdb24c60f1409681ef0b322284703405585ce376a028d24b12a1011e79e80048087000c00892651b9d00862a8844901ca42d48598de10c7e15947c082611ba900460f2827f00223674001801112ae3f1c1a3401180aa1614010800303ca09fc00882e71bb600f425f8149137e32941fb84a2807b235c47381cf1181004602a8585079a15fc2a880210006079413f8043008e018416f8051192200f49d0863f0c821b747c0863100ca355c15f814d0576375468d8ddd04be07ec008838b1bbe0fcc1f48de30e7e3782032c3cd00ee4e8201ec03d0072377c68d83f307d205346f18de10ce2355a028c95700a207444af81db12e501461e680610aa201440aa82bf0576019407193a103f219043228d1f1c1e18c4343818700ea38541f983ed1c2248247094075826a3bba032c13518d2325c65381b1030e097c0fd868d0d2218c434380651dde32ba032c3cd07e60fb465492091955014603280db01ce037c07181a9195e317c2ac8051090202ba032c3cd00c205342a8806500ea01f463a8cb5195615846bd8c970ce619d40d886330dce02e40fd407d8aa2)) (q (ReplayFast.packedGroup 6 0x4d9c0d54047925a037c479859d0356011c46885b30e723d4492c80f881bf16740d5804711a207342d987390e2e1a8c7a8872d26d6039c06f892b1e5e244c07c81cf24de11ec11985bf2659037e02388d10b661d0c36787390e5a07349da929d120608447a4829512260d04024c3131c7d011e0e680470c4e0c348ba80f9039a06ac0738ed30e3e1acc7a4945111e5011e0d5804701ce16740ea40478622011c0e685750b261df47e581d10009011e0d58913039a174c023892b0a36166c2d987390e761c5c7a8872d0e26162c8e0821111e617ac07c8ed3230a039c18985930a9e01240e58fb50542141c48140498b260d543318048808f06ac48980df0b32076c48980f9039a062c0e5877d2652011c48140df839a179c2e9877d0b3a07ac2b78ec703da039c2c993450316380406f81cb01f20db401991e5265204244798903052a4734184870b1f0a397a0f6c59d03aa06aa0f5c59d035614740edc0e703ab4bbc0eb80f8839b4994497415382d6054a0e4c3212565040627680048187129425186f102d618940b985d70c2e0174080887523ee209486a92e7072e43842a2853f091a4ae440980c30b9a179c2f58205039106ae0ed81d5039a230446285150b3a07ac45d84d70356212445f88c3066200820f5c1d503d6189446285d301f2073446093d3116a4f9c03788ae83d723140ed81cd11821ae4429806f0079076e46280f9117a136445d81cd118207542e980050c4a4f4c45a828d211a00f48fe41d5918e03e40e688c1118a145492581cb007a176c19b91290e9a0dec39684a319da23220e6c1cd0eda075486a924d094647dc01088bb072e11c40ed88c70bd220c42ba8537118649fc65d88b506423bb445941db89460e5c92688bb21aa0084252876d04a614f419b8753002a18e42f687611185075646281d524ca231a0eac1cd0c4a22f42ea84d9084e22ea0e6c1cd0009074686a84a3018e319a0e6c8bf249a135c45d41b38396042c87f8252835b493412941ab918a10442cd81ab117e3ac4876883c8357104429486251062128c6ba850282a7054c251419d85b23b620a5c6290295062e28e8a04818f0e74063418586a627a20b4d34f1d95052e0608ae082270c9c86486f327da087c10d909b0f1103361878629026a175c25193830a1e225c82185f505c617a441889331f9612c429f8cac808f14742ea8593268a037c748908f052a1ab2010c0cd133a011c01083130632350c4c640cd808e3d24083404792fe0084023850d1339011e010896b020e174c313830f019a26b400284d7094626a43fd924d008e4a2c0a9898d1366039c25b8958819b1e242d6846b0bc6136c8bc89b2809b189c6384047820e174c8ff8321131900860898021008e22e2010c113135a041c4b58799004201344d584a51e92042c4ce91fb034e0a344c681cd1361008609a8021020e17a42578105099d013608993fc804325ac4bf80211356043426d896b019a3d02010c02112d625fc1458135022626b408385e90ba61e6425184a5023a0454085827523f60db498c899d0c0a49540a5898c804304d4089810702d24d4c8d4804d094e00846e141698b1e04d408981070bd225ac2548275094a26ac0108ec2822703dc083c9b524ca26ca021cfb90396042c021407d81ce01f40838ac502262b4412983370e9a3d440c54113a7e215d456685e10b4225fc31284d9030a2b1ca1284a3022227bc2a1827f05ba0e42083c0e712fe493417789ef039e16440838ab926522aac185801315a23f2c002410785de27bc0e785910baa041a03ec97f101617540b481ab0226164403e82ef13de073c083c10715a21e8c00293bd1555041e313819c80fb25fc0b481ab1572164417789ef04fe073c9948aab00fa147400981071d9901f6405807d1fc106ae562818589b23cf4563416992fe05a456885db0bee1d347a8818504a6062e0e58fb515560c2c15382a102160a240b5938d04760c0a0c2c8f305de01dc4f78ac7039e419a0b4c97f02d206140c5819d8b2217548d68aab05de27bc4bb8ace831705a40c28ab905ba180c5668d1d24d248aa0c2c6251592135403b8ac682d32b1441893f081cf039c59d816915964fa47a48b8482d306140b484db14f2437c2678b0d02ba0c840129386830b00140738b3b260605a60b48b7b01ce2cec1548a79030a0c4c1908b0d135e062c50d8483013231420c5c0e716760c145c286270ba64fb48ff8b8e830b039c59d830f14f23d043b18f510b822c34917920c82d30aa453c84ed030a2c3408d87631ea205a4836418589da039c59d82a9060a2e1431385d30ff64f82073c0e7159647445c140e7830a039c0c586250bd6174c14a885b033a2dd48d394030ba1067614a84d916d6350c846832e830b039c0c28b8481cf039c586418b867e062c14a8b7b10b6001426b85d716d605ac38e830b0ff635fc1d2840b0606450495c418b96f629e4586828d0632135c5b582ab143610245c141858bb617dc3a58ee3052a1fa4189885f1705039e18c87f9170503860d1819d01c2039c7a48a9c81cf039c0c18a9681cf03840ce80e71e5e2a740c5818e81cf063c2c9819d01ce407454e40e7953217740c240e192e206ac54e8a4f0e062a640738a97035a15dc070818e835b293c0d58a9d23d21d4c31c80e7152e1c0c54c818f0b2600148c1942d14ee) (ReplayFast.packedGroup 6 0x3d2426a805302b215d4633810082b3451c16d81ab0042130c27686270a060eac32389b708de3682029c4d5228e0b6c18780190356008426184ed0222189c7a485d30ff6439c846847500a6042c25289c3138226449f3895a80a717a402986b1000a1ba425184a506f609d41db83e282230064088896d2592095a088c0191e9225940d1823f022204e62f182068223451c2e986270ff6259c07081a3061e17a416d81ab1e9204444ba903d004211d4261908d10ce254410984d512de128c10d82231c9d04462f486010aa2160407dc91d000901ce1908c86809b4d4c0f540198032451c7a480730222013409c834d01f62a347b040fb8ba6451c18785e90c4e180416d824301f63d246ec914705b60c3c2e985e90c4e18042ba903d25f20d3412180fb03ca219c0bb815d21f20c4c1e4856518e600f47cf81090ff641dc24287888273189c2f48601009a451c7a4830f22c20b6c2e9813910ce072400d817702c2128c08f818102b206620b0c5e91b9640f430085750ba60ec4a159255051205820bbc8a3086e21120b0cdd902ba109c0cc837b20121294085817701ce0a8c35886ab0c721aec2dc847515ca3ec40b041c98bd2372c2e98601027200cc9768b4d27a60a7a09cd1cf169a423c2b1817b020a2282026c6270bd2180418785d30392013407dc4b10aba473c847404d8c4e17a430085750ba601342cb8ef0809b189c81e85e90c0215d402692c9091207248a382db061e43e428183ab1e924be40f687e3014604e4023856d079241dc07d41ed869a0c3c9a3911102dd0136313804c8393189c187914705b6090c026c405228e189c2f486010aea40f4281834d009a001207dc10901f6170c875411182223d248a382db0c4e17a4300858118ce03b2088cf49228e0b6c31385e90c022474076d2c9000901ce313830f228e0b6c7a485d300e603b42118a9f02224f4c0d18a61015242344f34111a28e01cc7a482db0c4e17a4300830f01da24745488423153e1fcc07c8a87070a044425c80e10b5a09246ba848709ce410c0fd81ec82230e147a4914705b6189c2f48601123a108c039822101f20c3c088825b09aa03842d687891f964fb4273847f04f2165a088d14705b62c741fc87891d9211cc07040ed8bd218042c08c6721ce50f2039c6270bd218042ba903d228e0b6c07c830f01da039c039811125f209840e4878919ae11d40704261a28e0b6c07c8f49097a130c54780e1019a12920e4d147061e0b6c97c80f901ce01cc31385d3211a219c0f289e5086a324c6318cb104520a041328ca2822317a43008575207a039c07c8503150a0eac5478471097a0dfc6658f5d1d9103b631385e90c0215d481e914705b60c3c7a485d30392140c13081110b5a1e242728c21091a03cc0768c070c2e05bc2cb41118bd218042ba903d0a060eac24484b5284604449df8ec884c3189c2f486010aea40f40e485030756451c16d80f9061e29cc1308073097a0e0c97c8cca8393189c2e9842701c200148a381a30a2a3d2431385d327a645842f48601207a0b6c07c84a3094a500c1bd82750a56157c38a8ee304de130c5248a590b3a0722137c4a1228e189c2e9916118260c3c16d92f9211a219c00a913f085622a42c38073131109862818a80822317a43008575207a10441c0850309120eac76440198222154431385e90c02160400c823f861e189c8734019a28e154431385e90c02160418782db1e92174c30e86170a6a34c400c8dd902661e94430871d2015044611f87190af6451c0888f4905b6247413086270ba609bc13e89f7050e1ac439091c1147d0a1e7a4857b228e0b6c48e826113ee3f4c516427d8a26075c6308e6b0e3e27cc3598fb509b227b49e989f084df232c73588d684c3451c16d8f49039e2b6c13082a704de16ac47d426f82160924002426195b6073c358871b170e23ec56e810d0b4208620b7c255155a092a088cf49228e0b6c38c891d0af608fc0b785a10bca0444002416f9e9205bc56e8f490c4e174c26c908d15ad05be289816f18c1096e8a382db069a2b043cf91111f5204e212bc4d701c108fe11f81a284930c3c8a382db1e921e240bd8f5d020a04e211fcbb70e721cdc3968ee3062d08867a482d70f7a301a10fc79f2221086e2188488843347842d942158b6e204a103c59d0221080e14a818524e507f69b381a283f7052409f8c7a83db371c64681411aa107ae8d484a683b73ed406741d5a2ca068a0e6c6c90e7246f2084c0f901be04244808f4911de0a2c0e680cf000a135c48293990946129492688cd06f6042c4858a29121d042607c81cd019e1ddc08481d5008e11d400285b9094a128c39d810b06f60ad4886890a8213042419f81cd019e23bc33e833509de3b020eac1cd019e135c00286b9120904260e680cf02120754023847509e640520eac0df0bd2042426d81cd09560fa40cc410982120754023410983560f3407c833f0eee47ac47781db02120ad448541db839a00120eac0df0af23d3448641cd81ee037e0e6890503aa037c02387530c72220c48740df839a241406f890b21aa136448341d5866e24420e6c0df12162444487810f019e07347a98399121a100c91841cd921e24440e68907008e12ec43e41cd81be493448540df9222037c07c410f821e0cda084c1d702121624978890e82132404784891e81bf)))) (q (q (q (ReplayFast.packedGroup 6 0x1fc4360410591560c3c44981c725be208c2f1816b0116023c044808d0b3a135c6e6886d062602b438e830108c633a207ec4d710d903ce015800481d3493c0c1407f956a068a022c5f3002100de1b692328067135c49b402b894a00ac18880291e7a011468b807f018e00fc01982e500260cd45618cb71d1600dc023894f11fe0f840744037866a2b0c7458cb7029200da019c02b09460c440148f3d008a345c03f8115018e00fc2eb80b50066128477f839706da17b4793857d031a3cec95b848902664eca019c02b22c2011425181150bae00cc47584770de100ce2f68311008a345c08a91610066128c01480c71ec223d482f402b894604540638311008a345c79e8029007e03cc05a802b22c2013a015c4a306f63cf468b807f022a00ac250839706da37642e685ed198e04442be84ad09ca116c0af40f38622007c027836d1bb217343f0819b0f8d03a62f1834480ff01fc074817c818f128c79e84a5007e17a413a836d022a0c440228d170052175c0a090e902ee013c475913f272a03f40c581d0808b3cf401f85d701260414252811d022a05c402285e9094612c41b68141006623ac30680c6808b12940b88115023a024c014803f0bae01142f683b9199e03cc14f81bb227e11dca02859327be128a079c093023a17b479e8dcb251d0116251817f094a047479e803f020a00a42eb804502de15f46b5804727ae03cc3d2836d1df219fc1d740f3862212b40c68d6501e6116c9d58efc82df3cf401f8105012600a478688f514710116252817f02e23cf401f8105012600a4188816f1e1a01140ef8a3882df07cc082857d1ad605bc1ab8013175505be1898fb302de09440e58d9f002620d20bfcf3d007e0b8a0afc18d01ce0c1462b85af107a08020adcf45126d05061889433005245d4281413b9ade32f40a08ea281230b8c7524029807e3cf456a84a503e6024401484a3073e0e7479e83cd007e089c0ad827904f60814171857f1efe3aa47578cc1001a04ec6848cbf0eb5056e048802909460e7c1c78f3d0d7200fc18886f1268205c405c82e31b3d02e67f68254812320440484037866a00da048c03f0026024401484a306f600fc18886b9048a0724913871f094a1874359810b1f720a8c79b828928762ada048c02909460e7435c803f03d61e0c04884d715da24c45724091930e2b5a014c4a31e7a00fc00c85e9094a09d41f482dd0c0d009e014802702ed013e019928f1e4100fe2eb85f1007e3c5405b921d03d100fe79e80b7012217c42eb815f007e3ad42e8403f82b6128c1c786eb094a04542f885d7006607040ad86eb09460e3c25281150066057c0db86b900ba02442f883110bae02e48cb937f07d20f0c1f383eb1d7244fc1738f13250a415c01f8fdd137a013a01fc24d197200fc3c089c8817306dc02e80910be22e740ad86b909461bac1c784a5022a00cc0af81b7016e017404885f10bae04c4254913f0be20c441738f1302fe0c0c05c8171049615fc3929019237505fe9808fdd2392476c2bf817e836f12940af80b70122351475a815b0d7217c42eb8d55227e18741bb91af02e213a452d415f82b6196c09780910bae20948fb859e82b712940af815b0b2a02dc04885d721ca50020bfc1f302fd057e05b815b0be201742ca815f0afa204424491a9048226940db415f8bae17c404880b702b616541ba92330945056e0ad84a3062219dc04885f10962467c1b69319087235120adc3110cee02dc04885f10bae04bc25180591f2a0ebc9ed8032818f44fca02405d80ba02de2c984a301220c446a280b70a7a19dc063405d812217c42eb805d025a209416c82cf038241ea02ec4a5094647dc04880190be2175c7ca90731d6e4ae489f93952466070c306860107e6017404885d70be2128c8fb84a51f2a06f400c90731d6e4ae489f93952466070c306860107d212c47f592151a8a3d5c26d81150b3e1444085837b03da07640fd815f02b507ee7a68a6083b307640d188850ece07ec892852a83f747cc54f41d99f721ac438d84d70a562d1c5d081d9173d07b6070800b1f721ac4355871b1dc614ac5de91f3177d070e2eb85f1094a41cc25191f701223e5400c8eb7257244fc9ca81ed280906f604885f10bae128c7ca8d45094a47dc188811500323d7c0bb90f90c1a06f489f81c305a20934a02889104d205c4098907883934a340704091894647dc14b8299039202440198393094a07b60b886f083d70a945e041c9902217c48fb82970532205c019836d09620adc162829503920e3c24492a103d607b4018808323b60a0c01041ed8be247dc14b8299102e00cc1b684b1056e0b1414a81c9071e122495081eb062200c48a89013050618340108f5f0b0a4a120f5c2990622164c15e916113b507261888595012e446c8a99012836f15f45a24199834e1aba0bbd0f90065008e01181c682c33f941b041598bda372a078c0f1214104a60db91be822341dc17f40fba07e31b2066c73d22ed014e8b79226803300647a48627228e0b6c07685e90c022474281857518cd006602981110c4e451c16d801903563d242e9823f01f6056425186b9094a0dec08580cd138e1fec4e493c9025105663138f490ba626044e089c305164a44846895a81f7189c2e98427092a0012029c6270bd218048a382db1e9213b407d86270bd218048a382db0032) (ReplayFast.packedGroup 6 0x23c017810b011602b49a3408b839603e4046871f0d66022a017c1cb01f200bc8e9808c805f018c490808f061a18a4017408d811a252c4a781cb224e0dec49b876b09462502047c1e5011b072c0318921011a042c06786b11e621a9c07a80df01362364428808e81eb175403189210c5203d418690d281eb253c99c88d8819f072c07c808b811603e40e580631242459c47f8327219208d49f6408d839603e474f80631242023418685930baa018c77d89208137018c7828920811b17540e580631242236404680df060e2eb42a2808f0132128c9a1408f8d4a08ca046c8d90d4a253c0e5933881173ed408440899ee6045c43980de810f04244bb88c680c7018c06f887100c6037c185833f0c56056c07a81c680c7231c18c80f9051a3b6c46c8063055624da031c0f906320a3476d88d9265234741a0858903960914366894b09b2401431c8941073a4d34023405f89b22502017d433015a4d0a00ec06300be0832004c089011e21a4017874d0012136443d4009810e023c004801d067e004c045808d0e2e1af4251837b013614ac1da85110b7e17bc17a82c910650226043800901123c7c863408980120074045808d066e1d3435e910910660224351822f05821f2a043c087076a3c2c00440878012023c44c801d067e004c045808d066e1d3435e910910660a548aa401d801200742fb85db0011013e01f8004803b013c00e874d019e00240508899010e1d34067906b111a135c1778868810f1d3404380cf8e5a033a043c00901421d343518089011a22643e582310396094c35e800900c2021a00ec04f25be1d3400e872d218e1af4043c10503450076047801d011e068a00ec74d01fa1754088811918ee1f2c00e8bad1119007600485f3010e135c00e8868823305bc3a641118d7a0416671883281fb2264047c009011e02346c08336809f023c046802f0e9a1cb40c6402f866e002601786a10e1a00240af402f801200bc88387d0805f00240458089011a013c0b588ab005e339467384630b3a33a2017c009009e041445580cf0e4e1d9c0178311109e021c05190df09b613842718d3b01b2208c10b9220819f023c04690f0809f002441b81410d821c9c027886d05de226c86388aa809f002401584d9110100be004808f011a22ac01786c90e5a43c2017c009005e208c02788371a860c4c082884f1126483479f878d02320012027c0090ffe013c3e888930222042c86280fc809f0024045808d0ffe013c41b8e31039e1eaa027c227038d00be00487ff0012224c043802f0fa2033c41b800509ae21b40568d3d18b605ac08e8115009d033e0048105109e0c5407e402f801202240468133221e1ac2004c10501ee062c0e38165011602340b8802f0bd600240c5808f011a033c3da8177062605fc7218cf10596071410e8e5682ff022404682d902121f543ca81a7039e08ac1a341778116023c0bf8d9505b205dc6c3417f811e02340bf8fdf202238f20bfc08f1d0e0b646e08177834e0422017c0090316023c044808d066a00bc0bb88050636392c6858e6104ca3fa20bbc18b001200bc0458089011a442436086a7263a08bc0c1402f8116209c40483211f621b0c3b4931d1e810026045802f09b600240bb882710123ec47e8811a82ef062c01784db0012060c0bb817e8307022c0468182801300bc26d818b0116059400487b50f5a17e4088810b038505960c587b9104e022c046819c8013022c046800902ca05c688486bd04e100260c5800919e200bc265808b02de1b240bb8341257a0c4c3ba82d90e46364c0e2821c82df022404686a3045d00260c5808b011a00243dc819d104d002601784cb011602340db800902de0cd4402831b1b1d05be045808d1b1a0b6408481a71b09002626d808b011a188418c85e10bc6363c19a819f067209cc6c68d89057600246a3402f831605bc04681bd005e36ac0b88827034e1dd40e88335100a0c6c72641d185b2391a0cec7d91c62073c3cb4171811a00bc0de84cf011233e40b88d2503a2129441f819d066a20241908e4c833b06743ec810d0ef507460c5802f099e022404681bd19f205c46d581770387022c04687bf0f721ed40d386210ede178c0ce87b0805f062c045808d005e1ee43da91090d821c9c047808d21e21f2a017c02f011e022404681c3045e1a84771870d24be20ca0e1c18b02de00bc045808d05e61af436486c10e4e023c04684f306860636878884a805f06f42678619005e062c30d81d1038606343dc83190f69074618d8ff08387202418c8804831b062c0b7818d03861e5c18c87948387022404681c3104e04240d38cea8387022c04692a91f1a1f620dec18b0ba617a411141b7831605be0458089011a210c0b2816f0f7d00be0b8802e831b022404682d919ed062e063800483071ed43d885e30c4105fe41391eb100905de0458089011a05be11786a10d764422082c01911561ffc0b78313011e0234082889b218e1ccc3618ce3106e0c9c41185e31b9904160bb906b020905de3e888ab0f561ffc044808d039e05dc350823082ef023c0468bf682df1ffc082808d02de41ac3d5889b03ae38e4455416f82de20dc044808d0fa21eac0e792af05121fa20b7cce30d821c9c0afc08d011e43c4455414199c61ffa099d2590f55044687a8ce2820b0064047808d0ffe22ac082883719c6)) (q (ReplayFast.packedGroup 6 0x45d4001859116de16748e8807d0042049414a874f02662db2046c977004100ce046806b0c2a041c50481dd167e16749489165051216f414686ff00662be2083c08d0282287c2ce81068283295c0ee9329011a16744398b10820f262497740c5842a182203fca1927f22ce4062807e811b1654294806b020e023459f802109b22ddc2c492350e3a2c42083c59516de02362ce8bd90e2e3b4c010407f838e4fba035c0190005018e94f80e08007000c03580e7066e1d3438b872d00fe07540d185db2342412c53a80631446349a03fc003011a01ae0018f6d066e1d347a8806b04a6072c3d182a7021649949068b1080d7000c03f8f6d0baa10442c882ef175a008419b9265143e01ac59f407f81e6041c0738003066e1d347a8807f000a071c926825322264fba03fc00300fe0cdc3a686a3000a041c07385d50fbe27740d193d9038e0e8c52c8b5d103a084c87b81cb263608c404c843c80ff041c0738005000601f42ef85f70ea61d2c31c8ee3028201fc07041418e5206cc86641078006041c19b874b1dc61d4c31c80e9143e2ad450c4107809e134205ac02b038d02360739367020d006e18c8730800729fc001801b00562de200dc0030036042c2528b788037006c51092b5054e1ac47a886a70d9208b4046885704220c4c9b14003816a2c4c16081410036000a0a0c0b51626006c93488710c5502d600d8b4106320aac0ad8a2080671cbc3b290d72775006e00d80331626071c05a90de8067006c5c08a7f004200cc5c5814105de135c5b84033944225dc5c5401b94fe006c5898629171600cc5109425028300841468f1701cd00ce4bb81068037006c56880330bc60c4c3148a7f02822884a12802101ce075c96d8b8a8283006c568830f14fe0504083403380424fb400d8ad10c5200cc1878a7f10c60504510887526b90506241809902d605f200dc62900660c3c431829521920c9c8988a4b17164fb40b381130b3a4e940c0811f0036080c0a094250b0a08e42348c5d1759056e98a8106816b13a4275816b00ca02d491b414186120bf40a58b8c815f079405741118ab2076c0704105894a24ea07ec5f327ed01f603e8a4881eb25d47da8996810f4f2c0e640079082001c07e8b51021204145aa83370e9a3d440a081110baa147412980f514d2072c0ef8fb515f60a54043411182222d3a0a0c10902220bbc5a7411194d204148388b54820b03f45a88111020a001208cc5ff19b904160828b4f0c4a046459b85d3021247fc5a98e6d168504664cf8a6915f60a340028105169e075c8fe8b52820b03f45a88575020904260a08109169e282c07e8b51000e267c13f81d314d2079414893cb1bb615e434a82d902322cda0a0c109169e282c89e8b548213042476b8b54821303f40848b508267147490540fd8b4203f2082c0070bd6204a07ec0fd169e498c5aa8105223e0012082ca0b02662bec4cf85b3020a1ce2099c30b16a6001c14a874e81fb16842d987390e2e29a4858899e800f001c59b811716a203f45aa85d302822d3c28980050c4a04cc2d08849168647fc50585ab133d050608b8b51157605040f8899e828305045a1811716a2001c59b87610e761c4c35b8abb0bca11c47bd84db0b42155c2ad85bf076e055e79682b08283045c5a882ef14162aec4cf8adb14d104ce08b8b5115762bec039899e81fb045c07e8b50822f045c0098b54822f045c0024119a5ca245a08bc5d302122d3c312899f16a62aec2f18007166e14542ce88491686045c37a8a0a822f16548ff894d08d904266328004800f004c5aa8007169e04242688b54821304245a8811186620012084cb4f157629a4735899e820b3d449838a6881fb4b145a940f583c2372412940df878a01a4950879f2619035e9f182a281a7175c78a8f2503ce129a004c0091ef1033e0048f928177002405d40bf801236ba04dc0090cb9023e2ce8a46811b0d045a0408983ae0082043d2d91d21021674a83d31d3902069ae8f5b2361018e9e0838119e9017e7af801905b9012e1858fca8083303c1148c24801f010402f80810096408c01a80851a0a003c7548d091cba3ab409a8dbd02ae062427b812b1ada4034998405f8102012c042805f03263a7202fd02322e202040258d331d2a37cc754849f07a2129c0108a75039e075c50b91d901cd003e040804b1a0a05e406b8081009634cc8b88e95002e006c6828d0900c63a740078ea500be115c7568ea10832021c3278c7d1b79021e37087ef1d51003e8b88e950102012c6998085026a341468483cf001e3aa2031c44101ae3a54684845f08ce119422c8ea11d5e3ab47528ae706ce34fc32586d1080e1e0411282fb0c363a3202fc45b1dc100ce18780d30656058c05f817b02fa200c89c9028805f00bc4a3803300be252c492802f129e01bc0e38f73092e352a02fc02f129e03e417788d9038e021a017c02f126e018c49086290112509402f808d0de2128a046c0f911b2253c0ae816b0212125c9ba86c10d4e481c46340898112042c4a58063124200bc49b894f01f21e3c2068da5266605740b581090a6223649ae8f5527d902260178937011200ac02f408980c62484187817b02ba253c4a5802f126e03e446c8531241a037a017c02f00c624844a780f9011a2364044806312420c3c262408da5561654664808b84f224a2017c0631242) (ReplayFast.packedGroup 6 0x41fc053403380d6175402781e5000200742e985d700ba343c5d980a1137e00cc6cd800480bb017460840338baa174c0018585006501ae2ea804f03ca00042e985d705c63044687803d014226fc25f8c40809f000400e86130bae09ec027806b01f6196c0a792b080d7013c000827b04f245842eb806b01aa46d4002406b809e01ac000827b04f2458400e86130c16174c9ae943705c600bc5eb835b1802422409e8bf4809f01ac000827b04f2458400e85d50ba6161462182e300e64d740959385092231542d7807d078e013c308892280fb000c2e385c500fa15c2039c003003a171c2e2807e80d7000413c9161003a17542e385c50ba601ac001858500e64d7403fc3c90ae208f422e807d95422ec2039c5d7270a0012035c001003a184c30585d3078a01aca1b82e303360d6a035c00104f6028413c91610baa174c2eb91b500d60b8c6dd8c4080d7000413d80730f6e458403581bf272901ce00080a1003a17542e385c90ba6072c8248f651c0e16643af807306262944772832114bd01ce05085d50b921d7c3d183131dca1ca4559406b800200742e385c5286e020202ec5d50ba6305c2c2865b029a4cfa027c0030baa175c58a8abf02a90006035800100ba3df4308861313b63fcc2e9801d0baa171c1348067211640b43458e07009e34e48d8406b80023df400e85d305be30e42ea85c70c26182c3088013158602ac0df8ff91c0d01767f985d305be17540f28c1112ae02cc879831b187100062e285c90ba6000413482671e250006154801d0baa174c008908b050a40b4392822701b6000402e800317c2303462a8bb1188615a417382b9057e317409a8c4717f2112413180be80bb15442e985d7079a0f1495082e7252a2f946008c3f187a11140688671077e30ec5fa86df025e193494b824f17d900062e985d5055215442eb804f079a0f1495082e7252a00040fc8f9b01be3102027c5d30baa004411385d7000616146218c5517ce2f7c17383dd17a604d4626833d01d61cd2025c5c70b8a0ccc3a2401d8baa174c2bf801d0ba607cc4448c5c808f175c002403389763162010c1b1041207d484b401d83e6317400e85a103e631742ea80210b3a2f22010c235182e4994159401d8bae07cc62e8cd50baa16842ce81a31792493c2ed89d9148611ac26c8ba5272a321490c4003800603dc0108047000a007453d80030ba649143ef8c1327b10086023801d000600840198f49167900ce03580030ba6011c9228005004220ec02584d718262cd2010c047003a01f40108b0f000a000c02e81c6804300140238033000601cc02780210096039c13b81cc809f00cc00181cb04da013a03ec0212652072c0028047003a00cc00181d7039e039c136805d1439012e0018047003a2df400280330096039c039c35d1c01012e01080e103ae09dc39c89e10b65011e035804b1672011c0018073022e01f4073857500ee135c59a407d808e012c039811714ce2ae403e8af905e21aac8bb802b141101f6023804b00e602d408b407380964f12027c08901cd012e027804b0636000c00280e10516031c50c8edb0041013e025831b035d012e0798ac913de01f40438a48808f00745668b7d0096039c0358b3d000a00ac18d801d143a29ec79e828b03ba0664023404b803a00149269434809318cc04d401d8006006400e807f149201244ee8a670b4234743fb8309052a1d3c0d1401d803a012c03980208097007402480330006012c4fe828f141216848f281cb03424832025c01d0066000c02583091f9603ca025c2a90066000c0108c87203a31fa00ec0490006012c00e801914110076024801d00963b144fe404b8066000c2e98ef300061894079401d809200cc00185d3051e00745048ab921ba1894027401d8042168402485e1000634742d98313063e0c7439c873b0e6e1d0c38b8f510d2e1c4c77186cf2162007476a834700fa13cc14a804b011a0a8c2df8c830aae11440f78723008e069405d408d89e60074046855b041a114407181430011023614a80030bd607bc104872318d6011c0a282e90066000c2e993550c2e4be408c404b80060a9c046820a80931784001807f0b42012c061804914ae01f4938829500420c4c2d981cf0e7608644a2869726160236046820e809300cc00180c3051e012c2d0807f15720a5401085b30e721cdc3518ee3240e36fc10880488187012c03f80c30042168400185ab0b66073c03e87390e761cdc7a886971dc64c1c150930b1b7e2be414481ef06264772061c04b0b4217849a880210b66073c23d821909b2042c2528b088097012c2d085e1000629649a8801914cd012e0198003051e299c2d08033000616cc39b89451dc63b54279804b01c102360a181ef0e46011a03fc0210bc207c42d085b30e761cdc35b87131dc639fc2ad8ed50b7e0edc26d8156806700cc046806b14ce01fc0d1859d27f64612046c033034600cc524806b00664744533407f806601ac5338a5903460c643fc403380d61854306803301ce45d403f8a09167e030c0468af8818700cc073859100d601fc59a86150c1a45d426c8153021101fe30a80030066039c2c8860d22ea041c26b84d900fe28640618a1680ff008430a80030066039c08384d70b2218348ba806b039e09fc03f920500fa452c0628c6f0a8207cc3aa8de8820f1854306803301ce))) (q (q (ReplayFast.packedGroup 6 0x4839405d800246aa02dc0012635015e000924480ab000486e404f80021412025c0010381011e000913e808b000478a40418002185a01dc0010ba100e600085f125fe1742019c0030a8e2844042851f0a3a4242018c00117590096000915f03c6160c0dd9026801f3cf4001800f034603e4263887c801f003c0e580251f7a0a9a007c00904a6003c0918f7722363b72007c009000a000400982530b222eb2004c013000600e401d8009001e028449d830f006223ec46b8d23021648344a48033121500c6050893b01423d1c3a6874b0d6a3b8c35e800509da010456e828b1a4600c4085920d163d01060868040801f002401c80a10006003c263810511f6042c866400f807250bc050800e80830284691800fa4ca2bba004cf3d0076010401c85f30006161400780a1066e1d3435185db03ca04d4022881913ee02cc56e8985240e197c64a8da3097601c412e85a30f761354004404580020c3c866810b030200145d684350f1101065d9803b807602842f980410f6e0114171904d234a00ac00183ab091239c2022cf3d00760012020c03b00823c0c0024041807602842f9904d0b0a03f201dc03b00720cdc3a68f51008a499408580a100822bba022c001007618a41868181048e1eda020cae31fcd00ee000835e80730cdc3a58ee3007203842d684db2502068a01cc003098211d402a81a2801f34142f98013001e0b8c0a89346806b130c0014033866e1d3435e8fbf0c7a4dd2018c5e30642046c7d8861f08aa0aba016c327038e390431493ed06160a5486491310fea06149d281670226223a010d3e31055007629480448003000430985d701f600b400e80010b8a201c000802102a24922016c01d0002182c01683f90a1e011a016c0010c26175c07d8001029e310a00ec0011a0a000401092250002184c2eb8074800300b400e80010baa174c0278551007600c45ea8c2518321d2412c8f810c7e00cc1e68585186900ce00085d50bae425c03c807b181e00d401c81350f3e047c5f540318076184400086130baa00b401981e504a200c4027801d0ba6175c6188bd5184a30646138749186a16140208c2b015a4c5a020c5510002174c1e28c2d088a3ebc85a86e5026a18cc17182a9036900ee00e80010baa00ec0f281b90476089c85b805b00ae30c45ea8be318562fac20f83dd101e051c619403b800230d40008c0f005a30640d88bd5007600743a48c310ba600cc02785510baa16141e690970c7e3e040fb8c530abe3524616403380022f546078209183100b600085d50ba600b42bf8c34805b154400e80010c26184461a8c3117aa15942b080e5185a30dc1eb802d00822f8c025824d037e309c44382bf18522fcc1318191019e18d40198c2a8097000400e855117aa30d42b28c2d0ac230dc618804117c600b46078e750baa174c0088d0f0f6e104400e800118622f5461683d7000615441fd930f185e3ff41b586df0dde49942034041800230d461880e5005a303c01d83d70baa184c30585d30c22026412a80111a1e1edc208804b008205840df404b813e0e6c327402d800217542e9802d0e1204a40f28c2b006a2f8c11380f080674c3c617402d80b61c2200ec02d003a0004607401d80022f5400e8001185a00cc02e83f300950176027801d0066019c00083fd185600ec1e6855100020d9402e82091832158461b8453077a1b9c324806880bb00ec1e68551000201ac31f86dd1f020ef402e84531832158461b406b879a0004034d3a117fd019e0008c3280bb06c48e34033803a17542e9810300022f54001800107b230b200ec04f003a17542e98e8e803b2f7c62c83c50c26182c3088003003a00cc02c8069014d013e000886f1869012e0008c34805b00b40258001009e0fb461a404f80960ff402585d50ba615fc02781210cb5013e010800100ba013c5f9405d80022fac00080691865013e2ea85d7029a087a025cbe100062f7c00e8c58806717542eb83e7201100b602d80010baa184c2eb861103ca00c485b83b3086602e2010c001184d00761ef8c4c802f167459940018096005c0008033009e1714016805d025e04c409682a9067e00742a885d50b8e174c2eb861100ce3e0c7c3826b1eb616141e6806b004201a40398bfb17d205243f19297005e05a43db4073807601cc5fe8c1d0292061c3bf4073836208240fc80b101c63e4460240219812307c6228c1501c6097c010406b8baa454c9ae81e480cf012c00e85d50ba64dca025c033009e171402e812d003a171c30585d30bae46242b884a90a162dcc62c40178066013c2e2805d025a00742e3860b0ba6175c00b9189009615c200bc03300ba04b400e860b0ba6175c00b83c5009712a48a8850b16e62f7200bc0330b92013c2e2802d05960174098801d0baa171c2e98f831f0e09ac7ad8585009603bc2b3801700cd012e02785c7003a3e0c135803300ba04bc098812d0c26175c5ee806917a24a5c8b1804b07f500b602e8001069a00b45eb80ef256100b60198001069a01740968c010ba6175c6208149005a00ba02ec04f0066000400e85c50b920b3c1a682d2809f007402785650f9e00cc16386130002182c15f835a809f00cc0f782a900020cfc2e98c43069a0b5415f8c47181a2fe40c3804f005e06ac09383370cde1d4c342869910ba0832027c6130c16184409e813717be) (ReplayFast.packedGroup 6 0x20401681a30036021402d83190556136404c402d90e20012004c0090059005e0048016817f00248ae40af801202ba017c009005d02f600481c8813b002404e40bb801202f205cc0090a9502de0048244816b002468740b380124bf2058c0090b5d02b60048ac2815700243e940a780124c12052c009100102860048b04813f00245ca409b80122a2a04cc0091751023e0048b4a811b0024538408b80122992044c00914a9021e0048a94810b00245b2408180122eea03dc00915ed01e600488ac80ef002451d40698012284a032c009148d01760048aea80b70024599405580122c6a024c009140d01160048ab68087002441c40338012266a012c00912c5008e0048978803b00244d3401b81da00ac00481a3148e006c0168873166600741908323064a00240ee8fb50d6218e43538699051a38bc45389d7134616cc0b6930b0466168c0da80dd0091007600481a3148e006c01681dd10e62ccc146835113ad006e004801b0c520c3c4398b3303460a3452389d724de1ac431c90e7175213649a68bbb21aa000a00dc009178e001426b90d517520e9487f8077102a045401290f6802700244eb400fa6ae0362005c08f0013002c002800f00124b2403c8012801f002400782530396006c00e92630b32429c19b87530c7216e478592650e9a1a8c2108ba4803b006c007800904a6072c00e92650bb63f6478581ef0a4a290a00dc00f0012094c0e5801d0036499400183370ea618e49a68a268037000c19b87530c721a643a68f510d4649949a6820f0b72068c1f093071d2608cc58c810b01324e32007c00905de00242c8800f0062004a007c4b3001217cc0078a2b10f20e9c00d8537104a016a00dc0090b22152466d85cb104a2194812400f923600242c885f302ea00c41738d19039600242c883370ea618e43a68f510be2428c02281e3103636dc019846b0a72017414482a11892068a005c00b0012006c35c800f0be23ba40d6401b8d72006a005c00921aa0024005801b816e003a005c00904a64874412800b001e346477b881e80174354004c08100124b7c01180810036002c0d180431659002e011808100124b2402a8043021e002a02ac10f01c1010e19b874d0d7a3d443d1804315c5008e00e808125920cdc3a58ee30ea618e43a68f51038e01a40888ab50036068c9838a3e8013020496480090102008c0d48bb28047006c932801d0102002402a8b2d0be601ec189802317923dd486f402382d601943f4871d004640a42e7846303fe381a02ac01b15de0c8414982ad00aa2f22040c01b010249945af40818bb6004c19b87570d9e18dc7ea83131a8601a600d92651659018601f8010803b00740308029007e003a00ec01d09da071c00e84ed000a01a400d8081132a27d400e801b278e3cf44604081803a13b4002808104a6072c034801d066e1d347a88fb514490206034801d0be6164435c83a300ee000c3d484c114a501a62f9806100d2020417785910d720e8c03b800f202e160c2f78ee881034cf400e4069803625ca030c101003b006c00e9265139d007600e92c900c20074034807985de2e62030c069066e1d347a8806104a6072c03c851d00ba0a241508f6c80f30184129808102d601e2040c25303960cdc3a68f511e1603d203cc30b1f56414a030c061066e1d5c3678dc5066e1d347a8808103963ed403c4081803a01a42ed8081131606b40848d41123622da040c01d066e1d2c771874d0d7a3d440408079a4ca2662034c0132592007693289c88037006c015801c8037134400d806900f213640429265163102166a1831300f74b2c3e44079803601a407684d900f20cdc3a685db0e963b8c396849910be0bac9dd4079866e1d5c3678fd51691006e034801b24ca2e4a00dc06900360a5448c805c803701a403c9367264a0cdc3a68f510d7a007400292c9000e01e4188801a80f30cdc3a687530c7201e40d1406989a2007401f8087066e1d347a88717003a01a41bd852b0b7e035a034c01d010a021c268924b03960cdc3a9863900d24aac00e8595046e188c21f40698b2a0014034807a810b022419b874d0e5a145400e80872496072c38b80848113021c92583370e9a1af47a8801d0086075c4cc4087866e1d3438b81d503961cb40d1801d0a2a02168c591a0803b0cdc3a6872d003a16749688f331129007600e81fd12c1007600e83370e9a4f2c4fc401d866e1d2c77187530c72486c26d85b108d6007487e80e88103006c90b860f266d01fe51e8a9f12ee273202ad1b1101a196a016c07f154600b45b08081165e35341558054810321c4040402d805a021401680f2810b01540e38b2e80ab29045518085179900b65e6833f005a04e4578402d96c201545b08a4115462f340168b2f010b25dc4e8405580aa021459740558c52298c02a4085979a2a8c26f90fd081a02149f6814b01150216235830f06261704627407f854a2e8c26c807f1769020607981c680ff2f0425284a323ee042c551807f0d563ee4597830b02d6437c38e846120ba0dbc14d836922760c0c0528d0280ff2a8c35d88712666137c597815d0b5a4c9c5b0407d8b3a0d0493886c90d9a16ec3968639082901ee1849221205d010e0218fb480f31cb438b8515131e4682000c0011c6d01d600085f480e700042b1407180020d22035c00127a501a600093bc80cf)) (q (ReplayFast.packedGroup 6 0x25dc0114015803a0b340124011801e028404580110092005c20885b308f600ca008c2ef001201bc009400d80020012001c4d9011d0006015801903ca00ac00680150022000400c846b00061e24013801f0012006c1bd84a7021611f428a8012804f017403b401f80ba0382001cf3d0056000c252401b80ba009a001d0ed0002003417284a30032003c021801100120054085805900ba021c00180ad066a15f474585ed02b2014413a92b9196e407c72840118036007c0068019002a00040158f3d0022380c251807508663bd48c0830f005e003c0c0904319120cec03880290b1d004600680190056004200dc00d000200b400d808d00f649b200dc00d0032128c1bd84a502160054a00800900023cf400781590036014c05b402d803e00549648488803f3cf4006800105c6007a014c09d01720c8405f401f803e3a92013c0e1005a01da00fc00d003200542c24019894a4934251800d1e7a006400a80010a86151400f809100ca000c170806c803f003400a800108d602c43c482e500050066926800d1e7a00bc00a80190002007c01382e5091249340588028804f003400a801f0002458493d80b109123cf400c8026805335bc751813f1b71009e017804d05c604ea00fcf3d001a0004956800d002a006479e9289005e000419a82e5015a46a466640198032000407f8f3d02e64204267401989460e8c00080191e7a410a00cc0c1032a00ac8cc40158002466c006802921aa15fc00680011e7a0202006c4a5001a17a400080151e7a09d42518037000217a479e8275002a003400c84a123ee007c16e805f01061d6430680670b02032c0398565251e00ac19a827f23b606ac4be8e8b1bd600d42ac401f80023cf4312805e802b3cf42f48019000209d425183e905ba1d62006c00d1e7a43542f480010795003679e85e9000231bc2ba851d02b2183430784a5236e152401380148003003408e8001001a0ea4253400d894a045400084a3072e209440f4001807e018400c800d00021fb43e28847003e1e4c994882e8003018400086250946341c2f88813094a01640258038800300340308019007629b401f80e10946000476783470d9a18e425281c70346297c02b92e9087201fa01dc00d094a018425180010032042c01f803b038e010413f803d032d010601d804f0be200fc06984a500c2128c0008059038e003400c810b04fe00f46ed85ff0072010421c8047279900f64ab8559007a069c73d8044809f129403084a300b2183c0b98f5f007210e41b885810d720da201dc4a500c2128c2f88625102600ec025c4391aea1602023c6b90b2d00ee03084a31a0e129402c80398be200e2006c00d0a2a011c0d14001904a000201cc03b00720db497b4047801a16fc252810b007e0a8c358871b0a2a128c1bd8dcf0a65003601f81e5009e129403084a3003217c413f88250002011c0e381a300ae10e41b885270096018c8d485812692259c4b48951001a016a031c04f007e011c0d186b901c2135c4ef878712d9015e2f880571c2e00ea02bc0610946000407c80e1094a01642f8803500760a5c97b8c1300f2018c1208ea2808f129403084a3007e0dec41280010216011c9e7816b0f6614ac6cc895480034a8455483e90001011e01f84a500c200642518059009e079413f810b0be24f3c0d584cf09a641741b792cd00ae011c35c842d0b02340473e803512b9013e03084a30be218944098d07009e35d4120404f807e018431281e5094a045425185f11ffe01641bd801902161ae403591a704fe013c0498095019241e404287af0fb633f43eb40858a5e11f43c8404f87264bdc0274061810a0182043c0770f660382042c4a3010a465c8c684a5007e003c1bd8043023a02148cb836d25721ae426680570f49021601f800f06f6010c25281150012136c042809700ae24f405b4085894a4b24085837b007e004c00480bd016a48a2021c009008602ac39580a481030b8c057407b81120c6c046400b86821b3431c800b0b65003e439816b061605f407992c9003e0c2c05184cf09c201ec271800e80f7133c05180f325920b042708d030626004c0b5830b060617342e7829509a6133c2018eb900f634e490982730ae602da03dc30b06060c040cf90ce8037006c1514079871e0e4c244406da4220b92032c39d1419000e304802f00063bd46608cbf1d51000e7528609005e3aa42848d6b000612a474e402393f2008a001c3d50005017623a800280a30f840014031802600c4004802b010e1364037809a80630bbc04d802b09b2021a011c0510026022c043805b011a008c05484d90012026c2c8803100090146009808b00b6023496480510025016e9a883190b7a1022028c0b3031e27e4045805b0112135c04d86b9000611d42d887390e5a4eec94e858b001202dc28885ef00a1016e149832106b1011650181cf132900b6066805c80370a3414580448027004c015805b003602141a086c71dc636fc05b86cd0c721b247a8802d0132004c03c934d00063554252805702164fcc03d405b8036021418983190636016c6a1807a805b006c042802d063221cc02d402d802600b49268008805b006c042806506821b249e581a28027004c03d802d00b6001400d808506360d0403686c88027030c03280810036021426c8099053a016c18c801b010a068c98a80128187) (ReplayFast.packedGroup 2 0x1200040029335000e17fc0014009800200144188002800f000c683800c8007000407680130006003c0048007013e029c03e40078b3a000c007800909b2015418c91848007001c00180098022004c005803105de0a3400491fd03960082005c0130022003c00a801700d202ec00540178026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29880 : (runProg 6 (evenMask 217) (s29880,get4 s29880 0) p29880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h52 h56 h63 h64 h78 h80 h84 h90 h107 h108 h109 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s29880 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4308 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),Z5228,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1870 u108 108),(R (R Z6310 u28 28) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z3118 u108 108),(R Z7548 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z190 u84 84),Z4583,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5363 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2067,(R Z6760 u108 108),Z2067,Z2067⟩,⟨Z3469,(R (R Z7732 u24 24) u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z418 65),Z4813,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1497 u125 125),Z5516,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2472,(R (R Z6990 u24 24) u52 52),Z2472,Z2472⟩,Z3729⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z5092 u84 84),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1724,Z5691,Z1724,Z1724⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7283 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4362,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1073 u117 117),Z5256,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u46 Z1939 46),(R Z6442 u52 52),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7590 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z271 u14 14),Z4702,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5404 u90 90) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2154 46),(R Z6818 u24 24),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3527,(R (R Z7757 u28 28) u52 52),Z3527,Z3527⟩⟩,⟨⟨Z493,Z4836,Z493,Z493⟩,⟨(R u63 Z1566 63),(R Z5547 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2542 121),(R Z7097 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3784⟩,⟨⟨Z764,(R Z5120 u84 84),Z764,Z764⟩,⟨Z1754,(R Z5739 u117 117),Z1754,Z1754⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z7407 u80 80) u108 108),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R Z4165 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4432,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1115,Z5301,Z1115,Z1115⟩,⟨Z1977,(R (R Z6554 u28 28) u108 108),Z1977,Z1977⟩,⟨Z3352,(R Z7643 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z320 71),(R Z4762 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1378,(R Z5439 u117 117),Z1378,Z1378⟩,⟨Z2259,(R (R Z6846 u28 28) u52 52),Z2259,Z2259⟩,⟨Z3594,(R (R Z7792 u52 52) u108 108),Z3594,Z3594⟩⟩,⟨⟨Z555,Z4866,Z555,Z555⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5596,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2599,(R Z7165 u52 52),Z2599,Z2599⟩,Z3831⟩,⟨⟨(R u65 Z851 65),(R Z5151 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,Z5841,Z1794,Z1794⟩,⟨(R u57 Z2947 57),(R Z7455 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4229⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4506,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5335 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),(R Z6721 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3412,(R Z7699 u24 24),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z338 7),(R Z4788 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1443 u90 90),(R Z5469 u117 117),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u109 Z2429 109),(R Z6883 u52 52),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3645⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z5069 u84 84) u117 117),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R Z1658 u80 80),Z5641,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2646,(R Z7240 u24 24),Z2646,Z2646⟩,Z3881⟩,⟨⟨Z909,(R Z5198 u90 90),Z909,Z909⟩,⟨Z1836,Z6046,Z1836,Z1836⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7515 u24 24),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4274 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4319,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z973,Z5235,Z973,Z973⟩,⟨(R u109 Z1899 109),(R (R Z6334 u80 80) u108 108),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R Z3123 u108 108),(R Z7566 u52 52),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4655,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,(R (R Z5369 u90 90) u117 117),Z1235,Z1235⟩,⟨(R Z2077 u120 120),(R (R Z6783 u28 28) u80 80),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3475,(R Z7736 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z430 65),Z4819,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1535 126),Z5522,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R Z6999 u28 28) u52 52),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,Z3754⟩,⟨⟨(R u7 Z714 7),(R Z5100 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1735,Z5700,Z1735,Z1735⟩,⟨(R (R Z2740 u54 54) u61 61),Z7320,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4036 u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4372,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,Z5266,Z1082,Z1082⟩,⟨Z1954,(R Z6498 u24 24),Z1954,Z1954⟩,⟨(R u126 Z3306 126),(R Z7594 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4714 u117 117),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1341,(R (R Z5413 u90 90) u117 117),Z1341,Z1341⟩,⟨(R u107 Z2233 107),(R Z6831 u24 24),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3534,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3534,Z3534⟩⟩,⟨⟨(R Z519 u43 43),Z4843,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1581,(R Z5568 u117 117),Z1581,Z1581⟩,⟨Z2560,(R Z7120 u24 24),Z2560,Z2560⟩,Z3792⟩,⟨⟨Z778,(R Z5127 u84 84),Z778,Z778⟩,⟨Z1758,(R Z5748 u117 117),Z1758,Z1758⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7416 u80 80),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4450,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1121,(R Z5315 u90 90),Z1121,Z1121⟩,⟨(R u7 Z1987 7),Z6602,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3359,(R (R Z7650 u28 28) u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z325 71),(R Z4768 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1388,Z5447,Z1388,Z1388⟩,⟨(R Z2264 u43 43),Z6858,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3615,(R Z7808 u108 108),Z3615,Z3615⟩⟩,⟨⟨Z564,(R Z4890 u117 117),Z564,Z564⟩,⟨Z1633,(R Z5604 u117 117),Z1633,Z1633⟩,⟨Z2608,Z7181,Z2608,Z2608⟩,Z3854⟩,⟨⟨Z859,(R (R Z5174 u84 84) u117 117),Z859,Z859⟩,⟨(R u107 Z1808 107),(R Z5853 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2953 121),(R Z7469 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4238 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4539 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5342 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),(R Z6737 u24 24),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3420,(R (R Z7708 u24 24) u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z361 71),(R Z4794 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1447,(R Z5490 u117 117),Z1447,Z1447⟩,⟨(R u109 (R u107 Z2438 107) 109),Z6931,(R u109 (R u107 Z2438 107) 109),(R u109 (R u107 Z2438 107) 109)⟩,Z3656⟩,⟨⟨(R u109 (R u78 Z632 78) 109),(R (R Z5075 u84 84) u90 90),(R u109 (R u78 Z632 78) 109),(R u109 (R u78 Z632 78) 109)⟩,⟨(R u1 Z1668 1),Z5656,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2658,(R Z7247 u24 24),Z2658,Z2658⟩,Z3886⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5204 u90 90) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1847,Z6114,Z1847,Z1847⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7521 u24 24),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4290 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4341,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R Z5243 u117 117),Z1023,Z1023⟩,⟨Z1924,(R Z6362 u28 28),Z1924,Z1924⟩,⟨(R u126 Z3204 126),(R Z7580 u24 24),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4666,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1245 57),(R Z5377 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2081 u120 120),(R Z6795 u24 24),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3503,(R Z7743 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u78 Z467 78),Z4824,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5528 u117 117),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2507,(R Z7042 u24 24),Z2507,Z2507⟩,Z3762⟩,⟨⟨(R u7 Z722 7),(R Z5105 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1741,Z5712,Z1741,Z1741⟩,⟨(R u126 Z2815 126),Z7337,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4403,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5273 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1962,(R Z6514 u24 24),Z1962,Z1962⟩,⟨Z3323,(R Z7614 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4752 u84 84) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1365 u28 28),Z5424,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R Z6835 u24 24) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108)⟩,⟨Z3568,Z7769,Z3568,Z3568⟩⟩,⟨⟨(R u107 Z538 107),Z4849,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1591,Z5579,Z1591,Z1591⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7128 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3806⟩,⟨⟨(R u1 Z814 1),(R Z5133 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,Z5772,Z1762,Z1762⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R (R Z7440 u24 24) u80 80) u108 108),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,Z4195⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4464,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1126,(R Z5321 u90 90),Z1126,Z1126⟩,⟨(R u7 Z1995 7),(R Z6646 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3376,(R (R Z7688 u24 24) u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z329 71),Z4772,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1392,Z5452,Z1392,Z1392⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z6865 u108 108),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3620,(R Z7825 u52 52),Z3620,Z3620⟩⟩,⟨⟨Z586,(R (R Z5057 u84 84) u90 90),Z586,Z586⟩,⟨Z1641,Z5612,Z1641,Z1641⟩,⟨Z2613,(R Z7194 u80 80),Z2613,Z2613⟩,Z3861⟩,⟨⟨Z876,(R Z5181 u84 84),Z876,Z876⟩,⟨Z1820,Z5958,Z1820,Z1820⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u125 125),(R (R (R Z7484 u52 52) u80 80) u108 108),(R (R u121 (R Z2964 u105 105) 121) u125 125),(R (R u121 (R Z2964 u105 105) 121) u125 125)⟩,Z4247⟩⟩,⟨⟨⟨Z160,Z4566,Z160,Z160⟩,⟨(R u71 Z1171 71),(R Z5350 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2042 56),(R Z6749 u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3427,(R Z7715 u24 24),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z367 71),Z4800,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5497,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2456 46),Z6952,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3665⟩,⟨⟨(R u78 Z683 78),(R (R Z5081 u84 84) u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1695 65),Z5661,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2663,(R (R Z7253 u28 28) u108 108),Z2663,Z2663⟩,(R Z3988 u90 90)⟩,⟨⟨Z926,Z5211,Z926,Z926⟩,⟨Z1854,Z6178,Z1854,Z1854⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7526 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4295 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4345,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1054,Z5251,Z1054,Z1054⟩,⟨Z1931,(R Z6406 u24 24),Z1931,Z1931⟩,⟨(R u63 Z3230 63),(R (R Z7586 u24 24) u52 52),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z247,(R Z4679 u117 117),Z247,Z247⟩,⟨(R u121 Z1277 121),(R Z5398 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2141 46),(R Z6808 u28 28),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3512,(R Z7749 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u78 Z479 78),Z4831,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u63 Z1557 63),(R Z5538 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u57 Z2516 57),(R (R Z7078 u80 80) u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3778⟩,⟨⟨(R u71 Z746 71),(R (R Z5111 u84 84) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1749,Z5733,Z1749,Z1749⟩,⟨Z2825,Z7378,Z2825,Z2825⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4416,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1106,(R Z5294 u117 117),Z1106,Z1106⟩,⟨(R Z1971 u110 110),(R Z6534 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3335,(R (R Z7633 u24 24) u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z316 7),(R Z4756 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1372,Z5431,Z1372,Z1372⟩,⟨Z2255,(R Z6840 u28 28),Z2255,Z2255⟩,⟨Z3579,(R Z7778 u108 108),Z3579,Z3579⟩⟩,⟨⟨Z548,Z4861,Z548,Z548⟩,⟨(R Z1603 u127 127),Z5591,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2590,Z7147,Z2590,Z2590⟩,Z3827⟩,⟨⟨(R u65 Z843 65),(R Z5141 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,Z5781,Z1771,Z1771⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R Z7448 u28 28) u80 80),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4490,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R Z5328 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),(R (R Z6694 u52 52) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3385,(R (R Z7692 u24 24) u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z333 71),Z4782,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1430,(R Z5460 u117 117),Z1430,Z1430⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6876 u52 52),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3637,(R Z7846 u52 52),Z3637,Z3637⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z5061 u84 84),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1654,(R Z5634 u117 117),Z1654,Z1654⟩,⟨(R Z2637 u52 52),(R Z7211 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3866⟩,⟨⟨Z880,(R Z5193 u90 90),Z880,Z880⟩,⟨Z1827,Z5998,Z1827,Z1827⟩,⟨Z3018,(R Z7508 u108 108),Z3018,Z3018⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨Z164,(R Z4574 u117 117),Z164,Z164⟩,⟨Z1210,(R Z5357 u90 90),Z1210,Z1210⟩,⟨Z2052,Z6755,Z2052,Z2052⟩,⟨Z3443,(R (R Z7725 u24 24) u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z396 1),Z4806,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1485,Z5509,Z1485,Z1485⟩,⟨Z2463,Z6979,Z2463,Z2463⟩,Z3691⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R (R Z5086 u84 84) u90 90),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R Z1706 u105 105),Z5670,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2700,(R Z7268 u108 108),Z2700,Z2700⟩,Z3998⟩,⟨⟨Z941,(R Z5218 u117 117),Z941,Z941⟩,⟨Z1863,(R Z6226 u52 52),Z1863,Z1863⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7534,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R Z4299 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4314,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),Z5229,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,(R Z6318 u80 80),Z1871,Z1871⟩,⟨Z3119,(R Z7553 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R Z191 u84 84),Z4584,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1232 u120 120),(R Z5366 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2069,(R Z6768 u24 24),Z2069,Z2069⟩,⟨Z3470,(R Z7733 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z421 65),Z4814,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1498 u125 125),(R Z5517 u117 117),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2479 u64 64),(R Z6992 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3732⟩,⟨⟨(R u7 Z707 7),(R Z5095 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,(R Z5694 u117 117),Z1726,Z1726⟩,⟨(R (R Z2717 u84 84) u120 120),Z7286,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4024⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4363,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1074 u117 117),Z5258,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1947 u54 54),Z6446,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7591 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z287 78),Z4703,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5406 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2183 u105 105) u108 108) u110 110),(R Z6825 u108 108),(R (R (R Z2183 u105 105) u108 108) u110 110),(R (R (R Z2183 u105 105) u108 108) u110 110)⟩,⟨Z3528,(R (R Z7759 u28 28) u108 108),Z3528,Z3528⟩⟩,⟨⟨Z514,Z4838,Z514,Z514⟩,⟨(R u63 Z1568 63),Z5549,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u121 Z2547 121),Z7102,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3786⟩,⟨⟨Z765,(R Z5121 u84 84),Z765,Z765⟩,⟨Z1755,Z5741,Z1755,Z1755⟩,⟨(R u63 (R u56 Z2833 56) 63),(R (R Z7409 u52 52) u80 80),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4443,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1116,(R Z5303 u117 117),Z1116,Z1116⟩,⟨(R u7 Z1981 7),(R (R Z6562 u28 28) u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3353,(R Z7646 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z321 71),(R Z4763 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1379,Z5441,Z1379,Z1379⟩,⟨Z2260,(R Z6852 u108 108),Z2260,Z2260⟩,⟨Z3596,Z7798,Z3596,Z3596⟩⟩,⟨⟨Z557,Z4883,Z557,Z557⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5598,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2602,(R Z7167 u108 108),Z2602,Z2602⟩,Z3832⟩,⟨⟨(R u65 Z853 65),(R (R Z5153 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1796 107),(R Z5843 u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7457 u80 80) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4231⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4508,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5336 u90 90) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),(R Z6727 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3413,(R (R Z7701 u24 24) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z339 7),(R Z4789 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5471,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u109 Z2431 109),Z6910,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3647⟩,⟨⟨(R u78 Z628 78),(R Z5071 u84 84),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1659,Z5645,Z1659,Z1659⟩,⟨Z2647,(R Z7241 u24 24),Z2647,Z2647⟩,Z3882⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5201 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1839 u52 52),(R Z6058 u24 24),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7517 u24 24),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4286 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4324,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),Z5237,(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨(R u109 Z1902 109),(R Z6338 u80 80),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u126 Z3200 126),(R Z7568 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4658 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5371 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2078,(R Z6784 u80 80),Z2078,Z2078⟩,⟨Z3498,(R (R Z7737 u28 28) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z440,Z4820,Z440,Z440⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5525,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z7003,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,Z3756⟩,⟨⟨(R u7 Z716 7),(R Z5102 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1736,(R Z5703 u117 117),Z1736,Z1736⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7322 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4382,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1097 u24 24) u30 30),Z5270,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z1956,(R Z6502 u24 24),Z1956,Z1956⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7595 u28 28) u52 52),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z292,(R Z4715 u117 117),Z292,Z292⟩,⟨Z1358,Z5419,Z1358,Z1358⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),(R Z6832 u24 24),(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,⟨Z3563,(R (R Z7765 u28 28) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u107 Z526 107),Z4844,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1582,Z5570,Z1582,Z1582⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7121 u24 24),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3801⟩,⟨⟨(R Z779 u14 14),(R Z5128 u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1759,Z5768,Z1759,Z1759⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7431 u80 80),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4455 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1123,(R Z5316 u90 90),Z1123,Z1123⟩,⟨(R u7 Z1990 7),(R Z6614 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3372,Z7654,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z326 71),Z4769,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1389,Z5448,Z1389,Z1389⟩,⟨(R u109 Z2336 109),(R Z6859 u108 108),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3616,(R Z7810 u52 52),Z3616,Z3616⟩⟩,⟨⟨Z574,Z4892,Z574,Z574⟩,⟨Z1634,Z5606,Z1634,Z1634⟩,⟨Z2610,(R Z7188 u80 80),Z2610,Z2610⟩,Z3858⟩,⟨⟨Z864,(R Z5176 u84 84),Z864,Z864⟩,⟨Z1814,Z5855,Z1814,Z1814⟩,⟨(R u121 Z2955 121),(R (R Z7470 u80 80) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4546,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5345 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,Z6741,Z2030,Z2030⟩,⟨Z3422,(R Z7711 u24 24),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4795 u90 90) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1458,Z5492,Z1458,Z1458⟩,⟨(R u109 (R u107 Z2440 107) 109),(R Z6934 u80 80),(R u109 (R u107 Z2440 107) 109),(R u109 (R u107 Z2440 107) 109)⟩,Z3658⟩,⟨⟨(R u109 (R u78 Z635 78) 109),(R (R Z5076 u84 84) u90 90),(R u109 (R u78 Z635 78) 109),(R u109 (R u78 Z635 78) 109)⟩,⟨(R u1 Z1672 1),Z5657,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2659,(R Z7248 u28 28),Z2659,Z2659⟩,Z3895⟩,⟨⟨(R Z915 u90 90),(R Z5206 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1848,(R Z6126 u24 24),Z1848,Z1848⟩,⟨(R u121 Z3048 121),(R Z7522 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4342,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1032,Z5245,Z1032,Z1032⟩,⟨Z1925,Z6382,Z1925,Z1925⟩,⟨(R u126 Z3206 126),(R Z7581 u24 24),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4667,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5378 u90 90) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2082 u120 120),(R Z6802 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3505,(R (R Z7744 u28 28) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z470,Z4826,Z470,Z470⟩,⟨Z1553,Z5530,Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z7044,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3763⟩,⟨⟨(R u7 Z723 7),(R Z5108 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,(R Z5713 u117 117),Z1743,Z1743⟩,⟨(R u126 Z2816 126),(R (R Z7343 u24 24) u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4407 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z5275,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z1963,(R (R Z6518 u24 24) u108 108),Z1963,Z1963⟩,⟨Z3326,(R Z7623 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z308 7),(R Z4753 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1368,Z5425,Z1368,Z1368⟩,⟨(R u107 (R Z2241 u105 105) 107),(R (R Z6837 u24 24) u52 52),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨Z3570,Z7771,Z3570,Z3570⟩⟩,⟨⟨Z540,Z4852,Z540,Z540⟩,⟨Z1600,(R Z5582 u117 117),Z1600,Z1600⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7135 u28 28) u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3809⟩,⟨⟨(R u1 Z817 1),(R (R Z5134 u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,(R Z5775 u117 117),Z1763,Z1763⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R (R Z7442 u24 24) u52 52) u80 80),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩,Z4198⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4470,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1127,(R (R Z5323 u90 90) u117 117),Z1127,Z1127⟩,⟨(R u7 Z1996 7),Z6678,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3380,(R (R Z7689 u24 24) u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z330 71),Z4774,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1393,Z5454,Z1393,Z1393⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z6867 u52 52),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨Z3632,(R (R Z7828 u52 52) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R Z593 u80 80),(R Z5058 u84 84),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1643,(R Z5613 u117 117),Z1643,Z1643⟩,⟨Z2632,(R Z7195 u80 80),Z2632,Z2632⟩,Z3862⟩,⟨⟨Z877,(R (R Z5183 u84 84) u117 117),Z877,Z877⟩,⟨Z1822,(R Z5970 u80 80),Z1822,Z1822⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7486 u52 52) u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4248⟩⟩,⟨⟨⟨Z161,Z4568,Z161,Z161⟩,⟨(R u71 Z1172 71),(R Z5352 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2044 56),Z6750,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3428,(R (R Z7716 u24 24) u52 52),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z370 71),Z4801,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5499 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u46 Z2458 46),(R Z6961 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3670⟩,⟨⟨(R u78 Z684 78),(R (R Z5082 u84 84) u90 90),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1698 65),Z5665,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R (R Z7255 u28 28) u52 52),Z2665,Z2665⟩,Z3990⟩,⟨⟨Z928,Z5212,Z928,Z928⟩,⟨Z1856,(R Z6190 u24 24),Z1856,Z1856⟩,⟨Z3071,(R (R Z7529 u28 28) u52 52),Z3071,Z3071⟩,(R Z4296 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4346,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1060,Z5252,Z1060,Z1060⟩,⟨(R u46 Z1933 46),(R Z6410 u28 28),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u63 Z3231 63),(R Z7587 u24 24),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z268 u14 14),Z4687,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u121 Z1279 121),(R (R Z5399 u90 90) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2147 46),Z6811,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3515,(R (R Z7750 u28 28) u108 108),Z3515,Z3515⟩⟩,⟨⟨Z481,Z4832,Z481,Z481⟩,⟨(R u63 Z1560 63),Z5540,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2518 57),(R Z7084 u24 24),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3780⟩,⟨⟨(R u71 Z748 71),(R Z5113 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1750,(R Z5734 u117 117),Z1750,Z1750⟩,⟨(R u56 Z2826 56),Z7387,(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4424,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,Z5296,Z1108,Z1108⟩,⟨(R Z1974 u110 110),(R Z6538 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3339,(R Z7634 u24 24),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z317 7),(R Z4757 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1373,Z5433,Z1373,Z1373⟩,⟨Z2256,(R Z6841 u28 28),Z2256,Z2256⟩,⟨Z3589,(R Z7780 u52 52),Z3589,Z3589⟩⟩,⟨⟨Z550,Z4862,Z550,Z550⟩,⟨(R Z1604 u127 127),Z5592,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2592,Z7153,Z2592,Z2592⟩,Z3828⟩,⟨⟨(R u65 Z845 65),(R Z5142 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u43 43),(R Z5784 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2939 57),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4205⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4492,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),(R Z5330 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),(R Z6702 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3386,(R (R (R Z7693 u24 24) u28 28) u108 108),Z3386,Z3386⟩⟩,⟨⟨Z334,(R Z4784 u90 90),Z334,Z334⟩,⟨Z1439,Z5466,Z1439,Z1439⟩,⟨Z2401,Z6877,Z2401,Z2401⟩,⟨Z3641,(R (R Z7849 u52 52) u108 108),Z3641,Z3641⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5063 u84 84),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R Z1655 u80 80),Z5636,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2638 u52 52),(R Z7216 u24 24),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3868⟩,⟨⟨Z881,(R Z5195 u90 90),Z881,Z881⟩,⟨Z1829,Z6002,Z1829,Z1829⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7512 u24 24) u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4264 u90 90)⟩⟩,⟨⟨⟨Z166,(R Z4575 u117 117),Z166,Z166⟩,⟨Z1222,(R Z5358 u90 90),Z1222,Z1222⟩,⟨Z2057,Z6756,Z2057,Z2057⟩,⟨Z3445,(R (R Z7727 u24 24) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z398 1),Z4807,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,Z5511,Z1487,Z1487⟩,⟨(R u46 Z2465 46),(R (R Z6982 u24 24) u28 28),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3696⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R Z5088 u84 84),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1712,Z5687,Z1712,Z1712⟩,⟨Z2706,Z7273,Z2706,Z2706⟩,Z3999⟩,⟨⟨Z943,Z5220,Z943,Z943⟩,⟨(R Z1866 u108 108),(R Z6294 u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7535 u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4300 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4315,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z968 u84 84),(R Z5231 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1893 u45 45),(R Z6322 u80 80),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z3120 u108 108),(R Z7557 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z192 u84 84),Z4650,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5367 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2071,(R Z6779 u80 80),Z2071,Z2071⟩,⟨Z3471,(R Z7734 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z424 65),Z4815,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1499 u125 125),Z5519,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2488,(R Z6994 u28 28),Z2488,Z2488⟩,Z3752⟩,⟨⟨(R u7 Z710 7),(R Z5096 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,Z5696,Z1729,Z1729⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7295 u80 80),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4364,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1075 u117 117),Z5261,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1951,(R Z6450 u24 24),Z1951,Z1951⟩,⟨(R u126 Z3302 126),(R Z7592 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z288 78),Z4704,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5408 u90 90) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2185 u105 105) u108 108) u110 110),(R (R Z6829 u24 24) u28 28),(R (R (R Z2185 u105 105) u108 108) u110 110),(R (R (R Z2185 u105 105) u108 108) u110 110)⟩,⟨Z3530,(R (R Z7761 u28 28) u52 52),Z3530,Z3530⟩⟩,⟨⟨(R Z515 u43 43),Z4839,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u63 Z1569 63),Z5566,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u121 Z2548 121),Z7115,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3787⟩,⟨⟨Z775,(R (R Z5123 u84 84) u117 117),Z775,Z775⟩,⟨Z1756,(R Z5743 u117 117),Z1756,Z1756⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R Z7412 u24 24) u80 80),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4444,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1118,Z5305,Z1118,Z1118⟩,⟨(R u7 Z1984 7),(R Z6586 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3355,(R (R Z7648 u28 28) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4764 u84 84) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1381,Z5443,Z1381,Z1381⟩,⟨Z2261,Z6855,Z2261,Z2261⟩,⟨Z3613,(R Z7799 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z559,Z4884,Z559,Z559⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),Z5601,(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨Z2605,(R (R Z7168 u52 52) u108 108),Z2605,Z2605⟩,Z3833⟩,⟨⟨(R u65 Z854 65),(R Z5155 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1799 107),Z5845,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2949 121),(R Z7461 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4232⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4534,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5338 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z6731,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3415,(R (R Z7703 u24 24) u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z341 7),(R Z4792 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1445 u84 84),Z5488,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u107 Z2432 107),Z6920,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3649⟩,⟨⟨(R u109 (R u78 Z629 78) 109),(R (R Z5073 u84 84) u90 90),(R u109 (R u78 Z629 78) 109),(R u109 (R u78 Z629 78) 109)⟩,⟨(R u1 Z1663 1),(R Z5648 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2649,(R (R Z7244 u24 24) u108 108),Z2649,Z2649⟩,Z3883⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5202 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1844 u52 52),(R Z6062 u28 28),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z3033 57),(R (R Z7518 u24 24) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4288 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4330,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),Z5240,(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨(R u109 Z1908 109),(R (R Z6342 u52 52) u80 80),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u126 Z3201 126),(R (R Z7578 u24 24) u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4659 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5375 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2079 u120 120),(R Z6785 u80 80),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3500,(R (R Z7739 u28 28) u52 52),Z3500,Z3500⟩⟩,⟨⟨Z456,Z4821,Z456,Z456⟩,⟨(R u126 Z1541 126),Z5526,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2504 u80 80) u110 110),Z7017,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3757⟩,⟨⟨(R u7 Z719 7),(R Z5103 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1739,Z5710,Z1739,Z1739⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7333 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4043⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4396,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z5271,(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z1957,(R Z6506 u24 24),Z1957,Z1957⟩,⟨Z3319,(R Z7596 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z293 78),(R Z4716 u117 117),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1363 u28 28),Z5420,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 (R Z2237 u105 105) 107) u108 108),(R Z6833 u24 24),(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108)⟩,⟨Z3564,(R (R Z7766 u28 28) u52 52),Z3564,Z3564⟩⟩,⟨⟨(R u107 Z529 107),(R Z4845 u117 117),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1585,(R Z5573 u117 117),Z1585,Z1585⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7123 u24 24),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3803⟩,⟨⟨(R Z780 u14 14),(R Z5131 u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1760,Z5769,Z1760,Z1760⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z7435 u24 24) u80 80),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4462,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1124,(R Z5317 u90 90),Z1124,Z1124⟩,⟨(R u7 Z1992 7),(R Z6622 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3373,Z7657,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z327 71),Z4770,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1390,Z5449,Z1390,Z1390⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z6861 u52 52),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨Z3617,(R (R Z7813 u52 52) u108 108),Z3617,Z3617⟩⟩,⟨⟨Z575,Z4896,Z575,Z575⟩,⟨Z1637,Z5610,Z1637,Z1637⟩,⟨Z2611,(R (R Z7192 u28 28) u80 80),Z2611,Z2611⟩,Z3859⟩,⟨⟨Z873,(R Z5178 u84 84),Z873,Z873⟩,⟨Z1818,(R Z5858 u117 117),Z1818,Z1818⟩,⟨(R u121 Z2957 121),(R (R Z7472 u52 52) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4245⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4547,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5346 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2036 56),(R Z6744 u108 108),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3424,(R Z7713 u24 24),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z364 71),(R Z4797 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1461,Z5494,Z1461,Z1461⟩,⟨Z2454,(R Z6939 u80 80),Z2454,Z2454⟩,Z3661⟩,⟨⟨(R u109 Z641 109),(R (R Z5077 u84 84) u90 90),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u65 Z1689 65),Z5658,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,(R Z7250 u28 28),Z2660,Z2660⟩,(R Z3980 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5208,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1850,(R Z6130 u28 28),Z1850,Z1850⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7523 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4292 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4343,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1046,Z5247,Z1046,Z1046⟩,⟨(R u46 Z1926 46),(R Z6386 u108 108),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 Z3208 126),(R Z7583 u24 24),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4668,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1274 121),(R Z5380 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,(R Z6804 u52 52),Z2136,Z2136⟩,⟨Z3509,(R (R Z7746 u28 28) u52 52),Z3509,Z3509⟩⟩,⟨⟨(R u78 Z473 78),Z4827,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1554,Z5532,Z1554,Z1554⟩,⟨(R u57 Z2512 57),(R Z7049 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3775⟩,⟨⟨(R u71 Z742 71),(R Z5109 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1744,Z5715,Z1744,Z1744⟩,⟨(R u126 Z2818 126),(R Z7356 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4135 u84 84)⟩⟩,⟨⟨⟨Z35,Z4414,Z35,Z35⟩,⟨Z1103,Z5292,Z1103,Z1103⟩,⟨Z1966,(R (R Z6526 u24 24) u52 52),Z1966,Z1966⟩,⟨Z3328,Z7626,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z309 7),(R Z4754 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1369,(R Z5427 u117 117),Z1369,Z1369⟩,⟨Z2253,(R Z6838 u24 24),Z2253,Z2253⟩,⟨Z3572,(R Z7772 u108 108),Z3572,Z3572⟩⟩,⟨⟨Z546,Z4853,Z546,Z546⟩,⟨(R Z1601 u127 127),Z5587,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2587,(R Z7141 u108 108),Z2587,Z2587⟩,Z3823⟩,⟨⟨(R u1 Z823 1),(R Z5136 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1764,Z5777,Z1764,Z1764⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R Z7444 u28 28) u80 80),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩,Z4199⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4473,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1128,(R Z5325 u90 90),Z1128,Z1128⟩,⟨(R u7 Z1997 7),(R Z6682 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3382,(R (R Z7690 u24 24) u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z331 71),Z4777,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1426,Z5457,Z1426,Z1426⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6870 u108 108),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3633,(R Z7843 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5059 u84 84),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1650,Z5615,Z1650,Z1650⟩,⟨(R Z2634 u52 52),(R (R Z7198 u80 80) u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3863⟩,⟨⟨Z878,(R Z5185 u84 84),Z878,Z878⟩,⟨Z1823,(R Z5986 u24 24),Z1823,Z1823⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7490 u24 24),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨Z162,Z4570,Z162,Z162⟩,⟨(R u71 Z1174 71),(R Z5353 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2047 56),(R Z6753 u24 24),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3430,(R Z7717 u24 24),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z389 1),Z4802,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5501,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2459,Z6964,Z2459,Z2459⟩,Z3671⟩,⟨⟨(R u78 Z686 78),(R (R Z5083 u84 84) u90 90),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1701 65),Z5666,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2694,Z7258,Z2694,Z2694⟩,Z3995⟩,⟨⟨Z938,Z5215,Z938,Z938⟩,⟨Z1857,(R Z6194 u28 28),Z1857,Z1857⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7531,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R (R Z4297 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4353 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1070,Z5253,Z1070,Z1070⟩,⟨(R u46 Z1935 46),Z6414,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7588 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z269 u14 14),Z4688,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u121 Z1280 121),(R Z5401 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2149 46),Z6813,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3517,(R (R Z7752 u28 28) u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z484 78),Z4833,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u63 Z1562 63),Z5544,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 Z2535 121),Z7090,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3782⟩,⟨⟨(R u71 Z749 71),(R Z5115 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1752,Z5736,Z1752,Z1752⟩,⟨(R u63 (R u56 Z2827 56) 63),(R (R Z7400 u24 24) u80 80),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4430,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1113,Z5298,Z1113,Z1113⟩,⟨(R Z1975 u110 110),(R Z6542 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3341,(R Z7637 u24 24),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z318 71),(R Z4758 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1374,Z5436,Z1374,Z1374⟩,⟨Z2257,(R Z6843 u28 28),Z2257,Z2257⟩,⟨Z3591,(R Z7787 u108 108),Z3591,Z3591⟩⟩,⟨⟨Z551,Z4863,Z551,Z551⟩,⟨(R Z1605 u127 127),Z5593,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2596,(R Z7154 u108 108),Z2596,Z2596⟩,Z3829⟩,⟨⟨(R u65 Z847 65),(R (R Z5144 u84 84) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z5838,Z1788,Z1788⟩,⟨(R u57 Z2941 57),(R (R (R Z7451 u28 28) u52 52) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4226⟩⟩,⟨⟨⟨Z88,Z4494,Z88,Z88⟩,⟨(R u7 Z1145 7),(R Z5333 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),(R Z6710 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3388,(R (R (R Z7695 u24 24) u28 28) u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z335 7),(R Z4785 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5467,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R Z2423 u43 43) u45 45),(R (R Z6879 u52 52) u108 108),(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,Z3642⟩,⟨⟨Z599,(R Z5066 u84 84),Z599,Z599⟩,⟨(R Z1656 u80 80),Z5638,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2642,(R Z7217 u28 28),Z2642,Z2642⟩,Z3875⟩,⟨⟨Z882,(R Z5196 u90 90),Z882,Z882⟩,⟨Z1831,(R Z6014 u108 108),Z1831,Z1831⟩,⟨(R u57 Z3020 57),(R Z7513 u24 24),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4576 u117 117),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1229 u84 84),(R (R Z5359 u90 90) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2058,Z6757,Z2058,Z2058⟩,⟨Z3446,(R (R (R Z7728 u24 24) u52 52) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z404 1),(R Z4809 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1495 u125 125),Z5514,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u46 Z2467 46),(R Z6983 u24 24),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3725⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R Z5089 u84 84),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1713,Z5688,Z1713,Z1713⟩,⟨(R Z2713 u120 120),(R Z7274 u108 108),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z4004⟩,⟨⟨Z958,Z5223,Z958,Z958⟩,⟨(R Z1868 u108 108),(R Z6298 u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z3102,(R Z7537 u52 52),Z3102,Z3102⟩,(R Z4306 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4316,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,Z5233,Z969,Z969⟩,⟨Z1894,(R Z6330 u80 80),Z1894,Z1894⟩,⟨(R Z3121 u108 108),(R Z7563 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z194,Z4652,Z194,Z194⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5368 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2074,(R (R Z6782 u24 24) u80 80),Z2074,Z2074⟩,⟨Z3472,(R Z7735 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z427 65),Z4816,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1530 126),Z5521,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z6997 u28 28) u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3753⟩,⟨⟨(R u7 Z713 7),(R (R Z5098 u84 84) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1734,(R Z5698 u117 117),Z1734,Z1734⟩,⟨Z2735,(R Z7301 u80 80),Z2735,Z2735⟩,(R Z4034 u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4371,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R Z5264 u117 117),Z1076,Z1076⟩,⟨Z1953,(R (R Z6494 u24 24) u28 28),Z1953,Z1953⟩,⟨(R u126 Z3303 126),(R (R Z7593 u28 28) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4713 u117 117),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5410 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2187 u105 105) u110 110),(R Z6830 u24 24),(R (R Z2187 u105 105) u110 110),(R (R Z2187 u105 105) u110 110)⟩,⟨Z3531,(R Z7762 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z518 u43 43),Z4842,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1580,Z5567,Z1580,Z1580⟩,⟨(R Z2556 u117 117),(R Z7119 u24 24),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3789⟩,⟨⟨Z777,(R Z5125 u84 84),Z777,Z777⟩,⟨Z1757,Z5745,Z1757,Z1757⟩,⟨(R u63 Z2836 63),(R (R Z7413 u28 28) u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4181 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4448,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1119,(R Z5308 u117 117),Z1119,Z1119⟩,⟨(R u7 Z1986 7),(R Z6594 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3357,(R Z7649 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z324 71),(R Z4766 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1384,Z5444,Z1384,Z1384⟩,⟨Z2262,Z6856,Z2262,Z2262⟩,⟨Z3614,(R Z7801 u52 52),Z3614,Z3614⟩⟩,⟨⟨Z561,Z4887,Z561,Z561⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5602,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2607,Z7176,Z2607,Z2607⟩,Z3835⟩,⟨⟨(R u65 Z856 65),(R Z5172 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1805 107),(R Z5848 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2951 121),(R (R Z7464 u80 80) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4235⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4535,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5340 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),(R Z6733 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3417,(R Z7705 u24 24),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z343 7),(R Z4793 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5489,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 Z2434 107),Z6926,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3651⟩,⟨⟨(R u78 Z631 78),(R (R Z5074 u84 84) u90 90),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u1 Z1666 1),Z5653,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2655,(R (R Z7246 u24 24) u52 52),Z2655,Z2655⟩,Z3884⟩,⟨⟨(R Z913 u84 84),(R Z5203 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1845,(R Z6094 u52 52),Z1845,Z1845⟩,⟨(R u121 Z3046 121),(R (R Z7520 u24 24) u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4289 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4332,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),Z5241,(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨(R Z1920 u117 117),(R Z6358 u24 24),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z3203 126),(R Z7579 u24 24),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4660 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1244 57),(R Z5376 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2080 u120 120),(R (R Z6789 u80 80) u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3501,(R Z7741 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z462 u14 14),(R Z4822 u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5527,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z7038 u80 80),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,Z3761⟩,⟨⟨(R u7 Z720 7),(R Z5104 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1740,Z5711,Z1740,Z1740⟩,⟨(R (R Z2744 u54 54) u61 61),Z7334,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4400,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),Z5272,(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z1960,(R Z6510 u24 24),Z1960,Z1960⟩,⟨Z3322,Z7613,Z3322,Z3322⟩⟩,⟨⟨Z296,(R Z4751 u84 84),Z296,Z296⟩,⟨(R Z1364 u28 28),Z5421,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u108 108),(R Z6834 u24 24),(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108)⟩,⟨Z3566,(R (R Z7768 u28 28) u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u107 Z535 107),Z4847,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1590,Z5575,Z1590,Z1590⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z7126 u24 24) u52 52),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3805⟩,⟨⟨Z783,(R Z5132 u84 84),Z783,Z783⟩,⟨Z1761,(R Z5770 u117 117),Z1761,Z1761⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7437 u24 24) u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4463,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1125,(R Z5320 u90 90),Z1125,Z1125⟩,⟨(R u7 Z1993 7),(R Z6638 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3375,(R Z7678 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z328 71),Z4771,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1391,(R Z5450 u117 117),Z1391,Z1391⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z6864,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨Z3619,(R Z7823 u108 108),Z3619,Z3619⟩⟩,⟨⟨Z580,(R Z4899 u117 117),Z580,Z580⟩,⟨Z1639,Z5611,Z1639,Z1639⟩,⟨Z2612,(R Z7193 u80 80),Z2612,Z2612⟩,Z3860⟩,⟨⟨Z875,(R (R Z5179 u84 84) u117 117),Z875,Z875⟩,⟨Z1819,(R Z5864 u117 117),Z1819,Z1819⟩,⟨(R u121 Z2962 121),(R (R Z7481 u52 52) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4246⟩⟩,⟨⟨⟨Z141,Z4564,Z141,Z141⟩,⟨(R u71 Z1169 71),(R (R Z5348 u90 90) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,Z6745,Z2041,Z2041⟩,⟨Z3425,(R (R Z7714 u24 24) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z366 71),Z4799,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5495 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2455 46),Z6950,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3663⟩,⟨⟨(R u109 Z644 109),(R (R Z5078 u84 84) u90 90),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1692 65),(R Z5659 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,(R Z7252 u28 28),Z2661,Z2661⟩,Z3983⟩,⟨⟨Z917,Z5210,Z917,Z917⟩,⟨Z1851,(R Z6162 u52 52),Z1851,Z1851⟩,⟨(R u121 Z3059 121),(R Z7524 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4344,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1051,Z5248,Z1051,Z1051⟩,⟨Z1928,(R Z6394 u52 52),Z1928,Z1928⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R (R Z7584 u24 24) u108 108),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4675,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5397 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2138,(R Z6807 u24 24),Z2138,Z2138⟩,⟨Z3510,(R Z7747 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u78 Z477 78),Z4828,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1556,Z5535,Z1556,Z1556⟩,⟨(R u57 Z2515 57),(R Z7075 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3776⟩,⟨⟨(R u71 Z745 71),(R Z5110 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,Z5732,Z1746,Z1746⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z7358 u28 28) u108 108),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4415,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,Z5293,Z1105,Z1105⟩,⟨Z1969,(R Z6530 u24 24),Z1969,Z1969⟩,⟨Z3333,(R Z7632 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z315 7),(R Z4755 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1370,Z5429,Z1370,Z1370⟩,⟨Z2254,(R Z6839 u28 28),Z2254,Z2254⟩,⟨Z3575,Z7777,Z3575,Z3575⟩⟩,⟨⟨Z547,Z4857,Z547,Z547⟩,⟨(R Z1602 u127 127),Z5588,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2589,(R Z7143 u52 52),Z2589,Z2589⟩,Z3826⟩,⟨⟨(R u65 Z840 65),(R Z5138 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z5779 u117 117),Z1765,Z1765⟩,⟨(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R (R Z7446 u28 28) u80 80),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64)⟩,Z4202⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4488,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R Z5327 u90 90),Z1129,Z1129⟩,⟨(R u71 Z2007 71),(R Z6690 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3384,(R (R Z7691 u24 24) u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z332 71),Z4778,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1427,Z5458,Z1427,Z1427⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6874 u108 108),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3635,(R (R Z7844 u52 52) u108 108),Z3635,Z3635⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5060 u84 84),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R Z1653 u80 80),Z5632,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2635 u52 52),(R Z7204 u24 24),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3864⟩,⟨⟨Z879,(R (R Z5188 u84 84) u117 117),Z879,Z879⟩,⟨Z1825,(R Z5990 u28 28),Z1825,Z1825⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7491 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨Z163,Z4571,Z163,Z163⟩,⟨(R u71 Z1175 71),(R Z5356 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2049 56),(R Z6754 u28 28),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3441,(R (R Z7723 u24 24) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z392 1),Z4803,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1476,(R Z5504 u117 117),Z1476,Z1476⟩,⟨Z2461,(R Z6972 u28 28),Z2461,Z2461⟩,Z3690⟩,⟨⟨(R u78 Z695 78),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1704 65),(R Z5668 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2695,(R Z7261 u108 108),Z2695,Z2695⟩,Z3996⟩,⟨⟨Z940,Z5216,Z940,Z940⟩,⟨Z1860,Z6206,Z1860,Z1860⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7532,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4298 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4355 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1072 u117 117),(R Z5254 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1937,(R Z6434 u108 108),Z1937,Z1937⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7589 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z270,(R Z4695 u117 117),Z270,Z270⟩,⟨(R Z1282 u90 90),(R Z5403 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2151,(R Z6814 u108 108),Z2151,Z2151⟩,⟨Z3519,(R (R Z7755 u28 28) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R Z490 u90 90),(R Z4834 u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u63 Z1563 63),Z5545,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2541 121),(R Z7096 u24 24),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3783⟩,⟨⟨(R u71 Z751 71),(R Z5117 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1753,Z5738,Z1753,Z1753⟩,⟨(R u56 Z2829 56),(R Z7404 u80 80),(R u56 Z2829 56),(R u56 Z2829 56)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4431,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,(R Z5299 u117 117),Z1114,Z1114⟩,⟨(R Z1976 u110 110),(R Z6550 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3351,(R (R Z7641 u24 24) u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z319 71),(R Z4761 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1375,Z5437,Z1375,Z1375⟩,⟨Z2258,(R (R Z6844 u28 28) u108 108),Z2258,Z2258⟩,⟨Z3593,Z7790,Z3593,Z3593⟩⟩,⟨⟨Z553,(R Z4864 u117 117),Z553,Z553⟩,⟨Z1606,(R Z5594 u117 117),Z1606,Z1606⟩,⟨Z2598,Z7155,Z2598,Z2598⟩,Z3830⟩,⟨⟨(R u65 Z849 65),(R Z5150 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u43 43),(R Z5839 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2946 57),(R Z7454 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4227⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4495,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5334 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),(R Z6720 u24 24),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3390,(R (R Z7696 u24 24) u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z336 7),(R Z4787 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5468,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u109 (R u107 Z2428 107) 109),(R Z6880 u108 108),(R u109 (R u107 Z2428 107) 109),(R u109 (R u107 Z2428 107) 109)⟩,Z3644⟩,⟨⟨(R Z620 u14 14),(R Z5067 u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1657 u80 80),(R Z5639 u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2645,Z7231,Z2645,Z2645⟩,Z3880⟩,⟨⟨Z897,(R Z5197 u90 90),Z897,Z897⟩,⟨Z1833,(R Z6022 u52 52),Z1833,Z1833⟩,⟨(R u57 Z3022 57),(R Z7514 u24 24),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4268 u90 90)⟩⟩,⟨⟨⟨Z189,Z4582,Z189,Z189⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5361 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2061,Z6759,Z2061,Z2061⟩,⟨Z3449,(R (R Z7729 u24 24) u108 108),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z415 65),Z4811,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1496 u125 125),Z5515,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u46 Z2469 46),(R Z6985 u24 24),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3727⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5090 u84 84),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1723,(R Z5689 u117 117),Z1723,Z1723⟩,⟨(R (R Z2714 u84 84) u120 120),Z7275,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z4010⟩,⟨⟨(R Z964 u84 84),Z5225,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1869 u108 108),(R (R Z6306 u24 24) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z3115,Z7547,Z3115,Z3115⟩,(R Z4307 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29880 ok29880)
