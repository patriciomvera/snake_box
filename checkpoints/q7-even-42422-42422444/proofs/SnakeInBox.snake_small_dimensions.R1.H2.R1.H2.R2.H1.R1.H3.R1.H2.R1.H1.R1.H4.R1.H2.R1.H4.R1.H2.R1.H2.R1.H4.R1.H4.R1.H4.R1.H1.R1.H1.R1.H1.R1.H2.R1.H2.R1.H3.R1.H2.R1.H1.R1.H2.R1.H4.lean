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
private def s33149 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123154362794024) (lf 90117) (lf 90117)) (node (lf 88253503491431971867082756) (lf 1035944469373550632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12101460473106039095364) (lf 1103464381204840456) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 135256306630834) (lf 891795194289324054) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 79791760605869320014209030) (lf 954868683179196480) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3154468903) (lf 9150611975841031946284) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 1103489672254357546) (lf 16040714443) (lf 16040714443)) (node (lf 3244301) (lf 828755800930730020) (lf 3244301) (lf 3244301))) (node (node (lf 14026940557) (lf 774702702281457688) (lf 14026940557) (lf 14026940557)) (node (lf 136902151184567) (lf 7527172402059630149686) (lf 136902151184567) (lf 136902151184567)) (node (lf 1576312652513787934) (lf 891787497707929608) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3522871) (lf 108863999901766) (lf 3522871) (lf 3522871))) (node (node (lf 10404224882845061103626) (lf 9150620972045170425880) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 140750441906360) (lf 8265096213702441074752) (lf 140750441906360) (lf 140750441906360)) (node (lf 131407277777095) (lf 6272586616372495335436) (lf 131407277777095) (lf 131407277777095)) (lf 3457393))) (node (node (node (lf 1597573) (lf 94565113888779) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 954857684640104492) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1044949476249747592) (lf 1103473177566429196) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2023607) (lf 7305793441184017317910) (lf 2023607) (lf 2023607))) (node (node (lf 1663115) (lf 954873077803057159) (lf 1663115) (lf 1663115)) (node (lf 368681) (lf 900825483422728244) (lf 368681) (lf 368681)) (node (lf 114912724066449) (lf 1103512763743715396) (lf 114912724066449) (lf 114912724066449)) (node (lf 3211543) (lf 127554355396644) (lf 3211543) (lf 3211543))) (node (node (lf 46732801155093) (lf 1026904284635496472) (lf 46732801155093) (lf 46732801155093)) (node (lf 105016045559979) (lf 8486511180285328752694) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510288929) (lf 7674593206973476683784) (lf 6510288929) (lf 6510288929)) (node (lf 3342661) (lf 1044949475510583358) (lf 3342661) (lf 3342661))) (node (node (lf 103364428988556) (lf 105557411659816) (lf 103364428988556) (lf 103364428988556)) (node (lf 55531042086981) (lf 9150503904843137646664) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266164902) (lf 882806691430170636) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3383707))) (node (node (node (lf 4630585349) (lf 7113965575) (lf 4630585349) (lf 4630585349)) (node (lf 58827831877675) (lf 7822257251347178405932) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082885) (lf 1103486372377247766) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007277) (lf 1044928582373425178) (lf 2007277) (lf 2007277))) (node (node (lf 253963) (lf 1117009264881107028) (lf 253963) (lf 253963)) (node (lf 837769598262853778) (lf 1026932871938015284) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16376307860) (lf 134706148212846) (lf 16376307860) (lf 16376307860)) (node (lf 3195173) (lf 7674737338654227218470) (lf 3195173) (lf 3195173))) (node (node (lf 10256632915856673923078) (lf 8264979098121896673304) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 35738356244535) (lf 8265042167208377647162) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 7453367386077380771848) (lf 15504007363) (lf 15504007363)) (node (lf 3342673) (lf 1044949476047454278) (lf 3342673) (lf 3342673))) (node (node (lf 12819095703) (lf 100062672109608) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 954875278302806092) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676941) (lf 675621313871790100) (lf 15906676941) (lf 15906676941)) (lf 837753097467133959))) (node (node (node (lf 13221798021) (lf 1116992772206690358) (lf 13221798021) (lf 13221798021)) (node (lf 1351104630041640972) (lf 8412616112101741101100) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465227) (lf 1103489671851704356) (lf 5436465227) (lf 5436465227)) (node (lf 3252619) (lf 104459510726688) (lf 3252619) (lf 3252619))) (node (node (lf 1433759) (lf 136348502524010) (lf 1433759) (lf 1433759)) (node (lf 105015777091735) (lf 126450951569460) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865689) (lf 675614713043927048) (lf 66526426865689) (lf 66526426865689)) (node (lf 3375405) (lf 1044946175633473578) (lf 3375405) (lf 3375405))) (node (node (lf 48930482233367) (lf 8412616101106624823320) (lf 48930482233367) (lf 48930482233367)) (node (lf 7084410014100092207262) (lf 1026922976736215098) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 130307497435301) (lf 666609712812425228) (lf 130307497435301) (lf 130307497435301)) (lf 3506533)) (node (node (lf 12013838499) (lf 105560230330408) (lf 12013838499) (lf 12013838499)) (node (lf 13893181639) (lf 9150611997831264501844) (lf 13893181639) (lf 13893181639)) (node (lf 16040706222) (lf 1044939577087213588) (lf 16040706222) (lf 16040706222)) (lf 1116976278524854283)))) (node (node (node (node (lf 155655) (lf 136347495235595) (lf 155655) (lf 155655)) (node (lf 94569074278532) (lf 1035951066443415592) (lf 94569074278532) (lf 94569074278532)) (node (lf 110514274869385) (lf 1103473177297993736) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023543) (lf 828753600967917590) (lf 2023543) (lf 2023543))) (node (node (lf 7379382255801213173892) (lf 1008911878707740736) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449468967) (lf 900819985864507444) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 134703463465030) (lf 1712209) (lf 1712209)) (node (lf 3162383) (lf 855785095276511268) (lf 3162383) (lf 3162383))) (node (node (lf 1543675923) (lf 7379472332187444281368) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 900819988146356278) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321423) (lf 6272631650169745866760) (lf 15101321423) (lf 15101321423)) (node (lf 3473723) (lf 114361558040656) (lf 3473723) (lf 3473723))) (node (node (lf 1302683) (lf 837764092583575592) (lf 1302683) (lf 1302683)) (node (lf 5570601027) (lf 9150539929242110165056) (lf 5570601027) (lf 5570601027)) (node (lf 128108608413863) (lf 76971719786508) (lf 128108608413863) (lf 128108608413863)) (lf 3252619))) (node (node (node (lf 1597575) (lf 102263909990452) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 94565113954348) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175328513094859710474) (lf 1103512759985618956) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 206716307161176) (lf 891795195497594902) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 81000834017446539126980612) (lf 1035937874518523976) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 335889) (lf 1026926274868150324) (lf 335889) (lf 335889)) (node (lf 8265082710607389065360) (lf 1103512763877933126) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3326231) (lf 882806693175001126) (lf 3326231) (lf 3326231))) (node (node (lf 117108257235091) (lf 6863008534118911098904) (lf 117108257235091) (lf 117108257235091)) (node (lf 855787295844221098) (lf 1026920777712959542) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 140752589668560) (lf 765686709349597192) (lf 140752589668560) (lf 140752589668560)) (node (lf 3260743) (lf 1071984267414585406) (lf 3260743) (lf 3260743))) (node (node (lf 2214846487) (lf 123151745187880) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853827) (lf 9150539933640156676168) (lf 117111478853827) (lf 117111478853827)) (node (lf 136904835915977) (lf 1071957875780075532) (lf 136904835915977) (lf 136904835915977)) (lf 3539327))) (node (node (node (lf 2483200005) (lf 136347495333899) (lf 2483200005) (lf 2483200005)) (node (lf 102816082665643) (lf 9150422824656682041388) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 134705744920602) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986733119) (lf 127553684307994) (lf 7986733119) (lf 7986733119))) (node (node (lf 81605370723245044590002182) (lf 1026943869671735392) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169328347742228) (lf 1008922871206674484) (lf 169328347742228) (lf 169328347742228)) (node (lf 16577716375) (lf 6051162634893771505672) (lf 16577716375) (lf 16577716375)) (node (lf 3227943) (lf 936839987864404006) (lf 3227943) (lf 3227943))) (node (node (lf 10671562903) (lf 9150422813661565763608) (lf 10671562903) (lf 10671562903)) (node (lf 4228341815) (lf 7822338323837052616762) (lf 4228341815) (lf 4228341815)) (node (lf 195719848542276) (lf 7453376393276635529224) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342681) (lf 1044949476315889738) (lf 3342681) (lf 3342681))) (node (node (lf 53330676293657) (lf 918836583665713192) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412634141899923931268) (lf 1008918473831350348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1957999) (lf 127553281196052) (lf 1957999) (lf 1957999)) (lf 864774695634010123))) (node (node (node (lf 319495) (lf 864793387331960843) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 8265060173910305767468) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 134705745002532) (lf 5302214727) (lf 5302214727)) (node (lf 3449251) (lf 127556502716448) (lf 3449251) (lf 3449251))) (node (node (lf 1187857) (lf 83566373699608) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 7527109351664846848054) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426767385) (lf 7010438362724686807048) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211569) (lf 1071950177185234986) (lf 3211569) (lf 3211569))) (node (node (lf 48929945329673) (lf 8265060162915189489688) (lf 48929945329673) (lf 48929945329673)) (node (lf 864796144030826654) (lf 7527172407557188288576) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9003074083391570215076) (lf 828743704692031500) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424615)) (node (node (lf 15235080355) (lf 1008916274136809512) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 8486529217773582450784) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 24696963152) (lf 8191246162823429537812) (lf 24696963152) (lf 24696963152)) (lf 102258474024971)))) (node (node (node (node (lf 286739) (lf 837764097751072812) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 1117018059967332392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035269) (lf 1103490769484300296) (lf 128107132035269) (lf 128107132035269)) (node (lf 974951) (lf 855785094336987158) (lf 974951) (lf 974951))) (node (node (lf 1138699) (lf 1035933476472012864) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 1026920777309929524) (lf 16040452267) (lf 16040452267)) (node (lf 6510223437) (lf 134706147819630) (lf 6510223437) (lf 6510223437)) (node (lf 3293455) (lf 7305766427282834440228) (lf 3293455) (lf 3293455))) (node (node (lf 10134659219) (lf 9150359763266782461976) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261784) (lf 8412634131997808754742) (lf 136352328261784) (lf 136352328261784)) (node (lf 1843297) (lf 7453223270889304653832) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 7305793463174249873470) (lf 3350935) (lf 3350935))) (node (node (lf 12550660251) (lf 954857684640038952) (lf 12550660251) (lf 12550660251)) (node (lf 15235326147) (lf 1026926275271098432) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941383) (lf 1044925282898968588) (lf 135805726941383) (lf 135805726941383)) (lf 3449251))) (node (node (node (lf 1335443) (lf 109960491499572) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652230) (lf 7379517379178834346028) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 927853687049044106) (lf 1103489670777962516) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1153058410315284712) (lf 936831191771381782) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 112711552868493) (lf 1117004866834595916) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 918844280247222324) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229187940496) (lf 134704133767248) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3277083) (lf 101166210547750) (lf 3277083) (lf 3277083))) (node (node (lf 117108257235077) (lf 7822239225953552613400) (lf 117108257235077) (lf 117108257235077)) (node (lf 855786745484361882) (lf 7379562422871689527354) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 17181712592) (lf 936849886690279432) (lf 17181712592) (lf 17181712592)) (node (lf 3490121) (lf 1044943978355015748) (lf 3490121) (lf 3490121))) (node (node (lf 4228112411) (lf 136347495333928) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 1026930673317609544) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108541542600) (lf 882782498684698636) (lf 128108541542600) (lf 128108541542600)) (lf 105562176487435))) (node (node (node (lf 10000343173) (lf 837769595577647158) (lf 10000343173) (lf 10000343173)) (node (lf 783720904639398026) (lf 8265006130714777223212) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323533) (lf 134703328296992) (lf 130306155323533) (lf 130306155323533)) (node (lf 210014640521278) (lf 891803990382395424) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1433745) (lf 1117015861950873696) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578662) (lf 1117009263874179124) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16510599318) (lf 7305541231908302716936) (lf 16510599318) (lf 16510599318)) (node (lf 3408169) (lf 1071947978161979430) (lf 3408169) (lf 3408169))) (node (node (lf 12282159251) (lf 8265006119719660945432) (lf 12282159251) (lf 12282159251)) (node (lf 96111964126363120197550110) (lf 8265096210403906191418) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 195719848296484) (lf 909801897425715208) (lf 195719848296484) (lf 195719848296484)) (node (lf 3318163) (lf 999913472794493008) (lf 3318163) (lf 3318163))) (node (node (lf 87046201075363972919787536) (lf 1035930175722176552) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1630279) (lf 1035940071595622476) (lf 1630279) (lf 1630279)) (node (lf 909415) (lf 828753600833699860) (lf 909415) (lf 909415)) (lf 1008889888743620632))) (node (node (node (lf 1368199) (lf 954865384644313146) (lf 1368199) (lf 1368199)) (node (lf 1062952877763674252) (lf 8412670155297269645356) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449731143) (lf 1103486373450989606) (lf 7449731143) (lf 7449731143)) (node (lf 3178761) (lf 127557308121120) (lf 3178761) (lf 3178761))) (node (node (lf 5435957261) (lf 900803493189976088) (lf 5435957261) (lf 5435957261)) (node (lf 135801968320663) (lf 837769593363054646) (lf 135801968320663) (lf 135801968320663)) (node (lf 1818778) (lf 675614716802023432) (lf 1818778) (lf 1818778)) (node (lf 3375413) (lf 104465953390654) (lf 3375413) (lf 3375413))) (node (node (lf 101715094462601) (lf 8412670144302153367576) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223028256) (lf 8486403099391829803072) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400242012121219142) (lf 7453151215494289850380) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391851)) (node (node (lf 1351717) (lf 1117002666804314152) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 9150621011627589025888) (lf 40136939708425) (lf 40136939708425)) (node (lf 679987) (lf 999880487445659668) (lf 679987) (lf 679987)) (lf 109960491499560)))) (node (node (node (node (lf 1106053) (lf 1008900883591462956) (lf 1106053) (lf 1106053)) (node (lf 56628540153895) (lf 819749693805723692) (lf 56628540153895) (lf 56628540153895)) (node (lf 1044949476249747652) (lf 134705744773128) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2040055) (lf 127555698081814) (lf 2040055) (lf 2040055))) (node (node (lf 614411) (lf 1116998268757737483) (lf 614411) (lf 614411)) (node (lf 4362461225) (lf 900822184887795764) (lf 4362461225) (lf 4362461225)) (node (lf 114912858317001) (lf 1103490773510832196) (lf 114912858317001) (lf 114912858317001)) (node (lf 3227925) (lf 1044943976207532068) (lf 3227925) (lf 3227925))) (node (node (lf 12013723795) (lf 900803493190074392) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629418) (lf 8486457137089800208438) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690018385) (lf 6272640657369000624136) (lf 53332690018385) (lf 53332690018385)) (node (lf 3547567) (lf 891817185730150462) (lf 3547567) (lf 3547567))) (node (node (lf 12684796045) (lf 94565113888808) (lf 12684796045) (lf 12684796045)) (node (lf 1613893) (lf 7822338331533634011208) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 7010528436916257636364) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3187075))) (node (node (node (lf 1089541) (lf 123151745187851) (lf 1089541) (lf 1089541)) (node (lf 2751782921) (lf 8412535047308448284716) (lf 2751782921) (lf 2751782921)) (node (lf 44535388921869) (lf 1103512760522489876) (lf 44535388921869) (lf 44535388921869)) (node (lf 1153058410180968632) (lf 127553415872534) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 13758734477) (lf 1026937272601968724) (lf 13758734477) (lf 13758734477)) (node (lf 12282388643) (lf 109958276907060) (lf 12282388643) (lf 12282388643)) (node (lf 5973385237) (lf 134705073340504) (lf 5973385237) (lf 5973385237)) (node (lf 3244321) (lf 855775194571587622) (lf 3244321) (lf 3244321))) (node (node (lf 30238650343447) (lf 9150404799263056248856) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953559213) (lf 8412580091001303466042) (lf 12953559213) (lf 12953559213)) (node (lf 7181492323) (lf 855758701897170952) (lf 7181492323) (lf 7181492323)) (node (lf 3342667) (lf 999906875724726340) (lf 3342667) (lf 3342667))) (node (node (lf 6375858207) (lf 918834384642424872) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853765) (lf 1117002666804592712) (lf 117111478853765) (lf 117111478853765)) (node (lf 1630363545429098570) (lf 999876089399148556) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 774702707851493400))) (node (node (node (lf 11074117765) (lf 954863185889493046) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 9150449846254446313516) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697804) (lf 134705073340448) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 141303889002688) (lf 104465953177632) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1695883) (lf 1117018059967332363) (lf 1695883) (lf 1695883)) (node (lf 105015777091763) (lf 1117015860944044084) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769429) (lf 666607513789169672) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195179) (lf 8191210146121038413866) (lf 3195179) (lf 3195179))) (node (node (lf 18143619768341) (lf 9150449835259330035736) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691372719) (lf 8412724206189379584058) (lf 106115691372719) (lf 106115691372719)) (node (lf 130307497681093) (lf 127552476348424) (lf 130307497681093) (lf 130307497681093)) (node (lf 3375461) (lf 127558247759960) (lf 3375461) (lf 3375461))) (node (node (lf 3422855203) (lf 918839882200645672) (lf 3422855203) (lf 3422855203)) (node (lf 12027736542807803314182) (lf 8486511196778003169364) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449960551) (lf 1044928581970771988) (lf 7449960551) (lf 7449960551)) (lf 83569997447179))) (node (node (node (lf 40134926082057) (lf 1116994970222805003) (lf 40134926082057) (lf 40134926082057)) (node (lf 385067) (lf 8412724198492798189612) (lf 385067) (lf 385067)) (node (lf 14966989007) (lf 1103496269055787046) (lf 14966989007) (lf 14966989007)) (node (lf 3293449) (lf 828753601907441700) (lf 3293449) (lf 3293449))) (node (node (lf 270353) (lf 1026904284635398168) (lf 270353) (lf 270353)) (node (lf 9076626847213796245654) (lf 8265006136212335362102) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794709) (lf 747672307484590088) (lf 794709) (lf 794709)) (node (lf 3522869) (lf 936856486981271620) (lf 3522869) (lf 3522869))) (node (node (lf 101165338640532) (lf 8412724187497681911832) (lf 101165338640532) (lf 101165338640532)) (node (lf 1153027620231151800) (lf 8265060184905422045248) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407277777123) (lf 1044916486805815308) (lf 131407277777123) (lf 131407277777123)) (lf 3285391)) (node (node (lf 55528894308389) (lf 112157300195368) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933703852101) (lf 1117018059967381604) (lf 48933703852101) (lf 48933703852101)) (node (lf 2007219) (lf 738672804677025814) (lf 2007219) (lf 2007219)) (lf 116553870016519))))) (node (node (node (node (node (lf 155653) (lf 7113867275) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 116555346772008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12101460473106039078920) (lf 1103466580228128776) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2040053) (lf 82469277925398) (lf 2040053) (lf 2040053))) (node (node (lf 110511187370117) (lf 954868679756480523) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228243499) (lf 9150620983040286703660) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 1103490771766001706) (lf 14966972615) (lf 14966972615)) (node (lf 3260685) (lf 7010528450110397169700) (lf 3260685) (lf 3260685))) (node (node (lf 14026940553) (lf 6715389545532692463640) (lf 14026940553) (lf 14026940553)) (node (lf 136901614297241) (lf 7822320307239519846454) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843423) (lf 936823494652723208) (lf 1843423) (lf 1843423)) (node (lf 3359035) (lf 999907981276201030) (lf 3359035) (lf 3359035))) (node (node (lf 1270031589404983306) (lf 1116976278525526040) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1597507) (lf 8412670166292385923136) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 7453178237092054122508) (lf 131407277777063) (lf 131407277777063)) (lf 3482023))) (node (node (node (lf 1138823) (lf 1116987274648551468) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 1008900880973856812) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1103490769752735756) (lf 1663051) (lf 1663051)) (node (lf 2039929) (lf 882787996242837526) (lf 2039929) (lf 2039929))) (node (node (lf 1155085) (lf 1008916276754251848) (lf 1155085) (lf 1155085)) (node (lf 532525) (lf 918839882200645684) (lf 532525) (lf 532525)) (node (lf 123709085556881) (lf 1103496271203270726) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227927) (lf 1071946878650351652) (lf 3227927) (lf 3227927))) (node (node (lf 10182836929063844724740) (lf 1035911484024455192) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105016045559963) (lf 1008906379203444790) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287299617) (lf 747672310840082440) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162439) (lf 8781587032269226901566) (lf 3162439) (lf 3162439))) (node (node (lf 12617678988) (lf 109955995041832) (lf 12617678988) (lf 12617678988)) (node (lf 97926090784102505085681668) (lf 8265096218100487585864) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 909828289194442764) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408255))) (node (node (node (lf 1409392645) (lf 9060565044) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 8264979109117012951084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323595) (lf 1103490770423824406) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007229) (lf 101165405241370) (lf 2007229) (lf 2007229))) (node (node (lf 385035) (lf 1117009263874179083) (lf 385035) (lf 385035)) (node (lf 169328347856932) (lf 1035940071326974004) (lf 169328347856932) (lf 169328347856932)) (node (lf 134154714382484) (lf 5460866824533992112136) (lf 134154714382484) (lf 134154714382484)) (node (lf 3227941) (lf 891803991590617126) (lf 3227941) (lf 3227941))) (node (node (lf 10256632915856606773254) (lf 8412553050711841521688) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356244511) (lf 8412616119798322495546) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504007331) (lf 7674728314962298044424) (lf 15504007331) (lf 15504007331)) (node (lf 3178841) (lf 127556637098054) (lf 3178841) (lf 3178841))) (node (node (lf 14966579351) (lf 1116992771199516712) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 9150539935839179931724) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676909) (lf 1044917586854330388) (lf 15906676909) (lf 15906676909)) (lf 837753097467133963))) (node (node (node (lf 1105927) (lf 1116992771199516683) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 900814490588217388) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 1103490771363348516) (lf 5436465223) (lf 5436465223)) (node (lf 3260675) (lf 127556100014112) (lf 3260675) (lf 3260675))) (node (node (lf 1695903) (lf 136347495776267) (lf 1695903) (lf 1695903)) (node (lf 135802505339063) (lf 1117019159478976564) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769417) (lf 6051207670890045292552) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391789) (lf 936842186887659562) (lf 3391789) (lf 3391789))) (node (node (lf 48929945346057) (lf 900803495471939608) (lf 48929945346057) (lf 48929945346057)) (node (lf 864796144299327662) (lf 9150611983537613340730) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 9003074085041039229124) (lf 6051198665889813790732) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3539301)) (node (node (lf 15235063971) (lf 1116998268757737512) (lf 15235063971) (lf 15235063971)) (node (lf 15503794375) (lf 1035944469642133588) (lf 15503794375) (lf 15503794375)) (node (lf 131407076245678) (lf 7674728321559367811092) (lf 131407076245678) (lf 131407076245678)) (lf 94567060045864)))) (node (node (node (node (lf 155659) (lf 94561490010123) (lf 155659) (lf 155659)) (node (lf 125355869642914) (lf 123152416636968) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107132035271) (lf 134702523547656) (lf 128107132035271) (lf 128107132035271)) (node (lf 991351) (lf 7305658333195195957270) (lf 991351) (lf 991351))) (node (node (lf 900799099506311300) (lf 1008911876090232843) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449600047) (lf 918834384642424884) (lf 7449600047) (lf 7449600047)) (node (lf 5436465225) (lf 134704134553680) (lf 5436465225) (lf 5436465225)) (node (lf 3211535) (lf 127555698196516) (lf 3211535) (lf 3211535))) (node (node (lf 1812111379) (lf 7822194189957278826520) (lf 1812111379) (lf 1812111379)) (node (lf 1116998273120780440) (lf 9150485880549023481910) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101321375) (lf 828752500516749320) (lf 15101321375) (lf 15101321375)) (node (lf 3522875) (lf 127557308973136) (lf 3522875) (lf 3522875))) (node (node (lf 12550627475) (lf 864785690750451752) (lf 12550627475) (lf 12550627475)) (node (lf 5033746499) (lf 8412724209487914467392) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 127552744325132) (lf 131407143526599) (lf 131407143526599)) (lf 3375481))) (node (node (node (lf 1204363) (lf 105557411659787) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 1116987273641361452) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175328513094792527882) (lf 1103464382010146836) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 25233924184) (lf 8191246163922941165590) (lf 25233924184) (lf 25233924184))) (node (node (lf 9887797121270329483274) (lf 1117002667811340360) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 532497) (lf 1035933474257109044) (lf 532497) (lf 532497)) (node (lf 941365585509941392) (lf 1103496271471706186) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3162395) (lf 891813892429758502) (lf 3162395) (lf 3162395))) (node (node (lf 14295408787) (lf 7084369463003828371480) (lf 14295408787) (lf 14295408787)) (node (lf 855787295844221082) (lf 9150611981338590085174) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101313232) (lf 8781415865796572561416) (lf 15101313232) (lf 15101313232)) (node (lf 3293511) (lf 7453376426261984362564) (lf 3293511) (lf 3293511))) (node (node (lf 4228128799) (lf 125351036878888) (lf 4228128799) (lf 4228128799)) (node (lf 125907571876035) (lf 8412724213885960978504) (lf 125907571876035) (lf 125907571876035)) (node (lf 136904835899593) (lf 855760900920426508) (lf 136904835899593) (lf 136904835899593)) (lf 83571943604235))) (node (node (node (lf 4630683653) (lf 136348770959412) (lf 4630683653) (lf 4630683653)) (node (lf 102815948431523) (lf 7379562415175108132908) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886871693) (lf 134701180551200) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449862207) (lf 747687700647411744) (lf 7449862207) (lf 7449862207))) (node (node (lf 1187979) (lf 1035951068658057312) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 1026937269984591924) (lf 1499191) (lf 1499191)) (node (lf 16577519767) (lf 6124949611188743929864) (lf 16577519767) (lf 16577519767)) (node (lf 3260711) (lf 8781587019075087368230) (lf 3260711) (lf 3260711))) (node (node (lf 12282175639) (lf 7379562404179991855128) (lf 12282175639) (lf 12282175639)) (node (lf 4228341807) (lf 8265060181606887161914) (lf 4228341807) (lf 4228341807)) (node (lf 195719848542244) (lf 7674737322161552801800) (lf 195719848542244) (lf 195719848542244)) (node (lf 3162463) (lf 999910174259609674) (lf 3162463) (lf 3162463))) (node (node (lf 10625612834976808763408) (lf 954865381221548072) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8412670170696942895236) (lf 9150593979034708475980) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960551) (lf 6272631656766815633428) (lf 7449960551) (lf 7449960551)) (lf 900803497686532120))) (node (node (node (lf 581639) (lf 864793392365174842) (lf 581639) (lf 581639)) (node (lf 846771849111306380) (lf 8412634126500250615852) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6375989323) (lf 1103512761596231716) (lf 6375989323) (lf 6375989323)) (node (lf 3482023) (lf 108857557303328) (lf 3482023) (lf 3482023))) (node (node (lf 1140957193) (lf 819738698689347608) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841239) (lf 7822257256844736544822) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691792317210304249880) (lf 7231799291609604079624) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3244337) (lf 882809992917844030) (lf 3244337) (lf 3244337))) (node (node (lf 48930482233353) (lf 8412634115505134338072) (lf 48930482233353) (lf 48930482233353)) (node (lf 860289795624386718) (lf 7822320312737077985344) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9003074085041038983332) (lf 7010429357724455305228) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457383)) (node (node (lf 12013887651) (lf 1026930672914726952) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 1026943867457142880) (lf 1646665) (lf 1646665)) (node (lf 974947) (lf 1044943975133790228) (lf 974947) (lf 974947)) (lf 105562176487464)))) (node (node (node (node (lf 548883) (lf 837764092583575563) (lf 548883) (lf 548883)) (node (lf 125355869642884) (lf 126450951569448) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912455598217) (lf 1103492968507588616) (lf 114912455598217) (lf 114912455598217)) (node (lf 974903) (lf 891813891356016662) (lf 974903) (lf 974903))) (node (node (lf 106507) (lf 105562176831552) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 100062672109620) (lf 12819226791) (lf 12819226791)) (node (lf 6510223433) (lf 1103490773108179006) (lf 6510223433) (lf 6510223433)) (node (lf 3326223) (lf 7674701308757696561188) (lf 3326223) (lf 3326223))) (node (node (lf 10403094675) (lf 819738698689445912) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 918834386655871030) (lf 1531963) (lf 1531963)) (node (lf 6510338137) (lf 7674584199774221926408) (lf 6510338137) (lf 6510338137)) (node (lf 3408193) (lf 7674728344649111994430) (lf 3408193) (lf 3408193))) (node (node (lf 12550627475) (lf 1008900880973791272) (lf 12550627475) (lf 12550627475)) (node (lf 13624729795) (lf 9150611986836148224064) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 6272640659568023879692) (lf 135805726941351) (lf 135805726941351)) (lf 3473785))) (node (node (node (lf 1597587) (lf 116557292929076) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 7527091331768779194412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 1103490770289606676) (lf 1679437) (lf 1679437)) (node (lf 9445854497302812360888) (lf 1044949472826228758) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11610988677) (lf 1117004865827602443) (lf 11610988677) (lf 11610988677)) (node (lf 3959857203) (lf 954873077803057204) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 1103503968455868496) (lf 1744981) (lf 1744981)) (node (lf 3293467) (lf 999900283486847014) (lf 3293467) (lf 3293467))) (node (node (lf 14295408773) (lf 8264961083723387158552) (lf 14295408773) (lf 14295408773)) (node (lf 12953559227) (lf 7527136375461634375738) (lf 12953559227) (lf 12953559227)) (node (lf 1859683) (lf 101164197281800) (lf 1859683) (lf 1859683)) (node (lf 3162443) (lf 8781541999571487998020) (lf 3162443) (lf 3162443))) (node (node (lf 6375596059) (lf 837769590141796392) (lf 6375596059) (lf 6375596059)) (node (lf 117111747322053) (lf 9150611991234194735176) (lf 117111747322053) (lf 117111747322053)) (node (lf 136355080093896) (lf 1044943974596919308) (lf 136355080093896) (lf 136355080093896)) (lf 136348502523915))) (node (node (node (lf 11074084997) (lf 864791188308672519) (lf 11074084997) (lf 11074084997)) (node (lf 837765199746654346) (lf 8412580083304722071596) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130305886822541) (lf 134703462531104) (lf 130305886822541) (lf 130305886822541)) (node (lf 17249018081) (lf 91265370996768) (lf 17249018081) (lf 17249018081))) (node (node (lf 1695889) (lf 1117015860944044043) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578646) (lf 1026943867054456884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16510402710) (lf 7453115184498247565320) (lf 16510402710) (lf 16510402710)) (node (lf 3457321) (lf 855785095679164458) (lf 3457321) (lf 3457321))) (node (node (lf 12282224791) (lf 8412580072309605793816) (lf 12282224791) (lf 12282224791)) (node (lf 106115691405495) (lf 8412670162993851039802) (lf 106115691405495) (lf 106115691405495)) (node (lf 130307766132963) (lf 936823495189987336) (lf 130307766132963) (lf 130307766132963)) (node (lf 3342687) (lf 127557308186704) (lf 3342687) (lf 3342687))) (node (node (lf 1335331) (lf 102261695397928) (lf 1335331) (lf 1335331)) (node (lf 56630151028807) (lf 9150621000632472748108) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449927759) (lf 7010510426915794632724) (lf 7449927759) (lf 7449927759)) (lf 1035911486239457304))) (node (node (node (lf 1630343) (lf 1008908580441292858) (lf 1630343) (lf 1630343)) (node (lf 8707709974640019669132) (lf 8486457131592242069548) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449862223) (lf 1103489671985922086) (lf 7449862223) (lf 7449862223)) (node (lf 3211529) (lf 122052099637280) (lf 3211529) (lf 3211529))) (node (node (lf 2214731785) (lf 918817891967893528) (lf 2214731785) (lf 2214731785)) (node (lf 7010591510958326464662) (lf 9150422830154240180278) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14899822746) (lf 1044917586049024008) (lf 14899822746) (lf 14899822746)) (node (lf 3391797) (lf 1071961177267748926) (lf 3391797) (lf 3391797))) (node (node (lf 101715094446217) (lf 8486457120597125791768) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691421881) (lf 900825485704495168) (lf 106115691421881) (lf 106115691421881)) (node (lf 13208400242012121219110) (lf 7674512144379207122956) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3441003)) (node (node (lf 55528894275619) (lf 954875276826345512) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852103) (lf 1117015860944126048) (lf 48933703852103) (lf 48933703852103)) (node (lf 1666396739890462770) (lf 127553281654804) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 112155286634503)))) (node (node (node (node (lf 1138821) (lf 1008900880973791243) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 864785690750517292) (lf 56628540203047) (lf 56628540203047)) (node (lf 936859236700815496) (lf 1103512759717183496) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16712130743) (lf 7305766419586253045782) (lf 16712130743) (lf 16712130743))) (node (node (lf 1155211) (lf 1116998270033264704) (lf 1155211) (lf 1155211)) (node (lf 385065) (lf 954865381221548084) (lf 385065) (lf 385065)) (node (lf 123709085573325) (lf 1103496271069052996) (lf 123709085573325) (lf 123709085573325)) (node (lf 3277077) (lf 909817290588504100) (lf 3277077) (lf 3277077))) (node (node (lf 12013756563) (lf 918817891967991832) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629402) (lf 954863183674900534) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690018337) (lf 828753600028393480) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195205) (lf 1044943977952362558) (lf 3195205) (lf 3195205))) (node (node (lf 10335977612) (lf 1116987273641295912) (lf 10335977612) (lf 10335977612)) (node (lf 46734412161093) (lf 8265060189303468556360) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266394278) (lf 8191120057635816423436) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3219847))) (node (node (node (lf 872488965) (lf 123154631229492) (lf 872488965) (lf 872488965)) (node (lf 2751766537) (lf 819749697295401004) (lf 2751766537) (lf 2751766537)) (node (lf 42336231399437) (lf 134700240994326) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105589) (lf 1071984264730230806) (lf 2105589) (lf 2105589))) (node (node (lf 7527046280383705464964) (lf 1035944471588290644) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 1117002666804314164) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 16443572312) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277089) (lf 1044939578295173158) (lf 3277089) (lf 3277089))) (node (node (lf 84022336846697872777953286) (lf 7084387477402337886232) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1581245) (lf 9150449853951027707962) (lf 1581245) (lf 1581245)) (node (lf 15504023779) (lf 1044939576281907208) (lf 15504023779) (lf 15504023779)) (node (lf 3178833) (lf 127556502880324) (lf 3178833) (lf 3178833))) (node (node (lf 10671579287) (lf 954863182198259752) (lf 10671579287) (lf 10671579287)) (node (lf 125907571875973) (lf 8265096220299510841420) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630363545429098538) (lf 127552744783884) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 774702701744422923))) (node (node (node (lf 13221601413) (lf 1008906381149601846) (lf 13221601413) (lf 13221601413)) (node (lf 3020251173) (lf 7527172396562072010796) (lf 3020251173) (lf 3020251173)) (node (lf 1062962225558880396) (lf 16443572256) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3162371) (lf 114361557975072) (lf 3162371) (lf 3162371))) (node (node (lf 1302663) (lf 1117018061242564708) (lf 1302663) (lf 1302663)) (node (lf 101717107957927) (lf 1035953265466703924) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332377) (lf 7305577260705321746440) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244331) (lf 7305793452179133595690) (lf 3244331) (lf 3244331))) (node (node (lf 13745439023113) (lf 7527172385566955733016) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691372703) (lf 8486511182484352008250) (lf 106115691372703) (lf 106115691372703)) (node (lf 125909316706469) (lf 1071931485487562760) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391845) (lf 130857453863000) (lf 3391845) (lf 3391845))) (node (node (lf 2886000675) (lf 954868679756480552) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106405347334) (lf 1008922871877861460) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040902862) (lf 855785094202769428) (lf 16040902862) (lf 16040902862)) (lf 83572212711448))) (node (node (node (lf 79790579942186610048679940) (lf 1116994971498381370) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 385063) (lf 1008900881645305900) (lf 385063) (lf 385063)) (node (lf 16040730831) (lf 134701315194918) (lf 16040730831) (lf 16040730831)) (node (lf 3326217) (lf 7305658340891777351716) (lf 3326217) (lf 3326217))) (node (node (lf 5436088337) (lf 1035911484024356888) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651826838) (lf 8412580088802280210486) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794701) (lf 101164196823048) (lf 794701) (lf 794701)) (node (lf 3359031) (lf 107764488273988) (lf 3359031) (lf 3359031))) (node (node (lf 101165338640520) (lf 9150593950447406153752) (lf 101165338640520) (lf 101165338640520)) (node (lf 1153027620231151800) (lf 8412634137495366893632) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108608643271) (lf 8781316788803793485836) (lf 128108608643271) (lf 128108608643271)) (lf 3375473)) (node (node (lf 55528088969221) (lf 1117004865827602472) (lf 55528088969221) (lf 55528088969221)) (node (lf 44535120437257) (lf 1117019159479009382) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023651) (lf 101165136347158) (lf 2023651) (lf 2023651)) (lf 116557292929064))))) (node (node (node (node (node (lf 286725) (lf 9329000488) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 1117009263874179112) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455614661) (lf 134699301470216) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007269) (lf 127553415413782) (lf 2007269) (lf 2007269))) (node (node (lf 110511187435657) (lf 954868683447631936) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449468971) (lf 1116987273641803820) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 134705745051690) (lf 16040714439) (lf 16040714439)) (node (lf 3293453) (lf 765702102512386084) (lf 3293453) (lf 3293453))) (node (node (lf 114358941221000) (lf 6862963498122637312024) (lf 114358941221000) (lf 114358941221000)) (node (lf 136902151184537) (lf 8265042165009354391606) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101321423) (lf 74772696530952) (lf 15101321423) (lf 15101321423)) (node (lf 3391803) (lf 127556637884486) (lf 3391803) (lf 3391803))) (node (node (lf 10404224882845061103626) (lf 94561490010152) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4765294659) (lf 8486457142587358347328) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288199) (lf 8781343810401557757964) (lf 135805324288199) (lf 135805324288199)) (lf 3359091))) (node (node (node (lf 1204359) (lf 1116987273641295883) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 1026915279751774252) (lf 100617059360931) (lf 100617059360931)) (node (lf 12175202411205714526218) (lf 1103496267310956556) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 206716307161176) (lf 1044942875756363798) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 9887652990688889487364) (lf 1008916277022687304) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 368657) (lf 954868679756480564) (lf 368657) (lf 368657)) (node (lf 123709085524113) (lf 134703462678598) (lf 123709085524113) (lf 123709085524113)) (node (lf 3277079) (lf 828755801064947750) (lf 3277079) (lf 3277079))) (node (node (lf 10182981044251920580612) (lf 83569997676568) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015911276699) (lf 9150593966940080570422) (lf 105015911276699) (lf 105015911276699)) (node (lf 12986944728738332016672) (lf 1044926382142177288) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211591) (lf 127556100227134) (lf 3211591) (lf 3211591))) (node (node (lf 1302559) (lf 112155286732840) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 8412670170690432434248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835916005) (lf 936849886958714892) (lf 136904835916005) (lf 136904835916005)) (lf 3441023))) (node (node (node (lf 2483134469) (lf 9329000500) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 8412553061706957799468) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 1103496267982045206) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941693) (lf 127555698114586) (lf 1941693) (lf 1941693))) (node (node (lf 647199) (lf 1117009265149542484) (lf 647199) (lf 647199)) (node (lf 169328347856916) (lf 112157300195380) (lf 169328347856916) (lf 169328347856916)) (node (lf 16577716423) (lf 5534653800828964536328) (lf 16577716423) (lf 16577716423)) (node (lf 3162407) (lf 8191246172719034187814) (lf 3162407) (lf 3162407))) (node (node (lf 100615582834835) (lf 8486340027006813945880) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362592315) (lf 900822187169611834) (lf 4362592315) (lf 4362592315)) (node (lf 1035953273856082082) (lf 882780299661443080) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227993) (lf 1071965570348023878) (lf 3227993) (lf 3227993))) (node (node (lf 14966841503) (lf 864793387331960872) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167502018) (lf 8412724216084984234060) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906480301) (lf 891794094777696276) (lf 15906480301) (lf 15906480301)) (lf 864774695634010119))) (node (node (node (lf 73735) (lf 1116992772475125814) (lf 73735) (lf 73735)) (node (lf 103915460059277) (lf 9150485875051465343020) (lf 103915460059277) (lf 103915460059277)) (node (lf 6376005711) (lf 1103496268921569316) (lf 6376005711) (lf 6376005711)) (node (lf 3318163) (lf 891820483057057824) (lf 3318163) (lf 3318163))) (node (node (lf 1695919) (lf 136348770959466) (lf 1695919) (lf 1695919)) (node (lf 101717107859607) (lf 136347495776308) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287234073) (lf 6124994647185017716744) (lf 53332287234073) (lf 53332287234073)) (node (lf 3457325) (lf 1044949474168406058) (lf 3457325) (lf 3457325))) (node (node (lf 18143619751945) (lf 9150485864056349065240) (lf 18143619751945) (lf 18143619751945)) (node (lf 864796144299327646) (lf 9150620990736868098106) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9003074085041039229092) (lf 6124985642184786214924) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359079)) (node (node (lf 11476983971) (lf 918844280247222312) (lf 11476983971) (lf 11476983971)) (node (lf 15503777987) (lf 9150621005030519259220) (lf 15503777987) (lf 15503777987)) (node (lf 131407076245678) (lf 7674737328758622568468) (lf 131407076245678) (lf 131407076245678)) (lf 94567328481320)))) (node (node (node (node (lf 286731) (lf 94567328546860) (lf 286731) (lf 286731)) (node (lf 1026915284114751620) (lf 1117015860944044072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614601) (lf 1103486371437723656) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121147495) (lf 747680007421476886) (lf 8121147495) (lf 8121147495))) (node (node (lf 900803497552822404) (lf 1008911878976176192) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745452199) (lf 954863182198259764) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 16443179096) (lf 53331750395977) (lf 53331750395977)) (node (lf 3244303) (lf 1071957877390688292) (lf 3244303) (lf 3244303))) (node (node (lf 5570207763) (lf 8264916047727113371672) (lf 5570207763) (lf 5570207763)) (node (lf 136351858475160) (lf 7822338321638029361206) (lf 136351858475160) (lf 136351858475160)) (node (lf 1827023) (lf 7231862342004387381256) (lf 1827023) (lf 1827023)) (node (lf 3244351) (lf 15570763864) (lf 3244351) (lf 3244351))) (node (node (lf 1269907) (lf 900814488306286632) (lf 1269907) (lf 1269907)) (node (lf 13356277955) (lf 9150593972437638709312) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 7010501415318493364236) (lf 131407143526567) (lf 131407143526567)) (lf 3408249))) (node (node (node (lf 1335435) (lf 105562444922932) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 6863008545114027376684) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893214411) (lf 1103473178103300116) (lf 13893214411) (lf 13893214411)) (node (lf 141303956300009) (lf 1044943975268007958) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 11611021453) (lf 1035940073541779532) (lf 11611021453) (lf 11611021453)) (node (lf 11215908652483279650832) (lf 105560230330420) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1008921229322190992) (lf 134705745313866) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195163) (lf 909828290939273254) (lf 3195163) (lf 3195163))) (node (node (lf 10268876933) (lf 7379517368183718068248) (lf 10268876933) (lf 10268876933)) (node (lf 855787295844155546) (lf 1035927976967716918) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 17181712606) (lf 855785093397463048) (lf 17181712606) (lf 17181712606)) (node (lf 3342663) (lf 7674737355146901635140) (lf 3342663) (lf 3342663))) (node (node (lf 6375612447) (lf 126450682724392) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289283) (lf 1008916274808094792) (lf 117111747289283) (lf 117111747289283)) (node (lf 1117020816129425608) (lf 1044939576550342668) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 9060024331))) (node (node (node (lf 4630814725) (lf 837769595309211702) (lf 4630814725) (lf 4630814725)) (node (lf 102816082649251) (lf 7527136367765052981292) (lf 102816082649251) (lf 102816082649251)) (node (lf 130306155323589) (lf 134701314785312) (lf 130306155323589) (lf 130306155323589)) (node (lf 210014640652382) (lf 90165859352608) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1187975) (lf 123154362876000) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 1035944469373550644) (lf 34638307581975) (lf 34638307581975)) (node (lf 16510599366) (lf 6272523563778688778248) (lf 16510599366) (lf 16510599366)) (node (lf 3309863) (lf 999890383050309670) (lf 3309863) (lf 3309863))) (node (node (lf 100615985488019) (lf 7527136356769936703512) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309039) (lf 8412634134196832010298) (lf 4228309039) (lf 4228309039)) (node (lf 1603336999258325028) (lf 891787498916200456) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211615) (lf 127556905533514) (lf 3211615) (lf 3211615))) (node (node (lf 10625756950164884619280) (lf 1008908577555300392) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8412670172895966150788) (lf 1026932872340865100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 909419) (lf 7010501419716539875348) (lf 909419) (lf 909419)) (lf 954846692946640920))) (node (node (node (lf 1122439) (lf 900822184887795723) (lf 1122439) (lf 1122439)) (node (lf 1062952877763674276) (lf 9150503889449974857772) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449731147) (lf 1103475378334548006) (lf 7449731147) (lf 7449731147)) (node (lf 3547567) (lf 127556636950560) (lf 3547567) (lf 3547567))) (node (node (lf 2214731789) (lf 837753097467265048) (lf 2214731789) (lf 2214731789)) (node (lf 100617327796375) (lf 8264979114614571089974) (lf 100617327796375) (lf 100617327796375)) (node (lf 14966939803) (lf 7305586267904576503816) (lf 14966939803) (lf 14966939803)) (node (lf 3260721) (lf 891817192172601406) (lf 3260721) (lf 3260721))) (node (node (lf 84122774184073) (lf 9150503878454858579992) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 8265042170506912530496) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 7231790286609372577804) (lf 1892455) (lf 1892455)) (lf 3539303)) (node (node (lf 15235113123) (lf 1035937872303685672) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 9150612004428334268512) (lf 44535120453701) (lf 44535120453701)) (node (lf 974899) (lf 7674755343157132083220) (lf 974899) (lf 974899)) (lf 105557411561483)))) (node (node (node (node (lf 548899) (lf 864785695515344940) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 1117019159478976552) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 1103496267042521096) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798647) (lf 936849887629803542) (lf 7986798647) (lf 7986798647))) (node (node (lf 221195) (lf 105560230330379) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 1116992771199516724) (lf 16040452263) (lf 16040452263)) (node (lf 5436416017) (lf 1103496270666399806) (lf 5436416017) (lf 5436416017)) (node (lf 3178773) (lf 855774095059959844) (lf 3178773) (lf 3178773))) (node (node (lf 12013707411) (lf 837753097467363352) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115755) (lf 8265096208204882935862) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510338129) (lf 738665111585325064) (lf 6510338129) (lf 6510338129)) (node (lf 3440961) (lf 882809986475393086) (lf 3440961) (lf 3440961))) (node (node (lf 10403094669) (lf 1026915279751708712) (lf 10403094669) (lf 10403094669)) (node (lf 15235342531) (lf 9150620994035402981440) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 828753600296828940) (lf 131407143297191) (lf 131407143297191)) (lf 3506553))) (node (node (node (lf 1597603) (lf 123151745187847) (lf 1597603) (lf 1597603)) (node (lf 2751782949) (lf 7822239236948668891180) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921925) (lf 1103496267847827476) (lf 44535388921925) (lf 44535388921925)) (node (lf 1153058410315284664) (lf 8781587010278994346006) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13758472325) (lf 1008922873824018516) (lf 13758472325) (lf 13758472325)) (node (lf 3959873587) (lf 1008916274136809524) (lf 3959873587) (lf 3959873587)) (node (lf 5704933445) (lf 134705745363024) (lf 5704933445) (lf 5704933445)) (node (lf 3178785) (lf 127555698212902) (lf 3178785) (lf 3178785))) (node (node (lf 954846693886673028) (lf 8412535036313332006936) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685107373) (lf 7822284280641524072506) (lf 12685107373) (lf 12685107373)) (node (lf 6913040483) (lf 127555697967112) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 909834882774548548) (lf 3195211) (lf 3195211))) (node (node (lf 4228112407) (lf 864791188308672552) (lf 4228112407) (lf 4228112407)) (node (lf 125907840344261) (lf 1035937872572366920) (lf 125907840344261) (lf 125907840344261)) (node (lf 136355080077512) (lf 909804096448970764) (lf 136355080077512) (lf 136355080077512)) (lf 83571943735320))) (node (node (node (lf 13221568645) (lf 864791188308672523) (lf 13221568645) (lf 13221568645)) (node (lf 837764100167843978) (lf 8486367059599694495788) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062963875027697860) (lf 134704133701664) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17249018049) (lf 1071947978161569824) (lf 17249018049) (lf 17249018049))) (node (node (lf 1302667) (lf 1117015862219309152) (lf 1302667) (lf 1302667)) (node (lf 11437512780695877238806) (lf 1035951066443415604) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135254830006422) (lf 630578720528236552) (lf 135254830006422) (lf 135254830006422)) (node (lf 3522857) (lf 101166478983210) (lf 3522857) (lf 3522857))) (node (node (lf 6715326495144419672198) (lf 8486367048604578218008) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115691405487) (lf 954865382698156090) (lf 106115691405487) (lf 106115691405487)) (node (lf 128108474425541) (lf 1044949471886704648) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490145) (lf 1071971067906162768) (lf 3490145) (lf 3490145))) (node (node (lf 2617548835) (lf 1116994970222805032) (lf 2617548835) (lf 2617548835)) (node (lf 12027628456416746422278) (lf 1117004865827848268) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 909391) (lf 7674593213570546450452) (lf 909391) (lf 909391)) (lf 83569997447175))) (node (node (node (lf 1122313) (lf 102261695397899) (lf 1122313) (lf 1122313)) (node (lf 1062952877763625100) (lf 954857686116761644) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027448523) (lf 1103490771497566246) (lf 14027448523) (lf 14027448523)) (node (lf 3227913) (lf 15569977376) (lf 3227913) (lf 3227913))) (node (node (lf 139273) (lf 954846689523728408) (lf 139273) (lf 139273)) (node (lf 9076653869361651925158) (lf 7379562420672666271798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1654938) (lf 7305604282303086018568) (lf 1654938) (lf 1654938)) (node (lf 3424565) (lf 891820490707484740) (lf 3424565) (lf 3424565))) (node (node (lf 828746454143238280) (lf 954846691000483864) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 141300197744825) (lf 9150485886046581620800) (lf 141300197744825) (lf 141300197744825)) (node (lf 13208400238163494748198) (lf 666609716570521612) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457387)) (node (node (lf 29140078370853) (lf 1008918473160097832) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453641) (lf 1035953265735155812) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023669) (lf 1071938082557329428) (lf 2023669) (lf 2023669)) (lf 112159246352424)))) (node (node (node (node (lf 1204357) (lf 1008900883859898412) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 900814488306352172) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8560226109437932765320) (lf 1103463281961631756) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2023655) (lf 855766398478565398) (lf 2023655) (lf 2023655))) (node (node (lf 1269899) (lf 918844280247222279) (lf 1269899) (lf 1269899)) (node (lf 532527) (lf 1008908577555300404) (lf 532527) (lf 532527)) (node (lf 123709085573321) (lf 134703328460868) (lf 123709085573321) (lf 123709085573321)) (node (lf 3326229) (lf 936838888352776228) (lf 3326229) (lf 3326229))) (node (node (lf 801725406134829203) (lf 954846689523826712) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1414164371814563866) (lf 9150539923744552026166) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332689952801) (lf 7231871349203642138632) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227973) (lf 1044946176975650878) (lf 3227973) (lf 3227973))) (node (node (lf 12617728148) (lf 100059182432296) (lf 12617728148) (lf 12617728148)) (node (lf 55530505183301) (lf 8412634141893413404744) (lf 55530505183301) (lf 55530505183301)) (node (lf 8781695141208057757862) (lf 1044928581433901068) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 125353386082356) (lf 1409359877) (lf 1409359877)) (node (lf 1333088032240467976) (lf 9150404810258172526636) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5167996941) (lf 1103472078725873686) (lf 5167996941) (lf 5167996941)) (node (lf 2105581) (lf 127553683849242) (lf 2105581) (lf 2105581))) (node (node (lf 385041) (lf 116557293109332) (lf 385041) (lf 385041)) (node (lf 12550824099) (lf 954875276826345524) (lf 12550824099) (lf 12550824099)) (node (lf 5704818709) (lf 134706147213400) (lf 5704818709) (lf 5704818709)) (node (lf 3293473) (lf 7305793449980110340134) (lf 3293473) (lf 3293473))) (node (node (lf 10256524826167014998022) (lf 7527109335172172431384) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1548461) (lf 7527172404258653405242) (lf 1548461) (lf 1548461)) (node (lf 15369789635) (lf 8781505937789120135176) (lf 15369789635) (lf 15369789635)) (node (lf 3211601) (lf 1044946177512521798) (lf 3211601) (lf 3211601))) (node (node (lf 12819095707) (lf 1008906378532012072) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 8412670172889455689804) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630363545428901930) (lf 675621310113693716) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 83572212269080))) (node (node (node (lf 11074183301) (lf 1008906381418037302) (lf 11074183301) (lf 11074183301)) (node (lf 3020251149) (lf 7822320301741961707564) (lf 3020251149) (lf 3020251149)) (node (lf 1062963875027648652) (lf 1103473179177041956) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3187075) (lf 12348751904) (lf 3187075) (lf 3187075))) (node (node (lf 1433735) (lf 1117019160485757030) (lf 1433735) (lf 1433735)) (node (lf 101717107957911) (lf 125351439925300) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865737) (lf 666607517547266056) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309867) (lf 882798991359115306) (lf 3309867) (lf 3309867))) (node (node (lf 48929945346069) (lf 7822320290746845429784) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015911309487) (lf 1008908578226700346) (lf 105015911309487) (lf 105015911309487)) (node (lf 130307766132933) (lf 5534689831825006821388) (lf 130307766132933) (lf 130307766132933)) (lf 3424613)) (node (node (lf 11208532131) (lf 1008911876090232872) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 9150593983432754987092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040902830) (lf 127555698065428) (lf 16040902830) (lf 16040902830)) (lf 1116976278524854279))) (node (node (node (lf 79791760533807327459983364) (lf 900825483422728199) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 516143) (lf 9150593961442522431532) (lf 516143) (lf 516143)) (node (lf 13893198023) (lf 134705745018918) (lf 13893198023) (lf 13893198023)) (node (lf 3178765) (lf 747687704002871332) (lf 3178765) (lf 3178765))) (node (node (lf 663569) (lf 83569997578264) (lf 663569) (lf 663569)) (node (lf 9076653868811560468630) (lf 864791191127326774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 696397) (lf 855758700152094728) (lf 696397) (lf 696397)) (node (lf 3408183) (lf 127556503666756) (lf 3408183) (lf 3408183))) (node (node (lf 101165338624136) (lf 1026904285038542872) (lf 101165338624136) (lf 101165338624136)) (node (lf 140750441922748) (lf 918839884214009920) (lf 140750441922748) (lf 140750441922748)) (node (lf 128108608643239) (lf 675616915825278988) (lf 128108608643239) (lf 128108608643239)) (lf 3408241)) (node (node (lf 29140078338053) (lf 1008922871206674472) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933166948361) (lf 1103458883646619656) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023603) (lf 855766396733489174) (lf 2023603) (lf 2023603)) (lf 116553870016523))))) (node (node (node (node (node (lf 548869) (lf 136348502523944) (lf 548869) (lf 548869)) (node (lf 125905692565637) (lf 1026943867054456872) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147973) (lf 1103472077786349576) (lf 128106595147973) (lf 128106595147973)) (node (lf 2007253) (lf 738672808166719510) (lf 2007253) (lf 2007253))) (node (node (lf 684626317392527492) (lf 1008911876090232839) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228243495) (lf 864791188308672564) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 134703329247300) (lf 16040845519) (lf 16040845519)) (node (lf 3326221) (lf 1044928583044513828) (lf 3326221) (lf 3326221))) (node (node (lf 1204243) (lf 7084324427007554584600) (lf 1204243) (lf 1204243)) (node (lf 105565532897432) (lf 8412616117599299239990) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101321375) (lf 127552475889672) (lf 15101321375) (lf 15101321375)) (node (lf 3440955) (lf 936859785516154954) (lf 3440955) (lf 3440955))) (node (node (lf 12550660251) (lf 819749693805658152) (lf 12550660251) (lf 12550660251)) (node (lf 5033730115) (lf 954868681233039424) (lf 5033730115) (lf 5033730115)) (node (lf 135805324288167) (lf 765688905285763084) (lf 135805324288167) (lf 135805324288167)) (lf 3391859))) (node (node (node (lf 1335431) (lf 1116987274916986924) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 1035922479140732972) (lf 127005338427555) (lf 127005338427555)) (node (lf 99740291179273090748661770) (lf 134705744805900) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 25233924214) (lf 7674737329858134196246) (lf 25233924214) (lf 25233924214))) (node (node (lf 9887797105876965343236) (lf 1026930675263766600) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 532521) (lf 1008911876090232884) (lf 532521) (lf 532521)) (node (lf 1008921229322191048) (lf 134705745281094) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3293463) (lf 855785095410728998) (lf 3293463) (lf 3293463))) (node (node (lf 10268876947) (lf 1116976278525083672) (lf 10268876947) (lf 10268876947)) (node (lf 105015911211163) (lf 8486529194683838267446) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345490641) (lf 8781397851398063046664) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227975) (lf 1071961172301512766) (lf 3227975) (lf 3227975))) (node (node (lf 2214846491) (lf 116553870114856) (lf 2214846491) (lf 2214846491)) (node (lf 112713432342723) (lf 954873079279550536) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108608659657) (lf 127555697999884) (lf 128108608659657) (lf 128108608659657)) (lf 3473791))) (node (node (node (lf 4630618117) (lf 136348502523956) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 837764095804915756) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886871749) (lf 134705744887830) (lf 130305886871749) (lf 130305886871749)) (node (lf 140753864851644) (lf 1044943975536443418) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 647215) (lf 1026943869403299936) (lf 647215) (lf 647215)) (node (lf 1387137825643986964) (lf 1117004865827602484) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14966907031) (lf 630578716770140168) (lf 14966907031) (lf 14966907031)) (node (lf 3211559) (lf 1044943976341749798) (lf 3211559) (lf 3211559))) (node (node (lf 10268893331) (lf 837753100688637976) (lf 10268893331) (lf 10268893331)) (node (lf 4362592311) (lf 9150485882748046737466) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 1044942874816839688) (lf 1876069) (lf 1876069)) (node (lf 3277145) (lf 1071984267951456326) (lf 3277145) (lf 3277145))) (node (node (lf 53328528793625) (lf 900822184887795752) (lf 53328528793625) (lf 53328528793625)) (node (lf 7822338331541218279556) (lf 8486511192379956658252) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307430383788) (lf 81369766297620) (lf 130307430383788) (lf 130307430383788)) (lf 864774700399067160))) (node (node (node (lf 188423) (lf 864793392096739386) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 7822338316140471222316) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 134701180977188) (lf 7449747535) (lf 7449747535)) (node (lf 3350935) (lf 107758045659168) (lf 3350935) (lf 3350935))) (node (node (lf 7600842271574581133446) (lf 774702701744554008) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802102669479) (lf 7379535399074901999670) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769369) (lf 828744803935240200) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178801) (lf 127554758049834) (lf 3178801) (lf 3178801))) (node (node (lf 48930482233365) (lf 7822338305145354944536) (lf 48930482233365) (lf 48930482233365)) (node (lf 864796144299262110) (lf 1116994970223198266) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9003056068993060733092) (lf 6272559594774731063308) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408231)) (node (node (lf 12013854883) (lf 954873077803057192) (lf 12013854883) (lf 12013854883)) (node (lf 15503843527) (lf 1117009263874359380) (lf 15503843527) (lf 15503843527)) (node (lf 909393) (lf 891794095985967124) (lf 909393) (lf 909393)) (lf 100059182333963)))) (node (node (node (node (lf 548875) (lf 819749693805658123) (lf 548875) (lf 548875)) (node (lf 125355399856260) (lf 125351439925288) (lf 125355399856260) (lf 125355399856260)) (node (lf 128106595147913) (lf 1103489669972656136) (lf 128106595147913) (lf 128106595147913)) (node (lf 8121147447) (lf 1044928582104989718) (lf 8121147447) (lf 8121147447))) (node (node (lf 900803498022609030) (lf 1026926277485690944) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12819226795) (lf 1008906378532012084) (lf 12819226795) (lf 12819226795)) (node (lf 5436448841) (lf 16443572408) (lf 5436448841) (lf 5436448841)) (node (lf 3260687) (lf 7231979450987862016036) (lf 3260687) (lf 3260687))) (node (node (lf 1812127763) (lf 8412490000317058220056) (lf 1812127763) (lf 1812127763)) (node (lf 1116998273120780440) (lf 8265060179407863906358) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1826975) (lf 7305649318299359805448) (lf 1826975) (lf 1826975)) (node (lf 3309887) (lf 130857454469230) (lf 3309887) (lf 3309887))) (node (node (lf 1532059) (lf 918828887084204072) (lf 1532059) (lf 1532059)) (node (lf 13624713411) (lf 8486529200181396406336) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 738667310608580620) (lf 127008828350631) (lf 127008828350631)) (lf 3424633))) (node (node (node (lf 1597579) (lf 109960223064116) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 7084369473998944649260) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980291) (lf 134702523645972) (lf 13758980291) (lf 13758980291)) (node (lf 141303956185273) (lf 1044946174291296278) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13758505101) (lf 112157300195339) (lf 13758505101) (lf 13758505101)) (node (lf 1466419) (lf 1116998268757737524) (lf 1466419) (lf 1466419)) (node (lf 1008921229322158224) (lf 1103512764146368586) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3244315) (lf 936849888703545382) (lf 3244315) (lf 3244315))) (node (node (lf 14295441557) (lf 7527091320773662916632) (lf 14295441557) (lf 14295441557)) (node (lf 846779546229620890) (lf 9150620988537844842550) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 140752589668560) (lf 891813890416492552) (lf 140752589668560) (lf 140752589668560)) (node (lf 3457353) (lf 891820484265033796) (lf 3457353) (lf 3457353))) (node (node (lf 2080595991) (lf 7113965608) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 9150593976835685220424) (lf 125907840311491) (lf 125907840311491)) (node (lf 136355080093924) (lf 7305793435686459179020) (lf 136355080093924) (lf 136355080093924)) (lf 94567060045835))) (node (node (node (lf 9463472261) (lf 837769590141796363) (lf 9463472261) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 7822284272944942678060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724033677) (lf 16443179040) (lf 114912724033677) (lf 114912724033677)) (node (lf 210014640652350) (lf 101166210138144) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1302673) (lf 123152416636939) (lf 1302673) (lf 1302673)) (node (lf 11437260579116744491030) (lf 116555346772020) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14899789974) (lf 7231754255613330292744) (lf 14899789974) (lf 14899789974)) (node (lf 3326247) (lf 127554489614374) (lf 3326247) (lf 3326247))) (node (node (lf 10671546515) (lf 7822284261949826400280) (lf 10671546515) (lf 10671546515)) (node (lf 4228309023) (lf 918836585679126586) (lf 4228309023) (lf 4228309023)) (node (lf 1603336999258325028) (lf 1044943974328483848) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277151) (lf 1071984268219891786) (lf 3277151) (lf 3277151))) (node (node (lf 10625756967207516225552) (lf 1026922976333217832) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670172896167501956) (lf 9150611993433217990732) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7449960527) (lf 7674584206371291693076) (lf 7449960527) (lf 7449960527)) (lf 1008889888475185176))) (node (node (node (lf 1237127) (lf 918836583665713159) (lf 1237127) (lf 1237127)) (node (lf 1062944631225090188) (lf 8265096202707324796972) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989319) (lf 134702523793446) (lf 6375989319) (lf 6375989319)) (node (lf 3383707) (lf 114355115524128) (lf 3383707) (lf 3383707))) (node (node (lf 139277) (lf 864774695634141208) (lf 139277) (lf 139277)) (node (lf 105015642742935) (lf 8412553067204515938358) (lf 105015642742935) (lf 105015642742935)) (node (lf 1818826) (lf 7674521149379438624776) (lf 1818826) (lf 1818826)) (node (lf 3309873) (lf 936853188446388286) (lf 3309873) (lf 3309873))) (node (node (lf 101715094462613) (lf 8265096191712208519192) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592289) (lf 8412616123096857378880) (lf 4362592289) (lf 4362592289)) (node (lf 61029808136231) (lf 7305577262904345001996) (lf 61029808136231) (lf 61029808136231)) (lf 3359083)) (node (node (lf 8338730055520019054755) (lf 109958276907048) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 1035951066711900256) (lf 48933166964805) (lf 48933166964805)) (node (lf 811059) (lf 1044949472692011028) (lf 811059) (lf 811059)) (lf 109960223064104)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864785690750451723) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628003282983) (lf 136347495776296) (lf 56628003282983) (lf 56628003282983)) (node (lf 128107132035209) (lf 134699301928968) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712130791) (lf 101165136805910) (lf 16712130791) (lf 16712130791))) (node (node (lf 352267) (lf 1116998269764829248) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 864793387331960884) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 134705745215550) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195157) (lf 1044939578160955428) (lf 3195157) (lf 3195157))) (node (node (lf 10403111059) (lf 864774695634239512) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 8412670160794827784246) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338081) (lf 1044925282630533128) (lf 6510338081) (lf 6510338081)) (node (lf 3522881) (lf 7674737351848366751806) (lf 3522881) (lf 3522881))) (node (node (lf 12684845205) (lf 1035922479140667432) (lf 12684845205) (lf 12684845205)) (node (lf 15235375299) (lf 1116998268758081600) (lf 15235375299) (lf 15235375299)) (node (lf 135805189808295) (lf 828755799320117260) (lf 135805189808295) (lf 135805189808295)) (lf 3539321))) (node (node (node (lf 7158066364012550996100) (lf 123154362794036) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 8264961094718503436332) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448843) (lf 134705744871444) (lf 5436448843) (lf 5436448843)) (node (lf 1121531563521933496) (lf 999881586957287446) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 112711552835717) (lf 1026937272333533268) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550856883) (lf 1026930672914726964) (lf 12550856883) (lf 12550856883)) (node (lf 5973385285) (lf 1103512764549021776) (lf 5973385285) (lf 5973385285)) (node (lf 3211553) (lf 1071957877524906022) (lf 3211553) (lf 3211553))) (node (node (lf 1237015) (lf 819738702179123224) (lf 1237015) (lf 1237015)) (node (lf 1548475) (lf 8265006138411358617658) (lf 1548475) (lf 1548475)) (node (lf 7181475939) (lf 7305766411889671651336) (lf 7181475939) (lf 7181475939)) (node (lf 3244363) (lf 936856480538820676) (lf 3244363) (lf 3244363))) (node (node (lf 6375596055) (lf 900819985864507432) (lf 6375596055) (lf 6375596055)) (node (lf 125908377215173) (lf 9150620998433449492552) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076604459) (lf 1044949472155140108) (lf 61030076604459) (lf 61030076604459)) (lf 83572212170776))) (node (node (node (lf 10000375941) (lf 954863185621057590) (lf 10000375941) (lf 10000375941)) (node (lf 837765199679471754) (lf 864785693569187884) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 936861435992506508) (lf 16442392608) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17248821441) (lf 999892582073188384) (lf 17248821441) (lf 17248821441))) (node (node (lf 1433739) (lf 125351439925259) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503480342) (lf 123152416636980) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332287332425) (lf 5534689829625983565832) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162411) (lf 999900283755282474) (lf 3162411) (lf 3162411))) (node (node (lf 1253401) (lf 864774698452910104) (lf 1253401) (lf 1253401)) (node (lf 106115691405471) (lf 9150539925943575281722) (lf 106115691405471) (lf 106115691405471)) (node (lf 128108474425509) (lf 8781587002582412951560) (lf 128108474425509) (lf 128108474425509)) (node (lf 3514795) (lf 1071984268622544976) (lf 3514795) (lf 3514795))) (node (node (lf 2885984291) (lf 900825483422728232) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 8412724220483030745172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909359) (lf 8191120062033862934548) (lf 909359) (lf 909359)) (lf 83571944275992))) (node (node (node (lf 40134926016521) (lf 1116994971229945914) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 9150539918246993887276) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 1103492970520854566) (lf 14027448519) (lf 14027448519)) (node (lf 3260681) (lf 130857453862944) (lf 3260681) (lf 3260681))) (node (node (lf 5435957257) (lf 1008889885857480728) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 7822284278442500816950) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14899822746) (lf 738665108095631368) (lf 14899822746) (lf 14899822746)) (node (lf 3473717) (lf 909834889216999492) (lf 3473717) (lf 3473717))) (node (node (lf 84122707067016) (lf 9150539907251877609496) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115624304824) (lf 7822338327135587500096) (lf 106115624304824) (lf 106115624304824)) (node (lf 13208400242012120989734) (lf 8191020978444014092300) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3539307)) (node (node (lf 55528357437477) (lf 1026932871938015272) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964745) (lf 9150621013826612281444) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007267) (lf 7305604289999667413014) (lf 2007267) (lf 2007267)) (lf 112155286634507)))) (node (node (node (node (lf 1335429) (lf 94567060553772) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 918828887084269612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044945627757707400) (lf 1103472078054785036) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577781943) (lf 1044939577221431318) (lf 16577781943) (lf 16577781943))) (node (node (lf 1400971) (lf 918844284206678088) (lf 1400971) (lf 1400971)) (node (lf 4362444841) (lf 102261695397940) (lf 4362444841) (lf 4362444841)) (node (lf 123709085556937) (lf 134705745264708) (lf 123709085556937) (lf 123709085556937)) (node (lf 3162391) (lf 999889283538681892) (lf 3162391) (lf 3162391))) (node (node (lf 1220629) (lf 1008889885857579032) (lf 1220629) (lf 1220629)) (node (lf 1414162721943142426) (lf 8412724203990356328502) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510288977) (lf 7305658325498614562824) (lf 6510288977) (lf 6510288977)) (node (lf 3260741) (lf 936853182003937342) (lf 3260741) (lf 3260741))) (node (node (lf 12617728140) (lf 102258474123304) (lf 12617728140) (lf 12617728140)) (node (lf 55531042054213) (lf 918844282260521032) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076843046387410583718) (lf 855785093665898508) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359103))) (node (node (node (lf 2483101701) (lf 126452897726516) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 7527109346167288709164) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1103473178237517846) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105533) (lf 828753601236353050) (lf 2105533) (lf 2105533))) (node (node (lf 647185) (lf 116557561544788) (lf 647185) (lf 647185)) (node (lf 12550824083) (lf 1008918473160097844) (lf 12550824083) (lf 12550824083)) (node (lf 16376307908) (lf 134705745477726) (lf 16376307908) (lf 16376307908)) (node (lf 3326241) (lf 882796792335859750) (lf 3326241) (lf 3326241))) (node (node (lf 10256632912558071889926) (lf 7822257240352062128152) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1564735) (lf 7822320309438543102010) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 7305793433487435923464) (lf 15369789603) (lf 15369789603)) (node (lf 3244369) (lf 936857580050448454) (lf 3244369) (lf 3244369))) (node (node (lf 14966579355) (lf 1026920777309929512) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 8486457149184428113996) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630361895557480490) (lf 7010438369321756573716) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 819738704125280280))) (node (node (node (lf 13221666949) (lf 1026920779659116598) (lf 13221666949) (lf 13221666949)) (node (lf 3020201997) (lf 8265042159511796252716) (lf 3020201997) (lf 3020201997)) (node (lf 1695823) (lf 134702523777060) (lf 1695823) (lf 1695823)) (node (lf 3195139) (lf 15570763808) (lf 3195139) (lf 3195139))) (node (node (lf 1695879) (lf 1117019160754192486) (lf 1695879) (lf 1695879)) (node (lf 105015777091751) (lf 1117018059967332404) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972287513) (lf 8191020976244990836744) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326251) (lf 1044943976610185258) (lf 3326251) (lf 3326251))) (node (node (lf 18143619768329) (lf 8265042148516679974936) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911309471) (lf 9150593969139103825978) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108474179749) (lf 5682263784414951669772) (lf 128108474179749) (lf 128108474179749)) (lf 3457381)) (node (node (lf 11476967587) (lf 1026926274868150312) (lf 11476967587) (lf 11476967587)) (node (lf 13490512067) (lf 1026937270387376212) (lf 13490512067) (lf 13490512067)) (node (lf 131407076245678) (lf 855765298966937620) (lf 131407076245678) (lf 131407076245678)) (lf 1116976279532273688))) (node (node (node (lf 79791760605864921497911300) (lf 954868679756480519) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 909359) (lf 1026915280154820652) (lf 909359) (lf 909359)) (node (lf 14966972619) (lf 1103512761730449446) (lf 14966972619) (lf 14966972619)) (node (lf 3195149) (lf 1044926384021225508) (lf 3195149) (lf 3195149))) (node (node (lf 9731940489) (lf 1116976278524985368) (lf 9731940489) (lf 9731940489)) (node (lf 106115288719513) (lf 9150449851752004452406) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826911) (lf 882780298318970888) (lf 1826911) (lf 1826911)) (node (lf 3424567) (lf 936857586492899398) (lf 3424567) (lf 3424567))) (node (node (lf 1269787) (lf 9150611964845915668504) (lf 1269787) (lf 1269787)) (node (lf 140750441922744) (lf 9150503900445091135552) (lf 140750441922744) (lf 140750441922744)) (node (lf 135805726957799) (lf 1044917586317459468) (lf 135805726957799) (lf 135805726957799)) (lf 3441009)) (node (node (lf 55528894341157) (lf 1026937269984591912) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852041) (lf 1103463281693196296) (lf 48933703852041) (lf 48933703852041)) (node (lf 1859763) (lf 882787994900365334) (lf 1859763) (lf 1859763)) (lf 123151745089543))))))
set_option maxRecDepth 524288 in
private def p33149 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26481f852320061a22869c10902b204ea868c40d09a5433e0fc8f6ea19b00d41e650cb83ba083a864c14502391d3e0ee820c8d1f0f8c26940c981921a3c3bc874f0a014236242908c9eeb01547ba45e585221792863c06d00a6022a862c68f019140fe230903e8303042c0c046678cce02a2043c16d010d1a6e3bc869aa153120485450c386de072a860c38b200942fe3918670a17b10cc25550bba0ba0b0a85cd06b03a1407e80f80c8a16f0a047f450b582d60732859c7250e6b1e6c39a50b180ca032434487990ce201fc0029066a15f0fec24b508d852a4232856c081215741140e850a9852a1782853c2cd1fed4296166901aa14700ec05450a18cea1b6a84ec46100ca0e2c84e509f80ca42761fa83d68d1b1a34064509b85221782346c68d0cea01fa349c693019104f6032815f027942662db842aa12f19d439f466180ca198284ac6890191419e7f5821e8f0f1e743c385f28d9b029483386cca1270d144d9506d82be41b2848c6750dd5423e0af80f3047209ec7fb508d8b2a1792845c0e301c240a62c185e49fef019481487510d9a087400880051fed40a603286790d4e40a280fd01f04414226032815f02813ff60648ffd03a1421e1a48868a10b1a8c35746dd8ea21b7238ec7890e39420e0ef8270a1030444823472d8e221cb2333c667019141fe02c826303be0822345c68b019141f682281caa0f70774809507980ca03ac052807d20ef19d43405075821e04ea121c317048541ce04b82428da71b4c3c946f38f3a1bca838c05d00b2068a837c7a30e0b1e74382506d80ca03cc0d481cb027641ae35186b8a0d31d043888686a0cf1d443425065823e0672831c78f0e29418619f837c8da71e0c369505f85660b1482ec6f90e321e5c1b25025819e036c812478f8f221e3a348c6910191416e81c82c4a0b30acc162505785660c6a7eec6131fb9415615982c2a0a706f41b55051856a0d2418d4fdd85663f72827c47b01cd413614b85e0a0970774104504980b2067a823c06f03820b840aa503d856640f236bc7990dad284e2e68a128d931e2436450458d7219d63c48674a06f01a411c9036a087019c09e504182be072a80dc067203540fe07e80c8a07b0b0c7db831a8e071e84381503b858640e67e78626a06f00f403d46f38de60b0a33fc79b0cfd40d67b28758a05b025c03481db205a091436386d98f361b6280fd01f0d914066034902c8d8b032405386678d121e6433e46658e5a032433386928cbb1b14366865d0cca19c439590188e4f1a34064466181921a24346865d0cc219c43939019a03201fa819c0c907ae1a34818c7890e4d40be36687510e5540b60ed821ea0570e2c1ee502980f6000c09d502780a63e0a374c0a5055a19fc3cd86e8a04b01440435023814211d40735021a042032280ed01d01911a8e3c486a2a0431a8c80fc7890d1940763478f950275406e064868d0cc21a8c0a146ef8cca1bba80cc00707ad1a7e3cc869e9ff7019c7fd501780ce00fc079815f202b01ec7f3c0c91fce19c2809c29300e20b7c11546b18ef21ac2808c17109a53fce7f986c4a01f06bc09d500d85260be2805c5a7041d40263cc86c4a00f01b404346ad8f361ab2391c7990e454016064868d0cc21c9c1ea50038cba400635a81cc9fff03247fecfe70d693fee0878ff981921a3433086a302791a9635287790d953fde09d807b1feb1a7c7f9c7990ce13fc635b86978f361a5a109c09f04253fbe33286cc9fdb1e8c3b8c79d0ee13fae36680c90cca1a42109c28f04a5082e105801f04253fa60ed821c8dcf0ab406486e71fcf1e643444fe5819e03441b5478180e20a4c0ee822a811b01b4046466b8cd61e027f1c60b1f96193a7f0c021006a08227bcc0551ef13f7e24484549ed30cfc3cfc60b1ed119be3cf866f0f160d96305862686c70d9407083628e03181c1d984be8cdb19b43804fdd86361c0c337878b0c4d3ede7db87029fb7181c31a4fd983ce07a43004fd7867602ba7eac6030b5218c27e5cfcb0f3d3f4e3c5866f0f3e3f4630586509f673ecc3814fcf8f1a3f363ce86f29f9719bc3c586289f93047c1624fc78c36180c32a83010c693f1630586289f87078c01b4fc189f229c27dfc6130ca13ef60e483708df71e8437d4fbb8c0e04bc2604fb98f3e3ede3d086f09f6b0ac41624fb38f421e2a334c6690dfe0b4a7d8c32b065a0af412846f58f221bd27d7c1ed05220942057c0af033d3eb61468250896319342f4879f0f421dea253c4a701a612c27d5c605097d3ea600e8033078d3e9e0f081df065d3e96195832f013e077c14782509f47131c08e46398ca618e27d0c335065d3e7e30c86369f3b0ce43234f9b87e6353a7ccc0730c3a0fa27cbc7291f2b1de43524f9387d23e462bd85850c013e3e06c80df006d078e0f081e30c013e3630e84cf00e611f41f44f8b8c3218c27c4c48701cd3e1e2fd84d09f0b195431c474b8f321d2a7c1c06d082e022a7c0c479095d3dfe036841501153df629386469ef711dc0398405071a0fa27bcc06d0206104c0454f7780da11dc20683e89eeb01b4081841301113dce19e86469ee30cec3234f6f8c4e152c7b6c78d0eb71e743ad4f6b8b8a191a24ec49d094a039a7b4c6270c9e3d9e3c58f658f421e7a7b1c60f0c513d8615a834106313d7e0f2828d04653d7624784931795) (ReplayFast.packedGroup 6 0x170c32343cf8a921d5c3b943c5878a00841e751b5820202ea8d9c05b089246c61c783c6a35f0d1418e51ad817246ae0c781a0a3530ef426151a78c420bda8d2c3b70985468e32b8528a3430ac48cfc34705a546761de8568a3371c1c37a9058a33318840a582f6a32f17342de5195873212fa8c9c621029613428c8c53f006d463e30290d4a31b04cc261518b8a7e14f401b5189831e13c28c3c099012e16f28c2c3350c8d418e8318370a3070edc25f518185660c7a8bfc1df04a145f604c809722f145ee3c78772a2f314dc2df5053851e0c9c829517780d21cac8188fef0e4e003410f5175813211b43995173803a08228b8c05d041d45be33f8724a2db0f5c8b5d0bf00fd1e76033879d1f2e050a8b4c04300ce03b405287910d3e19f28b3c27d06de0d428b2c605041d458e02083f107ae458685f807ca2bf1434277515d8b8a116a8adc0d301a21782893c0a5224e07327bfc0551efd45660b78154a2af06d4166813aa2ab13041e651538a0613ba8a8c17d02a9453e0788047087e02a28a6c0b9033d452e01f807e8b23162c2c88600a2930e5430051478e5a0f528a2d0af078d25ce1f18972a28711dc1f4514184b2082a89fc40707d144f62328732a27701bc0e080e6a273157c2da5137a0ee029a89ac1c302a943fe02890fea2630d9c1b48337226144ce1428726a2630adc197512f86ae039a361c1c51f11080e0eb82450d86080a896c523092d44ae1c283d4a09f0704037904ea253073405391278cfe1ada892c487220d3e2614b8f88a2471a6434051218d56060a88fc5570c0144761598318a23710fc0534f8382063e0a88cc5230399445e23b84a884cf09a4133864686eb0dd432350e5a1ca19c288ac2cb0611444e01a83c8a21b1ccc34986710e5a4432888c6770d760732887c3ff0101443603f910b800e0f52091d03d0245442628d81cd20d741ac821510181f64402883c2970bc5441625d8124a2073e9c10451018a4640063999000a1ff05cc80350fda08642140c140178d36005a815c0f504ba40aa36dc6db010143ee242838d07d143e61c283d6a1ef070487ac11102a943ce0d7810f208509be02180a484d709bc322826aa1e30e3420383caa1df3e5482150ed80620842875c55f079543a608781a70d0219f434186a30d561aec09d818503960b2c873c31306da0d82872c69f0279438e080844f017543861c683caa1bf1a8c82150a1a14201fa869c71706e142be1c88600a15b016413484530175428e14b83688db719c434f90428d871b0c36d509f80a2401a84cc33d0ee91ba6077804504be1ba284ac40f218d423e2d5808ca0f319fc05250678d963e540a1502f82be403a17dc259207d0bce17985fd05f540b681783d6a05700ec052501f80ca42b2374c0930dd11b3604986cc8ccf024c333501780d2419a7cfc069203d3e4e0398f928cbb01ac32e4f9b8352405a7c6cf8d09a1090e04b82429f1703dc85747a1813242623cec46b20551e6e04990788f33180c7cf47918352434a09ec1a902791e260d4908e8f0b118c84f47838126428a3bcc28120591dd602e82088edf0ffc7cd407f80ca01fa03dc06500f501f6032807c81030194040421d80d20872054c0930151091604b8244830702540c14185812a06121ecc06b07b10f5e03583d6814b024c05244278132109a1eac06b07a90f7603583dc87b701ac1ed422380d2088a10fc069043d088603482208287019c0a1413f80ce04fa0a0c067028104ee033813a884b02642124429813210a2053c093014d02ae04980aa885702642154247812e091a3b4c6031f15021e03780868ebb1e443b446ff8f221bfa3abc7910eb91b8e3ce86e28e8b1e243a246c38f121b0a34cc7890d311cce3cc90948cb71e6432d47198f321cca38bc7190e2d1c2e38c870a8df31c6437c46d58e321b523aac7570ea91cc63ab87308ed71e0c3ba47658f061daa397c7830e5d1d7e3c1875e8be71e842f947538f421dba3a4c7a10ec91c4638887528e8f1c443a447418e221d02390c7110e411c6e3bc87468d771de435d465f8f36197a360c79b0e35198e3cd86c08be71e142f940178cc6005a32fc65f002d196e32d8016a0fb03cc032907ca1bb0c5c0d8828306a142de03490b6a01f043c033900e8303069c0c050db81fe013c80350d98c2e3f527edc6191fb53ebe04f8fae9f5b027c7d646398c0618e27c2c6031f09435e0308f7e8177026c05d45658c0a1592115c071045510c60508430846701c4119422f80e208ba116c071045908c6038823084af027c12b424f813e093a128c09f04a1094e04f825284ab027c12a46318c0618c2260c60709810fa603983e882ab01bc0aa408980da0222047c06d011d158e30285628ad718142b545678c0a159a2b4c6050ad112fe30384be8987181c261408b80da022a319c6030c6518de30186368c6b180c31a508182de4202813c103204d3d7e0388f5ea09f0a5c82750d58b82191a83ed07d00f5060604a8180a15b148c1ff90aca187113c25550758cb2191a372c7830dc940de07a9036a07f09f407c836f05593dae32b83391ed53fa606885e28ea303e4861470f836201a416690748e1b1a8c386437f8ea21c3a1bbc37f0c7e0dda39cc7110e71021e02880868d571e6435546cd84f603bc7f4825d0d99400e04980ef04be0114052468981f2)) (q (ReplayFast.packedGroup 6 0x124c1f59314a62f1874973531581be033403993168ff7124c3fd9314a62f12bc79f531587d6037c0668073095e3d023fdc3f709260fac06f80cd095e3d4a3fac49307d6037c06687f5095e37ba2d0cfcd059116762d085fb0b391fd624983eb01be033403987f5095e37923fac49307d60fc49648de30ff61fd4989d2e30b691fd60388dd5077a157c6e7823709f61fd23fdc3eb07e24b246f180711baa43ac6e782370ff54c4678683f71e094b2e1f592c8a1d700a400c90ea9c03157c9654dc580e601bc700815b1b894c3e305864ca61b0b341439020a617171405c845c8ccb19941ee5309868a3f42983c38b08493fee0d78ffaa60b037406d837306d14c0e379878ca60307e482a525ba4b618aa97fc1ff0aa1448e053912302494bf600a800522d94bee19b92d4a5f319c439183d4a2df45bc05352f78c360c0493452f5866a0d828b1c38522c539ee039807100da347c11d8e7aa5e701cc038806d07e60ffc68f47fb89f21fea978c4f911754bbe8e692eda49e0b0a975c0db00e601bc7188f3f059a15bc78f90a31ea94ba6038806f00da348c706815f1ca54b9e039806f09a54b962f085a0a5c701cc037861909a54b86970806f00da339e699816119cd4b860368cfaa0cf419c11152df804a006409a52dd9eca4b6e2e8864ca5b31c5c3d452d78032009c2e085c50421474e19e91d2a5ab063c0ce52d39f9a0b12968d017259f00541ee52cd8b8615aa965c019004e083a964c0df019a12ba963c6770e520fd41ea800700f9459e0d59166a58b3fd40a052c384f6405a32ec65d043d4b0608d811503394afe19a832aa57b0e141f783d4a577075495cc289043d4ade25f8134a56b0f5c063821ea567013c07f8088a563118421a842507461c7439b52af9f1e0fa2956c48507d14aae2c49220a553034c7f452a79fb208aa952c3370c8d4a8e0da8142a2bf10b48af52a181fe022a94fc3c300ba15a294ec52922d6127294dc481072e10c294cc17f084613ca8eac33323a94a5e037806d02ed4a56038822d005a039a949c78d0eb61522948c3330c8d4a3e31086009f3b195c7ce528d80a20232945c61b0b6218c2944c5ef058d4a1e1cf92858a6e1522941c62109a14a0627791b909a949fe31e837ca4fb191493dc19f033a015c05d52658a7649928d8c5650ac601848d852798c4213321e7c5cd0a6e0f3c2dc52778b9614e42dc5275867a171405c8270a4e70eac1dd8036a4e30d1c1b8526f9d4a3ab42db8eb6a4db1d5c3bf526b8caa1da22cfc53b07c6167a934c6550c65499e7e682c6a4cb169c2b1526384be365a930c1f70aa1497e24785e8a4bb3d94327525b8f1a3f3482c52598242495e16292558df21e5c31451b78c0a46da929c09b013e09c413585c31da949462a5924f8ebe1bda347c61d0d1d49360fa903b856240ea925c3490f3d49263c68fcd20a9491e12e8d8ca48b1e3c31352438a6e152a920c09b0056006c04e8135034148fe19d919ea47b00b4104523b807601ea2bcc5790c0148e633585e8a46f1dac38452358a76180276ac01b005a083a769c89b0c4d19a633487a49c870b4c44dc66d0f2d21ae257845890cb028404e84f490a300ec03e90770f050dee428802b01aa055409b809b013a226c4328e4310d60dea721c0d501ae026c04e83610dfb0cec0cf437b8dfa0cec1bd488d8136027442ec645033d1bf637e8859867a467a37ece431f76028442c86fd110a13648a9888c8dfb183c15a809b013e02741a08ed31b3e0b4c37e819b1f9a047c162825d101921667dd80a110b213648a9885c9c87027c04e8e431daa0c5c7784865805603540aa889b10a2035c8cf863f067a0cec1b088649137026c04e816f0335219604f923110ca226c41383411da60904472519f813602740cf4851805603540aa809b013a48cc0b7885110f648c4435c63f033d214604d809d033e48cc41488510c1e0ac408f813706760b1443586f10df6467a919c09b013a066a918c6190c6948be30c86550c6948b614681e5045948ae02d80baa45327fc4f9839d13cd489e31d81eb83d607b430052258c0207b41975223812e09e4348522183ba08b290fc33d236910ae234838b07ba42cc215465b80d2075432d513f871a44fa90ec46d071615bc1ee521b8ade0f6a90cc0ef01f2331a90bc16302814856308864ea4273bec1fd8f08a42311dc255520f9eda189a906c3df006d45ae037916aa41714dc2a75209a3e6039c04e832ea40f10e421a8d6ca40b45ec2dd52038cd61e4a900c38b08d20fdc8ffd16107a947f66ba81631ab945ae03984ce85af118c1fa916b07b50b3e16785ed05ad47ee01d8439014d364e13c827b1b2547e602e8134a3ef16dc21351f588c23fe2882c04b220947ce04f828f01cd47c61fe84bb09d547be1928362a3db04240878d5ea3d741e43394ff980ce3fe28f4c0610abe083a8f3c061006d47962a0861f0c01478e13c81d704b609128f0c0e501a608b400f808aa37311f48dc5021835240840a051df837a0c9c1478360a3bb16ec8edc33f047e0ca28ecc5eb0c99475e1b3832522611c5637a8714a3ab0d4c15b8328a3a702e40d151d18ba2473e24984b0a39b14d42a551cb8ae647263a48758a38f195432351c58b9a193a8e1c6530ed147062d58768a37f1dac8cb51bd851e0da28ddc49f0a6146e61c983e8a36f) (ReplayFast.packedGroup 6 0x4062403c24f00de01cc1908e291cd6057c07980711d861fd44038f2f0082207c11c807a903f01bc0398e291cd606a40af80f300e23b0c06e80db0cee1aec0e8836d0f120dbc16583691e310c8666d824f07d601cc037806d07fa0c849888ef502f64b7c40f881181be03342554321849e0ff46f28cdb0f620fac039806f064239b47168f31194e03cc0af81a910ce3324323806f00e638b40388ec7260a3c6c14390a7046e204474c4cc981be0334964486780de01cc71680711d8e0b2c3c44321849e0ff46f28cdb0f621fd41f58073100e3994039806f1c4206a40af80f3193201c475e80cd01be12ac3c4823905960b34788832106da0dcc0e886470d72114433a923b1b5d0c8603980711d7a09ec64c80cd01be12ac21980dd01b6018c013836121463ccc19086471be217142288f2b04a236bc2368edb102b00ec94b432180e60cd41908199102a3b6c12e8dae900f03341f580df0956379466d824f0f62009c9759315089a191c19d87b3199d1fae15187ea8f6708e473d47b187d6037c066807100de018c01380f50f620fd41f883f70f6608e42938f391ea238dc7ac931509563a7c7398433089e00fc0d48cc71b71149e32b80dd01b601bc2938e6f1c621e2416582cd06d23c7a3d9cecd0a4e3b223d8c07300e21ecc3d88ec50a4e373a3d9cf011e060ffc2938efe8f6309ec11c87b101ea194c32b80730f6639ac88a87888f67058c3d981b5214d1ece3298685100d1ec6039806f1c5238ac1ff85271c4d093e6f28cdb00e601bc0368027049e1ecc6a68dcf1a9633b46a783f91a7e4c5468781d50a62195c3298d0101f608d4433848b0f61219e40385e70f3d1ece036802710ce354c6ac83ed08c6351498a8d150a6201c40368d2303aa01bc67880dd01b6018c32b86531a0a06a407d827b046a1ec469c83690596087436487270f66179c7f147b184f606a403182cd06de08743d88fea90cf01b4038806f004e0fcc1f78d2119de35546a193151a2614c432b86531a06058411a880701f2018c30583650f163d94326865108e20dbc3d8930c8d0b3f4c1b2424f9bca45ac039807100de01b4293824f1a5e346c0bd92e124621f7c30583650f163d9498b864d0ade1f4a127c3eb01be03342558de519b645ac3fa868510ce093a663c27b03aa097c33380a907a61a04364821e90cf01cc0368c1718220fbc607424f998e10cc29383eb01ba01cc037806d00c6009c1278d4d19e2341468a8d450352013466986471be217142288d5104a233542348cc901da219c3334cd380da34540388d23046a0cec667c7eb05460cf43f1424f998e149c1f5807300de01b41278ced1a02343c0b08d4f199e1fec7be807100e601b468f80dd01b608d43da830506061fac151836f0fc64bd469b4ccf80da01cc68780711a3e037401385c508a209446688867046a1f8a127c3eb00e201bc03683ef1a3a33ac67f8d0d1a8e07540b081a9049e191c6f885c108a235042d88ccf013211a42b680ed199b08d4961424f80da01bc67581a91a1a0374013833d03320cdc1278ccf01da219c0229126998f006401392d70eea459419e8f7c9023009c84c46859bca45ac22683eb25d63df419b87f519b637948b584330882113c22683eb25d6204429392910d0a009c7ce87748d0b0db434287af867209d2342cccd00da486406e807300de018c013824f0f5e331c66486851a1e338c68a8cf71a2206a466584691ffd1a16038806f00da011405486830d0a1aec37782ad046a348c67c8ce5199705840d481d0999301c4036827b04f23462663c06d243201cc038806f00c633446638cc919a6332c6628d93035208d423486e6999b0374036802704b2093c4338cc904b6333240ac815054e1f8a449d0391f6920464088f7c90cf097412f8d08903f0ef4989481181be0374013833d049e178443380dd01b60d9c0368811103e20541a285cd1a79219e03682a310ce224c12085cd1a554bae01480190c0e18141e552c9889a12aa94bc25d0ccd49560c782b7065537c606f80cd088612aa6f4d25520b1379e94b8e9c9bcb1fd497188d125ce20dc310836510b6378e3c68dd59f9a3ed26e7c07300e23b0c9798ec099bf3d041ff8f4299b7337c039806d19b6373c6f283ff1bcd373e0398cdf1bd2140c9654cdf99be0fdc6f98cdf0fea0fac6f892c907e20fd46f18dd51c02373a6eac0711baa4a5e11b88009be3337c1fb85031be1337e97187f500da337c94b92eb0a061f3c27488d0a5d701b466e48dd8e5240c47ca87270016410a3fac5110fea124c1f580df019a01cc03688dd095e352a46ec7f507d6037c06684af11b94b7629d85649aaf17ec2694d25846a349246ec49325c6037c06e807100da34846a984e3262e23742b785e31aad1fee2da85b30a7615a23fac7fb0fea124c1f5802725ba0fdc98c84f90c561e343ca8fcd0eaa149497581f1262a0b2425f8832a63b14d42a4507d81e601c40378e311d923a740af81a9007e41f298dc287214d4bae07980df019a01c403784af1c623b2474e815f035200fc11b907d83aa01ec83e867106da40240388ec900de38c413d8789043e0b2c9755319a5ba0fdc1f887fb0fea124c1f592e301be03340388027095e3b2479b93151d3a08dc40353158abe45c296ed2e3262e4c5427188dd25ce211c304862110c23ed496e86f0a62b))) (q (q (ReplayFast.packedGroup 6 0x4a82728c305245d38c67118e31017538de218838f098538c600f802104a238ae07284309c5315bc32e44f3831e13ca713c095012e4602711c0d101a6094401a84309c4307fc1304e1b9042170c46b4e138b4a18c2706c1dd0455382e0fc854a9c031df46fbc5cd0bd137c63a991969bcf00c400e820e9bcb0b6c1174dcf83ba08ba6e2c00f07a936e68bd86289b6b03d432e4db19fea01f26d7c0532095364e1c283d89b1f096c81f4d558902179232ed2fd0cb9337e1d0920a976b17442e68bb48edf187c29d859886430c846aa876f1ab10c861908cde9b130e841cf89e49a2700ec6894d7d80da03fc7c44d4f809e105c9504d4983aa0a1c10e4d478c0242bc6a0c543006d1eae30587aa9a7b0dac1b48333065d34de2c092ac9a57040c20b80889a3b07947d64d1381d647ac03d4cf585c2414a677c117208d333608882dd22b1332630e85988bbb07041b445db8bb603942ee4cc58ba2193c3d286ff0eba0b442f785728fa714d48e685d123951ee684281848f6b0fe421f804701e2118c1c292bd0e4a40c4360873f0746136c24b47b1a0620f522f0c055082a0222127c60d0a6a4a4c31341818ade4ae200cc06f00e200640c0824f0bc20fdc706806d0472047c0bb8e0302ca1ed22f0c06f00da047c1f58cf107e60fbc6778ceb19e633246898cc50fa645ac037806d19e2300408f8f7d02ee3384700816719c6097c19e87b881bf037c06e85e08f573f2c326479583aa33323aac11f0981196e0d48d2a8a4f41cc36e92228a4b0b2c8ef43d39f2e0f7200cc52503020f4c1fa83f7003201c476488671ea214c40c083f507ee149a00cc525049e0f4c0ad810910ce140c1f5818107ee0fc4127811f1e7200646898181049e00f41fb80711eb23b346dc8f4b01260e2c81b86710cb6380474f45258a4a0f4c127815b023e01bc03692e30f5514961f580df019a12bc12783d303020fd41f883f7023e0fac039806f0f623cdc26784ff098243ac67a862b0f2a1d542924cf580e23b248758de68a4b01c47648e9d046e41f429248d18ca614c23d5c1770fbd0f4e12787ab07a51f4e26092e319ea135c26e88d08f57057408f807300de01b40bb84cf0a061f3c97184e30fbd0f4e1278181023e01bc0368d1d02ee1eac1e993170fa51eae68e806d049e047c03781770f5634140d4807100da348c084827b1a5703e47fc4d1d80da093c0ac8d049a27037c06690c29a0306a4676c109208500a60db9042803300a400c8c4388821ece26083c6864706d498d4181849e06041918073023e01c472882391b8a01b41b3c06f02ee1ed2191c18100e601bc19183670352389c1ff8e2886cf0604127816500e601c403787b31d82389c08483668f670604127816501e600f41f5807300e201bc1fd8493039a1ae433a869900f61ecc81b8e0b1d7a3b1c8758109096604921b3d0e5206d0c8e06e80db00e601bc67681a9034e06ac7098df71c36310c1b9832306cd310e67681a900de01cc0d68e2b1886093c08f83eb25963df468981a299db0fac06f80cd095e06041278ced0d7219d40b2807300e201bc6808e0b0212437a680c165206d33b62888181049e059407981cc830301cc036824f1a5e06046a64cd181da029a0c0cd2b096601cc03684bb1a7e135c0378ced02ba042468e806d00e6334408f8d01034603b40c04d1fa5c6234268ec3eb005200641e3807100e601b468f806f19da46cc2278d491a960264230827b01fa34747fc4d2b80da01cc0378ced02ba047c0bb84c10f9934760d48d0099eb22d427188c086c3010c092418180da01cc0378ced035204240388d1f01ba036c03181cd0d721adc35186ad0f22455c1658d3706e60d841898323030233d268cc04301da448a689c0df019a11442554d11a40617a2687c2cb0281343616687889a13187426a40a984be02a2681c7930c55336e28087110d51334e0ea821c999f09047b0424f849e219e27f916a903f3f3c162481581ea08e413d87331ff219c4001807a9023480c1b248078cae14b23fac3f51e111f8e1ff8efe8f6301b419087b107e63552190c3f706411ec60368d5886430fd47a9424f849e336c6f287b10a62336c6f2824f0642201c1fb83f100e201bc3f18e671df6388c75f80f302be06a43c4823904f6429c16593051e291fae0ed90168fc7336c6f2824f06420fdc403807300e201bc3f193111cea3b3c71c80f302be06a43c4823904f6429c16593051e491f8e66d8de5049e0c841fb880700e201bc01387eb1c1a4c5411c8e07067a06646be825f0fc51fae66d824f06420fdc3fa8071004e03d43f58e5325d24c540d48e7d007e08ec888807a8fd7093c19083f719b6204421984410fd6113c12c881f102a02646da47eb849e08e43f58866998f07fc1648cb1a49e15423f5c33b0fd520461f5881090cf08e43f1481f84f608e41fb80270866110440a8d891b6a4c542348f9b1b1d205613d823901ea0fdc0318027007602a434086750d9201ec0af93151c9a075466381390439201e1f583f107ee207c3d88815100d207e9758c9c902b0fdc1f883eb01be0374066807100de018c01386471992388c75f8df101ea09ec73384ab1e6a06a421985c508a211a41288db1102a3b72403c3f707e20fd41f58f5319623cdc323855d26250c8666d8de5049e1ec429880730642201c7a142818502) (ReplayFast.packedGroup 6 0x26c0688fb1226238c427a53d389f62af29e8d377275a4f0c9e4cac909fa2afa9e1d3ad26ee4f0c9e3d3c9278d4f3e2e686130c994f0e9e1918909fe4eb49e78337031e4b5c9bb84f920cb13ec5e08b0d26e20ac43d18fcd20ca0b129e7d3cf031e4f0c96b93ad09fa2f2458782b10c1e462427f85cd261e1e8c3d28fcd0f1e0b1425c8628a79f4ddc5ed918909fe4f362e6866f8cde4c3a9e4c4f927914f2e1b48fb0a79313ec5e153c797ba13f45e553c588fe10c29e1d3ad26ee4f0c27c84fb14ce0a8c5bb53c3a78613f453482a316f14f0e9bb8a6f05462e029e0c4ff231146c68d884f4a77f1e4c3b28572a77b4df497e82bd057e49ca9ddccc9052a08aa9dcc3e308414ede31e856aa76b14ec2b353b3803e00d41e3537da73a3e942b252358c0a48d25cccb9909f62e8a7d3c337273a17042b18565075e3e9c9be53a9a7524e4a9d8cac921462aca9d7c4d909ba13844af5205a40a189a9d6c337031e4e742e093ad076a15a488180b500ba06829d6d39f031e3f5c19b939d0b824ddc8af84f5095e3cc488185692366067a798c5c1016a3cc29d5c6130c9d4ea626d84df175d4e9e4fe82a114dd33163098cc4a74b2c9426b8b0aa74717343cf53a18562183c168539f8cb24d729cec5ff0a7e4d129cbd39717014e6e4fe81f514dd4e6630092e726f54e5e2718b6aa72b2c5426e8b04a72725ec4b284d712ed4d7e06a935e90d7026c05080cb01b221aa011c09d00464dfa9c8d37b06514e3e01381ef049a039a9c6c09d005a4d129bbd377097d4e2e41d883726f94dde8c4818f09ea11fc9bb53898922124c55853878a72172c2dd538589f62b129c1c4910bd1473e2e68613239d4e0619b819ca6ff0cac196809f26f54df619b937b006e062c9a2537b857a0afc01b5379847e0cb27f8c1251fe207329bbc3bd26eb0e3c21853739f720b129b8c5cd261d4dbe30282bd0a7e18029b6c701095d34466888fc4a3bb14e42ec91dd24294dae27384e31f76258a9b4c5a50c6d4d9e32a90d89f9304bc0d145f18be23f2291cc793091e48e29b2c1f505854bf62b192fd0ad54d8e2e885e8a6c33d9498c535f81c207147d851118b8244429aec6050b824a929adc11f23514d0e11f93429f933f24261535983c60822379c6f30f4517ae2f5864ea6af13f45e4535583ea4b6a9a9c037057a351a9a8ca7b17d64d3e0ff934b8c164d2a9a6c3bd097d4d2e1b28f6f0f1a17bc37950bb83e242ea81cd0390c554d260ff81f91325150e30f85430c014d1e0ff81f913354d16197832b051e0942969c11f25a54d0e19f832ca6830adc74e533f8dea1d5c163932b0a9d4cf625f933b8732483a99ccf6d0c494cde25f84c1071e4cd602f83c8a1d743ac93b5333823e3ed2998c399023e4cb2997c1f5140d4cb6981920aa6570e6408f84c2a4a349441645329856e0d74194532781f21e52992c06100ba130a991c5d924ee3fb490a520fa41e4a12990d2771fda4c6298fc1ff03f2262a98cc5d90c22193298bc1f71edd4c560fa89fea62708fc8ea4301856e47541a9861b0602347417a531186be47ca982c7490f1546462b5856507824642981d24f05914bf62ff8fa4a46b188491a52f58a6e0ac430992db0dee1bc43af85f3096a482a95cd2b91ec54bce0ff82b1260618a2975c6290f1a1d6c7e6920b097a0b228edd1db0c9d4ba630e83e309994b863068626a5bf07fc96dc2b105854b5e19982b706a60caa965d24f058d14be23a852ea593081c01b52c783f24732961c47508613c7e15b91e49e330e4c23e84309e2b3c7c78c83ed1e29434e86987a8a5730ac498152b18a764a8630e8600a52f110425f5293a0b20b141588aeea48f18ac3c68fcd20b20b141588af0a46340e43145223814212fc260838f025600da90dd219175613a44bc521989c6139c4b043bf877e4632909c3391fc522ae00c88aaa4071fec2b551cb8206022a8c0c17f2301471e15882c6a35b0ed498544a18942039a8bdc1210589456630186530c8d455e30983470c9d454630e85a29b7318346dc9276a24f19bc84c511b89b213745d651158bf61332888c3b524c9442609b84cea1d7182c9228772a1cb13647b150c38ee242d63be85e8a147124c2f450998c224b6a842c5371c1541f68e682350ae5412e30c84cc97c717445f144d582aa135281cc5a10f1940de01b82bf0c0140860a8811ca03f14dc8675019a42634ca7f5c021041d3f8e30191c69fa746047db90549f9f3f4c3144fcb8b9a1eaa7d6c34516c53e262e68fe29eb3018422e4f518df20b126f1cde31ec53d2e8cb85cd0ed61e9c3274f3987823cd610385689db7184c1a38eda9e67174490a4f3187821172795c067204120be00c882e9e07182c7b74eff8df2416277dd17b232d3bd60f2828d04ad3b7620585a30b5d3b6e10c8cc4997317349254c59a0de193a62bcc570a32148c62c4c5798ae147465c4ecd81da449a764c1c322a13b1e0d691089d8b03dc80f46cd80d21b32761c0f7258d3b061c392b09d7f096c9234ebd81e642d216bc0f705ad1e760db879c9afb026c6be40a9808a02a274fc1b303093a76303928e9d3311c490d4e7b81e2446a739c3372359090e14182428f4311b43d0479b80761e6a6f2c1e71bc933460218cd09cdf0d1c7df4e6b838a428a3c8c0670f211e0e07587829ccb194c9184e53809e)) (q (ReplayFast.packedGroup 6 0x182c92e4fed858e2a568c484ff1f95208e3c6878b0ee23d948bc93431fa10b1e9b981ed06ba0adc15f82bd055e0c0419b9189031e13d427f850f0a1a38dc08f8133152a21941638823006e10bc27d8a6c858f07fc16386f70ebe46549054a958a6e2a547f6937989f62b1a9b9c1ed06ba0cdc8cf82b7057e0af48c4818f09ea143c9c093cb026603740688037085e4e9a71bc4c30342112471b53178c3a18046a0c5411a81223629b860b219e4d2444689fca5eb063c19552eda44a26a292ec9a7244b14dc98b4fcf8c163f3a1aec8d506b9340e681854aa41309f407e86e686bb2f2c19b818f23120cac9a284f50a1e14341ae8027006a10c4057920897970cdc0c78bcb231146f6976920a9faf23540f68fa58c0e0cdc7d28621031e48927d2c18f066e2eec9af91889797143c5dd48d5866e4e347eb41ed860218b40f68f6c918b2cac5fc835fa31213fc9e741ed860223149bc8bf314fa2b640f681ff056e4bd459241ed83da4de418088d526e507b69bc8301171a2b6453e88d5118a0cdc0c791bd06560cbc7d29345164a0d7c68e81ed09fa2f2c057925d271d4de627c88c4a6e70cdc7ebc18f065e3e949a28d1d066e063c19781ed006a0cac1ab91890a1a13d49c78fd708613fb6423884b066e3f5c073835526f23fb2975c3e30831457e2a092a0918b0c045ee92eb118a2c745e1c18f25ad23165f38537066e063c462832d047e462427f8fec918b063c46088c506ae0d5427d8bc31fae457c0734fed8b9a4f3c7f685baa5d70c045ee8ad11712230453b8337031e13ec5e191bd163a0adc195832f06be02bc8f9925d885a13d28dec1ff27824ec27b6cbed09f22f82681c75f1a05149e13c8526911b4bac25b84b9265919363128f6d24850c068de93c30c5a4974180888d17ad0c069e1862d237a49741808b1f17d62b4c30985cd0562462472884ff12f219340909372a4bb4f0c31691bd17160a8c53c477ba4ba1dea8ded3c3237a29ec9e9c2a114154f4605a81a2a37b4f0c3018337031e18644329189244a13fc286850f09ea0abc15b82bf25c6108c8de8655252239440aa93d11fae112c07381a106aa047c196823f22f21dcc3b586f50f4e0b149e78a8ea73b063c19b842f273a4dea9e1c62d237a4f0c9e983011ca2180c32a8619066e063c8c492252522143c27a82bf02aa4f4422384bf27b313e45ef488d8caa180c31692e3252222342e353d38c5a180c8de86552786394430c8301066e063c4329189244a4a4427f850d0a1e13d415782bf25c6108c0aa93d11fae112c07381a106aa047c196823f27a60b148df86f6a2f70ac48bd53c3a37a394430c83010caa180c19b818f10ca462494884ff0a1a143c27a922525c6108c15782bf02aa4f447eb84470896039c25f81a106aa047c196823f27860b1437b84f90ed645e453a93d78542280a9e1c4f9159e288454693c3134d4a960bf819c911b180c95286190e0212fc1df863109820eb42d8812b111a4d4a9eac0790e6249829e1c61303ee4f0a9e9cadd1522465c7f693cea7a3186478c84d2a1db017487653c38b9a19349ded035248547668ec85baa66312fc99884c0a76339bc7dc92daa75b14dc2dd539983f24e628dec603066e063c8de861910ca4624287850d09ea489421882b700424f2c06893a78176067a8dec18f0c060cdc30c886509ea4b8c2179225237a4dea912d22526894e7609680b503414e6e0fb88e8a7334b6c9279242a6fb07fc9b0d2ed248546c68d88a4e8e2b3ef438a82c4a5fb13e456752698a7218542e584a1843215ca24cc49909411d860c784f48e631d843988402a4cf07e415892ee9f4f06740cf8f8580ae04d2316d267031e18b49bb93ad10662b3c8c48f8509fe3e9c2e685a50b564ec456693610ef5499e31684f9275a288c7c2935d0caa4f427c2c337031e4e748c4926726ee46249d68337031e4e7430286191ca2143430084f5057e3e128e8c4e51751473e26f8ab4a3630a8c15089da9fbf0a9c5254bd188463f7a319c42307321152316d377066e4f0c31686330caa4d740c7918923624d149c0801f00622f4409a51b1831e0cdc2fe82bf09ea49a423f83051f0b10c4010813503392f461828f848c674eb4316865526ba0c0431993770b5616948c484ff09f62f4427c8b99239e2c325e8cb9f17a22c4c30991d09c63016c0d0462da75a4ddc19b862d031e46249af92e31f4e38c45dd85fd09ea028497e91b09c63063c19b93ad23124b8c7d382b71c624df29abd2730ac54c662e69156a5fb18f4318462d866e18b40c79189273a499e27a847f086200841c791031c6215a2316d3ad0b560cdc30285c126ba21ac316818f273a46f48818569075e4e628dec0b5033d2eee19791bd06551bce1dd85668c674ddc9d6818f27a619549ae935725fa0c048c484ff2632185c31983050de613f45dd8a688de72c549cd82b10de64f3a5ddcbbb161e27d44b482b1279e07d409092670f454c6698c84fd17b24c8421184f4a6af4eb42d293d30caa4d741809377231213fc97e931909fa4e9a98cca69178e2c3c4fa9319056207d437951b1a73a4ef48d852fda6ae2f6a7d3c5c1066e4bf41da83c110d63e9a9e9d3d114a20a9c4c953d185464f42993c1ad264d4f4615089dca75b4f449bb93ad27863ec293ec63d07013ec627c93d29c630cdc9af819f24fa) (q (ReplayFast.packedGroup 6 0x3fee04a8ffaa81f3ea4969540d80be0f1aa05c2490659418e8318626a237446c5d384e317b550260568274a80f015404654058136028422d540382a2134c9ee84d0a803054417c48a58bfa0472011c337013a027c06a80d72262008a05dc0ff01751f462b585650a7a0f1a3e5c7d109c6139c3e547d18fa213a445253ff8c42134a9fec5ff0bf60bda9fdc6ad0ce5164e2c98600a72b0cec0d14b9b8bb22b325cccb9909f213f45cd52f3a72a4bca9fcc53f040a15920c6c1a3033e044c8fc4127831a049c0d053f790ca3e3c01b418b806e062c9bf53f589f626929f9c4ff0a594fc6281852ca7df140c278526385664fba75fc09d013e0cba741c63f03453a069318e809b333afc6cc825f1d0533c60508cf0a7df0d1418d53ed939213f44e553eb949e13e452853e989f62dda9f3d393251d45ce0c684f09cf7090418c4e03808e39ea6e3c1bb022e05526e0c03122e533c61c78036967f2cfc5a084dd16a12cfe26c8b3e99bb33c46e38cdd02be3702678d3e519e2059470153e582b2056c68253c3851e095a122c5b704894e569ca84e327854f8e69982391d614f86149822ca7bf46e49e284cca7bb120c1f451a18c2646829edc34506e13e3e0c68f8f27974f1427a4f8f89de13c4218818d1f1d06260c484f0a7872c0c58284d916154ec601f82d6a4bb187c9c9860095ff497457f5259a4b226829d4c34515cd4e3608481a91ff14dae0fa8fd2a1274e3484989b49a174dac68582391cf12cfe2718b3ea74f07d482a53a5838a133a9ceca5f09b229729c9c2b92725438e02d90e2a72f299453e84d714ed4e4e15d8036a71f11e4254538d868e0d244e247ef80321fba9c5c29504592e8e9c5895d09ce2e8a9c5c4e109b2257a40ac06910294e0627a819509812bfe59d834915fd47469d4939323a22f729b9c18d09e941be1a2865120de0c729b5c23b046a346a9afcd3504723ad29a8d273268b188415d8600a68700dc09584c0a64302e422c5311868a316418e52f3a74a2c725c6d2f316ea2e2426b8b8ca5e74e5c26e84d916d94bb615389a8a5ab0b0485752d380be04d2965cb3506922bda92ec347068a2bca92cd0551389045608a8600a4af0acc1588aeca49349241b25251868a3cca90cc0ad033d44be1a2879ea1cb2abc15389b0a16b0d548975065867a02b41384fed83da195c29684ff066e3f541be4fd78b9a12c27eac33f0d09286619f91c48937122429842bf83fe4942126c2b703da0cdc0c7824d015e0cbc9a2832b0936009c988424d866e063c19793451432093415f4fa58c164cf274dc49f0a553a162e683470f3d38de3d1875b2509344e48e84e9156532c625b920e97bf2f7c26e84e112112f7e52e84e91215110e2218646943307b419b935f0a55166e30e859a92e732c416148e5889a12fa470c4d3226a133246ad195250923162da8f0c917b08fc45e48bf84be344a45ec4230b7d22e606880cf06d122de7428e9b0b6e3a8a446c5370b71207632b833706a60df240cc399049d1f5e0f6862d8a064622279c75b216910b632b853086bf13fc295435d854e2642180c6170ca63f5215fc337271a07b40c79345015e009c073842d0a0a13ca0f6c62d057e07b44638301031e0d7c26084f5057a04cc91143018fae0afc31681ed118e23241808bed17ae138427e8979178a063c27a939d06b91f5e15f862d03da0c045f683370fae0abc15b8ad3163e183c92b811f25a91f5e1af82bf0c5a07b446388c906022fb45eb84fd0c162f140c7835d055e13d4569939d24b225e20f6c2bf060218b40f68bf9103213e43eb8bde903313642738bdf1f7625f23ebc62d06020afc0f68bf915ba28641afc8d51f4907b615f862d03da0d7427d835f09ce1f5c7dd84bf24320ecc4b547d789f613e445c88b7177a25c40c7939d09e90d7e54a81ed8c5a0afc1808adf1fae0abc15b82bf0c5a0c040f68337031e462446284f50a1a1e8c9698e36858f13ec5e742bf858e0afc56b830117e618b49a842bf858e0d7415f82bd055e1f5c1af888d098212fc08f812f02660e6445e882310322074486803709d20ea452f48bd8fae0d7444684c1026604bc25f835f058e0af448f938b09d20ea455a488d952a0d7e18082c706ba0adc59282af0a6e1f5c56c8a7d03fe4cfc3d2835e8fb70eb425f47d78fae07b4163888c8faf07b4163835d056e288c547860f25d90b1e1ae82bf057a0c0416388bd117e130425f812f026623849b584e707521f5c3ed937a91c323944708983006e13941d48bb8917f22f41ae88bf12e628661578337031e462427a847f1c6e047c305925692e70b1c18088e111ca22f41ae82bf057a0cdc0c7918909ea143471b8133006e13ec2178bd4917f0d741638843108a22f415f82bd066e063c8c484f50a1a38dc0998037085e4e1245ec2c706ba07b44b984e709b225d445f88bd09f6063c27a939d178125ce1ae82b703da0b1c305897309f22c6c9798a7492e70b1c97e482383fe4b2c90542c786ba0af42fe8337031e462427a850d058e38dc09992e724450b1e0c7835d09ea108c8c4850f09fe219416382b7057e17f419b8a191046138c27384d925ce25cc9ce906492e705544ae84d3264225ca411c18f09ea108c19b860b104618a250cc18f06ba13d4211918909fe0b1c15b83371fda288450c882321c93fb61638fed09b2) (ReplayFast.packedGroup 6 0x180c30384b912ed516e303945b09722472a2dc60728b612e473f88f4a8b7181430384b912e1516685f881ea53b18ec36182972539515e64f8061289132ce0ea8c5784f6087a62acc5718aa146c2918cb2a8ab11241e65453880a102c64f516f81e2207c21c916ea8a330642038c0ea89f06d4676544d81ee5052a25c50b0a59418e3079062a893181430390e0a88f142494e4ebf9d7e18ec29685310a161272a22c92703fe25fa1bdc5f90c860dea75fc5f525cd0dee75f837aa88726040908ae2a88318eca1fc4a50a6150f61598241063d166e2cd915107c616d29ded3bd238950ee0fc92488943185425052058a72172c90254398c0e3dcaa1bc293254d50d630085a31fb250d27d0c24b1f41444e00f9112a86b0a4c174822a9cff07e49a54d258b86159244dc75520b117c61a4860f0be2226c1b245f1843217c268bce7f1a4a345a73fc239047639faa19c06501ea09e486246e986de09f43744027806a00b4013801f066e4e42a18c1dd22e1424670b823b212150be310814b09a53fc63038646817704240d48ff0809f013c05d542d80b246d2a15c4c100be12faa14c349056a0c62a13c60f0c4d4136243904ca84b17042b55423888a015c8da54218ba218442584e41812e02547204e2988e238a2a0fc0eb00fd50760d580fb0d254dfe1488256a5b33a2c11a8eb4a4e34b6493852f1942226c40ff899aa41307d40fb8ade91b7236c41381ff1095385e01f920899cf00fc03e46ed8d761bb2671cce702d6057c70b471799c605ac38b4ce39a2a058467152ef8472504a971c1e322e14b560878182a4db07942c1822ca1234244156506b835241ac6655209847601ea8c3c6bb03a144b633b871b09d544661c5846907ad433601d807ca187033c07184aaa17311d49ba507d884613ba18dc2b50635409601a803325a93ee60d490b902753da67bc85308e431c843434e0780a6083c10485c30ac5375607d91189b6b0794146822a9a4f044481281549a3f383402980d1200d2f2e0288134919b003c00a901691970fcc89648c7871e4f12460c06700d20b52297c5050a5e13ba45dc33309e213d423f838f216a4dfa45ac14b02f5084603090cd04210e5e27884f5072e4f12458c5fd09a122ae455890d09b2242a456ca7714fa136c48848ab89ce138453748a98a02060c356874c914f173498793cf1649228e2e684f32485227e247839d112f17a4936854891232d641a48b1e911311940dc920891031be482a48779e6640d48e6487185fe0dda2b8c5cd0c1614e41b2879f0cde1e343c981b905360aa43b887650cd6461c93b857126c611ac035838b0d261ce421b84248dcf03f423286e681bf14dc3af876b01be152a433c5cd1ed20df2430d0c30b71217e0308cf090b7194c31848578ade3c12426c27b1b6919a630986691f7d1a36032868c908f3f6411747e5813e026c13587e4907f162489f483d807a042c079818327f601f241bc46f257920ce23192bc905f027c14680e6903f11a41c583d49003042c0d381828fbf146c0d68ebc8f8f06dc0a147bf89760e8a3d5c7ab0e251c5e0af8e068c5303d403f460983f24bba1b4c3b70b86499206ec67700f9018e6ea87a28033186403180dd06d2139c26c80190c1222047dd87c68c13018c06e836909ce1364310916b09fe18241a38e6f0f521c5c29083708c13215c7dd87be86d3037400c85fd00c601bc0368629108e0da428d81c90fbe05dc08f86211796218443b8e6f1f7241621b4c0190c5217f48b584ff0c422f2c43088771cde4b649ed40dd8032182431492e301ba036c310886106d20d1c1848ef08c53186444b460990ce1824314878b1eca006430e880121322242400c62100321824314878b1eca17f47e78e6f068a2f2c42647cf831e1f3619b832a8f571c1482b45f1856a0b4200cc5f10032186403188ab0e0213ec45840198be2187403180190f5622a438084fb11591eae30e85f10f5612fc00c87cd00c61f3c27d889e8f9f0e6400c83bd049e229a3e6c6210982047c25f8399076e1f34158881f25c11f36127885e8f5720fc25f8399105e0edc127883c8be3018c2f8861d00c61f3c40092f122d613fc41987cd09b217443d54833a2d613fc2fe806f00da05dc08f833b09f21a1482f833f25ea21c2400c0630f9e45ac27f861d0c12139c314878b1eca13e484c88ba8f9f186403184f9118117c627c88328b3b3f3415985f10be5018e031880081bf4eb40f8823f04d9018e06f80631a3d0bce29a87a30f4a1d6c3ae907c80c722242ce88cb0c1a189c3c58f650f2619ac3b2878d0ee23f3400c88a300e201bc84c8f3303720cfc15080630692216c17982ff106e1f3c82c90550242047c0fc88b5234a231a031c063119a174430692770a7216ec9b1846b0ae6076c693459d80e601c42ce91509a4f03f4293459d8c160064451807100e616742d388c700da14cc7b788cd0b9a08ec11a8d2691130a9c444541b876e4992a0cc59527151f4e30887d29d87118c7614d0182b23402a0bc0b922b93ce62e28f38a33b17048ce4d7d838a35f2054c0ef015109be076826ea7f3170c9fc50df82ba437a986c06926194076033901c91bb019c46e51238086448a709c6171c2540b62b7902d030150561fd804100f9504e3658677282301ec002821ea3ff057c76183f51f2a04f4009800323fd))))) (q (q (q (ReplayFast.packedGroup 6 0x179ca40526d84ee09e413d827f1ace35949368d7aa983096c6b354bda97a007ca5f808aa97b034ca5e94bf881e35e2a5ec03507d252ee2c48d78a973179c6b954b7882e023aa5ac0f700fd52ce1f98d74a9630b946b454af88e20f6aa56ce0d1ac552ae6da94a985be35a2a53c38b070e35bc6b694a5881251023f5c0970fd5528e04b80991ace35c423a91f2a943409c6bc549f846a08e46bc8d631986179c8138d72a93b15bc23890310d920f5c00a8180a93703f4144823907ea38a285cc441217152560d49494a93335742638d76a92f358408281ab0d8635aaa4ac4c71ab9429e6ae91fd214d524e0d384ed1abd524667a8d68a91f08ec6b1548d86de35aaa45d03107b552260e0948702aa00746ba83f307ee35cc6618d2b1af1521e6b4948582e2520e661943787ee35d267accf51ac145862f38d7a99eb069c0d681ab1abe35dc6b584c9183a33d4a1b8d6499eb131c67a8d671ade371c0b88cc31aea0fdc0ab809d00de4584a40cd7b22b61b0a8b0d4811d32001c8b0548188e2076c11c902ca8ff357c0d38d60a8fb4ebc047547b80423e0a9d7c1711ad147462b7838508e20f72100c1d704b608048399041a336415a2bcc57f0af13eb62038d3697472e8c6a283f51e6d2e8e1f683f11aa525be8e88ba3275e13a4271896e9cbb3eb45c94b399cba2bec1a48b389cbb0d1c1a28aee9bf713147ec4cfb9cba33ec0b18dfa9b7b058c0b4816b1b7922b60799040915722ac45651a7a726469a0a9c153250537b6a3d8ded087635caa3dc43f086a35c2a3ccc0f28aa304aa3bc605219551d601083e8a723025c9c8547383520502a38c061079921460758850a8ab016c302860728a951be0ab8310a8ab0e3ca2a546d8c060c44617546b817632eaa34cc1728cb02ec5ff5463888a3c62a30c6030612323aa24c05b2891517e7fc88dd00260f52a2eca8f146e07fc58f545b90ca039a9d4c3472751515e4d0931f13bd510602a808a9b330d146cc54058b8250127d9cf631f663d82a02c3bd280949c69388e6ea83b18fc8cf53db8136027c31e863f04e54e46141901ca71f17147b9534983e209aa99cc6050b863e72997d031103d4a762e0886b076a50126ccc09b013e366294bc56d07b94646396941ca2bb027c04e833506594546199832ca25b17048c85123806a00cc1604f518b82158a28fd285241e1d8c2f68f5088b34ce494243cf88ba11641cc8423079d144e289851f096143c609791d283170cd40c5824b272143461d6842f22b941de0c786fc9e6b170c1e18f34a0c314fc102919ca0770ef49859297282d1eae1a287ab27b53f5660c8fd519691e0e83b8782a0230fd41fd9457194d3f561fa8ca69fa3103c2694ed387c2134a75fc109027d32fe30286030b6a323a62ac46307b5313e307903a973726a456981f714450d869a4932f14f102ee25c80ba82ef17bc16140bba8b6047c05d817706c22e6c0a586071376181458b81f90c062c741b2878d0eb6490c58d4b9b8c0e052c546436186c217dc2fa85f90c86180c30382cb189e2b44266860f09fe189c3c58f6518aa3f441a4866f153617241948db522a22e6c5674c558c0e180c7ea8ad0989f516c08f80bb02ee05f41b085f5099a13fc30182b105960c2409b8c4f067e19a2627c63b0c860df25eec6050c0616ba1b0c36128b6047c05d8177026e05f4321863b0c06181c627814b061231545ee8ac9162a183c1588ed320c20b4a62ac6050c06315465f8c5118b532fe62a86050c06146c65f8c51881616d2627d45b023e02ec263817686c3516c08f80bb02ee18ec29685110c0a180c26383610b6a02eca2d815718b63064653803d01e60fdc1bdd12d00f90d86a2d811f017605dc0a5837b0c0605f4184863b0a5a14c40e1851100de055c1f594411d7e13ac38d867706c2316c60c803d01e601f21b0c6430c760df430285f70bea180c94e82931db902eea2d8157017612ec1b08c4f191e327c0b88f79188e32d468081a90d461ae46ea4c4fa8b602ec25d85f5183e103c20a9011190d0d8630285f50c0e313c62d8c5102e2015487884d28177516c30285f50c0602ec6278c5b02e2134c20785b4817702ec1b0945f28b6148c8688171191e322c20b8c1ea1a3517c291945b02ae17d426984d121a2394c60f8c27196a311c0768103271e04242199122a1a3103c2068cb4983f181430185b486c3516c0ab946321a231a462f8171187a042468086a10d521a5c3a3945d1ca60d8460f545d87d6105c275852318c94346a2d81570bea51741f59461191e05c46238d010d521d1c275852321a232d2a30d45d0c0a014c10781df0416409ca309464a8bb1814029820f03be082c321864128b95196a2d815707d61054a328171190e322c644852308c613ac95e94678e461d0aa32c5f509a5518e30285f5189e316c62581710416014c10781df09a651863218641081e51767298270817718ec288853128ba02ec62d9027189502ee081945b02ae51848638e530116317c60f803902e203b405d8c3ca8bb18ec298851128b61814301804928ba518472985b502ae323c613817101da02ec6235461a8b6055c1f5841709d6323c3a181710d3e3404623545d8c0a180c62d84170b69516ea2e945aa8bf18143038bd713fa07e4564545d82d2059c08f860328ba0c44627545da72a436c602545ba8b6) (ReplayFast.packedGroup 6 0x35e20a0c16100ee3594a3981410b91066e6b080771aca09ec07c819b1986105c06786a50e1f055c04746a58336330c20b80771aca1c3c6bb931b29da02540058d5f037606f46ae8d6b1b620b34352470f8e1e070c6ae470f837e357c0e28d6b00ee3594166870f0d4b1a946a4531b88de4c6c6b74d499ad601dc6b2819b1986409c6b182351a9153b60cd8cc3082e01dc6b28069034a43147ca94f129da3572a78c0cf28f953be0b8808ea9db358403b8d651b6247b40de930d1ad536c60d290428337066c6b581c1037a35846ae91ed1b6252f67ca813c9b6335e40cd8d6b038a35dca5581c11aba06f48f68d6101e636c4a5e8d6f2636357c04a80771aca01a40d294ed21894c6e239846b1af64c6c6b854ed80ee539613d8d64a97b066c6b581bd1abe02540e28d7703823574a5580771aca069423788149b630fac2088d6d008236c4014531b872634da0cdcf9b263635746b080f3038635dc03b8d65034a08e41b7819b03a2146c6ba419ba63635746b080f30376357c04a81c31aee01dc6b2828700d2069435a819b0e654c6e7cd80771aca08e403b8d65034a03d498d4ff59fea0202a55c1c123f940be7cd80771aca01a40d29015012a357c0dd81bd205d485e0f58256a1171104255502fa14e35aa2e4c2cd1ad507a612b83130309066e05f80c700ee35940d284ff214e06ec278414d81f235820a0c1a5038206f40f48d5c81b707040de8d61205e357203bc14100ee330ca58819a80ef3e6c06d81411ac203cc0e08d6b00ee038403d86790dde05341158db503ba359c6c78d62829b52c40a040db8282038406d80d5183a00fc0208d631ada0774116822b0c3e0bb40a691e6828301dc6ae908b1af6050466192171f3617246b04141a75e05046bc43d3a95235aa0a0c19b0596422c6bd8d5d019e0384a558d6f07a615b4116801f006a050404554ab81c252f4a40c5890459485e6ae8077034a03846618f9b1ac203cc6ba92171f2a19dc040807b07ee00fc6bc8d6f2556358a9d7cd5d1e571b646b045879ace358c135825b131107a68f69042833707a40df819a83d3038411580cf003e401ca5e8149099d01de06780e103d235742c380771e5608ac00f8f97a75e401a795c1e92901161e0f48d5d019e03840ab8f9b1986401c00f94b1045507a60f4858719863e6c03b41e9819e0384115801f03d2055c8038f9b198507a6070822b006a01dc0f494cb1af107a60708231243a35bc070822b003e033c03b808b1b6a359c04b81e9046206946bd8471050a33241f58d61082e35cc07d945e8b0f161c2b68d611af2160c2c48d7b1ade0f4c36cc1611ae90f4e23880cf1efe35b41658d610db235cc20b83d31ad603e4a7246d988e20e1407d83ed29ca0f5c6b58729037a07147ca91ed0f8e35da2c3c0cf01c208b4118801f006a0b2c803808b02ae05046bc423788e235ea0a0cd611efe532c20b8d751ada35bc6b994731f2e20ca03bc0e1198601dc91082311ac608dc6ae8d6905be050203bcd79198601940d280e10ada160c2c485871af635bc23880771aba07040dd8d6b1abe3584145809501e6458c3458d6d0db23cac1158db503a6359c15082429e57036c06a8c1d045208dc176814d23ce358a03bcd790b0635ec2c48d6f08e2330c03b8cc301c208ac0ee948e82833cac6b040779ade35ec2b681a505960504354872d07b60f7403b800f002640741458285295635aaa75d21d04594e960e093a4a117422c6bc54e98d521cb41ed54e79aea35840b08d5d0376066a7cdcd7502d635822e4c2cb1b6a359c142809701c208ac0ee8d6303d2007c11885c9034a033c7cd808b297a0fac6b7847128be03ec6b9841719913e6e6618f9b1af211c42c48d6e9e5735e466180f31ad6069407080651e560b2c7068db50462358c6b385890b0635bc6bd8471298e19d4a1b8ce69e5735e466180f31ad6038460e908b1af60a2ca728d6f0b1208b49168d671bf6025c6bb84731e5553960d2828b08e2538e46e8f2b012e53860078d6707ba15b4916502fa05e357aa6fcdb5012e359aa6ec2cb045503de07b868ca95752ac6b354db836a531aa6cc387084d4af6231873f20624af21e9c293020635840d48f79011635b400f8385045a15b41e98140a9af0e2c1eb54d58d9e1cb46c94223836a019c16690670e4e406c36480110445419e005800d20cd534e6bd80d108ce11c42398d731ade35dc1f185031f015346135825b04762632177cd5d05de35aa7f9cff300fd533e0ab815f28f705546ae50e784f2096c84890e720e54aee0d68d60a43b160c6bc502d9ae63dde2058d788cc7198c395c4ed1ae1198e6ba806702c21a22100c289020640b43958d6f08ee080490e856d1eee51ec6bc420180da1b1c36586d90cc63e540a09043059a000c08791ed1ad6431c0de91f31ac608046b3521da576431c6b1472ba05a0a242b784710e5648748e883dd1ae235b41c184410f6701543d9472b8e521cac7ca8fef208643be008821ea05b0fac20684131ade35b41c2847123a240b4394801121dd5336a6684171af1533608190c7046a358aa65c40f0b1247841f454c9835609f439954c7812e0a0c39354c59fe6088211bc2371ad20b946b251e7a15e479aa61c1b5290335a41728d5ca65f52cc07d806b08c20264036926d265e1c9c0d581ad034e35ac6bb8d5f013a)) (q (ReplayFast.packedGroup 6 0x13dc6bd92bf022e357c0d385e30b2200ac012807704a2039c0748fb91aca01a404a83d3020e00c486286b10fd607a46b345e38bc635bc12881171abe025408c83d3006615b41f48d791f46102c2078d751aee35cc6f68cc28bc713dc6bd85910056009403b825101ce03a47dc8d65022e357c04a83d30ade11c46b081a722ee4b422c8cfb91aca13dca4f8d7a89ef09446bc8119183a15e42f1425184a235ac7dc8d6500d2045c6af809507a600ac069845f029a13dc2c88d6f293e35ec827848709023a7c6b9459189ee3ee46b2814d0b22359c22f80d300d2045c6af809507a6120c23e84851aee35c46bd81b30d261ce43d094a70d9708e466144f7822e1b2c6b7848308fa13da365c6cb1ae63ee46b2814d0b22359c22f8069022e357c04a83d319ea35ec24384811d3f35dc6b881b32966430267ac1db08be045c6af83d3030215bc36787eb0e5a06cc74f8d77071611fc6b846cb829a16446b3845f01a609446b58fb91aca045c6af83d3005611dc82784791ade35ec6bb856f03661faa2c8c2511ad616446b482e119e9164622f8fb91aca01a408b8d5f012a0f4c86286910e4e1ac47f790310b2235ec365847d08ea35bc6b9856f1d3e0054a4f81809d3f117ca5983d68d97045c6af809507a6117c7dc8d6500d2431435885911af61c9c81880d304a235ac083801d006235c412b83131d3e35dc24184791ade35cc2b7838b213a0f5c66183eb291205140444591820e00c42438d77205e3a7a128c1171abe04640838031067e44ac2c886b10d96121c6bb8e9f062e0942365d12b0232307436585791af11b2e2f1912a8b2344ac98681171abe06c47dc8d6500d2025408c83d3006643142c88d770d96118c2638d6e8d97046489581171abe06c404a83d31f723594034930d218a00ac012807708be039c365833f006235cc0818cc30472178c2b6828104a1164660e846508de35bc2c8902d25594c36012802b00ee03a407080e708f635ca895c025005601dc6bd912b01d203840738d7308f24c32128c2511acd5236263930ca25735ec08b8d5f03620cfc7dc8d6500d2025408c83d3020e00c41288d67062e4afc89590c4a61b192c6bb52bf8232045c23984711aee3e8c6b7512b8d620612128c257257e09427dcd4b11f71165e2c785970c0140be18982569feb307430e86010afb15f46bc4fb9806208aa1e9d4e504ee00c411594e51f7235ec14583d29f73539413b803129d5164e2c685929d8f06e467a82e11ad53a668dc8cc30a3211940708d79080e35b4a0a92bb0ce21d2c2804ded80ca146423280e101912ed660e8dfb1aee35d46bd81e51ace0a1404b846701c200d400f8bb507d220fc2078d6d198601947ec84cb1aba47f40db8fe728292ed66bd80d307c22ed40458cc2976b0ffc5da4db188ce0a2c393489d847218a2419c7110e5a35b444e88331add2276291889d1aee11940d68500913b35e48b083eb0a460384244848500e6103c2c0913f198604146b6816b282a19dc33d86bb0e82227405094970d8652340e8489d81c212246b88ded08c2125a344cd6102c201a40d6827b0d11198e6b281d51ade060436786c90e5a11c4144856f02ae01a48e883dd07b635b400780550cc635dc0cd94b31ae5198e6b081ad0e4e03a40454457870a11c41f7856d07ae1cb433d8041050f3584122c0f302d601f210dd0b91ae1085e2b683da84030a1412241a5a45a35920cdcd751af23de4813810308f2036c6b7806d00ee35b41c283ef034a35c405080e71ad249b46b080f91ac653bc6ae81a9038211c46bd8295052235946b3826b046a066a0e0c8dd07a9069606d8d6f1ada0fbc9368d6101f2040c04c84691ad253bc6ae81a928bd066e12d898c81b7036c0108d791f0605269368d6101f20e4c6b88099071a35b46b984571bda11846ba852307f2125c44e873b292a1cca06dd3dd01b60506a5d8d6481b74f746b081411ae6036c6bc85811af60a242638d5d035203847fd86631abd036e0a08d7308ce036a0a0c4c70186036e6bd8d371af1030e6b08d5d0352533410040778186330c03b83eb033635cc0678d7528820fe46b640c380ee066c6b983ff1ae901de6ba80771aca066c6b980c308ca35dc0e28d6b038635741668d61037e47b4070852302c20dbc7dc40c3833635cc0708d61018635ac0e081bd038a35748f68d770db23b1c6ba40c3833635cc07080db0186358403b8d6500d2069414390c50d7605046ae81c31aee14741b794e703a1050603b8d65033635cc07082870445030e0cd8d7301c201dc6b280950186357c0dd81bd1aba088c6b540e181f6358206dc56d01c235bc06d8cc3297e35840708d6f00ee359407180cf07d246e40108d71011202640ab81491aba4c346b581bd038a13da06dc14100ee3594143821b042e35aca558ff501b505062b680e11ade038c0a08d499ada44fc6bc41419f36066c6b980771aca01a40d28041282a40bc33882190d3e1ccc04a800b1abe04ec0dd8d5c81c303840a046a587da44aa0a0c19b1ae605046ae8d61038635dc28e8d750a56539c1f9814912bd03860cd8d7308c605046ae81bb1abe02540d280771aca01a46b080fb038235ac14387272062038c07083eb07b63a642b685e31af505066ba8d61033635cc1f9846301f6148c0b081410b931aa43a08747092e13f4275419b8336) (q (ReplayFast.packedGroup 6 0x11ec7f4414381a240a2034c47b1af201dc1e98d751af235a412b842b198609ec0348d61029a11ec03b816b041a020433b86bb028610446b680410afa14846b5836701ce161404e81a71abd161623d807701ce528c08d90148a4305ac290457d829a0a5c6b5852183560dbc27bc52103a1050e0a6847b00ee12bc3f887ef0a22039c14b8d6b0356050a215cf83082e023c01094ef02ae34dc0cd84ce84af11ec03b82571aca08e4a668cc287a7359412bc2950b064a52106c3fd07ee35b46b78581227d06168838d6a83030e347d640dd8dae0a4c06e8d670b6e06046b792ab23c6358a06ec46d245a1c8c2b6858901ba35ba0c0c29307161c8c36b846d0b6e478c6b192972441050e1b781d0828311bc6b7840b2635046e012802d003600bc0508d711af211a46b7858108164aba06dcd61198605046b2811b1ad606041658d6106de330c06d80c5183a050c31091ed1abe42247ec86a10d4e1ab41bf818521ba0c4c12b8d66830335ac1b78cc301b6057c05f80c71c1a35e46b1858321223d7ca604143983a050a08dcd61198605046b280db183a046c0a1c4ed1ae211a46b785951bf608b208dc07701b647b46af811b062652a41b541418f1234341658d6b272a39aa08dc0c50f7204f206dc295052e35946868d6a804b036c6b781431abe009423784690e5635da012cd61004a16140a08d7709ee06046ae83d3020e06a42cb4025804a35940a08d770286357c0c08d5d07a6041c2768d710132053408d8d7b052e35ac0da90a4823705340a18d5f028235dc2768d71004a359406d8d6f030235741e9856f044610ac6b585b7051e359a012c0250286357c08d8ff4804b00940a681811aba0a4c6b581b5051a359c04b820c804b00cc00e8025005600c460e822b045a15f492e44f7804a00ac03b80e901c2039c23c8d72828300c427b8d650b0e0a4ca6e84f71aca161c14981811aba06dc0a18d5f07a6041c0a0901b012e359c193c3271de9050601881410ada08b22c3cd6b01b635bc08381811aba161c3e386a90e5a1a8c27b8d65036e019c1e9814d2036531ca70458789ee3594165818101b613fc0188d09045d16160a18d5f0062025c2c28d6689ef06046ae81b707a6041c0a68d6109ee35ec2c385978db23fe22c3c031012e359c2c3937e89ef05340c08d5d036e036c6b783d30ade527c27b45878286357c0c08d5d020e0c4c1938d6b059a1f1c38691668b0b064c12b44f7a2ee23341ee4143830205fc45280db09a5050606d8d6f030235740838025005601dc07480e101ce35cc23c84751aee1e746b840dd87160f7206dc1811aba094427b8d6507a6050406e856d01b6330c0c08d5d02860b346b585871af203742c2857b02860b2c019801d004a00ac0188077183a40dc1b54587851e359c0a682390fd513dea5d80dc81b703741f184f7030200cc00e80db0116034c7cc84d0828306046ae85871ad63cac0a0458781ba050c16581811aba00c41668d650b2a534c11541418282330c22f80dd004a00ac03b858701ce0a5ca694587a97e040c06d8d7308ca35da27bc181275d05060c084f723fa050227bc0dd1af2162411c8d64828302fc06280dd0ada06046ae83d3020e410c7ca94130281090e6b591f31acd0376019824307d240b40c08d5d04a20372198c5e7224a35ea06ec03303020cc466191fd01c23574083904301ba3e5423386771af650546b68fad1af10cc601982430d250376019824307d20fac0c08d5d07a6041c19890431ff23e5400080dc866306048fe4243830235741e9810708be120c23e84771aee35c46b981b7013203849d78ff8828706046ae83d3020e050c22f848308fa11dc6bb8d711ae606dc04c80e12035050e00e8143066235cc12191cb1985090e0a6803302860fa42b6818107a647f41218f9525de0502198c143030235741988d771aea161c27b8cc28b0f036c0b08d6089ef35d40c083d304861a9c7ca91fd1fde0ffc33b8587062e3592198c0e10066050c1f4856d030235741e98107183a06dc232901b012a419c6af8d650236165a0a1c18102863e5433b8331198613dc6b28f771ae647f42c3c14d282a35b441f8d7889ef0cc466181431f2a19dc3538fef07d60f4c18b433182861aa420684091ac235cc4198d74862f08e444e80050439050e0c08d5d028609460d48d60848706046ae810723fa04fa0a1c1811aba041c0a1420d87a6041c018901b03d30b2c1174181822e06046b784c709e106060f481811af60a546b282911ace076c1e9801d01a213dc6bc8069022e357c14b8d6b062e053408c833104a202540838031183a161c0c286b30d621b74862824308de09646bb820d0992447a27bc2391f2e330a0c0c1811aca35a408c803105ca3fd41174181a93e053412881e901ca045c6af8095006613dc6bb84730302330c2f18d6f0cc615b4349d4bf07d1198e2f18d6f029a03443ca8d63297e431a2f1c14d0ade1e546b185e7294235ca0c0c25100d2045c6af809507a61c9c81886911fde178c6b7856f259e06022f1c251022e357c04a83d303d2039408c8033183a16441f58f931af11646858868d0ada01046a444f7a57e08540a681e901ca0464019801d183a13dc66185e71af235cc81384171a56358c7c9866289ef094403481171abe02541e98727098e35bca1b949c84a3045ca3f41e99ac2) (ReplayFast.packedGroup 6 0x15b40d28d74800b046c0388d6504f6030c6618239029a01940128077202e3e7c00282cb059a40541ee8d5c844735ac10dc1b5037252620edc06f1eee35ba0c2c06f1ade076c2b68d7b030a35ac0378d6f023605340388d6504f6088c344420d804a01dc0ab815505ba35a20c2c06f1ade11dc03980c3198601c46b2823900ee47cc6b38d79081646e42b68587050235b480480410ce20c5c44e411b80de35bc0c28d730236086c6bd846d1ae2076e7bb91b8830b076c6bb80711aca09ec0a680c3198608e40c2820d1ad601bc6b7807308ce11846bd8d7101421b0a10dc07700de35bc039811b1af611b46b894d32045046e0ed8d7700e2359413d814d0186330c11c8185041a35ac0378d6f00e6046c36141db80e2359413d814d0186330c11c8185041a35ac0378d6f00e601dc232847308d635cc6bd8d71052e408a0c2c06f1ade131c6bb846508e603746b941398596009403b8157027251ea0a1c4750b0d05062b780dc80df030c661943700de35cc0388d6504f6030c6618239029a38a406ec0691af501be1e880711aca09ec0618cc30472053403b949b07a60fd42318d7b0cba15b406e8d67013e0a44073806f1aba050c3d68140828706d40a18d6a81bb01c46b280c3198608e413d8463029a0fd432e856d293635ec1e883d301ba06120a1c1b7224a35da0a0c065221903760388d6503b6025c23180c319860fd413d8239029a019488684630186330c1fa80711aca09ec11c80dd043a1b3c8048671113a001c8a340dd836a35740a682cb292101c603882951af652e403882931ad60a346b382951af609dc0a680c3198603741f581431ac635e46b4840b082235bc6ba8d6d08ae05020a1c09700ca00fc11d825b03ae01fc33886790dae1bbc8f19073055a0d0c2e7873281bb35e4038828d1ace0a546bd8c1d01ba35bc2c4914323720e546b885b70286373c9478de51ad1050e6b380c31986358c135823b05dd037606e821b00e20a346b382951af616dc06e80e50186330c1b382271ac616140a143678186330c11d8d63044f07748f440dd8186330c6b683f101ba01c41468d67044e373ca688d62844f030c6618d6d07e2010406e8071052a35ec238828d1ace025c1498d6b04ee089c11d8d63028235a2113c14d0186330ca61868c81bb01c414a8d7b08e20a34072814d0186330c2b6822706ce35c42c38d6d00820e141f880dd22d90d9e6bd8d670186330c2db80dd13de0fc46b691e91ac609ac177c25b133103760618cc30476358c8f48d6d08ae35d2038c071029a030c661806500ee0d9c6b990231ae202641778d6f01ba11a41c5823b00d2358c6b48d7b244241ec70682e504fe15b46b58d5d036a1992177c3671ae601c403b847701ce00bc6bc85890816450a06ec3671ae601c403b80dd1aee11e441780e71ace01a42f140dd8186330ca1b846901320d9c6b9814d0186330c6bc80691af609fc06e86610d1a15b401f92211ac503760618cc3004a01dc17781b9036e35ac6ae80dd02aa19c40ab80808857198c6b443679af20d9c2c1916086cf0d9c6b780770bce08b4215929486cf16241b3858900ee121494a4689a91a3572331cec7036e35722f1cd7b0b6e20122cbc4ab1ed612ba2c3c4112115161606194828afb0fd4a5a4521a99e358227bd45900fd121e01f8ff287bb055c0aa41e99fb208b20e7c055200d030e0618d788293022c8f0947481c309fc39340c3818635cc0e78d5d03d235ec0708d6f081e160469b91b9006a05246b894191aee35943448d7481c349b40618d7301c235840e78d5d1aea066e23181a902c20fcc0cd800f28bd07a606194b8833705841f984868187066c0348d7b039e105c081870f01160084a6580c2833749b40a680691af6105c0e78d5d1ac2040c387819b1aee11cc0d48d6f1f06007c02a88dd1ada47441c28d6507ba15b40f494e2839f073c6b98417020651f20e7cd61039e06b46bb84c71ade4cbca498d70839f009403b8c1d039e35bc6b4840f02e253bc0aa808d01a60b740108f92839f073c6b68055082a35a40b8808c839f0e141f68d6108c603846ba85231ad235840128171208e35ac1ea836f0e521aec0e744878352070222fc46307da43e21e9cd6f1aca09ec03580e108be179c6bd8481090e35c46bb8099071652cc1e9442b9af612046b884871aee52cc1c5809900d6038422f81e51ace09e41e9d2bb20090bbe0db81b905dd0d9e5da9480862f0ff46ba423381a248846b186790dde19c436b82331ad60d9c6ae82e5062d0d9e33886d7046635ac06892211ac619e4377869f036a343c18bcf5f1ace363c6b0423381a248846b180e900ee0b7c1198f5f03a6439c6b34287807e0a1a12bc23904f6053401280770cea1b24040831702ae47f4165815484430e346bc85e71f5a35ea106cd5d036a429a0a0c4711aea09fc0a683f70282359c04b820d1aca527c714420d9aea0fdc83d8dcf1ad60b946ae91fd036a517a0a0c27f029a0504916949f1ac906961fb83fd1ade35b423b913e8187030c6b24143807e09fc0a68e2900fe359433880710dae01dc13f91e31c52359c4178d6482830fdc71481a480d3095c6ba8d790b0235bc2b680690206330c23d81431aca08e413d8d61029a05ac10680812826213433886bb018a050480484f71aee08841b6836f059639ac6b5425780d2)))) (q (q (ReplayFast.packedGroup 6 0x37521eec16510790f4e15989728617195c329830a872b0ed4a124331a50649e40a8920c801711b40054327864e0cc44fb437995620d9e1d08ab2866348a4193839b13d50c9e6c49228862f195c94842ef8b9a4eb205fc4eb0e861d1439186b907aa031405f81cc852f11bc28d83d528ce13aa143c46b0a361402140c3fd0fbe41141224257833e015c0ce425184824e1a121c5090a5611dc26742378b7648dc18c42338bca441c19441a583f206941644227844e08ec11a8cf8844f33dc11c8e4a8447131c277422180a6023210fd18b0acd08763ad8fcd2512152a10dc61b0c6d083631386d30479076e29d85a70de5075e19e819c834b493c2a6418594fa12445364025804a364412d8d9c829b18f4322837882832e8c1fd8d4c82731714255411b8a6a225a070cce319f503762e1856881b7043c87e40cd8732108ca0b40c3848250a2060c5c52641006600c92e680ef03e4070407186760df2012c25f04ba3a1a00ac445236a0084961400d81f644f2005c38723ed0016061800b000a041413f80dc8017002c0618cc3047200346b2400b8016030c0028105004a35c46b080cd1ade00546ae8cc300ee359403886710d3e40247bb91b90ada43bc09e4025802a3574061846d08d60092038cd6100ee359400a8d5d0186330c0af8005020a036c00580cd1ade03a403d8071000635b47bd856d297a4bba03bc0db000a0344a5680151aba030c661815f01b6001407480d100ee385c33886790dae1bbc08d8d671b1e03046b5411b81b6002c0668d6f29763d7a006c00b0186330c006948e81b7002c16580db1aca00546ae80c319861e246b040db8596031400a8d5d000a03a40618cc3001a358c6b0815f258a385a066c0151aba030c238846f004b35ec06d8d76801b077400280d1045a35e49558583046e35ba005c00b001a359401294a90186330c3c0948e804b00546ae80c3198600940af8d60804b00546ae8251004903060eb90e6804b002c0068d65004a00546ae800501d2030c6618065202a000c01f901d1ac60b2c09c4025812e02546b383271abd003600a80c3198647f400a8d5d0186330c012836d001a19dc35d8d61035222b2006c00d000a03a40618cc300f6033400080c0804b003400580151aba009412880c0819b00541288d5c818300546ae80c3102a330a012c0151aba001407480c31986025c04a80c11ace357c2928ff6801b030c365400b8016030c661800d047608e40668d6303ba3592006c00501d2030c6618065002a35746b581b5001a1c9c36486a3004a3594166811b00224a8a012c00b0186330c012803f1ac604e60ee800500e703441154025801600546ae8d6b036a030c6618065000a03a4006802500ee148480a40718186330c0208072801b002c6b580151aba00140688097000200346b380711ac6077c06680730ce2402408d8e0d1ac9046e166821c819b001406880c3198608e41158d6480e7001407480c31986009403b852100f501c600580151aba35ac0618cc3047601c46b282cd0fcd01c6a6f800b9ad601c400582cb002a35740618cc31ac20dbc8364071802a35740da800501d2030c66180650e661ad400a8d5d036a030c6618d6106de22b2037c1dd23cd00566ba806f1aca09ec0618cc304720014074807107fe35cc6bc80151ac2069435d816b0ada504a038c0c3198601bc6b282570d72005600a8d6f098e35dc6ba80c3198600140748d6102d606b428d81d11ad20db41b78d6b05c222e200ac06f1aca09ec0618cc3047201c43388723201216140398141043e00541ec40738186041400240718186330c0378d6504720014074802500ee01c40aa8157290e0202038c0c3198601bc6b28239000a03a406680cb004a30743108d7507ee0a1c03f80811ac6010410681e323ce35b2037c02500ee01bca58815480df00140688c1d029601bc6b784cb254d01be0a58157000a03a406880c3198601bc3388e17295901be0a58157000a03a406880c319861c8c6b494851c1a358c11d8e17046615b41ed8471243a35ea002c14d00de35bc09c8005090610ac6bb4005800a35cc0378d6f00e6030c66180711aca08e40a68077030a35ac8f98d67023615b414090090ce235d47cd910e823706146b58139000a35cc08d8d5d036e0cc46bb411b800a35cc08d806f1ade01c46b2814d0186330c2638d751aee3e6c1ff85191d32095c6b8873f092e08849034185827201bc10d8d6e827304e46b3809f000a35cc0378d6f00e601dc0c280e7052245820c2c06f1ade00146b9848522c104e60028d73023601bc6b780711aca09ec0618cc30472053403280970fd61c9c2b6867500d235b41c68139255a458209cc0c3198601c46b283eb04ad01a602083fb29690016034806f1ade11dc03980c3198601c46b28239029a01dc002822323e6359c113856d1ef635b402081850e6e19d4364807b027242da0c2c1db00de35bc23b82270ada0fa41c181851ae235ec03b8073000a088c8f98d670b6e046c85e8426844f06146b88d7b00de35bc23b807700e6076c002822323e6359c2db80711aca046c0618cc304720a043638735095610cc2144005830a35c404c806f1ade11dc08d807300e2359413d80c3198608e40a68077044e1fac0028242844f01c46b2827b029a06146b880990186330c08d806f1ade11dc11c85911af2) (ReplayFast.packedGroup 6 0x1be029947700da01ba08acd7900a651dc036811500df021c08882ed05e2032c03741158b260dbc13e81ab01f235e42048f7900a651dc0ee806d1c6638b4231806b1c320a348b890ff24420b9c16d853b01960454037428d80a603441469007010e383c0ab8d53012e3ff26bccdcf107a1a3a2c9c59302e6397a2c9c4091cda3de4738846300a651dc0ee806d1a3e401c86d82cb019603440748d8b2442024c6bb8107057604440898e051c7a164c0d78e7704fe406a6bbd273041d35c66b88d729aeb37846f98def1bd609f40cd4d7380a6432a6b8c76f081249926b7c17105ca347a6b6d2dd0a762d5a6b5c6270f1a1dc412d85ba9ad318349024d6780b2083a6b2c80127f60592376c36f0dd91b6e0b186da906701fc419803d0009358e2c9938a9ac3169c3b74481890210c20a4c40f2996162401a814901a208b2426c3f5109912be06780e3095d357e21a85b89abb3d8c7b391569aa738e42918e3297472e8c7c34d4d89ba136452f407380e6022a4ead20913a9352e4c984f9132135266e184bb1c49350e78788571d6934fe4c984fb131d34ae12e80049a4f3b9412e8db682cb00f4079816500f5343e04b82790e4d34364de89c309b226ea420c8412166207a684d0d31e6533ee0f8905499f307e41e94cf585764322676ceff0ec5135e26b8ced239e2b2226bc919123e135c48e4ced89ca136c5594ce38c1e416a66dc4bf285e464c1c693dc99af1304a178129071a12fa66ac1eb04d5333673f89da8a73169c96e44a18a721282661c50b02a530760b08cd695cb2b942b14bb58bfe40825d1d3dd1aad2d5e08a87ac95cb462c103856a95c34fe49ab4add81ae4e4c56e46ed835603e415686ed03a12b76310900d234d2b5e075923a959f040ca5b4ac5867e410255cc34106352ab677785e71de52a7e0fc936095270acc9b04a29969213645a549af8bfe0aec9ab49738242377a492c4ff026e19a246ec1471aad233629d85b2840709e410148b98bfa17e490b413186923efa094c129026200da3cec1a70f3919467a8865087bb069c1ee428180820a020cdc0fb033522b60b09472914b06a484448978c0e4a82422c09728651fbe01887ee90870ceca04484188d24c1a10dc30304351a9623186a4907f03ac866483d82da349a419c03b283d20be240909a803700bc00d48159dba16d2402c10921bd1fbe00e8f8e8fd718fc9f847e782d63b12011c15d27c9006e00d80228a870ae42a147c799b633b23dcc405222d1eb602e8fc28f3b03b40e6477b845e08b4165827720391bce23a908a837b06f48f94291852245fa0a0c14117460fdc1f983ef1a8505060a086f307fa0fe46a546f39e5a0ffc69f414182823cba36ec13302563502365c5c1093e0ed422a46a7852608c2328c5670ac609a4a16436b8b0e3f6a0e3c1c70db90c5e35981ec851f151c2d741c7851e2b5c0e386f315720c5c3288ace862f071c1478ad709b2136c36541c786d60c5c572877b051e2b5c4218845038e3f143c687050d4e2a7c277917309e210bc0bf9051152613e45678607077e4e4c98b46a7862e1a9c572436b862e2b941b586a7838e46221b5ca9f135e0dac310831715ca1dec19d8843108a1a9c31e863b038e0a8451480b923a649d4277917304ea07ac21792c925c51a9e18b8ae10ef60cec2ed85d1054228a42e286470c0a16bc660436b862e2b9457085f115250c5e3bd828f15ae0c5c353836b159d1a9e1478ad71572124c72889250ef60cec25f8399077a2b744d793d50d4e3f8a3bdcac5051e13ec56b473183be4dfa379c28f15ae138c27286cb8de62b922ebc5d10bc9071e27f860b038d07ee1dc84c2838f0a3c56b81c715ba13ec27c8ac5269a2b3a0e3c28f15ae21044d7836b159e1b2c55c8493096217542eb84fb158a3eec1df8925011a139403c84bf038e0e6439841c7897e354c1cc8f81089e49842a88d0501d233540fd81c70ccd1bce72889248d970a3c56b86518e024e121b5c28f09f22b5a18bc70125f90a3e4d7868915ca194c379877b15c20c043ce84790f5a0a9c55682a10d9628a40e2831706d60344147927509550c5e37984ff0f5a2a4c309868915ca194c4d7877b15c20c0455c879d0c2e18c42d282a7155a1b2c19f86510f461d6c1508a2906762b7423c86031086211418b90b50b8a02b4562819f073a414c9a485508f5b1a2457289af1f8e0a9c556479d8d122344572477b8d122b943bd848911a11dee37984ff28411cde2e884b08e5718442e882f32131112e22593c48e43195c19d83808e1f1714a1c470d823e4a92344c6f309fe1a1419f8689155a195c36589ae8de714b432b86dd8d122ab236cc4890a551b4e0c682748d970a841be833914511ace2e291848d4f171451446938a6a1282344c2a7135d05060a08f3e8ccb169497b4663849e0e64970878d0b3a1e2a330c5cd0ba22fea22dc5c1085e0ebc22d465d8d8e19fc80141898a1e0622279c5cd09e64a122f2c77b0bd1178e269811111c1173e0fc93031c1507a617b82f9052607a22c8ce4f1c12057c68d4587898212fc02f83c900660e441c684cd09a6070c0b78155199a3a722c2c4fb14cd15be1a48a488a9b011c1d18721014d05de0ff875b1f9a05dc2a54525a0b2493c942452189ce3f12265ce7f138d115e5ab84f916bd10ae23191fe885306a40e6442782ce)) (q (ReplayFast.packedGroup 6 0x5cc039413ba8d630da039c643034501be26083cb078e170496e406d80da014c0ee947700de022c03980cb01a2488409f81490b1e04ec1c693e6833713f45d0413f83ba014c037807327fe014c03781dd00e6052c11041158b8609c2007d45f001e0702072c0930132360a037c115027e03940b9820d026e01bc0ee819b1b9e4f842a04217866a0ca209fc13f05e20774213938b245a373c029822d01a2401c107815704ee035c16593e1041a04dc03781f1042a01d4036820904b2170c9ff9095081a086c7038ae5176a3e1c08384ed05063d5c73b8f290a460dbc10b42838bce39c47a48f211dca03e423682e6827f109c6e7820d026e1884269858d084e373c02981dd045a0344803820f0412170c916815701ae0b2c9f0820d00de01b484a840d15ca041c09f86a31ea6119c141458d884e077411680d12716163484a8f5a8b1b0774213922d00a608b40689007041e08242e1833d04e2055c106813700de16346ab90270ca116369c593e1245a3d547938df51dd23d1423180fd036a042404b877a85e307742138dcf00a608b4068900727c2083409b806f05fe0bc42a043db870a0f6a106c06f03ba039408a820d02760774029806d1b9e08b40a2820f01ae462c703420d822a039403781dd084e373c9f0820d02e61502106c11501ca109c6e7821b03ba4e2c9f0806f03e2085403a854105fe130c71d820d1c0a0dbc70f420d9c4a370c1068b85097638e2106c58d041a172c5cb458d8b962782106c60d041915069fe8e06884f04540cd43db80d611c4819428d9aae381a094c1290985045614681151b9e0bc60a493fe851b04546e7814b01c9085e07c81ab0dda074411e86bd0da21b541bf8fcd0f2e459c82a836521c904560298114833701bc0ee813b80a6083c29d8e06822b077480540e580a6401c068922100de077407285830b1a381a072c1150292039208acd1f00a6401c068922103ba358410740e580a6401c068922100de07742c78e0680df105403740c793360a8c4f1406f9ef2031c0378e331ef235bc785406f80a60774107813b052a38340ee938b0b1a014ca3b806d00de027c9a8406f83ba04ec9c5856d01ca0fac204806f018e0454231819b0136085c6e18e2f1c1e35fca6b80fd0086097483c8724842f014c0659007052a052c706419b82760a5470681dd00a651dc0369273271616349a2413b80a651dc0ee806d0276085c11680d7041e156c9a8413b83ba373c2048053041e156c66440e583ba014c854819b04560394107838f0275066e1c781dd00a6085c11680e5041e04ee1da8430822b38b46b78f04818f01bc2048f7907d6077406381151b6a08ac68f87811b9e0a540ab8e6d0ada019c146846303360f6c81882f11bb204ec6f042f1a89e398a146cdef1e423d5ca27847129d1045603784091ef20fac029947703ba01b416581151bde3d4c7a0815d1d7e083c35483ab0ac20ed4396881f1e9202844d78d630ede38ac1164115859610241f581dd00a601b408a922d045a4f849c580d701a203948038157041e0eac1da92730862041c1468f471dbe3c6c23380fd05cf06d49c8428d827e118c03386a90d461cb440f8ee102763c72141c0671dce3c9409dc0fd29b504561f5856d022a04ec0cdc6a90e5a315209dc2cb018e01bc6e48e750212057409f4115818e102473640c780de10241f581a9022a066c16580c7245a15b409d87910d521a8c39686b90506109c7a142838ada315209dcdf31bd6118ca7488ac818f36bc1f58f79081204540cd813b2442187c2b682cb01f606a409b806f00a601b46b985610506401c0ab817920f635d408487910d521cb40638c551dbe3c6c79e846127210a0e12c80ff010a09c431f83390c620c446d391691bb9085e30f806f0812014c3b78d710b321d3c2e2854122a904ee1f58f79081204540cd82cb01f606a409b806f00a601b40688277052a0a4c8038d7502ae031c09d81091e9a3d0c7738f2508d24e420cdc0fb0352019c0ee8db504561e046e78277052a15b409d8f431dce3c947ad8463012e522c6d8413b81f606a4033852303363b7c78d8f47012e0dbc2338fff199504560d4806f08123de40ee8def1e82056408481151b6a08ac7728277052a025c07c8ff908e23d5a08acf7907d610247a0806f1bde3404354872d103e3d2409b805300da0b2c06390db1b6e45a412c8d1d1a4d031e0ee8cf1057651dc10781790ab60b9c300406f9ef2164c6bc806f018e00ac0198217027604540b98f0a822b0aec0ee8053200e034408a9220842f014ca3b81dd00da055c0b090071e1a03448b8877524420b9c2e18d6c8277031c083859300de06a46bc82cb08120fac09d86a30d72085c6ea8f42842f041c0d482cb02761aa439680fb022607742318217245a39043bd40c780da077442f806f1af20b2c2c984091ef20fac029828d200e055c6bb809d01ae48842b680c71e823d242348d52818f031c048809d00a6401c0ab90ff00de35e41658593081203ec1788f04818f035c910856d01aa026c04f809d00a6401c0ab806f1af20b2c2c984091ef20fac0638d531e820a0c12c8dae9aa70f6c3948f95115a403c7244283817a3b7c6d98f3d1c8e0a0c21c8f1b21d202aa178c1a908c6066c80e810f1c910a3602981dd00da032c6bb4115a46a083a037cd79022a01bc70f907b1c31) (q (ReplayFast.packedGroup 6 0x29e21f2c03307ca2382344cb390d113d0e3908fbb06193d0609781d69e7f2c6c5468a35287a2baa4dcc9bb09fa26e279ec4f9140d35762e68d5c9e5f4fd44d44e319c6227f427d89f29e5b2b0c27e8acc9e57063c5dd44d58a061352794c65723752c5658a84d909ce24c2793ca8f09b22a32790d0bf22313c761f193f90a764eec2cf4e119c22058c6964b278c1e18345934b159266138458a4e33975a38cc5e24f1b9e3242e420f4f07970a13844aa4eff9642136458c4ef99f763bde30e83e30bc61302779cfb127913b86770892a961b2c3458784fd16293ba659184f916352c3627d84f9161913560c4917309a93b9619b8d6325e93b864ab8907018624ea2cfc61d0b3d3b7e19e85c30cda09d405987d08cd3188c3344edda6e22b848cb4ec78b8a3fc2762c53b0c3a50ac25f83b106513b063aa8de29d7f14ec7244e9f8c16193a36cc4ff0db13a661208fb292e313a426e89709d0f2a9c27d8aa29ce30ec46b74e6d867a46da731c3af1ea139366bd928e9c9704ac099821e9c570ec47154e49877a3d426dbc4f913d116f6120943d253216f25ecc6571ee12f1e8a98f191b6d2efe5df8bc709fa2f62570c4ff20f928262e18ae09403282427c8a0086eb0dcc1ba4e2b8a760f0c7154e478c42500a720cd6d1d390bde2ff82f685f30884a03856a85ef17ec17c8e4105ed2e8e29e8ba29c830b9c9f04bbf89f213ec5df4e3d86763f22719c4fd17ad05ee0bc817b025a022a718c4f909fa27d2717c6070c0138b6a1580369c57181c6bf4e29867a09ca712c6dd0981385e1368d6704e1383e27084dd12313836a1583c9097d37ee0e280e69bf312742984ded82a24ffa6dbc50324f1347e303854309860ee41d9c3b307521fbc01b4bbd877e04ac01b4bad89f613e45de4689a38a2e42334c6890cd23fb418d4ba79b9e36da344c3650f2619ac3c687710eb637b418d86690d122e9c2598bad173e02e483b4bad8c16173490792430bd222340268ec0973f2eb427d8b9e974f2e6468f8bad09f22e9a344c3330cae219c3448e7f13dd37d61868f0c9bdf17349c14ded8cd20d94583878b1eca1e4c335860b176217348e293cf0bd20cfc28a8de91755373e19f8de88cd319a46e7831b031e0cdc30783650f1a1dc46f68def067e1d841968423047e45e45b94def86ca1e2c7b291c516e537b63c58f65278239ba6ecc11f1f6a071a334cdcf06362dbc1a38ab7056237645d2918909fe3f3c334927102c23eec4b04deb9f9a379699984c09bb313e43168baa9b9f0c6c8c484ff0cde17345844da58a061342530cfb5154126be18687208bab0cf48a644cb89c226ba18dc4cb17662c2c55d8b4706361bc46d2431b86923d943818fbf09fe376418d44cb8baa132c5308dcf06920d946f28684967b13ec5824a6186762c1c55b83491fba1c3482f44cb89962d0a436cb4109f62cf22eacaf514c20d943c687050baa21b418d817f0d0a13fc278486d86ca1e343828a89269e417c82b8a31023e05fc0eb45d586ca1e2c37d8f6515ea21b45738a9916621e7c9a593a10d0a3ccc83185d5264d37a632b80709bcb1e3427f870520a237660bf84f08ef31de49d04dcf951250ec4db4dc38a06201a06fc5cd01bd2c0e58184e1125936de456868495eb4ea457a93a906922cc269cce1d1a72057c7304db383d609522a7c5370e0e1c243ab86e50ed6153c710843b0b7d36c63038f709b4b4c044f846638a6a18343314cf78eb21d4c9d64b6d96d212445b6445388a612fa38bc71719ee39340b18df899ef1c5c67b4da385664df26d0cda51b4610e421a8da09b473bdc21f8da29b4b3694783843b1df1363e6c789a29b5f4cdc3b04d9d9f6a364608f91d2973b13ec5ce4d8f83fe26326c5c1eb1769362655a84fb15612ed619e8bb494c32d0c5d98b6f160e298455b42f18b6a32ea00cc01905e104a600c8128865300641944cd78032335a3d6c0190f592b7600c8adc95c3006457046dd80321b720dec0190379087e00c821e9a8300646a0433180320cc26c1c01923cd217e00c885e831700640c54d7f803249726bdc019231535e600c945a9aef006481b48bb803222ea6bac01927ed33c600c8cf09ae700649f34d71803242d26b7c019268535b600c93928933006424c4d6380324dea6b0c01926a5357e00c912c9aa700649114d478032351a693c01924e5348e00c91f28d87006436140e78032039a24ec019093900de00c80369a3f490c68ec1f10cd933961d0895a99c71acc3eb488191021d8a665cec10bd1331611f927494c30d0430782b320b63f7408f817f0546075c53044cb89962a6262ac5c524252ed62e280b904e527ae15389ea97370cdc8d54b5785462632572d2390c49278e158811f20b526be0908de8915b13fc4034797846a30223c8c2191989089e113816b02c21c5c11a8ce48ef70cdc92a4775a01219c444e476f88c60f523a7c5c328711bb628192808da3096c7b046bd89fe449a354c2b119c519b619e80b90b8a09d2328c33d0b86456200cc0190a0645aa31ac1ad0399164e30b86348b1f14d49df458d8b9617a2167c66d059d150611d8d22884f017c71843cb8b564edc2d586310bf6159a1b0cd5f0bd10ca6302936f206d0bc63038b5685cf14fc0ee856485071364510420d8346191422e41c186c22e6a0a4c14b02f104fe0b981a280e7) (ReplayFast.packedGroup 6 0x3a6a1c4c15d03e6100c1c484c1230612fc49683b109c63e34499438982ba07cc49a84c1097e0e2448941f388061384274815d03e62c54581851f0bb22c6430e911109a917661b2878d0ee249dc21191528a3f057458b8a8d1cfe26ea0f9c40302ba13a427381f30a3e460c2608a89023e417c3168ae68a3f460c58241f38806057427484e703e6130408f84bf0732147c548905f0c5a2bba28fc60b241d0e2608f83990a3d07ce58f8b051dee12fc40c8b2082bb183c447815d0712100c0f9868906ca1e34382862d1dc1057634483890bb2100c4a6860f0c4e1e2c37d878d1f9a1f5c270815c8f0f07b45a845d9880613841c486890c1e293c313878d1f9a3eb4552438987121a2430785d90c4e1e347e684c1023e3ed415189008bb3183c4a989168713183c4478389080613a430784c12306047c313878d1f9a29821c4c60f0712189c3c58f650f1a3f343ad840309d212fc2608399023e4a147da8ab71dee455c2ec8ada8713183c313878d1f9a1d6c25f84c10732047c9428fb5155107ce4a784d912a1043630786270f1a3f347da8c4f0f161bec15888c1002f0124313878d0ee214dc8be920f03e61e1c0868389002e44124dac91d09b2247a4a9cde50c4d05760ae8a9a929b183c313878b0df60ad41a082d302c2418a0aecfb502ba4682344c60f0d12223e313878b1eca4c62344c689111e32e449d488f8d12100c447894f09b218b44a8488f8d12183c31387930cd6223c81d894d0b9a497c8c1894a911f12fc99d89528d13183c20184e1111e26d43448aa5166a416c313834902ba390a344c88f080613a430786890c4e183c3c58f6523062bd48e24689911e183c313933d0f163d9434449b585623eca447c40309c2183c44789b5154a3d8c31387930eca407c5c18deb24d23c1a4dac88f080613a430789b50c4e1e4c3b2801b230649a47628b70936b0cf430789b4911f100c27089db080613a419e860f13ae460c44749b58cd2223e313933d111e12fa429c18f2299100e429840315fa0a9c4e0440390a6100c4ab88fd0c1e18943c586fb0f1a3f340e383471545261e96d898715464d547bb498793321b444e9492b8546291a201c853038e100c30786250f1a3f34429917b1d820a9c501440390a6278430786250f261cbc3c68fcd1256071c8bd8fb5170e047c26191a907320edc5be840316e524ae4f0860f0c4a1e347e68b91038e23160fc92da90a72314429892b054e23aa429c853118a26d415382a3130d26d64da82a1145d214e429862b0f163d941538f8926e24f048494955937a13e44dd4853918a26d44aa8afb0c561e2c7b287930cd61e347e6885510a62a1c3058f890b9a4dc413e81b90bd20aa4232869106fe0d4482c90550996047c0f88b8f15ed25564da8a870a6e07e468148c59aba2a5c30786250f1a3f3447788c5120e4d5448b48c5952e183c31287930eca23bc9348955118a19ac311830f0b9a17a42448f0d0b4e252c572894d0cda157c9854aa3a5b608d49d04a979aba2a8c30786250f163d947c49371069213fc8c48a9695473a64551860f0c4a1e347e6917b1f1218b49654e9995463a6478e82a71f7326a427c89a69e3b3a64551860f0c4a1e347e68fb9154927764ee84f913b53a66551860f0c4a1e343828fcd1e3a3fa40f682a71d313fa66ce82a71c613c76551860f0c4a1e347e68f1d1f72293c7d6d35513b53c7630786250f1a3f348bd8fb5170213ec08f91d316ed37ae2d38f1c954735745514aab891e3622551c623061e231430786250f1a3f345518ec115560a8450d4aab8c1e18943c9876524d22aac1b48aa100f23fd26f2cdeb0f192e3e8d28623061e0cf42e184c3280e342c6da826c880701e42478402954737944d049d98b663c32462cd5d0c1e18943c9876513b2277c9348b8f1f5a188c1878ef71189276630786250f1a1d6c9428399248607c429b87711f9a3fa445e89d903f22a8c27e84bf1549276630786250f1a1d6c9428399097e27627ffcb4909222d427fcd2b31fef4a340d14fad9f5a2e0a7fac4c1251a34ca74cce991fea45ec4c88ccf13953fd64c28ccf133d3fce8d4919d1fdb04cc0958d7a9d3323b474c88e6911f223c3c58f650f1a1dc477c83a907722e3c6b191dc93b3276c27e89d89fd33fa44ef8a5326aa2aa27f4d2431fbb4c7ca2b81f714353e360c491530a0643d47c64fcf89f25172444c8890bd13f265e084fb17b53f0e2498a689f83293c5c2825116693ee627c8aa722f625427d9c2b5152d3ec627c8b789f5b183c312878d1f9a254c8bd8aa89f472e0c52792df15493e7e93b84370b190fc61f88d348c9b2a3458b934f14691166326853708b23e6e0f88f99873222f27cbccc51ad13b964328ee4974714ec5d14f8f86724862731c3eb2021232e07d88ca885703cc2154d5f9cc6357a2cfc5a70b3d1fbe01987ee9cc714f473140e5812a039245dc065202922a643288ba86d718641b541b3836622a2143c1ad050d3e1e07c94c8801b06b400648cb88c6232a6a6cd4d272d062e8ae818a9f072ca49a78a3a917b2ed445e94169eef0d045234f67a48e071a6a6d39d1a9a138c5374f639ec6138426e894a9ec7253c2748b6a9eab17042b244d5a2a63c6426a40df86ca037c3c94967873e0e744b34f498a6e483c25a85f29e8f056c71c4f45962e13e458f4b399f82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6dc3e346cd9b7635646f98ee71d9e010c11c86cc818f296406340d981aa027c06580d701b24a548038cb099cb35ec3004ccf89321172658c09b19612eb60288bac9973027c04d826a9963009468b87e497df00b4017854497c712444794a59854e29625efccf724850ebe1d78694874f0e9c7c045858b0a29ba5ebcb5b17a32f245ae4a598542296258dcb1b09fa2c4a5e4d427260a49a25d6d43f200d25a615189888feb25a43fa457d807e15f25c7cd2b1b9516362c68bd11b712e0629a857296f33f045c34a73854629049288a7296e317a41a1c48906852d467d88b76965b13e45ac4b1989fa2d4258ac10f03652c26584816b02c233a2584ccfd02c637f2581c5cd130525764ae8ce512c12bf6208853094cf299c2964afb9e2a2bec78983f31e212bee1f783f91e2d2be67868e5f02c2386254dcaf509f2173454d4af58b9a2f8a578d2cb068a0d1c575495b9eba256a572c98110ee25fa55cce111de122c69ee88b09547371c87b832a953717445f74a9782d6397a2ebc6110bad2a1e25f838d1c1928be3308f0e87d34f741f48a2f09a1299e23c84aa94c337cc7a38d5894a32f7c53b84df122128be07190f4945305e4959425384a607ba4adcba109222eba3fac95b0922257a3f1c7e30fe925a6249848f12d10fd61fa8d1a8b2719542c94a219d62058c70447f59e021fd469943f59d560fd4757415f9cea35640af8e388a83150411a82391a2915062a08e7c93c703b47fe49e181ea09ec15686eb0cea1b24a0849879a52356c2db8d5092eb3c2c69a83fb1df917962e685e48fc71f8c69883f31a5d1f8e1fb87e292af0ef4253494d9eb6179c7a94937a38624ae2608619097e101c2f147878c42052c6d246d19af63902326c3c3231918ce9828626880712fc8a98503217214aa1a1c75b0ee24a14319888c83e7093c1c784f482bb47946a08d7e824f38949a040498cda49d498580c103be45cc42f4017802e012457e8127054628ea093c04902ba07cc2018fbb002e2c6c1a1833d0172049c8e9819f1612047c0c784dd1ecd100e1a18049002e071c1b28f830f1a0cf405c91d31f9a067c08f9059031e2bc21a1c049002e057458984fd1f762c6a0f9c017009205747dd8ee8809301241b287930f1619ac7b285cd0f0e4dc2093c49f235901262018049002e057431181271f764bcc0f991111dfe3e5c15181fd946a13e451b41278806012400b815d0c561e347e686d1024e07b40fe834309f219321a1ca8d20aa2baa0fec0170092100c368815d024e07b4315878d0e0a3f340ab81fd09f22a3c51b81f5137907f651a8af7151a2bac79f81fd05664164120831902160d0a093c33d01724a7422d866d040e081409380368da3057409791a88c9b2a3c82a8aec8807005c0ae86d108063eec7a28f270c9a3f3c9a544038da2005c0ae8fbb1e8a193429b8fcf1a050d0e092834308051b46024801702ba188c3688fbb1e8a3c9c73f8d0c8da33eec315878d0ee21d6c7a285371a063e6c94241f395f2136457b4049802e05747dd8b0c802f24dc0f98017038e1b442a380490562183c82d811f25f624aa368c017038e0ac430786270f1a3f340f98a5726ca2782024c60f0c4e1e347e692db0e0a1b44024451f9f9213f428f4937926e07cc00b81c7129a0ac4307905b12a3047c97d494d8c1e189c3c68fcd0e0a1e2c37d8986926f005c5c8801703e6295c9a781c69267027c101c09b04e1012630786270f161bec3c687051f9a313c158905b00920d047b08aa3040507ce00b860f0c4e1e347e681f31b3a071a0f9c01703e6183c313878d1f9a376438281d702fe2ae4499818f169d24ce0ae801703e6183c313878d1f9a37640eb8fbb0c1e189c3c6870502fe2ae427e818f16a923060c783968a3f13e45e441f3802e183c0f9801702ba3eec5c384fd16f907ce0f991d2802f3a1400b4273813e026c13944599ca6346a1c4c1f1189d043656584f915a5005e49b815d1f76005c30786270f1a3f3408684f9154e147c528410d8c1e189c3c68fcd149e147c5524017926e188c499893702ba3eec086860f02ae189c3c68771002e25346588458802f2a94158860f0c4e1e2c37d88c10f1a3f345528b831702416c96d80170711253e29b920f1f36490a4a6c4f9171500568a98503002a14aa086c10d126f183c313878b1eca1e4c33585cd279e1e1e36c85e8821b04344a6860f02ba07b47dd89370c4e1e3438289510f0e13f44a78a688f0f29bc667878692a3183c313878d0e0a136427d8a67129f333c514410d82ba055c4a68fbb021a188c499410d8c1e189c3c68fcd129e3bcc0868fb509722f5a4a7cef3021a2eb24a6cd5d126f05747dd8931926213e427e8b789267170c19e860520e924c69f48b80925f288427c8a22911f13ec5a448198b664fe23ecca9b09f22a723eac5cd24bd1a562e087fb28491a261a48f888a3f4d544ee4403a2421a521c4c60f0c4a1e343b88fcd08b213e47d1424fa79613c20aec40302ba0e2449b84e909c22c2458d84bf1dee460c1cc8b2d049e2ca21c4c15d0a3e100c1c4897509b2183c4ab86270f163d943ea87d9068e455c737847320c603e413f85d9835a400228fc40309ce13840ae8389170e2f6c4a6862d16a90e260ae860f098207ce4f181c682bb100c0ae81f3071224c426e892d162a13f449784d58a06) (ReplayFast.packedGroup 6 0x4bfa24ed19524c10d6e69f934f1e5d0d6650384fb13ed0bde1508a2485b746441ea42d995824d5458842839a7a04120edc1c103ee07e41414105974e38c400a8ba71c6639fc77940dd894a02140824015802a076c05982d90a763cd406e83b119720b6a16cc1db0a7602cc06e85c30a720054302833d04ea016c16c826c816700540ed80b305c7219471584be84ab0a9c4b441db85c6076c19e8255076e467c44941db85c6460c059c0b303b60be417b425583b6095217cc2a11c610bde71882a727d507a60a881e885c7005417187ef10ca036425f42e38c46076c05986591cda07b41718a730c561e4c54d84fd173219ac5bc8b5085c7188c6a682a31719076e5e380148167005405982e30a7634340ed861f247e0eac3028d6d0c010ba619d82ff07010b8e0599183002a0b8c1ad83590166095491f849d08590b8e6f482558a3e38c42b88bbe82eb15a420a8564828b0ec472380d987860ec436840b3802a18140ba833b01b2170c1368275013e02cc44983b11ade35b429f928e81b3036400a862304aa05143e584bf09820f0c1d8812b0da105160a282e284ab0bfc0978e3d009e05f20bac0d9002a188c12a85c3067209d45d388430166022c0ba425581b200543118ba7223625bc6a681ed167e05d417f88710482013c1098e80829713fc342412d85fe052a06cc0150c0a036429d861f067604b42e1826d04ea037492980b305b20ec412a42d98c3e4ecc1e3838d1e3e3bd49bf85a2825b0cec31182d9025a49f4901412d802a036409688651c550b6600a80d9025a188c4328e2b240618f419d861f0a7618141be82d90c010b6e30f853b04ab35b471741458c3e14ec3908de905b238ba096c33b0c4604b4901863d0702188c00a80d9025a480c0a2863d1c620bfc19d837d05be15040278ff6828b1c846f482d9246904b606c80150a7618140a2833b0c3e0ddc12a81a3025a503a12ad22b00b6456c1e3838d286904b67d493b30676187c0d1812d0c02503467882e9071a13bc82685a2828b181400a80d91f520cec29d82ff25a6068c30f922b00b6456c1e39145071a0b6c2d140d98fa2188c00a8255067616cc17c863d2406159417b83c30bfe17ec0a280d90256045c0ce41458786181409781452466339217cc62304aa0cec2d9801505f2219436686ec8fa3188c00a825505fe16cc43286ed07861b342b287ef01b11b361d883c30ab23902171c33b0cae1c8491f8de905b20b8c2d982f90d9a1bb672584c28d9b18142ac860085f3181432342558c4609542d98ede84ab188c4ec86ed03da0cec00a862305fe129c2d98f530fea16cc750862105f2490436682551dce096c3e88a591e7614f45d193df05ca3d347678435046a263a3e8c605281e1564a038a6105ba4a3a366c01f00624ecc10f42f98c4216cc165860524061f442b282f9281e2e8c6d982e50d991f462d9920300b61f42408c35327850bde17b85648ddb00543908de905c60b8437641d782a21bb20bac96f05fe22d20a5c14b02e9062e4088dee802b005431181d7002e28dc7a189c903162a2c589c36515d31e347e6889a8317170c19d818a946f005457489c903da005c19d8a8b06ca1e347e6870520b2047c0ce817f146e13ec589943d146528de591943d146d2ba631181d71e86005a545cae909f62bb24e4ca8b09f62a3a0ebc01503ae2c3212bc23f1ad1075e00a80170676195c4338b1a831750e49ed889307620f0c6b7824b04d9005600a87ef002e0cf48db93db031603746958f35076200dc1db8d25067a46dc2e186230b660cf40eb40159a56095c00a860f0c4e1e347e689c90986047c7da8f2e9393183c0f686270f2619ac3c6870503e605fc82889d3139237bc4e64d2b84ae00547184a6989f6272212bc60514d2095a53dcf351ce1095e53d8015002e34ac12b80170e42195c19d860f0c460c343138fbb0f1a3f3438288a9196212e47da4d1593420a8c4c24a7b8c0a29ec534c5c314d129ee00b833b14f63b04681c657115129ee3078625002e0cec32b8d2b04ae1e3445487051f9a3ed408f819d02fe414400a93ec9153219c0e3489381ba0da67f684c2802b00541b487af8c1e254a0ebc61d244e09b20c5c5c31af602cc3d7401586d2005453d80170c46062c30786270f1a1c14449811f03ae05fc82886270f163d943c9866b0a3e4dc42e685e91ffe145427e8b4a8317170c421833d031e062c9018427115129ee2e1860514d33e7400b401586d2183c92680150b0b161427e8a68802b0da430786270f1a3f3400b8fb5023e00549ca425783da0cec0c7885d04ae46d42164a6989f229a253aca7509f229ea1b4c60f002e071c6998d031a5e189c3c9866b1a2a2afc5e485cd1586428c1b48ab09a2b183c69980171a06189c3c9866b1a5e071c6ac83691bde34526acc6270f2619ac5558df69a07340c1508a1e9a0734cc6ac84fb1a05356600b8d3d8c463d0a0c5c7ef10ca063c1cb80dd07760eac69391890316358c12581c506aa34f26a8c33b1a5134ce77980171a5f195c0e3833b10cd34ae3028bd89a53195c4334d1597922b52686c5a72769340e1508a2299fb170c13a4cf78a2a17a23c1c78315ad33a630e8d7696f317a41518fc294e718ac3c58f650f1a1dc45398b7881b3155406c8d7a996326ec4c889cb0186280a52cc5b30acd1f1e32b8646836f)) (q (ReplayFast.packedGroup 6 0x2e640e488891d26148c74a4b9983823a5a106c157179a032c06990db02062f6c06780d11f8e18bc5df820d0b562e6425f8bca97d32fa40e481c09797068c0cf811317952fa6105888915f52e6619e8df904162bec0e081c911132224a2b8aa903ea294a57dce931d22363474787b51d2908360818157177e2bec298810321b64a3410684c317312f6e30d8bdb0c62103ca3a808c97b7436c31f8e83033e4a340898409097e2f2a5e6c157060e2f1632a8070977f1054a03401d82ae023c046928d019e00740aa8bbd977a05640b08dde977b36fc0b38e1c907b3c940b5816702c234ec6f0883d1c3d2ea62d28d24971b29c498a8aca944b28946c74b7982c2058c6834b1d963a13e4592495d92ba42624e1c0b908b646a48308bbc83ef07dc4e14b7183fe0acc29b817f287a4cfc3834b51922209044a445758a6a15d2262c4c903c509a626281e280b3016490f942d04d23df259fc461086a3e2a483c2a1054e241a011ccdd1b7a2cfc011816719c12cfe6de8c1d19b12c6e1508a4e96132c2469c4227844e15024f6c9d71a1227b258ac3bd28492b76a22891088df3aac2378eb295930a9c15189948757239c15188ee845b0eec1d5822d1a4d1b4e19e86d295170edc1b4856283d3181429e81e8936b4fe401b82071abd07a63108d6d03d200da116c151136a2b7411644b189fe12c24dac621136929e627e8be48337066c5d442298b3e08a42d383e325d637b46934a73a88e039a535c145097d14569b185152131163631287930cd61632171c4bf05c60512530cfc50f1a1dc43828a60943f287c66d4a619f96173427f85bc94b3181c9929358947f018401b4a3b8aaa0da251bcbe709f22fca506ca0d09f22812512c1f903ee2872430c5370b9a227a066c4f3019a21824fac1c703f227d24fbc547038213e451281f713ed28966a581f9125d287e2a18cd693fb0ae40fd49f783fe269a4fac1c703fe2662486c8f711e2243447e49d984be00124e9c8f3074223d2485c90b11ce07e448049c9894e3cda4dac2bb280126ce31e8645070107ee0fd83b2884f04cc21384c283f704cc0fd498f97e213ec5e9496f873e2af24b3c5cd1c6e193a1dfc7db077e35ba4aed0352639243624988a2921707fc9cd48d5921613e448648898a8e3f723fbc5cd038d153e120854f2879092e081845c804f092c01342f5a7863bd417a45a18b9a2dc21d9c3b3097d139e7e687050cc50d0e0ed8016816b02d47ac421d8b9a47142f283430f45076e3fb81db043a0d943c6875b067648fc8e984e7023e04ac4448399075a4a1401b8fcd038e16840fc905903e22ed412589d2919311345ec421d8c4608747a181da843b076c0f6888906ca0e643c6875b250a15440e3817703f2291c10e8a3a911312fc0ed44e782664f420edc7f703b6151c8e992750cda077c8b84455a0a649d20edcba71112076c19f93a283b72e9c44487f7067611540ed878d06c9076e0f685470eb61c1492181c103b6136465844558c5617343c6875b250a0e643c9866b0ee222342f48423091249fc22a44e1936a13842738ac88fef23243fb8104919304140f8860b1ede14dc0e34779806a3faa331d0590e1a415a10ec3650f161bec3c687050c160d2410e86630ef2447244dc2670319224e8408cef033922260e3934f14e9213610581049087182c2e68d6a8fef07c49a5421d8c4e483c29b821c8feb383c68947f392ce25722cec2390b39153e0ff854e8b3b118c426449d83f2313a1acc2b1056626ca10ec78d0f160e642ce410586b2041412c836d002a0d943c6875b174e087424e87f309f61fd23f9c3650f1a3f343ad8843113627348428b5c893b0d943c58f650f2619ac24e84fb179a1f462e68cf726e112761b2878b1eca1e4c335878d1f9a182c4648bc5140e2fac5ac91c50faa15c482c8e3311222eac5f4811f1a3d08765d383650f1a1d6c1ac810504b20db400a87f7111212743f981f90aa24cac10e449d86ca1e4c335878d0ee2182c3e884fb06ca1e3424e8a0a91130d943c58f6511122f349e0937091130d943c58f650f2619ac4448def26e21f5450384ff175615c49748be8911313ec5f547f7820a2e9c1ac825911120d943c6836d0fee224c3f947f786ca1e4c335878d0eb613f43fb8def06ca1e3427e8a03112707e44a8821c9113005471948438eb61fdc27e8b4b287627d23fbcbdb210a27f23fac7f3287607e49218b4e8fe70d943c58f650f2619ac30589f90fee1fcc8e293cd0b9a22223e8c53706c2483a1add05310b90d661ad83650f1a1e4c3ad87710cd60d640e392852486013477984b30f962afc2e690a3199622323e5c3650f1a1d6c94287710a6e1e4c33583608d9b23540e3435986b204121b0c5cd06c10d6e082801515821b341acc3391a050a0e11f8edc820b0d64141860b020a0d6c9a787cb131e50ec8678a3f0a664d023e5cba7269e1f2c27d89928f970d943c6849d83f21d5410e435b820a0d641ad8ba71e5e0d943c6875b09390d6e50f8ba709f6288a1acc01506b62e9c15083588ddb2b04366c4fb15a50d6e5358ba70d990b662e8925e85070a0c00a82d906b60a8400a828305b21bb473f8a1e8ddb005414182d909f607049a58a2285b30d641b2878d1f9a1bb416c8a6a8ddb0d943c68fcd09f6070456992db163d1b3627d8a788a7311cc58a44a5a49e) (q (ReplayFast.packedGroup 6 0x30608685bd1786147c0fe80b90b8a0e9c06085ff0bf619b40f182f524e903062de81fd0a3e171405c810d074e21945e185a9059a1614060842f0c4235cc33680b524ea3bd42cd881515363c3a1d3c2ff0da5030608681fd0a3e16f4a0b80c110ca2f0c2778621251e49d433681eb1172018406883a7111d04362c285bd021a076c58e8613146e1bd422b83490cb205fc828870b0f52471237ac18f0cb3147c0fe85bd06764532086c5bd0a3e07f4166810d1e8912665968b52821b16142de851f03fa0b347b691d3023e1aa408641fd8b0a214c0f684990cb207f41a488708cb307b424c858510a616f437a82ff11562354497862b24b61e4c3c581210cd63d9432c8a6e8deb24bc2de858510a60d943c687051f9a07b424c833b0cc60cfc1bb46598fa229d22c2c5850a3e16f432a86030676435459c8317093229d449782b313ee4d822c2c51f18aa16f228fc5bd0b0a2604586833b0cb219548db8e330a3e1bd471849819f8e19669e389810f1a3f344e186591de620f482a49c39786076c5868e33002a263e0f88c4f1de526061b293c68343068411f9180926334749a548df9cfe273218fd0590de21c0c159833d176a08fc18f817f22990d061a081c2911f4dcc01b48718f3e173453a485394ee13e453e45bd8b7a4fac1538d4a8b7b16f4336886505d20cf43bc8de710a641c401b485383be49d2398c2a713991c3e19e88528deb4e6477945bd8b7a38c232cc65916322d2a32cc4f9111d16f615389308b5319b439892748933290427c8a4286af0f046b942e9a3a60cf48a68113013a02e4174866c859b02e4166923f23a60cf48a6811305d3116c1f642cd867a02e467e4187830e2d9416681ed01c60b345f882e909f22f9432c870e85d3263c166c1870c5a2d920e1d1d3023e41643788703198a44720c3cae301c62e541a2818720aa40f47e6817f0e26070c9f78bf0830f038c5ca818705462a0a0c3c0e3172a0d140c3911d0e0e1bd482c811f03e219b4174418783e208fc12d8a83176a061c5e99059023e0b32174cbd3059b13f466c41c381c62e541a28fbd13023eec66e418781c62e541a28ae30de21c0c82b817f27de263a071c3570b52038c2de8b6504920ce40c7832c81c70d5c2de8b650b520ce42ed8499019e038c0c38de917e245345e984ad092216f45b28357030e45441748f5f165e19847658f23059a38d40e19188893316f45b285a911be063c7c791890a1a039a1abc5bd16ca16a41748b2f067e0d541ab861310e22fdc30285c317f619848e287a70cd62f645f889c3047e3d2c24c90a3176d126621188df09324e0c5e949c38b7a2d942d485c311be419407389c308fe46224e1c5bd0ec22d9224cc499018121c61748b2f0c260cfc5718bfb238a1e8c3ad8ce08b7b21c45f285a90b7a170c30288df17b2270c4c748718b5216f42e1860506721f1c66d45bd97ee2fec1748b2f0cc2184c1a4864f0f461c143b8888d084613d40bf905715c516a657185a9150616f443886f10e0616a45418bfb0fae334c5b2487199ae2fdc17492df165d16f65e98a790b520ba47a145a995060ba45978bfb03da2d9433086130b510ba6174865717e22f0c5b285bd15c62854438833f05422a0c672817f207a07c4336898e99cb3d0466e42e985d216f266ec4f917c916f62de8be51b86336e27c8bf08b7b336c66e8a8317862d9457190590de21c0c7b286f70ed62fec33082410b7a13fc8ec4cdd99ba336c5e18b6515c6416437b875f11be263c4e18bf717f633868428a1499bb2b8c66d8cdd17ee2fec29b85cf142933765718bfb19c22a0c2e18cdc99c32f0c5b290591f6e334a66ec60717b1336e08f944319b313045f24cd795c6195c5fd935d16ca0acc66987070dea4d9450a4cd38566090418ccdcf0631332e0799000996318143004c5993ea4a1c512489b9136082a60ec347136d2fce2c18295244129b64fd8ac703ea29b25c7c4791bf504762ff811c8b1f18342c792e093b327645c74be9812e44ca5edcd7b1ea106167858da71d16097c0c24bcd9d1a097c6d445eba5e22f349049347145508de18c870b0f5217ac11b4bcd9422482454043af8c460ebc00a4bbd838a348a5ccc61726d12bee3028e4c8fd707c49ad90388887454c28187eb088614a2564c61907d312fc26083b107d2178a545c5a52385294e2e88bb6907b07c4082465d856e085a2d4c0c3069231622b7cf550029103e56489df0542294a1f6c207040a00da1e5c56f14790ece6b98154874b03cc040428f84f608d4669420d87da1a0438e9031070a117c1d2856d051d007608890af0f5900160ab90db000a08340818ef102ce376c946801d0f3108360028157200e01446ed81671de100762078bbf1de2367c7778eeb0f6a3bb2002c157041a0014029806d0442401c06880d3003a16a430b840925c900760ab8053200e040c11085a925d50016106856d02ae436c1e585a9003a4a345de82e50cba00140b38dab07663a52002c0050766373232eceb902ce374a1e5c20d0ada055c86d8dad1d2e0ecc75d8f25107a05841728e1e8767075432e823518ad08360ab90db179a186c7e3820d011e401c87f805500a63a0c1e58631159e103c2988afb17d20cf40d1420d979a3f1c30d860302ae436c0658103041a18c431e863f0ca63a0c5e5928d00a22a2c1d981e304ea) (ReplayFast.packedGroup 6 0x1724001ce4f0352001c16680a51d5e03a4452813d21e60b2c0018e3f23de0db400640359c9e3a9c01a8d1b00aa0ddc758836f04fa06ac0008d950126001c16680a51d5e033c06585230162055c0b381611ba2382426390f51d5635b4035838305b502c604989e3110e21f406e87c4806b06ac0008d95059a0294757803b1d62148c00ec2450cee1aec75e4001859a029475780e901fe346c727836f03563ac43f3800d000200d2006c52302d642ac1224007859a029475780e91d6202c468d8e4f0a4605ac0068007048a3a9c33b836f0356461a003c0a51d5e001c63785e71d6e3ad42bc9124801b00347548e4f0162346c00380a51d5e032c6378003007a00fc6e88e79021a3adc0668eab08563824264801c819b00347548e4f0162346c7588007059a03a426381811c124d7c0d486da806b05ac03281ab1f0e0332006ceb10162346c01a8d951c9e05ac17a800c806b393c0588d1b00763ac400382cd014a3abc291824502d619cc33b867f0d761e7471f8233087200d2148c0a51c063aba058c0ff1b2a029475782911d5210fc0588eab1d62393c2918007059a03a470186830d0e1aec3a08497018a37540b082f9898e3822148c0b11d56034c637838d08123e4c75a40b181fe36547588007014a3abc0588ea9052210cc21c88c71d590a460528eaf08c6393c75882cd11961cfc39e90310cfe442c132c0ff1b2a08ce07480a68163393c07f8d95014a3abc21f92bd119502ae71f803589da3ab2006c0ff1a363aac16680e9008201f433880a51d5e1c8c3524007814a3abc75980070a323ac2003ceb305ea3aac0038d951c9e024c03580a51d5e119416680e901a600d4006873b092e10cc21c843f1d5a4dd47544035806a02947578465059a09e475280b10e7e1cf4818867f0156207c75640ab814a3abc07480d1046602a473c917f04b202aa119c433087e12041c78ea881630b340528eaf01d231bc24b843308723ad41198eac806b043475b400785ea3aac75980071d663ab41c58e4f035a01ac0528eaf08ca0b3407480351d4a1ec468740359d5a03fc0528eaf01a200d4058826322fd02c668d8d0b0afa39e201ac38b014a3abc23282cd25f1001e0528eaf08ca0b3407480070ce219ec39187410162125c2f383830866120475b40079c9e06b403580a51d5e119416680e918de00d424b85e708663ad475b82331d4a343c0039031016108ce94d8d550afe1802003ce4f01fe346c166800705f102c616680a51d5e11941ea40359c9e01ac0528eaf08ca0b3439f873b206200d46e2800c806b03fc68d80a51d5e034c13f82791d6e3a9405884311c4600d41c1826526fe1e142b68232816309e4752827f1d6e03fc68d80a51d5e02c422482911d52342c03442f9848a3ac217ac0a51d5e179c75b8eb50b024aa2166c0a51d5e3ac41fc83f31d523aac75a818103fb179c75b410d814a179c75740a581d204040818d951a3600ec0868eb703fa029403e8ad727c609461fe83f71d5208de75a81811d550296339867f021a3adc0818d1b0202365401d80e9014a400c81582591cf20a4475241fd8206346c727811782d63ac2086ceb101d2040c0808d951c9e04347548d1b00760ff412281170ce619fc068902b014a3a9412c917e822f19cc33f81fc821b09fc0818d1b00ca04046ca803b0126393c0748c6f021a3aac2388eb107ee091433886730e463e1c399867f1d4e06b40d381a91d6638fc704811703fb400c73c4117822e040c06581fd1d92188417584c51b0507f608b80cb09920f541c187ac821b101413f81031a3604046ca803b0126393c6378eb102d604342638e0903fa11b475684410a06129a0fec1a9071a03a406588bb0cb6342c0838269147d04360818d1b1c9e3ac40b5827f00ca04046ca809301d23acc28d84730bb1033635a80f50a460a9c0e840c1986e191a05ac53701720f3c24480cc816702d405980c105462772061c881239902ce06182cd016a096408681db161a38cc4c780b2821b2604061c0c3059a02d412c81ed01820bd47dc934f24923cf45c640c38186094429d860510ca0cec05a8259021a3f848388d72821b094429d91110b8218140618865059a15a41d7835681870b340ed83a70186115c7a240c3859a094405a825903da188c88881fd0186043417c92f314c1030e05a825903da0b343078237189e189c0fa878d0e0a030c17a41fd874e0b340fe924b1dd10e9e16681db04a202d421791110b9a071c774911b257207d41d3442f8b9a10ba128c0c1016a09640f682cd016a0bd4500860d0c4e1e343c9878b0ee219ac7b282510a2a282a11bc0b504b207b43ec8349056a071c120823688af02d412c81ed09320d241668e9f0f4610bc38280c2859b0b3405a845709f2147e15089a888af0a844d342f9951e13e454642cd816a0b3417c82a114190be6302833b016a195486a82f8859b0b3422b42378b9a08da22bc0b505423cf44ff442fa7b22faa1d3ca0b09f2280a17ac9cd09f2272a166c0b503fe096416681ed08ae2a4c51b42cd816a07fc7e382cd24861d8c37c80c125b62552166c0b5059a13e49e942cda7ae02d20fec0b504b207b45aa84f916b9043657584f915d9030615080b5821a16f45e1851f03fa17141668585018217d42fb92750cda16a477a81df041e02d417a88151536330217ac5f70b35)))) (q (q (ReplayFast.packedGroup 6 0x37440018c6f031245cc0db83ed1af638240ba817d0765046622488c6808f1474023410f898246ca06ed1b31b2a0e3c755800d1ba201541e384331d62393c6689069119503361f98eb081630fac1c78001016203343798eae819b12241f5800d0f660312058c3eb00021104a2080c4815738240068dd11a021a8433f843d19a102966808e08810f00346e8810b00063ac404391051a36022c7544059801a374408581a700b1022e1c780550826310a043c00d1ba2021c3ef8eb3098e3aac1fb83dc810f069c0068dd10216382440280598d5e060a01dd44d212e2cfa01ac04104890036001803b1d52003475780351b2a393c0ca8e3f034e022c28880fb039a1ae433a944d1a361adc356800125aa021a006c03b1d5200d46ca8e4f032a38fc0d3808b0a22000c0068d1b008203cc0e686b90cea01f41fe8eb0801b00d46ca81951c7e066402b808b0002003423b840d011205b470484ab021e1444637844508a23ab47be8eb308d606ca006c0351b2a066402b808b000231bc755800d093e11440448f7d02da133a006c03b1d523ac401a8d951c9e065471f81a701161444001800101f2073435c9031106e3acc23c800d095500ee01a8d951c9e065471f81a70116000401d844f01b6016403acf791a3501667558511000603cc0e686b90d7619d402c8e7919ce0fdc7584059a1c6113c637826300b23a942378844807700d46ca8e4f032a38fc0d38095011614440018eaf01f6073435c867500763aac0358463200201d468d83f505360e9203aceaf00763aac2318e4f0116144400180fb00023ac41f980b08077000401d94a51a3500ee01a8d951c9e065471f81a7011614440018eaf01f6073435c86750332000403a803b074a339c73c90ad22b24d7c20391388077029475740358116144401a8d1b1c9e00ec75780a5008f03ac001883f015619dc75986bb0c6900ee0668e3f032e393c01a8d1b008e3aa40458eb101d6144400180010076036c75583f7107e19cc33b867f0d7607343ef81ab1d663a9c23c81bd20563a9206dc405242100ee01d80eb18de10cc22680a71efa1a0c75986bb0fbd033672780351a3600ec07580a301161444001800102fe1e740cf86b90d6e18fc33a867f107e029c1f5843314ce14c2062ceaf1a3602961ff8eb0806b393c01a8eaf0116011c75480c500023ac40518511000614ac298863f033e029475583f308c602c60588087810e3822058c1a90852037435a40a580be102426380a5025e022201ac08b008e3aa406280010a22000c20980b11eea38240978e4f08521ae435180a50069011e02380c581da393a023ceb10002036c7048047019a38fc045851100060ff441f86770d761e74727404781b638240008e4f018a3aac1f7804708763ab40438d1b050204362768eb2808f011c0018001022e03360438d1a818b393c06d8e09008e022c2888003018a10cc05386830d7607340d6810c818b393c04e8047011614440018001019a029c33e86830e321aec0e680c5035a06ac7598ea7090613b40de86c31d5a49bca6c40cd887e10ec75780cd1d59036e0458047000604f439486830232380c0538eab1d5e10cc21d8ead019a38fc0d780da819b11dc00084ed1d66393c14080cd095504f6045851100061aec2148e4e82330e141f780470a22000c1ec83d5103e15b406284711d5a3adc7278ecd04ba35547524117907e03ac89b410d898e3aca074c27701cd0376391869f07aa004c82140ab81f6000c41f86730cee19fc35d91fb0f3a02aa045c08b0165029602f811302f604d2045c003014a3abc75880dd011603a4097895e81d3029475780e91d61022e00083f907fe3aa468d805f0115037675a83eb1d62029475784b30006000406e8eab1f7612fc2f08d1b1d861c6c27580e98a46393a06ec407097d029605284be819b103468d40a5814a000406684750959033606683eb014a00043dc8eab1d6212cc75680dd1d6611e425640dd8716000c14b8e4e819b129c052c001014a3aac23b936c814b029425f40b182da3dd2052c4411d5a3ac4219800110823ad409783f70bc2346a01ad0f31c7d000e0018e4e801b105c75a400382ae000408b8d1b000638240ac909f1ba1001e21f854c8007000c6e881671d61000e08b8d1b010e000672780a51d5e00047598465000e03a4067851d035a003475380031c12140438886bf039a0584758400d80023acc325915b1d6d000e08c81ad05d6055428081570e221afc0e64001814a3abc0068ea9000200d468d944d0ce219dc391869f0d761a9475584c71d6238240018ea7036a393c2918ebc806b00040068ea9014a3abc07480ff006a36547278eab098e3ac4704852305221a0c35d84288003000472780351d56131c75881611c1100d60068ea901fe365402380a51d5e10fc35287250cfe0992000c157001a3aa400380a51d5e346c01a8eab08c6164408c91351d620bac3da8ea70002365201ac4c7144100360528eaf001a119c23182371d6d003675880350162346c006816b1c9d02c600385fd0196015405884d3071a358c6b68fe4816303fc6ca8055000e17f416680a51d5e032c1758119098e2384755816d1ba2010c8b78ead071e358c7f2400d806a001c0528eaf1a36393c0068e0905d6131c7558ec30d7637540d38e3f064a3f92006c0a51d5e393c29182cd01d2) (ReplayFast.packedGroup 6 0x3ab423580990006196a008cf791a36004471f809d03763ac4079806500b23ab4004846b035a026400180010a36011c0748cca8023346c079800d1ba2019402c8ead001211ac0d680990006359440086b10d56431435a82990395002e01e801c80130164756800d1ba23acc758800908d211b47558eb70022002c68d803d048a19c434f84c70149002e75980591d5a00242348eab08c23abc006840d00163aa4263800d1ba23ac425d80591d5a000c704817902124acc0538d9480233ac4006800107d6094468d8eb51a6e131c01081790111002e08c8f7480133ac475980091d6e002c1288d1b00223abc003807b1b2900460048eb71d62002c1288d1b00223de4754401180123adc758800b04a2346c75980591d5a0fbc75580a11b2a131c055400b80163a9c0d58eb100b23ab404c800d1ba2004468d803d01e609f402a401180163a9c045801304fa0042009ceb300d63aac03382f88023002c75381ab00b23ab404c87330d6a06ac00187508013002c75381ab1d6201647568099001a374414580091d5200446ca804301da001c009807500ab01940434013801a37440088d9501da002c753828b03563ac475980591d5a02640098d1b00ca0fdc3938eab100a0be2009c3eb00223654003800d1ba203b40048ea900163a9c14581ab1d6601647568099000201540448179098e3aac035868b1d6a19fc813801304dd00460048ea91d623acc0008c6f00220fac05f8d1b00f63abc23c90e3089e02c205fc00107fe0fdc7578eab089e036a008c00b1d4e0a2c0d58eb100b23ab404c800d1ba2004468d8065007a03cc043cfe7048900460048ea900163a9c1458eb11d6600340008c6f00223aac03580871d5e11e4871844f082602c619e81391efa12a2043c1ab00b23ab404c80032201004620484c7145100260058ea7051606ac75880591d5a02640068dd100060e6425d80111a36021c004806b1d56029c6ca80a1016210d475784c3081a2282058c0591d5a0e1c0068dd10096000c1d1871f0d360492053c43b1a3102861f58e52810f016475680991d62002c75381ab0516004468d8087011703ec0768eaf1b2a353c75a408780b23ab40d5828b000645d435a8750802301941fe80f31fce00d2005ceb11d660164756800d1ba200040e2808708f2348c75280111d52012c25d83870016346c1fe80350ce219cc38c86c1074610ec6ca809b0d861e8475b400b801a374475880111d5212ec75980591d5a000c000800b1d6e35f43618d95013a10ec68c810b1c7d002e0088eb3038a000404384791a4601647568ea50b6e3aa40008eb5082e409c73c91e30dbe1ce485e800a8023021c03a8eb3038a000404384791a463a9475880591d5a02640068dd1000603cc00883f704a23aac75b84c7050a4e347044011801a374401e8eb3038a000404384791a463a9475882450ce619fc008902b1b29004633986970ce21b5c33a80f3001a374401e8065038a000423c8d231d4a0cfc02c8ead0006026c87186c3171e096475b926f04ee08045f4824723c600440d38122810f001c6ca8eaf1d66000404d86c303f901ee758800d07d60fcc95981191d55016603d8ea91c9e00346e88eb1010e38fc0858003220a1a6402c407b80f602846ca4087821a021c7578eb10006146472781ad01f6073435c874501163aa405880a6811703ec28c8003035a073435c874507f2029a043c07b1b2a13b4759844508ea3ac472784310a3600346e8800307060e3c1c98ea91d5612ec1f780be80f7393c03d8eb3010e13b471f40879c9e00346e880070216069c02c8699010e1adc356818280f7108c03d800d1ba2010c7588003000203b40d6851b2252001c0e6843301161ae47549031106e3aac20680c480f7346c075807a818b11f4255407b9d623ab40068dd11a3600f4001807b1d5e0ffc03e86770e36029e28c800d1ba2000c25c84ea80f73ac468d800108ea01ec256800d1ba200f40018433088a11046ca8ea907fa045a03dc5111d6200346e88d1b007a000c053807b0cee1c6c06291f11d51031600081431d69029e68d8001014e050c9af40a78a223ac40068dd1007a000c75483fd09760dea023c00d1ba200f4001847508ee3ab49008eaa8027097c73c4007800e03140038d1b001a3744009810b1c7e3abc0218003022e10e475684ed1d66011c7274007800e029c00090d71d69029e75a810f000e00047bf4013800e00346e880430006004c1c780b1014e346c08b883f0f3610cc33982590d2e049425980dd021e018410883c70abe108206ec00d1ba2010c0018007002602c40538d1b022e10cc78c40a7800e0004a528eaf000e3ac400980b1001a37440218003014e10cc06e81250d3a1d1c4638eb30a3213aa06ec013000e0e3c053843300aa12cc09e83c6814f3abc003801301e200346e880430006029c3408699024a12cc06e813d882a3ad2009ceb1000e3abc0068dd10086000c0008ead0872004c68d813d07d6510209ec007000600346e880431d5e3ac475684390026346c000916f294a3aaa009c3ff022d001e7578ea9000e0fe475840079d5e3aa4001800d1ba23ac470186810d3203c425d91050026001a08cc4c702f1043e68d8e790006342c45f40a1801a1304000800d021e016c224838f079a42e47578eb1014248ac08c8eb30a32119475985c3001a)) (q (ReplayFast.packedGroup 6 0x122425840a5923a029427e891a800716ac00140a58142180c059865308850286219892700a2182c49080a11232029431287930cd6071c2e680a6817f460c3de8619097e470ca1583b10aaa16941948923122a175c1a48a6b122502f625f839909e6071a02ac65327e1014631181c700a214dc02a8f03016f0ce40f880df0b8a0412028c927122e071c29b834300aa0d943c6878b0ee23d942e6805080ab249c3058055120102d634991c9263902c60589183123102c61b287930cd6246c055c7d5038d029e1748901054617a448b84930676340c48f40a5a69a1fd2050c91b0b8244441da89230c1a02842c681c681434444491870109c2127c1af9126811736d43c0826c810f1814958400d92160032042c5eb1d15020e0fb8b2a80f71f6c71640758b9a171405a406f9c920ef4a02836880db4acc5e54067866609241aa832c80430adc96b91d5032606441248afb0b8200841e080b71e7226d466788cc80b7170430282e903da2f64126801680b317346884055838e489447440519d3e44bc2dd833f122a08fc32e404f867a02e40d08bb4808f18343198572808703d48f1803f214100ee4f484db13cd00ce063840f00664d3c15182a1134100ce063840f00524d2c063840f005200cc1538a1a80674d2c4c24029818e103c1b2878d0eb600cc1cc80288067222415180c7081e0a9c1b2878d0eb600cc25f835c806700a44c284bd096e496c3eb898880534a144fa40139f7602ca006c90f124207d447c400986b20b12003c003000e0e5400a8009013e026c00685c31c51003604d809f004a209a004c007001a004c20483b7001205c46ab85650c7a3da40594009801a004c204800700060c3418886211bda002431e864506fa411c2694013801a000c0098311000e0e54966856b009e191409f800c8027001c8c18567001a004c0b88d57081a0042009c0070ad6460c1ca92cd0c8a013c5e5400d800e004c041800d0ad6159420488dd1af500360098083000e0e5400a80030b86013c0068567043e17ec29e81471da6134c218840d1b4229b4745400d8006001c1ca80150052167c0c380010812176c0064029800e0e542e18013010a020c00a80030052104c204855900663324114829500761b0c26789b30bb900ce0038013010600a420484130b860e54027863d010a0054001803303ce010c8cc8225274a29cc0c240438b860054353803a806708b411740298ace343429f80288027001c1ca80150006004c01985670ad63434966853f27c200ee0a680c68067004c86d8007072a005400183bb003a00cc4d980c68067159496e82e7005307a4117401d867a33f2009d0db000e0e5400a80030b3e061c0099007039e159c966918300a24b6447f8a17140a266c4d885cb02422f347d789d88027061c06880d30206177c96c8d4313f6102478c8da0800f001c1db84130166140c2954011885a02ca003c00700a6027c91e833d0b86080a003c00700a635ec5ed8a09230600440598fe12586454a008c60500a6001c6bd8563230610641ef863d00a600dc13485290165001e001806d0b3e001c0088013081237b42ed83091a85004e2048ded002e061a008c605000e15841db8dc11f3a02ca006c8571e1d002e57f8e58800f002c0a38033006200ac094806d000e167c7038d57081a176c0ab80011e1e3c347858e191dfa0a2457a8467097637740898e5f1c8a03ec7fd400ba1b6370419e91830319001e0838033005600c4036859f00a6000c00583e1081a001c31081511ada0cc417e833f038a00340ab808502e633d407384ed04ee052c008400da1b60c44018881106e604546e040078006001c0a3830c800f003426884ff001610341f08107006600ac018806d0b3e014c00185db06120c34703836d02ae04a40428173023a001c07384ed04ee00444a6801315ea19ba009c4d9003a004c6a4401d9cd212ec6e4401381f241aa008c6610bb63d3c71d8e771eae03e404c81a923e9003601885fb1c0d002e01880530832040c8038147051900262b585650776073c0658d7a800f03540df811d006d000e8c191c3016500067278011000e3654005800100ca1162000c00900223abc28e80fb00b23ab423581ad0132000c8008011000e36540098ea900b6002c04d800909fe00340008c6f04ee00747048029008600ec13f8eb6808700447578eab019a0164756838b206200443b78eae80770e3487d8181090a18742c580e70c02054c0a7806f1ac60784160402980220024757851d01f606b400186b9039900760068dd1021200240088eaf0a3a03ec0d68003053a074435c86a30051004e0058011000e36540048eaf0a3a0164756800300761162005c00900223abc28e80fb00b23ab4235800d1ba20fac0058ea900960e1c21a84970e7e1c743df8eb08017004c75583eb00220024757851d035a00346e884091d62002c68d401387d600440048eaf035a0164756800307163ac43b787290d763752008c0111d520024758800d1ba212ec28d800300261d0c00e83eb09d5007675880130e8600346e880591d5a00240088ea908d612ec28d83870006000414384eb0e9a0fbc39a8eab084a11dc85e401380b23ab4004874b050d004600481ad001a374400180111c1234043518f950d7219dc00980bd03963de468d829902c9004e00480111c1200346e8810900b2) (q (ReplayFast.packedGroup 6 0x23ca076c8fd024a23fc08e85cd0f3e0cfc1748de901d9049608e865311ea181427e844311e5047608e80b28247460c25f80cd1591047647b934d09f623ca08cc1f1023e46a400a4117a69a0052086c8fd0866172c08688f717c6465408d410d8866151c32991c3097e2bf41b540438476010a084c303029100d61fe803481a714ec5d440cd876e0512031c23913c100ee1f58a5080270cec32b81570c0e12fca2585310e4243d4464830d0c32470c49b915909a6157454340058076275c0098005067e0d143bd89c68077004c7e380de802726dc0028013183a275a009c0051346037c3018655067600ec4f480b309f612fc4f28317269a004c7f880d3138e27bc05a8b71131900ee21688070912184c27f8fd713dd004e06f86030d660d244e340058212001400988f0800b04244f480df13461fc4002803b13ce13047e3811f13ae1c540e482b3138e049c4f6400582ae001406f861909a2371c278403b821236da002c9a3136e00144f3812109fe268c0318fbe800b00144d189b70562055c08489e901be186430187f1097e1304099812b023e178c38a838d27ba275c2c98d61019a271a002c1570212037c0869407251a0014261803b1cc1043658481570212037c30c89a3098e178c26089e7007625ca084c05501bf268c08b81f1021227944f8810d0fe24d2c27e80b513ce12fc3f783b107da037a08bc10913ca27bc4f880150f9602d2086c9a313e2042408281f1021a49244e3410d93e204244d1810503e22f0c62789b682130424174898d134627c49a780b5021a4d34059410d821a268c4f8934f016a0456302810f8b822f62086c0df05d2042605a89f106ca1e343c9866b13464d3c4c685c50b4227ba081d05903e2047c02740fb807e1dd414740f98546299206ec0b501f22c0406e8b0b002a0d943c68fcd01f5037659e89b70ca639b406e40f9816a03e44db40fb83e24154573833705920b0c08f82af031e2e6c83f832e81f30ba406ec2a1146102d64f58b6f016a2c1c06e8fc71765037630580b5160e03745d289eb16de2adc07c8b4320be132c08f89610676068c729812c81f302d458389eb17862dba06ec0b5160e27ac5b78fc71766182c313878d0f161dc47b280dd168647541418bb081bb27ac5b780b5160e3f1c5d98b13156d02d606e80b509fe2adc8c484f1168605fc1a487552081037605989eb16de22b405ac0b51756037419f89eb1bd22dba06ec9eb16de0cec55b8fbf0f463f342738b4326664bea05ac2cb156e144405a8b4302621e8c7e680dd252503ce26080b2816b14444f58b6f059619a45d986550c060c5c5ce40ab838e042405580b51f8e2b6205ac0b501e22b4a05ac0ab021202d43328ad901f203ea05ac0fb0b86042405a921315b102d656a80ab021203ec3068d69262603ca055c9a902062b645478bc915aa02d4569810d0b4e02ac07d410d951e040c56c94270f2619ac05a8ad317922b5407d85c30166506c75f8ab50faa2afa081c0b301f602d456985c302120ce432a8ff0816b04240ed8ad90a8e2a3c72880b5156a040c55f8aab094e0e7408683c509ae3cda086c1090caa0daa081c1090caa180c07d85c501664a4425f80d507320d243098966816b04240ed8ad90caa2a3c86c89a915aa172c05a83990205042e38080b282134bb45534103897e02ca07dc51f144502ae3058ab50c4e1e4c33582e901562afa07cc3650f2619ac29d860510760ba455f81c70faa2ad42d39345141103ce06a836d0c4e1e2c7b287930cd6096441a883915aa426479981b906964d8c3738571038d03c61b2878d0eb61b340594047846a011a025c1ff0a6e0acc12090551fa646f437b86f100961b943b587031c4216ec2df911d01de10ec145846d03621b12076c907075503a67878d431425037e5ab89d6811f4acc04794070495036e07489cc81ab273406a80df16b1035606a80db00062d7a06dc0eb01b62a7206fc0eb01aa03b45af80df26ce03a2076c0eb15da127454e40eb81d62d7c3988fc7166d03ae05980d501d6460c5ac40eb91be2a7206ec7550165035606a80b281b7036c4e640cb81ba1cc459b8e511f8e032a06ac0eb01da2d7c06e8fbb019718644a08873139a032c06a8b5a81db03ac57680dd269a00540f88c4f153903ae06e887305c503765ac8a9d01ba2a74059933116b9036e31180db16b62bb429d80b3071202fa06dcb5f17a22bb206acaed0ada03545eb8b5e81ab2bb406a8edb166d03560018b4100f202cc001861902ae036c261940701a9037e06f89cc81d30a9c59b40df96b62a7492b860881bb07e44e640dba306055c94689cd168201e47e3861901ab4d345a58aed139a460c5a0860710e6032c5ad84a70432123c4238d2081a713d422381f2819b181c1ba833f0982047c25f904102fe13c427a86fd071e112a062c0eb23d620ca041c083147902fe8ce8014817b1e2c7b287930cd61f42058cc4f00a102968129334814325e427d896a80a3029449380510142029605280c5123e194c0588921093602f2058c0c5123e02948c180bf269a02c448c40c58c3202943de80c51236124405e89212306032c49186110e6e13fc82584d12372088a065c6070b4a2e6429d86311f5619541e183b11afe0c1a062c0a50e024d3448c8921092602f2058c48f12350146028892101620292053c42d100e) (ReplayFast.packedGroup 6 0xc5c4cf80ab038e0cec30c830501da3f1c03889ad21b2001424984e5271e3f8c4c2824109f2269c25f81531b663b8a038c6190c6215b42d88023925602ca008c3490f21003ea03813e801b003c7e380110186008c5e2800d08aa1752006c603245e0cec30c86550c620c1444980a11f8e238491783050676180c30c86550c62169486c8ff9112602841058fe300e205fc8cf833f07ce1624113800d207a04a418b8d71094610b2038cfa708a62172011c6550c3218c419d860300e2008c050c4d30af64b0495040238caa186431885a50c06008c2e38f708047195486c86190c6216945e28dc3094e01c491783050676467c1b583c51f8e3fe408e8f85015a008c093814107ce35c4050411d86764e548fc80a680e3195419d922f060a224c03840a1825202843f98cf88187030c7e3922f060a195430c86310b622b2403c40c39f8e48bc18286550c3218c449580799b8602ca008c6550c06004403c82a1271e289a03cd22f00223f1c18286550c3218c419d807912562b348e08adb00a22b0c1d080c309b602ac403816715fa2eb428590f5028a050a061c3a11f8e48bc18286550c3218c449591c10022059402880c302ea13e46f480aa818748bc1828bbf082e10b479b8491015501e630c86310b622b248c78f2c8023195430c86310b4a4364917830500a2004405a807901861954301938f05ed030e30c86310b4a436405a805106d62b041e28acb091e137c1cd8d45159e3cda008c6550c3218c42d290d9245e0c1419d8fc70c0604741b580c30022201c2168509113612ac0808bc50c8e029c2e340118c3218c42d290d906d60f1425384d7155600441b38f368187195430c86310b4a436408e836b078a48bc182805106762ac4061807909be0e7c7fc8d44823b19543018443015602cc91781c70a6e3f1c32a860319c648fc30c863121b20c1402884bf098238941cc85e30a9216043ac8f6502b613945448a990b9a04720adc7db245e1954301923f077e0cec1828ff9271e3f8c00c81eb088e22dc4c380791449030e1b58abc8023186431885a521b210cc1ce836b094e0f1479b400f801e15b432a86190c6216c40088053867619548c74011a45e15b432a86190c6216c419d83051f8e180c0c486470aa632c43f788e102aa46e445887612245003e029926b0b5648bc0088fc707d60c1449582a10caa180c061800f1472056c37b876524d229fa0adcfc70b5648bc182892b054228e48bd8a70801f14d40fc8e0b001e1d8c51a86f920aa13f45168ce31465030e481800f121d029e13a835b04d500469178fc7060a029c32a87691256105c00840a79f8e48bc182926b125616ac02980c30ba2185405380b281873f1c0618b171f8e195430184fd271e2c42061c5351c161d6c3be81f90caa3f1c30885d10e56029c3e985e90186146428e82391a09003e10c82b10c2a14d40fc8e0b0eb21d8c37d87490daa1be416882d50ae615d411e91c7036a0a2c2e982a902b6003a0bad22f060a15046f391f9208e008a0b6c4fb0155014e02981c682cf0cec91783051f8e10b40ce8acf1b8e008a029c56d02ca195430c8631245e0c140288fc70bb6172c5e2833f00a6059c10c84a11caa1db40b082ce82cf48bc18280511f8e184432780a705e602ac54884e50b562a22029ced1043208d411c88771d46356c5488053211d05967e386a7178905666f391f882a71134253414f8b9a029a0a6ce7f038d052e16281c682930a841538a56828f00141508fde828b05ac0b08cea8287399c67f81631bfd04fe94684c2818702cc09f8b0f01862c848e687590eb61d4c3be8f9f1645030e06180d5027e151c86c8dae818704fc587831307a6030c1ce8b2121b22c1209fc603062e495c9b08b228187030c06a413da0aa0352096d243038d04a602880c9025a24ec7e38929056204a406a80b309f624f462a84bf09824d344828399023e250c411894682530154064c0c9127a04f409481270f2619ac3ea89468253032449e81291286460c27e893e827b0d944a440c98252250c4a48947017a035406491110d96251421190ea8193251c4a480bd027a24fc3e187c1024e137402c8fcb1f12125424581b904fa032209ec129269a250a094c9490252014209cc60f248902f605e8364825339fc076412792c603b409382a11211049e09481270caa0ce48db8051025203b405a90850ec61be47e388c5125904b615380ec825325941b285cd0f261e2c3cf866b1eca0cfc3e8895f1bd2049e4a58125854e001208ec3492755043628880b281a3130425f81f3031e194c0cb86070c8e2344089852f285621948c1874f076235ec2b0855d095635bc42d80d10bfa185c30d823104a503b6092811d01da23e447e85370b9a049c47984fb021a227c47b88fb06020012093c11d024e194c47e860300a203b447c8ce311da368c03a88e6824f23f409280ed11f21c0448680750019049647e805111ea13f447980ed11f2047430180b30ca6338c47682b3271e00349b0411d91fe014407688f911fa14dc9a581f1001a182c1b2920f0f1a0e643b884bf117a274a076c11d0f6e03b48c1934d097e50ac00288f30762123c09288ff0c32470c2d2855511f60ca42eb88ed069229ac4754125897e0ec49a688f32306001426087b7002a156c1b28793003219ac30e82d911f503b647a80ed09fa))))) (q (q (q (ReplayFast.packedGroup 6 0x25c0aa40f3814a054404b815301e6395c084886903921f0c0ad8363109e0d1c76c415b86063b5a0aac82b1fa607d43f64109812e03cc0a984f10126366c0ca8dd702aa1304441810906c621541a48ed88213042441581210f91055605280f309e2024c04b81531b36065472b82a3024f025404b881b102e204c0e4906f0f76184c084880e81e7029404a809701e6205c40991af0e121dac04c8097232e2082079c127014a05440798095012e0c7438287130e121dac04c80970a2e0dc40a7d197112903ce0a984f10c9203cc052864b02b605540a78817068a204a0adc347210d055642a8345109d053e0528151029e05543f683450fd10556049809702aa21a409481c91b0d055604a809726224dac4154153814a180c30c8db282a3222c151881a81e70654079414f8126025c1818d96814b0294059412790d20a7c3f440ff8012238c4248127067e026404b80ff11b245f43bb870b1c4e21e41a988630c263d2a07fc143267203fa0a1c825027f238c40488490126025c0fa813f0dc2098209fc099012e37c2093cde901fd048e71388488237466c71340ff8012026404b884911c603fc43c8e27237e1c2207fc8e30676234c0f68bc310c6184c0c780950132024c04b85cd09f63d2c459833f01721d84196882f1b0903c627d88b281c7002c05940d3a69e03c2053c7d1038d0226311803280e330d42f38c38805f0e3499a401d89f625b2005c4c1005e0cf40168fbb003a109c04480a5013601c4187801706c62bfc6968ef10016049c4c1893907fe029a005c36315fe3bc4696816b001501c601784bf067a00b47dd801d084e022409580a50136181c7c780710fb640941d8838d0c3a0c6c2d683212186165c2538155048501c691f801d097e04ac30380710f5a19b40f940718c3a0cf400e8427025648fc01b84bf005a02942ea8819222500be25f812b014a0cf400e84271f7600b404d80d31f1e00bc91f80cc805f12fc1cc8fbb084e0224095802f0fb60ec41c688e10bfa187455180710b5a133c284847901c5034e19e801b019a0e3447085fd0f9a4e945dd40a78c261792044c08901fe067a052c4bf1f76130404d86190bc60e34095833d003a109c0168607029e507409f80cd0f5a07ac5da80a501a6048a00ecfbb0136181c04e8dc7098204cc0958195003a186425f84d3071a053c01b87ad0c7a050a00ec01d013a1304099812b1a8218740ca809b0c0e225c05382c103c23352053c09d026618747dd83e51ac5007625f84c1023606547dd809b1b8e0274016833d014e2e8c00e820514f5029e2ed8dc70b5a2be40538377002e28ba053c33f20a6029c13881f11366005c572411b9f76026c18640e3864202d43348a5312b6046c071414f867a3b1c01691b706d5051670a8d3102c63c22074c30d1e1500b604d8fbb1dee1304074802d097e0ee41d48fbb0e02026c19e81f31aea06540a0830d13650506841827481d3100c074400b86c6002a074c09b002e03a401684bf0732026c19e8701030e036498e87630982062437c811f20b20b147da82af1e562bca074c02d097e0edc380809b02821bb407484fb164e254c58f40e98f5e2c42016c4bf1f76026c00486190982178c20383070c6d00ae016802b027d033601b8d631f41026e30386210136078c0439325041d026e7dd84c101d2021c04d8e9d17de033438086210c0e07ec0f58397032a09aa074c0cd0d1e054404d860710ca50ac0ae40cd8982021c04d86210c0e3a740668fd901d2151485784be819b0334074c1450b8a021c04d860723ca3832066c087028a188406685c5029e16b49468d170b0e176c074414f8c0e188404d8087028a17148a49335097d05160a284bf067a09cc04d862109a64a0c1c693dd0dba3a720a2c33d04e6021c04d86210c0e054425f805f215e0f246c58036828707ac71440cd8286021e2e184bf01360cf474e80870ab609cc06641438136181c31084bf2856130485792e3197235bc0f58bb5266a050c31e8631080e3a7488a88c7270209aa0a1c33d0c0e188426092e3097e50ac04d90af197235bc0f5826c81b34de4055409b897e50ac15c82bb01b2026c01b83ad098206540f94141858e2fb206cc4030c4250ac15c82bb10b200dc1c684d305ba0bb40a083a9094e50bc06c8779011a342c3f1800481b30aec19e85c3126603620a0c33d0b8a01eca028ed504e904fe8cf80368047057c5bc8022804f009c0f6411d985e191a065c61d07c9030e0ee8d6680e335c41954053a1b62f2a011ccf302d63812009c4a525bd0036927931c801300247e38655245e0c1403c86190c6224ac1b585a51591002600480710caa48bc182800d01da3f1c30180530046030c25f84c10732047c0098a07062e282c29280ca818719547e38603137627fc50182b126fa4e3c4c840238caa180c22184b30165002632a86190c6248bc1828fc70a22008c32a86190c6248bc182800d1f8e13e400480c30b4a2b2408640c3a45e0c14076800509ca144432a836b078a0c9c4f9848d1391002627c922f060a0cec00680ed000a139428880710caa3f1c3018317231e4e3c2498009023e13043fc8a0313fe1ff44e5804b1321002630c80090dee02cc39784bf09820e642f183d1080101c60068071134a370c0b64071801a3f1c4ce81c700a601c4050c613029d01c691786030caa) (ReplayFast.packedGroup 6 0x51a051c1c71aa2033430285c3067a00143e38091854e2a82023c0e3012202d406e83650f1a3f3402380b303da4d3400a8cfb10d9011e06e804706ca1e3437180b3012202d43028831143a071c6c481ed077a2a641b4864d048246740f88d7304c2028c22d4047812202d405980dd008e183c31387930f1619ac7b28119014e02aa08ccc4f02321aa2048c0dd01220d943c58f650f2619ac0698a630fa2297a048c0910685046e2e680e481bf02d473f80de81f30d1433140dd957603e406e800b033503e607c8b470e1e037606e80c681f303745ba8345038603e2072c7730f4a476c17740dd81ca046c5a381ed01ba462208dc0e5175e2aec002811b1772048c17484fb1741046e1508a6481cb2aec08d8b470cae2ee40728a651cda048e00282b3153e02d208dc81d161637a4309833f0cae2aec0728a651cda001405a81f9277a2ee2072c2a101bd0376286850f031e019c7c78d7881b703bc12f82ac810b082c04240c9838204f4055404f8c4637d2025c0ab20aa036a023c0dd151100464d6905513a1000e442800300222e148d8804717120d943c68fcd009e012c302853b002a048c55281f1040a415459a82b70191012e0258b82809f46c402582e91705012e5528047199a2e22023c011170a04bc05980471706194c0258b6b0c0646c43598b8710c22dda025c9db154a2cd415980b3008e2e0c0fc9361170d011e0088b850b4a011a008c5d10021011e001861b10b500460088b83008e2e248d886510165011e00182cb10fe0d943cf8793067e19ac0238313056e012c527821704ae2e1a025d12703724d8c13e82a508ca046c1a84047a3622cd41b2878d0e0a00445c18aa52492417c0f8811f009e0052008c5470ada011c008804b13b5011e30885d1242a0bcc4ed40118ba200442f4877d0eb62a9496389da802311940dc80030c221744165887f04fa03f4072837f1fde0d4400886f7008e1f4c5c087670eb62a940ff92c701fd011e00182cb051e049a008c6110ba214d43af8765239a0a3c2b9400380062dac0948b85008e2e24301813f170614d405986530022174444f8b770d6646c209fc129170a2bdc09f821913b504fe09f8b7702522e140018b6b05b21dfc3ae86ff15ee1854247873709fe17442b985770bde0f4488482d4827f0ba48d8401182522e1457b8b350022276a023caf7154a0ac40018129170a188c02341298252005c5c441298166180c0948b830ca6276c5c38af70c26000c5b585370b9a227c5bb8b1b0b8a1acc578821c82532a2c0594003802e2e240018b8302520d0c5c4412982522e14097c301016504a65c18af7154a499c4ed4127a0aa2a92023c9db0c122e0c2b68b890b664b843c68fcd058607c42b78533170e172c0234123840e3ce400a411b86fe039208acf291099008601083da80ef008403b40f7804203da084c0210d1903fe01086e681e700843ca40f18042197a072c0210d21033655082a3143903268af8ce8814b3bf41f88f0481330de41ce896e812b3f6c0048306812743b48fc404b97061cac5c2401d809625ec00e809312fe2c0c025898300ea07b456e8b5117bd024e17480988097025c4ac8657009639b404c404b8096047c04b895900a24fbc0bf818f02522b146f4404b809625b4049800b0129024e04b8959067606740bf898312fe012c4b680511222153c97d80c880970084049898300a21f743368911019a25fc05287d70095033604b811512b10296028809712b2024c336898315ba1f5c164812916a21bc415987030631024e04b895901ca024c08f80a501724e52052c1f100a203343b186f9014a2544049c1f100a2024c98180cc8127025c4ac80e50672195c04940cd819a25fc4c181f124160e644b68cdf097e25da072c0cd0415012e0258128819b025c4ac80990672170c30280970f8e256204cc0991221029682a812881330a8447f4097854e23fa04ac4fd12ed024e76380b90319008604c8021054e200a010c0950042189c30580948123026c0594021814a00843c68093012a076c46b80910f1a024c99c88cf09f60ba445740918f1a0244049c77101e5024604a81db0f1a1b8c049809711ae208413081f1002a1c1404a805b012100860528bc30f1a00843b8917d0e0a024607281c6804302640108099038d00863c680cd0c0a03c407f8e1b104200845ec88ce80430254311809109f6008445740ff8542200a078c70501cb389c43a40cd91ae026604a8099012e3bec1b240a58132025c052878d0ee2053a052c365012b02940a180a5012a024c04b80f1031e238c0668d8101ca20bc2e68d84819b029407880ff11c603cc3b587a7019a0cf444c8091015a462427f85050a0e39bc073886304924ca2079c099012e465a078c0a510f2048c384876b01e222cc17488d922fa238a078c0a5001613f446140cd814a026404b88e3019a1c4c3b89196819b0294066886301e221e43bd833f01fe226446992fb1f7a1f8409780b281e3029442480f3104a234c08d811f23a603c2079c0a5012a025c42480f310f23f4c0fa880881e709640f640cd814a212405288d3012203cc412810910f202cc27d88b3017239cc868818f026604ac0664109814a03fc44c834101e103ce09f80a581fe015405281ed01e613fc052809502120a8c409880b0f56046c08f81268213029440b8869012a)) (q (ReplayFast.packedGroup 6 0x19e437782ad06da00a201bc3eb18d2107c653823b01ea00fc03f86710e46446485c8cac804700c4031803b07d600d402a840b080a31a4026823b01ea01fc33886730d3e402433f8cb318fa008c6428043211a00dc66085b71959008e1498c69004604048018c268047027c89d81bd188e008c8798c48806f102c78d9463086602a4613403180760fac02a807d080a0134031840b18d208ec07a807f0cf21bbc339867f28a615b403280350bee17e4321863b0c8221941ef80bb0182024c0808057012200c46568c7d070e09ec07d81d501e20b2c0839461006e0db46b881ef055a0964109409398d2181432186030c8209d461380330bd6213421980a8812303d411d803118fa09ec07d82cb28c20db415680db04b2508c613403185264f84118803105be22d495b407d80c600ec1f580550c8618ec320807d18d2107c653823b01ea00fc05d84f7018232b402f80dc80fb15b45ee407788f21332031c0350c06181460c85af007651a43479081181500ee02a86050c0616d460c8c691976024401d4045996631d201ac0350ada0154049804507d6018c6038c6918c6319c208804d18c202d4035c0f50c06227403e8c5d02ae058c62f830d05ca30f2031c04507d6024c01a856d00c630646068c11082201ac6078385014608d403b8c088147018c0228c190822303c01a809318220fac2b680a31812535465940a398221044607838500d630341f5856d00ef160c60d847107ae40c405180771809018e02283eb01261814321863b0c0600fc0318c93047603d403f86790dde0df462982fb0051018e02280a70822018c64b40a7807e00d4049804507d615b420f80a7047603d403f86710e4640246598c730b0652bc65040a7870a00fc1f5856d047603d403f86710e460f6204bc3eb0ada32ec60b8ca5082200fc11d80f5193a01fc1c286710e4640241eb8471197a160c63d81d52569011604980550c0a180c002809705e2001402a86050c0e00ec6068c1104fa01ac1f78c0f078a1104227843318262ff4234804501de097c33380a38356301201dc0050c0a190c30186070c820ff41fb8c99078a113c11d843304ea308c12f878302ae00ea04bcc0718c60fdc6334093806a024c302860318a1024e60c8cbb07c60246321863b0c82001405180d100be02ec060403597ba306402a8c690476325c0498c9f0c0a190c31d860318b60df401a86790dde40fc12c8032806b00d465d404d8122303c0268c06812718143018f7b012610442d6409380aa31a464b8ca700c7306401f823b04fa316c0d5806308d232b4a2a86e9184d018e60c80f500c6042202ac0cd00a9018e1fb8cba80ab037c1f5805503e21814321863b0c06181c32080630816514c60c8cbb008203d405380c1286231f411c827b113a19c433986790d3e19fc37780e523f2024c088811304b2311c62482ad02c6403c058809681cb1814a188c7d04f608e407a80e506da450415640e58d3e05bc6238605286231f462d8789059608e407a81570646325c8798c49032a477c613902b1909029e06f8063081651aa031c0df01ca018c20f408b9c2e082a031c0df0c0a180c2d78063026e1a3a031c6030c0a01542d7856d0416096476a85f70bea190c31d86070c82022c0ac943122e204740ab85a3187e05040ef9275187611ec0318101095a14b41b786c31881022e301860500aa16bc2b6820b04b2037c1f586430c7619040918c31185601040538309061a0db40ab837d00c6022c61640a785960b940538c2c8247180c30280550b5e379c06f86430c76048c188868f208e0df2091c6030c0a01542d7856d01be0fac3478157007a1814105812505960b9409180a718e5049612c86430c76180c320830906da0df404580bb00c631ea091c03d05960b9409180a718f5048e01e84bb0c0e0b2c17f82e505c2029c0018c7106de3132072c0df07d6015430286031822303c60c83850b5e305c2b680e51802519408ec6050c0e05bc0ac40e58c0a082c32186070c8202ec1ec8bff0e5205648b88f9502ae050487981951805037e60f80051832028c65d40dd8c0a181c1c784410799015602a80cd190d03463028607080a4382066c0610c0a190c303864104161de48b283cd089e050202ac6050c06302c0208c8f0b6a16bc20583eb0ada322464680550002227405ac6710e46364a02ac0f50c8618ec3208bf300aa324408e847102d2458a053c23904f6531444e40a387fa327a048c041007e318202ac05d28ed011e30380b2800b029c0238005024a00245254005800a011c3018f73008e194c0714005800a0154051809080ab028c322863d00aa02d48db80cd014e292a066c645008e015405a85c10c7a46dc06684fb09fa0a8c52f80d114b90336322863d00aa02d48db85c10546296a053c2a10009015602a80a30c8a049452581ff16e617349be9243055e17b4159875701ca2cc202ac5c500aa2e7c00280550b8a028c0fc88a3054e2db202ac055008d028e004804681334e24055404781ba011c05a83650f1a1d6c3b880a3025a071c30592851f4a2acc04c894f18b1028e06e80df008f037402380a306ca1e347e680a7002a07c492482c90586047c2f78005019a195c19d8867033a063c5a240cd86ca1e4c335878d0ee203342e68df7054e16e421b8b68819b4bec5a240a7808e18142e082e917b2) (q (ReplayFast.packedGroup 6 0x2bba021c1db1bc6416c9188a39165217bc42140419f7600fc020803d03b6010c51c82a1137d010e000833b0d52047c0d180b317b211442164041909a00fe01f81db0c4601040828043061a486c110800b000a0f14253901880873eec01f80b2808300fc02090f10165010601f81db0c46486c2da804e807f00fc32b8339007a0d943c68fcd0086219c08f81db00822ca2021c001007e195c19c81a304ce0412020c83d238d00fe0008f6a807b0d943c58f65007a02ac40384ff26e2071a01ec00509c6124c02c81c680771394002403986ca1e343ad80b7248500de24484ff009100d61b2878b1eca1e4c335860b238a37dc9e7834f069a03fa018c3650f1a1c1482f870d287900a619d81c71a5207b2011c613069204c4828864f0a720b4a010cd91063d007e2a3808880030004321860700a6008c01080010bea3f44000801f02e604ea011c021000218ec01184170a62011a011c0010c86181c029800102e2323a010c0011ca6000400f80730002190c303806c803f011c00f863b0a61007e0008cbf082e323a000c603006a00dc014856d0042008c30286430c8200c41058de704b2385c00f81d3007603d40008c7904f6315c36490090dd619c4156836d007e0fac2da8cb4800303d432086430c0a082c70b81d3003e09646f3856d0c76181c020800106da00e403f8081007a055c09a8c2d018201c42ce8581186500e6338867920121bbc62b82ad04f231b2000c041000a180c32086430c0a082c70b81d3003e09c43bc8de70ada00fc338900918ae0004a3780388083181430183eb0b6a398a01fc60700fe020401e8157026a51b201dc0370c82190c30280310416385c0e982710c0600d4014856d0042008c60a8c090bce315c60c8c1b0d9e16d42c0872d07d600fa01ac037005215b401080230c0a190c3018641006a082c138803b182a30642da804100860f8c608404387320f4420d404187d618143bc8607181e5144a2a94711822305c6098433223240c439f88cb180900ee32086430c0a082c13887790c06181c11c8c7918fa16d401c815702b230b40b48c7a807315b401c8c73289a19c4391845f07c631d201cc6050c0e02e4a384037806e00c40ef916500ba018401c86050416096483f80290042008c301803b047231e46108c73185a31f48a7843f07f608344288c7502d2179c2c08cbc8077008c018907f03be459403080390c0a082c12c80290c0600ea01bc03120fe008c0ef916500c2017401c86050416096401480210c0600dc01dcc1517fa303c2f3914f087e306460d820d0b02304201bc64108ba18143038037184a326c19383eb018900de2b685e7006e327c6398ca10b3a160464c40378ada01a433886730e4619fc22f914f184e30a42c08c228063180c0108035005215b401186050c86190401b803b182a30242f38cb31832306c36785b50062160439683eb04ea00fe608911908be51e201dc0290c06008401a80370ada008c30286430c8203d401d8c790bce31f463f85b5006216041f5827518ea452c3388723213a117c63b945518e500ee0148603004200d401b803f0ada008c3028cb30d8e402433f8671113a0fac01d85b5196a024c0349449193d00de2b680210046301c62e8c650b3a179c6318c690b0231aa01ac035180e08e462e403584761e5a018c0290ada181430185b507d600c4010856d0bce00d46038c5d18d616742c08c62806b03f430286030bd61e7c337827d08ca06e40798c09007e03da018c0210046305463c8c6501ea08e42438cb28053008c30186050b5e32d42f385db1981008601186050c86180c3208215004216bc9168c19196a00a40188c6904da08ec2f58997132a179c2c740318c0a190c32081dd011500a63028259041631a412d8c848043008c0188035007600a40118037004100ee01186050c060fac2da8fd4806f1814105856d006e160c65a8ca718d208ec9d840378c061814019836d041615b401b85e718d608ec01f82d7195100de65b8ca318ca09fc11d803f00ae19c433c87230dde446406d8cab28aa3092010c6030c0a00d4014820b0ada008c01d85830b6a00dc1f58021194500ee7ea841d000900de026856d0c0a17dc2fa86030b3216d41f585e719523284635845f217e015a01ac0230b12165465a85e7198100a60118029006330642c18c1b0bce3052014c0230052328c65385830bce32a2014c56d0046190c32080350b0632d47ea8005083a00a413a8c6928aa00fc02b8031195900d612c856d004618142fb85f50c0616642da83eb006a00842f38ca10082117c392872d0cfe19ec8a780571852030c635402181ea180c65b8c9b04fe11c48b1802102ae322c18682df05ca32540da8c44806b190c320802904ea515401a8c65195600fc7908056806b179c6358caf007e015c018d0bf213900a60309476804717d4011847700ed008e01d80550c0a180c0118cbb18ce102c04b85ae8047018c01d80550062008c01b8411009a00a41f580650ce21c8c804804307d608ec65980451b2631ca014c055007600d40318031004600dc208804d07d600a40f2901300ca19c43918c891b26321a032c24500ae312a014c3eb005219c403583eb00af08ec31440298c861904136841107d61c8c02180291902364c641404387d6318c6c98c6080530fac3028603047603d413c825b00fe) (ReplayFast.packedGroup 6 0x7c174801f0b82009c01f8016804f135400f8623004e0ebc34a83c10062155443280528063007c2e0856525ba17ec43281d71abd009e3c3801f0b82188c047803f062237040f8801f0b820d943c9866b0f1a3f343109153008a082442f8f31008212242ab8055055e0b0c6fb81c68047008c00f80270e0200f43108a59022d009e38080268047007c8c1801f0046009e043803c8047007c00a932510ca008c01e8dc11fc21b42011d183003f00c40118bc3004e00c400f804b038e00dc5b0404b804e00c40118dc3009600dc05e80ea809702f4055403786ca1e343828fcd249201a441e4027802200c46e183650f163d943c9866b0f1a3f340f6804b01921f4400f81c7274e29fa011c0311b86008c018802702162132013c01f006e0044018802300b62d843118089067e009c5fa86bd231100de1b2878b1eca00dc0354027831e019c3e78761004e45442ff882f0456166a01bc3650f163d943c9866b26e237dc01b806480d7182c00f8623114e471427f91891121019600f806a80b7007c5948349056a17c40388bf48097007c1508a448063188c01980110062007c1538aa8806300c41b2878d1f9a012c8e980308097047c68e82c88063004415383650f163d943c9866b003e2e445bd8def1bee4dc436c8b8a8053026c0194011802200a4016809b00790046008851103da004428880b30062007c02589cf15d2004400f85211f7623e2025c0110a2202cc025801503e200c400883650f1a3f3482a8a68809700c400886230b821c041de806f000a1fec27187ea8063188c014803100960ba42e08701077a01bc01e92030b66187c52c404ba7ea0042018c01f135500a6086801180520d943c58f650f1a1c147e6801f0c4600444d5803113be00cc19e860b01f2273c3bd8a19141d00c600f801100620cec32b8867141d00460188dc3002200c4014803585d22f1a008c02906ca1e347e68035002a07c4008853b00aa0abc1618d14802300d400a80110073063c0254011802a07c41b2878d1f9a004401c925880970cdc8249102806b016c68a83650f1a3f3401a81f120aa09544e24035806200d401880290c160a8c4e281172362132c3c388ee806b0d943c58f650f1a1c147e6898b00e62622018c3650f1a3f3400f8623140e00d4032939f0062012a032c035003e281c05583650f1a3f3400a81f10096254416440358ffe0d943c58f650f2619ac1b6860b141600d412c9371238a37dc0dc827d01fd00d600f8a0701560d943c68fcd03da035482a803183e2045c0594029802e00a401a80310156264c4de80d506b20d2409c87071cf6282a018c33b0c46195c1c0830d1f7622a41ac8031237604140f88c4f137100c685d8030805300a401ac259006900a600b801f005202ac0328a06805300a403b8115004501de32b833326ba04140f88c4f10ce270201ac01706da370c3ff89bd006a282a032c9bd023202ca01cc3650f163d949288968803f00e4005801e80730d0c01c83650f1a1d6c03e806500fe02042a484b5003e152c27e878b1eca1e4c335877104b2182c2f981d901162d3c43780771665022e3bd833f01134f04342408189fa01f41b2878d1f9a17bc29b8b4f25f6047c0a5407f807213f403e810500fa0d943c6875b00ca07c49218bc3169d019601c807d00f213f403283650f1a182c3c58f650ee23d248e2831505dd01965be82a713f100e603e801f00ca01fc5a48bc10b9a44bc01c800280ff182c1b2878f003e0cd415b811b1781019603e8065056e230402a406580fa019473f93ed06ca1e347e68705003e02cc6e1800300ca0cf407c406586ca1e343c9866b00ca071a03ec01f12620d943c6875b025a07c43b881c7003e14dc7cc9284803f0d943c68771003e17349e68ae11119007e00f814d1331007e00f83650f1a05dc3fb401f86ca1e2c7b287930cd64c3c27f85e90912007c8d180d280ef182c9e68df7238a0bbc15581b908ca149a039c0f9261218fc9f94071a5d22494347406d80da2b7c039807116c639740e1807680e318b4038407380ee038c5fc836d00e60284595407380e62e4a03bca8105422842039c81d16c62fe456f8503234637a4244833b067e139c700406d858e2f3c27e806d17c101c607181ec80db2fb426084bf2856047c56f806d0de241645b18337031e46243b0847f1aa60e3c15e824f1dca0cbc0578bbc80db2b7c381862d27de140c5b1817f100e498c5c9406b80d61734305818b169a144c54a406b8b9a182c28984fb0d122c42034c10320a901963b8875b0a6e0d8494240018002287a031c001119101860008f9080bb00041ba40598002338a02bc00125c50156000928e80a700046b9404f8002150a026c0011a8d01260008fd8808f00040f540458002078a021c0010c010106002856312ea029429e853b228500fe0008bd8807b3eec01e8005002e00fc0e3805109d218ac3c9866b1bee3e246e78098807f00c40f8875520ba0b2201ed34d004500c60118015006202fc58a9405147500c601180b30002005c08780148047005c002803d007e010402281db12e20cec0118935121e378c08f92fb12fa00c44a1402383b625c40ed8fc50f1a1e2c37d8f650e0a02cc2888043162e0ac46f18023023e4bec5a940438c160484021404583b6010401f803d1b86486c7e2878d1f9a1d5482c8de303da)))) (q (q (ReplayFast.packedGroup 5 0x47c04d82c50dee1d7c29b84bf073227d42a840018136082c01a84c1005212fc004862110ca000401280430dba0e442a28049008a4a342d88d171a29011601a80290012009438080ab09f63a1c15389a48087188402289fd0085011601484bf0002014405584c100be188401d8043057235b41df80450132161c7844025898200a425f809b07322194000811f004a173c0c78cc70a9233b44c44001a85e086c2038000804b026c26084bf00be00d4105811f0c42173c07684f109ea354c1c793c5009e011c38084490882176c2d88025129a00ec4c94035805212fc310865310b6399401a8afd0b0d00d604d80290ca6082c260812b097e1884661805f0732002408f870100b24a2c01a809d013e035c898804d101a20b46cc8828809b069415f87e4806b0eb46b6804c805300d4014404b8082331c0554035897e012c93c80351e3213ba01ac4c1013600441cc80350266012c93c838d1ade1c04277804f2371012e04d8011073200d4260812b000e13fc025807b009e257403f404b8982370c08f839901360054003808700fa4cb201ac007006a01bc1e9806a80370c3404240118fae063c19b819f01c6370c00d8337015a13c4282804b0a0e0042025c4f1015a038c6e1870f0a0a2ef419f8015031e0cdc19785fd0bfe0adc27a84f108463c640258e6b26460a4c2d1807e80970cdc197832d038a475a00bc017058901161d483ad094d00fe6d8830e807b0edc4ab40058c7200740028f751a6a2a5c78640059e1618e400e8f0d0a562be400284c71e0900161f98004806f124c002401f802a007c003800b00a613f403a8066803f0ba4033800b09fa014a009c013007d005e15982b1006d005600b8015008a01b40e3801f009600f41a281c309fa0192036c62d0165001e003806c8113001c4ea4085800e021200ec0070039021e00380d88107001c0414081800e0f2a03fc007030d01f600385ea80ef001c4ad4073800e031a038c00715fd01be00388da80d7001c4254069800e2cea033c007158d01960038bd480b7001c5bf4055800e2aba029c00715a1012e0038b96808b001c5f34041800e29f201fc007164900f60038b668073001c5244037800e2bca01ac00710f500c600389fa804f001c5154023800e281200fc079002f002c00ac007150a0a840038a168023502c0734007804602cc003801f1b8600d400b400780220a840088007174e0522003c015003e0d943c58f650f2619ac3058011054e15c48e28df7067e12246f48a550b4e001c9dc4015804e0d943c58f650f2619ac3058011000a0a8400a82a7238a1f546e78a4c802b007c00a81f1038e492401c8a46804f) (ReplayFast.packedGroup 4 0x130408f80191c1a001c0008fbb0022032c00b800d00fd00a600d80191b86129a00dcfbb00120004186801a804b020c04083490111006e00d8f0a802702ac00980408037002400780190b69003e260934d097e00247dd800f003200042af8561003603a401e8005061600fa00dc009003200042448077085a0c3c002400fa69a00247dd801d0032006c0008025001e0c3c253934d00ee00a2007c00900320094000923f1fe601dc2538fbb0036003a014ce151e12058472d400f803a003c1868144804b3eec0048001135e002400c801b1f764ddc00e800106c60c3c038928d1571006e00d800102223eec0cb913509e1006e25f83bd0002006c7dd90f48037033c0dd800b24f500660008ef9001200b48c185af001200047dd801a8013130400c8619000200947dd85e3097e00bc00086191f76178c012801900121f6ca158029060e025404687990c7a015c2d8886b00c216246b1800b06c6342c07690931de23a2401d81c0805300047dd8653012900967dd8619001200042f184bf080e0c1c3cc401980323eec8c1861900020fa200ccfbb0c32000470985a50a76032c31e863f09824a7c2b2802b003100060128133000200941e184c2804b13040958001097e0ec443286d08003026c01480010012103a000c0010a6e071c00085ef0982)) (q (ReplayFast.packedGroup 3 0x4d840f88020801b0044034800d054600e2006c2e9000e01d400a400b804613f40184009800202ca002c4fd00b50006005800f0416002c0048019001a00040078489000a10b400d8017000e004c1cc84c3023e0afc29b8014803700dc0204017806e02aa002cfbb001600142604013806e004a002d1950002002418784bf001e00440068489000e006408f80370096001403883630b5a18742f1818115590036006801b0012003c00c800100163eec00b88e5097e018c2278f75095e0cec00e8011034643d4070871700ba009458440178012003c0058032801b0024014800b001a01541518026801b002400784bf0732) (q (ReplayFast.packedGroup 1 0x2cc9f880050c5e000a003c0010166470c0014005800639940044003800201e40018007054e002a001c003000a001e006801500e6007c17482b3000e) (ReplayFast.packedGroup 0 0x70002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33149 : (runProg 6 (evenMask 217) (s33149,get4 s33149 0) p33149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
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
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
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
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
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
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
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
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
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
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h52 h56 h63 h64 h78 h80 h84 h90 h107 h108 h109 h117 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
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
  have u88 := (R u24 Z1182 24)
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
  have good : Claims4 f s33149 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4162 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z885,(R Z5152 u84 84),Z885,Z885⟩,⟨(R Z1839 u52 52),Z5962,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u125 125),(R Z7195 u80 80),(R (R u121 (R Z2964 u105 105) 121) u125 125),(R (R u121 (R Z2964 u105 105) 121) u125 125)⟩⟩,⟨⟨Z166,Z4430,Z166,Z166⟩,⟨(R u7 Z1141 7),Z5301,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z6462,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3375,(R Z7502 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z364 71),(R Z4768 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1427,Z5443,Z1427,Z1427⟩,⟨(R (R Z2423 u43 43) u45 45),(R Z6786 u80 80),(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,⟨Z3579,(R (R Z7750 u28 28) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R Z620 u14 14),Z4896,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5610,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2645,Z6920,Z2645,Z2645⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4239 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,(R Z5198 u90 90),Z942,Z942⟩,⟨(R Z1869 u108 108),Z6050,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7265,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4473,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u56 (R u24 Z1195 24) 56),(R Z5340 u90 90),(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,⟨Z2069,Z6626,Z2069,Z2069⟩,⟨Z3424,(R (R Z7562 u52 52) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z456,(R Z4793 u90 90),Z456,Z456⟩,⟨Z1475,Z5489,Z1475,Z1475⟩,⟨(R u46 Z2467 46),Z6813,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3641,(R Z7789 u52 52),Z3641,Z3641⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5075 u84 84) u90 90),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1729,Z5661,Z1729,Z1729⟩,⟨Z2664,(R Z6993 u28 28),Z2664,Z2664⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4297 u90 90) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,Z5225,Z1032,Z1032⟩,⟨Z1951,Z6198,Z1951,Z1951⟩,⟨(R u126 Z3204 126),(R Z7341 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4582,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1282 u90 90),(R Z5367 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R Z2185 u105 105) u108 108) u110 110),(R Z6710 u52 52),(R (R (R Z2185 u105 105) u108 108) u110 110),(R (R (R Z2185 u105 105) u108 108) u110 110)⟩,⟨Z3489,Z7613,Z3489,Z3489⟩⟩,⟨⟨(R Z518 u43 43),Z4819,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1554,Z5525,Z1554,Z1554⟩,⟨(R u121 Z2547 121),Z6857,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3696,(R Z7825 u52 52),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5098 u84 84) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,(R Z5713 u117 117),Z1757,Z1757⟩,⟨(R u126 Z2815 126),(R Z7049 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3993⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4362,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5252,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z6370,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3322,(R (R Z7457 u80 80) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z330 71),(R Z4714 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1373,(R (R Z5408 u90 90) u117 117),Z1373,Z1373⟩,⟨Z2258,(R Z6749 u80 80),Z2258,Z2258⟩,⟨Z3527,(R Z7676 u52 52),Z3527,Z3527⟩⟩,⟨⟨Z553,Z4843,Z553,Z553⟩,⟨Z1600,(R Z5573 u117 117),Z1600,Z1600⟩,⟨Z2605,(R Z6886 u80 80),Z2605,Z2605⟩,Z3782⟩,⟨⟨(R u65 Z845 65),(R (R Z5123 u84 84) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1796 107),Z5777,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7143 u52 52),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4183 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5173 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1848,Z5978,Z1848,Z1848⟩,⟨Z3018,(R Z7217 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z189,Z4442,Z189,Z189⟩,⟨(R u7 Z1148 7),(R Z5315 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,(R Z6542 u28 28),Z2030,Z2030⟩,⟨Z3382,(R Z7522 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z389 1),Z4772,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5450 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2432 107),Z6794,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3594,(R (R Z7759 u28 28) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u109 (R u78 Z629 78) 109),(R Z5059 u84 84),(R u109 (R u78 Z629 78) 109),(R u109 (R u78 Z629 78) 109)⟩,⟨(R u1 Z1668 1),Z5615,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2649,(R (R Z6942 u80 80) u108 108),Z2649,Z2649⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4260 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,(R (R Z5204 u90 90) u117 117),Z958,Z958⟩,⟨(R Z1895 u45 45),Z6098,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7274 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z270,Z4494,Z270,Z270⟩,⟨(R u56 (R u24 Z1201 24) 56),(R Z5346 u90 90),(R u56 (R u24 Z1201 24) 56),(R u56 (R u24 Z1201 24) 56)⟩,⟨Z2078,Z6650,Z2078,Z2078⟩,⟨Z3430,(R Z7589 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z470,Z4799,Z470,Z470⟩,⟨(R Z1495 u125 125),(R Z5495 u117 117),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6825 u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3647,(R Z7796 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5081 u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1740,Z5670,Z1740,Z1740⟩,⟨Z2700,(R Z7000 u28 28),Z2700,Z2700⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4307 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1051,Z5233,Z1051,Z1051⟩,⟨Z1957,(R Z6286 u52 52),Z1957,Z1957⟩,⟨(R u63 Z3230 63),(R (R Z7393 u52 52) u108 108),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4652,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5375 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2234 107),Z6717,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3501,(R Z7623 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u107 Z526 107),Z4824,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u63 Z1566 63),Z5532,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6863,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3732,(R Z7835 u52 52),Z3732,Z3732⟩⟩,⟨⟨Z777,(R Z5104 u84 84),Z777,Z777⟩,⟨Z1761,(R Z5734 u117 117),Z1761,Z1761⟩,⟨Z2825,(R (R Z7080 u52 52) u80 80),Z2825,Z2825⟩,Z3999⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4371,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,Z5261,Z1121,Z1121⟩,⟨(R u7 Z1990 7),(R Z6394 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3333,(R (R Z7466 u52 52) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z334,(R (R Z4752 u84 84) u90 90),Z334,Z334⟩,⟨Z1378,Z5420,Z1378,Z1378⟩,⟨Z2262,Z6755,Z2262,Z2262⟩,⟨Z3546,(R Z7684 u108 108),Z3546,Z3546⟩⟩,⟨⟨Z561,Z4852,Z561,Z561⟩,⟨(R Z1604 u127 127),Z5587,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2611,(R Z6891 u28 28),Z2611,Z2611⟩,Z3787⟩,⟨⟨(R u65 Z853 65),(R Z5131 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,Z5838,Z1814,Z1814⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7155,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,(R Z4135 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4198,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z915 u90 90),(R Z5181 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1856,Z6002,Z1856,Z1856⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7248 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z194,Z4450,Z194,Z194⟩,⟨(R u71 Z1171 71),(R Z5321 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2044 56),(R Z6566 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3388,Z7532,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z415 65),Z4782,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5458,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2454,Z6800,Z2454,Z2454⟩,⟨Z3613,Z7769,Z3613,Z3613⟩⟩,⟨⟨(R u109 Z641 109),(R Z5063 u84 84),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u65 Z1695 65),(R Z5639 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2656,(R Z6957 u52 52),Z2656,Z2656⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4268 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),Z5210,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1920 u117 117),Z6138,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z3118 u108 108),(R Z7283 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z289,Z4546,Z289,Z289⟩,⟨(R u57 Z1239 57),(R Z5352 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2082 u120 120),(R Z6674 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3446,(R (R Z7593 u28 28) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z481,Z4803,Z481,Z481⟩,⟨(R Z1499 u125 125),Z5509,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z6843 u28 28),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3658,(R Z7801 u52 52),Z3658,Z3658⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5086 u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,(R Z5694 u117 117),Z1746,Z1746⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7012 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3923⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4316,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u117 117),Z5240,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1966,(R Z6318 u80 80),Z1966,Z1966⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7416 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4666,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),(R Z5380 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u108 108),Z6724,(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108)⟩,⟨Z3509,(R Z7629 u108 108),Z3509,Z3509⟩⟩,⟨⟨(R u107 Z535 107),Z4831,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1574,Z5544,Z1574,Z1574⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6870 u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3756,(R Z7843 u108 108),Z3756,Z3756⟩⟩,⟨⟨Z783,(R Z5110 u84 84),Z783,Z783⟩,⟨Z1765,(R Z5743 u117 117),Z1765,Z1765⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7097 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z4024⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4382,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u88 88),Z5271,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u7 Z1996 7),Z6414,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3351,(R (R Z7481 u52 52) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z338 7),(R Z4756 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1387,(R Z5427 u117 117),Z1387,Z1387⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z6760 u108 108),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨Z3563,(R (R Z7737 u28 28) u108 108),Z3563,Z3563⟩⟩,⟨⟨Z580,Z4862,Z580,Z580⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5593,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),Z6895,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3803⟩,⟨⟨Z864,(R Z5136 u84 84),Z864,Z864⟩,⟨Z1822,Z5845,Z1822,Z1822⟩,⟨(R u57 Z2947 57),(R Z7167 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4226,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,(R Z5193 u90 90),Z926,Z926⟩,⟨(R Z1865 u108 108),(R Z6022 u52 52),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7255 u28 28) u52 52),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4463,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u24 Z1187 24),(R Z5328 u90 90),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2057,Z6602,Z2057,Z2057⟩,⟨Z3415,(R Z7550 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z427 65),(R Z4787 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5468,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2459,Z6806,Z2459,Z2459⟩,⟨Z3620,(R Z7778 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z5069 u84 84) u117 117),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1712,Z5653,Z1712,Z1712⟩,⟨Z2660,Z6973,Z2660,Z2660⟩,Z3866⟩⟩,⟨⟨⟨Z35,(R Z4287 u90 90),Z35,Z35⟩,⟨(R u24 Z976 24),Z5216,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1928,Z6166,Z1928,Z1928⟩,⟨(R Z3123 u108 108),(R (R Z7288 u52 52) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u78 Z293 78),Z4568,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u121 Z1276 121),(R (R Z5359 u90 90) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2149 46),(R Z6690 u108 108),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3471,(R Z7601 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z499,Z4811,Z499,Z499⟩,⟨(R u126 Z1541 126),Z5515,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2518 57),(R Z6852 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3670,(R Z7812 u108 108),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z725 7),(R Z5091 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1753,(R Z5703 u117 117),Z1753,Z1753⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7031 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4332,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z5245,Z1076,Z1076⟩,⟨(R Z1974 u110 110),(R Z6338 u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7444 u28 28) u80 80),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4687,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1368,(R Z5401 u90 90),Z1368,Z1368⟩,⟨Z2254,(R Z6733 u80 80),Z2254,Z2254⟩,⟨Z3519,Z7657,Z3519,Z3519⟩⟩,⟨⟨Z547,Z4836,Z547,Z547⟩,⟨Z1584,Z5566,Z1584,Z1584⟩,⟨Z2592,(R (R Z6879 u52 52) u108 108),Z2592,Z2592⟩,⟨Z3775,(R (R Z7849 u52 52) u108 108),Z3775,Z3775⟩⟩,⟨⟨(R u1 Z819 1),(R Z5116 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1789 u43 43),Z5769,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u63 Z2836 63),(R Z7116 u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4035 u117 117)⟩⟩,⟨⟨⟨Z161,Z4415,Z161,Z161⟩,⟨(R u24 (R u7 Z1132 7) 24),Z5292,(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R u71 Z2012 71),Z6430,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3357,(R Z7491 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R Z4762 u84 84),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨Z1391,Z5436,Z1391,Z1391⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6780 u80 80),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3570,(R Z7743 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4883,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R Z1654 u88 88),Z5601,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2640,(R Z6899 u52 52),Z2640,Z2640⟩,Z3823⟩,⟨⟨Z879,(R (R Z5144 u84 84) u117 117),Z879,Z879⟩,⟨Z1829,(R Z5858 u117 117),Z1829,Z1829⟩,⟨(R u121 Z2953 121),(R Z7188 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4149 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4175 u84 84) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z887,(R (R Z5153 u84 84) u117 117),Z887,Z887⟩,⟨(R Z1844 u52 52),Z5966,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7198 u80 80) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z182,Z4431,Z182,Z182⟩,⟨(R u7 Z1143 7),Z5305,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),Z6466,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3376,Z7503,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z367 71),Z4769,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1430,Z5444,Z1430,Z1430⟩,⟨(R u109 (R u107 Z2428 107) 109),(R Z6788 u80 80),(R u109 (R u107 Z2428 107) 109),(R u109 (R u107 Z2428 107) 109)⟩,⟨Z3589,(R Z7751 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z4899 u117 117),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1659,Z5611,Z1659,Z1659⟩,⟨Z2646,Z6926,Z2646,Z2646⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4246,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z943,(R Z5201 u90 90),Z943,Z943⟩,⟨Z1871,Z6074,Z1871,Z1871⟩,⟨Z3071,(R Z7268 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z247,Z4486,Z247,Z247⟩,⟨(R u56 (R u24 Z1197 24) 56),(R Z5341 u90 90),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨Z2071,Z6634,Z2071,Z2071⟩,⟨Z3425,(R Z7563 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R Z461 u14 14),(R Z4794 u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1476,(R Z5490 u117 117),Z1476,Z1476⟩,⟨Z2472,(R Z6814 u108 108),Z2472,Z2472⟩,⟨Z3642,Z7790,Z3642,Z3642⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R (R Z5076 u84 84) u90 90),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1734,Z5665,Z1734,Z1734⟩,⟨Z2665,(R Z6995 u28 28),Z2665,Z2665⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4298 u90 90) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,Z5228,Z1044,Z1044⟩,⟨Z1953,Z6206,Z1953,Z1953⟩,⟨(R u126 Z3206 126),(R (R Z7358 u28 28) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4583,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5368 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2187 u105 105) u110 110),Z6713,(R (R Z2187 u105 105) u110 110),(R (R Z2187 u105 105) u110 110)⟩,⟨Z3491,(R Z7614 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R Z519 u43 43),Z4820,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1556,Z5526,Z1556,Z1556⟩,⟨(R u121 Z2548 121),Z6858,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3725,(R (R Z7828 u52 52) u108 108),Z3725,Z3725⟩⟩,⟨⟨(R u71 Z749 71),(R Z5100 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,Z5715,Z1758,Z1758⟩,⟨(R u126 Z2816 126),(R Z7051 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3995⟩⟩,⟨⟨⟨Z88,Z4363,Z88,Z88⟩,⟨Z1108,(R Z5254 u117 117),Z1108,Z1108⟩,⟨(R u7 Z1984 7),Z6374,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3323,(R (R Z7459 u52 52) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z331 71),(R Z4715 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1374,(R Z5410 u90 90),Z1374,Z1374⟩,⟨Z2259,Z6750,Z2259,Z2259⟩,⟨Z3528,(R Z7678 u108 108),Z3528,Z3528⟩⟩,⟨⟨Z555,(R Z4845 u117 117),Z555,Z555⟩,⟨(R Z1601 u127 127),Z5575,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2607,Z6887,Z2607,Z2607⟩,Z3783⟩,⟨⟨(R u65 Z847 65),(R Z5125 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1799 107),(R Z5779 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7147,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4191 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5174 u84 84) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1850,(R Z5990 u28 28),Z1850,Z1850⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7220,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z190 u84 84),Z4443,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1149 7),(R Z5316 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2036 56),(R Z6550 u28 28),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3384,(R (R Z7529 u28 28) u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z392 1),Z4774,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1443 u90 90),Z5452,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2434 107),(R Z6796 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3596,(R (R Z7761 u28 28) u52 52),Z3596,Z3596⟩⟩,⟨⟨(R u78 Z631 78),(R Z5060 u84 84),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u1 Z1672 1),Z5632,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,(R (R Z6944 u52 52) u80 80),Z2651,Z2651⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4263 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R Z5206 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1897 u45 45),Z6102,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7275,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z271 u14 14),Z4506,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u56 (R u24 Z1202 24) 56),(R Z5347 u90 90),(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨(R Z2079 u120 120),Z6654,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3441,(R Z7590 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z473 78),Z4800,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1496 u125 125),Z5497,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z6828,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3649,Z7797,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5082 u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1741,Z5687,Z1741,Z1741⟩,⟨Z2706,(R Z7005 u108 108),Z2706,Z2706⟩,Z3895⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4308 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1054,Z5235,Z1054,Z1054⟩,⟨Z1960,(R Z6294 u80 80),Z1960,Z1960⟩,⟨(R u63 Z3231 63),(R Z7398 u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4654,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,(R Z5376 u90 90),Z1341,Z1341⟩,⟨(R u107 Z2235 107),Z6718,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3503,Z7626,Z3503,Z3503⟩⟩,⟨⟨(R u107 Z529 107),Z4826,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u63 Z1568 63),Z5535,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6864,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3750,(R Z7837 u108 108),Z3750,Z3750⟩⟩,⟨⟨(R Z779 u14 14),(R Z5105 u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1762,Z5736,Z1762,Z1762⟩,⟨(R u56 Z2826 56),Z7083,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4004⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4372,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1123 u88 88),Z5262,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u7 Z1992 7),Z6398,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3335,(R (R Z7470 u80 80) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z335 7),(R Z4753 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1379,Z5421,Z1379,Z1379⟩,⟨(R Z2264 u43 43),Z6756,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3547,(R Z7733 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z564,Z4853,Z564,Z564⟩,⟨(R Z1605 u127 127),Z5588,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2612,Z6892,Z2612,Z2612⟩,Z3789⟩,⟨⟨(R u65 Z854 65),(R Z5132 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R Z5839 u117 117),Z1818,Z1818⟩,⟨(R u57 Z2939 57),(R Z7156 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4199,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5183 u84 84) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1857,Z6006,Z1857,Z1857⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7250 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4454 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5323 u90 90) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2047 56),Z6574,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3390,Z7534,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z418 65),(R Z4784 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R Z5460 u117 117),Z1447,Z1447⟩,⟨(R u46 Z2455 46),Z6801,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3615,Z7771,Z3615,Z3615⟩⟩,⟨⟨(R u109 Z644 109),(R Z5066 u84 84),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1698 65),Z5641,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,Z6959,Z2657,Z2657⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4274 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,Z5211,Z969,Z969⟩,⟨Z1924,Z6142,Z1924,Z1924⟩,⟨Z3119,(R Z7285 u52 52),Z3119,Z3119⟩⟩,⟨⟨(R u78 Z290 78),Z4547,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u57 Z1242 57),(R Z5353 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,Z6678,Z2136,Z2136⟩,⟨Z3447,(R Z7594 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u78 Z484 78),Z4806,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u126 Z1530 126),Z5510,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2507,(R (R Z6844 u28 28) u108 108),Z2507,Z2507⟩,⟨Z3661,Z7802,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z720 7),(R Z5088 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1749,Z5696,Z1749,Z1749⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7020 u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3967⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4317,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1073 u117 117),Z5241,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1969,(R Z6322 u80 80),Z1969,Z1969⟩,⟨(R u126 Z3302 126),(R (R Z7419 u80 80) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4667,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),(R Z5397 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u108 108),Z6725,(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108)⟩,⟨Z3512,(R Z7643 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u107 Z538 107),Z4832,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1580,Z5545,Z1580,Z1580⟩,⟨Z2587,(R Z6874 u108 108),Z2587,Z2587⟩,⟨Z3757,(R (R Z7844 u52 52) u108 108),Z3757,Z3757⟩⟩,⟨⟨Z811,(R (R Z5111 u84 84) u117 117),Z811,Z811⟩,⟨Z1771,Z5745,Z1771,Z1771⟩,⟨(R u56 Z2831 56),Z7098,(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z4030⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4396,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1127,Z5272,Z1127,Z1127⟩,⟨(R u7 Z1997 7),Z6418,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3352,(R (R Z7483 u80 80) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z339 7),(R Z4757 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1388,Z5429,Z1388,Z1388⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z6762 u52 52),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3564,(R Z7740 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z586,Z4863,Z586,Z586⟩,⟨Z1633,(R Z5594 u117 117),Z1633,Z1633⟩,⟨(R Z2635 u52 52),Z6896,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3805⟩,⟨⟨Z873,(R Z5138 u84 84),Z873,Z873⟩,⟨Z1823,(R Z5848 u117 117),Z1823,Z1823⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7168 u52 52) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4145 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4227,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R Z5195 u90 90),Z935,Z935⟩,⟨(R Z1866 u108 108),Z6026,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z3048 121),Z7258,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4464,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u56 (R u24 Z1189 24) 56),(R Z5330 u90 90),(R u56 (R u24 Z1189 24) 56),(R u56 (R u24 Z1189 24) 56)⟩,⟨Z2058,Z6610,Z2058,Z2058⟩,⟨Z3417,(R Z7553 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z430 65),(R Z4788 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5469 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2461,(R Z6808 u28 28),Z2461,Z2461⟩,⟨Z3633,(R Z7780 u52 52),Z3633,Z3633⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z5071 u84 84),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1723,Z5656,Z1723,Z1723⟩,⟨Z2661,Z6979,Z2661,Z2661⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4288 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z982 24),(R Z5218 u117 117),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1931,(R Z6174 u80 80),Z1931,Z1931⟩,⟨(R u126 Z3200 126),(R Z7292 u52 52),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z296,Z4570,Z296,Z296⟩,⟨(R u121 Z1277 121),(R Z5361 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,(R (R Z6694 u52 52) u108 108),Z2151,Z2151⟩,⟨Z3472,(R Z7603 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z514,Z4813,Z514,Z514⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5519,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u121 Z2535 121),(R Z6854 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3689,(R (R Z7813 u52 52) u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z742 71),(R Z5092 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1754,Z5710,Z1754,Z1754⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7032 u52 52) u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3983⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4342,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1077 24),Z5247,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z1975 u110 110),(R (R Z6342 u52 52) u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3317,(R (R Z7448 u28 28) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z327 71),Z4688,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1369,(R Z5403 u90 90),Z1369,Z1369⟩,⟨Z2255,Z6741,Z2255,Z2255⟩,⟨Z3521,Z7660,Z3521,Z3521⟩⟩,⟨⟨Z548,Z4838,Z548,Z548⟩,⟨Z1585,Z5567,Z1585,Z1585⟩,⟨Z2596,(R Z6880 u108 108),Z2596,Z2596⟩,⟨Z3776,(R (R Z7851 u52 52) u108 108),Z3776,Z3776⟩⟩,⟨⟨(R u1 Z823 1),(R Z5117 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1790 u43 43),(R Z5770 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7128 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4036 u117 117)⟩⟩,⟨⟨⟨Z162,Z4416,Z162,Z162⟩,⟨(R u24 (R u7 Z1135 7) 24),(R Z5294 u117 117),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R u71 Z2013 71),(R Z6434 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3359,Z7494,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z343 7),(R Z4763 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1392,Z5437,Z1392,Z1392⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z6783 u28 28) u80 80),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3572,(R (R Z7744 u28 28) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4887,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R Z1655 u80 80),Z5602,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2642,Z6900,Z2642,Z2642⟩,Z3826⟩,⟨⟨Z880,(R Z5146 u84 84),Z880,Z880⟩,⟨Z1831,(R Z5864 u117 117),Z1831,Z1831⟩,⟨(R u121 Z2955 121),(R (R Z7192 u28 28) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4150 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4176 u84 84) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,(R Z5155 u84 84),Z897,Z897⟩,⟨Z1845,(R Z5970 u80 80),Z1845,Z1845⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7200 u52 52) u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z185,Z4432,Z185,Z185⟩,⟨(R u7 Z1145 7),(R Z5308 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R Z6486 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3378,(R Z7508 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),Z4770,(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,⟨Z1439,Z5447,Z1439,Z1439⟩,⟨(R u109 Z2429 109),(R (R Z6789 u80 80) u108 108),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3591,(R (R Z7752 u28 28) u52 52),Z3591,Z3591⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z5057 u84 84) u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u1 Z1663 1),Z5612,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2647,Z6931,Z2647,Z2647⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4247,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z954,(R Z5202 u90 90),Z954,Z954⟩,⟨(R Z1893 u45 45),Z6082,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7270 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z268 u14 14),Z4488,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u56 (R u24 Z1198 24) 56),(R Z5342 u90 90),(R u56 (R u24 Z1198 24) 56),(R u56 (R u24 Z1198 24) 56)⟩,⟨Z2074,(R Z6638 u108 108),Z2074,Z2074⟩,⟨Z3427,(R Z7568 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4795 u90 90) u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1485,Z5492,Z1485,Z1485⟩,⟨(R Z2479 u64 64),(R Z6816 u52 52),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3644,(R (R Z7792 u52 52) u108 108),Z3644,Z3644⟩⟩,⟨⟨Z705,(R (R Z5077 u84 84) u90 90),Z705,Z705⟩,⟨Z1735,Z5666,Z1735,Z1735⟩,⟨Z2694,(R Z6996 u28 28),Z2694,Z2694⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4300 u90 90) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,Z5229,Z1046,Z1046⟩,⟨Z1954,Z6214,Z1954,Z1954⟩,⟨(R u126 Z3208 126),(R (R Z7360 u28 28) u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4584,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5369 u90 90) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2232 107),Z6714,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3498,Z7615,Z3498,Z3498⟩⟩,⟨⟨Z522,Z4821,Z522,Z522⟩,⟨(R u63 Z1557 63),(R Z5528 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2556 u117 117),(R Z6859 u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3727,(R Z7829 u108 108),Z3727,Z3727⟩⟩,⟨⟨(R u71 Z751 71),(R Z5102 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1759,Z5732,Z1759,Z1759⟩,⟨(R u126 Z2818 126),(R Z7075 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3997⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4364,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1110,Z5256,Z1110,Z1110⟩,⟨(R u7 Z1986 7),Z6382,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3326,(R Z7461 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z332 71),(R Z4716 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1375,(R (R Z5413 u90 90) u117 117),Z1375,Z1375⟩,⟨Z2260,Z6751,Z2260,Z2260⟩,⟨Z3531,(R Z7680 u52 52),Z3531,Z3531⟩⟩,⟨⟨Z557,Z4847,Z557,Z557⟩,⟨(R Z1602 u127 127),Z5579,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2608,Z6888,Z2608,Z2608⟩,Z3784⟩,⟨⟨(R u65 Z849 65),(R Z5127 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1805 107),Z5781,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7153,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4192 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z913 u84 84),(R Z5176 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1851,Z5994,Z1851,Z1851⟩,⟨(R u57 Z3020 57),(R Z7223 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z191 u84 84),Z4444,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1167 71),(R Z5317 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,(R (R Z6554 u28 28) u108 108),Z2041,Z2041⟩,⟨Z3385,(R Z7530 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z396 1),Z4777,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5454,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u109 (R u107 Z2438 107) 109),Z6798,(R u109 (R u107 Z2438 107) 109),(R u109 (R u107 Z2438 107) 109)⟩,⟨Z3609,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u109 (R u78 Z632 78) 109),(R Z5061 u84 84),(R u109 (R u78 Z632 78) 109),(R u109 (R u78 Z632 78) 109)⟩,⟨(R u65 Z1689 65),Z5636,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,Z6950,Z2652,Z2652⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4264 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),Z5208,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u109 Z1899 109),Z6118,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z3102,(R Z7276 u52 52),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z287 78),Z4534,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u24 Z1203 24),(R (R Z5348 u90 90) u117 117),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2080 u120 120),(R Z6666 u52 52),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3443,(R Z7591 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z477 78),Z4801,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1497 u125 125),(R Z5499 u117 117),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z6839 u28 28),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3651,Z7798,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5083 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1743,(R Z5689 u117 117),Z1743,Z1743⟩,⟨(R Z2713 u120 120),(R Z7007 u52 52),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4314,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1060,Z5236,Z1060,Z1060⟩,⟨Z1962,(R Z6298 u80 80),Z1962,Z1962⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7407 u80 80) u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4658 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,(R Z5377 u90 90),Z1358,Z1358⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),Z6719,(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,⟨Z3505,(R Z7627 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z531,Z4827,Z531,Z531⟩,⟨(R u63 Z1571 63),Z5536,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6865 u108 108),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3752,(R (R Z7838 u52 52) u108 108),Z3752,Z3752⟩⟩,⟨⟨(R Z780 u14 14),(R Z5108 u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1763,(R Z5739 u117 117),Z1763,Z1763⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7086,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4375,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1124 u88 88),Z5266,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u7 Z1993 7),Z6402,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3339,(R (R Z7472 u52 52) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z336 7),(R Z4754 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1381,Z5424,Z1381,Z1381⟩,⟨(R u109 Z2336 109),Z6757,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3548,(R Z7734 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z574,Z4857,Z574,Z574⟩,⟨Z1606,Z5591,Z1606,Z1606⟩,⟨Z2613,Z6893,Z2613,Z2613⟩,Z3792⟩,⟨⟨(R u65 Z856 65),(R Z5133 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,Z5841,Z1819,Z1819⟩,⟨(R u57 Z2941 57),Z7158,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4202,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R Z5185 u84 84),Z917,Z917⟩,⟨Z1860,Z6010,Z1860,Z1860⟩,⟨(R u57 Z3033 57),(R Z7252 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4455 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5325 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2049 56),Z6582,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3412,(R Z7535 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z421 65),(R Z4785 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1458,Z5466,Z1458,Z1458⟩,⟨(R u46 Z2456 46),(R Z6802 u108 108),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3616,(R Z7772 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u78 Z683 78),(R Z5067 u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1701 65),Z5645,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,(R Z6961 u28 28),Z2658,Z2658⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4285 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u24 Z971 24),Z5212,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1925,Z6150,Z1925,Z1925⟩,⟨(R Z3120 u108 108),Z7286,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u78 Z291 78),Z4562,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u57 Z1248 57),(R Z5356 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2141 46),(R Z6682 u52 52),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3469,(R (R Z7595 u28 28) u52 52),Z3469,Z3469⟩⟩,⟨⟨(R Z490 u90 90),Z4807,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u126 Z1535 126),Z5511,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2509 57),(R (R Z6846 u28 28) u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,(R Z7804 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z722 7),(R Z5089 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1750,(R Z5698 u117 117),Z1750,Z1750⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7023 u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4319,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1074 u117 117),Z5242,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1971 u110 110),(R Z6330 u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3303 126),(R Z7422 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4668,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1365 u28 28),(R Z5398 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 (R Z2241 u105 105) 107),(R Z6727 u108 108),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨Z3515,(R (R Z7648 u28 28) u108 108),Z3515,Z3515⟩⟩,⟨⟨Z540,Z4833,Z540,Z540⟩,⟨Z1581,(R Z5547 u117 117),Z1581,Z1581⟩,⟨Z2589,(R Z6876 u52 52),Z2589,Z2589⟩,⟨Z3762,(R Z7845 u108 108),Z3762,Z3762⟩⟩,⟨⟨(R u1 Z814 1),(R Z5113 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u43 43),(R Z5748 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7102,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,(R Z4033 u117 117)⟩⟩,⟨⟨⟨Z141,(R Z4407 u117 117),Z141,Z141⟩,⟨(R Z1128 u88 88),(R Z5273 u117 117),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u71 Z2007 71),Z6422,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3353,(R (R (R Z7484 u52 52) u80 80) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R Z4758 u84 84),(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨Z1389,Z5431,Z1389,Z1389⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z6772,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨Z3566,(R Z7741 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z593 u80 80),(R Z4864 u117 117),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1639,Z5596,Z1639,Z1639⟩,⟨(R Z2637 u52 52),(R Z6897 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3806⟩,⟨⟨Z875,(R Z5141 u84 84),Z875,Z875⟩,⟨Z1825,(R Z5853 u117 117),Z1825,Z1825⟩,⟨(R u121 Z2949 121),(R Z7169 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4228,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,(R Z5196 u90 90),Z938,Z938⟩,⟨Z1867,Z6030,Z1867,Z1867⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7261 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4469,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u56 (R u24 Z1191 24) 56),(R Z5333 u90 90),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨Z2061,(R Z6614 u108 108),Z2061,Z2061⟩,⟨Z3420,(R Z7557 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R Z436 u105 105),(R Z4789 u90 90),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5471,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2463,Z6810,Z2463,Z2463⟩,⟨Z3635,(R Z7785 u52 52),Z3635,Z3635⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R (R Z5073 u84 84) u90 90),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1724,Z5657,Z1724,Z1724⟩,⟨Z2662,(R Z6980 u52 52),Z2662,Z2662⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4290 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z5220,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u46 Z1933 46),Z6178,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u126 Z3201 126),(R (R Z7305 u52 52) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4574 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1279 121),(R Z5363 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2154 46),(R Z6698 u108 108),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3473,Z7605,Z3473,Z3473⟩⟩,⟨⟨(R Z515 u43 43),Z4815,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5521,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u121 Z2541 121),Z6855,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3690,(R Z7821 u52 52),Z3690,Z3690⟩⟩,⟨⟨(R u71 Z745 71),(R Z5095 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,Z5711,Z1755,Z1755⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7038 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z3988 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4344,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1079 24),Z5248,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z1976 u110 110),Z6350,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3318,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z328 71),Z4702,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1370,(R (R Z5404 u90 90) u117 117),Z1370,Z1370⟩,⟨Z2256,(R Z6744 u108 108),Z2256,Z2256⟩,⟨Z3524,(R Z7663 u108 108),Z3524,Z3524⟩⟩,⟨⟨Z550,Z4839,Z550,Z550⟩,⟨Z1590,(R Z5568 u117 117),Z1590,Z1590⟩,⟨Z2598,Z6884,Z2598,Z2598⟩,Z3778⟩,⟨⟨(R u65 Z840 65),(R Z5120 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1791 u43 43),Z5772,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z7135 u28 28) u52 52),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z4041⟩⟩,⟨⟨⟨Z163,Z4421,Z163,Z163⟩,⟨(R u24 (R u7 Z1137 7) 24),Z5296,(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨(R u71 Z2016 71),(R Z6442 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3372,(R Z7497 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R (R Z4764 u84 84) u117 117),(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,⟨Z1393,(R Z5439 u117 117),Z1393,Z1393⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6784 u80 80),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3574,(R (R Z7746 u28 28) u52 52),Z3574,Z3574⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4890 u117 117),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5604 u117 117),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2643,(R Z6913 u108 108),Z2643,Z2643⟩,Z3827⟩,⟨⟨Z881,(R Z5150 u84 84),Z881,Z881⟩,⟨Z1833,Z5954,Z1833,Z1833⟩,⟨(R u121 Z2957 121),(R Z7193 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4151 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4182 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,(R Z5172 u84 84),Z909,Z909⟩,⟨Z1847,Z5974,Z1847,Z1847⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7211 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z188 u84 84),Z4441,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1146 7),(R Z5314 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z6538 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3380,(R Z7510 u52 52),Z3380,Z3380⟩⟩,⟨⟨Z387,Z4771,Z387,Z387⟩,⟨(R (R Z1441 u84 84) u90 90),Z5448,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u109 Z2431 109),(R (R Z6791 u52 52) u80 80),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3593,(R Z7754 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u78 Z628 78),(R Z5058 u84 84),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u1 Z1666 1),(R Z5613 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2648,(R Z6934 u80 80),Z2648,Z2648⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4248,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z956,(R Z5203 u90 90),Z956,Z956⟩,⟨Z1894,(R Z6094 u52 52),Z1894,Z1894⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7273,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z269 u14 14),Z4490,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u56 (R u24 Z1200 24) 56),(R Z5345 u90 90),(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨(R Z2077 u120 120),(R Z6646 u52 52),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3428,(R Z7588 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z467 78),(R Z4797 u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1487,Z5494,Z1487,Z1487⟩,⟨Z2488,Z6817,Z2488,Z2488⟩,⟨Z3645,(R Z7793 u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5078 u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1739,(R Z5668 u117 117),Z1739,Z1739⟩,⟨Z2695,(R (R Z6999 u28 28) u52 52),Z2695,Z2695⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4306 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1047,(R Z5231 u117 117),Z1047,Z1047⟩,⟨Z1956,(R Z6226 u52 52),Z1956,Z1956⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7381 u52 52),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4650,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5371 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u107 Z2233 107),(R Z6716 u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3500,(R Z7616 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u107 Z523 107),(R Z4822 u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u63 Z1560 63),Z5530,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2560,(R Z6861 u52 52),Z2560,Z2560⟩,⟨Z3729,(R Z7832 u52 52),Z3729,Z3729⟩⟩,⟨⟨Z765,(R Z5103 u84 84),Z765,Z765⟩,⟨Z1760,Z5733,Z1760,Z1760⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z7078 u80 80) u108 108),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4370,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1119,Z5258,Z1119,Z1119⟩,⟨(R u7 Z1987 7),(R Z6386 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3328,(R (R Z7464 u80 80) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z333 71),(R Z4751 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1376,Z5419,Z1376,Z1376⟩,⟨Z2261,(R Z6754 u28 28),Z2261,Z2261⟩,⟨Z3545,(R (R Z7683 u52 52) u108 108),Z3545,Z3545⟩⟩,⟨⟨Z559,Z4849,Z559,Z559⟩,⟨(R Z1603 u127 127),(R Z5582 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2610,Z6889,Z2610,Z2610⟩,Z3786⟩,⟨⟨(R u65 Z851 65),(R Z5128 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1808 107),(R Z5784 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 (R u24 Z2888 24) 56),(R Z7154 u108 108),(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩,(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4195,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5179 u84 84) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1854,Z5998,Z1854,Z1854⟩,⟨(R u57 Z3022 57),(R Z7236 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z192 u84 84),Z4448,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1169 71),(R Z5320 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2042 56),(R (R Z6562 u28 28) u52 52),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3386,Z7531,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z398 1),Z4778,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1445 u84 84),Z5457,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u109 (R u107 Z2440 107) 109),Z6799,(R u109 (R u107 Z2440 107) 109),(R u109 (R u107 Z2440 107) 109)⟩,⟨Z3611,(R (R Z7768 u28 28) u52 52),Z3611,Z3611⟩⟩,⟨⟨(R u109 (R u78 Z635 78) 109),(R Z5062 u84 84),(R u109 (R u78 Z635 78) 109),(R u109 (R u78 Z635 78) 109)⟩,⟨(R u65 Z1692 65),Z5638,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,(R Z6955 u108 108),Z2655,Z2655⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4266 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),Z5209,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u109 Z1902 109),(R Z6130 u28 28),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z3115,(R Z7281 u52 52),Z3115,Z3115⟩⟩,⟨⟨(R u78 Z288 78),(R Z4539 u117 117),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1235,(R Z5350 u90 90),Z1235,Z1235⟩,⟨(R Z2081 u120 120),Z6670,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3445,(R Z7592 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z479 78),Z4802,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1498 u125 125),Z5501,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6841 u28 28),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3656,(R Z7799 u108 108),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,Z5691,Z1744,Z1744⟩,⟨(R (R Z2714 u84 84) u120 120),Z7009,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3907⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4315,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1070,Z5237,Z1070,Z1070⟩,⟨Z1963,(R (R Z6310 u28 28) u80 80),Z1963,Z1963⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7413 u28 28) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4659 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1362 u28 28),(R (R Z5378 u90 90) u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R u107 (R Z2237 u105 105) 107) u108 108),Z6723,(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108)⟩,⟨Z3506,(R (R Z7628 u52 52) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u107 Z532 107),Z4828,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u63 Z1572 63),(R Z5538 u117 117),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6867 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3754,(R Z7842 u52 52),Z3754,Z3754⟩⟩,⟨⟨(R Z782 u14 14),(R Z5109 u84 84),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1764,Z5741,Z1764,Z1764⟩,⟨(R u56 Z2828 56),Z7090,(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z4022⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4377,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1125 u88 88),Z5270,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u7 Z1995 7),(R Z6410 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3341,(R (R Z7479 u80 80) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R Z4755 u84 84),(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨Z1384,Z5425,Z1384,Z1384⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z6759,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨Z3550,(R Z7736 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z575,Z4861,Z575,Z575⟩,⟨(R u24 Z1614 24),Z5592,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2632,Z6894,Z2632,Z2632⟩,Z3801⟩,⟨⟨Z859,(R (R Z5134 u84 84) u117 117),Z859,Z859⟩,⟨Z1820,(R Z5843 u117 117),Z1820,Z1820⟩,⟨(R u57 Z2946 57),(R Z7165 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4203,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z924,(R (R Z5188 u84 84) u117 117),Z924,Z924⟩,⟨Z1863,(R Z6014 u108 108),Z1863,Z1863⟩,⟨(R u121 Z3046 121),(R (R Z7253 u28 28) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4462,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5327 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,(R Z6594 u52 52),Z2052,Z2052⟩,⟨Z3413,(R Z7537 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z424 65),(R Z4786 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,Z5467,Z1461,Z1461⟩,⟨(R u46 Z2458 46),(R Z6804 u52 52),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3619,Z7777,Z3619,Z3619⟩⟩,⟨⟨(R u78 Z684 78),(R Z5068 u84 84),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1704 65),(R Z5648 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2659,(R Z6972 u28 28),Z2659,Z2659⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4286 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z973,Z5215,Z973,Z973⟩,⟨(R u46 Z1926 46),(R Z6162 u52 52),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R Z3121 u108 108),(R Z7287 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z292,Z4566,Z292,Z292⟩,⟨(R u121 Z1274 121),(R Z5357 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 Z2147 46),Z6686,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3470,(R Z7596 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z493,(R Z4809 u117 117),Z493,Z493⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5514,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u57 Z2512 57),Z6849,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3665,(R Z7808 u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z723 7),(R Z5090 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1752,Z5700,Z1752,Z1752⟩,⟨Z2735,(R Z7029 u52 52),Z2735,Z2735⟩,(R Z3980 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4330,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1075 u117 117),(R Z5243 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1972 u110 110),(R (R Z6334 u80 80) u108 108),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z3306 126),(R Z7431 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4679 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1366 u28 28),(R (R Z5399 u90 90) u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2253,Z6731,Z2253,Z2253⟩,⟨Z3517,(R Z7649 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z546,(R Z4834 u117 117),Z546,Z546⟩,⟨Z1582,Z5549,Z1582,Z1582⟩,⟨Z2590,Z6877,Z2590,Z2590⟩,⟨Z3763,(R Z7848 u52 52),Z3763,Z3763⟩⟩,⟨⟨(R u1 Z817 1),(R Z5115 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,Z5768,Z1788,Z1788⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7115,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,(R Z4034 u117 117)⟩⟩,⟨⟨⟨Z160,Z4414,Z160,Z160⟩,⟨Z1129,Z5275,Z1129,Z1129⟩,⟨(R u71 Z2010 71),Z6426,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3355,(R (R Z7488 u52 52) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z341 7),(R Z4761 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1390,Z5433,Z1390,Z1390⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z6779 u80 80),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3568,(R Z7742 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4866,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5598,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2638 u52 52),Z6898,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3809⟩,⟨⟨Z877,(R Z5142 u84 84),Z877,Z877⟩,⟨Z1827,Z5855,Z1827,Z1827⟩,⟨(R u121 Z2951 121),Z7181,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4238 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R Z5197 u90 90),Z940,Z940⟩,⟨(R Z1868 u108 108),Z6046,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u121 Z3059 121),(R Z7263 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4470,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u24 Z1193 24),(R (R Z5336 u90 90) u117 117),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2067,(R Z6622 u52 52),Z2067,Z2067⟩,⟨Z3422,(R Z7561 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z440,(R Z4792 u90 90),Z440,Z440⟩,⟨(R (R Z1472 u30 30) u61 61),Z5488,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2465 46),Z6811,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3637,(R Z7787 u108 108),Z3637,Z3637⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R (R Z5074 u84 84) u90 90),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1726,(R Z5659 u117 117),Z1726,Z1726⟩,⟨Z2663,(R Z6992 u28 28),Z2663,Z2663⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4294 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,Z5224,Z1023,Z1023⟩,⟨Z1937,Z6182,Z1937,Z1937⟩,⟨(R u126 Z3203 126),(R Z7322 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4576 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1280 121),(R Z5366 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2183 u105 105) u108 108) u110 110),(R Z6702 u52 52),(R (R (R Z2183 u105 105) u108 108) u110 110),(R (R (R Z2183 u105 105) u108 108) u110 110)⟩,⟨Z3475,(R Z7608 u108 108),Z3475,Z3475⟩⟩,⟨⟨(R Z517 u43 43),Z4816,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1553,Z5522,Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z6856,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3691,(R Z7823 u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z746 71),(R Z5096 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,Z5712,Z1756,Z1756⟩,⟨(R (R Z2744 u54 54) u61 61),Z7044,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4346,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1088 24),Z5251,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z1977,(R Z6362 u28 28),Z1977,Z1977⟩,⟨Z3319,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z329 71),Z4704,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1372,(R Z5406 u90 90),Z1372,Z1372⟩,⟨Z2257,Z6745,Z2257,Z2257⟩,⟨Z3525,(R Z7671 u52 52),Z3525,Z3525⟩⟩,⟨⟨Z551,Z4842,Z551,Z551⟩,⟨Z1591,Z5570,Z1591,Z1591⟩,⟨Z2602,Z6885,Z2602,Z2602⟩,Z3780⟩,⟨⟨(R u65 Z843 65),(R Z5121 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1793 107),(R Z5775 u117 117),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7141 u108 108),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z4042⟩⟩,⟨⟨⟨Z164,Z4429,Z164,Z164⟩,⟨(R u24 (R u7 Z1139 7) 24),(R Z5299 u117 117),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨(R u71 Z2018 71),Z6446,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3373,(R Z7499 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z361 71),(R Z4766 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1426,Z5441,Z1426,Z1426⟩,⟨Z2401,(R Z6785 u80 80),Z2401,Z2401⟩,⟨Z3575,(R Z7749 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z599,Z4892,Z599,Z599⟩,⟨(R (R Z1657 u80 80) u88 88),Z5606,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2644,(R Z6915 u52 52),Z2644,Z2644⟩,Z3828⟩,⟨⟨Z882,(R Z5151 u84 84),Z882,Z882⟩,⟨Z1836,Z5958,Z1836,Z1836⟩,⟨(R u121 Z2962 121),(R Z7194 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4161 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33149 ok33149)
