import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s40331 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 837753097467133963) (lf 127553415413782) (lf 90117)) (node (lf 29140078370853) (lf 8264961083723387158552) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503777987) (lf 112158642372660) (lf 15503777987) (lf 15503777987)) (node (lf 15906480301) (lf 16443572256) (lf 15906480301) (lf 15906480301))) (node (node (lf 79791760605869320014209030) (lf 94566456066059) (lf 108863462883360) (lf 79791760605869320014209030)) (node (lf 130304007577741) (lf 94566456066088) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027648652) (lf 100064014663734) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 140753864851644) (lf 828744803935240200) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 5436088337) (lf 1116994970222805003) (lf 127555161341990) (lf 5436088337)) (node (lf 105015642841239) (lf 1117012562409111592) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967005335) (lf 954868682575216704) (lf 14967005335) (lf 14967005335)) (node (lf 3227943) (lf 8781587002582412951560) (lf 3227943) (lf 3227943))) (node (node (lf 101165338640532) (lf 123152013983755) (lf 127556906319946) (lf 101165338640532)) (node (lf 864796144299262110) (lf 8043735273822407524396) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332287299617) (lf 9150566961834990714964) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178841) (lf 936845488912203788) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597573) (lf 83571944439832) (lf 1071953478404653078) (lf 1597573)) (node (lf 56628003282983) (lf 8043645190834743672856) (lf 56628003282983) (lf 56628003282983)) (node (lf 128106595147973) (lf 126450683117620) (lf 128106595147973) (lf 128106595147973)) (node (lf 974899) (lf 134703463399494) (lf 974899) (lf 974899))) (node (node (lf 1663115) (lf 6711312391) (lf 108857557303328) (lf 1663115)) (node (lf 11879702699) (lf 918834384642424872) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 9150485882748046737466) (lf 13893198023) (lf 13893198023)) (node (lf 3350935) (lf 127552475889672) (lf 3350935) (lf 3350935))) (node (node (lf 10403111059) (lf 105559827677195) (lf 101166882308138) (lf 10403111059)) (node (lf 136352328261814) (lf 954857684640104492) (lf 136352328261814) (lf 136352328261814)) (node (lf 48933972287513) (lf 8043699260418551283784) (lf 48933972287513) (lf 48933972287513)) (node (lf 3522861) (lf 666609716570521612) (lf 3522861) (lf 3522861))) (node (node (lf 10403094669) (lf 1117019159478976523) (lf 1044943978355015748) (lf 10403094669)) (node (lf 1153027620231151800) (lf 1116987273641754668) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 195719848542244) (lf 1035947767908565082) (lf 195719848542244) (lf 195719848542244)) (node (lf 3539301) (lf 675621310113693716) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630585349) (lf 123151745089547) (lf 909811792090497050) (lf 4630585349)) (node (lf 162730472685604) (lf 918817895323631640) (lf 162730472685604) (lf 162730472685604)) (node (lf 120410416455883) (lf 8043645207327418089526) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007253) (lf 134705745264708) (lf 2007253) (lf 2007253))) (node (node (lf 139275) (lf 900819990092513334) (lf 891809494249029668) (lf 139275)) (node (lf 105564995960976) (lf 900825483422728232) (lf 105564995960976) (lf 105564995960976)) (node (lf 114912724066449) (lf 981886980059775034) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293453) (lf 7453250292487068925960) (lf 3293453) (lf 3293453))) (node (node (lf 954846693886673028) (lf 109960491728968) (lf 111063023878218) (lf 954846693886673028)) (node (lf 855787295844221098) (lf 819749698637578284) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122060489179290) (lf 8486511190180933402696) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244351) (lf 8781343810401557757964) (lf 3244351) (lf 3244351))) (node (node (lf 6375596059) (lf 1035911484024356888) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 900822184887795764) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288167) (lf 1103463281693196296) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391859) (lf 738671708655091732) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221798021) (lf 864785690750451723) (lf 936833390794637338) (lf 13221798021)) (node (lf 1417261) (lf 83571340247064) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 918834387998048310) (lf 44535388872717) (lf 44535388872717)) (node (lf 25233924214) (lf 5534689829625983565832) (lf 25233924214) (lf 25233924214))) (node (node (lf 1302667) (lf 1035927976698888203) (lf 1044939578160955428) (lf 1302667)) (node (lf 1387137825643986964) (lf 109959619084328) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1728659) (lf 900825485301841984) (lf 1728659) (lf 1728659)) (node (lf 3277079) (lf 101164197281800) (lf 3277079) (lf 3277079))) (node (node (lf 13745439023113) (lf 116554944118795) (lf 15570698328) (lf 13745439023113)) (node (lf 69823216705591) (lf 8486367059599694495788) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195679) (lf 981896875664425036) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227975) (lf 792724803277864972) (lf 3227975) (lf 3227975))) (node (node (lf 1335331) (lf 837753097467363352) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 1116998268757737524) (lf 117111747289221) (lf 117111747289221)) (node (lf 16644907208) (lf 134702523645972) (lf 16644907208) (lf 16644907208)) (node (lf 3441023) (lf 1044939577087213588) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 155655) (lf 900803497418096664) (lf 828752501456273430) (lf 155655)) (node (lf 55528894308389) (lf 7084387477402337886232) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120453701) (lf 1035944469373550644) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523735119) (lf 1103496268921569316) (lf 8523735119) (lf 8523735119))) (node (node (lf 7379382255801213173892) (lf 102263909990452) (lf 104465953177632) (lf 7379382255801213173892)) (node (lf 8707709976289488486564) (lf 109955995041832) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6376005711) (lf 7379562422871689527354) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884563640382) (lf 7674521149379438624776) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 11879456905) (lf 102263910547514) (lf 891813892429758502) (lf 11879456905)) (node (lf 135802505322647) (lf 1117015860944044072) (lf 135802505322647) (lf 135802505322647)) (node (lf 16577716375) (lf 9150566950839874437184) (lf 16577716375) (lf 16577716375)) (node (lf 3424553) (lf 5682263784414951669772) (lf 3424553) (lf 3424553))) (node (node (lf 1269787) (lf 1117015860944044043) (lf 15570763864) (lf 1269787)) (node (lf 21475369022) (lf 9150539918246993887276) (lf 21475369022) (lf 21475369022)) (node (lf 15101313232) (lf 9150593983432754987092) (lf 15101313232) (lf 15101313232)) (node (lf 3162463) (lf 855785093665898508) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1597575) (lf 9328558120) (lf 101165136805910) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 864774699795087384) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595147913) (lf 126452293746740) (lf 128106595147913) (lf 128106595147913)) (node (lf 2023669) (lf 16443572400) (lf 2023669) (lf 2023669))) (node (node (lf 81000834017446539126980612) (lf 126452897726516) (lf 130849266401312) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 100062269456424) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 8265060181606887161914) (lf 16040714439) (lf 16040714439)) (node (lf 3547567) (lf 828752500516749320) (lf 3547567) (lf 3547567))) (node (node (lf 14161240211) (lf 1116998269764829248) (lf 855785095679164458) (lf 14161240211)) (node (lf 136352328261784) (lf 1035922479140732972) (lf 136352328261784) (lf 136352328261784)) (node (lf 66526963769369) (lf 9150503904843137646664) (lf 66526963769369) (lf 66526963769369)) (node (lf 3473717) (lf 6124994649384040972300) (lf 3473717) (lf 3473717))) (node (node (lf 10335977612) (lf 136348502573176) (lf 936857580050448454) (lf 10335977612)) (node (lf 1597507) (lf 1116987274044571692) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1035947769519194202) (lf 1892455) (lf 1892455)) (node (lf 3539303) (lf 828744804740546580) (lf 3539303) (lf 3539303)))) (node (node (node (lf 2483200005) (lf 126452897726504) (lf 7453232287984164061210) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 9150539907251877609496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698520779) (lf 7822320307239519846454) (lf 14698520779) (lf 14698520779)) (node (lf 8121147447) (lf 134705073340504) (lf 8121147447) (lf 8121147447))) (node (node (lf 253963) (lf 954863182198259723) (lf 127555161325604) (lf 253963)) (node (lf 3959857203) (lf 1008911876090232872) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 8486511182484352008250) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3244303) (lf 855780695350951944) (lf 3244303) (lf 3244303))) (node (node (lf 10256632912558071889926) (lf 1117002668079775816) (lf 130854233178222) (lf 10256632912558071889926)) (node (lf 12953559227) (lf 8043618180232095678508) (lf 12953559227) (lf 12953559227)) (node (lf 745557) (lf 1117002666804543560) (lf 745557) (lf 745557)) (node (lf 3408193) (lf 891789696731185164) (lf 3408193) (lf 3408193))) (node (node (lf 10671579287) (lf 6862963498122637312024) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 1008908577555300404) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805189808295) (lf 1103489669972656136) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408249) (lf 747678907909849108) (lf 3408249) (lf 3408249)))) (node (node (node (lf 319495) (lf 981879286095626284) (lf 101166075904032) (lf 319495)) (node (lf 1351104630041640972) (lf 94561490010152) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323595) (lf 9150539923744552026166) (lf 130306155323595) (lf 130306155323595)) (node (lf 141303956185273) (lf 792714907404632072) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1433735) (lf 100064014286859) (lf 127554355396644) (lf 1433735)) (node (lf 11437512784544503578662) (lf 112156897542184) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 46734814781461) (lf 7822338327135587500096) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162395) (lf 7305793433487435923464) (lf 3162395) (lf 3162395))) (node (node (lf 48929945346057) (lf 1117009264881107028) (lf 909831590682116158) (lf 48929945346057)) (node (lf 96111964126363120197550110) (lf 8043681230626878980140) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967070879) (lf 1008918473428697164) (lf 14967070879) (lf 14967070879)) (node (lf 3424585) (lf 1044926382410612748) (lf 3424585) (lf 3424585))) (node (node (lf 11208532131) (lf 954846689523826712) (lf 11208532131) (lf 11208532131)) (node (lf 954873085387358340) (lf 981894675969933364) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906660523) (lf 134702523662358) (lf 15906660523) (lf 15906660523)) (node (lf 126452897726475) (lf 891794095985967124) (lf 126452897726475) (lf 126452897726475))))) (node (node (node (node (lf 286739) (lf 981868290710913048) (lf 828753600967917590) (lf 286739)) (node (lf 94569074278532) (lf 8043618169236979400728) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453641) (lf 119853479051316) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911055) (lf 134702523793446) (lf 16040911055) (lf 16040911055))) (node (node (lf 1138699) (lf 112155286732811) (lf 122058139484192) (lf 1138699)) (node (lf 8707709976289488437388) (lf 123151745187880) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731147) (lf 8265006138411358617658) (lf 7449731147) (lf 7449731147)) (node (lf 17249018049) (lf 738665108095631368) (lf 17249018049) (lf 17249018049))) (node (node (lf 1204243) (lf 918839886428602432) (lf 999900283486847014) (lf 1204243)) (node (lf 9076626847213796245654) (lf 1117019159478976552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135254830104726) (lf 9150593972437638709312) (lf 135254830104726) (lf 135254830104726)) (node (lf 3195179) (lf 6272559594774731063308) (lf 3195179) (lf 3195179))) (node (node (lf 12550660251) (lf 126450683117579) (lf 7674728344649111994430) (lf 12550660251)) (node (lf 106115691421881) (lf 8486484153190006341676) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913040483) (lf 116556689080404) (lf 6913040483) (lf 6913040483)) (node (lf 3318163) (lf 7453340366678639755276) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 105562444922920) (lf 855766398478565398) (lf 1335443)) (node (lf 100617059360931) (lf 8265042148516679974936) (lf 100617059360931) (lf 100617059360931)) (node (lf 128107132035209) (lf 7822257256844736544822) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023651) (lf 134703463465030) (lf 2023651) (lf 2023651))) (node (node (lf 11611021453) (lf 136348770959412) (lf 7453232293481722200100) (lf 11611021453)) (node (lf 16040452263) (lf 900822184887795752) (lf 16040452263) (lf 16040452263)) (node (lf 6510223437) (lf 918836587021303866) (lf 6510223437) (lf 6510223437)) (node (lf 3227913) (lf 792724803009429512) (lf 3227913) (lf 3227913))) (node (node (lf 10182981044251920580612) (lf 105561572507659) (lf 127555698245674) (lf 10182981044251920580612)) (node (lf 1414164371814629402) (lf 7379517379178834346028) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6376087579) (lf 954873078876897352) (lf 6376087579) (lf 6376087579)) (node (lf 3522871) (lf 693631310576697356) (lf 3522871) (lf 3522871))) (node (node (lf 12617678988) (lf 837753097467265048) (lf 127557308186704) (lf 12617678988)) (node (lf 13356277955) (lf 918834384642424884) (lf 13356277955) (lf 13356277955)) (node (lf 13208400238163494748198) (lf 123153758847072) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342703) (lf 7453178241490100633620) (lf 3342703) (lf 3342703)))) (node (node (node (lf 10000343173) (lf 136348502523944) (lf 8191120065332397817882) (lf 10000343173)) (node (lf 11745468587) (lf 8486484142194890063896) (lf 11745468587) (lf 11745468587)) (node (lf 8043708269824413548682) (lf 8486403093894271664182) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712130791) (lf 5460866824533992112136) (lf 16712130791) (lf 16712130791))) (node (node (lf 647199) (lf 981884783653765174) (lf 891813892295540772) (lf 647199)) (node (lf 12282388643) (lf 105561572507688) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229187940496) (lf 1116994970223149114) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3178773) (lf 936845488643768328) (lf 3178773) (lf 3178773))) (node (node (lf 10671562903) (lf 112156897542155) (lf 891820490170613828) (lf 10671562903)) (node (lf 1581245) (lf 9150422824656682041388) (lf 1581245) (lf 1581245)) (node (lf 696397) (lf 1117002667207360584) (lf 696397) (lf 696397)) (node (lf 3547567) (lf 6272631652368769122316) (lf 3547567) (lf 3547567))) (node (node (lf 14966579351) (lf 7822194189957278826520) (lf 14966579351) (lf 14966579351)) (node (lf 97926681079912863791333380) (lf 102263037575220) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076843046387410583718) (lf 1103463281961631756) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506553) (lf 882802293920530452) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1368199) (lf 94564711235595) (lf 96768163627040) (lf 1368199)) (node (lf 97318390292645) (lf 900814488306286632) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 9150566945342316298294) (lf 130306155323589) (lf 130306155323589)) (node (lf 1121531563521933496) (lf 7305577260705321746440) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1695919) (lf 954865384644313146) (lf 7453250308979743342630) (lf 1695919)) (node (lf 101717107957927) (lf 1008922871206674472) (lf 101717107957927) (lf 101717107957927)) (node (lf 5704818709) (lf 8486421113790339317824) (lf 5704818709) (lf 5704818709)) (node (lf 3326235) (lf 1044942874816839688) (lf 3326235) (lf 3326235))) (node (node (lf 48930482233353) (lf 119853479051275) (lf 891820490707484740) (lf 48930482233353)) (node (lf 106115691405471) (lf 9150485875051465343020) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510338129) (lf 1035940071327170636) (lf 6510338129) (lf 6510338129)) (node (lf 3293515) (lf 7674611223571009454092) (lf 3293515) (lf 3293515))) (node (node (lf 11476983971) (lf 1035911484024455192) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 1117002666804314164) (lf 56630151028807) (lf 56630151028807)) (node (lf 15235375275) (lf 134701314785312) (lf 15235375275) (lf 15235375275)) (node (lf 774702707851493400) (lf 127553281654804) (lf 774702707851493400) (lf 774702707851493400))))) (node (node (node (node (lf 1106053) (lf 1035911486239457304) (lf 882802294054748182) (lf 1106053)) (node (lf 94569074278532) (lf 9150422813661565763608) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166948361) (lf 123152013983796) (lf 48933166948361) (lf 48933166948361)) (node (lf 3014766) (lf 134701986955306) (lf 3014766) (lf 3014766))) (node (node (lf 614411) (lf 119852807651339) (lf 909831583300042784) (lf 614411)) (node (lf 7449468971) (lf 8456142888) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 7822320309438543102010) (lf 14027448523) (lf 14027448523)) (node (lf 3195139) (lf 855758700152094728) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 981890277923356683) (lf 7674737338654227218470) (lf 10134659219)) (node (lf 136902151184567) (lf 837764092583641132) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287332425) (lf 105561572802624) (lf 53332287332425) (lf 53332287332425)) (node (lf 3375405) (lf 7231790286609372577804) (lf 3375405) (lf 3375405))) (node (node (lf 14698373275) (lf 9060728932) (lf 936853182003937342) (lf 14698373275)) (node (lf 141300197744817) (lf 8486511174787770613804) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007331) (lf 1008926170010091610) (lf 15504007331) (lf 15504007331)) (node (lf 3375461) (lf 127552744783884) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1089541) (lf 116557292929064) (lf 8191246163922941165590) (lf 1089541)) (node (lf 1035927981061849222) (lf 900803496814116888) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 9150422830154240180278) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 134702925807678) (lf 1859763) (lf 1859763))) (node (node (lf 13758472325) (lf 837769595309211702) (lf 765702102512386084) (lf 13758472325)) (node (lf 864788446912544912) (lf 1008908577555300392) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912858317001) (lf 8486457139288823463994) (lf 114912858317001) (lf 114912858317001)) (node (lf 3178765) (lf 7674593206973476683784) (lf 3178765) (lf 3178765))) (node (node (lf 10268876933) (lf 954873081225707592) (lf 909820589123387434) (lf 10268876933)) (node (lf 105015911276715) (lf 8264961094718503436332) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245001371) (lf 8486484168583169130568) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473723) (lf 7453178237092054122508) (lf 3473723) (lf 3473723))) (node (node (lf 4228128799) (lf 954846689523728408) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 100062269456436) (lf 13624729795) (lf 13624729795)) (node (lf 135805726957799) (lf 1117019159478976612) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457393) (lf 127553281196052) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11074117765) (lf 94561490010123) (lf 909828290133966874) (lf 11074117765)) (node (lf 11745452195) (lf 8486511163792654336024) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921869) (lf 8043699250522946633782) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781943) (lf 7231754255613330292744) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187975) (lf 100062269456391) (lf 7231979450987862016036) (lf 1187975)) (node (lf 837769598262853778) (lf 1008916274136809512) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14295916739) (lf 7527172407557188288576) (lf 14295916739) (lf 14295916739)) (node (lf 3326229) (lf 855785093397463048) (lf 3326229) (lf 3326229))) (node (node (lf 12282224791) (lf 1117004865827602443) (lf 999907980739330118) (lf 12282224791)) (node (lf 69823350956091) (lf 7822284272944942678060) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357932668928030) (lf 8486457149184428113996) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3260741) (lf 7305649320498383061004) (lf 3260741) (lf 3260741))) (node (node (lf 53330676293649) (lf 8486276976612030644248) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111747289283) (lf 981890277923356724) (lf 117111747289283) (lf 117111747289283)) (node (lf 136355080093896) (lf 134699570364428) (lf 136355080093896) (lf 136355080093896)) (node (lf 3416479) (lf 855785094202769428) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40134926082057) (lf 1116987274648551468) (lf 882798990016725024) (lf 40134926082057)) (node (lf 103915728511141) (lf 1008900880973791272) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062963875027697860) (lf 9150593966940080570422) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2105533) (lf 6051207670890045292552) (lf 2105533) (lf 2105533))) (node (node (lf 2214731789) (lf 102261292744715) (lf 891809494383247398) (lf 2214731789)) (node (lf 135802505339063) (lf 116556688949288) (lf 135802505339063) (lf 135802505339063)) (node (lf 134154714497172) (lf 8265096213702441074752) (lf 134154714497172) (lf 134154714497172)) (node (lf 3277089) (lf 1044943974328483848) (lf 3277089) (lf 3277089))) (node (node (lf 101715094462601) (lf 119855828156506) (lf 936857586492899398) (lf 101715094462601)) (node (lf 105015911309471) (lf 8265060173910305767468) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332689952801) (lf 1117004866230616140) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244369) (lf 101166882062348) (lf 3244369) (lf 3244369))) (node (node (lf 15235113123) (lf 7084369463003828371480) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 1008918473160097844) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 129757540335786) (lf 134703462531104) (lf 129757540335786) (lf 129757540335786)) (node (lf 83566373568523) (lf 101165136347158) (lf 83566373568523) (lf 83566373568523)))))) (node (node (node (node (node (lf 155653) (lf 864774700399067160) (lf 6125057705276382412822) (lf 155653)) (node (lf 24741763391493) (lf 819738701776470040) (lf 24741763391493) (lf 24741763391493)) (node (lf 15503843527) (lf 981901273039798324) (lf 15503843527) (lf 15503843527)) (node (lf 1957999) (lf 134701986906148) (lf 1957999) (lf 1957999))) (node (node (lf 110511187370117) (lf 100064618266676) (lf 114361021104160) (lf 110511187370117)) (node (lf 103915460010125) (lf 100059182432296) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 9150620988537844842550) (lf 1695823) (lf 1695823)) (node (lf 69826975096895) (lf 7010438362724686807048) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 9731940489) (lf 1116994971498381370) (lf 1071953479478394918) (lf 9731940489)) (node (lf 100617327796375) (lf 119855223881768) (lf 100617327796375) (lf 100617327796375)) (node (lf 14161600663) (lf 8265123235300205346880) (lf 14161600663) (lf 14161600663)) (node (lf 3260711) (lf 127552476348424) (lf 3260711) (lf 3260711))) (node (node (lf 828746454143238280) (lf 123154631262304) (lf 114361558040656) (lf 828746454143238280)) (node (lf 864796144030826654) (lf 8265096202707324796972) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12986944728738332016672) (lf 981901275455766612) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3227993) (lf 96766419206156) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1138823) (lf 94567328481320) (lf 855785094336987158) (lf 1138823)) (node (lf 56628540153895) (lf 8265006119719660945432) (lf 56628540153895) (lf 56628540153895)) (node (lf 110514274869385) (lf 136347495727156) (lf 110514274869385) (lf 110514274869385)) (node (lf 811059) (lf 134703731834954) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 9060515892) (lf 127557308121120) (lf 1155085)) (node (lf 11879702695) (lf 954863182198259752) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 900822188511789114) (lf 14966972619) (lf 14966972619)) (node (lf 3449251) (lf 6125057697579801018376) (lf 3449251) (lf 3449251))) (node (node (lf 12013723795) (lf 105562445217856) (lf 855780697632653354) (lf 12013723795)) (node (lf 1116998273120780440) (lf 981879282806980652) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 66526426865689) (lf 8265060189303468556360) (lf 66526426865689) (lf 66526426865689)) (node (lf 3375413) (lf 8191020978444014092300) (lf 3375413) (lf 3375413))) (node (node (lf 12684845205) (lf 1117019160754192486) (lf 936856480538820676) (lf 12684845205)) (node (lf 1153027620231151792) (lf 94566456524844) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1603336999258325028) (lf 1117012562409193562) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359079) (lf 6051207677487115059220) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1409392645) (lf 6711214087) (lf 936833390257373210) (lf 1409392645)) (node (lf 162730472685576) (lf 8043735262827291246616) (lf 162730472685576) (lf 162730472685576)) (node (lf 13893214411) (lf 8265006136212335362102) (lf 13893214411) (lf 13893214411)) (node (lf 2023543) (lf 134705745281094) (lf 2023543) (lf 2023543))) (node (node (lf 253969) (lf 900819990360948790) (lf 909823892758544420) (lf 253969)) (node (lf 105564995944592) (lf 918839882200645672) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085556881) (lf 9150566947541339553850) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326221) (lf 765686709349597192) (lf 3326221) (lf 3326221))) (node (node (lf 1237015) (lf 1035937874518523976) (lf 114361558761552) (lf 1237015)) (node (lf 855787295844221082) (lf 7379535393577343860780) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 120410617757850) (lf 9150593976835685220424) (lf 120410617757850) (lf 120410617757850)) (node (lf 3309887) (lf 747674506507845644) (lf 3309887) (lf 3309887))) (node (node (lf 4228112407) (lf 1116976278524985368) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 918836583665713204) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 134699301470216) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424627) (lf 8781388850795878055956) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1105927) (lf 918828887084204043) (lf 747687700647411744) (lf 1105927)) (node (lf 24741897609229) (lf 9150620972045170425880) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448781) (lf 8043735279319965663286) (lf 5436448781) (lf 5436448781)) (node (lf 206716307161176) (lf 666607513789169672) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433739) (lf 1116992772206690358) (lf 7674737337554715590692) (lf 1433739)) (node (lf 169328347742228) (lf 954875276826345512) (lf 169328347742228) (lf 169328347742228)) (node (lf 14698569923) (lf 8486403099391829803072) (lf 14698569923) (lf 14698569923)) (node (lf 3293463) (lf 127555697967112) (lf 3293463) (lf 3293463))) (node (node (lf 48929945346069) (lf 116557561495636) (lf 127558248431710) (lf 48929945346069)) (node (lf 69823216705567) (lf 9150449846254446313516) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101321423) (lf 8486484170782192386124) (lf 15101321423) (lf 15101321423)) (node (lf 3260743) (lf 828753600296828940) (lf 3260743) (lf 3260743))) (node (node (lf 2617548835) (lf 864774695634239512) (lf 2617548835) (lf 2617548835)) (node (lf 954875284611965122) (lf 105561572507700) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16040960227) (lf 134705744871444) (lf 16040960227) (lf 16040960227)) (node (lf 3473791) (lf 7305793440084505690132) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 155659) (lf 900803493189845003) (lf 738672808166719510) (lf 155659)) (node (lf 55528088969221) (lf 7379535382582227583000) (lf 55528088969221) (lf 55528088969221)) (node (lf 48933166964805) (lf 1117009263874179124) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523735087) (lf 134701180977188) (lf 8523735087) (lf 8523735087))) (node (node (lf 900799099506311300) (lf 105557411659787) (lf 108863999754272) (lf 900799099506311300)) (node (lf 8707655931444491223180) (lf 112155286732840) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449747535) (lf 7527136375461634375738) (lf 7449747535) (lf 7449747535)) (node (lf 1720444884563509310) (lf 675614716802023432) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14026940553) (lf 900825487650652224) (lf 909828290939273254) (lf 14026940553)) (node (lf 7010591510958326464662) (lf 123153758814248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577519767) (lf 981890280339488832) (lf 16577519767) (lf 16577519767)) (node (lf 3457321) (lf 666609712812425228) (lf 3457321) (lf 3457321))) (node (node (lf 10404224882845061103626) (lf 123154363039840) (lf 127558248497246) (lf 10404224882845061103626)) (node (lf 175926223028256) (lf 954857687458938924) (lf 175926223028256) (lf 175926223028256)) (node (lf 17181712606) (lf 1008922873220038740) (lf 17181712606) (lf 17181712606)) (node (lf 3211615) (lf 891813890684928012) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1204363) (lf 100064618266664) (lf 127555698081814) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 7527172385566955733016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035269) (lf 136347898544180) (lf 128107132035269) (lf 128107132035269)) (node (lf 2007267) (lf 134706147754094) (lf 2007267) (lf 2007267))) (node (node (lf 9887797121270329483274) (lf 126450682724363) (lf 792724804888477732) (lf 9887797121270329483274)) (node (lf 12819226795) (lf 1116992771199516712) (lf 12819226795) (lf 12819226795)) (node (lf 16040845519) (lf 918836585276473402) (lf 16040845519) (lf 16040845519)) (node (lf 3383707) (lf 7231862342004387381256) (lf 3383707) (lf 3383707))) (node (node (lf 7748434236364146507923) (lf 1116998268757737483) (lf 909828291207708714) (lf 7748434236364146507923)) (node (lf 1531963) (lf 1116987273641361452) (lf 1531963) (lf 1531963)) (node (lf 66526426767385) (lf 918844283602698312) (lf 66526426767385) (lf 66526426767385)) (node (lf 3522869) (lf 6272568601973985820684) (lf 3522869) (lf 3522869))) (node (node (lf 12617728148) (lf 136347898544139) (lf 1044949476047454278) (lf 12617728148)) (node (lf 4765294659) (lf 837769590141796404) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 1117012562812010586) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162479) (lf 7010438369321756573716) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630683653) (lf 126450682626059) (lf 828755800259641370) (lf 4630683653)) (node (lf 10994466657705893576714) (lf 954846692342661144) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198019) (lf 8043681236124437119030) (lf 13893198019) (lf 13893198019)) (node (lf 8523800679) (lf 16443572312) (lf 8523800679) (lf 8523800679))) (node (node (lf 385035) (lf 954863185889493046) (lf 1071953479344177188) (lf 385035)) (node (lf 3557187603) (lf 105559827677224) (lf 3557187603) (lf 3557187603)) (node (lf 941365585509941392) (lf 9150593969139103825978) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3260687) (lf 882802293115224072) (lf 3260687) (lf 3260687))) (node (node (lf 10256632915856673923078) (lf 109960223506504) (lf 909831590145245246) (lf 10256632915856673923078)) (node (lf 12685107373) (lf 8264979109117012951084) (lf 12685107373) (lf 12685107373)) (node (lf 745549) (lf 109959619313736) (lf 745549) (lf 745549)) (node (lf 3440961) (lf 909804095509102604) (lf 3440961) (lf 3440961))) (node (node (lf 12819095707) (lf 7084324427007554584600) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 102261292744756) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394310) (lf 1103490769484300296) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424633) (lf 7453250299084138692628) (lf 3424633) (lf 3424633)))) (node (node (node (lf 581639) (lf 1008900883591462956) (lf 891802890870751264) (lf 581639)) (node (lf 164929764409356) (lf 819749693805658152) (lf 164929764409356) (lf 164929764409356)) (node (lf 114912724082829) (lf 954863185017077814) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153058410315284712) (lf 828743704423596040) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1695879) (lf 864793387331960843) (lf 1071946878650351652) (lf 1695879)) (node (lf 11437512784544503578646) (lf 1117004865827602472) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973385285) (lf 8043699256020504772672) (lf 5973385285) (lf 5973385285)) (node (lf 3195163) (lf 7453367386077380771848) (lf 3195163) (lf 3195163))) (node (node (lf 18143619751945) (lf 1117009263874179083) (lf 936853188446388286) (lf 18143619751945)) (node (lf 96114251527134608588390430) (lf 8265042159511796252716) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1008928926708908190) (lf 8486511192379956658252) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162443) (lf 828755799320117260) (lf 3162443) (lf 3162443))) (node (node (lf 11476967587) (lf 981868287690702872) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 1008916274136809524) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906463915) (lf 1103490770423824406) (lf 15906463915) (lf 15906463915)) (node (lf 83571943735320) (lf 8191246162823429537812) (lf 83571943735320) (lf 83571943735320))))) (node (node (node (node (lf 548883) (lf 1008889888475185176) (lf 792727002972241942) (lf 548883)) (node (lf 11544076450) (lf 8264979098121896673304) (lf 11544076450) (lf 11544076450)) (node (lf 48933166964745) (lf 1035947767908483124) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911023) (lf 1103486373450989606) (lf 16040911023) (lf 16040911023))) (node (node (lf 106507) (lf 112159514787892) (lf 15570763808) (lf 106507)) (node (lf 1433647) (lf 6711312424) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 864793389747929146) (lf 6375989319) (lf 6375989319)) (node (lf 17248821441) (lf 765686706262507528) (lf 17248821441) (lf 17248821441))) (node (node (lf 1543675923) (lf 954868683179196480) (lf 127555698212902) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 126452293746728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135254024700054) (lf 1008911878103760960) (lf 135254024700054) (lf 135254024700054)) (node (lf 3244331) (lf 792714907673067532) (lf 3244331) (lf 3244331))) (node (node (lf 14698143899) (lf 136348502524004) (lf 882809986475393086) (lf 14698143899)) (node (lf 106115691421873) (lf 9150566939844758159404) (lf 106115691421873) (lf 106115691421873)) (node (lf 6778806307) (lf 9150621005030519259220) (lf 6778806307) (lf 6778806307)) (node (lf 3342687) (lf 7674737324360576057356) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597587) (lf 109960223064104) (lf 882787996242837526) (lf 1597587)) (node (lf 127005875298467) (lf 900803495069286424) (lf 127005875298467) (lf 127005875298467)) (node (lf 1044949476249747652) (lf 8043618185729653817398) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2023635) (lf 134704134553680) (lf 2023635) (lf 2023635))) (node (node (lf 13758505101) (lf 9060728884) (lf 747687704002871332) (lf 13758505101)) (node (lf 16040583343) (lf 918836583665713192) (lf 16040583343) (lf 16040583343)) (node (lf 5436448785) (lf 8043735281518988918842) (lf 5436448785) (lf 5436448785)) (node (lf 3260681) (lf 828753600028393480) (lf 3260681) (lf 3260681))) (node (node (lf 10268876947) (lf 918844280247222279) (lf 7453340383171314171946) (lf 10268876947)) (node (lf 1414164371814563866) (lf 7527091331768779194412) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52232909840411) (lf 9150539933640156676168) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359035) (lf 6125012663782550487052) (lf 3359035) (lf 3359035))) (node (node (lf 1302559) (lf 864774695634141208) (lf 1071971067906162768) (lf 1302559)) (node (lf 13624713411) (lf 954863182198259764) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777123) (lf 9150621011627589025888) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375473) (lf 101165002129428) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11074084997) (lf 136347495235595) (lf 101166882177050) (lf 11074084997)) (node (lf 102815948431523) (lf 9150566928849641881624) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 9150485880549023481910) (lf 1679437) (lf 1679437)) (node (lf 2040055) (lf 6272523563778688778248) (lf 2040055) (lf 2040055))) (node (node (lf 647215) (lf 1008906381149601846) (lf 936849888569327652) (lf 647215)) (node (lf 12282388627) (lf 918844280247222312) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 102263037919290) (lf 1728595) (lf 1728595)) (node (lf 3195157) (lf 96766150770696) (lf 3195157) (lf 3195157))) (node (node (lf 12282175639) (lf 1035940073541779532) (lf 107763951403076) (lf 12282175639)) (node (lf 1548461) (lf 837764097147093036) (lf 1548461) (lf 1548461)) (node (lf 1826911) (lf 8043735291414593568844) (lf 1826911) (lf 1826911)) (node (lf 3178821) (lf 792723703766220812) (lf 3178821) (lf 3178821))) (node (node (lf 14966841503) (lf 8043555118842196099096) (lf 14966841503) (lf 14966841503)) (node (lf 97926681115941660810297348) (lf 900825483422728244) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266164902) (lf 1103472078054785036) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539321) (lf 891809493175287828) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1630343) (lf 94567328940076) (lf 101166210138144) (lf 1630343)) (node (lf 103915728511147) (lf 918828887084204072) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724033677) (lf 981884782781349942) (lf 114912724033677) (lf 114912724033677)) (node (lf 1153058410180968632) (lf 666607517547266056) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 7600842271574581133446) (lf 954865381221548043) (lf 101166882275366) (lf 7600842271574581133446)) (node (lf 101717107957911) (lf 116554944118824) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544182333624451366932) (lf 9150503900445091135552) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3178785) (lf 8781532959386884407304) (lf 3178785) (lf 3178785))) (node (node (lf 10330573015638421438472) (lf 1035947767908483083) (lf 107764488273988) (lf 10330573015638421438472)) (node (lf 106115691372719) (lf 900814491930394668) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510338081) (lf 1117004865827799116) (lf 6510338081) (lf 6510338081)) (node (lf 3342667) (lf 765688908372852748) (lf 3342667) (lf 3342667))) (node (node (lf 12013854883) (lf 1116976278525083672) (lf 12013854883) (lf 12013854883)) (node (lf 12027628456416746422278) (lf 109959619084340) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130857723248842) (lf 16443113504) (lf 130857723248842) (lf 130857723248842)) (node (lf 774702701744422923) (lf 6272586621870053474326) (lf 774702701744422923) (lf 774702701744422923))))) (node (node (node (node (lf 1138821) (lf 1035911484024225803) (lf 891809493309505558) (lf 1138821)) (node (lf 11544076420) (lf 837753102030815256) (lf 11544076420) (lf 11544076420)) (node (lf 48933703852041) (lf 1035951066443415604) (lf 48933703852041) (lf 48933703852041)) (node (lf 3014736) (lf 16443179184) (lf 3014736) (lf 3014736))) (node (node (lf 1155211) (lf 119856096297012) (lf 104459510726688) (lf 1155211)) (node (lf 4228243495) (lf 837769590141796392) (lf 4228243495) (lf 4228243495)) (node (lf 14027448519) (lf 8043681238323460374586) (lf 14027448519) (lf 14027448519)) (node (lf 3252619) (lf 882780298318970888) (lf 3252619) (lf 3252619))) (node (node (lf 10403094675) (lf 981890281211904064) (lf 891803991590617126) (lf 10403094675)) (node (lf 136901614297241) (lf 864785690750517292) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526963769429) (lf 9150620994035402981440) (lf 66526963769429) (lf 66526963769429)) (node (lf 3391789) (lf 7305577262904345001996) (lf 3391789) (lf 3391789))) (node (node (lf 120409073901723) (lf 8456536075) (lf 127556100227134) (lf 120409073901723)) (node (lf 106115557171377) (lf 9150593961442522431532) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859779) (lf 8486511200076538052698) (lf 1859779) (lf 1859779)) (node (lf 3391845) (lf 1071933684510818316) (lf 3391845) (lf 3391845)))) (node (node (node (lf 872488965) (lf 116553870016523) (lf 936831191771381782) (lf 872488965)) (node (lf 1035927981531652230) (lf 8043699234030272217112) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99739700883462732043010058) (lf 7379562420672666271798) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1728691) (lf 134705745215550) (lf 1728691) (lf 1728691))) (node (node (lf 112711552835717) (lf 837769590141796363) (lf 101166882258980) (lf 112711552835717)) (node (lf 105564995961004) (lf 102261292744744) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085573325) (lf 9150539925943575281722) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195149) (lf 747672310840082440) (lf 3195149) (lf 3195149))) (node (node (lf 14295441557) (lf 954873077803057163) (lf 104465954111550) (lf 14295441557)) (node (lf 105015911276699) (lf 819749696892747820) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410684874907) (lf 9150566955237920948296) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522875) (lf 693631314334793740) (lf 3522875) (lf 3522875))) (node (node (lf 6375612447) (lf 981868287690604568) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 1116992771199516724) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 126452293746788) (lf 131407277777095) (lf 131407277777095)) (node (lf 3482023) (lf 6125057704176870785044) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 94567328546860) (lf 101165405241370) (lf 13221601413)) (node (lf 12550791339) (lf 9150593950447406153752) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 8265060179407863906358) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023607) (lf 7453115184498247565320) (lf 2023607) (lf 2023607))) (node (node (lf 1302673) (lf 100064618643510) (lf 7305766427282834440228) (lf 1302673)) (node (lf 169328347856932) (lf 109957874253864) (lf 169328347856932) (lf 169328347856932)) (node (lf 14295916691) (lf 7822320312737077985344) (lf 14295916691) (lf 14295916691)) (node (lf 3162391) (lf 882806691161735176) (lf 3162391) (lf 3162391))) (node (node (lf 6715326495144419672198) (lf 981901273039798283) (lf 1071965574777389126) (lf 6715326495144419672198)) (node (lf 35738356211759) (lf 8043645201829859950636) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913288357382577569822) (lf 9150539935839179931724) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3342661) (lf 7453223273088327909388) (lf 3342661) (lf 3342661))) (node (node (lf 10625612834976808763408) (lf 9150359763266782461976) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 117111747322053) (lf 1008911876090232884) (lf 117111747322053) (lf 117111747322053)) (node (lf 16644907238) (lf 134705744805900) (lf 16644907238) (lf 16644907238)) (node (lf 3359103) (lf 891813891221798932) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79790579942186610048679940) (lf 1116987273641295883) (lf 909820588183601184) (lf 79790579942186610048679940)) (node (lf 97318390243469) (lf 94564711235624) (lf 97318390243469) (lf 97318390243469)) (node (lf 936861435992506508) (lf 1008906380545622070) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007277) (lf 6124994647185017716744) (lf 2007277) (lf 2007277))) (node (node (lf 5435957261) (lf 102263910334522) (lf 909823892892762150) (lf 5435957261)) (node (lf 101717107859607) (lf 1008926169741606952) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098995421161226388) (lf 954868680830386240) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326241) (lf 909801897425715208) (lf 3326241) (lf 3326241))) (node (node (lf 101715094446217) (lf 119855223881739) (lf 108863999901766) (lf 101715094446217)) (node (lf 7084410014100092207262) (lf 918828888695078956) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510288977) (lf 8265123246295321624660) (lf 6510288977) (lf 6510288977)) (node (lf 3342673) (lf 855780695619387404) (lf 3342673) (lf 3342673))) (node (node (lf 8338730055520019054755) (lf 7379517368183718068248) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007083520195) (lf 112156897542196) (lf 127007083520195) (lf 127007083520195)) (node (lf 130857051963562) (lf 134704133701664) (lf 130857051963562) (lf 130857051963562)) (node (lf 83572212269080) (lf 855766396733489174) (lf 83572212269080) (lf 83572212269080)))))) (node (node (node (node (node (lf 286725) (lf 864774695634010123) (lf 6272631657866327261206) (lf 286725)) (node (lf 55528357437477) (lf 9150404799263056248856) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486430125394151096454) (lf 1008922871206674484) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735143) (lf 134702523777060) (lf 8523735143) (lf 8523735143))) (node (node (lf 110511187435657) (lf 100059182432267) (lf 11811880992) (lf 110511187435657)) (node (lf 130303739076749) (lf 102258474123304) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 1035927978309894198) (lf 5436465227) (lf 5436465227)) (node (lf 69826438225983) (lf 7231799291609604079624) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879456909) (lf 102263642112058) (lf 855785095410728998) (lf 11879456909)) (node (lf 105015642742935) (lf 123152013983784) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577716423) (lf 981890278594658368) (lf 16577716423) (lf 16577716423)) (node (lf 3309863) (lf 1071931485487562760) (lf 3309863) (lf 3309863))) (node (node (lf 101165338640520) (lf 1035951066443415563) (lf 999913478834339920) (lf 101165338640520)) (node (lf 860289795624386718) (lf 954857685714108460) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 141302345490641) (lf 1008922871475208276) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277145) (lf 999895883695505420) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1204359) (lf 9060122664) (lf 891813891356016662) (lf 1204359)) (node (lf 30239724199971) (lf 864774698050256920) (lf 30239724199971) (lf 30239724199971)) (node (lf 128107132035271) (lf 8456536116) (lf 128107132035271) (lf 128107132035271)) (node (lf 679987) (lf 134704134488144) (lf 679987) (lf 679987))) (node (node (lf 9887652990688889487364) (lf 6711312395) (lf 1071971067906097184) (lf 9887652990688889487364)) (node (lf 12819243183) (lf 981884780365135912) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 7822338323837052616762) (lf 16040714443) (lf 16040714443)) (node (lf 3482023) (lf 6272631650169745866760) (lf 3482023) (lf 3482023))) (node (node (lf 14161207443) (lf 1035933476472012864) (lf 909823893161197610) (lf 14161207443)) (node (lf 136351858475160) (lf 1008900880973856812) (lf 136351858475160) (lf 136351858475160)) (node (lf 66526963769417) (lf 918844281857867848) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391797) (lf 1044916486805815308) (lf 3391797) (lf 3391797))) (node (node (lf 12684845197) (lf 126452897923174) (lf 1044949475913236548) (lf 12684845197)) (node (lf 1153027620231119024) (lf 9150620983040286703660) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1603336999258325028) (lf 119855223963738) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424615) (lf 6124994653782087483412) (lf 3424615) (lf 3424615)))) (node (node (node (lf 2483134469) (lf 9060515880) (lf 6272640667264605274138) (lf 2483134469)) (node (lf 162730472669192) (lf 8265096191712208519192) (lf 162730472669192) (lf 162730472669192)) (node (lf 120410282221763) (lf 864791190724673590) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523817079) (lf 1103503968455868496) (lf 8523817079) (lf 8523817079))) (node (node (lf 385041) (lf 918834388870463542) (lf 936845490522816548) (lf 385041)) (node (lf 1466419) (lf 954868679756480552) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 981886981804605498) (lf 123709085524113) (lf 123709085524113)) (node (lf 3162383) (lf 1044928581165465608) (lf 3162383) (lf 3162383))) (node (node (lf 84022336846697872777953286) (lf 1035937872303685643) (lf 12349472856) (lf 84022336846697872777953286)) (node (lf 855787295844155546) (lf 7527109346167288709164) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999919527894007962) (lf 1008916276150272072) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3350935) (lf 765688905285763084) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 83571339755544) (lf 6375596055) (lf 6375596055)) (node (lf 42336097181763) (lf 954865381221548084) (lf 42336097181763) (lf 42336097181763)) (node (lf 127008828350631) (lf 134701986676744) (lf 127008828350631) (lf 127008828350631)) (node (lf 3252619) (lf 792724803814735892) (lf 3252619) (lf 3252619)))) (node (node (node (lf 73735) (lf 954857684640038923) (lf 765702099425329184) (lf 73735)) (node (lf 1351104630041640972) (lf 1035911485635477528) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5167947789) (lf 8265096208204882935862) (lf 5167947789) (lf 5167947789)) (node (lf 25233924184) (lf 6051198663690790535176) (lf 25233924184) (lf 25233924184))) (node (node (lf 1695883) (lf 1116992772475125814) (lf 891802892078989348) (lf 1695883)) (node (lf 1499191) (lf 981896874993221672) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 9150485886046581620800) (lf 14698569875) (lf 14698569875)) (node (lf 3326231) (lf 1071957875511640072) (lf 3326231) (lf 3326231))) (node (node (lf 18143619768329) (lf 1035944471588290644) (lf 882809992917844030) (lf 18143619768329)) (node (lf 69823216672815) (lf 7527172396562072010796) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321375) (lf 9150566957436944203852) (lf 15101321375) (lf 15101321375)) (node (lf 3293511) (lf 7305658327697637818380) (lf 3293511) (lf 3293511))) (node (node (lf 2885984291) (lf 900803493190074392) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 918844280247222324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040960203) (lf 1103472078725873686) (lf 16040960203) (lf 16040960203)) (node (lf 3539327) (lf 882786896731209748) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 286731) (lf 918817895927611416) (lf 6272640665065582018582) (lf 286731)) (node (lf 29140078338053) (lf 7527109335172172431384) (lf 29140078338053) (lf 29140078338053)) (node (lf 40136939708425) (lf 116556688949300) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438291535) (lf 134705745002532) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 900803497552822404) (lf 105562444922932) (lf 114361557975072) (lf 900803497552822404)) (node (lf 8707709976289488486540) (lf 116553870114856) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302214727) (lf 7822284280641524072506) (lf 5302214727) (lf 5302214727)) (node (lf 1720444884026638398) (lf 1044917586049024008) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14027202705) (lf 900825487919087680) (lf 936849888703545382) (lf 14027202705)) (node (lf 9076653869361651925158) (lf 136347495727144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254830104774) (lf 1008911876358930496) (lf 135254830104774) (lf 135254830104774)) (node (lf 3522857) (lf 6051198665889813790732) (lf 3522857) (lf 3522857))) (node (node (lf 10404368998033136959498) (lf 123153758814219) (lf 130857454469230) (lf 10404368998033136959498)) (node (lf 175926223028256) (lf 8265123224305089069100) (lf 175926223028256) (lf 175926223028256)) (node (lf 17181712592) (lf 1035944469373681748) (lf 17181712592) (lf 17181712592)) (node (lf 3244383) (lf 101164465717260) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1335435) (lf 102258474024971) (lf 1071957876451164182) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 7822320290746845429784) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455598217) (lf 7379535399074901999670) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007251) (lf 134702926594110) (lf 2007251) (lf 2007251))) (node (node (lf 9731940485) (lf 136348502523956) (lf 828753601907441700) (lf 9731940485)) (node (lf 16040452267) (lf 100064014286888) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 8486421110491804434490) (lf 1712209) (lf 1712209)) (node (lf 3178761) (lf 738665111585325064) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 1116998270033264704) (lf 101166478983210) (lf 1220629)) (node (lf 34638576050203) (lf 94566456131628) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691792317210304249880) (lf 8043735289215570313288) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3359031) (lf 792716007184711692) (lf 3359031) (lf 3359031))) (node (node (lf 12617728140) (lf 774702701744554008) (lf 127556637098054) (lf 12617728140)) (node (lf 5033730115) (lf 864791188308672564) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219142) (lf 1035951066443448416) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3285391) (lf 675621313871790100) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 126453166161960) (lf 7010528444612839030810) (lf 4630814725)) (node (lf 10994520700901422022666) (lf 8265123213309972791320) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14698537163) (lf 8265042165009354391606) (lf 14698537163) (lf 14698537163)) (node (lf 8523800631) (lf 134705745477726) (lf 8523800631) (lf 8523800631))) (node (node (lf 385031) (lf 981884783385329718) (lf 855785095276511268) (lf 385031)) (node (lf 3959873587) (lf 1035933474257109032) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322190992) (lf 1008908579568877626) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293455) (lf 891809492369981448) (lf 3293455) (lf 3293455))) (node (node (lf 10256632915856606773254) (lf 954875276826345483) (lf 104465416519742) (lf 10256632915856606773254)) (node (lf 1548475) (lf 837764095402262572) (lf 1548475) (lf 1548475)) (node (lf 794709) (lf 9150620998433449492552) (lf 794709) (lf 794709)) (node (lf 3473729) (lf 76971719786508) (lf 3473729) (lf 3473729))) (node (node (lf 14966579355) (lf 7379472332187444281368) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 1035930175722176564) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394278) (lf 134699301928968) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3449251) (lf 8191120062033862934548) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122439) (lf 1008900880973791243) (lf 90165859352608) (lf 1122439)) (node (lf 1351104630041640972) (lf 837764092583575592) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 112713566560397) (lf 8265123229802647207990) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445854497302812360888) (lf 7010429355525432049672) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1433759) (lf 864793392365174842) (lf 792727004045983782) (lf 1433759)) (node (lf 11437512780695877238806) (lf 112158642372648) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973385237) (lf 8265060184905422045248) (lf 5973385237) (lf 5973385237)) (node (lf 3244315) (lf 7674728314962298044424) (lf 3244315) (lf 3244315))) (node (node (lf 48930482233365) (lf 116557293273172) (lf 104465953390654) (lf 48930482233365)) (node (lf 106115691405495) (lf 900814490185564204) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 9150593979034708475980) (lf 1843297) (lf 1843297)) (node (lf 3195211) (lf 7305676342096147333132) (lf 3195211) (lf 3195211))) (node (node (lf 12013838499) (lf 1008889885857579032) (lf 12013838499) (lf 12013838499)) (node (lf 954875284611965060) (lf 109957874253876) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16040878251) (lf 134705744887830) (lf 16040878251) (lf 16040878251)) (node (lf 83565568262155) (lf 7674755343157132083220) (lf 83565568262155) (lf 83565568262155))))) (node (node (node (node (lf 548899) (lf 1008889885857349643) (lf 7305676347593705472022) (lf 548899)) (node (lf 94569074278532) (lf 837753100285984792) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852101) (lf 1117012562409111604) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407076245678) (lf 134701315194918) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 221195) (lf 116557292929076) (lf 130854232637472) (lf 221195)) (node (lf 3154468903) (lf 126450682724392) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 9150449853951027707962) (lf 7449731143) (lf 7449731143)) (node (lf 141303889002688) (lf 96766150311944) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1812111379) (lf 954868679756480523) (lf 1071957877524906022) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 136347898544168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135254830006422) (lf 1035933474257403968) (lf 135254830006422) (lf 135254830006422)) (node (lf 3260715) (lf 828743704692031500) (lf 3260715) (lf 3260715))) (node (node (lf 12550627475) (lf 136347495727115) (lf 7674737351848366751806) (lf 12550627475)) (node (lf 106115691389105) (lf 981879285223211052) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892579) (lf 1035944470984310868) (lf 1892579) (lf 1892579)) (node (lf 3490145) (lf 8191246158425383026700) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597603) (lf 109960491499560) (lf 7674737329858134196246) (lf 1597603)) (node (lf 819750800901554310) (lf 8486403077401597247512) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 936859236700815496) (lf 8264979114614571089974) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023603) (lf 16443179096) (lf 2023603) (lf 2023603))) (node (node (lf 112711552868493) (lf 8456142859) (lf 7231889378995314442276) (lf 112711552868493)) (node (lf 106114751783085) (lf 954865381221548072) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223433) (lf 8265096210403906191418) (lf 6510223433) (lf 6510223433)) (node (lf 3293449) (lf 7231871349203642138632) (lf 3293449) (lf 3293449))) (node (node (lf 117108257235091) (lf 918844280247222283) (lf 8191210146121038413866) (lf 117108257235091)) (node (lf 1414162721943142426) (lf 7822239236948668891180) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066955) (lf 954873080621727816) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391803) (lf 6272586616372495335436) (lf 3391803) (lf 3391803))) (node (node (lf 2214846491) (lf 900803493189976088) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 981884780365135924) (lf 14161584323) (lf 14161584323)) (node (lf 128108608643271) (lf 1035951068054077536) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408241) (lf 891794094777696276) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221568645) (lf 9060728872) (lf 909823892087455770) (lf 13221568645)) (node (lf 11611234467) (lf 981868290106933272) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921925) (lf 900819989488533558) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130743) (lf 792710509358055432) (lf 16712130743) (lf 16712130743))) (node (node (lf 81605370723245044590002182) (lf 1008906378532012043) (lf 101166076330020) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 954873077803057192) (lf 12550824099) (lf 12550824099)) (node (lf 1745107) (lf 9150620990736868098106) (lf 1745107) (lf 1745107)) (node (lf 3227925) (lf 127555161096200) (lf 3227925) (lf 3227925))) (node (node (lf 100615985488019) (lf 1035940071326973963) (lf 936857585956028486) (lf 100615985488019)) (node (lf 1564735) (lf 7379562415175108132908) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 8265096220299510841420) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195205) (lf 828752500785184780) (lf 3195205) (lf 3195205))) (node (node (lf 999903581552459926) (lf 8264916047727113371672) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 112713432342723) (lf 918839882200645684) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870067985174806694) (lf 134701986709516) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3187075) (lf 936845489449074708) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 1035922479140667403) (lf 891803990382395424) (lf 1122313)) (node (lf 97318390292621) (lf 954857684640038952) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 1008906378800791606) (lf 130306155323533) (lf 130306155323533)) (node (lf 2105589) (lf 1044916486537379848) (lf 2105589) (lf 2105589))) (node (node (lf 1187857) (lf 981886979388424203) (lf 855780697364217894) (lf 1187857)) (node (lf 105015777091751) (lf 1035944469373550632) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 918839885556187200) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211553) (lf 7674737322161552801800) (lf 3211553) (lf 3211553))) (node (node (lf 84122774184073) (lf 1117012562409111563) (lf 127556503666756) (lf 84122774184073)) (node (lf 106115691372703) (lf 7822338316140471222316) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690018385) (lf 112158642569292) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178833) (lf 8191120057635816423436) (lf 3178833) (lf 3178833))) (node (node (lf 15235080355) (lf 83571339853848) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 954875276826345524) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857723248810) (lf 16443179040) (lf 130857723248810) (lf 130857723248810)) (node (lf 83566373568519) (lf 7305604289999667413014) (lf 83566373568519) (lf 83566373568519))))) (node (node (node (node (lf 1204357) (lf 1116976279532273688) (lf 96767090294806) (lf 1204357)) (node (lf 1368103) (lf 7379562404179991855128) (lf 1368103) (lf 1368103)) (node (lf 12101460473106039078920) (lf 1117015860944044084) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 974947) (lf 134702926528574) (lf 974947) (lf 974947))) (node (node (lf 1269899) (lf 123154362794036) (lf 891820483057057824) (lf 1269899)) (node (lf 7449468967) (lf 864791188308672552) (lf 7449468967) (lf 7449468967)) (node (lf 14966989007) (lf 8265042167208377647162) (lf 14966989007) (lf 14966989007)) (node (lf 3260675) (lf 909801896485847048) (lf 3260675) (lf 3260675))) (node (node (lf 12013707411) (lf 1008911876090232843) (lf 936839987864404006) (lf 12013707411)) (node (lf 136902151184537) (lf 900814488306352172) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332287332377) (lf 1116998269160849472) (lf 53332287332377) (lf 53332287332377)) (node (lf 3440941) (lf 7453151215494289850380) (lf 3440941) (lf 3440941))) (node (node (lf 120409073868947) (lf 9329164388) (lf 7674737355146901635140) (lf 120409073868947)) (node (lf 141300197695665) (lf 1008900882987483180) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859747) (lf 9150593986731289870426) (lf 1859747) (lf 1859747)) (node (lf 3424613) (lf 1044957168736649228) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1409359877) (lf 119852807553035) (lf 127553415872534) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 918817893578801176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175202411205714526218) (lf 7527136373262611120182) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1108019663920054450) (lf 1103490773510832196) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 13758734477) (lf 837769595577647158) (lf 855780697230000164) (lf 13758734477)) (node (lf 97318457409680) (lf 1116994970222805032) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085573321) (lf 954865384040333370) (lf 123709085573321) (lf 123709085573321)) (node (lf 3244301) (lf 8781397851398063046664) (lf 3244301) (lf 3244301))) (node (node (lf 117108257235077) (lf 981894678989979720) (lf 107764488994884) (lf 117108257235077)) (node (lf 105015911211163) (lf 8486322023603420708908) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060489244874) (lf 981894678385999944) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162431) (lf 8191048000041778364428) (lf 3162431) (lf 3162431))) (node (node (lf 2080595991) (lf 1008889885857480728) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 100064014286900) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 136347898544228) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539313) (lf 792723704303091732) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11074183301) (lf 819749693805658123) (lf 7674737332057157451802) (lf 11074183301)) (node (lf 12550758563) (lf 1008889887871205400) (lf 12550758563) (lf 12550758563)) (node (lf 5167996941) (lf 918834386253217846) (lf 5167996941) (lf 5167996941)) (node (lf 2039929) (lf 630578720528236552) (lf 2039929) (lf 2039929))) (node (node (lf 1433745) (lf 100062269456395) (lf 7674701308757696561188) (lf 1433745)) (node (lf 169328347856916) (lf 1035937872303685672) (lf 169328347856916) (lf 169328347856916)) (node (lf 1794259) (lf 8043681241621995257920) (lf 1794259) (lf 1794259)) (node (lf 3211543) (lf 891813890416492552) (lf 3211543) (lf 3211543))) (node (node (lf 1253401) (lf 1008922873824018516) (lf 114361021169744) (lf 1253401)) (node (lf 69823350956087) (lf 8265006130714777223212) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321435) (lf 954875279644983372) (lf 15101321435) (lf 15101321435)) (node (lf 3162439) (lf 1044925282898968588) (lf 3162439) (lf 3162439))) (node (node (lf 10625756950164884619280) (lf 774702707247513624) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 112713432342661) (lf 105559827677236) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638249672) (lf 1103472078591655956) (lf 15638249672) (lf 15638249672)) (node (lf 3383707) (lf 127555698065428) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79791760533807327459983364) (lf 1116987274916986924) (lf 999892582073188384) (lf 79791760533807327459983364)) (node (lf 130304007577765) (lf 1035922479140667432) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027697804) (lf 1035927976699265078) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007229) (lf 6272568599774962565128) (lf 2007229) (lf 2007229))) (node (node (lf 2214731785) (lf 1035930175722176523) (lf 936845490657034278) (lf 2214731785)) (node (lf 135802102669479) (lf 119853479051304) (lf 135802102669479) (lf 135802102669479)) (node (lf 134154714382484) (lf 8486457142587358347328) (lf 134154714382484) (lf 134154714382484)) (node (lf 3162407) (lf 936823495189987336) (lf 3162407) (lf 3162407))) (node (node (lf 828746454143238280) (lf 119856096591962) (lf 127556637884486) (lf 828746454143238280)) (node (lf 864796144299327662) (lf 9150503889449974857772) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6510288929) (lf 981901273710936148) (lf 6510288929) (lf 6510288929)) (node (lf 3391829) (lf 891809492638416908) (lf 3391829) (lf 3391829))) (node (node (lf 1351717) (lf 7822239225953552613400) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 1035940071326974004) (lf 13893181639) (lf 13893181639)) (node (lf 1941709) (lf 16442392608) (lf 1941709) (lf 1941709)) (node (lf 819738704125280280) (lf 891795194289324054) (lf 819738704125280280) (lf 819738704125280280)))))) (node (node (node (node (node (lf 548869) (lf 900803493189844999) (lf 792723704437309462) (lf 548869)) (node (lf 29139809902597) (lf 819738703521300504) (lf 29139809902597) (lf 29139809902597)) (node (lf 1646665) (lf 116554944118836) (lf 1646665) (lf 1646665)) (node (lf 7449927759) (lf 1103489671851704356) (lf 7449927759) (lf 7449927759))) (node (node (lf 684626317392527492) (lf 102258474123275) (lf 15570698272) (lf 684626317392527492)) (node (lf 6936768500368374268044) (lf 105557411659816) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465223) (lf 1116992771602710582) (lf 5436465223) (lf 5436465223)) (node (lf 1720444884563640414) (lf 7305586267904576503816) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14026940557) (lf 102263037575179) (lf 882806693175001126) (lf 14026940557)) (node (lf 135802505322663) (lf 1035951066443415592) (lf 135802505322663) (lf 135802505322663)) (node (lf 14966907031) (lf 8486484164185122619456) (lf 14966907031) (lf 14966907031)) (node (lf 3408169) (lf 5534689831825006821388) (lf 3408169) (lf 3408169))) (node (node (lf 101165338624136) (lf 1117015861950873696) (lf 127557308973136) (lf 101165338624136)) (node (lf 1581121) (lf 8486457131592242069548) (lf 1581121) (lf 1581121)) (node (lf 140752589668560) (lf 8486511196778003169364) (lf 140752589668560) (lf 140752589668560)) (node (lf 3342681) (lf 127555161128972) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1335431) (lf 3489988619) (lf 936849887629803542) (lf 1335431)) (node (lf 56628540203047) (lf 9150449835259330035736) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455614601) (lf 1117019159478976564) (lf 114912455614601) (lf 114912455614601)) (node (lf 1666396739890462770) (lf 16443113560) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9887797105876965343236) (lf 9328951348) (lf 15569977376) (lf 9887797105876965343236)) (node (lf 16040468655) (lf 1008906378532012072) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 8043699252721969889338) (lf 14966972615) (lf 14966972615)) (node (lf 3514795) (lf 792723703497785352) (lf 3514795) (lf 3514795))) (node (node (lf 12013756563) (lf 1035933474257109003) (lf 96768432472106) (lf 12013756563)) (node (lf 1116998273120780440) (lf 94564711301164) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 53332287234073) (lf 8486421118188385828936) (lf 53332287234073) (lf 53332287234073)) (node (lf 3424565) (lf 8781316788803793485836) (lf 3424565) (lf 3424565))) (node (node (lf 12684796045) (lf 126452293746699) (lf 127556502880324) (lf 12684796045)) (node (lf 1153027620096901296) (lf 1035922480751755308) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 195719848296484) (lf 9150621008329054142554) (lf 195719848296484) (lf 195719848296484)) (node (lf 3457383) (lf 792716007721582612) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630618117) (lf 9328951336) (lf 828753601236353050) (lf 4630618117)) (node (lf 1400875) (lf 954846690597830680) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 9150449851752004452406) (lf 13758980291) (lf 13758980291)) (node (lf 8121147495) (lf 134705745363024) (lf 8121147495) (lf 8121147495))) (node (node (lf 647185) (lf 954863185621057590) (lf 96768029818916) (lf 647185)) (node (lf 3691421747) (lf 981890277923356712) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322191048) (lf 1008908577824047162) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3211535) (lf 101166882029576) (lf 3211535) (lf 3211535))) (node (node (lf 10256524826167014998022) (lf 1117002667811340360) (lf 15570763952) (lf 10256524826167014998022)) (node (lf 846779546229620890) (lf 7822257251347178405932) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 794715) (lf 1035937872303915080) (lf 794715) (lf 794715)) (node (lf 3375425) (lf 882782497342226444) (lf 3375425) (lf 3375425))) (node (node (lf 6375858207) (lf 774702702281457688) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 981886979388424244) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 134702523547656) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375481) (lf 828753600833699860) (lf 3375481) (lf 3375481)))) (node (node (node (lf 188423) (lf 981879282806915083) (lf 96768029392928) (lf 188423)) (node (lf 164929764409380) (lf 1116976278928293912) (lf 164929764409380) (lf 164929764409380)) (node (lf 114912724082885) (lf 954863183272247350) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905775456441) (lf 6124985639985762959368) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1302663) (lf 100064618856502) (lf 936838888352776228) (lf 1302663)) (node (lf 34638307581975) (lf 1008918473160097832) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 900825487046672448) (lf 1744981) (lf 1744981)) (node (lf 3408153) (lf 855758701897170952) (lf 3408153) (lf 3408153))) (node (node (lf 48930482233367) (lf 1035944469373550603) (lf 891817192172601406) (lf 48930482233367)) (node (lf 69823216672799) (lf 7822320301741961707564) (lf 69823216672799) (lf 69823216672799)) (node (lf 14967070927) (lf 981896877409255500) (lf 14967070927) (lf 14967070927)) (node (lf 3342663) (lf 8191102043237306908684) (lf 3342663) (lf 3342663))) (node (node (lf 2886000675) (lf 918817891967991832) (lf 2886000675) (lf 2886000675)) (node (lf 918844288368394372) (lf 954873077803057204) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040960171) (lf 134701986791446) (lf 16040960171) (lf 16040960171)) (node (lf 83571943604235) (lf 7674737328758622568468) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 548875) (lf 954846692946640920) (lf 792724803948953622) (lf 548875)) (node (lf 55528894341157) (lf 7822257240352062128152) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 1008926169741606964) (lf 48933703852103) (lf 48933703852103)) (node (lf 13503584176538181550126) (lf 134701986922534) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 900803498022609030) (lf 109960491499572) (lf 12348751904) (lf 900803498022609030)) (node (lf 8707709974640019669132) (lf 119852807651368) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989323) (lf 8043645209526441345082) (lf 6375989323) (lf 6375989323)) (node (lf 17249018081) (lf 7453178234893030866952) (lf 17249018081) (lf 17249018081))) (node (node (lf 936845489248239752) (lf 918839882200645643) (lf 101166210547750) (lf 936845489248239752)) (node (lf 9076653869361651925142) (lf 8456536104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122059885166742) (lf 8486511185782886891584) (lf 122059885166742) (lf 122059885166742)) (node (lf 3162411) (lf 6124985642184786214924) (lf 3162411) (lf 3162411))) (node (node (lf 85232590957989897410068490) (lf 126452897726564) (lf 7305793463174249873470) (lf 85232590957989897410068490)) (node (lf 21475368992) (lf 981879283478380588) (lf 21475368992) (lf 21475368992)) (node (lf 1859683) (lf 1117009263874310228) (lf 1859683) (lf 1859683)) (node (lf 3277151) (lf 127555697999884) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597579) (lf 105557411561483) (lf 7305766419586253045782) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 8043681219631762702360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595131529) (lf 7527109351664846848054) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007219) (lf 134703329247300) (lf 2007219) (lf 2007219))) (node (node (lf 112709673787525) (lf 136347495333899) (lf 7231871364596804927524) (lf 112709673787525)) (node (lf 12819226791) (lf 864793387331960872) (lf 12819226791) (lf 12819226791)) (node (lf 5436448841) (lf 9150503897146556252218) (lf 5436448841) (lf 5436448841)) (node (lf 3211529) (lf 1044925282630533128) (lf 3211529) (lf 3211529))) (node (node (lf 46732801155093) (lf 105562176995392) (lf 999900283755282474) (lf 46732801155093)) (node (lf 1414164371814629418) (lf 6863008545114027376684) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1794139) (lf 8265096218100487585864) (lf 1794139) (lf 1794139)) (node (lf 3424567) (lf 7305586270103599759372) (lf 3424567) (lf 3424567))) (node (node (lf 103364428988556) (lf 83566373699608) (lf 999913472794493008) (lf 103364428988556)) (node (lf 5033746499) (lf 900819985864507444) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219110) (lf 1117015860944076896) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3309935) (lf 1044917586854330388) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9463472261) (lf 136347495235591) (lf 7674611231267590848538) (lf 9463472261)) (node (lf 10994520702000933650442) (lf 981868288362102808) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698504387) (lf 900819987743703094) (lf 14698504387) (lf 14698504387)) (node (lf 7986798647) (lf 134706148212846) (lf 7986798647) (lf 7986798647))) (node (node (lf 385055) (lf 981884780365135883) (lf 882806693040783396) (lf 385055)) (node (lf 12550856883) (lf 1116998268757737512) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322158224) (lf 1035930175722520634) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3326223) (lf 909823890879496200) (lf 3326223) (lf 3326223))) (node (node (lf 10268893331) (lf 981896874993221643) (lf 127556100948030) (lf 10268893331)) (node (lf 12953559213) (lf 8486340038001930223660) (lf 12953559213) (lf 12953559213)) (node (lf 794701) (lf 1035937873914544200) (lf 794701) (lf 794701)) (node (lf 3522881) (lf 1071933684510359564) (lf 3522881) (lf 3522881))) (node (node (lf 12819095703) (lf 7527046284777389129752) (lf 12819095703) (lf 12819095703)) (node (lf 97926090784102505085681668) (lf 1116994970222805044) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8781695141208057757862) (lf 134705744773128) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473785) (lf 855780696156258324) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1237127) (lf 94564711235591) (lf 127554354970656) (lf 1237127)) (node (lf 164929764360204) (lf 864785690750451752) (lf 164929764360204) (lf 164929764360204)) (node (lf 130305886871693) (lf 981884781036519478) (lf 130305886871693) (lf 130305886871693)) (node (lf 1153058410315284664) (lf 7231790284410349322248) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1695903) (lf 918836583665713163) (lf 828755801064947750) (lf 1695903)) (node (lf 105015777091763) (lf 981901273039798312) (lf 105015777091763) (lf 105015777091763)) (node (lf 48933972254741) (lf 918839883811356736) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277083) (lf 882780299661443080) (lf 3277083) (lf 3277083))) (node (node (lf 48929945329673) (lf 116556688949259) (lf 127556101013566) (lf 48929945329673)) (node (lf 106115691405487) (lf 8486403088396713525292) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510338137) (lf 1008918475173527628) (lf 6510338137) (lf 6510338137)) (node (lf 3244363) (lf 7453250294686092181516) (lf 3244363) (lf 3244363))) (node (node (lf 15235063971) (lf 83569595023384) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 1035937872303685684) (lf 1630279) (lf 1630279)) (node (lf 16040681643) (lf 134701180551200) (lf 16040681643) (lf 16040681643)) (node (lf 83572212170776) (lf 1044949472692011028) (lf 83572212170776) (lf 83572212170776))))) (node (node (node (node (lf 77978150488493595035746308) (lf 83571944226840) (lf 101166882144278) (lf 77978150488493595035746308)) (node (lf 11074289796) (lf 8486340027006813945880) (lf 11074289796) (lf 11074289796)) (node (lf 44535120437257) (lf 119855223881780) (lf 44535120437257) (lf 44535120437257)) (node (lf 24696963152) (lf 134705745018918) (lf 24696963152) (lf 24696963152))) (node (node (lf 352267) (lf 116553870114827) (lf 891817184522125344) (lf 352267)) (node (lf 4228243499) (lf 136347495333928) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 7527172404258653405242) (lf 7449862223) (lf 7449862223)) (node (lf 3187075) (lf 101164196823048) (lf 3187075) (lf 3187075))) (node (node (lf 1812127763) (lf 954868683447631936) (lf 882796792335859750) (lf 1812127763)) (node (lf 106115288719513) (lf 819749693805723692) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108007568218308758) (lf 1116998268758032448) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3309867) (lf 7010429357724455305228) (lf 3309867) (lf 3309867))) (node (node (lf 14698111123) (lf 136348770959460) (lf 891817185730150462) (lf 14698111123)) (node (lf 141300197744825) (lf 1008900881242652716) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007363) (lf 1117009264277127252) (lf 15504007363) (lf 15504007363)) (node (lf 3514795) (lf 909804096448970764) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 112155286634507) (lf 891795195497594902) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 9150485864056349065240) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044945627757707400) (lf 837769592960401462) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1859795) (lf 16443572408) (lf 1859795) (lf 1859795))) (node (node (lf 11610988677) (lf 9329164340) (lf 7453250307880231714852) (lf 11610988677)) (node (lf 106114751766673) (lf 981886979388424232) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553310987325458780586000) (lf 954865382295502906) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3326217) (lf 7305658325498614562824) (lf 3326217) (lf 3326217))) (node (node (lf 14295408787) (lf 954873077803057159) (lf 7453367404769078444074) (lf 14295408787)) (node (lf 105016045559963) (lf 8043600165833586163756) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066907) (lf 981894676641169480) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440955) (lf 7305604284502109274124) (lf 3440955) (lf 3440955))) (node (node (lf 2214846487) (lf 918817891967893528) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 1008906378532012084) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643239) (lf 1117015861346893920) (lf 128108608643239) (lf 128108608643239)) (node (lf 3441009) (lf 81369766297620) (lf 3441009) (lf 3441009)))) (node (node (node (lf 10000375941) (lf 8456044555) (lf 999895884635029530) (lf 10000375941)) (node (lf 12550774955) (lf 1008889886126374936) (lf 12550774955) (lf 12550774955)) (node (lf 5436448843) (lf 7822338321638029361206) (lf 5436448843) (lf 5436448843)) (node (lf 2023655) (lf 828739306377019400) (lf 2023655) (lf 2023655))) (node (node (lf 1187979) (lf 1008906381418037302) (lf 127555698196516) (lf 1187979)) (node (lf 12550824083) (lf 981894675969933352) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 1116994970625966138) (lf 14698586323) (lf 14698586323)) (node (lf 3277077) (lf 1071953477465128968) (lf 3277077) (lf 3277077))) (node (node (lf 12282159251) (lf 1117004866834595916) (lf 108863463030854) (lf 12282159251)) (node (lf 35738356244535) (lf 7527136367765052981292) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913153249393756454942) (lf 954875277900152908) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227973) (lf 7010501415318493364236) (lf 3227973) (lf 3227973))) (node (node (lf 53330676293657) (lf 774702705502683160) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111478853827) (lf 954868679756480564) (lf 117111478853827) (lf 117111478853827)) (node (lf 136904835915977) (lf 134702523580428) (lf 136904835915977) (lf 136904835915977)) (node (lf 3219847) (lf 127555161194516) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40134926016521) (lf 1116987273641295879) (lf 1071947978161569824) (lf 40134926016521)) (node (lf 95119232770189) (lf 981879282806915112) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 8486511180285328752694) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105581) (lf 675614713043927048) (lf 2105581) (lf 2105581))) (node (node (lf 1140957193) (lf 1008908580441292858) (lf 882802295128490022) (lf 1140957193)) (node (lf 105015777091735) (lf 1117009263874179112) (lf 105015777091735) (lf 105015777091735)) (node (lf 134154714497220) (lf 8043735284817523802176) (lf 134154714497220) (lf 134154714497220)) (node (lf 3244321) (lf 891787498916200456) (lf 3244321) (lf 3244321))) (node (node (lf 101715094462613) (lf 1117012563684425818) (lf 1071964475802632260) (lf 101715094462613)) (node (lf 105015911309487) (lf 8043699245025388494892) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690018337) (lf 9150621000632472748108) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211601) (lf 8781415867995595816972) (lf 3211601) (lf 3211601))) (node (node (lf 12013887651) (lf 6863008534118911098904) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106405347334) (lf 981896874993221684) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 130857723052202) (lf 134703328296992) (lf 130857723052202) (lf 130857723052202)) (node (lf 83571943833624) (lf 738672804677025814) (lf 83571943833624) (lf 83571943833624))))) (node (node (node (node (lf 1335429) (lf 1116976279800709144) (lf 127555161210902) (lf 1335429)) (node (lf 30239724216359) (lf 7822284261949826400280) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614661) (lf 123153758814260) (lf 114912455614661) (lf 114912455614661)) (node (lf 974931) (lf 134703329181764) (lf 974931) (lf 974931))) (node (node (lf 1400971) (lf 123154631229492) (lf 936857579513495584) (lf 1400971)) (node (lf 7449600047) (lf 900819985864507432) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 900822186766958650) (lf 16040730831) (lf 16040730831)) (node (lf 3318163) (lf 74772696530952) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 1008911878976176192) (lf 1071947978161979430) (lf 14161191059)) (node (lf 105565532897432) (lf 918828887084269612) (lf 105565532897432) (lf 105565532897432)) (node (lf 66526426865737) (lf 7822338331533634011208) (lf 66526426865737) (lf 66526426865737)) (node (lf 3457325) (lf 7674512144379207122956) (lf 3457325) (lf 3457325))) (node (node (lf 8043618172539877081226) (lf 1117019160485757030) (lf 891820484265033796) (lf 8043618172539877081226)) (node (lf 869299194305118384) (lf 1035922479141126188) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 195719848542276) (lf 1008926171754922074) (lf 195719848542276) (lf 195719848542276)) (node (lf 3457381) (lf 8781650055176219508748) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483101701) (lf 123154362794024) (lf 765696601867157530) (lf 2483101701)) (node (lf 22542605918217) (lf 9150503878454858579992) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175256455500754599946) (lf 7822284278442500816950) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2040053) (lf 134703328460868) (lf 2040053) (lf 2040053))) (node (node (lf 7527046280383705464964) (lf 864791188308672523) (lf 882802294994272292) (lf 7527046280383705464964)) (node (lf 864788446912544912) (lf 102263037575208) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556937) (lf 8265123232001670463546) (lf 123709085556937) (lf 123709085556937)) (node (lf 3260685) (lf 792727002032717832) (lf 3260685) (lf 3260685))) (node (node (lf 14295408773) (lf 1008916274136809483) (lf 108864000622662) (lf 14295408773)) (node (lf 102816351084699) (lf 9150404810258172526636) (lf 102816351084699) (lf 102816351084699)) (node (lf 122060489244826) (lf 1008916274405441608) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211583) (lf 1044919785340747788) (lf 3211583) (lf 3211583))) (node (node (lf 4228112411) (lf 83569594925080) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 864793387331960884) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 1117019159881777254) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359091) (lf 7305649324896429572116) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221666949) (lf 837764092583575563) (lf 909811793030365210) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 1116976278525476888) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436448837) (lf 9150503894947532996662) (lf 5436448837) (lf 5436448837)) (node (lf 206716307161176) (lf 1044912088490803208) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695889) (lf 1035927978913873974) (lf 855774095059959844) (lf 1695889)) (node (lf 1387137825643986964) (lf 1117002666804314152) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1728707) (lf 8265042170506912530496) (lf 1728707) (lf 1728707)) (node (lf 3227927) (lf 936849886690279432) (lf 3227927) (lf 3227927))) (node (node (lf 18143619768341) (lf 1008922874092453972) (lf 122057602613336) (lf 18143619768341)) (node (lf 69823350956063) (lf 864785693166534700) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025195727) (lf 8265123241897275113548) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211591) (lf 6272640659568023879692) (lf 3211591) (lf 3211591))) (node (node (lf 87046201075363972919787536) (lf 819738698689445912) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111478853765) (lf 1035933474257109044) (lf 117111478853765) (lf 117111478853765)) (node (lf 136355080093896) (lf 134701986775060) (lf 136355080093896) (lf 136355080093896)) (node (lf 3408255) (lf 855765298966937620) (lf 3408255) (lf 3408255)))) (node (node (node (lf 79791760605864921497911300) (lf 94567060717612) (lf 104465416306720) (lf 79791760605864921497911300)) (node (lf 103915728511117) (lf 1116987273641295912) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062962225558880396) (lf 1116992771199893558) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941693) (lf 792716006916276232) (lf 1941693) (lf 1941693))) (node (node (lf 5435957257) (lf 1116994971229945914) (lf 96768164036646) (lf 5435957257)) (node (lf 105015642841255) (lf 1035947767908483112) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967005383) (lf 9150539929242110165056) (lf 14967005383) (lf 14967005383)) (node (lf 3211559) (lf 1044949471886704648) (lf 3211559) (lf 3211559))) (node (node (lf 84122707067016) (lf 123154362826848) (lf 111063023157322) (lf 84122707067016)) (node (lf 864796144299327646) (lf 918828890439909420) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510223393) (lf 8486484175180238897236) (lf 6510223393) (lf 6510223393)) (node (lf 3490133) (lf 909823891147931660) (lf 3490133) (lf 3490133))) (node (node (lf 55528894275619) (lf 8043600154838469885976) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503794375) (lf 1117004865827602484) (lf 15503794375) (lf 15503794375)) (node (lf 1941677) (lf 134705073340448) (lf 1941677) (lf 1941677)) (node (lf 837753102634795032) (lf 82469277925398) (lf 837753102634795032) (lf 837753102634795032)))))))
set_option maxRecDepth 524288 in
private def p40331 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43499153258ebe1db63eb876ca647027c15080f2a4ff03cc04d81ac8db749fc36d46c581aa1b1436487d50f8a1ab43b0807d000e0fca990c10d0b194c7e03882a301e54c7620b84b6a637037c07882bca6330b9c35a5317807602a298ac0df05814c462428065075e4c42989c065262310441fa530da61a0352987c06508220fda936d26d01a94c3636486b100fd1b3e36780d48ab71a142ad414780ca05940a3530b81b603b415e52dd8d621de294ac6c501a9086e10d822a8f831f643e0862695370d6454d527782ca4b72382c065047e00fc03d46b580ca1ad43c887050452004400292768d6b019435a86e325294c26032816502954c1e06d80ed05814c1613082b8a6071b7c3765281802e035494086988e2f1e4438b47578f8a1d5a980c21725ff07ac14652fd82324ae23b3c7450ecd4bee1ca82c08d3f1a7c06a52f980b209dc97bc1eb04211b1e36380d4a3db035425b91ed0d894bd608282b8a5e74ad40ed52f185ea0e8a977c06501ee029403e92ed8d621af2124c32d04911ee603887b8a5d7072c974c2a507014b9e1bf82410e161f3a392c7d90e494b961ac8388a5c71d3c33287510fa54b8616e812d02fd4b7e3ef87358fb21cd296ec06501fa06dc0ed814525b71b7c37b52d98f5a1c52170d24905c14b5e3bd87450d854b5638b87910d814b4e082827b05714b4615182c0a4730b241ac9238a59f1f2c3a552cd854608d2965c7290e171eec385477f85920b7439587510fa60dfa353c6a70efd1ee615187b8a5931b7c38947cb8f9a1f2a366c6cd01a94a9e95382dc8efb1f643be52c785920b72962c2c9066148e61988733871248e439952c385920b6a960c1cb07094afe166836106611f6e3ee87db24951b4e36987d70d5d1aae16486aaa57b127c07952bb895615aa95cc06f039e0bdc0ad52af85924aba306c0690d961c0c06a860d045d1c4612580d525021c42387c7d50e1d4ade0f385ab045d1c063e28700a56b1bdc358c7c50d614ace0338146a56305940ed469b80ce1a6a957c2db245a0cc2956c7dd0e654aae0778384a5530b6c953d2490cc11c9639282da8d771f5c35d52a5a3821e6294cc09700d2079c94c824b0dfe1bf63eb87108d4301a494c469f8d8a1f5435c46978ece035435086ce84171bf438286970d3e1ab43b2820aa5471b2406a420b841601fa950c3ab253f03541fa86c9253b1f143b0529b8e0a1e443b2529983ce08aa94bc3af07f14a5603d8003028947de02991f6a527028424c80f2a5234a4406a4b27964e035236fc7c50dbd4a4636f87c50d912c9e365920502891a6e06a86c90d361b7c0a6420b800e0fd2103c7d50db5080e101820b040e2c9a93dc06724f54a3e033803f01fa0594946c07b24cf035493386aca5171eb4377528982f2144a939d2730df94a1e0de8144a50b1f5437e528380da021a375c7d70dd51d763ea875ca5031f5c363527f8d2e49f637981dca4db49b4366527b822e49e606a86c90d361b7c0a346e18dc21eb43815277828a01ec93ac6db24e71f5435652718dea49be3eb86d2a4db08a4935c69f0e09086e38280d50d3e1b32109c213003e086a0cfc09d033d49a60f38228833f04840cf52678faa1b12932c0db24c703741c247b983d208d2046c06d01191a9635287b8a4c319149218688a4bf008401a8210a3c701548f1525d82120af292dc09d033d470e32291c286ff1914330437d86fe03b41be52598cb60c5c0a982d1061d1cc632083db09ed1aa635487308d570cc439986ab0f8e1982916d22d0e65495e320866e83e707cc0fa863ca4ab0d4490f52538c7e175c33546a78d4e1f42928d2352487490c3ed524f82a60c42926c0b30901492e322868aa44b489439952498f92491e3ec87248d471f2c35192458e960e22921c6ab0f8e198a920c12d05b948fe32a863f0d220c64337523d8c8a198a91dd1fd006d48e63558746a46f15345c252358c9a1a2a919c1d707151cb63ee872ca463190426a813b09f11c9e393838b0d461d2a917c7db245b1f74391522b88020f02914c2c705b91f0e3e18626a44f017410a52258fba1f1a911c6a30e5e0baa910c7cd0e4d487e05981aca43b18ac8ea521b8556097a90cc5fd242f112423c52158d0e134630b87db0fba1eca263c4c701be1342909c50709fe04aa8f4c3b923d119ce3478672a4230d2c1a3520f8ca619c239ec7d50e7948361a78680a417103c77c520980e6195c20252078ec648163d686e0a4071014900c5b50b7e18f28ffc0e501d600da8fec1ed03de18f2287c6570a1e01cc2508404a3f7194c33551f9895603ca3c4c7d50f1147de0368431011547d631f8672a3e7127426751f180da042404551ef80da10bc04551ed8faa1dd28f5c2a70c2947a605084a108a1145628a86330a1d479e2c28680a3cb1a4c34051dd81420ecc8ee51db8936476a8f1c06d021610b404551e180da126c2138404a3bf01b4085842d01114776233849908a1476e21384cea3b30d4c34051d78c5a47561a88680a3a707c412f51d18cc216848e7c7c90f371f643cd51cd8c5a472e3008680a39302e433c8677098612048e3c05f036112f625e84c501e5471632285d50c06470e33086890f8e47063ee87daa37f192433144db89b2136c01b51bd8c420b6a8ddc2cd06ae0cba8dcc1f1055208f28dbc223048146d625784b51ad9) (ReplayFast.packedGroup 6 0x509e99b807e8faf019c3eb9207029950962ca85f2a847010420683f528434cdc03e5153a2a6455c20c9150a2a7103420991529d3b508474e80f71e95508607e80f91cb5507e2b3941d89ba14f2a0dc60108fd506606f85952725505e15282bca82b02949da81dca82704248f7c05523dd50460e4940f82ee056aa06c1c305ce0512a05c4dd0aba14f2a04c18702b51b0614a81e70d81501e07d804708c202a2936c09500d20a6c0df926ca80b036c15e5403821a0af2a00c0bd03594ffe01f807ea6cb16749b253fd8dfe4fee37e824ea7f30a941ca93eca7ef126c20253f589aa13da9c1c28127054fce1308212a7e3078c38293efa4e608a294dd29b04594fb608682c0a7d7108420253e980de073c07953e787361a029f2c03b082e11849f1c07d27c34bb405353df83a2056a9eec5fd0bf14f6e084938ca7b305e495c801d25054e36028938ca79b0e041c1834d27994f5e15382b8a7ab0a9c15e53d3821a132a9e8c2992545062e19682970dd21c3c0c58011049d4f3e1cc868083170cb40df818aa79b0b3c1a353cb872a0a9416053c986e203ca9e3c2a503a64d029e2c1d323f14f0e30a93c18b2a17e29dfc4d50e614ef62c084b6a7770eac1f953b98bfe0a3a9dbc1dd014e4ed635d86f4a76712ac9c953b186120c0431e51f9856647e294dd29b07ed4ebe36a86bca75b16542e853ab8dd206329d4c2c9065d4e9e23080a6a74b081c9be53a385b64e86923939f8e920e229cec58103b90a1624d84c885070a141418680a7370e5c340536f81024dbc3565399806a0f9a9cbc6b30df207729cac69d08a60f4296dc57703ba4b6c959538f82024e3a9c9c2b30c294e462778130a71f160493ec79724f94e360bd9282a6074acc981818ca717009c1085389a3fa08629c3c4a9076210129c2c3ab07e94e0e23a80bea703073c9bfc11902b54df60de811725650a2e02180a4850f0a2c33f8286a6f708440f785f8a6f30acc1c053778e021de29bac3b108420fa29b9c5fd0d014dc628c81dca6df081c0a3536d820e11cc05f535f87620fa29a2c5ff05194d0e35e93358dbe4aca360c24b0e2e1b04052532b8e9e0e2a98ec3b7076a18f223bc059050a11dc05f528780f649d4943531785660e0a989c05125054bbe35d80a4a56f1c0c902814ca533059494352978cb60c5294ac65b06190c4e36f814c86170c2c31a8312a51f4a6c1fa469f81261a7a10dc06904351aae32486aa8c1b0a74306520380e6480a907c48d2669082e035820aa41706dc947450f8a1e1442124c097049147ee07f931c8fbb0264995455b892e156a3ecc06b256d1f5e24792968fab024c97747cd8c7e483a3e2c1b726bd1f0e03993448f7f01cc9a14147836e051a3ddc48726251ec604993168f5f0a5494c47ad8836482a03fc06500fd01ee032807a80fb019403e408180ca02020c5c095031508a603482288153024c054424d812e0932125c0970495063604a818c831f02540c743f580d60fd2052c093014910f604c843c87e701ac1f943f980d60fe21fbc06b07ed08b6034822c845f01a4117422b80d208aa0a6c0670299052603381488297019c0a5414580ce051221dc0990875029e04980a68157024c055424f812e093a21fc099087d1eae31f91fa810f01bc04347a78f9a1f0a3d2c7cd0f491da63e687688e5f1f3439747098f9a1c223cec7cd0f391c6e3ec871a8f071f143c146d58f8a1b523cbc7d525291dae3ea87aa8ea31f543b5474f8ea21d3a39dc7510e751cae3a8872a8e431d44390470d8ea21c323cac7970f291e8e3dd87a68f3f1eec3cf46278fba189a3c9c7dd0f451d163a287b08f231d143c947878e8a1e1a3bdc7450ef51d6e3a2875a8f1f1e443d747858f5a1e3a3aac7ad0f091be63d686f88d331f5c34c469d8fae1d52313c7bf0c4d005e34e80168d331a6400b52f381fa0194979526980d249a2943c11700ce4a1a9a4c1b526914dae081804f25054b3603892cca6d3194492952578ca6495a90dc09f243519ce31f8672a6cf01848f751db8216476a228c0a108a102fe04d80be846b01c411a423d80e208f211cc071047108de0388236847701c411d425f813e097a8e9c09f23a519ae31f866a89f3190427c440580e610120adc06f02b502260368088811f01b404744fd8c8213f227bc64109ed13ee32084fa811701b4045466d8c7e19b2338c63f0ce119be31f866ea5fb05dc97e51f180a647c28fbc10b23ed46e603891b8a5e74bcc03d5349812a4d229b2c59b006d4d8e23984ca8e3f1eec38f53618d260d3c8e552d98ad61d0e26e85428ddf4b6437743a58f221d0a1cfc3a50cf20e7a3b9c7450ee5021e02880868dd31f54374535f8226057c0a2535d820a0b029adc03307d54d6604e81cd26814d5e2138512a6ab08248e85353839a14429a8c03507d51b2e1ff851281ab035436587ad0f1e155a8efc05523bd4d3e036805301154d3625385d4a6971b2c06a5349822a062a9a3c109004e007c9a2c42901154d0e086849b01e54d06086933f893a03ca34fc69f01514cf6254850c810f05d4043533b854e0b0236bc7ad0dad4ce65378a6d06b22a023b0c0970d351b2606a86c90f8a1d8498753378eba1ab299ac06501321a5c98853338f7a4cc63a8874f071d4cbe22984caa65b4b6c0ef532b875e10fa934c29524d14ca60b881dca64f)) (q (ReplayFast.packedGroup 6 0x230c468c3510741231633f81ac9187416c91880a11186231448b851b0a3e247c486940b0b1a12fc48d854b1221231632482cd06ae0bac3979244918748c405088cb0a36147c46b88c32816163425f88d10a96231282dc09f013a416c896832d22d924b601580e102b644a445e80e3121219fc33c835306a20dec4965129813602740bb81a8925b028404d801b013e5374472892d10fa0d5c8948f8904c64dec8664909813602740d648bd805603840ad809b013a537c0bb88bd12065374476c679035922f604d809d035a537c44488bd0c920b1c096814306a20b7447687230e5a242417554df813602740d454dd8ca619baa6dc0e301ae0af2a6cc6530d2219ba484c35d1211535e15481f1046d535615194c8a9a7016c05f54d195e62b8c1e48ad4a99f054c26a84f70a22144c25393eaa99b19d4a65c1f703f218f2a64c1e9046d531e1a9947ca98b043426653eb87624faaa61c491075e16ac1fc54c18b560fdaa5fc099091e1e5aa5ec057296d52ee0b4814aa97315d42ac54b7820a09d405f54b58c961a22a59d173082e460aa58c2a1057952be24d84caa95b0a8413881eb04bd1f6e3ed87c6a957169ca54d1cf0cc152660379498a94f116422a8f18a94b1864a51c6a50f9d52861d7848d0826527ea1083f2a93b3c840b48f06a93717ec2fe8450a93301cc28a5427890e1044a1383f6a0070794801549780761164053549580ba0502a49c2a50571524635d80a6a723012c9c8548f813e0aac079548da3d2522e2fe85f4a9131064a43c4ef0a591b4e20c84ef0da601f2a42c33b06f9520e08981171e1151e615283828da71b4c098546f824e496a977d2ef0d5d49e60339278a8c3018410b545380c200daa1fc5970cb218f205ac2b7069e180405a828ca87303c406f8237003e022a47ec4a111f94a460db9291029550ce0e5833d05560deaa18c33d243549461aa824706810b0e08280be85770b0c06e82ba9e9b48843a549a186da0b3c1a0499186c249424c2c0bd036125ce1528384928b25141d34967895647aa4aac6050c3125169e3858c8f3316442d047938b5e1e4c3cc492782d63b9a40dc6910d011fa61ed84fc87db1fa44d0881b130a1a3c1f6943912e521d634787aa90370fb42a3897287db1fa44d0881b0c7e21d4340868f130a0fb42a7854d12aa259c398c4d70e6122ae155838290eb26442ff88751036249c09685fd12aa15444b384d709ee22ac1e19484924f249c4c2854d28dd249e3f489a10c7e1a3ca36868112ce15442fe89549097041c26643ed8fd22684425868f07d923f61dc840487db26141f694529097520c43a894507da51e4096899127ea259c1e59486903751e40968093012e212c455881b0e521c8c38f92ad286621d4100826c90374b1c17188fd040250fa1f6d479025a1fa44d0863f07da522443a860110361a3c340943306961cdc47e94611155206e1f6948910ea18043f489a10c7e47644c283ed2862259ca44887528f225143f489a101261a4449380bd0276206c0eb85271e995226a449478a8631534a188984a9130f0c0968991290f22aca42c093012e083c136871d24421e7416f8f5b8c4616921f6d4790fd226844aa83ed09ea153c2a5898512e61a3ca4188751156017c04c809313220f9c1078035076608642a181a11eb5520e3f489a10c7e52061a994438bfe1a021f6d44312a90f8e1f1802107d951e64d3896728f215344c2547f8d4a186aa3ec107017d51ee02d846d07660f92a3cc9a712ce50c62a889550bfa1fa44d0868f0c7e024c04b868106a650c443a94778e721c7c13554718c46167a3f4c7e928e226142a69478a8e31fa4a3b947112a951de3f4947728f3269c4b354778a9225cc2248549281625caa1bc4d709f550c6a189436a8eb0d6419954738126025c13554718a9615444b9946f92ce51b626b84f8a8d702f4a34c199035d0c3e32d830ea8cb1a4c2c354578aa61a1aa2ac2c706ba0baa4d3c4d509f11fa64c889a709a651aca3289670aa225542a689850fd225cc09694570f921df427983c30796251425f9218934f51aca3289670aa225543f48973134e1914a2a8735286251a2a2bd45728d751944b3855112aa15344c287e912e6147c4a284bf0aba1622a33c449281551963f4897309ae04b4455946712aa153c4c2946511fa06642ae853ea8cf22ac09d881b0fd225cc26b812d28ce1f2492392c728d323f4a27c19911c311242a147e9825a1fa4048854b0a9225544b38641026e04fc09d881b1156519c3e49247289e0b7416388e109aa196c27b863d263a167401b5467934e1914331852b277e2512a32d43128c71cdca30d221258d517e32d8153061d517612b9210a863025404b9430a89f0b14a27545b889214f2a2cc1990a7d515e91e89a6a8ab1f2433154538a8e25cc2a6896728a3135c27b544f85ba22aaa26c3c30b3d512e09f84faa893135c29e54478332511626e853ea88715444b35433812a025c1a59432a8830d2c340543f869621d2967d2cf071550f609d84f8a873025404980970a9615244aa89670bfa50e2a1dc2570be950e6320868106a60d34455887511fa0b2419a87390e3e09b4100884aa86f0d3447e543584ae0d02a19c8fd286322aca17c2c906694b06155833d258149fe92a835124fd4ed60ed93b5014950b602e8216a8571aec3af542987ea) (q (ReplayFast.packedGroup 6 0x3ada780c5831cde03ac06c8407099e3c02469c5832b56261cada889d1316196c1bf88d31fd31f247f3d24724513c06039807100da009c88c8f011de93f9617391949fc73bdc780d42d1e023f8a75bc07300e2446c75b91189fc7439420d90e29ce346ac20d91ac9cdf39bc039806d1ce23f8c7f3841b1fd120464d3880f0aba15244084fe380da01cc7378e711fd6101cac48fe908323f8c0148019134e15741f28fe508e606a27f7c2e711a53c0611f883e9cdf101c737840d08263c027f2c0eb01ce0364012925b069a4d8c0d84f01934e572c7f24e6f80da3c042058e6f080e269cae54f0180da39ca3cac763253a4814951800b2565160e2b68583096a101c07580d900e601b43ca84cf1de93ae62678efc8f2b160c20380eb01b2133c3ca47d18c6e18c42894795896a56ac07580e900e201b475c8efd0a4a57bc4cf85ab0c2a3c022c1cfef096a101c01395a7082657ac33287d10f2a160ca1690e6abe316442cf55b985364c62873c0eb01d20364038806f099e40ec88e90e702ca06dc01f823f25e60e1cadc55ebab4e104c7f784b5080e56ac07580d900e2009c267911d285a439c11f8850ab4f56acaf895eb0a4a14644cf89692b6a22b44d486430cb6238c91495a70e4557ae25a84072bd557c625a84072b5657acaf7c5250a3225a4af6c6572b6957ae07580d900e6133c8d44fef896a101c07580d92bd6133c7f745d3a48e0b8a2e7c5d30c62173aaf5c4072b561782af4d1892bcf104c8be5589880e5622ac7d58d2b1d579610381449f6b01cc0378ffd02c23ed2af1c6450d0d578622485f284ff09fc15c55df85ce0a6c94855dd8c0202f424055db86b2492aaecc34d0701575e1d7843aa4f706f493d55d581ce0094ab1925aaba721e4456820f1325574639287c8ab9f082496154ffa9fe1992ad8c20f0b4d4ebe05393af026150a600a80052851566e1a6959a9cd701bc0368e6a907356c441c51718822105c8b855cd8d5a1d741f9542ba856029aae5c02900320fa2336c655063219b2ae4c4b510254e8e16393a2a8470eaca1155c780e601c487c4eb780e601c4036840f08363adaae2c07300de144aae1c54d12c957062a688c6ab7f08fc76955bd8f3256eea7882daab5f03ac073807300de56baadcc2c122b956de1aa83149f4b05bc7de4e7b8ca656d2733c07100de01b47338e7b02de3e92733c07100da05a40b18e66ab6b01cc03795b389aa144aad8c9650446231aad7c51309ba15aaad6d3ed22bd56663f595990ff956aea4c80eb01ce01cc037856b0ca613742894fb39f6601bc0368fa99dc2059c7404e6b9f5256ac735806f00da057c74055ab80de3ea47d9c06d1d2d3ea67d9816502d63ea27d9cfb302c23fe295bd2b7045d56a601280190281569e8e095a58c0a1a1aad1c3872b2d56861ae92352b3f0e24acec74f0fc926161a98984ab3706640d5559984462062acbc0e901b20b02acac3490745564e039806f00da409476e959182ca422aac7c07121e5563611f90baa1a301cc0368edd047e4342ac5c019004e085aac4c0eb01b2133aac3c6b30ec610441f9800700f9082e105822aab0b18dc31d81faab07049c08e81aaab030eac20583f2aaff078cabec29d045555ee27b8140aaf30fd4069822aaaef013c0818088aaeb47fc202557389521012ab8c5950bf555be2e194c8aadb18442ca85caaad711b4ab4c3b308a1559e29b925aaacb07cc11a5563869a1a020c7c533031d558603381c50d99557e26f83bf0c79557606c80d70766017c01b555b8a7247a2aacc295045d555e0e1814caaab1104a0f5553837a045c0af9302aaa3040c04552cf83ae4b3c332554f8b0e526425e554d86a606b2aa5c3532a9306b40d8811b24b526861a489a0aa8f01bc036817eaa8b551442282011145551610782051049550e0388237005a03caaa0c7c90f36167aa9fc3490d0154f626a953b8cb618f2906c693241954e6028808caa6f13641f355358caa54ce2ee866aaa63188c16f552f8cb61442170d52f0f3e168430e862305c21982a97c7290f9e0b7ca96c6210cc154ae3da861aaa5319fca93c1ad0356015c05f5525889211faa91c65b0a1951c6910879d28e20b72a90c677088611f2a8fc3530c0202f4146535b803a4d6aa8ec20504dd4f06050809f2781546e7599107081a4422a8cc7a10e1a0902a8bc79d0f6d54561119112aa271a443d5551187fe1742a87c6510cdb1a443365017a02e43cc173913aaa1b08142d3550b895e185aa84d3d5074d541e25f858caa0b470434454fd8142026c017801b0bfa53f2a81c6150bf554063018688a9ff1f2492392c6a9fb11fc23e84bf07d153ee16e94f98e561f4c33154f788be186aa7ac09b013e44a414354f38b4253c63cf8728a9df1354365c6570d9553b610092a9858e4aa2a75c36123853dee1318f7aa9d34f0c2fb54e78f92491c9614847a9ce08041078846a9cf20a410288a6a9cb026c015801b013a05040d754e381420274a70c4d70a854dee1a88908a48b00ec03d52238b6618f2896c28d01c6035c1605129803600b410b505b922e198248fc649123d24b691187e0923f0bac33189178d521f4a488c4cf08f923b6050809d0e85230e01d807d25da1ec245ec8bd005603840ad814301360274894892d122223b4461491181c2038c04d809d06f6235e1a881ac9187) (ReplayFast.packedGroup 6 0x3d2404980f7066e1af405280a704c2114c9c5906b0e0a078c357869924de0f14098909d09ce0f9219bc07300de3ff4089807120ea04b47da803d080e1b5436f8131281a139c84b95cb27f2427420b909e84ff3a1c039806f066e09fc6f581b7206a106c81b4deb80e6455474382bf02d603f401e8407082e12d40ee86f70daa01cc03791512036572c08984e7026109fe13f8e8701fa0afc01e8073025a03a406c807100de3cbc25a8eb71c6244248128deb22e206dc8ab81b121a211dc8f292d29d6f3cbc25a8e870836105c15f816b01fa00f4096840701d20364039802900323d9408981b71d6e0e540ee86f705721b544c2813109ce0f948cf4eb7880e0afc7438f2f082e0cdc75b841b1eca044cad18f589ecb01cc03790369eb305ac07e803d00e606dc93b81db05ce1bdc8c786d50262139cae54f2f866e3a1c15f807300e201bc8bc9119206a044cacb8387072a3f9493b486b8cf2163213fc3370cf2163419b8deb10d60afc09681a910d619f433c867f1d0e0afcafe8f2f096a20fc8a993e704fd3cbe0b580fd007a03a4073807300e201bc88c903520ba438c0db823f25e64a1c1c3834d05ca0b9c1bd919490d73a1c03981a510d63e4c25a8f7d00e201cc7b2867d0cfe03a406c93e7107e0ae411f82791eb137ae19b8e87057e05ac096807300de01b48bc817d2b9121ae15f81a510d63a1c0b5803d1bd612d403980e901b20d4c1a882b922a937ae0db80fd01d20364a0a915704c20d4415c938b22a521ae039806f204a40d479784b50cfe03a4039806f004e0d341a9825f10d6405413195c6866f03a4073807300de3e2c0db81b5037240947fa902f1bd60e4419b83809bd73e2c0db806f00e606ec81c8deb057e04b4203958923ce57e40d84f8b880e03ac06c8f8b099d571e33e8073271657dc860427f81d2036413f515380e6571c11f90c09f173a1c15f96091f1604b420380eb01b2132c07480d900e6261423982bd22a53e2e15f812d03623a1c15f80fd007a1bd435d840701d603647c5932f014d4e2e00c938aabef03a406c93e705713e2e33e867f00e603a47c595f71ef958262b68e87057e05ac07e81dc9d0f01cc03682bf1d0e3bdab03c09703ce1a62b02c0f9014d3a1e74384e700e601b42778ee9080e572a743c06d00e601bc7438163025a580e0bf89a7101d25764ae852512d158060218130abff1b5437655fd8032009c1418210abf7010c07c93aeabf303ac06c8475099557de9f393eca2af05948ab55f58cae145aaf9d59727cf0e749f355e98f22155aad4c1e30451569e1ca95968b5b18142d646a78d4e19929cbc60506ba52d276dc41308163b6a15fc2bf2493154ca4c51cba4920b728d6c0e901ce1a4c1c151598f2e49e4356800300f53ece349858a9c7f01cc7d98e3f082639be20891829c7f45ec71ec41b22f137268d084192359187e2068413234d160e209841123610afe30f8dc922b238f42c1858d080e10342098e3f22b203a406c8e6f1fde1a041a98351057d39be71f80eb01d203648b993ed2396132a2c1cdc91c7a104c037901d1cde372471e84130b0601c401390ff210a50b407e8165036e1df48635157a72e01ea88dc20f21cb0b8c850d4f10b4d38fe8738e3e9c7b187c6e491591c7a1632350c2950d4138f66e4806f00e638f481b8e6f2142059407e80712236160c01391570e0a50b4872515780de01cc81b90a1036e059407e80e90d661be40ef838727da455a71ece6f1b92101c039806f00da38f4af481852b4e56a27f7c0eb01b23fba9f8c23f27e1533e32d94ce9c7b372420c861f22b2101c07580e901b201cc26595f31c7a454c9f691cb8736472c15e55f381b2101c07584cb08a6187c7378dc922b2009c873942d08e211cc340835100e601c4037959721f2406c8408f7d218205a407e803b27c21c128acc0e900e61a4caf995f50b0a4fb48ac55f580e6565c8aa841b22ad57ce34980e90822104cad685852b2e4572ad6d5ad235d372630f807300da3724af9858d0d26565c76655f3abe6163403686932b2e3b4aaf9c06d081e163434995971da157ae3ed837e9f6701cc0368edd1dc2103c76f4dc98c3e5264039807100de01b42c28dc91dba3acc77081851f665374410881d0c8a0dfc28f87c7101e4704af686870b5620626e4c40701d603646e484ca9b973be42058ef09b93187ca4c95eb2be601cc0368dcd1b96102c6e455f38b0a57cc9b9806d01d257d476955f38b0a03a4039806d2be617f48f38ecd2beb0e6c9f655f381d20364036840b2be61a0430082bd1d9557ce03680e901b20d4c1a882bf1d9557aeaf58e6f0c3e5264238840721ce57ccae5813b1cf60ca2af9c06d23ce0e6c76a55ef82ce06dc0ef55eb880e572cad3d5ed1cf6176275fcea704c63afa873c029003219041f44fef88e2132a7f1c02500323f8a7f5c0e901b20af27f1c64102813c060cc82cf06853ae6a7c92c691a74234208908a8efb4e5c382461f91a63c042c195ab130e101c07580d900da257428f8fe30c3e3bbc2048eb88c3f01c42c195ab130e257428f806d1fc63aec0378e8b00e60f0c33287c90f8e1df48e084f309a6187c289898b0cb63fbc3454fe38b0656ac4c3895d0a3e3c0420395cb081a104420380eb01b2133c8d14f018b0639bc78088d3095a56ac4c3807300da009c4ae851f1fc6)))) (q (q (ReplayFast.packedGroup 6 0x12027f4cfe9237d55063e5837ea96b1814a5a529180ce4a42a9ec5190a363522a7bc3cb29555376329863ca983194c34a4939844a24e2a5cc4250baa176aa4dc361257e392696f86889bff39242ba85811bfd51ae3228649177939266fe85791c9150a628c851b17e14b3e29492ce932319344c8541581f25052a04c1d128114b6e0dd92da9e5f03f4797469789261a5a406c0f9101916b632585aca84f03fcac34f7b9ef642f2994c0fd2651504624494b8a41f03fca1347d7838a1f5a81bc0ff241d0cde25683369d6b026c81b4dc98bfe3ad230fc61f1b91063e0e0818ea81f1904a9e540d892a53029d3c0fb274d4f9608694aea7b30d34a3553b581f64f92124c2970491156e0e3855a8fb30a643ec47d580761f52817c061205d3bee0e68efaa717010cb02538386ba48d29b8c1d3262d4d8e0909410a687041c9c152f382124f623e2c0670f891f0e08487c28f6303dc3d85039839a40e2744c5b71d114bbe34794dca5a7013caa852b9863a53628e9c2a923a54a062a3854f129d082e2d5820aa4ef06642a05243833214fc31d8346a3f3025404b942ea35b12ac8d0c2ad01e53b3e861823f1d9d45fe107826ca2f30664813517383d208d28b8c2cf0619455e10485a084d3209c04980970bfe17f442c88a511220814134871d0e421e743de94f72a1945561028798a2a70a8c11d51518f361c1a88cc031003a085a362c6c50002003ca4f50e783d208e2871c6390ba1434606983f6a19f526c2fa509f8c36528c332509d8c760c4284bd27500f9082ea14820aa11b12ac845c1d30ad542060f395589ce304342c4433788220cda3d6c1090581160e2c18eff0f5a3c0a2c1c5831ce141d632d8507062141ae1e683cb15a53ed601d8fb4a0bb169c81dd5170c3140e60949566a06f01b408191f8a06b1b840a55033809e10c4aa8422983c60a6c114502f84e24bda813c4d70a7d405607d848b0d3d3ff631e931d1feb166401b48d38c8a234a7f7c38507060d241a34fe58b7655ca7dac0f725de01ea7c9c1290a76496a7c5c2f725813cbe0de81650db64a6277dc4a30a7215aa779c12125713bae2fe859b088e17ca76dc021076655ea75dc11905e6503a75bc6570b953ad612b82889d37181434487e10e5e1e9417486230b5d1e4e2c887990c0a1e4a744c6310c5618dc0f982a3046d3a1620a8461008e03ec24383ab2b021d7c94e869d0ef20f3c28e84b69d03025408b81bd25011a5e04a806b03821a5cac04e598756121ca0386bd253a0fca71fc055085e02224aec6470b225504330427f8b5655f2112c06f044a09fc4ae8413080e104481d840d20663cbc80e495d80de01b42038e8b081e102c7448e851e5e39fa469d2430d0d204632c8322901b010c9db47e7825a269a2c2c6a30cc90fc631686290a2d0afe07c93b4844b0fc415f822502c204b4037806d02fe49244088fb304fe104420980e92b590fc620380eb01b2133c15f822504fe10442068413025a101c8d195cb00de01cc28a80eb01ce1f9a112c2bf025a08941f885848fcf51b42b543f1844a0fc415f81630fce2034409c68f0b192036036812d00de05fc40e47e7844a01b415f8163025a01bc28f960287e30afc11283f104fd16164d395ab12ba146428f898687e3058c2058113025a101c039806f00da05fc28a88130b0a15744068e9b036e4acc36e86e50dbe1aec3b386f707e21f9a406d0e711a63fbcaea880c9027204cad585251039203609681a88fcf102c20380eb01d201c40368eb50fce20642d586151de51f9e07580d900da16a41fc84cb000e0ebc22996051dd611ac72c43f1818e0fc440c95ed26e2203a112c2bf022609fc096840700de01b471f8e9f02fe06dc112848707e2123477e881925663becaf686dd1d6e203c35d8eef078e012c406960508d63972112ce3f00da0afc096806f02fe3a7c0388ebb044a09fc3f382e505ce3b9c740806d057e04b4037817f1dfa12d440991ad0b193a0603693f91da51f9e3f381b700da01c475d8113080e03a406c80630f8a1b747408b27020203e477e8e5d1da6234c77783ab0096581c761827505793a06038806d1d760a6c76995a71dcd38fe03682bf02be3a7a112c2bf00da089471f816102c63b8271fc27f00de01b474084132051089671f806d044a09fc7c58edb1dc13e2e7c58453057e01b4112840711a6395c021806f1d02044c74b81b7268658127c5c2bf025a101c01480190789234e07580d926c5089611280f704fe1034209840701d6036446984cb1f1a11cc8b948d380e6089407e88d2844b09fc2088071044a3e2c88687052b16434a7c5c22504fe103420380eb01d203640388f8b1c5e441c38290cf227a0af49f6827d241a133a7c5c2bf007a089403d84071e5e562cac74f2f9fde439c07580e901b24fb4267920d0579089679786ad040e1abc15f803d04fe104c096840700e201bc036806302fa1f9c7c5908f2052443c75b87c5036e044c8bf848d075e08927c5c2bf00de1ab4103827f082242348138f65836e3d6608992b2844b089434c4f49838a4aca112c2250f2d3cbe13f840d082645ca75bc02900323a1e23391dd1bd751b41f243c5934e0f9219bd1a1082e46aa13fce87057e01cc13f908b21020cdc7f5828100e637e4af9433780e601bc7fe811300e241d40968fb5007a101c03180290032) (q (ReplayFast.packedGroup 6 0x494abc0c68f2a0d36066c085490a96356a6c0cd810aa23592bbfc3cb1a515df61e4950c8977130c25d80f2aef7153c6b95779a4a20e22bbbc3d909ed48ae1ec922aab7756ec2d057758cae18f47fac5971fe95dce0cc8342aee30f6427d47db8c8a1f6abb7c54d15dd5dae1a681992ed6511abb6c61b0afe0e3abb5c56911555da603093888f4f0b1c32687a6aecf1c6c3a4576589be165cb1d576389be50fabb0cdaf2ebf15346c7575da5ae12dabadc24704cd46de3d0870d236d5d662a48d98aa0b54143d9575780f20912baacb8d0a922e0a7dfcfbf1b155d4e573854b15f55d4605c81b0ae9f04b4a385619858e5862b35c20f2cd55d362a68c0cad530824b545685841e5a12b94c20f2e515d2e0c481aaacd759ac596574987861692b40c54d2d01575610795d504d95d1e18d866eae8b083cad8826d0e421e82ba1c4452dc55d062a685471af95cfe10289aea6674ccc30d573d8c365ceeb918388ae73545c30d5737a4665cd67a682dc8b5f088c2d7573382ee06aab98c3db2d81586e25c961aae5f0f0c9fa54e183325382b96d64f04022b6ab95c2092e530b1cade572780ae0502b92c5271a655c8e352874cae43075c4e9571d8a525c72b8fc4df0c795c76258909eae3749bc3af5241a4825c662a6854718055c5e02d81aeae2b151c2a68d8291570d1c45583429adf362c2a88d6eae2715342a78bf4ae2330142a88bf89adb5c446b65541aa82578ab88c54d0a9e356a6b6cd890aa235b2a88c6572a215c3e18b945eae030ffc75b529783ae0e3a920d7011809357e0a992969aab0db49204d539abe35542a785471aa55c3668f854f1a5d5c1eb8396faae17146c28f852314615c2656f820116e15bde2a4854d18d936766ce96f6ae0f14742908d42ae0b362c2928d349d37362c2948a4a8d4f193474d44f38d4e13cab81c2c70c920ba2b80c549181d36762a685491b395bfe3238c28adef5bdc6c45429a8522fc460e8519181550a6b7f94290a4a2f9ab7fcbeb0a3e3012b7ec54d0a92340ab7dca5b146e146452449118136028406b80e51221202611288088047027401196e8adf35b8c1a056f78a8e3602b7ac6450c92191c64256f38a4a2792b75c4b1096a2f92b59d6eb2d655bc63269214addf151c5f456ed8962185ab75c54f0a8e2fdab74c343068a027cb7156e7813a027c1a256e58af24572b71c2d505ae00dab70c29b27e15b7e098927103b95b769df84ceadb71a449b452418cb645c2312c4d30c4a4902b6cd59f0d115b5e10082daadab52941bf56d38c0a185a6bdd60f06ba567a6aacd7b0a963552920d24109f55756aea871cada30804b2756cf8c061862b66c03705aa3ff2b65c20f2d8f1914b6356c9841e4e8a170c12d05c15b1e1bf96c5a3a21f243118724ad87083ca5595b12b771884add56c1827613f2b5fd4f10f3135862a785471ac15af6107820914f15aeeb5d854b0a8e35b2b5dcd9d0a9e3592b5cc6590b3218f2b5bcda30a8e36bab5ac20f041229fab59cbf90a96303ab53c6370c665a9ab58c0b907c21202b56d6ad0a8e153c6b356af98ea151c6374a7d841229f2b56cd6f0a96367ab55cd690a963662b54c20f14ed5a9e11985d4ad4b18e41a056a3859e503ab50c4d709ee51b4b4fc3b32d3b017c1f3569b825a48a2b4cc20116095a5e1e1812d09f553cea7982e2ad2b0b3c1bb8340ad2704b4a3656919b62153c6ba568f89ae5a36030805d09f55a2e6bf854b1ab15a266c1854b1ab95a1e31f82cf0caa18f2b42d2212c9d5a0e631854718c95a065c08547170559fe1008266acfb1a8c330567b841e59e61ae93a2acef08249d14a6f841e082453756758a9215446b056738a9215445fb56718a9215446b3566f8f3a1d2a7e1c5490a9a303a6afc5490aa215346af4fbf8a9215346cf4fbb9f763f0c2d58fbeacdb0804579566b84122a02b34c01f2599599e2c8864723a15996163864f0c4d598e28d8c1aacc3082453a565fa9e20b8ab2ec4dd2a45596e29d863cacb30b8c16d84f11eb5574610795d1237d592e1a681992c95595e28f91beacab195c1ff850caca7191c3305651841e593e16382daa4870d34921564d8692206ab25c53f0c5a1a02b24c349059e0db41a15647844a2302b22c2c72c7d590ea7882deac830d541c4563f83fa0b6a8ccc2090f31465e8cc91970812464a995d32b0fc958f616783790681574616395d0ac77195c31e56398ca21752b1bd2c705ba0b1c61b56358142136c27b84f9076604dc01b5633ac6634fc2958a56ac6714942948a32ac6303bc1c1544b87c2512ab17c34f103558b6112894a928f08944a3490b844a242ab15c2ab2c53072c1c056278216022ab12c12d258d588e0c4942eac4300cc0108140ac3f00c492d561d8a8e33e2b0dc4c101e5586609782dcac2f0d5434556158c7e1a3c340561389be00dab08c3291c09583e326835d0d1158360968189035d582e0c881acac130f0caee56078cae1432b01c6570ba957f61ac837f244a4ea2afcd5a52a8355043f055f78f921992ad2c64b2b49575691082e2ab971c8c16d52e3a5c60e3aae4c03705ae571e270863cab5b0d54af554b3a9663b82ad3c021042d568e3cc8cc8ab1f0adc148481b8c7e206a916d42f245a4b0a3edc7db0cc556261ac8cd0ab0f12fc2c3557d8bae1732ab3c06109015566260955187ba) (ReplayFast.packedGroup 6 0x76c95a807c91e310348d248a38e6a0cba44ac8951146194c41f8947277e153c4ab48a3912a195c41f82251146250c9df854f12a5228e32b88951146196c07580e72932269c2b5812d28a20f0c47882c72396594a478c95d11b5228e07580e7115252642b59451078625744514895907e225407580e7293215ac32b883f12d22594ae194990aa623c440788210a36181446948f1a932154c31a806f00da05fc09683510a9a25b4af5877f06aa5dcc4784965907e25a4a4c85530cae190c29486630f8e47042a689652b4a25b24b4c653107e15344b448958a9a22524c5d4a30cc105860b0815f1d41189e038806f0c7218c41884625a48e0b243128626930f3acc2d58edc913b03f41c6483f913a20fa4bfc2cd06ae0ba244ec89d12fe0824ad589872d8e262ac44c34b2869621e3f186a50c316216a1d82572d4950ee2ff943ab1070f0c21a5881862a18ec28947938c961e4aa13c487284d3d960af8f64a83702f4a0d4eb583a63ad26e4c34b1b9154962fe9524ae8f1a3c2c553e5884a4f92145c0f905153b6e32a868f2e8d0ef61de8edaa66b058c99a55df80d2577a593c067164d1df607e877c8f2b019c3ca4fa5847e3e929d7c043275d4a3e27783d284ff16ac947827eb0ff105c020807ca93f0594a138411240a051c0098003293d61f604a927ab0f70adc15a80f2ae6b5cd4c07558f8162563ac3cc055011961de2fa91d30ba961d61ac96d8b0e7026c050847eb0e3187c781586f91fa4fdc23c57fbafea5feac36c63b061d61ae3198635025561a6059847c80470d3404e809f01c2038c9e68022b0a35b8c01b8133032a1384c285867820602fac32c0db3065618e1ac8bc0b0c305ac0af8e7eb0bf196c289585d8dd61abac2dc351036127de1ac89f6ae1b14f42a1941f039a03ca691d70d0a9a154469158598cb21742c2bc1b1035a046ca4a5811b0223472c2ad105047e3b62c29c037032a5ba2c28c14f02554356167924e9f6b3b8486a8fb5047e443ac27d25b01ce00dac26c1950255612eadb967cae3f196cb8f58498276162c0d4903909f1611e2a78a8ab08b154c2c558438aba162ac20c55d288960fe86b8f8f04c644c2b39d6731806152c5fa5829859260a2c1ec13b28d96036100980cb07715445455839b07232fc2a58ca8b073151c2a78ca6b06f1354a2555c78cae571ac1ac09d013e0d1abf4c3593019587e33c81b0a247587c12f4f7b9ef6448a6b7d7e91add60ce92d81ac9f5b02847d658318ad63becc17c1d3068560b62a68af8a24f449c7c18263218d60ae1ae8359165d60a61ac8330b04f2acc2a88ab496bb2d642a68b5cb04b1534c11c54f19d1357e1868d5f065160861ab8bbcb03f154ca0e581dafea54eabddc1972f7554ee26e953aafff4b642a056e585420a9c2fa54938542097a842d6e521094e9ebff9492a23f011c9d350eb839204840ad4fb78396496a7d6c3b3006d3c168758f05047e447a739ce8b1f6e39cc0b28facb0372bc41118d86b0334acc00587969fff146c5074e8b9d3e3a2c0b58ffe9d3f057c0b08e9eafb30ef422847278e4e0b6a345c68b246a5f62c0bd5af293160561578236b027129c20254558c9a5152c08ccd706ae321ac07c359071560361c48f4d2585602e0c9853eb0130d340cc940f11555f3632c97f50c795c1ebe69706b00f0d6461657f1807a01f2568caad157e0d5c5684a9d840248b254dd7f115362a72c02c20104815c5610092c29f7f5c547df58038622049431e580183a61452bffc0dd01b60e02bfec2f30a255fee32d95c6aff32dac28d8b66afeb0b44bfa57bf80e203a4bdf536d80b64db2bfbcb71173614645c457f585a600dabf9c49d09915fc61ae8361155d5fbe1128832ae4b0ac411b4d2fae4a28b42948d2eae4b148c28d8a30ae0f32541b08c46adf75c1cb7d97251b115fb60cb8542afd70d6434592df06655fa62a6854f1ab95f9e0c981aaafcb25b44d4851b13155f8e32d84e105a618f2beec4db006e04dc27c57db8aa65502b82d7dd2fb65c120eac15103a9493e32d924eafc302f423e57df82a60c2a7dacee11f6a3e32724c3591c920ccabeecd511b2e14646db57db8a3e146c6a257d98c96320abebc359065d5f561ab8a1aab1b43ccac68ec6afa70b6498e46c580d61b12be8c05f02815f3e6468361187d5f361ae835918715f2e0c98542af930d6419792df0d19047608e811f0c795f1e26f83c0af8b0c6c18657c385920b1c61a54e7a9ce0dfabe0c35929695efe03780e707020c2abdec0b10359552e07980b12a955eee272853eaf730d6454257b78ba61ed2b7fc66106fe5bfabdac35727452eb65d68361177d4f261b793c8af6717fc90657b186a602c415b828caf5f29542908d3cad1359c4b4457ad803200a4036807307d610d2b61c4eb2d855eae5eb96cb1a015ea630d97a7895a1632a79c20f29e55e961ae91c2af4727a42958be6af435e8428f852313995e865b3852b13a15e7e32b85cca143428416d579d88e24fd2bcdc51327be1432ba1c63b28960664ba157998bc24622bcbcc010a96305abcac1990a855e4e529854b147d5e4606e80db07055e3e5d2820f184d5d0e31d94e32e86150a62cc5490aa23162bc6c35d07115e2e1028266aeff0f34bbf5661841e5982bc4c55d288d5e1e349858caf0b51f42c657838fc21a2a929c6510d1e))) (q (ReplayFast.packedGroup 6 0x5604ca2c75d0f01650e314862d0a256506314862d1bea38046f781790426014c10b81eb0a2664fe33e867b08521f0c969828cb26f19d42b6858d326e64fc70091f71bdd64fe0858dc302ba64fc9a792d3011638146e9803902f203e4b6f8de4b26f19d42c6856d1b8618fc0249937327e4b4c2f0815d1c6e376c0bc80f92dbe37b2c9fcdc302ba101c218852d1c6e1e040bc82071eca37b2c9bc63f1c0210c42f04dc39b8664dac9ec205164164ee3208d8515e208246025939833259226e1c16f02da04b431f8dc3065237d26e1d85b26d6370ac9bd9370c7e19042768a48b26f1904c9b84ed13d164de320993709da63e44dc59378c8213b45235337a66e4f8ac9ac46b020e1264265593384ae2682c98c6290c5a15a40ac8510b23719d4c8d80f2aa9f19d49e282b32a9d647e7208061323d391614e8e2a9bff1aec9c54dfb9bfe39146fd592f8ada13323a9c75d0ea539162bb85811c8964b623683eab257107c2128e40a85703ec9f18459285564a607f987eb24f19d4c92c5650b1554f66c7953d1b5d648628f9920b24734fca9e8d30b24314946c2591f8c824d7ac8ec63f0c8231a46cb83611975646e2b1954eb233571433a858b0b1a159425e591793e6083c52f48bd8c5e19f445e55c58c5218b4ae248bdb06a22f2531ca63025e309ac8ac675322713142c64fe780963f9ac88c6590629643ebcf9603321b0ffc2f0590b8bfe64262ca85f4b20f0824a7345af8c9e16bac82d2cb3009640e1ab8388b20319048ec58ff855e5592c7ec20f2b75094e1299210b1f7180c30b5399803e4e62c7cc2092b7563de3f392c6aff75fec01b5739ae72169a4a9c44924ed245e1b0864912a6245c1bf58f58956128ca12582f839a60bac79c4dd2fb1254e1118952b1e33b54880823f2191456e243848b22b563be01a802d004e007c1a696f8b1db1354c75c65b31d3054c28958e78c821a02c72c5552bc55b7e08981b72dbd619e027986694db2d3458c820914d9638e4d398e180be13dac6fc361059a0cbab2dd65b068d63763248660b1b718143259214b1b311141e0420b892a082ac6bc1b902021b3ac6ad1bb06ae1ccac69c3c90b3d63469d68614b19f2c3454b820f14fd633610082051845262e4c5861aa05340a45dc8201167540a61048205162d40764cb887d041e22c27d4c03f00f93ab67d4817102ca40a273cce7902e2059480e4e799d5a39fa4b4ce7902e225a2756c1671da539e675681671cf10bf611d823705fa07cac65d1fd2859632608b818cb18f184c12c85f4b18b532c12f58c3894614e4ab458c1894655a2c5fc65d0bc162f6173814ab1771acc3aa852cb17300ec03e58b581b603bc2655861803a62d2198c2cd066125e64bc98611cd162de04b80951e6962d601983e6afa700d401997d2a65b06dc99658b3836e62c4996d32d028962c60af8f148eb71d6c36158af86a617fcb0a539d82024e72c56c1f1055208d2c55c10925a162a60288140ab3f567ca5a58a7854e4c548f553bd881e4ef2b62c2b1047556eeb62861d2b755b16b628660a6a301849a88218b14b04740a058a38b2e10042e858a1848e17dac4fc4a308a1626ec4d89d50a362742c4ecb89173614744ed589b8a52148c5c158998aae0634375878ab12f1814a7558958bfa206aa8bc6172a2e167ac49c6590b2a1732c48c4db09ed623e1ba839eb11b113c29e588b89c2144a952d4b5254a1e62c2ec317073d212e235884ab0131a3c33557e58b5645f2496c64d125a48d2bb9c34d068618bcab1c5fd2ac55dae30082ba802f0eb40268016a61b0194986482383e608e2143c09f01360a1c41156c78b864faaae1c03d022a03f40c6985d00f9564e2499580a947121cac0533f821601b40e9933ea7c712341d783f2a6df04540da818ca493106422d93e283f3097c0fc85f2a45f15dc0dd93288da700f4369500b838a05327f3c3ab081639ae27783ce92f305ac0b28fa692cb25943a4496982ca402a489c2092b79234e359807c91731654a1d489d833218ec1a148959fce1f7a401c29b06d1190e329883f0c862274294851b112a22e44899231100522e641f8643113a14a428d865b2932154c45c88d3120b0d749c187e50e9e15f41c548d3918e48c43fe48b9afca48c4410489d8c86225431a883f01d6039c037806d0cc622b444e857703ae20740bf89a9293204b42b5865b2ed6238c47f9383245e4b1a44ec8950cc618d407580e7135252642a9856b0cb65dac47188ff27065674c074643912a190c33195ab01d2039c32d88e313520e0c1ae832122d9198e32989288c87492432186630f8e470444a8657113a2494ad2892e913b196c07480e7112a234c1c186570c86198c3e391c10c6a03ac039806f113a2414473851506b215acbb588b8920b03ac073807300de4e0c1ab89050a2a5dac2b5489d8cc61f4c3a787c70e5a08940ae806d0fb6239c4d288b3058e5c0c1758ee729f6088c089838b113a4dba469c65b107e25a444a89790cba01c419195930cae423c0eb892511a6443a4bcc969112a200c3ed835d0cb61ff24b4c65d112a196c19189691cd620824b4c019004a05040968643107e225433187c9248e18c431a80e7116625e4c048968a3970664750c34d068525e62a3897892d34b1c48249658e6a4b124abc95d102d254e16682e891a716ac469494781fa) (q (ReplayFast.packedGroup 6 0x3c84209815d0a02142404e806f1ba209fc79382b3278a0e1419d94190c7909fe13f940d000e508213fc4950b56079c04b829d00de01a46e8827f07ea08fc3b2929d0ece3c4c786926b0d6e1f64172996d254665ac0ae942300fa3c2c78c8039036a06ec0dc8f091e463c5c04e81210a1214041ca91fd290a4c7401b596d81fa3c2acb5d0eb32d33c240da8f0aa5db3c94cb3842925da3c6acb3c10925e7659404752eda8263c640848097053a01a42d5849507563c2c78a92f302f23c5c047840708620fd49768f1eb2cb05e478a59638b560eac24a83f8ae17518c96256fb84f64db2911c5b924453d362108fe49dfb0d4c05881b09ddf0e247a696d69a5f34bc7778411234534be204840d1df92916b7d8d2f2e1614ac2928a44b2c3148c2948d84ab13562468b582b99f60d6465b4c93990234641ab8cd2988b60ac6228361192560ae1ae8359186d5f56c158b4106ae2d4a282c4ff0a0a07ca7fcc9f72faa28a24fbc9f7140d3a5e8478e9702d23fe2c08d707302146fe8df8c809887310c1b08c909f4305a40b781711f414ac607e92b093f30d2c4fc589da00e098c796589bb1366272a97c1592a5d3fb6cb08fed08b63c7acb0c46108aa3c72cafc087329f653c71a595d80421012cadce0b05da3772cacc1b70295655e03083ea918703dc4614dd78c7e0ca46eb56118c7e5842caac05b0c8264b23bbc7770eda10f2c96c3b33259654ea4a99518c7e0ca46f0594f85da3782ca6c2ed1c95652ea6b94d5051d652631f83291b8d651e31f83211c6d650e93c87953283004c1f95211a1ae444c11f8ee293f348440e5834093ef27dc4fc4fef8c7217b47f756398b2a58e2c9fc35906ba30d2c9dc56b2fe603cac03c35d300d64de6358cbd06ae3402c8fca8714de2b2ac8ec41108123bc2c8ac10931af015404558bb8212023ab1dc4d52c753dee1ac8f7ab03718ec2a15225a37e48948dd57ff8b2a4f72bf9c0e501c2028404e97feae6b19e448456bd8136027c33b8679051d5a661a49834ac0317fc9e051d98c024762ab8c0a1013e55c2ac0c2c92e69553e94e93e2aa070b3cc1a54b9813e027416792109ef7026c04f8f7aa1c718d4871543581ca038c050809f2a054d5e94e83f4a5db1d9cc6b52a986920d128e7c34b04ea0a941a381cb01e5416e09d89848883180415a987b0976110423e496586b22594c074f5b8cea16326e1cdcf1b86391a511c54d0a92288c2ae8a209c130acc2fa47b1a5da1ec26e9c411082e374a6fdc4430be537de8e787989ba7647c7214dc38822390a6c4c4290a251c967ad872492bf03fc712422d83c608fc11648bd8c924aa2354ca911832081459245b1ad7a5a645cb42ed89da0bb2201c62305b50bb66e1812d1ba605fc314863f0c8218b420182ed0b62054c634850d0aa61aa41aa95eb18d51aa63208aa318ce18fc634862f0cfa31acc8396cb186250d459a45b18c82054c5d942ed9bee100c31586290c5e19f431f86410cf618b41768c0b0a1a19242a986610f8e47042d88c0d24960d84aa08bc50c06257a2d8c6410c7e302c1aa95eb18190bb66e1812d1ba605fc0c38df7080616c4176862d0c5214342a9863f0c822bdc6c7820902a20b1c17288bd064201bc0a186a906aa24b46cb46a98c5a18a428685530c7e1904172862b0c5e19f433a867b07461aa46cb892d323a257e1a18efb0be51aa625582a730f64d041098e090b0237ba176c2c71b8604b46e9817f030e37dc20185b10286192433087cf0f8e1a9439682ed043a18ac31486a90f525b3c2ea47a98c7e176a354c57d1c0116c603781430c5618a433e86750c7e1904316895f1b123614602815102a614341908c65058e192482d82ed05d60874c0d83552c060e8c25586a8880737dc6e1812d1ba605fc0378143030e19f433a863f0c820fbc9ab815102a60c8445e8dfb1b1236146028c650c920b1c2d8840320b60bac1aa83a30d5361ec6c596cb170516c66c3981b0b2216c417686a90f5137ee31f8dfb29724ebc70054b99bf618fc2bb8e4d275f10942f053579b8604b46e9850702fd37de6e1812d1ba605fc33a858b0ada18fc2838df70bc2374c6e1815d1c02373c721803d01fa104c944d8bb00f937de6e1812d1ba605fc0a988bd0c7e061c19086750b16141c2c6849d03a215b4037815d080e6454c8c852d0eaa1acc6fb8e011b9e00f407e807c9bef18ac33e86750c7e176c6fb83a3263e0a9cb014df78c5618a431f954f055e52e26e9cdc302ba374c2778df7251238dc720817923c637b47238f65036e1b7c37b939ca513370c6e984ef0c5218b46f28429085e4a247174df78c5219043168df51c0237dc0bc805526ea144a6e9cdc30c5218fc3168dd31bea38040bc8513085217826e9d9371ba664ec6e1858126ae05e471b8e33086237929abd93b0b02370c0ae86290c5a144c288935725a637946ed8e471bda03e408597f30226114c9d753578852109c7234de58c7e17826e9cdc302ba65049ab8e0d1c0a05e46f281131eca1b74372926f0f0e560496996011ba5560620384310a5a160470453579b860574314862d3286101cac08e3702f237b47b286e50f0e14b42c093571c8d5606ca18053042e07ac10991f7327e5602ca1c053042e07ac109867d0cf64b4c8f8828cab03370c0ae8407085e650c0bc8e2f1c6638c42c084870a5a) (ReplayFast.packedGroup 6 0x8a60aa8f0f05ce03b411492691e1a4c667888f13253309c4a015275a4ea0202946c1cf29393e2ecdb81551e1e01a40d9928d012a3c240e481cb1f15482e23384ca9f174c6478b4eb785ce3c5a2e0c1b3039e072ca648f068493073c0e58f0b25323c1a0aacf8b02aa3944cbe8eb682ab66dc0aa8f8b1e1603f40e48f09039e3c5c2e080db01da01ec356870f049265f47c541559f1603b407380e11ba200fc0208f0d1e3207a411b82350cb20c0c0aa94529f17170478393b91e4e3e2c728956f336e482c7854f8bb2ca3e2c7925987b2f23c5a7c5ceb705ca4ee47938f0701b603b4cc38f1b331e16a411b801f006a3e2c045598781da661ccbfc5c3046d55be78385c1036603b472899b71e1603f479094bb240a1acc040807b082600fc7928f1b2ade3c329dcd3b9338d659678399bb1e155326a4192b29d6f3adc0e681a89d6f03b411a80db003e4a0ccc381510a29170606d80ed1d6e3c1ca6485c132fe08d400f9965250565fe75b997ea9933adc78380db01da0574cdb8e512506007ccbe82349d6f3adca648e51336e170275bc0db01da08d400f8eb702ba4a0cca1d9b71ca13ade0768235006a170475b94391e493ade076823b333e3c6c0768235003e036c2e0808b315a3c4404b81f5047606cc793849505323adc2038f0b08623c7c0809942a99353242d48f0b1e4a16f42e18f271e36663ccddc1671e41663e06d91ef1e320b9478580ed331e3c7c218808f1e2a3c4c18b93ecb31f12541d58101081266ec1fa8f170ec6072c0e992052906402c79154c981b603b411b823b003e00d41729283011605747928f8b9e1647bca1c84311e423c6478d8f1f32b2481ca5145c181da39442e094c904763c34cc78f071e2a0bd47c545c19e4a394403281b301b603b42d485bd0b8617047938f1b092a672478381cf03923c5c7848f0b053e025407e94230d8e3c6437e99cb049308d4c5681e11e22092413082bd1e25672e07380e11ba208cccc7830302aa514c78659c981b603b478982c11e2a3c4c1ca8f8b9f163c2ace3c0ed338b667c11b5801839e60029dcc1e91e4a4ee478959c38dca1d9c1fb59c19e423c2c0b38f07039206a2cdfd5930ab266f63c28762b36f3c840b88f0aa4170b94c568f110532025c076823503d23c340fa801f0476180c0d980db2416022ccc384071e361254ca181011e3e10c475b520b9ca2482c79284950b863c6a7c5cf251ca203f478b81b301da0194cdb82e522e662b411d8f0d1e22170c2de8f1b1e4e1254cc886b11f163ea2cdbcf251ca203f478b80ed1ba266dc78993b91e4e0a7ccdd8f1b0b8608dca6b8f110a0a025c791849725214ee606d80ed0b7a4f5416094d7069e4ee2cddc1b3053e12543ca9291012e66e60078f1107f216a4a6b59b79e4a394407e80ed03d255bca648f1b0b5216f479384952846518478c5299a5323c22cdac271057966ce1728234ab730a647938f13333e56e2cd8c29f1e263c9c086849f263d66be2d4930eb35b62b478859ab8546535411d998f1e1966a61d6843ca56f070c03382e7001a4a8c34d8701002208ba006c00b001a4adacd2cf2701e203742458495092e3c7c78d8f2308020ffc2ca90cf0aba133acb8c1e5052a08fc11555ef821a3c7c243848932e23c6a939d27300fd56e60848e511e16043478f80f501ba56e478795ef334a08dacd3d275261157be07a81091ca2043478f8f0b2b723c3c06e99a71e3657bc11b59a79e160424728810d1e3e03d4a4f55ef81ea0424728810d1e3e3c2c01a8165036e019406f8405080e3c847d485810d5a1acc35882070df266440a595ef1e2e0b941c39790b34b374424384891e36141479155b9812e05940db8295047e4fc490595b905ca12242458f151e2e3c8c793839526e1668e0ae816502b63c1acd0c1bb1e15667e2de8f24b33b3c7cccdc4251e4966661528f12878b01541e259978ec61d94902926b2566004411558bd9e0e06dcc0c84311e4960668f18f190216022c81a8f1b32c63c54789876327f24814c5e8f16a06b014c7868f1332ce3c1c78a8109011e3c2c0db815d1e4a078c03480551e3200847f28f27053a606478f93f927ee3c5c2d482e7206a08bac0ccf07036e023c0ae8f21020247b420a858109163c7425088fd0cae61f47849819096e114caad98f30a2160663bc87750dbe60628f6c4850132040421491ef011e022c78c94a700423f9479394391e1e01a414e8f1502f23c847838581082a06dc8f654398852170ca1c8404b32b006c05080d71e3a3c9404584311e3e10a4aa78f1ab32701b408480f2b323025c14b92a2a64f0a5478993271e21663e11f8f1505f63c3aa29d31d28a565fe78a82fb1e0d553ecbf8f132826529c08084851e424ef4aa78778b31b0e5478a598b89163c9acc3d987003e6624045598781be661ccc4c4291e49661e01a8405330b170c79259838862023acc0c06d263e4c8c78792ed1e2165fe2078f20b2fb0bec78a597b892a0fdab34d669011565e617a8f14b2ef108cc6b597585ca50ce78894331e1165ce208820ab2e3141c79153199e0e527498c596f836606dc0da8f071e12048429c925b32d70d340d858ff84fe3c52a42d29d07ed50867288f8b88263c8213fcf0b036606d40dd81b91e123c8c78b85010a12374413f98ff1e1d09fe2838f8b1e223c6c87581791ca2))))) (q (q (q (ReplayFast.packedGroup 6 0x33c08885790a66063caf486f086133c3c789814700560a4c184829b1e2e009407982951e220a7479380311ba2486c2f682b72fc60dea184c0251e1e3fb478f82951e223c4c14d8f17053a3c9c06282930222051c6e884ab1e4610fc1c2838105ca0b4c7858387072a17b42bc9803061262cc783443f853a3c9c2528f1d09523c6c1d784ab1e460a54788829b1e2e034c088832b067a3c24299818f0de21dcc21f4fed853a3c9c0a3849f264d1dd60e3827f05ee3c5a285c8fd1ca215d424483a51e4a108478c987f33421ab435b87890ef6155c8fd852f08a647a2282c0650aea12241d287970eea47ec95e845323d214bc06a41f39ba2141479181f51e4215d479381f11e220a6404b848b074a00d4c3e84052d8e101c2148f191ca201943bb948d09ba07cc2858f07293a0714933987e8eef122c2568f1d1fda4af41d68776b0fb12842fd58198bb63c92b53c2d12d4e5ae2aefc48b092a124478f8f1b1e3a02843df556f83861ac403383a533223c44356800b0f2e0a6c787999f29ad53560e18165294e669ca64c3a507770eec03e54a78386019c1d28001000e000c01f81451e1a1b9436f94d50ece16a43dd8f1b0b8e3c9ca41c48b053e4a8a9dcc0691e22025c356879726af3c5c0dc8f0aa65b157492d53198d5a1d74203842508563c6c78c8f2107564c641538f27092a16ac1fa5319a7f23c5c35986f927da0e1c78581710372076a34bc57903763c6c24386971e421814cdf46978af206ec2a98f1b0756121c20383a5028e0fd43b187851e4a3c84cdf85570c161a1429792630d2e3c5c04b8f091e22145419e819ea5f73c6478d83ab090e01ac0508407074a051c25192fb1e4e3c2c98c806d0212664c98f9323054a3c3c7888f170b5606e49ab9990a63312b421a52fb894612b40a382a7332610d295ec3a5095a3c747f68485096d4a862548147054e664c00d87c31e494a6629785568f2b0acc08492fa8e0b3c2c218810d011e051c0369995251a3c9c94c8f0f1e1605743ca8f230376659c3825299821a10c404798ab2cd20c5c78a528d854e4af293dcf0b24eb03f40b8807c8d93668420883a5092a01ac14c809726961e5c36792050d5a1d9c93a86c90b563c3ca6a91531e1a0b9401f807f33563c1cca0900a8d93025c14c849500d60e94364527580d60e943678767335d498e1d2806b28263c2c78c81bb08124a827c5c29904953ade2d48eb71e1e0a8c8a982c10bb60c6478a4eb78b5216ac4b38f268f2b042c24e8f0b00da051c78993231e226654079931f278e0a9c7878f171e4e06e49768705b0323c1a2e0c79507e505560aa8f2500421f0c7894155b0260554cc28f0e8a8b051c14985c082ab129c2838f0709fe604c2d4806d028e37440aa8f1f0a8a0e9479285b50b76480c793829d30fa4adc7848f17206a027419d808b2f9a498a2e0d9931e2515160aa8f1f091615120aac50702aa15167938fe51e4911ee935908082ab62f4785414788f639440aa8407028e3c7c06d8f2131ae105478c447b82aa051c78f83bb88363c82124d87f1e31055679081551e1e051c78f824909123c8c0e98f1703a23c1c1738f0b039a520c1d2858102ce15149964249828e3c7c1d28f0b04923c5c0e781cb03a63c1ca418f2333764b6c7904249828e3c7c1d2824907763c2c0aa8f0f00d206cc14d934b0df211ec78381d11e4615e42a299c103bd151606d80ed070e0b04789447b82aa3c3c0a38f1f074a0a6c95b43bb828e3c7c1d281551e1e02540658f090392072c78392b71e2d0e960808f0a849316a41d28f1b04923944cc48f0b074a3c6c0a38f1f02aa3c3c07780db080a23f401083b107763c7423d80890132529c0ae81511e0e577c78b81cb03a63c242a28f230a663482124c5c102aa3c3c14d822704423c5c9469275049117062d483a51e3603bc2e08f1927d63c922e0d9b7028e3c7c0aa8f0f00d206cc020987f1f161ab411182070f2e02540058f09028a072478343a58b820e92306c40927750e960a38f1f074a3c1c78581d11e4615e479085893382103c0a88a308b83051c78f8487074a3c1c0e48f09012a06cc0aa8f0f00d23c2c08081cf1e2e0a6c951929d01de03b420383f7281a16a430a8f26874b3c8478581471e3e103c24381010b02059c1d286e50ef61e1c25b85510a59051e0a38f24874b059c0aa8f0f32b2170475b4147828e39446e88f1306d710c407780db01da0af49f684cf26c262d2114c15d011d051e1148f17039e072c7858f0729060dac902814686d73c941148f1703a63c8c94681cf1e0e072ca418f0b01fa0dac1d28f1b0c1a3c2404a81551e1e01a40d986b30e0a3c3493d934a8c1b125c2478f270c1a3c7293dc1551e1e03b414a9318874b08a478b81cb1e12025478580fd03a63c8c0e78f0729064a340aa8f0f01da124c7a4927b240a3c4c14a86b31e221c1494c8f0c86d7101c2158f190082425c7a442299e4a055478781b301da0a6c1148f07039207447848f231e16025407e99b71e260e949dc86f306d54ee60aa8f0f00d206cca5f87971e3a125c2498f271e361094306c3b91fc90e961c393ec86d7077c2bb8f20845366dc0aa8f0f05ce06cc0a581551e1e0b9c14d81b301de03b43719205074a49ac114823f1e1a3c4ca0193ed04e20e1c7858f1106d603f404b81e7210218342d491eb1e4d) (q (ReplayFast.packedGroup 6 0x3f498c92748257127c8f5412985460c4a093c5ff052104960dd94be8247043494641119e1639440b281111e261e5406380d300e23c3c78a80e901b2374417393f11e1a0af413e95f2822304440a38f13054e4d02088c00f005a006c01780a11e3a3c942468f1b0b761094aba400f828e00ac0128033024a3c6c2df8f09001e120c24a8493091a121c7938f231e3a3c7c29c84511df610fc25d400f801e3c8c09481270b7e3c240928f1b02463c1c0958111003a009401581471e264d6478f8f0b036e527c72899930212128c9418f1d02ba026493c412982523c3c0928f1b02463c1c095814d02923c9c2d592b733323c5a0a6c0f102523c3c0078f23024a3c6c0918f070222030c1d28f1f1e26055415382a1029a3c9c78886e30b5611ea0a4c1291e1e048c783812b02220acc1568f171e22070c1738760825304a41518f12825316fc784812900660074012802b0062374411a823706125f32093c0250056051c07a83a501e6127478f400f8062052478782a9055e66cc0a48f0f05520abc0918f07038a049478d85bf1e1204a4093812b022200c46e8900b0dca1d9c17e869b012e02640078f111e3a0fe42d4823d0be20c1c31e42fd80620bf2154c1491e1e00c428482a91e260a8c17ec37b0b5208da154cf1705fa049478d811102463c1c284900b0dca1d9c36f81491e1e07142df8f09024e019c09580310d3666440078f1107f20aa42d4830f04790bf60928f1b0222048c783850920161b943b386df02923c3c0e2806702560bf434d999133710bf62df8f090252374478982a305fa16a41bd450982923c3c1728123024a154c2df8f09025200c4afa82388293048c783850905ce052478b45099e26049478d85091e4e16ac37081231e0e0714095811106f6003434d41499e26049478d85091e4e16ac370814705ca052478a46e182463c1c08882a1054a3c4478b82e70dc2402a3cac18f1e2d14263eb8f0b1e260a9c28481231e0e0714095811124f21a6c0b298b105ce39443ca8f168faf025c04c8f110de317bc78e45bf82460624c35812531150dee0928f1b02463c1c08880250056051c07a83a501e63c7c24e84991e461f5c78e4313b2f208d2124c49b1e3d049612481251e1d05261ca8382824b048c783812505ce3c5cccc8f25029216fc2da812505ca00cc00e8025005600c40a38dd12b920e12124d985029105560918f07004a00ac0a38248829300cc0a4840502aa6672124d3c7021a3c5c98f82e71e1d05560918f070ee600cc09182491ca252741d28f0702224acc0aa920509161acc793987f1e323d34792424980660524378415580660524202840702463c1c095811102aa4acc93c92050002234a0aac123293905260918f070256044424184a70942126c7918f1d1e3e071404c83a532ca49e2092c1231e0e04ac08881250906129c250849b1e463c7478f81c501320e9434d41259e26049478f803304921014012802b028e0c4c08687bf251a4c8ccd241258066092420285a902463c1c09583a506f63c8c79081551ca20524a4e841b1e261b8c902812524d61acc78785c980fa0016002822e82ab05540b38f0a86f70e940198249080a16a427081231e0e04ac0888dd1038a122434d8095001a3c24787812706f50496018814706260a8c09242498fba39442e492050d66092478980c706251f762138f1f1e260c4c950998a8493048c7928425084252741248f1e8b93048c78385c90ee706dc785414982463c1c088949d029117260918f0702220532189c1231e0e019c09581110066172415182a505423c3c78b8f110386025c18992a3074a3c7cccd84050b52555c370c6e1210117260918f070256044401980250056051c6e880f3332603d47288f0b02ca06dc0a28b27240a025400086b31e1201f409381290b910496aef8f270b8e08da091c123024a3c9c21fc2a71e2506fe0bc9282824b1dcc0918f1305463c3c03481211e120a847888125012a04ac21f86c725da06fa3b9c1211e12048c78982a51e2e0a84788832d05463c3c0f3812b27f51bc6cc484048b93101c9018f24824b0484cb44123805600940a3812501e6048c78b8f131e2a0bdc1ca97908b8b0bdc78a41bfb2da39420c7d3f91e29053e17b827e824b037c0918f171e2666341604123831e3c3c03481211e12025409581bf029e14240918483095212ac25286cf1e363c8c78e87730a661f72091c14f024a048c6e885c524463c922e2c615029d16de2f78f108a130094015814701ea0e94079849f1e3d053e0908f09031e3c3c012802b028e3c9c0a780f5074a03cc78f849b093a126478d8f231e3a14cca6199bd0ab5053e79381211e1206fc0c78f0f00d202540958509087e4d2c9518785253a053c2db8f1b32c6503478c840730f250822dbc1211e1206fc01980250056051c2838f231e421a142ad94110a5e14cc78f8f1d27ee586c8f445098cae04940918dd10b2a18f221fc1230242125c24a8f2324263c6a0c7d97d031d0dee2e285c90c790c262db8f24831f00c411a412b82560a4c01882350256063c793829f330d063e095829300626712095cf0f052a3c4414d8f1706120cf4019802b004a0074b71829d1e4e00c46e885ed031e3c8c27095c90a1204aa0c7cf0f052a3c4414e8f270bde3c7414d8f1706120cf4784832b004a3c2c7f68f1f01a6) (ReplayFast.packedGroup 6 0x3c4c0e3814d1e220a540958f1f074a08a47288065038a025c951870121021b3438b86cf0e8a079c0aa82a50c1e093c1b08f16838b3c5478993cb26ad063e0a68f1103ce0a541148e511e2a04ac78f83a51e26001c03280f10906129c2548f231e4e05543ba81c51e0d055604b86cd0e2e0c4a0a6c2291ca2053411f83ee829b04ac78f83a51e26001c03981c7028e3c540aa9323029a120c25384a109523c347918f1d1e4e078c04c957f053a49ac124821a82ab3c540958f1f074a3c4c0038073038e3c941148e5100ca051c7888097052a1a84380926b031e05540798483094e1b3479182498eea5584783415581420554426418f9e22025c1d282291ca2019415382a51e4e3c5c9ab948282ab16d42dd85fa829b0dec789412b9e26051c792800709360554787814d00e64c8c78881e7084a133c0958f2727ca071c15d976b04c2063c37f86fd1f15063e15d82291ca265c48408f0d05ca09e478a96150641055615185c32a8505367928007093610946e8815502563c9c0a3807326463c4414c93e508a6071c0f382bd054a092478b846908e23c7478c8491075a10f43b787710e021c5c3c79081049e0d843074007838e3c9478d843f000e04ac793814d031e132c2ac8453092a08a4728824908d211c478e8f19081a10f499283f48ab30ebc1d58f1d0a8a3c620c7c42b1e320eac1148e5108563c640208f21080e12541fa87670d6e49ea0aac4cb26c2133a0a6c5c11e4a001c21f8f1b045239440a68f1d0a8a3c642068f1b1e4a10fc003814d1e3a151478c83ab02563c9c24a81c70452394403283f5253a063c1608f171e160a8407e81548a8b10ac905414d9e36001c0958f27092a071c1d7814d07ea1d7c37e82c105760a841308f1103ce3e2a0a6c2292841001e21f8f1b038e051c78f80071e3a0534788809f26464c7c78785b700de3c1c1148e510ee640dc14d8544829b3c6c0e382291ca23c7c0038f1d26221d9493583a50b7e053478782952102156481b82e531fe3c1a0a6c247000e10fc79281471d1205342fd45bf800e3c7478d8f1f0b7e17069688f0e8b7f071c1148e5126221d7c37e81e7052a40dc99d8f2726ae3e2c1529304800f3c6c78f84870452394420883a5087e071c03280070b6e3c4416082a51e2e4d5ca4299908b6f051cacb9322800f10fc0a380a1263e3c3c78d81c7000e3c9c15380f300de3c1c2db8559890e08a472883a500ca3c541ca8f1726ae0b9ccc885098e024202003c4870452394420883a5038e01940078147053a142411f8f0d1e2a0e547858f1703720dec78893b933224a7438083f50fb2001c17299a300f91516cc68f168a1308a472883a532e51416c5687b9051d11ee1588f0a887f10fc33f81b0887f03c416082499ba24f9c78a41c79e4a071c99d8f2704923c3c2d58f1b0b52177420382491e1e3c940e3933b1e4e0a740a38073084a108478f8f19087e4c8c23d8f111e46025c282447b828e01cc99182291ca2010478f83a51e420924787848b08f602840798507054a52749dc807c88f73c7c3bb85811e1510fe25384a11e463c7404c8504838f092478785a91e4a08a472881c727aa0af479380f105260a9415085ab1e364fac78c80410bba3c941148e51080e109478f8f21074a122c9dc927a838f09247878f25045239440328147056a10fc78f83a508f6071c78d807308423c6402085091e22025c14a81e70a0a3c8c25380f3013a02847848f1d0a0e12141d68e811e0d14162108f191e42101c1148e5133421412284c073028e0ff499141c788f6101c1248f0f056a10fc78f83a504c23c941148e510b56121c75b8f27038e3c442f782711e3a3c3411f803f266e01fa0e3cf23074a08a47288065012e0a540f3998d1e2e071c388447b8b521774792443f8b523c940a3812b1e4e16ac78d849b0f7e10940178404849316a4151915304923c7c9f6923f303109262d48f2529ae3c440a3843f1e4e0a8caa182491e3608a472886c91d6e3c8a21fc2a327aa0b041a785ff3295092615182291ca207cc12443f9845a00fc939422984523c921f7cf131e1a0dee15099b486270af41308f8a84533c4c7859995062608a4793431386f63c7c785814725420fe478d954f1e3908a6a098f1902123c2ccca8509011608a40108313087e3c6a189c37b1e3e3c8420a848b074a3c2c1898f07036e0fbcaa783ab0b8211ec28a4509a8263c641bd8f1f1e1610a478d86972a9e3c8c97d8f1c88f73c74251854486f71c14789431386263c7c218810b25e50c4e785831303763c8c2838f1b2a9e65bc78e43139e16051c7898109332a0dec1fc83131e4e3c8c251998086f73c2c78e954f06f63c6a189cf131e1666540a383f91e4e0c4c21487c3077210fea1c90351e1d0c4e24485531e26504c78c8313095a3c2c78d840907560fcc3b187850ab21a5c302860b24c6162449f43f9894a0a9ccc9437b9e3a3c2c789810923d90c4e78585811e410c262438409270907ce18484a91e4a07cccbf430985fa051caa142fd85fa454a183d4091e450bf6785810d1e3e0ac678a82e505f60bd478394d51e2d0aa601f927a82ab3c440dc9990825704ac789414d856216f4aa1414987623d32095cf25093e374408682a7025605242658f15021a4fb49f38601057905262de8f0f0e0a3944203842b1e423c640208f151e16))) (q (ReplayFast.packedGroup 6 0x1f5c57447dd8146627480947d9807601140238eaa8faf53443e183c715b51f0e83594d08f2b1a4ca9f478f8a5a1e043c1875d0dee0fcc06880c703b91e16249857707e665142964777a3d21dcc21a477586ae0d846734773893211422abc48f0aee155a3b8c419245e4ad493a476f82da4e7493893908ec304543694745835a015c0d5473d9f3246c48d393b51e051c5e08f96128e23158c2c4870589361452378c5ff2c5d1bbeb838c868dc303c415382a1219d1b362fc828f094a55aa364c56130151b162fe95e08d6b00d412f82ad1dd51a6e104847b05c51a5e2ce81f28b97419c74a823f20e11716029808c8b83181481d91548b7f17fc12b834b051d16de3cd92472a6216822dacc11151e2c8c8aa8c128b4759244d0836d0242535c18a45598caa19c22a2c3e109f5142e1a981aa88f753c42d1446989be1004289443f8b2e10042e5440da462360a1f7c645182e2c0c32298f91b490eeeb9d8618874b0d341a043138aa2358a187c4bf09010c1e1a483a085fb61b432d830f0a220b3c16982f9839a496a173d7250be90ac634988d0855334bc20b8ef684ff180426542798b22545a139cead1d2d093ec6f92bf04961bbc0c64249822e4c0a114d6cf3215089e2ff82570bf1088617c83970705087ea9283d9043700dc2ce825d03e711249ee41f181720f8423f41c78c025f820e2c6390c620c320c7c643302d05564fb8ff906ba0d84504414f86a20e8a0a3c05b1f5904a630a84a50bf1034e04d834d01a5049607e949e8223041413a94b081a702e4c2940cf8886003e2fe9424800f11b4a694003819e0b940928f0f001e3c1c00180071e261ee478695b93359033e78981251e1e000c0078f07000e033c78b80d31e2256e478681e90251034e0678f17024a3c3c088800f1e0e08a47288f0b02ca001c07a81f1029e3c249438039007e3c341388210819f001c0868f1f024a3c3c088800f1e0e08a47288f0b02ca000c06980cf01ea0a7ca538f2700f61ab4ab795e4824b3c54001829b1e2e3c4c1ca82951e220aec13981b08223000c1148e5102223c3c14d8295047e3c4c78b8f111e1a3c541ca81c482233c2c00180d3000e035c1148e51028e044478b99b11e263c7c15881548223000c069818e80073c4c00181111e36001c06f80dd028e577c7938f250b7647aa088c00f1e0e08a4243849509263c7c79381111e45000e09280031e1e063ecbc800f1e0e001c07a80dd0452394411d8f131e4a04342e18f1f1e16527c78d414f9dfa50c2001c00f04523944a4e8002828b06dc95840039e26000c092800f1e0e001c07a82291ca23c2c0db86b51e2a0b941ca8145012e0254a194145801e3c1c0038f0b036e03d41148e5100ca4562001c125001e3c1c00380f504523944032823f1e263c3478a810d072a3c7c7858165036e05143cb86ad029e000c93c4145801e3c1c78581b7045239440b28097012a65d40a2414f800e03d411483bb1ca104960078f07000e03d406f82291ca2019478b81c31e26043478f8f0b02ca049478782e727e23c940a78f0c824b3c4c0928f1702ab08a472887b91e1a00fc003800f1e0e3c2c0b2810d1e3e070c07a8065315a3c44cc886b1299104960928f0f02aa001c78f810d1e2505561148007095a043c114847b1ca10496172800f1e0e3c5c0e1800701ea037c1148e5100ca04949f88f0d1e4a3c4c0868f1f029f05143cb92a3164e1ab43808003002261fc03e822f1e3210442d493eb1e350516003810d1e3e003c78380f50452394404b800b1e22051481792051e321accc3f41258452650a007c2291ca23c2c00781711e41003e0928f0f001e07cc0a780071e263c2c07a82291ca201940aa823f1e1a3c5417b8f1703720a6c3cb80971e2252b40e38387031d07ce00395ef1e25071e0928f0f045239440aa823f1e1a3c4c0e2c271057505560928f0f001e054c172814f250a001c7898f0b021a3c7c07a82291ca201940aa87ed24d21ac478885c51e2e06e414d94830f2e3c9c24286f0831f0494787800f05ca053c39e8f0b06560db478b81b910050496cbe800f9e26001c1148e51001e3c3c17e8657031d003e0038f131e16003c78d85071e4606ec0868f1f09123c842c082291ca2106c738814f01ea019409281c707fe2b64626893f0389071e5838c7707da071610f8796824b001c7898f0b021a3c7c0078f1b1e4216042838e711e46053c07a82291ca201942d4850b1e3a04941108227154d003e0a7875d000e3c4c785810d1e3e03d41148e51001e1044243940d27c63c9c78e85ef1e220a5436281bb04fe0c1a0c7c14f0eba001c789810d1e3e03741148e511ba20bf42d495650a063c6caf7930e829f3c8400382291ca23c4c0a78f0f05fa195c3568f0b021a3c7c07a80d901ae003c6e8841b02e20aa4c3f8f0d1e321ee40f4830328a5053e3c086ad000e3c4c785810d1e3e03d41148e5102aa08fc7928f0d1e2a3c8420d81710b0249d4c3f852d00723c64273902f1e224dd414a8f1b090e1b140a7935682ab001c7898f0b021a3c7c07a82291ca23c8420d81710101053624c8544825707a4a304007845239447898f25000e04ac78f814d1e1e0a8c2e181f2829b04ac78f8f13000e01cc0a3818f029a122c2428f271e3a0a9c05080f2829b063c789800700e6051c0a68f27054e4cec9bd80f2829b) (q (ReplayFast.packedGroup 6 0xaa46978413081e102c77642a985523ba420c84151de93ba68ce841b1dd10aa6154919e8b0f1a3c2c34f1d827e04dc7fa4f1b886210bcaee4f19855e08ea78bc4ad0c353c563e092569e2718144fb4f118e3e09ba787c29d045d3c3625a91829e17175ca874f098c065502783c3df09f53bf68aa966f071d1f8e9c1947f0fc53bde25688129d8b1814c4395a4928b1a4c1a8894505613b0e30099009d7f52943304eb7825a5d2a755c60523853a8e1ff865709aa143274ec60128813a5e2c885ae85530aa48d44e95ad1e4e22749c3e307d2016c23e4e89841e56f2740d095205a05947724e7d893e133a72ec6570a25395e0dd81b90fb53946b86844d01e637462b4980a98ef18fc32998f30c792a9e2fc85f3055a18524fbd5050c2d25b63028278927f144c08c979a91a74b1c923887f8e924b9243cc25d03f51f763a48171071d1f66b2f87988f870824b2f9156865b43bc19691048f8313544d384f700be0f9c01983b70762143428981d102ee056c75d940e8efb0db4167945e8eb7153c5ba473d8ada5a0238ac7070e9209041c4821d2b6d1c4e1b08b508db70b343e0466d89ba516a2f3cb85171229d4c7c8b208b73011c1e7875b014d14de10785b689ff083c3cd924708061682279c58f0c3a54042fa44d183e618dc470424d8a5248f2052d8f9156100a612686750c8219ec01488d30566074c49f80a506a206c408d809d095613442798efb278611fc23e92c12fa2043418b83a689e712ec7ad44d189e64ecc12686290c5e19d4320867b0c5a00a446982b303a624fc05283510362046c04e84ab09a20ffc77d92bb2786066496084ff072a61ec8e99431249e007c0a044ff874e4bf428944f3a7660934315862f0cea18fc33d802911a602941a881b10566074c49f809d0956134477d92bb098e4f0c0cc92c109e60e9c08783172a7113ce0e9839530f617848e9907530b1134631486750c8219ec316811b03a60acc255855d24b60cf49e1955b08a258847ad8513021a05dc1d3424d8052234c15981d3127e02941aa86030aa609341c281990676423434993b30f2a17f4a0c963b0b1a12b4b4484d10d19093615981d3127e02941a881b102360db47db802911a602742ae865b049a19b49d994192a760c0417f90e305de628c1ff981d0272017c028813f2a4a09cc52284c70e79093632d82b303a624fc052836d20724ecc2dd92230602144a116ccbd0a9a333210cccbb0a9a332a014c2b303a624fc01492bb03320e1432d95ae80534eccae280a50d260d4406c91d50bfe542415981d3127e029434991d506a206c411685ff0bce13cc2dc85a90ada01cc03780290032009c08d809d06aa180c2a983950b1a12b427f984f2b660cac126815d043214dcb7889a88a6f470c43f88b331fa2662126c0270032085412644ff83a60acc29b819924460bbc1c244f381b20d44255881b2b561a3c9d992530bfa132c2c6422da7660acc255807300e2195cc6840a58566074c49f937107020d340ca81b10cb6029400c806f00e656cc1168140849b09348e1896d104221fc2919126849b01c4037806d132621e4428881d040a25a42e5422d8566074c1c0834d127e066484681b109560294ae293b30b524dc432d806f00e656cc06c856d025a0cf419582e506aa180c0ae8edb0a26134c99d821923ce0a349e189f709020f0c116899310f2446c456422da38625b443f88b313325b0c2794219844a01cc038806f00da00a400c80270c0617f42f285ff07d60864116824d0fb213fc3ee95d32a8a470c43f44ff81f203dc749424d849a1f0a116c22d049a13fc840829503ce4ff227fcf430db63ca2126c0c501863a747b08f531efa3cb472a93e3047e665a116c7d9045a03e407b8e94814b02949d941e189021142052c8d326e2074c15983810cb60b3c0f0867b283218f427f82b303a624fc04e9371070206640ca833d069a06c484688d303c20b3c33d97630e2617f4c4f867701ea15b4195850109aa163499f810d098a5f4438a80370072017412685bd05ea09cc553861f1d8a395c0528ea8849b16a4172877c845b093411647c39e8a1b6c795477d98ee08b412687dd0f8606dc3be8ec31d7e059ca0a47c38b961f0c83c477d836e05943be90ec8fbb42dc75290b920ca42d40b89248849b029412686c11d7e430c89390671cf2492485f424d9d4642bc85890b320c6059492440a584c6079405292d5049908b63ee80a50d7a1ae4380870f045a1b04801824c845b401473e822d201931de63b86db1e5931de2e587c31e8d1b6e0db8c770db6052a63bc16502ce3972553ca2f0a9628aa38ac233292a5612389c67b0cee04e476d80371fea5f342c6823309fe13142f0985883c316a446980f50566074c49f8381033242342b693710956196c1a681b1067a065419582cf05ca02742ca940f0bf227dc22984470976120402f8fad03c208cc0fd8aa7292a4bf40ae817b1eb6043c7fe82bb09fe09841f4840718ee374412687130e2a1c0437c90811e862c9c7944dd19e8a3db47b88e531e56358e243949e98ef1f5405586b90d7e1c3c37c824d1d2639f4593c1b703b92a9e86a814093ef196cbec955b08a263a4b10493f835a235caec48d383a60acc25593c5291e027446b93cc91a305b49ce484d82da4e42401c16b2b851fb616490a08faf16f4b6247c38f86) (ReplayFast.packedGroup 6 0x14bc22846438a5e0632075c0eb044a1fac424864310a220462eb8832901f01cc03794990fa2154c78445cf80c60ca40c140eb901e018c0c1892501d201cc03885cf01d62044c68480f90921faebf788450b2203a406c82c100c61fac331807300de01b44078e7926661d24256879b289a10d2407c66300de01b473c838e8c87060c32e80630651189e0d594c70351018e031865b00c6198c038806f0c86491c3a486268c87190c459880f0306018c18d899f0cc601c403782c5062a0d54acf89a89167060c031831b0c8622b4037806d25c1190e40780630cc601bc03688b31152190c46087c9248e4b82460c37f134922ce33196530fa61d3c031807100de189e3138388907f2124039806f0a2a154cafc88548c4f0d543138314901f060c031880f0636198c41f89932cfa19144cc483f907e060c031880f0636198c45988ad04120e243a484038f36491c2019156916720fc407806331f21964039807100de1f448e288b2907f060c031831b10a2203c32c807300e221542ca91c4901f018c038806f06aa6444313c63b0c4d190e038806f058a1884c25406380c608944608663044a52642a995a112950d6e163912681cf0d4c05e86010521018e407807300de14542a987d10c86057433180eb01d2039c06c8019004e194cad582c10a2615b4929863b107e0e0c30a97811026193c10b8c77095a018c494885480c701cc038806f00da018c2e58223201e43e475890f5220643ec0db849501fa0d6c04c927c907f198cad089a4901f0c840c146438c8601bc036817f0276231ca4c855d0a922332321c83f0c865702313c07300de617a0c1c62711be060c4a1881d101e4fd4af683c312ae20620c1c8df0c4e198c497812d03050c2e0dd81dc830701c40378183103a52642a988212bd60d541ae830b0ff9250e037806d030924be31388df00de01b44978185103924bea4c855300e601bc3e884e700da06140398071004a00640a088211fb63f1c78488190b56550246fc06f00da09ca313c07100de237c69786272d0e5efa46fc92f11be198c80b82251af601cc03886030c0a58e44a1501791be58b2497c8df2c8d19be328866e91bf03a406c82c101ce01c40378383125e1f342eb80e901d6185406c82c1202e237c3029148a02f198c07480e707060364160835d227524be80b88e69253485430287e311bd249603980710ca24eb2331c663125d242e362863728b5198e485807300de52643e885532b5e4cdc331490b921601cc03794990fa2154c99b89290d1e4da47628924a66f3c24afc89249e1301cc0388f092c054cd631d92f3265709741a351ab80be5c5a478c25728ba0d1431c82cf03a64c5ca1d433f8c7a0cfcc624337866e3bfc47891aa830701b403781829df317cc2fc82ad31890cde19b991d1df14c9e320811d09ea3c8a992c51b164104968c5917d092645f484991872056049477146a9836219fc24045b18b621aa298fc15303014c460bd9310a63365346f153118cfa06c2867c4dd219d4c3e4d383e88ea7154469443d188c2011c20483ab06121d4c1e852dba5b6052a79cc09301323ce229ac53509465f62903d20720254c2632d85130fa218ec9824f6f812e024c04c8f6ea53f0eac94f5305ae3e5fea94fc06b092a4a7a981c4ef0f090f4e277804b07a54a3e02583ab251d4bee31e92f389ca138c01b52ed8c020c3a96dc49533854b569f680f124254b4684e8aa6a597089c252943aa57b016410b424b83ce0a5412552b78bfe167412a85f4a56b0d2c12b9344a35b027c8d652b181b603bc26752a186920d02946c51f0a362daa943d8cd157949ee53c854d14e949ceb358a9924e308141048b2ca4d304cc0d452638bb24622927d18d2fca444a925c59b089e17ea924ca790a9e29ca922cd970a3a36da91dc37d2dc622aa90dc0e5089a15042a193c50c6e17ea909c10d099d482e33b858c9edb025c0498f6ca007400c99293e2a4074b2c12251eda65652d28d4c2092d7e573a8d0c2090fd9467e224800ea33b16443e15159adca4fb2893c649254d43b6258861aa1c713544d398ed026a0ec427b50d5b00e328a85cd7f5006e1674a0750b5b1f22b12859c4a508a142c62b1858aa15f1594a974e6182ce3982850c5db31e142763099424a12b47a4bec8512a11b03dc92250798216660a83ac54913d141c6c108bd0a0d71534680506389ba144281ac54f161540be57c854d161540b61ab8330a0031814b764fb99f7205848005023825e3f7a649cfd92112057c811429785360a5c87746438c8656d2622cc45192504f61b09234826b04d409e80369e4306d479045a385a6168a401c1b510051dc60208770a027059ccac500d836e4c22805c6412c7540161a8958ea0071234aeb4ff9821a39f22acc31b0ab11836243860c887f195c21f4fed821259a27bec10d27ad16662cc98c69ee303dcc5c4f618cae628a425c4991095008e01780229eb71a3cac34f4d812662da7a3c4d531c5067e0e4819e9cb3102472c4f4382264cd2796c4a330613ca61a698528d17492c3454e9f8cf2610a0b1c1631d3d008e00d80229e4f0b44b5c40af815e5562254c5f30bf212a48d04f2586925ba2142c41f05093c8e02e923a9e4303e40ee4f1f8b1a19dc23c4ef580b60ecc23683e69ddb1264905439387264f3a774c16725b534be319909c8553)))) (q (q (ReplayFast.packedGroup 6 0x30b45e08ca30c9a0b1cb6592a7168615440968985192d34b62ae8fb298971f9434494b50aa2180c6a6919f1a51203e95f81890a9a61046a1465f9896203c32f836125e634d232fc6490cbe1f2439a833125f634d469689918a62264297dc2cd0c92197c3e48735065e091c97994eb0c0620242a498971a721654a4552f38a9234f24a2d37b128a3eca970c2112bd54b660d5819f03014a4e330837f0c923152625cc490a92312a93fc6110c2603ca3bad0d5187643543ba8c88a4ef1844ab684a12849435686a8357300e3152773d0311dce059484d5269851a47f495e51b7a36e455291dc64123a9486eae78adea39f17f4c7351ad89aa31da836c4db09f13fde25698fa9d2306444a5496992d23a4483681691fed449e100820517d93a464b48e909fb73f6c54450fbad425382871c44929c142e678b95dc8d833e3c01d80f70d81405e9148ffd825a26127fac54f1a493fae10787ec9fc7190427c84f7027e5f4c1f34fdb841e29c27e4d4cb102d3f065f598fd16d53eb6b778bea9f472fac2a78be4902f0d4c40b4849993e35246708849189d3cbe5f8966717dd3ca65f2854b17d1189ec24943d027613f42c6858b00b611cc81c86269e4b1784725401980324cd2791c019264d3c7600c91ac9e1300649844f0180324bea75cc01925e53a4e00c93049d1700648714e7b803242e2733c0191e4504d600c81349ccb00647924e518032486a697c019247512a600c84a89a43006478e4d1f803239424a2c01912891c5e00c8716993700647fa4c7780325dd2069c01901a526a600c9292828f00640a349a58032514a091c0190245267e00c91ce93330064c8d4441803211024c9c0192f99263e00c993a92f30064c48495780325be24a5c01930f5250e00c8f28927b0064c28493980323eb2497c019279124a600c97dc8977006425d492580325fd247fc0192a9523c600c974291cf0064b0d48e380325b8a46fc0192d99236e00c9634919b00647fe48c780324c8a460c019291d22b600c927e915300649e2489d80324f1a441c01926b103ce00c80f2897b006425e4037803200da26dc01909b52156037943a90a3153466f484986ae2116324967c907f08242c882c72cca572a41cc0b330c902960528bc090571654c3b482586a26252410c2470be920762a48ad690331c7c3cf82670b42091c2c785f4902f180405e828e9023152469b480f9932152464d4809901234842a48d1e9013152c2a88d2c8fff0d2c47840eb87b20f8407547fd84ae5a9411347f780320d340cc94e1089e5ba23f8c0570a89087e00c821f07c2549238ac4d70e291e9e1a6889d2f291c5600c834d03325e5422787452dd11a9eb7292f48d0f3a4c90c45cb8b960cf4470466389564b622e5c5fd089207cc2fb859527650bbe1a6819906890b7e3da8618857334ccbbf8d48844b0064979988d006d086e93b964b0bd6490a0c7c34d28d103ae00c83e711c2067410d40738c7a01be00c936480db0e3cb91861880c717f48eb945a804f0654934402585ea62b200cc18f00c6009c039806f25de21d432983192932144c112855309a6006440888251056212442a88452b4a16443d387e08033063c01394990aba089473d80eb05de0ae416f801900c6009c95c80251cf605040c792ef0632562c037806d24a620e4454898f025e08247328fa302d23f02177c2b9004e063ca4c855300c64bbc18c82231d8a239a15cc2df0032018c01392b9004a39ec0a0806f00da0ae47338e8a85bf009c0c794990aa6018c95c88091042494c7628818804f0b7c0138855101e20fa170c5532b590b7e0138850842b04bc75c42118aa63eca075c0eb127103a6192839e81b3088c35340718bfe17d2013c18f00c61a4c2b680e901b201c4037806d0032009c16f82e105de0c5c33182bd042208543f887f70402053c8038ea70b960d541b68f2f255e1ffa10ac663004e006410880e901b20af410a466385c2018c177831700e601c4037806d2b1617fc906862f0c5218ac7f1831506aa0e542e598f10bb6198c40e91c51041198e037806d12f10bbe17080630d260bbc3318667869e510a331c0e901b201c40368019004e0af4108958c85df01c4037862f0c520c42170c2df00de01b4170894304e61ff2170c2df11b6238c19288832a8e082417042df85be154c7d9806285bf018c349835105be1f243ef98dd00c626a432692352b4a1a1c1aa8361133e180c1d188ff11723faa16fc2e505de0c94aa3812d248e198c45682c705be08244c9466380c61a4c2c686490b9f12b44c542ef92860bbc46f94991042154cafc880f10310bbe4a188df10390ae60388e671f9103ae2a4893c80c7562cacb806301d60856038806f00da060e73c85ca80c703ac07480d900e201b400c802705720b0403198f10bfe0852031c5cf00c6202433185d71032060c1aa959f1041060e15c85ff03050ae603188090b9e0bbc1aa88c10307173c03188170306202407580e901b201cc038806f00da006401387f10572085410298f12156199c2eb98812b310bbe2e78063102e060c40480eb0cc603a406c807100de01b400c8027118e1fc415c8215040a63c485590bd0cce175c40c95990f320bbc3cd8714918f173c0318809118318fc039806f06a6526473d86530a2656ac34791e7239a5eb2459c34d1e0120ce24383f28fd7) (q (ReplayFast.packedGroup 6 0x508660d854d18110b0e13d82c2a83313742ae9654a8271a4ca834a019522146c54649fd9402146c29489fca823072c98b533b87b612026bec195006d066e0cd8d7d0a8218ecc174d7d8336150a686d6751aae152c6be4c659a1a153467d4a019402148c63245af8b5e4cec6b4540d9b2a148c53254039b2a146c6da53fdacc6302252bd96114ad4fee91893eaa7f32dfc2a78b9ca7d7195c1ff84d5127e269a9f2d7132e214f66630855118d54f5e6ba85511b21316e9eb8c5b0aa231929ebc54f0a9a315a835d06b1a254f560a886caa79f00cc9e5c4df2f354f2663d851b18d5006632e8018a78f1804c7353c58fce3fa28d6c6412359228e45187dea787331c2a78caaa7730d74570520b8cfe482c9b681b0a76b062405188d6a76715445f24c6398c6152c62b49058c920b1c097852329f515be2b78904a75b14ac28f8a46a7372f6c2a78bd48e7b1cf4baa538980b24e1602e81b0a6f3153456c51d58d2647529a0c4b324f935ae9a08d6b0aa2361a08fc11f2fa12c1e151940295eb2c1c2a68af4a6eb037407884cca6cb0e449cd50af89aa42ba9b0cbc906b22f6a173d4d705cd08de11b81c4a6b3072c9bc53578a8e15346bf53418a9a153c6ac4135a8da04d4a284a5794ae146c523533f87ae24a299dc5511b094cde3a280bf11ad374626e8dd0a4b3496411b41f983f217da99ac181030a0144b135327899204341cf53238302061409c808aa61b15242a88ae4a61315342a88ae6a60b5aa454752fb8c82135c31e52f398024b262a78c1ea54f0f5c4c952938c82136c4c9521b86ee0de407950e386a60a3a7e0c6371a4213e265fc5490a9a32fa7d6c55115d93cbe291851f13c90f9e7a383e727e91e9e26b87a69d2b12f42c64d2782ae3c2264cc55d2cb931de1ea8478860f0db4183413587ae04d2625c317128920262af844d0a791ebe09b80368f4f190474a45af8a9e15346ab437586ea03ca1b2c3ff31d90b861a59884849f137c63b4019849e0d943d78019014a0b842d796cb06ce3e8c8718fac8b5f0d9c7e0854f0a8e2d948718b6885c320242d7844912a60b843d345af8b5e348a404cb432d9620225a1cbe70a922fa2404cb670a922da22d7d78910110d9e34986450b9e16321b2c0a50032093c3d792930f9e1a946258367168617642d784c706ca348a2d7c257102e07f4add8f2e86cf4dec1a485ff04ae1e54bd8862f0c560d04965892e86cb4a4c2ff82572f6248c404783251dc644c48c3809706ca35042588d2686cb03fc3e391c10f9e1e8c3e4879b2b4a18142c887992be252d424485af009a0d9c1b2930c992f0c948c44b43ac0217fc12b88b92f622d0a3d7cc4f049e029400c92930f92491c5f687af2e5a2db23d7d293128217fc12b97b10f5e351c45c8b438c22184c49780f303224aa23d7c7c723821f3c35295a52da6154c256924328ca1ebc69b424f9686352a00ccc99049e325c0528019108a33745e996cb16aa095c2a595bb19b207f440b50638fa63f8e3a7978c803306641a6837f00322f4cb658b551fc60d5412b83449fc70dfc3e391c1238652d430188b919c500663e391c10332008c1a693830aa651643a280189f93057cb6f4c99992e093c670884586ba2112127cc97014a352c94987c9248e32645f998fd24522dcc09689851a56152c1274c99a5261f249238d3517e663f491485510a922dcc0968d2b27b234f2625cc4b0c31325e6278c55014a325c59896cb175d325e62a86451d7e312e301860511723142624c55d20c530b6964937c90930c944a246ab889e17ca287c5150a1e100447e421586a650020ffc523042902960ff80a51a92314c6a886ab17e232844248d3b052a1c8c90d429586c2470495692350aa60a54198484999420d8432685471a86269c9fa812d1f660f0ca3885532f051aae0ff9231014a0df46508c531aa20d84191916f0bb207fc26a8657014a2fc46a489490c82269c7a393f5025a04dc7f188cd0786446c16c81ed1f922dc214ac189204d093ea368d3c814b07fc14a80a50d5621245a18361059a192494994eb2bd61f243e3860b0aa61cd439698df257e0bac17481890382045c0f3824e96872fccc7c8ae090934bcc62a46ab86a2352c6278bed06c21aac75b877e901f04b40d5432f8a8e34fa052c0a5193d0a560ff877510924a4c3e487c70e6a1cb44078b430c920b34198832f05d60ba40c48295037a045c0f38c2d2bd6154c127d0272bd60cc42988be92d96093a616c64917e64a9cc7e812d0a162dca5a1d2930f921cd462a8baf2d961dfc9628b31025a0624285480f8eea30b44228c888f5f155469f46dbb15a5e7a32fc693029d134e301990e83ff07fc6508c531aa20d843268d3309a634ec625873b101d134e2a48d3283ff2d0c2698d351a6231245f3836106fe1aacadd96cb0efe53acaf587c9038214c40ff81150c161cd412744d39686326497d865f192e0b3426986450aa213b4953942928ce2f92269c3610c8a48f42a887db0f921f1c2a987350e5a4afcc6f8189048e14fc26986db0b224c14c8395d10f5e5c0a982c4d117c9197e5a18c9725f60b34322865f0a9213b49538be8a5f732645a18c9725e72ebcc838a9e99332d0c64b8c4f17da0d843bf86ab109204b40c483510355325e6a58c5517e6192416692a731fa04b42a88b73130a34aa5a1cc9f1932) (ReplayFast.packedGroup 6 0x1f24b6585b709de2e1a992c5b1040a0824992528d8cba50a4b65928c8b9f173cb779430ade32a04587965115315bbe2e796e98b5e63e49f245cfadea173cbc356e79c1a385c11f8dceadc70acc1d156dfa9c6135c4c956cd84660c52b63c13f036105f618b817ca66f0d4499b56c580f2090a3bec3170ef9145e12780370c76100428b4231846256aa0bec15302f95b0e91896f313d95afe349835128095ae6578854915f52dde2a38b76ad5737448028353283e347c4a5825105111d6e3ad85510a9a2de2b52c65d28a55a3e34a9900ad1704241484f119e221ca2a7cc64929f25b42846cbf90a4a2f923d8c7b121195a0e0e680f2ad03080445e4a5d8a362972a46c0b1016e49fc3554d35a91a34d42918a38aceb6154866566b9b2a364457c915517151b3612a86ccacd3239c24056658bfe4692a7ac0d701c60b04a7a5049acca18f2767cecf209158e6b1c9538accb07ec26d56638b2a643ab2fc44301e52e0e133976707110996bb382648eb71d6c5c142c3a636531202cc05905853ffe2948ffeac7758ecba9565d8a46284ab25c6370be5591e98d9992ac77151c2a78ae4ac73644c9415635897611f2b14c4c11dbd0f1eb1481ac85730f1c15c5589ab1236f2b18c3df286d58be2fa85f70b361142b16d45d034216faa26c58f28991ad603786b5006d1aaeacb809f00de1aac01b55e9a9c657a2189d68b0a920c4ab13c4ab154d46ee81695ef2375134612384d0923f0b341ab891eac3715346635357992215346464d9b8aa232d26c3d357199b366c2a48d8698873334c9f8c42ac271654b8055f5822e529aaf9c44930d2347aaf7c2472bdb062426855e980de4beaaaad55508922a9a7fdc3c32be13a662a98e838c06242a0b4c16902e2059c74141699d3205a47fd45cd8b2a522c8e985ccabcf0d041c1834103960d1aaf2c5fd01b602cc90f847d0892448a9c3d0eb03553ebe47e93870be539d693f85f282c33ebc0b08e74a32f02dc0d85195885616322f1c59d0bc53ee67dc858a991746541b0835d1915465661783591879463e8cb91952322103c8c75195881610548ca45e380de178c04f9596a05746248498167205508962ae8224abc30f542fe8447097e11e2aefc19909c6113c2a155d981e258c2689c59b0d6b1ad4ae54ccd999a344c1ab8c7aabaf037406f86148bc701bc2f685e301c647faa9ed923324254f28dac25b2b950f1e8da83c71b1d574ec9b9573af9e0d641ae8c3084bf17f49ee825f0be50f1e1e383cb1ae546d61e483cb1ab539be8da8e6e880b17f424041f9880a55cc47e80f103f1574687593810685573e0b890929e27192c78951ff8b36565c8ff8614ab97111c9ee4a5d8a462972ae4c5eb068d571ec3381ac8ee71dcc8f48432a48b4914533541f889a507aae2d6f50cc1570e2fe95aaab6f1784adb55c1a7ea0ec41f351a5a7824692adfc5fd122201baadcd31b242556de5229188ab6b11cc9589832ab5f16342c5810d1f7312742654faf9f7205ac0b28fae8c3f187cc3851a58b2a093eae3824f006d3bfeab48aa69de316548054e8d9d1a3bc420c84151dfd3bc6778841b23490cde23c88fd066d46c600c8adea34f0604abb4e8da34e46c420b8f029cdf34a42588d4282c30584746420b847e082a71ece3d1cdd56b6ad68eb28cdf1a44337517ba30e45d42308f8e9cdf45ec7378ee0ab5b4424208910cab5704a42fa425f855a097aaccd59723d604a42cd91feab2f17d42fb80a100dd43fe87f95bf218d3b7e02f83e89b9742b47b1826321dd187e30f8dca9dbb579c7714e3d9c7a3b7c2078edc9c7b104c71e558f8216023a955c0f12555562e3838244a80b0e9c1d08973054a5012ac3c8752b0b13544d3865327ea108449f55758cb6054c624556f8a562982a9bc13b2a6d33e6a1f8c9b132533b67e096a298c733b41e68cf898b33164631556d86c252d2896c09f013644b2ab2c09f01360a3aab0d2d31d6555660fe88bcaaaf00ec15f554faa9e15342a88cecaa9f608c67c4d859b0a5d04bac554b9642153459255478a9e3292aa2cbc50a9a2f22aa1c679069a189aa9bc353036202dc4c2943d2a6e13f2a98d36b086954be4f5854b13cd545e4f4851b13d9543e12398deaa130824b275505952215345464ac9959215345625501895e3e8aa7dcc0d0aa23002a6ad5772a7206c2a69d83b151929be537991f040a2c6a478c8f12395534625a8b78a6c34d8460f4fb5b1fa2cd2756cead1f6953260808fc8a98f0d3cbde400d819600326e9c4071ba54ef608093bc9ac703f46b1411f89ea047a09ad4e302691ff61a587fca98715942c44f39812a3ce2a5fc4d92ee11b3636685f4877b00cc1de4f158ca63c527f7c2b31fdd267e04d899ea94f0704c4c4d1f89ba347a2abc1bb0aad1d860b78760801b032400643f9847e0fe210fd4e3043d082e14e820aa77b121c9de40178132005a369c16f0da54a3694697f692af5b9c4ab528daff24a342928b82a93f1004be3549d9ac25aaaa4cc05f07d5523e1ae916ea91b147c2958a4aa90b36442a68db0a8ff319c2a68c74a46f48dc5cb53cb806610049e5546998ba153c63a4cb39966151c65a545fadee5a0a6c2d7411b095166c2d811b11ad514e4a29231064950e609d850a8b2f153458243fb8b2e0fec1ea84e331b150cec238a90a8634c24578854f15c5))) (q (ReplayFast.packedGroup 6 0x7f4add51b585aa21e28cbc2cf1e5d42869fa944d281d04d632084d71e4e04d2846c2472f1540d6b49877e9e5f5904c444ea386aa59f274bc60332153a462ca89929ca3091cbeb4d698bfe51022d6d6d3081216b26b0d2592fbd3216c7e8b9c962f3cbcbd148798b3a21e2573c59b23692ace2cd95ca933f1364bbb45cb8b96254a48bc0df1ca1173e082899e8b6f06c408d8fb68897176c225925d228d112e2ed932485ff082445e4235846a0bfc2e796910b6e112a2e7c2ff0d26173c576854b30862c0a2e7c23531f21a4c17f8d750a96610c6d245b7b1f240d2225d8f915d90bfe48b836706fe1f3c35287c9046a173c1a785ff05fe6404b5e8ae70896153c2db99072d5658ea2dbc5ff32025af43cd8ab30412599c2d385b7162e32b2225c235122e2b9c2e785ff05fe6404b5e836706fe1f3c35287c9069e112c64299070a965aac57d4c858bfe6404b5e879b157208242d385b72b462c5e1e1812d045213ec12a919709b52b9e2e785ff05fe6404b5e836715ce35a4b558d6095cf153c2e785ff05fe6404b5e83670a965aac6cc42ff922e0d9c11a8ae7162e0bfc2a6844a962f153c2a898f915e12b9e1b385ae922f173c449c5ff1b9216fc802809b016e2e5c49792cb0c7201bc0ca945c8d57152c577444b9952641c5734307844e4b2c22842ff994a641c57142f18c9231aa11ac23518020bc496442fd879a3032178c693046a30042e785ff247615446064237862e0c1a11acb170b9e0dfc3e786a50c8a17fc11a889327ca190417883931d7e2e5c3018605178608dc5fe82fd04510bc62e78b17046a4f945fc8893151617fc802837f0f8e47041a7865d1b920a241488bc304a2095405b84db05fa423417886030bde49fcc7297cb17ed0bc632084db0b2a4a4ca1f80330cb2509435591e90896175407982f1311d0bf6545865d176262b448b94eb17fa180cb3142358b9e17fc58b837f0f9e1a949f2864132025af417f82b527ce0e4c5cb82352d9e08de32085ff07262e5c9f382b5069e4adc17e82750bea642c11b42fd835a06c408d813f0d56067c17e423586fe1f3c3528645190a43b44c586030c0a2a445e48bb72a024adc60d8361046a165432b91c522de10a4b3a4b9784ae1ff495482e1094a3a4217fc5ff32025af41bf87cf0d4a0d3c32e8dc905120a4412a80b71d2e0bfc301950b2dda55045f58a910aa63a8c84642ff8a9e136c320865d152242342d485950cb22e5c31e82f105fe0e7a846c5db211a451c18b936aa11b535c8504e97b15a321430186050a9e2e5a642c37f0f9e1a94b7691c317920d845db4b978cba598c60d4b178b9e2c5c5408c84962f173c9bd8645069e17fcbd9862b162e3afc4c586030c0a12b42fa8b9717f932169bd8645069e17fcbd9862b0aa22c5c75f898b0c06181425685f518122e5ea32827531ea06b40e6894a962f197c1aa92e093f317fc12b943b13f249fcad54aad8c060b82540c6412f6529e62ff96aa8b9f2ab42e78a7931fa63e45404a798b9e300496485cf155a29e458b879b0f6a3c5cbc34b17953249c4b9785a694f353ecc7e96ee8b9f2ab42e78645162e2e5cb658a7914e6641c9aa8b450b1e5a8a53cc3672d9632142a78a78990b0dfc3e482090fce16da5cbcb17155a2e5c1b3943306fe1f243cd94ec972f2c7c1b3854f16492c5e2e78aad162e5b2cb7b96cb24912c5e9f28e9705ca2c5ca694b7b97fa0f346044b1786fe1f243cd820522aa54342b687cf0e161c6ca348bf509d65b54133909f25ce091430491fb26ee4202556caad2d222ab45d18c25161e5e1c256898b0c3618843da92472dad2ab62e7837f0f92491c38d8aad06ce2c5c5bd82012e2a4f0cbad89a096f72fec2a78c18955b2dec1b38b968b9f2ab4afa85cf190a2d322e7caad2bea173c9fc908d29f263f43e78c010d4a43b2846d8fd183d173e2e78aad2cd657d4b4096cb2de22fe49fd908d2dd6427ab78d5f506fe1f243cd96cb2efa153c9fd8beaad032ab4afa968131f22c7ab40caad2bea153c2d895bb164957d658b968106fe1f2492395f52df22deaafac37f0f92491c2a785b11832593c63a4b978a9e2e5a24bc4972be959aeb3594d316995bbe5bf8551171559aeb748aadacd65bbc91894d315f22a045878aed155a2a641e696f12d4b53c4ad854d3ad4a5bdcb6594d2adef29cc2a88a74ad4b2ba42a88af2acd75a941b3968124e25bdcb35950d2de60f34c7e8c00adef2d045bf8b8b0c920f34a555681984a3204b408ba2ade763f4606566b8f3e1f3ca7cc66131fa51aaa76d72f2a1951a6102871b08cb11941375249b1f23a5e5908551163d36d62a88b7a8b9f59ac2e78b4d162e321692496cb28652d365408b0f31fa2a6258bcb0514cb153c57445cfacd65bcc2e796f529da49c4b338db5190a30a45d38a650a5253e22e7d6f32cd6173cb7a837f0f9e1e8c32e8325169a3a5c58b82052ded3a5e32e82092ded2c5e5948b17173f181474b4b4d86fe1f249239701169a5b44a344b4d86fe1f1c3968b9716762e7c1638b4d04460ba41aa89a7027e1fdc5c785552bf15c0660c89ef2e3a2feaa76cc25190253b45d156f997f65b4462e56f78bb6435ab79d2310b9d5bbe32e8848acd75a942e753259e3248425a6cb3b122e2d32500d6ef0b624c9428d8a012cd65b2c53a56ef8b4e1e649fe940306fe) (q (ReplayFast.packedGroup 6 0x558c31383252d7d03ae1a881ef004e27e49bd865d24624efc26a85fd0032058407581cb07b2238c97e8ef109820dbc1b881f91f5e2d4c28a41f98c6201bc415984c839717f49df923109fa07ec09b806f24ba072c77888e3088e527a0e5c3372bae39f20b0c1ef004e19041a881cb0f921e6c9df80190bfa1354918937b0cba2d341e1859f0b1e16440b086571de23be4ac1844908da25cc46b81cd21d614420b0cd1306a217f49df923103f217645cb8b4f036206acabb90eb02c229642a38a50969f0d444fc8137169d2e5e2fe9554969f0d44ada85830112036c92d9254866f176419b41fb83f602225a6d3f5004d27e609f975092e717f41a8925b035a495477a8e749057190409b813f00de570c12e833909b601ca260d381270d072e1bf86650cc206163248c7a804f07bc0138601017a235c0e5862b030a4b041c9951e86cf3ffc73341cb83de009c05e88d7013a0d440c281cb2582547c05a8817056a25cc9c4821703da27e20c2c1ef004e02f446b809d030a2e5c95a418583de009c05e865d06ce261446b811b013a04b4260882b169a0e7c15b82b51a3e067c92d81852646073428a842323b657725a6c985017a235c08d809d0c024d8c4ab82b7056a4f9c68f862d0c524d4c92d482b93fa0d6c60244c1817a261413083870982057441585e11e36101c5a68ee10faa3e325a6c15d0c0202f4130895727ce37343ea8dd892af547c0738255285920ae8c4815d02f6429c8cd8f991e0606e4aab44c1930a02f446b811b04c20d44c2b90eb31520c9440b98ad1d5a423a225cc850a9a0aceb798b8a83f7042c92640278566084c0f785fd06ce197401386370c5616548e3944f26ca176c1aa836f0896435c5a685b12bd61554982402783de17f40138085a78250d2013c35103de0d9c15982130bfa2d3c220882b1f864a3450088ad01ba02cc26080850362009cb34847d021e49741ea85ef2aba238c4ab81fb072a0e4c3eb8e3694035bd4a548a0090570d4422080ed01de0dc40c8882b1d425ccc732863b1dd618542008e5c9f870d440f78b4f08820acc7e188ad0166009c92e860328d54976775925929153f0e0f782b3169e0d442208fc30bfa037405995d72b56009c775925984ba00da7e1c65d0bb607bc1598dfb22c24c6c8f54b4f856619741b381ef0bfa0d4419294692b6e20ac8c485db115a02cc92a80af036206540a048ada4fe37ea415d30b06e20e7a159d37b06ce07bc2fe8351056648742ce859524ba110435a81330356065c7e1444182725d42159d37b03de344c1b3844124b250148e292ab05665102220cb4f08824dec0f78d1306ce17f494683ff0cae20ac30188ad02a2374428a85532a823efa456c6110c260d4493f88ad0166471492d8133036150165a7937b03de344c10985fd06ce0d4492c84490d8a07cc84e86030c2262b48e282bd24fe5104bf385532a822d341cf938d21fd471622485fd0166616ca92962908f92d3e1b396f50cc21f2439a81ef0bfa496422486c503e62a9c2558247093e150490c818907864714c7e942f169d11069bd836703de0d4432e832528b24964a02839f03e64c2c0888440a38f0d4431c98350b3a166c0698943238e5292a69c47f08f210c4abb54a58b3a166c31c85fd2542034c2f8847ea8d7529433254698cba626cc7e8c05aa2e148c2948c049bf717f4a4585f304b6597a5a9c5fd0ad64aec6fd466388921b144a981990336198a5a7cb5327322d3aa2cc1ef0bfa0d9ca2c925d243951661599259089207cc9608540a88317f422486c5288249fc553525d86ce16540f78fc30c6e112447097cb032e110405c806ea4b34964aa28fbf24ba517aa20c449032615027e1cfc324b363f439e51c592ba50827e1cfbf1f864964a2f42598bfa212c9ee825f0be6096424f927f0c291106b0f88d702365f44a92925a86cf07bc8e28366855702f446b81cd0c024dec22085392a3e197c1559634a38b02f43008693243a235ca2c937b264a3ecc0e682b324b6110432f436783de4714bc384bf0032147ca2098fd06ce2e2aa20c367181947160f7865d0d260d449b994131e490ace0e9838505560acca4541ef83de471411a41ef846a07f4a3586610f921e6c2d383c327ea07baa1fc5ff036209dc2fc85f5094a5f627ffc0352b4d2deebd8892e83df4f9411a91c5046a0d449c4821703d607bc01a937b03fa47cca3586612cce1f243cd85ff2f662a0495b85a70bf25ec43168b7b094a49fc3648450996b3ffcb2e8cb4a8674b1c75b92c4a73319143028ebe828f4e64c308146a7f307f41aa93c989e61682642cc85183d4d5626a93f531c60f5c97ed35512854a3632e928d2e090a0e14198569de74bf477981aaa78751b40cc95df29c204fc47195c8a3e7084c11a4c7b98f64f2429293bf18a903ae26b94e30c820d242fe93bf28b623848f280eb033a47cc083821e9d33498474c87da8b9f0d2c12b8dc90b7e2acc04d80bb11c6255caec85cea6ef583c74c9382a6ab09744ab4b418c8a19245a0946a81d7135c0759218a64b1804a7e920d0c5e18ac9924b41b1fa2d023fec6031171172e22482270ffa18dc2e5532584ae622496580b5125d4b869b9862d259318ac938529389ae49c6362945b0c065f6a92ec37f0f921cd4a7598df0c06091ca4552599812625c5e2524984ae22e430995e6a38b) (ReplayFast.packedGroup 6 0x2bc626a84f70786269c6d78b09025a307410490e493fb0ffc32b893e8a3734b46028d2d15e227f40f7851b14ae641cc9c8cb495e334b4731451b8a3614a42918af09cc70b940138a568a3726e428d89bc85cf09c41094231a9ae08c41734e61890a11548fd433b867651ba0b1ce731f4239840b1816d1ced39867d08e611cc505a60b48ee695a309441474a9b95362b4298ac0f1262947b683c881294532b0456e91ed15c101b6302806c944b023c085858c9397272c4f18a252d9628a2a48c0f729221bfaa54c4af29a1529624f8614a93f645c4ed546b8f7e17529a6c4ab269951a61ff81531cb95166a6b98150681513674594cea42b154c90a54498aa2364a3a9c7531a65228e4518688a87f5b4c2b895a48d6b1ad473d5435825a587a254c4a1095150b66a585551a6d50a6b729598a80b176c86453fd8576178486453b59612153457b5387ae625aea9b1d2d90a924d8a9b8c209040a2c729b1c20932794d4eb5c85472edd4cfe40b80e707860a849f695dca60b12b4b9c52eda0d62b242e08d0f99fa15346874a7d94fa2ca2970c603233d4a362d8854d25c2081494652e1a4f60824aa54e8b89aa3c9c74552d9a60a5aa41028b22a55718ec168909ca51b083c54652238b2a49fc079987d0ba9348669089ad0412271a904c7290e461c7c956826f276a4b128d1ca4505720f8c73784c72345476e33b867f074d46ae2609448a2e304dc039509d9e0e21e2847c13f235613ea80bc44308f13c1e09f8f069f8715246d34f8d9b6e15346cb4f6187ba02e4a9246279a260d4405c86272a493c6e6d9854f1aed3c0e09f963087831654200844707812e5e2fe8b9711c2065c2f143c187b20f02756c3cb17e93a6e4cf983712513a6660e854d1815344667f854d1a2139f625797389ceb0b3cc444e658bfa516c22484c09bb3227c2a3889a9a43083cb9f4cf7a5a212ea63dc65d28521b2c9fe4b9d973a15345c545378f3614dcb4b95b098ef04dc73d436fadfa0dba5a9d74d183d2d3e93f948a846719644d383ff027e34842e8823310f12d36969808b00aa12025a0c10b09012c5e2ff813b06a65b04c1e943d07be18dc26d943f0d99296605b96c6817702ec1ee92ec94475ba4a184979885611fa13bcab307b2111c13b847e92af0db48b84879a67e25e241cc34d0bfa5ac435a92fc905717f42238c768d6b17f41ec844708f1198e03786c48c4f0fa476f97508b331f7c159d2470e6a50ca0f6c3e930dd061601385fd030a0acc1a980bd29ea0cdc0f68985035a4e2408d806f22b2255a0f6c337038e11242fe830f017a0d4c2c49119042e06b495b81ed039a496c9b8988885670614013865d05760acc2cc84bf0bc248c419391468b330acc0c2858d0cf2189a159c0270576061432e8599064e0acc25f85e1228d0c3e05c956685670614187858d0cf219d42c485fd0b32288c34595e1056615942ca83ff0cae280452c846d2a61166601381850b3212fc32e85e105760c848a34599830a19742c485991a263bac55995e115ce12ac30a98ad0bc23d822ccc027030a1624a7e858d0cf2110441585fd0cba0c84109866325b204cc35a8839004e197419085890576530c2b1914701e616642ed466381d64bf4471982f006e0e0c15788788c4f009c0c28b410cc21f243cd93f50bfa5ac44cf8589121224a441580310ac61594313846d035a496c33188e31de1288ebd098fd162d1a2e05c95508567061418785650ac6009ca3394fd0cc6009c5a086610f8e47042a982b30a92148c5118a5513fe4e5c52842b3804e2d0433087c72382197415995d30d15189e2fe8479289a2802187c185004e17f432e8b4d06a602f419b8627064e2d3c18783db30ad189e0138b4d0cba0574190862723112d3e32e9798969b009c15d865d0642451252ed27f019d198e4718663032a22aa52cc30f03620f74c524a018bfa11f42f993dd01663c724eac195068d1a1e22485fd0d0d25ceaef8d12905717f4224855f0ac211f405980f325a218dc037819711c1198e037925d27264bf2260d6270be507e62238036830b009c2fe865d030a0c8c0fc84c12d1e56da260c337017a4efc225c35330ad0cde05e83530bfa205c0738985035a094412a93ed02360b0423e955d090107e6013865d030a0c8c0fc8337277e5e6219bc1f9030a4efc4d3801927ea04b4295852507865b0c88d89d483f307e40c29469066d061691884c1017a0d4c013865d0cc606142249525038e1a548ec92e1328e10acb8241858cc6061422584c08cc7130432e8027064205743138e370d2a4762313c0bd04c2114c2f084071e363e344618ee08983130491885fd03f24a34bf98a01089242746e888e72be51306918833703f10616322818488971984a2f92410f92491c80b436fac3a33da19bc02703f6112c74c95730a9a310a0fdc34d289e18dc33141f98e7a63f492041ef94ba3a6a0e5c99f125104962ca88ac81d7065409981aa816b17f4221849f08f1009e01380eb150207bc013864101d602f482d835126f626144fc88d7026e43ac0e583db07b213d401b8ec300de095495b951f016a205c9ee84a51ff247ac1ce80891e4607b477d9223241204920e5c02703de03ac82d8985026e0d444fc937b2836577424c8447006e095495b951f23d64fac7fc416188e24752075c65d01d61a4c013864103de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48fc2ed8213046a17f41278e0d21ae4f9ca02424f8cb6047cc998213046a17f491f80af0bb6093c1a4845313420974167945906da0cac1c38957062e4f9c880914f05ca0a6c15e83690372421a15ec21305ca1d0439f87010d7656a4c788203210e4dacb028f86849f0d244d0825d059e02bca2c825b2d3264cc1b682e50cea38ec70b8fa10536093c3a087012b525b9cb238e28849f0db471d832b070e0b941b481b91c01047e0579933247e047c2ed81e1842638340a7c1e1319d047e1a489a104ba0b3c057945906da196c18a9939023e17f42f4863d281e14047d98d52823f0db41a489a104ba0b3c05794590cb60c542d1877d1aaa5a6491f879527ce047c2f8863d281e3a4c2819389029e06c4ba8884b0579053ec5485db31e24ed208fc3491342097416780af28b21df4340879506da196c18a993904b65a6491f814f0c7a503c74985f30a0622b4a5282bd196a587c08f824e857b4dac02d824f886a468a0a7c36d0692268412e82cf015e516432d8d552d32471c6a993550f8102be167836d2e1e2684167969932660db41a480af057a093c33d8675284a3e84109927f046a053c088810d08f9093ec998595057a02bc4d0825d042608d42fe8659042608d4167863d2d320d2412788adaea202e408f847e857b48fcc9c80af0b2a19641679649057a19dc33a86930c7a22b408f81a108fe5aea26dc13f09b522b615e9649059e165433a80af0cee50944d0825d2d320d240c8927f036202b474942bd86da64cc4d0825b115a197c99082bc915b0d241b699331f4202bc2ca82cf2d3227e42fe800f115a053c059812308f927e6c9c8595059e503c6a940afb272268412d82cf2d3264cc1b683490bd602bc15e89f90d023e8432080f314ba197c6a949f9ac920b3c2ca89a12d3202bc2f79939032237eca0786931aa507867ab98cd2d6a2caa057c9a10bde17acc9c85950cb20974167969932660db41a4923f01be078433a86930c7a557cbec80d325fa02bc0d889f900be291424085e12f3e2c1c8b041e1934259241b683490d02190406f8349032a053c088810d03625884be881e09f434c2c1d14f57961a63345d048c183a62302773c345068617acc0d4e77ab5e197a736c2c706ba5cda731c7e72b0139463028d4c992707f411a4b5f84466414b6842df89fe0b7a4a9c2092fd11e7610482670e3a48843ce96d70c46455a493c63b0c665b3243cc20100f23a9a435d3f51a691c4e30f8bf28d53354467283591941187ec318bd283df07bc92244f58e262cfa219c6bd253a0c242d485da821719dc240405382ba4dac02984f5021645b40b68fd92a7210cc3e644f580a6057494180511fb205b48b64433885223948b68f8922d64594742916682cf34fc0eb8ce080a7014c0ae81670bae54e404781090c3e3f3a0b3d14f27b621aa029c15d26d6059c32a923f0866023c941938d00aa014cb0f866b20f210a42c6895319260d4c0d8443382ce48fc32a863f02ba4dac06b80df0212042c49386a90cd619dc33c868f2c3e32d4a9c805110f210cc27a91fd05222d7c0eb8a0121ba160486f4b5f8b624382354c15d02ce035c06f936b0216249c06d80dd247e19a447286a916be33de9fa8cb49927324c0eb85b0996b06c40d6811b3151324e1098a0112a52d7e1a98e950426254c2d881d7140329bcc8f8bdd04022d7a4a9d0dd21b63d5c86c8e8521bd1aa6085815d11ca463c2c6810b26d654e435484fd1a45249e32a89270cd610a4cae808c924f4dac33c961f035a54e408d842327ea62a20b3c15d26d6059c9ed831f0d22053a0b3c15d02ce43ac0d448e5885e61e2435d19b02da3f8239bc737124e3f7a39bc16d02e239b20b3c73702be059c7ef47379f5605b4818461fa29a05b483f455f970a59b460343e988fa11e405c83e8880b4dc47ed43db89aa0c8e320944b1d21096674693f70c3d072e634854d18f1018e03181cb18e1018e12c819b089217f44728323188e4754031862b0ac2157c67b8a0084b309642fe8c7903f6321c1918c470e6e2cfc5dd854d18d20f6c91d943508091cde63c8cb504b20f0c643886b18fe11240e384ad04f2320c2ca81f304aa23941ec83e112510966a338449283607eca9280b30172486447284dd2f962e5c2ca82588ddf066c0fd468d8c4639442794323870e1bbc6438c3906461a342a9866c8d1b21ac5dd82c92f921a3412387df0e6a57b4c1443239872321c1c386ef06fa317c191855d0a9e31e2191cc5f06461544634432397760e1c813818930521cdc910983d140a43ac19196251925066e1a685fd0892513c4a9819b0c5a18dc8f38a00996b153463444658f361c6c232950c980b081455541cb8a8e072c63c40638d26018a435c6030c0a467c64141cb8a92072c63444058786446c63f43db81460f0c1ed846d18a631fc25a896d2e8a320c12397fe8397072c7398c0510d6072c7398c05080a072c0d88bbb026e04b44fc81ad1ce6301450288e507860f641ed8c7f2f0e398c2c68589196a19dc0e68089223611f4bc880dd01be2cfc29c92fd11fd39ce09d9543036130160e58a0527ea477c4d38bbb025a31fc1e1864102c20c8c139911b21d6553459f41cb980a072c9188a04839705749b5815d064a072a731d7870645072e05c88e5039600c465ac15d0b124f7c1394c0588e64fd2584c4bf2675) (q (ReplayFast.packedGroup 6 0x22f453180af28bd072e39e81cb1b3a318c6c241cb83960f1c3ad80bd06a211240cb9525038e5fcc093849f110614f40f985f70bd9220e05e95250c5607cc53c85f784aa51822f6c60108924b440e380bd01ce401446b8883288114f631c86310b3a17b44d28816824f02f4a9281970892180436292b70bee18dc31c862b0c620944470853d134a049a511d61b196d1d6e39e8b0724f6552cc7c92368e7b0f1c41281ca878f072c3ad86f1078d15ee91f83c79ada15ec3e49247078e2c449f28c9325850f1e6a999390433009c2d741cb878e072c10c457b9ada0dfc6b74537835e091cb114219944635b20f7c19904ae14da0e5c3c703961cf46ce8b970af5072e0e583c70e7a15ec2a68c2717ae63e456441cb878e1cf42bd81ef030a34440e5821903f636720f7c3c70e7a07bc5ce8b8919952e767c68d1106a61cfc74c41ef878e1cf45ce81ef06de41ac34a96d523b2180c31586c4973b15ec16782571739318e92098f926a52e761a98817068e07f40cc95bb248107be1e3873d0af607bcaa2857db1f22ae20f7c3c70e7a258c2bd8fbf1b162e743e4924703de15f460f41ef9f7e07bc27684eb258e257426e815318f52e76332965303de5c14a0184dd28d1258e1bf88e786b21a8a34bc74f071115ee632857b11ce331c34b8c1891cf172c6c2469786a61cfca42457d9ffa53fa2bdcc651b0a15342bd947f03f632dc5ae8c068af71534bb08c651b0a02f43008697102e039c150857b0b0a0d544598985196e04b4a7f8c068af715344b197611b0a295ca9e857d0af6374426e98eb2cd2239c21090a28d2f0d4c34b8b9c984f309c625c57f0af64b8a613d09f0afa4cca5ced389042d1a5e34b8d84866b4b1c39192ad05920d4c40b8247066a0624a004b899ada172c6ce421984323a645aec3570ef9297675c97ed006d1cf61e38b070e7a1d6c0fd8a5d16ba2e741ac8b890aa63a0c8e14b89878e2c1c39e875b03f629745ae83592bd52c1e5c4854d17350f1e5838b5d078e552c613928d246d309e3ad81fb14ba5fa45ce4197832e13944704b07878e2c1cbf980bd066e3ffc88c8c27006e0184a924c27960e1a5c19b4ba58caa5f1234bc1eb0d2d2e5e05e8337089254940fe81c707864c125a3c5a10b3e07f499f4b078b5e50c45838d6f06a64f94104954f2fd22c440cc82cf04ae0d1a588cb111b3632a2588c54d2a8d2c1e6b7943118b64f9410495092cf21ca43cf85a7304a318a1e3c73d06de3efc1e38b0706aa0d7473a945e960f3efc6a98d85017a18042df825703fa0e243a487470f3647049e443c78c7e1cf41a98d530c021a047df80bd06de298c1ac8b070a9a151c1c4959f0e9a35fc35286190c060cdc1e3990a960f0dbc39e8a631aa63efc1ac863f06a6180434080bd066e567c1e38ccd1d2e2c1a1e3c35304a20f1ca56913b0cd2453a583c73d06de354c7df8a6306b236141a980bd0c020a3ca8f81fd254a33342ca96e51aa636149f695dd07864172531ccbf196529765a3854d169527e632683610d121f7c39a98df2bde4afa4d1c16b27e1268610982bb21912036b6b82e305961d3c3868389071e2034122495784021ed43db87bd0e36491c384874f04de5b5c171824507120e3c165880d82d606e4afd854d10191d0639e8d8506de4904a2f967b1f7d14f60e388830a79177e34a8ec28a6f1ffc92142778bbe309c3a08cd5069a018c68d89a304ee0d5429b8da71b7e0d7464182cf0682152c2a48d771b2622b612e8e9a8a6f0d543a08cd500c6346c4598c8306ba36fa13bc74119aa09dc5d285371b261524456453780c6346c1c4874909aa14dc6dc427792ae35dc30080bd00c6346c3a08cd5134636fc4d08da70a92364c2df81fd04ee59e42f48c8293431d04bc48cd492af1d0466a854b115b5e246d347418e8236fa3bec985025a4e849634741984e018c68d835907125fa43a492470e6a4b1c9d4812d048e07f43a088172f1e36e23a0cd770aa21d0239fc359017a4b943a492470e6a4b1cb0692c4846f17fcc4482570c7256aa0e2d6d104023c42031c5df038a08dc03141c59aee51242ef81c528a5177e78d8db30a8e15346d388ad1b2507162ef86931b6602bc66a873f184e2c440e2985d06aa1df45d2895703124abc0fe80e71e35255ea1c89568efb0b2410092092dad07162ef86770e7e0c5c1cc877d054e0a8c15081c50be91df62ef83990e7e0c5c6b045df8e7e0c5c1a883a70efa36cc2ef8f1b2e62255e2a68d928bbf36cc6a685df096a38dc8c395b923b2131a3becc4b0e7f1df46c9873f0a9a36ca39fc73f1a5a369a39fc73f0efb1df46d985471e36369c456c4d728962e5a3bec77d1b7202bc66a8c27258e1ca43cf86412f662e94b9795b08efb04b45318741934e364a11bc69306a217f48e7921d184e36e411b80bd264a235c66a818916220824957922d06aa091c32f96e52b5508de349950706a21a4c6dc978f046e344c8e78d9326e6353476f83cb0426381a11bc3510d26473c6c9819b1f85018e613869306a206c44c280a3174a473c6c98db92f1e09bc38e92212c9e4b0c171806319aa08dc531473f8a92364a2f4c9a71e8e31da2d1c0fd24f90a0e14182128a074f0493f4369a7722a7a195c539313d0c564f7896d13e90af604b93d0849f4eec1fb91770b56441a08fc533294d02be08f80af3266) (ReplayFast.packedGroup 6 0x93c1f9c0872021093e0db8b2711061bca124c05f0846141c406813b011106f61428047220e0344116856d078e10b440d91df202204ec8398b270dee1b7c406878c808f011c068c0f920e5011e887822d037a404402383f3208e0a142b683c708323dc435986f91e4241ca023c1bd20220f0c142856d078e08b470881a320e60924884840b008e118422d910d2216021c75987711ee2444435686b323ce1d7437c81dd0bca03441274047808e0f1c1168a2307e7021c7594249a0e606f48088047050a15b41e3824908a6029c35f86f903ba06ec4fc4249a0e6011c142856d078e092405386b90d7e1d4437c81dd01a206ec888955b3352442a124c46108b6443439e910a837b0a144a28047078e2b243b186bf07e6447c0539109221a114c22d910b23d214bc39e9047037a092239ec49b045a556c88890730ee21cf42654ac9850a15b41e386f914c72c9c83943f38756102c023856d078e528c1f9910d01a2125488a9073282a09847be90f294473dc407b93e093f3141c88849a5852603ca441c75d040e0fcc00992b28c9f04041e3803b1ee21abc35986bb0df2029ca4b8f2108a6193a142c2850395203602f811b26460502142c3c7050a4434887880d134a220c09d8a3091070a148868883221d269611684150836441c759805f011520368898407221e0a1488684e7078e08b426a880d221250f49fa8e3f1d66509c3aa852d11071604839480d88424fd2142c28527e91cf62138eb2850b1cf4116828509321332142c80d080e1cf411682852212443c273910b1106444424e84cc91070ebc1e3878520e52036263873d845a1cf4884849b2db91cf69fa910f078e11cc2338f632216203439e881b82ea477a406c467221641cc887845309ce08b4808880d222604ec2098e3f1d6520361d783c70f0a4f8c80191110ec614bc24e856b240a07343c6d37d208d1cf67598413075e1234ae68f70878f0f1c839466388a60f8a1b3d12906cd18363069108878f057411683c71d66198c808815f26263f1a2dcc4610b71198e3318fc702da443a331c3c71d6608b4043462788c25d7488f45ed822e40422cbd2750d661be4994422d845a198a244c485221508b683985971d6600ec88784890c4e08b4886858124ea05c435786b30d761be479090470f1a441c39e845308b217b23c6c5971d66443c01d862724ea1abc35d822d223e44323adc50720211cf607a80a68c9f411c2f6d8c322151226116910d222212242ba910e891344443278f6320e617b40dd822d221a122431380f501be1cf43bc878d096e114c22c84612216441c94c95688e7b00ec31386b10e791d0694e997a8e7b49d488746639ec6193e08290f28c4f08b4886910f083617b67598597821243ca1eec4190826441c889814922110f1e0b8910e86df0cf4877422d821a43ca10ccde30d01072e1e385fd07ba08640e5822d03f60dbc7df835d0c9a361410d83892db2361c3a486030b2a4d4c1f4c71b211a17d2116c21907ba0b940e582610e820fa41ee83c704324d5c116978d2b3a4dda1f4c3dd078e08641f4906b06ae1ccc8dd43e987ba0f1c4fc86030c0a242c8cf83e90a7b154cad043e98432343a1eec3c708a608640e583dd06de3efc9a983e90b2e36721f4d3530396098410c82bb07d2298c1e3863f2ac649041008213217619a44d043e984320dbc0e58359301a49021eec3c703f608641ee902f0a7a2b24972874d0e8e1a948e086192f82180c8cf8af487bb08641e384490bfa114c0e585ed07ba41ac5a982012586255c39486190e3e180cc50826687bb17b41e381cb04c207ec689821907ba319410292ed233e165430181f30c32091c3da871b04cd0f760cb84490bfa4b941ac874d2e7a1a942568619242e0fa430183dd233e178c36245ed878e07ec1168a2303960f1c0fd85c10bda467c30182df2a8917deb3791548b2f165c92044d1a6e6549405181a509a245fa2f6c3c71b0e07ec2f645978402165c33096530c425b5c394870b0e3e6014122826704de420401d94908b2f08043e487d30e36491c406826e878f072ca1883c704024f921e3d3e503960864aa78d53078e316c2bd8b112fd235ba2bdc34d059e0664459834706aa091c5c143c783960864aa794311aa65b44bda93a30e522c441aa871f069a0664bad83448437193c1ae86052db108661e3821b043215ec1e3c21b078e072c13081fb0bee14f4817950531fa539c2cb855e8bef086c2fb83c70c4e4b84b6a45f784360f1cbf98663039609840fd853d15ea191c2fe8449032e17dc03781f30cc2130412387c90a821cd40c4942f2a09198e1e381cb04c207ec10d873d2daa5fcc30181970bee198a39ec21b290a072cc7c82052cce5082313d48531f22d4a10dc21b1d32086c41293e48b5f08148db42adaa32455210dc21b2ec220942d7421b878e072c13083510436206c6b681fb12e647142fb83c706a2206c6b681972fe601bc36282ad03e517de7b08626855b0f1c04f82ad1a3d17b665c854d199114f655c854d1569086e10d85fd1ad9086e33b81cb078e0d44412853d015e0664773821b18b60d542a98d6f246a1f7c92396d1286114f641281cb041e2c4416484ff0fda56f4a1887070f6a35ac30c86510b2a186c12282410c06105c10e957d1a450f1e9a98d53078e20946ce43c7a482072c1008fbf29ce))) (q (ReplayFast.packedGroup 6 0xea483984ef08161e121f9c46b0a72073419580330042166c0d2925b017e17fca1d91e7257503de887803b1f8e028c021907301f203dc053911107e6411c29c91dd220e13bc22c90111f9215b477d44598a721afa1f9d07301ee444401d8fc7014e443c08a81b50912074419686d5109a124c88386f523ba1bac32140f7887203dc01d8fc70086443c1e3822d01f206ec2bb93b7014e077422985ed0dee441c94e95932212109c1f940f79d6603dc0a643f38942132a185d935084a444a0a6d10f221600ec7e38eb3007a0f1c0a6910d083601f43598755050b15d401d8fc7078e13b4296414da21e3acc1168499029a133401d8fc7007a0f1c142414da21e00ec7e38eb3007a0f1c0a6828588a611ac2338f63220e1064511414d8ada443c01d8fc71d6600f41e3828500f61acc3aa814d2912441a0a6c22d029a444a142ceb3045a0c2c0a68eed228e484420f805922123d8c1f98285208d0c2e2b6910f00763f1c01e83c7220e10642779288849300ec7e3803d078e126424d910b29424422053c6fb04921bec75985b900763f1c0538115208e443402183c71446114c22c910b07660cac888830b20e51bee2dc86fb045a4d9c88946fba2261bec2dc822d23dd1bee36c8eb3078e09243ea40a780763f1c02183c70b721e341e280a71d663dc4357926f0262139c3ea82611446114c9a886d984c2028c11690f32962372a053c5b9045a65dc05343e5876637ac8f440a7a21a16e4887878d078a00ec7e38043078e029c22983e502621b4436c86e90f0e1bec88885750a591bee1d9803b1f8e0cacc6090470a5e4dbc83943e58f1a16e41d980a708a60154273880307c9029e88685b90f1a03ec01d8fc700860f1c05386bd0daa04c427386fb100710bc889478da21e16e4886803b1f8e010c1e3822d221611643c68eb31006101cc6b48038b720f1c01d8fc700864434887910b08b21e34759822d285665dc884478d8836288a2dcd10d220e16e420a910e8b73443488383c700763f1c8878013a23e1af436a80fb09de4e4400985b88ee3141c0c0473d8076269c02d992c861715e418546fba8f63d8c1d9910900763f1c02a83e508a6443c839938b25ae4ef2376c40f221d0f1620383b3045a1bb41e28eed22190f16256840700760f1412446ed880e08b423398d704911afecb5819e8d33404422ec03b1f8e3d9436e86bb08ba4e2a327cf652021124e01d8fc7022a0f1c887849327223acc2f69106865b08b44d4849900763f1c376934921e6231c152832c8c1b0a9c87945ed876601542168e86892700ec7e381b511a2443424480fd245e1d8488891070a0e4774884852f0826200a244c1b500763f1c08a901109123acc07e8f430ec21bb4883818d0a5e4772244c03b030240447e38115078e477c8839391274a1b421f9c56d20e6024c249806b00763f1c1e3822d037603e493e81dd05261bdc4d486df03923d6480842858ada443c0dec03b1f8e045424983c7294e14bc8ee91070317564cb8d9390822f0f1c0e88a632021021ec9492dd1cc1011e02092748077443c142803b1ec6062c1e38047220e021c88690730342411c0da856d0202077437b86b132523acc37d877b253a1bcc20a8589037a183408b91e9096e115488541bd878e011c8838087221a00ec7b190730342411c0da82850ada04040ee86f70d6264a475986f50dd608b429798c907e5045e2458485222a045c885418b878e011c8838087221a00ec7b190730342411c0da82850ada04040ee86f70d6264a475986fb0ef61bcc229910f0b123c7c20a84b70916445408bceb50bde44140c590ee810f011c883803b1ec641cc0d09047036a0a142b683c7010e3acc02080fd03ba1bdc358807d0832443a043c03b1ec6068482381a700ae0a1411680870936109c04481752022132c08b856d1c2211ac23a910b23ce4444299848f294d021e01d8f63034e015c142822d1c22442404384bf08ea02248f381750a29021e02391070756443c035803b1ec606848238095034e015c142822d1c2202fc879934304f652dc8f390ad21de444402681e52b261d7c34c80870bd9011e01d8f6320e6068482381b5050a08b4023847308e206f423bd1e31d6506f6884856d078e03f40ee86f70d6206f48568fa90826443a0ded6fb21e5011e01d8f6320e6068482381b5050a15b41e3910d0202077437b86fb0d621dec02381bd1d6656b47d480d1215a016487941bda21a011c884848720e60a142b683c7020208b4887840f0e79011e116804732ee3aca023c03b1ec641cc0d09047036a0a142b683c7221a04040ee86fb0ef61bdc35881a7045a011c7d490ad08ee58540688059228e10842f040d188a611b424484b6808f06f4886403b850a15b4023910701a23acc839803b221a06f4185c0f7078e3dc432786b322221be4185403b8ee2411c0d1907301a23acc0239107050a443c04e80f70ada0f1c116803b08e244242098f710d661be40ee922f03724444882889d21e511c620f94ae807700ec07b8e1108a611c405391e70d7e444437c922e8ee341cc0688eb3007603dc05182850ada0f1c11681891e4206b437b86f50cf21ac435d8f71014e101c2298fb90b1909268868eb3037b106c88740d1a0e606f48868285008e441c068822d221e028c2b683c70b12163433c81ad0492442420784870e7b) (q (ReplayFast.packedGroup 6 0x44c02784070186442c24781bb01320f1c93c80fd21e6645475940d1a3c63acc0689047013a072408b910e82430274116829301e6127c88a829f05320dbc882411781fa0194061910b0012123c0dd8099078e08b42bb8249134a168a068ceb301fa00ec7e380650186442c004848f037602641e3853326de4a2c374934b0de60a4c035c1db00cf0e1c9f690f2809f443c00481bb00763f1c2bb8477002300f42cb40098186442c01d8fc72222443c004848d0922442488a804f00223acc01e92750d5a081c283864e80234444061910b001212348848485221a00ec2138011220e141c02ac03b1f8e443c27780c322160f1c8088181022655dc0da8f62809f443c01d822d080e0f7475991131fca141c0108181011100463b891de8013443c8888009222a00441ee8eb3009e4434053814d1ec5013e0049115221e00441ee8eb3009e478c883404f80124454887801107ba3acc88880c32216102c884818d1ec6141c34c40118012445406891050372443c88880c32216026401d8fc7045a0044759803d01fa49d40e086af0d660a5c35d86f921e63c7402a8117039a3d8c2c0904704ea44343b0936d220d0046004911501a24414888822d1c220484033804f052e43cc78e801106d6444a008c03b1f8e44440049115045a0344882812100ce013c14b8f1d039a411c08a81d1202206e488783c7221a029c2c0876f1ec6093c88380112211019e888806b2212019c3ad404f801244540689105221e06e4061910b01321b1c35d87970de601547b183c7273a013c8864055837200ec7e383c7014e0a2c0ed826121e60e1c7be400981a244140dc910f0186442c04c803b1f8e0a7c0049107037a3d8c02180f9014e015423b81c180ca0a1202ac03b1f8e06f47b180f901a2441414f81b9221e4444061910b01320154759806508264a8c8848f430eb5015620381bd1ec6029c01d8fc701f2002488380d1220a0a7c0dc91110186442c04c822d00aa02240c08507221201ac36391130d7647dc36c828a837b0024883910f222208b470881bd080e0c2c759814d221a12749b6847303810c2e116841b08264434884847308e106f60689105053e06e488780c32216026401d8fc7037a3acc032803d01fa0a169339274837b002488380d1220a0a7c8879111007608b47088011221201ac0de910d093a4db4239842d03830d4c13f91e7099106f60dc80c3221602641e3938e8023108c28391a680130344882829f0372443c061910b013200ec7e383c7078613bc0238eb3002200240359109036a3d8c0c681bd08aa443427e8427126d06f6061910b075a00ec7e3804b078e0f3c3ac86d7026106d622d95fa8023030c8858099221e034488281b9053e011c759803b1f8e00440c68f6301f2116c6ff86c6831b101c96940118186442c04c910f01a244140dc829f008e3acc0088121820203e48868f63009f40cc88940118186442c04c81b9053e011c75983ad00763f1c277804b078e4a8c36386d50eae1bf41e7845308b63d8c027986704c24e448798011296e3e2c877404780ca106407e9267008d034601d911101a243cca6f889c81a3443c88880c3221600ec7e383c7045a443405381010b023d8c04d88a9222a0484759803d010e106c93a91070d5a1adc02d870f0ef643cc06880bf296e016413090ef215a07947c54121814e3d8c887910d2222030c885803b1f8e06348848121220e115422c81b48243444c2178120836b11547f34121814e04820c6c22d0136074c25380f3054a43ca0a6d10f0076101c20795770ee24422090d2d31ec503de7a486e50ece4eea061c03b01ee3d8c0a6804f036a030c883846d08460f92061c1b5077212840909047018644440e0803b1f8e045407b8f63221e0f1c9c886d10dd20634297845108d644343b79072836b030c888910f221200ec7e38121208e045407b8f63078e062c39e9106829b030c8888121208e03dc7b1910f087208b40a6910d093211ac1859109325e06f2061c0f71ec6030c2369107036a41ca061c4a300763f1c0909047022a03dc7b1910f078e08b41429107065a02fcc3380211d664e443b084510da2030c29793aa865b04841d441b580763f1c8878121208e04541e393910daa06d43b7910d065a074424443a98076142a142c0f70e7a3d8a090c3f3221a443c07b8f63050a444425185392ad6441c01d8fc709de012c090901120e61604a644121850a444429c84a3014200ec1168121033e0ea4a0482cf24364a521d4c0f71ec60a148889073034a14e40cf8121094655ac88381cd045a028407983f3221a443c02783c508a611bc1d4825b25fa22a4acb43a9882a00ec7e384ef00960ea41dc83cf221211663ab877927790f1607b8f63221e0fcc8868285222241cc2c08539094655ac883841500763f1c27783c7313e556c1d4878f22110a161f9910d221e0f1c2ba9073037604040ee86f70f06116488383c5050911660808575078e06ec0ee86f70f061054142414d9d6603fc0a643f388b214ec708822d01ee3d8c1f9980b045a26a422c8e11045a03dc7b183f3222211ac88780a108725eec839846709263acc07e814c8927013cc3380370c1a4ada233c57700763f1c1e383a907660ee4883910909de102c3c744599c2208b407b8f6307e644442358499221e00ec7e383c72ad647a422891072212) (ReplayFast.packedGroup 6 0x29c93a4041808200f485f8fbd085610840bb90c52182358c80340579402015c1018a7b041a2a4a02bc40700fa16a402b817f05f60bdc04380fd24ea0fe435786b31f8a43d434e86f90372030c87e842b084a43dc94790f8818705749ce408782ba39a47588ec903c606e414d822f0dfe1c0c34e86f9010e4e747684087880e10ac2128ecb251e3b3202bc08701ea040407c80fd03b23b4472a85b100ae12fc05f4087880e01f40bb85a9010e030c0628e7f1dae3b342de90131d621b8c37281e324d61d9c868822e818b16a493a83f90d5a081c06285bd20264082062d013201d030e2d485bb0b863b5c1fc9102810f101c03e817702ba16a40438e7f036e4b6c1ff8ecc810f05dc0ae84070b5249d41fc86ad040e021c06280c30b86403480740c5892a404ca119018818749d435682070185021e103840702ee108404380c3a01a406a043c75d0b5265ea03ec5a9042642ec763803f01fa49d41fc86ad00121d742de85c3229265ec89f407b84260b9432483210cc242ec0c38ec70f9e1f4c500812d00ca00fc07e92750d4a1d3c1ad86b1071222940dc8ebf2906186a024c06b0bc2101c2ed85a904260aec21784310852013419082e50091013685d913d228644fc02683d106120eac7bc875f272a619a024c06b0bc210bc0338213057605ec0bc8049200e3e9c80c84ef09fa157a024c2bb00d61784214817b086210bc2ed85a900ce084c03e87c50dca1d9c02490bf218a0c2486040498f8a1b74937811302ba019c024807a80fb3f447e98fd5240e0c22035c0670096084c15d90c9228e0ca419082e5010e01ac061901f018a05ec03e8fd6818b084c8a380c3203e06dc864820305ca057476a817f01fa04ec2af851f212e52ea061c2fb02f263c203ec20302ba044c3e286dd24de01ee276813080d70b948a38213219229ec549820d00d63b540bd81791fae407c3e281b70dbe1bdc03e8645161d01ae172815d228e03f4035807b203e029e35682072019021e15d908680fb23444c5406b85ca0bec17b91012dc2453a033c2bb00ce0ca48a240678096019c500815d0cca1f4c3a7838f0b0a06e43e786a50e161f2438d909f0c3215fc245829f00d651cc03e806911426014421406b820221bc438927c80cf084c02ac2bb218d012e15d8213029e4ff4a02804b00aa0aec85d90c706420b9420385a900ce2cac53f8b6310f621dc5d48403000b1c1c3a487b5048a09041c783890c32186c07e829b03721824a4181c10e020012033c2bb21760c84172832902ba101c2d48067159e2f8427f806b0e0e1ed494282450c361ab407f99292fe2446a033c56d02ba019c4278a9710a613fc16f87490f6a2c541c783890c36182c30481b900fb040493e406b89fe1e7438390810481019e2b6815d00d613fc3ce8707048a025c032806680d7431c8648e03116248c460585490aa213b42758c1517fe3ef485f905d07f6017c09984210c065a9c01b406789fe0b7c3ce87070e921ed414c8245071e0e2430d80ff0372122c93e40558426053c15d90bb06520c845d08c231a2e36f491897e91b1e33442a4857b1b45012e15d8213029e42ec19493fd064250140e58135270d00ee8048ea902ca41a2018c67f0cee476ca0b83a0805700ac0188d26802f60448444009a0e6005c0538f6300aa441c02d804b007600240338017221a442437680c322160ebc94e801710664432033c3b1261d002600b8009221a15e408081bb078e1bdc0ee40558096005c0538f63001244342bc80c322160f1c04395608097002400b910d0af20404061910b091e00ec7e3840700aa441c02583ad08aa12dc3bc87571cd6443a02ac0552212101c00b8009221a15e40dd803b1f8e108c88780111d6501562038017001244340dd80c322160f1c1d7910f10661d8c37c939c809f11d413f947c802f443c02791070186442c01d8fc70012019c823807d0132123c0dd8017008e3acc02a806b0a5e067c889834d206606c203ec0c32216026402791070012123c0dd8017008e3acc01d8fc709de0eb41e38407084e1e14884406b809e441c004910f00763f1c2778577078e01ac3c0807d080e14b203ed10f00d61e0401d8fc70186442c004804f220e123c2778577075a0f1c11685570a5a1e2c205876d221210ec24d932e80d7030c88580090f12155a033c1150a662134aff936e802f031402780171d66019c759910700763f1c1e3910f030e13bc20c84fd1459019e01d8fc7009e441c0258009078e101c03e86b30eaa443c2bb9486802f030c885804f220e0eb4004803b1f8e0f1c00b8407084e4424981910e802f019c80880090aa6030c01d8fc7002e045482381c9024250740cf4017a1e647c485680cd018a013c88380090376030c88583c700d643bc14c81e5222a005c7fc86f90ada0772035c067202243cc149804f220e002401d8fc7078e027c0359115053e44140e787bf2212062c887406b8186442c004848f02463fe40e4856d023e411a033c0c32216013c883803b1f8e00247b280671d6611747b192d300763f1c08980c32216123c1e38407084e03dc8844067a40a1acc36f86f7018a0a4c01d8fc7009e441c025800903760f1c116807500fa546c203849b099e15b403381de809f00240dd803b1f8e0f1c06890111eca1b7c37b804f05260314035404f80120344808803b1f8e)))) (q (q (ReplayFast.packedGroup 6 0x8be1038ab8845b32746638bc9157232a41e482091cf9087e5e4857d198d080e1018ab8841b57c43cd87b512a9081e6638c351922310cb3b8bc8840733245e497c31225079e923950883cb0794158937b2462079c0e894ee83cf3f04320856b27ea13544d389fd1e064a9a0f2d37b0c824fd426a89a724621b2c4fe805f026e056475d8cf883bf0e5c320936506aa51b409b812d09ae638ca7192c70e465c2c95681892752409c12388a906a2538c3208667239e01bc9259529065617ea0eec0fb0c4d04d609a8b3e818b5f4cb4e40a78186029c4f940c3818a27d40ee89ed0d1e27bcbd380c283bb03144fa81dd13ce12c406189ee83bb03144fa93bf13ca27bc25a80c2814f029c4f741d9af0e3ecc2569214818b27a4062855113cd03160e580c513d1030e06189ed27ea07741e19253062a27c2061c1d90185077626a863f0ff61a3c97793f51e8e3c541e1899f062a27c47488825063d07660ee81df03b227b20eec63f0ca651441e1831513e2079426a98e30ff60d543fb89e103ba0d6478a869113c5079626a87fb28a2638c1e1831513e20ffc9f5802b255633e20efc4d50ca615b431f87fb0a9e151c9fa89a731c6279c4f583c307b204dc18a89ef13e2237c4f689f5014e27cc31f87fb0e62279425a8f1313e219440eec4d70b2a17f422481f31d36095477c41d9814e27cc066c68f3085029e4fa80a70ada1fec2a789e70a8e072c06889ea814f27d44f6865d014e0dfc3e9874f03b2278c066838883b3197405385ff03b227ac34981dd069e48348e692c883b314bc0ec952e83bb279c11a89f503fa084c32294ab15020f344f441d98bfa0764349923b20e9076632e89e313ea029c0ec896313c1044ea9284d7286e068447040c38a8e27aa053c9f30186278c1bf87c90f36271c08980a713e1044e01385950cb2044c4f3952f0aa227a43d38234822717f40898641252627ac2a391d513d9044e2fe89e903961524349811313d5030e4f986450ff21fd41bf87cf0fa61a943a780c313ce153c30c86090c1659f44c5838f06be4d02061c9f303ba27c42ca837f0f8e47043e786a50f921cd42fe81850c32180c06185f5233e278412389eb2bb614c4a3a41dda73227ca0ecc9f313c603348e1837f0c061f1c45c91c1296a27c2061c60306fe1f1c8e087fb03b2279c77580c313d615242f489e881871914061967c83b30b3c3fd84530aa254bc4f4834d0332577cacd84d7211e0d1c09b9258839f02bc01341c9adca4d72062d4670189070631e8925104506f67ae8f69047e397a0dad16d22ce104c76c419d86e256520c6d029150629ac1078aa8831749cc5878ba304023092020cd210081061e49792a0829b053c86b4135980a31fa098c5951041048693f88b8823f06b43a2804f820e013a08bd5771969045624582bc8227475c93841018cb6135432089a71e0e4aac8b840f78d2648ea068c4d7032e4a4ca25806e819b0d541ae835913be39d44f040c58a9227aa061c0cd0186277c1ae80c513c5030e22482cf09ba1d0c32d80c3033a087c3f895e8819b27841ac89e309ba516c412855313e6578c301919f2b4a27c2062c5fd015e59344f9802713dd030ea3381ca814f45544d740878e6a01f61a980bd0a6e205a03dc0b7051901ae4c38ee480cf106420d9738809b0d74b6c404995b2147456a40158576084c02690bb06520aec109804d00ce012c00a98fd21760c8417293fd080e4324a02966702ba01242d390bf29564174b9c87a1084210bc322848b0e1a43047538a9907ee03fc12087650ece0a7493586b70b910126c7e80490b2647442d086450f421c343908a990482079c133404982ba42ec19082e52192380c03d861d0b421e843cd870d0f6a186430d860300923a9c1228429010605e4414806a80f7057485d832105ca43247018ebf1316180c02495711d4e10a4041817900d75a9c7844067809a084c15d806b0096005402695bb0426012c00a804d00ce599c15d8b2921764ff41908b2d25ce5b541ff8153043a180c3e8990e80d70ca485d4067ab7629a202bd2310395013600a804b009a0aec025801500ce015c1028a01095a312c2d8927306fe5b5430287d316521d3c2ca978d25ca40a458c85892d4615749b140578096005450082bb00ce29a402688291896015c2f0840524e6451c71491610a3e5b54302832906422a347458a9480cf084cc7e8209050e0134500820931fa49cc322837f2cfa1f4c9988355095a15fc2d885890aba4ce496c85490a9629d441c8a7280af16c4500820524e61914b6a967d0c0a0d741ac8a950b2a2a0c54283ff2d463264546854925b101364c5864524e501262d4848b01fe508cc9490c10d5a170c9428f0f2155005610982bb002a419c025806700d6178400a82bb0bb616a40248a01071e1d243a587cb06fe1984310804d09da48c42af404da48e0132024c213065242ec5008041071e1d243a592470f960dfc330862100923b1c0b7804d85ba3092024c407085e41e4214804c802b01ac2f080670096084c15d8015065242ec020852302e2157c763842f27e901064eb89ef040226fa00ac06b0bc2101c2ed85a900ce012c10982bb009201ec03e832100ae3a9c02092750d5a1abc3ae92850d3a021c80382fb02ee0bdc8558fbd217a0a6c117801507a642fc2158421218a1eec8604087880e) (q (ReplayFast.packedGroup 6 0x2b5a108cadf15c20cbc56a854915ae08440cd8ab0865f2b7c8d88ae106fe1f243cd8211156208b616790a08423258c560417da3622a2456c817d0a9e2b4a0becae115be5b2c538837f0f921cd492385df015e2ac4a738167a58e07f4096807c828f051c6708167189e05f491f8d4882fb084469888111a9619140b38c4f042234c40a38ce117da08b464f877f03fe04b4519835103624b4c0be422d82ce313c0a3993919c108460b38c4f028e338410880af193d08466a5814719c2059c627923f1a92084481a8bec842334dc108855302ce313c0a38ce11282352c26a923f1a9257e4aa08d470c06152c6928eeb064508460a38ce11f660cba0b3c14719c20b9400c8d490d22059c2a9822d0422059c2a98bed1a9645e48138c9f03120d843f3970a845b50b42c58d3e8423072c0a38ce10422059e17280191a92051c6708bed1a960d440b38d3f045a0ebc64f83610b3204f21d7d7870d2218fc3ca979d1e2908b60b38d3f028e33841728bed1a9634c4116835506c2327c56d83af16da07142a480a31a6e066446b43af828e338400c8d490d2218fc32f8e9d2b5d08b6698814719c20d445f68d4b246a1f7c92382b3193e5a6cacd881082cf0b945f68d4b0ada059c64f813d0fbe491c116963686d7269c0e54167828e338417280191a921a4431f95631fe9051e1b58d3f02ce313c0a38d4b2b42154ca23942c86d72fb40b380191a921a3c31f8d4b189e0d740a382c715b63bbc6b48b6c82cf059c0a383af0d1e195431f82cf12820dac69895351f82135431e436b869a15449b98d2482cf051c6a4836b075d051e0a383c5193d051e64f814703960e1c6a5923117da28cc0b38e62828f327c0a380a4878b352c1ac83c51a921914b3e43c59a960ebcc578b6d15b6449cbf48bec828f051c43a43af870e0ebc1678d3f1282072c2a3854f0c8234dc692819909ae53841a695632982512c2228347299a24a21d7cd3f17da352c4a08c9f06b2072c2a3854f1a6e349426b877d2896065c6898e7a86d7352c32286610fa61d3c167836b06aa0db41c48ce086d725041a691cb1d4206441a08d370a92152c6988d251072096c25d41479a960d640a38b6d15b660345f64147b15e1782080c3c5028e307408080271831040660e814706d6306c60c83af02010dae0a385a906d630621e2c2850de2051e0e58c19050a17fc0d78bf917b60f1c5f595010792051c60f861b2e721ed43d981fd0f361cd48e085bf0b3e080c9b0868c828f0a142ff99010d2a0a140d78bf9078e2fac1e483c51836227c32881472d6602dc32085950bfe135c97d96df1e4e0b4c22797cb2919051e60f81af098e2fe4a8082850bfe0f1460d8bdb176e19341ae89f70c0622e4a12837d028e46421e3c3c7050a0f462ff968e878f0a140d7889f162e0f1460d86510bae19c4119831e87374efc0e541af878a306c0d78bb7183e2f6c142889f0736095474d81ca8737642c3018d7a835f307c1cd83c7183a06bc30183bb17b506be31f83c5183616545ed828511724adc0388203048e1ccc1e28c1b0cb22f6c142889f06665f5c0c482c50c7a0d4c05e81af079f136c0e543c7878a306c2ca82852bd6470c1bf85530c061f2448588b900e21cd46078203048e14c419943c5983e2f6c1e28bb7272e1f843d28c19173e2a421e2cc1f17b6567c1cdc28506aa39d49b0439192ba0f0c9fa81ca850b0a1460d8c19164a2a442e08c1e850b0dbc60e8391050a0f145f54285878e0e442ca8c1906de30745928a91057616c4109839b218e42ec0338669048a0a14383867f07d10f1e1c88bdb183e1654301861903961ecc3de91c10e9e583c5db92e52d46080a1e2c5d707370aec2d8821321910e4660f836f183a1a441e38203079e0c645db936906c22fac1b78c1d063a029c34885b104260f141c8839b21790f3e1b78c1d15223c2c2d8821317d64ae40538079217662ec75443c786de30743488349078e3c2c5f583c5257227b21e2c3c515210f1e1b78c1d15220d24348831d014e4da45f583c580f20a165488b25183216c412287070f365df41428bf886df30641b78bb7004e19245ed8c1f07830d74b3e436f8cba30641b7801486d7306cb7f87cf0d4a599c32e836b0786040485c85b0875f19741b78351113e072c52c864109aa0f047484101983a307c1bf87c90f36072c5fc8c1d113e04045f583c91926169a1d4c449233e3fdc0e3436f983a0dbc1d48c1b0cb2165460f81cb0f4e4a4c11a43a9983230742d8966686df30740e7889f06de306c2c8836b2ca61f3c0e587a30d4a307c2d6810117d50dbe44f81cb2d66344c1ed436b92ba30721afc4d521390cb6955863c862b0624b85430ba62a4c1c08693ed118e5a5215ed31527a50a4eabb808f30f22d0210fc20124065b5a103cab9045e081a101cab9198e08bc10f82931996080cb6d8206852f0824b2185a6852708bc61a82ff179108be10f81cb277e072cc1c84d7134e04dc09f8641043e23dc32d92ab00e508b63f381ca843f08b410f8cca845b08b45e48cc7193a08bc14b8a1305262d2c10784ff0e0e5d5c55c4297a57208ba149c34f0d220a168e781ca845f2f246638c9d045e284c55c827f80f20926104824508061c1a117c22f049223dc31f8e8b039509266638bc9157233240e5972f0491093e10484ff2b1509262c887e70d35) (ReplayFast.packedGroup 6 0x153c4ab42cb87a60b2c9298a17142a16440538a1b0c0a021c81d91568597285405383dd000a0b2c1e183cb27ea283a1eec3dd07a50b2e1fd80a704c256c4689879b0f6a0b2c273854914223c5c34342cb814e56c43d0872b0e421d3c10783fb08a60f4c4128a0922360b6c04382cb2a3a57ec1c74427825a446a1fdca0d07a61a3c2a5984314210cb6320865906590f4e50a8a1907a6029a156c20505590fce2fb838887bb62bc1ee43e98d1e52021eec68f000a34841f483f307860f2c1ee43f38c7e1fb4ab189c887d3001469089cf07cb0f2473e43dda7ea2742002c0a7000a28dc0a383d3b1f2021a1e3d52d05b5001600283c7247e27ea1e3c0a7010e0f1c4e68b5f04025b4451a87290b2a1e7c38f86a504ce091c0a386192a1a186c301845f291628aa1e3c6f1000b28740538005058e28e41ae80871dde27342ff835d0c9a086c0268389146a180c3a48595117217d439a950f1415001650e83c7139a029c40588071472021c0a382010576170410984ff000a431a1e3c087147217fc0538a1d028e254c1e3834b14150f1e50e80a712a6282cb0a8a310a9e151c51581fb145d0c8e2b681ca84b31e6c1048724810f27141ee80870c7e1fbc12c86770d1e26f42a78547136e26ec26b87310226065c224944b07b256fc8d593dd14ba1944a65425987ba021c12c8651064626dc2a7854b137a26ecc57980928da010409683d2864709641f283dd0bfa0c8c4de83dd010e18fc0538ec323aa558c02089b32fd226c2191c0870fde151c4dd8ec3104a25cc26b8323063d09661ee80870c7e0f1c4db85fd26e609644de85471376135c47081a3134d096604389bf07ba27041e389b7133e0fa402485dd052609641e1820c87d31fa40d38b0887cb0f7492b808687bb021c0e5868f137215444db863f0a9226ec8ec8041135a029c4df956313620b2416d87290e461e7c38f91c1255a17f441284d113660f0c1ac868d0b49021e4e189bf010e27042c886472cce594c4ae81fd00821f243e383c307ba029c31284f709fa26c431d962c87bb0f744dc4087938a270c05389bf06fe56ec3e781fd00821a9404389b7046a152c4d989bb045207bc12395fd1361021e05389bf138656ec02081fd010e0cda1eec4e70aa215240e589b728ce26ea1e9c0a705c653c44df85a70f320f241e94087937e20944e181cf1362029c4e2837f29ce1dfc3e481fd025a021a1e9c9c10bae01221e3c64108a61fbc2a789bd0d1e21d49fa8f471e2a10841eb9587005639ea0c3d699030d00ae00e802a80f70d4c03d43c586364c7a1d2c5ff15a103ae1a680ea870b0b940c240cf8c22033a1c1c6570a2d0de62ff948c86d316548ff433b89865792197c6931d290c660289638862b61ccb3442f38bfe1b32112c8ed044908462ca85e283bf1a4c0ae864127ea64942c6894526fe058419286532b0e5704ad9404983be2b04108804906aa05f4329863f106a2b841ac8ab1069a22cc1678ad706820cbc9fa84d509f204fc98e94cb1251084602481df06d22b020efc17d03be2b642a7882515a5077e024835502fa5e1c32f8fb3093a043441284ca80a71a4473b404985e6012402b89b480930bcc56c817d151220d4024805315aa135427c923f025a2b04b9b81d705922ac46768a2880932a240ae804915c2077c56a812f0a922b5ca239445062a2ac20efc2f315b22a2454f82c702fa194c26a8511028643ac49694450421014e179937880932a2454f804915aa04bc2a98a8915c2225491a404980a601245448a9f058e05741798ad902fa194c31f883527ea135427c813f026e04b449f97370762604c560866f11be2ac493281df2115014e02481d302fa18fc078856707060e1456b86912ac6152478a8ad480930574179817d063261e4a9c805309fa012484d431982d20574179817d0ca62a242808507127e13e456a804920450bce0be92ef05e62b047d983512f0e4ae418c856329aa26d419d81692c2a43ac08f433b82fa20d457092ef05e62b0418c8a9f0c9a4ae44da9787095a0d44a6a8fb30aca15742b186531de6058cb0a811f13ee046c960833b05f23c4c301818715ba130c2ca90950bf50bce0be82f3136a48c4ba38ad50aba2072179c38702fa4bbc5708875151205748f6831f05e60d341a98ab106f20bdc9d383a5025a39e4ac043a582fa21d40ae91ed02c50de6179834d156205f40ae887523da2b8454483a5025a234a179c17d02ba21d48f6868f06f258540b482f330862b5c0cf854b035a204c23a8ad2874b269c39b8ad5025e5602179c38702fa4bbc0ae831f10ea47b41bc816905e65e241d28ad702fa20d434786530c7e162c28085492996152c56a8e9b15a50de61c3817d25de057418f8a890ca60bdc6248ad7078a04b41e3837915625c2c0c48813023e58521bcc17d106a0de41bb88130976152c56943c78ac61c142c343c582fa194c6248ad7134e0cba108c55515ad05f610881471fb62b7c570817d15820dfc3e9874f078a4b9455843c595be2b840be91b106fe1f4c3a7919715810ebe1ac868c84232a2456f95bb028d05f65448adf02fa08d40fe82111562539c570421195be05f4544823503fa02bc45e8a9e82fb08440be432f8a922b52108c211028d05f60a3817d039508465708adf04221a4c54496cb14e20d3c8e691cf28862b54315854924e2))) (q (ReplayFast.packedGroup 6 0x1354847808909ee510c2ff81370422005c9bd865700a65f4c7918a7880c7043c0169231044a03141a984d5211e022427b802f0bfe04dc1088faf014a498c2ec8edc80a7043c1a984d50c82195c77882f305b1005e19386953082005c029877502aa14ac77080791535014e1be8327025a3b648b6805302e24222029c0a707a61dfc1ad8a06802f0df419385ff3022005c00280a7144e0f4c0da877d1f5e014c8b7401786fa60448b68ed902e2005a017c4d509ee04dc0628353044a423c918802d021e03a4a63802f26f6094a017c4d509ee0f0c918908f011204dc017899f07625e6c31a86572ba207d42ec85150ac6127403140e986a6008c12983b12f3618d47509801115502260448103035903169fa9231134e043c26a8653127e0ec409b8353044a423c016864101d25cd421982531cce532c40b80c4844b48c408784d50c82027487589a7027e04dc0d082250ca64fd428983b101d200dc73386770605018e2c18062844b48c40878225064a09e2112c9a7026e027409f806f0bfe48c408790eb0c824fd4388836904ae095416c803708e20894bb28efe86d348c408790eb134e1c445408137013a04fc03783530bfe068401684d5268a17e4acb96e511b6143ca0898ef0aca11da13cc9a7026e027409f806f0c820d4ca2185ff034248c408790eb09aa1a5413c93450bf2438cacb82b51df604a432b91fd070509e6320835328861a544d38137013a04fc037802d021e4b0412a839f08e209c4263823508dd018e0a380191aa23944737827900c50bce8fe859d05e50d7e934828881d30d4c9e38f15005b043c91893eb01d2135427c813727ea0f7c1eb93bf08d600b449440e986d21224918810f29c60d7c6e8941f256e252c9c980e8891f4bfc1484369891e0d4c2ff89a727ea0f7c1eb93bf026e0844016835f04aa4adc1b485f9094a47acc2081a12689005e1be8016891f12241e8448d8a9e2fea244d3f52462043c26a801f0ca6269c49f8421063e19c2242c35d20e111ae01a83698bfe1674242402d8bfe00b404f80e329c60da4235448584aa11aa129c03711c6094a233d68d042d0c0ea6590e2821f135419782d105a6269c7a3810f014224e401b83b931da55ea180c1d70e4d043e197863905a20b4c4d38f4708e204b416782c50bfe196c1a984d50be617e404f8251006e4fd41e183b107ae63ac3e095230a2612ac0ac830306023c740588477098e043c23390051c7a051c0249675052e1c4a087c5ff0c7217cc2fc8f1d04e2043a23bc55d11fd043e2639539021d11c62ff81f90bf2027c01b83d9283507e605081f888df17fc34a8e6f27ce17848c3446b8bea42cc2fc4467aaee5a2c044432f865e269a219c909006d0cbe09b865b0bfe0d4c26a864106ce5594c708072863b108cc454319a5e20e9a189cde10d010bf632b93ca85871bbc0cc95c6847710cca0341e983d24af20fac92f0685077ec569153051107669b58cb4823f5a94b28404fa9e257c200fc01f104a013c9848d2d2619013e91f869129b20c7402781cb15c634b4355404f8ca619acac28f14803f007c412804e80a716542dd91e90be5013e34893691e2a16540e5835129b20c7491f8fb32f0e158cb0a8053009e132c08f92652c42041c195833d038300a42fd401f803e07040ec923f29b20c7434886530cd656140e58d2d062507660e086910ca619aca6c831d247e5614bc081ca803f007c0ec404f8ac60d44bc3961530b6132c056804e83b316a40e0c6910ca654ca00fc01f2a2653640ec923f063a56140e086910c7e077c5c288251b69077e2c8820922ae5cac3d08b350e564b0c2a88b2f2ac62cca0e0d4d9063a48fc1008b5f03be0b8c0e08a030b82281a0e0c12d0382072a0efcb5f04021ca43cf91551406319c0978c810c0a11620ecd23f29b20c74a89958502b5060e2a78c5c82b762bc0e5401f8de21a44329866b29b216a42ee831d014e007c0c181df03b220941a8923f042608ec0fa815b11ca4dac67b415ba9b2084c18e923f21fe4c2c98d8163298a056c4d3935b086908ee21483fd21fe47ac78241f584264f3c22a893f29321384c548435058643fa0efc6910ca619aca6c831d247e4decc578fb32f0e15740e085dd0426159483c8425065e077c49f962121fe18dc37041d9830620942d4801f0d22194c335923f0c0a2ef4600822303b20404258911d098e10ac9fa911705fa30920c1d4d90d22194c335831d014e48fc0c18605177a076408085270a3a2fcc0fa8c0c83b362bc61285af1659060ea6c88250d22194c335831d014e060c0e081010a3a153c4d38bf483830d44a6c831d247e5e1c0d5907921d6058a0c1d4d9104a076411185a9003e1a44329866b063a029c91f81c126f662bc7d99787063217741098565097a08ec9bf82a70305070632980a70202149c28e854f17ea2f940e093f483b31a44329866b29b20c74053923f177a192c0ec81010a4e14745d781f5176508ee83b81711d7907d69fa84d509f207062108454803f1a44329866b247e18fc3eb91b9047208ec00f802d006a07d407890cf0381117688c949488b35edc30c445589aa24fa21dd2c3040510e66b9854b1b4510be3a487b52ed90b2e05382cb040610bc00284b50396186c4d384d509ee1edc09683c328e22852217c2cb0406153c0e593bf14190fee2b9933287bb) (q (ReplayFast.packedGroup 6 0x192c326904d06fa074c1c082af2096411417b800d1fe5004608d82690236068c04b8011033e41f417c88eb03ae20041e2837d11760d7489a43c5863644ba1dfc88b245a0e2e100882e85f3025c0cf801105f2024c7ba81a11f9a0e2c4d38915077e0df445f836122690efe1e2888b025e20121c5c11b033e0be4049809700223dd40d0907d06660cfe1ac83be8667025404b886d10c2217c44081d72fd61fcc32683c510b9067e08d819f067e0ccc101855511ea153c22488ee8667046c134811b033e0cfc04a809706661cd43a4838a877f025404b83330e721c7c049826a871715542b9854f0716243c2248918867f025404980971102241ca3b8332833f004417c83030d06082c08d8685077e0cfc0cf886106b2217a1dfc35d06c223aa19fc8bf06b222ea0cfc11b04d2067c19f882f06b220b219fc093012e0cfc47582cb03ae3d1219fc095012e392454e888a8607046c0d141a5916a2a7442b41a38126025c440890707b622d2008c2f9023617ac2f88303002209a40d186a722c606942f5863f0d0217c4353866922be42442c091848347046c181809305763e12008c3030be217bc17c84991096024c7cf811b23a6068c7ce8011098e0efc2674011812610b4212801107d90c0e2f8811b0bde474c17c830307be0cfc0d1c11b04d2064c958842d07da18140d1442d8ca255f219fcf930be217bc31f842d1f2617c431f93750ca60cfa216c6c528de53721efc3df02360aec08d8269012610b42ba8f82885b024c7c043df8be217ac08d884b04d21a9c1ef90850aea420a1efc5eb0be21a9c2bb90848607046c2f7826907be212c18185790aee46ca1efc093023609a42f78f4f0bde024c2bb8f9a877f03743629122860742942ba90a885f30be42f782f90236025404985eb0be20c0c79e86a720ad0c0e18180950126212c7988f3b0aee0daa181c09506060dac82180950aee41821b5c11b04d10c0e17c85f1023609a42bc84b106d60c0c498890f0aaa1b1448c436b90c62204362855510cd0c0e049809706050be604a80971e9a4144425904f023615c4134c0950126025c48e898d040e21b4a3b9474841706841b541a38a8e25ea0cfc093012e0c6c7b5416391d647e444541218a9e243a08dc0c50395032605880b7017a07bc0c8819504ae3724090846b042250a2000d8af000100467b38f9f0b563e52000c24b102600442378269098a494c347856d0b1654a40b1811b034200040288431085a47d4335817b0c6655ea000c407000214e419583bf006a14d4aad811b0182024c04b82f90bd6179491396871ca63d447b68f770472082c7af40018002032404c80931f2e3d2c2cb8e5a82c70244347858b098a54a40e684bd0cfe03040058099012e06c4c33936d28fa0074010832b28160be412d8fcb1d8244e43699136802311bc1349615069a204c00881a3033e058c2188874833f0d3474f819e80230d3492984070ada11c40d3986726da51f401080111d3e1dda008c0c9012a026482f8fb120820044747416382fe058c1ef80a688e30fb404a8093012e3cd479c91d30bde3ccc7a085ab1e6e109479f446f8d1e541c134c471111609a442c9615069a11bc4434493a05a2212248c54b12b511c63478093012e11c422985511e2a2584432893b07925d12238c68f08e23c54248447188e21a3c31f93728923024c04b8951129a218c49a83cb2e8911e634797a888e30d3423897470aa63b6c04a809708f2218442f88810913217432697ea88f3024c04b83db08ef23ac45d95a1120d11c61a683df08e204bc1b48549019a23d2238c34d0126025c238886507b623ca238ce9f0d1e269c9fa81a7034616348ee8f3888df0254049809704d61c649568433a8ea22d21efc093012e1fcc40083dba8ee47e21c8c20110750c0e1359767071d092e00f830304965ecc3168a8112d615442a4895912ea0aaca2d43758bfe095c5bd43038606214a1b9d17f2d0a1c72181c87b132a025c3ce88ae8497092c181801f06df151c4ba4369a8c647e2181c01f13120c0c37782f2860726544578093012e24048fc87390e3e45fc13c887a85e7153c4ac424b803e26220fcc1cb002e06bc0fc818504962ce45b586490cc21f3c35294a90c35092e2a781af004e072c0fc818504f22d945998b790c9219843e487c70e6a1cb412582f30aa645e45bb42f3835e009c0c282791666192433087c723822d5c9c18b7e849714943248b57168a48944bf902d06ae247c12592cf185909e600b81ca83f3072c13c81af2462005c9fa93fb03f2269c1e1812d12ba2e9c59e89d91cda2ca213cc027035e072c00b93f527f60f0c4ae8b6084a700b40e541f9835e0e445cc41af839607e40d7826131fa0dbc12983c30a8e514460b4253830a63f445b864112ba30a42a38c1709ae08967938e9a83f306bcc7e92f2835f06bc0fc93f3046907e60fc81af004e5b2c13081cb06de02bc1bf87c723821f3c35285471bb2344ca1f83db182507e60e597f301a106be0e581f92d9608940d7888d0a8e03445ec4225ad964e6c0fcc6450cc21f4c3a787cf0d4a5b2cbb68100836b17f423c8481017207e20aac65d002903a61b983748113027c05080e301ca53a2031c46b042d014e1d8969c805f153c51f401789aa13e40629231021e005c1928062802f043c0178641005a48c411280c506a6) (ReplayFast.packedGroup 6 0x51cc42c91f92ca6217c33083ed0c921654b51885c816b09ac048924700020f1c42c40ad8bfa110c05a85f2812302440088001070e055204cc63b058a0b7409694bf0a8a238a048c0170e6a024408d8099129a032c47985cb12c20264048894d02361f4c3a780ac8133024408d87d30e9e491c0d181fd037a030404c8ffd05c503060fe85cb0242172c2248735248e1e6c16d80c10c465d24a0d41bd8a921cd400883870349068e2a4873500220e1c0d181a5929e07bc47791f91121068e2a481a112e202b60008011015a465c0c241a180220e1c22480bd01ce0d4c0e383a527d9048639a8011012a025c219888682371c6c049811b02422194a8e883a8243046c38d8093012e04848bf951d104d048643188590a92219c39a91f90dde217a08dc71b0126025c09040918122046a090c26b10e1046e2a88960800700441c385ff04ae0b840f78002812315444b785510e6a00441c380950126025ca3a88f3092207bcacd8865025a575444b40118002024433080010c8a22d400086450c9223a408d81210021058e08781ca8243000432280af120d046e1b4800101221994096864509da269c4b740cba3f2225a060c8a523f223e2056c735013203048fc80ac81831cd447991f9013102b62a488f48123004404880ad0002009c3e4873523f203044b8873523f20004013924706a2237447c92290332203a060c5490a96151c4a888f912c226041a48693239d02b600080271149026644b8549113102463e4871b0126025c13587c90022024439a8099015e1f2405680170e6a47e447981cb0e6a47e42a488f500025ecc316862b120e49c42a888ee815b000400b88970a9222640e597b30c5a18ac45a92710aa2224204cc001039e217c8fc885881231f2439a88a523f202bc47c4011911600444308093012e02643e4871b071609b2008c011000202643e391c1126202b473a8355238652d404840ad81321f2439a8162813300041bf89308023222c45f809910c200444904099800222fc32486610f921cd40b181ef1232152400b89148023024c04b837280170a1476d80a680075764b1740018002000c4ba800b0a9225ac38e93f5134e0f0c4ca974f115d000e005871f0e9a1c64956824b000224ac0018095012e26aca3a8901033625642a8896b2c821c52005c001001651cc43d400b849600440f78001001625d2048c7fd07d900460008353049624ac048809901262404005897513560d640088959017a11240938f9126b23ce2008c001002e15444b5400b8002152400b896a800700044c4836f04960004001887b001607bc480400d8276072a005c001115e000c43d898906d204b44c282f2800700044c4836f0002025404b88af00062404916820110a5000e000898903f60bca000c24b0002000c008811b0016263443688d502020d741638eef1081002e08d80110242000c2a38867119e226400582c71dde20f2005c8cf06ba25ea001c1cb134e046c00680030016096c04c8093015a0aec7bf40ad812a02640d092f520a9002e006800304ba02442f883cf2d0d000e00682cf02420d34060800b0126025c1a3834103460bdc00181a11ede3cac7a28f2d1eea3ba47b940038236084c006834d059e0d040d182f5068e065432a863f0122000c03790490395000e006834d059e0d0408d812103460bdc17a831b2c7a5a540498097015a3cac7a880930006025c7a2815f008102b618d865505ca030406580910132025c9b580b9015a03cc91183ed034a3f2c83d90f11d82268c85b41a5a3d2129494080970b622054752906502d63eea0d1c2cf069a0d1c049809704163daa090c00d0332046c377834d0c7e068c32a82cf116604841a382f504ba566c91381a5037a21042a78836837b18fc04a8099012606f43348681057617ac76741bdb1e209a40de41a5869a0b0a0d1c00d0122072c0cfc1992bbe0d3426b8715211e37446974121859e0d3404880950132066482c834704ba17c43a28f008023247400680110a8e2462008c91d0dde0482006c1a30236025404b800d033e025404b81a5110100360088655001a046c04c80970406217c103835504ca44ac8e9830d03ee524c8a042658126025c18d82cb110e20b40eb820104ca0e3a103c09501320a8482c831b040e4102150c099012e0a84975962b22490a8604c916906364264103c1d705950046006811b0132024c04b837d0022081c48388bb06ba44cc7c8914b04d30a8497a42078236003400880950126025c103888111d20d5ca3b8330840f046c0068011012a024c04b94750e721c7c134826b040d09a62a98095012e51d439c871f28e621b42a3941d10cd004604a88eb1262247445f8361257e1cec3f28547246a607c48c400d812a00442a98303001a09a447588bf257e4b7c09e4269823600442a98303001a081c19f8476840f025404b848910bd003618180110aa6046c04a81a3001a217c42c896506d204b419941a3823621844758095012e0efa006c303012a025c0068207033f51d439a887e801b0c0c08d800d23a6004477d8095033e1d2419f8389252e0d54400831b174a414c0fb9492833f024c04b871b04d5003608d81a30236025404b800d10c20efc475400d80223bec04a809706d600340cf837d11760d74826419f812a025c825831b0596075c81f400d8aa6025404b97eb06b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2d6430c87b509fe2f5a131ccfb04c633fc680826519fa30fc32486610f9e1a945eb98fd16b22b14c838c8d04ae08a2132cc3f0c9219843e787a3173e2b12131c26319fa494c0e5426399f630fc5eb972b1589081e562891319f503c6330864706fe098c08780f1174e30a4c7e8dba81e3098c9fa83c3134e04b408786610c4218741bf80f11746167c3d0872b021e0b7459640f184c619941bf80f1277e48c410398fd2ade051a103c0a70a562fca078c263040e0dfc13280f12f2e63f42a58d7484cb502ca0c96a0841714ac2a592311481081e131810f06fe081c1328263021e19941bf85250a52082c1b289dd035e2982132c263021e1984323837f174e06bc6dd42638cc2191c332837f04ca098ca01426583960dfc13280f10a9209a2135c3ff0c5a0bb4c75911932a509a66c88af931f23032132c66506fe55d4a0c8d3484c71984323866506fe50346ca95750a9203c212cd41323e5092e26f83b931d5082e0a381af16e5081e6428db0808f19048fe9769244e13ea000c001008d07de00085a283e7000493e41f180024a7a06ac00101a9077e000929083af000436741bd80024a8a0d4c38919c9069610480488347439c0ef41a1b21209da0cec94b269a59520c0c3c91d5904865ad97211719046e92b801f063d044e8d08b0081974b644d0408f9b42494c6cc40679606019c5ca80cb1b56369460b801f1a1603c463995092cee1ca41aa83570d4a3314556861880cf032c6d5801f1a16044c6cf80671a7a023c6d28c1701e231cc1638e89041e5944b648da92f6a1ca4923835526d2331438f87490cf2099c94b824714aa0d0431d943c8227032c6d580671a7a494c6d48da5182e03c463982c712262c0a047cd83011e3692078c0cb1b5603c400f8d0a81e3305c0658dab00ce34f40788da91b4a023c2c88d831606455c3e1879b025a1ed43f4861b1dee5ab2078cda500ce34f40658dab24a6367c2eb855914aa075c60b838716060e3c104874913424ccc12c84ad2c125ab2065cc1701963692033cb0300ce36ac6d298f9182d019e581806714aa01e40898da480cf18fc581801f1a16046c63980f10d1e369460b806704125ed41f28cc51d3a359a078c01f1a16046c639863f01e2101c6cf84b5024206048b0915d0cd2131c6d291d900cd06066cf84b5003e342c0788407260e4c5496a856b07f646ba090d14525aa460a08dc01f01e2101c76d831b228a367c96a8f0c8227092460b40f7869a5852078c0f701e236ac28f840c81e303dc58180f118e636940478d83182e0b1c4d393f5025a0f0c14b40f18c7e25f476d80f081ef2c0c2038a552f5e01e429585271b0636ac6cf801f1b4a4bbc581831f021e305c1278b9481e315646cf8519289a360a033cc17058e0e1c5ca820f16060aec109821f00ce431a047c08f1b56305c065d8f91605023e60b808f1606139c10480cb039613c492987d91b51023e2738d3d0796023c1078b950a9a62bc6cf408f8c7e1fb404740cb8c7e4684047ccc503965a2434795628117380c1318e1880a3448413190ba8027004c08491468027032c0458051269e00e404792d3002646247c79147231605748498181037615dc0a89415118e60fa065c08b00a2023c065877122f9032e9a798d7011601447ee917521ae4624277840b09fa01245f380c18412051a009c08b00a24b4c0d480f1011601447ee98d722ea006c9698f8f018245f40099187016a12648c5918108b6032c35e938b2125032e94e95932311004ec6b9175011601447ee808f02ba4b4c7c7840900264622060c48322ea3e3c250849b2302461c8bd83ad223e1ae43a8843c816b1274b41409786a20dc40c8819d035606b4bb994bd2551024e326949a80230d3c3498010805f297c5338093005e28fa04ac5fd012d00be2fe802f144e207c04a864123aa296c2a38a53012f11249df8113032e135c0f883d92b7e39948d68a5d03ee07ca04ac02f144e0d442fe881f1492072c2a4869314a6475c90e819b0892516c40486c903e64b44155833b01e5024e0178a27103e114c04985ff293e02542ca854f14b60f94bc98551146e2924a2984d70659025604985ff13b609dc2e089c2812700bc513854f0aa2296c07b8a48805f00bcbc980930596299c05383590efa276cc0689c2812700bc52980930a922922049c02f14a6024c2a38a5a8127005ca4f80a7103e299cb3c8a05115a0b3c2fe834d103e58f4b4a834709760654b5886b4805f299c04983d32f12296c04983d303f600ba049c9c3014e254c52f40918b2a07ca026c2050e9e1c84972838904ce49441654011a78e02f4c2b400380d2019412140018002000c3e4837f1336215cc7c88b48007024c0488001016a07f404b809500060dfc167832f12dd000e05a81fd012602542df8dc9012e032c05b80c100220e1c0f7846b0696095c0018603054e579c31c822711b62324026896e819700441c385ce812b1cd400880950196046c24988868237032c0488735000247e4c6e88ba819702d40fe80970126024439a800106fe032c8fc89068197043c44b40c1812600043248017119102d6048924700020dfc33091bd1169025e2a480930122000404b81a106fe25ea04bc54901261cd400883870aa20692049c71b0126025c05a80c1019621941c88896819703042a8811a8183024439a871b0002) (q (ReplayFast.packedGroup 6 0x38320d2c2230c0a2c3a0cfc605190105ae7238407077219ec17281111bb603ec1738e0d028e373ccc98423326212043b9414783c608fc9f793fe819b128425183f11c8616ac70b91b905f638da060c62b0cf618a431684c1154e4cf42f940a58c5619ecb7286290c5a0294727861512ce4cf2052c5910c8e18ac320867b2dca56ac04280a52ca61f243cd80c10c0a262caf88c0d1aba12b41e184ff090209d45c540c18c82634c0029919039502962a880a50f920a82052c67b0c56180c2f986472dca56ac3cd80a504c209d41388ddb1c1a0114a6b8e1700d20a742d58e43094218144c595f1095a40541e181b30902664cb738aec814b1e6c302818b0f310216315867b0109012612896e52689004630080bd088a0f5423f4005814a0044002868f009203040a384030f6a5ea2052cbf3002202945d7801f17a6004400280b78d1e14f42c540a5814a004400280cd1685029600880b717de0014347888f0c7e3c5426a8224800b029400281cb016e2fbc008863f09aa3c9c4478e9b1f45029600280b70022067c052923f19c5029605280110c7e00140d28f270396067c486816b0a9e3a6c66c41a589aa072a0cfc1a5009205ac0a3817d880610ba0b5c14700920014080816b19be351405b8d410396254c11782cf1de105ae00282e502d50016052814702fa00140d4826317a630ec66f8ce7033e32240fb82950e46594400b8b54833f05f400281a904c6243466f819f03ef151c66e41a990a200160d48bf318aa35140fb822d2c9e491c0e585470e92019c26b943d000a48cc1aa88f121a908b60d48bf3034b06940a341f7835235142a78d2a835307dc0d4835d0022072c08082c7018a2dac777804883ef06a41ae95a107121d3435281c58ae2186a0d4c279189a2cc40a38285175d05f605b8d4f18a235040a380a519c6072c00b835d016e2dbc2a38d3909ae2fbca1e82c7041e0c04002416b802248fc62640b78022007c0fb81c50352339c0d4822d19460b3c5b98bf3016e0124100816b0c32180c0be87291032051a0bec20105c605f40a3416b84021ed43db87bd248e1c243a7838f07120d540b5422d83522fcc02491a9028d07160d48c55009206a45f98b5f16e506a6008801f038a08b45d781a9163a2f4cacf83551cea187a116c049028e18145cf87a50f6e18620fbc0110c7e5204008868f04f1071602486050c321ed43cd9199028d05ae00882e3048205ac12241a9809217040a3417da2aa1e8439596d7058a00441f9824f1dfa0ab41aa816b82d608745d28004816f02dc0be8677002218fcab140b7816e2f94447817d0cfe3ca42a893c317cd05f62ff80b7163a05f40248147016e08145e08bf325ca17f43a4846517c905f60528bd3016f051c2ff80b716e602946738011050a13fc6a280d98f6a11e205bc0a5016e03642fe8cd881b317fc06c80b70bfa2d9206cc2df016e182c30485fd041e17fc0528933050a13fc024821305761d24127838f0712431c0b881b903ed02de2ff84050426012405282bb08061ed430d846308ae117c7a990c31dea42fa058c6771e29029600f8010803302c405b8e75059e486ca2e92cb032a01ba008c011028e006405281cb111e2fcc0808fa30a8e03445f440198022006407887cf0d4a051c06c81cf00921784c7c8bf327322fbc32c859502fa47cc30c86030b9905f62ff920d150218b45f38b4324e24eca06cc011003203c43e9874f01b205f45f98bd30c3e0e220bec011014a051a06cc01100320364008801901e21f243cd822d028d036616780f10fa61d3c0a380d904da2f9cc7e8f2f16cd036616780f10fa61d3c0a385492f122d0c66e98fd1e5e2da2052d8f902f9025e1ac943280232fc404b8011002e1d4a008c0971a520044096854b0ea651b469d401180222dc404b8d292e120b8c2a58729248e34ec38f874904ce06a4354824706aa0bba04bc0971942004405281ef014a34ec2a480171a650296008804a812f35440088ce506b21df41978b70802300446a189490a8e153c0e58d3b012a34a2008cbf10ada025c6508147014a354402485e12342082496187290e3e1a940088b710c3209bc30d860903b900463498a8129020ae471b8e0d062e004204bcbf101b22dc404b8d5106aa02bc6298693028e594439191c1308a48d206cc0d9015e0d445f881470d26012419285e104120e9c86b8e3704fa483206cc0af18a6025c6a88355129207145b8804901b209dc1ba8595259507169188d33015e314c1a88bf1038a05f204bc2b1009248c4699865f015e314c349809706a22fc44a481c516e242c44a541c5838a028c2a481ad033234ea158c2b1015e0c92197d80d02f90cb61a9873e8607027c05093dc85ab0b54995414d8426053217cccc10a9232da17bc3510b6e235a179c5b108760402161c2a72dc50abe4d393ac8557197464b42a181e25712142c4ff085d09b667d8bd704d242d467f426982b60a1467d8b5904da33f41038ac5057608145eb8213134213fc85d85d70e0e0c6c1348cda850b33ec5ac97ab19fd09b667d8d010c0a18643da879b17ae46645624207987e2f5c1638263040e33f2132c34d25f9098e1318cdb187e099467f864919f6061467484af1315099613281ca84d35d5c50f4265b15e33ec562826319b62d6410283e519d217f413286033212091c3ce8bd684cb) (ReplayFast.packedGroup 6 0x10400080ab014a379a055c0011bbe00041768e26814b19040bb845c80d337940028dcf0036392a025c641083e4d7a022c061000219f4320867b04263ffc10b83eb08e6123a020c0011c35006e20c8e408003011400d804b008201a431480ab014a055c0ac815305ca0e1c00085a90c5618fc320867b0c5a03d4b019607054e4d342f0840701f6042417680c71bde37740b897272fa200bc18a8234818f00fc0638df11c2605c40dc8946818f078c11f83f9018e03f494d8df8821337f470a8e391c1603f414d814681f744a44a5821281eb0114000863f3219011602080690c5202940a980010c5619d431f86412a221744283858b148a392a00dc04100d218a40528153000218ac33a863f0c82006ca8880450ba1006e02080a502a6000433a863f0c82006c1ff80458a0e62ec2c58a451b99006e020862f00d218a4055830d014a0564000862b0c7e18b4b019607054e4d342f08045021206fc00d9992808b01a431580012c060a9c02080a502ae05640a9867d0c8237341768dc12fa2539402284348157029402583950156371c084995e81570104025836d072a02940ab81531bea18fc3208e35329e05c4b93802f0a360bda052c0690082012c00086290c5e0c441ca991080d3000431680690b86397402083050cfa012c33a82fb074101a6020821d05ca012c1c3863f1c6e0e5418b82fb1c7638046f681b900d200bc043814b01e21b7c3e786f70e16051412140698cfa19d433d816502be373c9ed82188083010403482130096000431f86410156053c8f980270abe0294a0981ca815703d470240a58c7e00142f080a4808301a4109804b0c7e19041928e05029e0104013855f0a4638d2034c04b000219f432082b700d202ac0ec862d0d9605e4caf40ab80d2012c15b82b526f6190405580ef1332072a055c0690156012c15b82b526f6000433e86750c7e18b44a593d5064a00bc6e383a11bea4fa40b28de880d302ac02582b726f6000431f85e11c6e0c9407d894b02a2649c2678e471cde043420080690cf62d32086c0050c5618a408685d081f70004314867b24ed02ae025937b000218a431f867b0156178407d9277129504367f68dc281f71904c9381ca8157012c000867d0cea18fc31683ff01564f541929801074102ae02582b7004e0ad49bd863f0c822664055832514ae38d2055c04b056e02ac11a937b021a62b440b40ab8096009c05580010c5618bc31f81fd06f61ee4c878603238603ec1aa8bb925420d845e540fb804e18bc8e194e706aa4a8445e8c368157012c07d8027184a3204aac804b26f602ac00082b501f6009c091894b0c5618fc11a8817315a643c02284a5038d048e3208d911ba2152403340fb8156012c9bd867d0cea18fc320867b1856365c58a8dbd041203ec71b8e050bc21ee488c810d005e52540978312821b012c000862b0c5218b49ea819c81f718fc6de8c2b162a08243208d97009602ac15b80010c5618bc33d862d072a0c9407a837b0f724a84c878cd70fda0f2c28193d5000903d631f862d1c1a1784365817732b502ae025937b000218ac31f867b261603d407d8c2b162a321c5d482c70f3a5944055821f048e1ca42f080750f3e17d41ff950d0246620a07dc63f1b7903d60138c810316030645e8c2480d300143208e8d1dbe05fa025c06901824c5433d867d225a4c1c31586750c825b948ac999326ba14140e58e9500950306983863f0642084c7028a01031a51e40c5835d1c5901a6314862f0c7e01a415282a31abd0216229938a80d30b94000863f002a4fb4160935d0f5a098407a8069010a00146f28e011c8e370c71b85c706520bd417d8e4f02ba38ec6f6848b053e077a042c5a90c7e1904316840707fe63ac19499491bae37d47198e31090e39646b183f71c5e37a43af81570d765f44145995080d318fc17285a90c8218b4025840707fe63ac194994900120fe4b08826b1c69012e31f801504c2190400285e11c6e391c6ed8dcf0652105c6e9815d1c825b9c33187b0808b18ac314812328d5000631f85db009638dc70083951c7606e431f800104ee18ac33d80ab04c20ad404280ef23d656ac5538e4f29ae04441738e171bb6383403485ab008a03e472183b90c0e0a7c077869f03ae114c3c884510a5e15a42ad8e4c810b012c00080ab056a38dc1ca80850c5618bc33e867b129656acc44941f02225522055c63f03c1012e31f9947260e0004025862b0c5218bc33d98a7046250ec9748d5e8003000415087d30e9e1f3c35287c90e6a18ac33d96e52b5603040888ddb019a15b4a6b8e170c32186c245810d015603ec5948a95040a06a207dc001185203040668e370c5619ecb7295ab29ae19d41388257179a4b945ef8027062e08d454a950705265b9a055c0fb09160a7427f855101561af435c86c30e021dac3bd860f096e1914a7b82092afd0436a6b8e17048e19046ca8c092d962e1c13a827104ae376c7068cb901f6078c104942f2752637c93640cd8c82072a060c0010c5618b415087cf0d4a03046d6854721da36847328d7081830214000862b0cf65b943208d8d32320014052c51f1c950006052862b0cf65b94ad58085018217bc72780cd29ae385c14e85ab1c8623f41dc816b021a26a4c9591e10366392c6e78e010c0e00020b5c5ef1c9e16ac721829d02d606940cf41a985ce))) (q (ReplayFast.packedGroup 6 0x1b40338afd04025fa466082cf00fb165480581ca80db012c76d856d00ce09841c38a4f057601f4002808f15fa084c302806d0402431c0b6845880fb012c76d8a4f0d1e09842038a2515fa084c43c406983fa00fe751803e8097028c03480ab07de3afc33086030fa61d3c03e80672732012c97280b9156e22e457f40b98146019c9cc83ef1d7e180cc7c80b91172304a05cc0a303f20fbc33087cf0e16000c3e9874f25ca3afc30587c72382262c245856d030a30cc653835d270612cc1c681bb01a9012e051806700962b1c68388b9191e641c5ec40ab80d231bc05198dd0fa631bc0258d051fc6019a034c04b00fa01a405180f10fa61d3c682838906aa39d4660835900cd01f6025801480d3012c00a806903fa012c19b801700fa0824b39407d95ca15445774069814603c43e786a50e161f243cd804b002a17fc034807d18262a3c32c85950c32186c12086030b4e12b410e85f30baa0f0caee91e880fb56ec0514069814637dc078404b814602ac033804b00d229dcb658a8e80d3000405180ab039e5ecc55b80a30156009c07887c90e6a019c54780b90efe07f4096807d2c75012e0638001014602ac03381cf23e617f48ea81af00d2012a063c0012f6609e205cc0a300ce2a3ca738ab68157000405597b3000202ac34980a300ce19141a896d50c0618144c58da126e612b42ca823528ca497c9c4989f25ee17ea055c0ab198202e40578c6f171e2bf405180670c8a19843e492472da2304205cc0ab198202bc6378c110146019c32286610f92491cb2288928157304457e80a300ce02ac5c7820129cd02ae03380a306fe1dfca7387c9025a07f439a807d293901161bf87c90e6a53ac02298de8147028c6c080ab002e2e4a055c0ab18e2031c0518d81182a368c6b296512e521ca413b879f01724fac00240b9879256c2055c0ab015e02e400a40c7814648c46c040ab814602ac60a8cc30592028c6c08d650a9e5aec6d189771726083c063800500ce0b6c391924723821cb49568749019a31c4580891325ca09dc68486931f665e1c85881e5098a03a2066c64d06c204f495f8689092e0baa063cc151b462e4c1078cc3014635941e487ec8173028c055c0171b01028e0518da2815312e480b40a381521ed405190b90f6a019c05c85fd015502e65c98247182a1e7458040a38786028c66181131829028e3da8977069a020433b80cd018e028c05c80bd08da2e4c07a8ab327ba238c4ea821081eb0f0c12397451829031e06680f5010219dc1a6897708fa03eca9080c704b6582c07940fb888e020433b806712ee03ec12e80aa81f70d3407d8695239235f490f40fb869a49540ca955d036103d61e18067095a477430b896d0c06003c13b40cd80ce42e45c980c704ba186430186051dd609dc0678f17010219dc4bb810b249a034c90d8355125e31c468496c91829031e040867700ce02ae30c86030c0a0682054cc1500c22c02052cffd0669022e1e58fea81030004ab1407f87960012036c06d011d01a6c838b4880cb000474e40618412100a025cb23035e3042022c603026101061028244807f095c2ff834b068a00f606485be8073165436d948a804b36b40d78b988003000433e864103b200e401280010c5218b46c48001008205ec98c4039804a000433a8039086216340664039800219f432081d9000205e471b402580024b4c00080412622000433e8641022d006e20a80048003009400d80010c7e02942d4803f008a371470c8e0f12be1a8494286ad0072101c2f08e288073000432093ff00fe02047018039007a057488c81411bbd011601f867b000219f4012804504260a347ff80a5003618fc3208e251b8a38647078e1b12be38a42f0804b1c3e02f4cab404b8b52000431f83ff1c42121c18494230eca0574935832505ca420201fc01b000200fc10981eb25f2098410b806100ba38946e28dd51c3e377c2308417118605bc713403f800238a40008e03004a383c0f18dc5007e006c4af8e250c7e011405285a90bc2101c9ff86ad250a08ac72285bb241e3882022c0011b8a380c11f8e0e804b000431f80250bb638a2012c5a90036000433e867b1c5238946e285c30b7a03fc7108e2b0822012c0348dd500ca0a24c568e1b004a0bec70e8de7053e070c0f89037008a387a032c001003616a46e28e290b8638842de8e2b1c4a01a46ea804b1c06456c315867b0316386c0328e1f32aa17ca032c06501fe000431f830928464a740ae832505ea0bec3058e1d1bce070c0de4069800238a471280ff0096380c01f84110cfa19d431f867b01460a4400a814f046a114c034808b063262b2034c0a90e821af2025c0010c7e04ac0f482131c3e3754130823a808b6554711401b808a006c0008e02803700046e2801b0002388402580ab085601a2055c0a50036012c0638001086e387c01f84070b5200041d580ab047e383c2de8e2b092a0fd43b386b701e902ae01f84070b52000407d86ad0eba4a141fa80ab092a383c2de8e2a81f7101c00080f5a4ea37ca063c0011c4d02ae0f195788097006c31f8f250002371400280010826388200dc0a5003618fc9d7401b9b9e392c1ff867d0cea19ec002801b0096017c1768218814b00043d48e2880d300047144045808a01a400080a5084a38a2052c069086e01a431f862d0bb602940a186ca814b) (q (ReplayFast.packedGroup 6 0x9428f8c670c9201a445e402580ee1f4c0128c671fc63642012c1ef00cd004e002803900260094013804d190229844828d90809b00040138351009a291c2a88a3d03961a4c9b9404d804e4eb4026802b0a92319c7f4812d039600040138c6706a201dc3e487350d2606ac0c492bf05f254fc2fe8d0c809b009c03b87c90f8e1cb48e087350a5e072c2b6804d18ce0b1c7f480cd025a566c65b404d8c8a009c03b87c9248e07fcb0c8551186e066c62e4025802600e40138005004a14ac1578a03025a0d6a012c025010a00e49e28693004e00ac2a58c5d06a2473a012c027010a5abc0138013010a00acb1980770f9200942a387351b62080c4c892be804b009c01c804d002602140159633011604b403b87c9248e151c4c18db109fa5274a5f809907c23bc4132802506aa3aaa045cfe9004e5aba042c027002600e4696963300ee1f249239693258e3fa461b802718ea07ec0c14077a47a46fa009d231009a021401c865d000a1784009802701160dfc3e4871b0c8a084c0ae80a911b22cec0c68c67155259fc75f8eaf20de147c03b82990c12395c2a681f2815300041a8835b025a06c40e591d508ea5e1a045cc81031622f2042c04d23e501d62a3802a809b012c013865d009a08d403a83252c66171400b800507c6131ca594075a46201b602581ca80cf1524015404d8096013482d81ca809b012c013865d2c661784155404b80025eca01cc027000a00e4603851f0086040425a909e808700041a8869328864dcc8f94039804e19742f08c25008604047d985532a8257e43018c21087e00e41f34043804e309445385470056034424640138cba0134025815d25a662fc0098179008501360bd85e10025012e01380050a4a012c096817b02ea4cd4bc38c7506b60402025c00500ea269c000851f004e072c5798c0718ce1a4c1638667043e2e12021c3871f3240f47f890a7008603e40db82bf03b6098437a91f30d760212015c00100560014036804d1a0a012c0338269015212bc25a8ceb1a061a3cab18c8f29022d6c0458bd880cf01b403340a980da0134682804b00560014054826907962b1c5ec82092e7102a6036804d009603149fa89a717b22d6c1e1842680db007c0254067809a2f649fa8017134e0f0c5ad812d22363412015c001009a012c00f891b1a0a01b456380671a0e175c92983ff046615646818bd9005609a4510812f041214747f8949521d1019e025804d003e34140368ac700ce17045ad810f02b501b6025804d003e34140338c410c9a01b40558601017a02dc6838605041a0f0caee80a9095a27dc1aa8361191e4ad48f582e0816f01b405580bd0c020d4c025801f0bae165419b9511009245ca055c04b003e013468280ab1a0633ac258806700da031413483cd12da341c2eb8c410c9a1654b09846b2a22180c30992cd13ee45cc1b08dc9191d02ae02598af00db012c00f804d1a0a019c5ad806d1a0e1704563406da4a64fec0e5404d809a3044026806d176a226c0338387015618643da87b30f7a1e6c8e0874f25ca2f1c16780b70202030c15d821325b2032c2da90cb0b66402cb8c40c3869a17fc12b8e7500324fe414740b7800201340258067015618643de874f25ca2f1c347956317ee62bc0268a8f015618643da8b2325b21192055c001009a2a3c0368bb50096019c1c38605182602ac2eb8005016e1a3c76d948101860aec10992d900f2035205bc04b009a019c3028c130156175c002859500da2ed408084b50a9a186c60187bd0e9e4b94b518bc68157013402580670c0a304c3018a8f00da2ed444d83873126087406598af020202ac00282332e3102ae02584b50c361edc2ac87092d8a030a036c067009a01b45918a8f011f0d746bd95a10c120e243a4871b2a3a1d34352874b0e121e6c0e2950d2e7a010420b81dc80db012c062800100960fa40e5404d8096019c03680b700ae0132036c04b009a01b476d805680db012c0368aa5011e204c25680a380c254aa047c06d154a08240be8c6c80db0134918806d00ce072c05b804a809b02ac2b681cb01460134055808f00cd028e03680ab050a028a055c0ab00da019c05182c706ba3bbc57e80ab8156028c1078261070e03a410982bb063e42ea074c04b0146083c130804d070e1954c048213057613fc8638749071e05c406ac81320f23a9a055c0a3041e019cb3c8c6d2fd208bc1a682cf15f61e7403082470e9259041a040a3814609e4055406d80da31ba063c0190b7d02e6293800481570004025865301460e1c0908b8d10d2019c026854d1702269c26a93f5025a017c09b8e6d2b022cdc5a482cf00e5028e0518b8f00ce01341c380ab17224b641098a7705761f643c98249218e04b47d240ab81462e3c025804d24a6001413f8a76814762bc025408f8fce39b2026c067149e023c4e980a31476012c10780872fd259e416589ff069a0b3c02687a10a9e4664bbe8a4d14a2494c00240a3811e274c02585fd014603dc05540a3949a028c52740ab85960d64c0680868147023c4e9820f0145023e025826106a6019c0478a3b017a180439f8a4f059603dc52685bf03fa028e0be8086811f274c229801714761544521406d811e01b45c780670146005c68640a386a6012c347873f00ca3302047c06d04f22e3a036c06700da36640478da115fa18141ee8618811f) (ReplayFast.packedGroup 6 0xcdc0ab415b82ae04ec0b1818480233d840088255032e00da02ec15b030a03c43e4879b02ae18041a980bd066e07f45a385a70b1e0f0c02495dd130a4fb402e930082b7061407887cf0d4a1f243cd8157027602f40ad815d075254947fd8c2882bb01d4080415b82ae04ec080807502ae04ec300808901a2072a0acc35101ed055e0aa802701e21f243cd81570b4e0f0c2d0858f23e61f3c352815900561b147fb921882b3055401391f30bfa02bc07887c9248e151c01f82f282af055401391f302ae03c43e391c10f9e1a943e4924724e64e6405785fd14fa05648e999090122180c01585470c2e578c17984ad0aa651920acc15702aa009c939939914fa165407887cf0d4a1974269861882af05548f981af0bfa00fa022c2e5004e192432e80150cc217fc3e487d30f361d3c0ab82ff02b207f43cc990317be01145f1415985ca197401382ff059a192433087d30e9e1f1c39687cf0f460c841be990317c62eb4a758b9f05d2180c5ef821d02b2642a0abc64905ca009c33087c9029601845df414bb1ba1f2c1728027070a197400a814b05ca19741c3832106fa1924330948f0f922afc5e881e719a5052e172865d070e0c843db85ff0c92176c33087d30296055c0ae815b315a08a20aecfe3157e0824669415b85ca0e1c190837d17a22a141ae822902b344ecb3a82510f59055e172838706fa433445e84848297192433087c90f360b9432e838706420df43f087b703fa22f45e58bd1178652ac2d0835d0c36118427992f91f11051e63e8d151fc636ea0a1c02b0a963434b39854931f22b8a060c0c11901025604a802b0286345cb5b86930a92363c9fa858d0226052a0a1c0950056050c1c38014812b056461180951a2e36f40ab8cd12b121df40a34157af12055a0a3cba1012a345c611835905923bbc5864095812a0e1c0a340959b5e5d7c4cb80952ef5051e68b869306a2056c07b8d730ada15440a3415b9a2e1a4c1a880f708710566bbd8d730a9615440158147828e363a0abcdaf2ef61bbcb5b4143802e050a0a8c54b0055052e2a58d72828f36bc6de84d728da638c0968c23028e1c8c9638cd1069a0664a7082d511b5051e61192ad2f1261042ae8cd103123eccc148d16828b066412b81ef2552531c48b892e828715246c7413b8c020212099c2bd003e1782098c2a9086a0012095c1672585048e459802a800300041af41218002520208ec0010505045e0008366822700040b0410d8002510a085c0010705042600091e480e7000403940fd8002480207dc001234903e6000936481ef00049b940f580023be2074c0011e11035600093b0819b00041c940cb8002264a064c0012cb5031600098ca816f00048ec40ab80025f8a054c0012a750266000811c8117000446640858002483203bc0010d0101a6000863c80b759842af404d8002196cbfe863c807f00048ea403986fe0bc43304013804a07e400280130cba00e402d818507c601a401f83cb0aa21524042802a807f0014012806906fe1f1c8e087c90e6a1e6c3228185002600e4026808b00ee2ecc4658c570bfe634cadd83af03fa00fc618408b80d2211402640698072009402d818507c6004c026886b0cca1f243e9874f00d231ac6068d5d31fa152c5c5802b03de640c65e4069a48e15446308a412c32300202dc039009a0014012801300b604b404c8185015201a40458076815306141bf87d30e9e02a4bc68076815321140454099800200e40098025000a013402d81390bfe04cc108812d030a02a41bf87c90f8e1f4c3cd924723821d3c04c92292c1e0604301895d32064adca1d8bcd05b2599204cc18501322ecc62b82dd0c46634a054c025030a00e40268013000a01a404c8c6a80d3192433087c9248e48a4a7d405b8002016ca4089850a16587c0c480a90c9219843e487d30e6a40b403485510a9200ac7f181ef196101a63248353121221146068cbd00d256ea054c353121217fc04c8bb318d656ec1bf81fd0f9203249238735012e30c204cc3530a3e19942a88c5927b21f245d881ef248e1cd404b8c2e80b7016c03b81850117147c2a8808b2bed01de7da8bb280b7192433081850fa61d3c02d85510a9600acacd95d30711016e32486610fa61d3c3e4805b0a9200acacd807732062f0a03bc4ff1fc62dfa02dcbf509fe2dd201cc02503f2016c09d803880b7009402d837f0f9219140c2804d00ee005c1e0808b976213fc5994077804a016c0c2804d0a9600ac87d801706fe1f4c3a787c9108a01dc27f97d5071101de9728baa80b701dc0158025030a19740098327000a082c02d4077804a06140fc89a727ea5a7ca05404d804a0014009865d00ee022cc1e8327030a0134c1e805a809b005c026408b800a0094009826d0796147c0fc8077030a0f8c2a88cf52f120df46459192810b0c9cbc4837d1916459203bc013005601dc2a4826c80ef009400280130cba269c09d8327030a005c026805bab820f9c9e7865724c5013629589ca807350f473996c12a862424a9b920b0c6e3bd402d936d035617e4836858904ba40e2012c02500260552012c01700260014012826d1a32147c0268c450fb649842a98038809b154467786ef00cd00e630185490056242c2a88cee804b00945dc8c25180e418cb2b402582aa009462280390d4601da01cc51f1b22258c65b40258046)))) (q (q (ReplayFast.packedGroup 6 0x2af203ec00115d501d60008b2a80e3000453f406380022a5a02ec001155501260008af680870cf4b154027af7600aa012c4d70055004e16780688003004c013804300020a843e487d3248e1cd43a7802502ae00e4024802b00ba334c963812d28da4f5a02ec0130002009c02e9399199d017602183530002009c04b93991a29012600082a10f8e4704009802700fa152c6ba8d712f8233ba01cc353017a0cdc0249385042d009600082a10f8e47043e786a50f92491c0218013004e012c012803900c601c40618ccf00ba080a038c001004e0404610805d8c0a57e4c72805c80c71cd492380430026009c669812b184900e60098027046a07f401c8cd32586309201cc0430096004c000802700e200e40618074804b010c025800105421f3c3528013004e018c11a81fd018201c403a80c3199e009410140758202400461040718086004c0138cab01862fea024c5ff0b3a4adc12a80490251010e32e8043002a0544031c5fd02960112021c1510bfa010c32e8015008b00fc0e540438cba005407887c9248e004c8f985fd008a022401f80d100ea0bca009c0130002197405580630bb6031c03882bb29b64c6c8f58213069a010c11a91b501024efc775839d0732034c9088265088232d2038c0010156031c32e85db00c6004c02180bb042605442fe80810112451cc788325072e020c075826500e2471c92e8ae72949031ec5682391e3263ba05dc65d002a018e12b85ff0002010c32e85db0112051415087cf0e1602ec44980c72a3e01ec03140c783fa095c13082b504f609041228237072a1b0489840bb8cba000401382a10fa6176c2ff80ab069a068c0218321028e54540cf918d314e451a055c0ab0bfe17f40a840ab800202ac1a69503059e02bc0f78257018e0064a2e9695256a06540644013869a000400980af2a0602ec2ff81ef04ae031c00c969522324ad4064d5ab314e4c549f68211061e58ba05dc013015702bc0aa40a98a8e0402022c043004e4efc00980af015630941648cd2807308bc6678025a00232aa000c02500020542012c02700720094000865d008a12fcbc3801480e317f4345882b04c901662ca830301ba03b412d8b4e808b009c01c839b0049000603882570b2a089c965834b0bfe195c05d80a931e60b5c0008045022e3ffc02c818f060d011611a8044817716540388227069658040138039004a111c06480bb0276238c92440718bfe01c41a781090193009c01c8253004901c601c8027188a01c430191c3004e0eec68c40718cae165401c8071315a009c01283ff0ba900e60648151019200e4087814280fb009c2a58caa807300e403e82cf2c0217fc16982d1058a18ec07887d30e9e1f24923808502ae0484364837902a5055e0138c2517ba4b945e54153a86a0b72064c07d0072032409d82d30c76196405e8353066e045c0d840c982b600e603e82d1059e03c43e492470b2a00e40b182f304be112403a40ab804e2e8cb6b8c24807301f4168863b0cba072c01c83d102a102a603492cb044e5f641a5822704ae032203ec07d02ae05742ca865900d2402c054802702760d4c2ca8303015603c43e9874f0f92491c05e8337042a06c422581fd271204b438b815305c6249c5ee91971f6d05760ab85952016072c0adc5fd0cba00fc00a41578b2a02a4805814282a319748f9801482974efc00940c386fe1f2439a924729ce04ac6494067821e0052021c043004e2994021807500ce010c2b681fa80cf010c2b681cb004e2c3c03380271576030c3e4924731ed030e0218027049a48c44df4067804e2a4a02ec5530cda00aa021c05d01e21f2439a9247004e19745498043159600541a9806715d2152c0158b0f012e07bc55d406781e21f4c3a787c90e6a491c013812b232e2aea021c043004e2c1202ec05d004e019c0258b0480cf01740138b05004e0964012405d804e2aa40138acb108a2c3a022c5ff05120724147403988ce08d2013c027002e055a013c0c302ae17fc044815d007201740338027029630f40228ac28297030c01c806702ae17fc044805d0296318432486610fa61d3c0a89903196105460a296708297030c0ab85ff011205741bf87d30e9e00e4033805d02964b94617414b8e9e640c0a540c38072019c0ab802700ba081c62b8d5d06fe5e9430287d30c0635643a788b93206329201cc1570bfe022401c814502a100e62a88067004e574c0338027040e1a8c01c4067818615440ab85ff0112056c06180f10f92491c02e815f02c24e64656835300ce18ec16282d105a62f0c2a482dd039600ac09686c906f206c2033c1570bfe02240b0806700ba4e6465685950cb201a40ab83530bfe022407887cf0d4a059430c8603256e1d1475c41658b2a196403481931f265b3ca12416182ba055a0afc1570bfe02240ad80c300ba32c40aec14500cd056e0ab85ff02b602140e5415b818603c43e4924700ba056c2a88c0125860824576415b818615440ab80f10f9e1a943e48735248e01740ad8353273233c4114824717aa4b1c75b942e82b7239c07840c380ba056c0ab94b901e21f1c8e087c90f36030c0a2968882b701740ad98f9304e03c43e492470e6a055c0e5804b04da056cc7c8353012e2be20adc15701e2072c025826d0fa61d3c60692e5178901760ab805d02b6061407887c903fa3ff42e9415b82b6) (q (ReplayFast.packedGroup 6 0x204a9a82bb006a027404f80e3279a00dc42d888d11123dec45b40378d3653cc143403587b2249404540298052019a015c14722360402014d3f5021e001c1e1801d134e04dc09f84d50052548c1d88e7a8053043c00383c3003a269c09f813700520f6473d4029934e04dc09f810f000e0f0c00e802b0cb61354023819b005239ec01a83b707ae0ec407480d50f824c9c0ba814f21a500ae4d38007026e00a42a3817880530d4408793f5215e3eccbc3819926da06bc0d6401d800202ec0b687ed02d500663a787210051001e015801d00ae006405780070bb6009e192814c800f007400c80af006e17f400390eb03220224017800900b2033c09280b30426053c19280271eaa033419e8050806f02bc1928019006e02bc17e803b27d60f9a01dc01d039500de2ed814c804f0e7ccc98213029e00ea00ec019004e19dc2fe802b015e018c424859526f60d347d98945003a04e40bb9785021606b449e832b04ca09740e0403382aa0d740ad403182ba057c0c0967902c500a6bbc8266804f00fc015400d91ae51f4a3240098032005400c8009007e17f40b0800d246200962a885e6801b00240008019015e00fc2fe807102c2025c05a8075064a00c4109814f058e0a5c7aa85d308c254aa004c1cb0032045c0048019005100261a68197004a423c1a68197007a0b543d781aa800f592400c8043069a0b54044800701be009c0d681ab0e8a549c067823d00960d0c07c800d019e4e040048631030e130428a4009805e4e0438b80cf02f603bc01b8069006604dc7f7806b0012493ca69831d2aed01ae1fe81ec806f01bc01b8073076a02b2025c0cf0c7618d431c818709821432013c0df00320d342219526800f00641a68027011206b43a2804b1096001c05981030fd60ee41d9813080133a04004806b0b5656448124007869a0b5400380bf02760b5c0da404b869a00640448745035a009c02581b301b60dc40e880bf238e09940858aa680970d3404481ab0e8a0b540258717008653a419c834d0e8a06ac16a808900f6046407d8aa70c62144203dc07300de195c553404b869a02240d681ab0e8a012c08280db05aa0d0c1cf863905ae3aec0488aa680970064044804301e602fc09d892f0c720b5c4718aa701ce07540a04027804e028406b80e101c6039401181a9007e263a013c34d00ee010c01381a103520694255964a80870d3412d8347068a18e47044027807a0d3416a81ad03561d144a188e3006e0d1c013818f023203ac46081d3034a00bc08185f101320884139403d8326067c0d2402b80320052014c547028d00661a682790096008c0158191032a0514021803d00f60ddc00c92b505824e2442a80291ce101ee2ff802328f24c5c03d4145802e622413c802b059e065c02581450fc20b84301854901a209b4b07814a828b488413c8011058a00ac025963f007b17fc011803c8057005c10a802b0a960592015c1c9028a00aa0e4c27900961ffa03dc07b10a905962a481648353065c0d4418781de037c07284a880c7012c05a800102f616440a780630fb201d42e080aa80c7000403894f300c504460c182dc820f06642c540b5816a3eca018c3510d260c9401840b5825a0072010c1530bce0804024401d86a206ac0e6985b0d2642c4bc38107016a0b0c0e483a3022200fc9a18475003a00841958199035e061c31c85fa8393616cbc381070d2642c41a881ab039a012c9bd892f039212fca3e801d26590726c2d9787020e1a4c85884cb08ea00fa018c3a700ee0414140803082fb05f409441bf8ce600bc0df91df1dc6573c8c441bfa30e19cc01791890b1240ac0df850722f9071e05586030c0a05ec0e2c1a3001d070e0d181a8800b107400241bf881e00120dec417000901e603c80048377148400241b9896a00120dbc41b000906ce297856a835f14bc92d402b8a7e00aa0d4c541005506962a1802a8347112401541a1889a00aa0cfc44f005506762b0802a8337159c01541998aba00aa0cbc1990055064e271802a831f1394015414589ba00aa09dc34903e9026ec158d908033026c00c412780964cda022c4e70089042e32b8468816b027405a40e789b248aa048cc9b0215021612583bc8023063c0c9816b028a055c2ff80850c0602ac00080bd089254940e383c3095a127c4b6817b0122004430b87b50f661e6c39a91c10b4e167c0fe83af01ce056c09d9212810b0d4c0c980ab02d617fc95b814502ae049c0af854f0aa204040a9808509ae056c84e8359000a12bcb9e4193802e00ac2a48152831f057c00b81858aa2054a08fc11f0211060e16482c7018506060af820f02c104ae076855101a10256923873502550006000809482ff0004943414d80020532017c001005d04d6000813482fb000427a417b800209da0a7c001029d05e60008af082eb00047374171800260420b6c001203905ae00088b082cf000464a41658002356a0b1c00118bd05860008b7c82bf00045ff415d800233ca0adc00117c1055e0008bce82ab00045dd41538002302a0a8c001188d052e0008c68828f00045cd414380022d8a094c0011751045e000887c8213000463c40f180023472076c0011af103760008cd681a700046db40d18002365a064c001195d031e0008b508187000461c40c1800232ea05dc001120502ae0008c2a812f000459f40838002) (ReplayFast.packedGroup 6 0x1be0098a8d0aa201ba039c013001e01cc2a4854b007a0cb457140738026072c0308106808b011400e4071801e5ee401b406f816e2a2a036c0791da501ae256801680d33a9c9b5907911ca10a47a990c5217e3a14860404788f6593a006c0470019011600680450241006e07b81a70bfa068c4bc801a80cf040428e8c068017004c00540438086041a031c0130092072a030c0450019017e574820f14e5017600b80268017010c0e540018016000202bd3690001001e003830a80ab47b40004053800e29ba028c0070135013e0038a00809b62bc000404b9eb60002024d7470001011e18d8000808b19a400040438d1e000201fc007106100f6003826c8077001c5614039800e2f7a01bc007150d00d60038bdc8067001c5f140318bae0002017c007057500b60038acc8053001c58d4025800e3462011c007155d0076009801d03950086000868f0146186c3da84ff024229d200fc323002e0402002c00100f2186c3db87090ed2010400298af164100160dd807f0009007643a8000802f204c0004015800e084c0c58054802315240cc400f801e3eb45878a9900222c2c009982c802300043478081016e2afc93982c905b61ca43cf801315f21fb43cc807f26d22c4a007c01315f1003600092ef004d00261078aba800f007c0004003800245543cd80d88003004c000800902a601142a885fd02bd0006000806d001100060038009000202d40e5400180120004011815880030024011800906a2000c0e5801d006601dc09392c7118a1d140008723020a003409587c32382197c2a9861d2c2d000e0c480090002053c09581cb003a00cc031970b245a01842d4836106c61c1c3da800300521864120861b01fe142408a4009801e04ac00a8021004a0054004800f003a005c1ac801110fe0d4c1594021802e0054004800f02be03240b0835906a60acc9cf4015802a005e136800f002d00560078015000e00741ac980d0065007606085510191005600e800f802a17f40448021000e003c0088353017a0b2400080a503fa4b0cade872302f64ab42ca8215089611040c4942f048e2acc2fc951f01964c1c7c94021800e0304010800702ce031c0ab8453005a020c4ab802e805b03740bd860505be0002010c0390002001c0ab80c1004200b43da802f8c32152401b402d8f36491cb2c40218002001c01681568037068c23e400f800e00bc01d800f01a209b40a5801b31aa086c6bd82471d2e05ea00dc0212cf1003e0178183007605c401e803f001e025c777805c801f003c00d855100620002007c18302e200fc00781292d920002007c64d0a9200d4c078043001e05ea021c5492ada18143ef87e10126491c39792292aa6515201fc15101e2050c326855102ba1524007817b2e52000201ec171007600bc0c1803d02a203c400b864d012a1f7cab6817b0a92003a01ec171007600bc01e85510efa058a01ecb5d0aa203b401e812d0a16062491c403da58e491c3a49902807703040b380c301ba15242a880c9043635ec0bd80378c060712017c02f000e055a007c5fd0346165400785f90c06091c45140358e921d1c39a91c1066204f40c48553038500ce024855100f900be0ad815302aa15242a8815f0156071c3269874805b0824041402b80260c8a013c0130395008e34981ca803b06140af401b8aa203b200bc55102b9004e00b8213002e48c40118027005a004c256801d2f0e00bc019800109aa00ac1e184fb025a53cc2c8801b02f500be0dc81468037195c011802f004e00b400984ad003a5e1c01981750002135427f94f322361b9c3ef858f003606f40b9900b000e0d442bf958302b217f416c81090406034ca66836109e500ce0dc8100803b48c400b801d134d00ae0dc8034803b5cbc0098023064e4fd4003801d005a000401384d5025a017c0dc802b037e05c41be85d922da195c17e81b7127e24a476c9347227500b6019802d0046009c0098017246200ecbce93f5022611cc8ef92b106a200bc00381b126fe09cc4b480f9006e05a201dc023002e0052019c023002600ec01e80ab02b600ccb9e403d80464fd41e189a7025a009c1f38001002648c400382fd0222013c0bd403b805a48c401380230026131c1f382fd00c500b6918802300260c940164037826a00040be820f02fe0d84055402d805a461a01ac101023e051a016c0230bc2009e00993fb004600b42ed8023002648c40134023934e194c0098023246211549fa80530026194c91884550046007c26a899f31c600d418f811b011a1f3433b80c50bba244407e85c311c6005c1be82bb2b1a021c54d916d219a02e42d84035802648c4347811a805308241224023a462194c00f801308aa4fd4210831f0f99004e0878029003e00d400988a710e6248c4ce8023108e5fa447d4013934e4fd409b805f00de00a49fa865b134e1354009803c806b00d44d380290cb613542c7801327ea00dc92b87ab007a013404f80a1029217ea01bc65b09aa00d42c7801300524fd44d39735007900d60878213006a269c01493f500be0f0c00f84d5006e04dc01d803d826e017c32d810f09aa39ec0378d13010a0f5c05880f4807701bcb434037857604b404e80a1034a00dc054403580524fd432d868f30124bbc01a91950f8100d608780290d1e084c4d3813727ea196c857805f0786007c09684d5277e))) (q (ReplayFast.packedGroup 5 0x6e0098d8c8033004c633401180263642002c0270092004c008803c8007004c0e5804d000a000c5d1801300460014017801d001a006400185a9000208041098a611b22006c012812f003d008e0028019000600045d18b5f1901007e17190c7248e1f740344005802600140e540158026355a001c0230026000400180190b2201145c5972b049e53cc635800d149605bc00a40038002006400f8003025e008c005800d23520b2c04085511481008e00080190c0a40ec8cc40038026007403085a90036000c0e58551009216342a984bf1d8a318200fc001233a0062001c001001216441048047107e088c10484e90ba61c1c12040018032000c011800100663082000c0030052000400f84ad2b1e00345dc802b1849007e009801e8003004c0e580170006309401484ad0002029c0068bb900570d74b9e4001803a0004030806d005e02dc09940238056040400180051849006e2ee801c8003004c00e8003184a301c000800d014e06ec0338031000a3082000c0450006309400e8029177235ec3028c210ade004c03080290006015c6128c07037600040118bb8800b192c30289550f6601248e09456800700740228005003600c45968c290006009a00dc03500fe0014022801503162cb4b9c81b70059001601a8045005e084c00e8061000a177401385490aa200dc10285c1218e2ff4276801b1f7900de00e85dd008a2ca458f8ec50aa6012a002c0130396004c01a801d00c2015c03f8029008a15b400b8049095a154c3f180052e720004814403580260114014801d00c22c840138c0d0ada000c0478c091766015c0008017095a0012016d50d22a20102014c02d005200ce018801c805300dc01c8045005200d42e08032805b00d40098037007a01fc02280530b4e1e6c3da87a10e1a084c01790c7048a06dc30d40198026002400e81cb00262a3401b80610aa2163454584ad010201c4b9e400f802601ba004c013003a0064016800d008a00ec007808700c2013c01f8af3025e234c0408008807f004cb30854d0a92010c2d8403b8026011400c805b0032154402f4009801229b2016c019005a0114027402d803200740168061031a004c5518551016e2a82016c00f004714f403140198032003c01196791526004c5468019001e008c1ae801d254a2a54018807f0b4e1a5c3d04023806e004c00c803f007a003c0e585490aa2593c00b804900761c8c2568553033a4704c6d813d097600b402c80228033004c00c806f8a92010c0e540198026072c007806f003a018401e8aa314ea2a34bf48ab5069a0b3c00c87bd2f5101be00e806100de01cc03a834b021901d600980b7304d) (q (ReplayFast.packedGroup 2 0x160078001001200440138021003a000400480050092154cad08019001a007c02a8079001a005c25680052e7a0d540118123069a001c2a5800b1d4e0054012802880430004010800880230044010c0a3095a0172009c013004100a6009855e8017002c009811c804b002c03240238026014200fc013148d) (ReplayFast.packedGroup 0 0xa00cc0018027001e006c000806b0025)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40331 : (runProg 6 (evenMask 217) (s40331,get4 s40331 0) p40331).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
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
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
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
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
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
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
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
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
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
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h52 h56 h64 h78 h80 h84 h90 h107 h108 h114 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40331 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3995,(R (R Z7200 u52 52) u80 80),(R u1 Z4 1)⟩,⟨Z875,Z4806,Z875,Z875⟩,⟨(R u107 Z1805 107),(R (R Z5372 u90 90) u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2818 126),(R (R Z6342 u52 52) u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z166,(R Z4251 u127 127),(R (R Z7437 u24 24) u80 80),Z166⟩,⟨Z1118,(R (R Z5072 u84 84) u127 127),Z1118,Z1118⟩,⟨(R Z1976 u110 110),(R (R Z5498 u114 114) u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z6754 u28 28),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4415,(R (R Z7586 u24 24) u52 52),(R u7 Z343 7)⟩,⟨Z1379,(R Z5170 u84 84),Z1379,Z1379⟩,⟨(R u107 Z2228 107),(R Z5616 u127 127),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3501,Z6877,Z3501,Z3501⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4651 u114 114),(R (R Z7757 u28 28) u52 52),(R (R Z595 u80 80) u108 108)⟩,⟨(R Z1603 u127 127),Z5269,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2472,Z5766,Z2472,Z2472⟩,⟨Z3725,(R Z6987 u24 24),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4046 u127 127),(R Z7247 u24 24),(R u65 Z23 65)⟩,⟨Z924,Z4830,Z924,Z924⟩,⟨Z1847,(R (R Z5403 u90 90) u114 114),Z1847,Z1847⟩,⟨(R u57 Z2941 57),(R Z6506 u24 24),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4289 u90 90) u114 114),(R (R Z7470 u80 80) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5091 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),Z5530,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3328,(R (R Z6791 u52 52) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z424 65),(R Z4447 u114 114),(R (R Z7633 u24 24) u28 28),(R u65 Z424 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5198 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2257,Z5655,Z2257,Z2257⟩,⟨Z3534,(R Z6897 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u78 Z683 78),Z4703,(R Z7801 u52 52),(R u78 Z683 78)⟩,⟨(R Z1655 u80 80),(R Z5301 u114 114),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5823 u114 114),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3783,(R Z7038 u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4163 u84 84),(R Z7301 u80 80),(R u1 Z39 1)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R Z4858 u127 127),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨Z1899,Z5435,Z1899,Z1899⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6622 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4322,(R Z7515 u24 24),(R u7 Z302 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5115 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2069,(R Z5560 u114 114),Z2069,Z2069⟩,⟨Z3378,Z6823,Z3378,Z3378⟩⟩,⟨⟨(R Z490 u90 90),(R Z4492 u114 114),(R (R Z7691 u24 24) u28 28),(R Z490 u90 90)⟩,⟨(R Z1495 u125 125),(R Z5221 u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5688,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3609,Z6931,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z720 7),(R Z4763 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,(R Z5328 u90 90),Z1706,Z1706⟩,⟨Z2648,Z5958,Z2648,Z2648⟩,⟨Z3835,(R Z7091 u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4203,(R Z7388 u108 108),(R u65 Z71 65)⟩,⟨Z1076,(R (R Z4893 u114 114) u127 127),Z1076,Z1076⟩,⟨Z1937,(R Z5463 u127 127),Z1937,Z1937⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6731,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4351,(R Z7537 u52 52),(R u71 Z324 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5137 u84 84) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5592 u114 114),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3427,(R (R Z6844 u28 28) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z548,(R Z4567 u114 114),(R (R (R Z7728 u24 24) u52 52) u108 108),Z548⟩,⟨Z1566,Z5242,Z1566,Z1566⟩,⟨Z2431,(R Z5726 u114 114),Z2431,Z2431⟩,⟨Z3645,(R Z6960 u24 24),Z3645,Z3645⟩⟩,⟨⟨Z811,(R Z4785 u90 90),Z811,Z811⟩,⟨Z1756,(R Z5350 u90 90),Z1756,Z1756⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6130 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3883,(R Z7143 u52 52),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4002,(R Z7205 u28 28),(R u1 Z9 1)⟩,⟨Z879,Z4813,Z879,Z879⟩,⟨Z1819,(R Z5377 u90 90),Z1819,Z1819⟩,⟨(R u56 Z2833 56),Z6382,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z189,(R Z4260 u90 90),(R (R Z7444 u28 28) u80 80),Z189⟩,⟨Z1124,(R (R Z5076 u84 84) u90 90),Z1124,Z1124⟩,⟨(R u7 Z1986 7),Z5509,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6759,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4420 u127 127),(R Z7590 u28 28),(R u71 Z366 71)⟩,⟨Z1386,(R Z5176 u84 84),Z1386,Z1386⟩,⟨(R u107 Z2234 107),Z5630,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3510,Z6885,Z3510,Z3510⟩⟩,⟨⟨Z599,Z4667,(R (R (R Z7764 u28 28) u52 52) u108 108),Z599⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5275,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z5772,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3750,(R Z6992 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4128 u84 84) u90 90),(R (R Z7253 u28 28) u108 108),(R u65 Z27 65)⟩,⟨Z938,(R Z4837 u127 127),Z938,Z938⟩,⟨Z1854,(R (R Z5411 u90 90) u127 127),Z1854,Z1854⟩,⟨(R u121 Z2949 121),(R (R Z6526 u24 24) u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z270,(R Z4294 u90 90),(R (R Z7485 u80 80) u108 108),Z270⟩,⟨(R u71 Z1167 71),(R (R Z5096 u84 84) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),Z5535,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3339,(R Z6796 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z431 65),Z4462,(R Z7643 u28 28),(R u65 Z431 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5203 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2261,Z5661,Z2261,Z2261⟩,⟨Z3568,Z6904,Z3568,Z3568⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z4730 u127 127),(R Z7823 u108 108),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1659,(R Z5312 u127 127),Z1659,Z1659⟩,⟨Z2613,(R Z5831 u127 127),Z2613,Z2613⟩,⟨Z3792,(R Z7043 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4170 u84 84),Z7326,(R u1 Z43 1)⟩,⟨Z1044,Z4866,Z1044,Z1044⟩,⟨(R u117 Z1905 117),Z5444,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z3022 57),(R Z6690 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4331,(R (R Z7520 u24 24) u52 52),(R u7 Z308 7)⟩,⟨(R u57 Z1242 57),(R Z5120 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,Z5567,Z2078,Z2078⟩,⟨Z3385,(R Z6830 u24 24),Z3385,Z3385⟩⟩,⟨⟨(R Z517 u43 43),Z4508,(R (R Z7696 u24 24) u28 28),(R Z517 u43 43)⟩,⟨(R u126 Z1530 126),Z5227,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5696 u114 114),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3615,(R Z6939 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z742 71),Z4770,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,(R Z5333 u90 90),Z1724,Z1724⟩,⟨Z2659,Z5998,Z2659,Z2659⟩,⟨Z3859,(R Z7103 u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4224,(R (R Z7401 u28 28) u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1099 u24 24) u54 54),(R (R Z5057 u84 84) u90 90),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨Z1953,Z5471,Z1953,Z1953⟩,⟨Z3115,(R Z6737 u24 24),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z328 71),(R Z4367 u127 127),(R (R Z7562 u52 52) u108 108),(R u71 Z328 71)⟩,⟨(R Z1363 u28 28),(R (R Z5142 u84 84) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2145,Z5598,Z2145,Z2145⟩,⟨Z3441,Z6856,Z3441,Z3441⟩⟩,⟨⟨Z555,Z4582,(R Z7735 u28 28),Z555⟩,⟨Z1574,Z5250,Z1574,Z1574⟩,⟨(R u107 Z2440 107),(R Z5732 u114 114),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3654,(R Z6969 u52 52),Z3654,Z3654⟩⟩,⟨⟨(R u65 Z840 65),(R Z4789 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1762 u114 114),(R Z5355 u90 90),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u117 Z2752 117),(R Z6194 u28 28),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3955,(R Z7154 u108 108),Z3955,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4018,(R Z7217 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4818,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1825,(R (R Z5391 u90 90) u114 114),Z1825,Z1825⟩,⟨(R u117 Z2863 117),(R Z6410 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z194,(R Z4271 u90 90),(R (R Z7450 u28 28) u80 80),Z194⟩,⟨Z1128,(R (R Z5081 u84 84) u90 90),Z1128,Z1128⟩,⟨(R u7 Z1993 7),Z5514,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3303 126),(R Z6779 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z387,Z4428,(R Z7594 u28 28),Z387⟩,⟨Z1391,(R Z5185 u84 84),Z1391,Z1391⟩,⟨(R (R u107 Z2238 107) u108 108),Z5636,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3519,Z6889,Z3519,Z3519⟩⟩,⟨⟨(R u78 Z628 78),(R Z4675 u114 114),Z7771,(R u78 Z628 78)⟩,⟨Z1633,Z5287,Z1633,Z1633⟩,⟨(R u57 Z2509 57),(R (R Z5778 u114 114) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3756,Z7003,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4140 u84 84),(R Z7261 u108 108),(R u65 Z31 65)⟩,⟨Z954,Z4842,Z954,Z954⟩,⟨Z1863,Z5421,Z1863,Z1863⟩,⟨(R u121 Z2955 121),(R Z6542 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4308 u90 90),Z7495,(R u78 Z287 78)⟩,⟨(R u71 Z1174 71),(R Z5103 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2044 56),(R Z5541 u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3353,(R Z6807 u24 24),Z3353,Z3353⟩⟩,⟨⟨(R Z462 u14 14),(R Z4467 u127 127),(R (R Z7650 u28 28) u52 52),(R Z462 u14 14)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5210,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2299 46),(R Z5666 u114 114),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3579,(R Z6917 u80 80),Z3579,Z3579⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z4754 u84 84),(R (R Z7844 u52 52) u108 108),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u65 Z1689 65),(R Z5316 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2637 u52 52),(R (R Z5842 u114 114) u127 127),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3825,Z7062,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4182 u84 84),Z7340,(R u65 Z63 65)⟩,⟨(R u117 Z1053 117),Z4878,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1919,Z5449,Z1919,Z1919⟩,⟨(R u121 Z3046 121),Z6713,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4340,(R Z7524 u28 28),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R (R Z5126 u84 84) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2082 u120 120),(R Z5575 u114 114),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3412,(R Z6834 u24 24),Z3412,Z3412⟩⟩,⟨⟨(R u107 Z526 107),(R Z4531 u114 114),(R Z7705 u24 24),(R u107 Z526 107)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5233,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5707 u127 127),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3620,Z6947,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z749 71),Z4774,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1735,(R (R Z5339 u90 90) u127 127),Z1735,Z1735⟩,⟨Z2663,Z6030,Z2663,Z2663⟩,⟨Z3863,(R Z7120 u24 24),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4231 u114 114),(R (R Z7412 u24 24) u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R Z5061 u84 84),Z1103,Z1103⟩,⟨Z1962,Z5486,Z1962,Z1962⟩,⟨(R Z3121 u108 108),Z6741,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u71 Z332 71),Z4382,Z7572,(R u71 Z332 71)⟩,⟨Z1369,(R Z5150 u84 84),Z1369,Z1369⟩,⟨(R u46 Z2154 46),Z5603,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3449,(R Z6861 u52 52),Z3449,Z3449⟩⟩,⟨⟨Z564,(R Z4627 u114 114),(R Z7741 u28 28),Z564⟩,⟨Z1582,Z5256,Z1582,Z1582⟩,⟨(R u46 Z2456 46),(R Z5738 u114 114),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3668,Z6977,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z849 65),(R Z4794 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,(R Z5361 u90 90),Z1771,Z1771⟩,⟨(R u117 Z2764 117),(R Z6298 u80 80),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3982,(R (R Z7168 u52 52) u108 108),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4030,(R Z7240 u24 24),(R u65 Z19 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z4824,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1833,(R (R Z5397 u90 90) u114 114),Z1833,Z1833⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R Z6450 u24 24),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4283 u90 90),(R Z7455 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),Z5522,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3319,(R Z6784 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z415 65),Z4439,Z7613,(R u65 Z415 65)⟩,⟨Z1427,(R Z5194 u90 90),Z1427,Z1427⟩,⟨Z2253,(R (R Z5642 u114 114) u127 127),Z2253,Z2253⟩,⟨Z3527,Z6893,Z3527,Z3527⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4690 u114 114) u127 127),(R Z7787 u108 108),(R u78 Z635 78)⟩,⟨Z1641,Z5293,Z1641,Z1641⟩,⟨(R u121 Z2548 121),(R Z5817 u114 114),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3775,(R (R Z7032 u52 52) u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z35,(R Z4150 u84 84),Z7275,Z35⟩,⟨(R Z967 u84 84),(R Z4848 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,Z5429,Z1871,Z1871⟩,⟨(R u121 Z2962 121),(R Z6586 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z291 78),Z4314,(R Z7508 u108 108),(R u78 Z291 78)⟩,⟨(R Z1229 u84 84),(R Z5108 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2057,Z5546,Z2057,Z2057⟩,⟨Z3372,Z6813,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z477 78),Z4474,(R Z7674 u108 108),(R u78 Z477 78)⟩,⟨Z1484,Z5215,Z1484,Z1484⟩,⟨Z2336,Z5682,Z2336,Z2336⟩,⟨Z3594,Z6926,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z713 7),(R Z4758 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R (R Z5321 u90 90) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2644,(R Z5855 u114 114),Z2644,Z2644⟩,⟨Z3829,(R (R Z7080 u52 52) u80 80),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4191 u90 90),(R Z7356 u28 28),(R u65 Z67 65)⟩,⟨(R u117 Z1062 117),Z4884,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1928,Z5456,Z1928,Z1928⟩,⟨(R u121 Z3059 121),Z6723,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4345 u114 114),Z7531,(R u71 Z319 71)⟩,⟨(R Z1282 u90 90),(R Z5131 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2117 121),Z5587,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3420,(R Z6839 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u107 Z538 107),Z4547,(R Z7715 u24 24),(R u107 Z538 107)⟩,⟨Z1557,Z5237,Z1557,Z1557⟩,⟨(R Z2426 u43 43),Z5712,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3637,Z6952,Z3637,Z3637⟩⟩,⟨⟨Z778,Z4779,Z778,Z778⟩,⟨Z1743,(R Z5344 u90 90),Z1743,Z1743⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6086 u108 108),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3875,(R Z7128 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z161,Z4246,(R Z7426 u80 80),Z161⟩,⟨Z1113,(R Z5066 u84 84),Z1113,Z1113⟩,⟨(R Z1971 u110 110),Z5492,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3203 126),Z6750,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4399 u114 114),(R Z7581 u24 24),(R u7 Z336 7)⟩,⟨Z1374,(R (R Z5156 u84 84) u127 127),Z1374,Z1374⟩,⟨(R (R Z2185 u108 108) u110 110),Z5610,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3472,(R Z6867 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z580,(R Z4646 u127 127),(R Z7749 u28 28),Z580⟩,⟨Z1591,Z5261,Z1591,Z1591⟩,⟨Z2463,(R Z5752 u127 127),Z2463,Z2463⟩,⟨Z3691,(R (R Z6982 u24 24) u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z856 65),Z4800,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1791 u43 43),(R Z5366 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6322 u80 80),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨(R Z3987 u90 90),(R (R Z7192 u28 28) u80 80),(R Z3987 u90 90),(R Z3987 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3998,Z7202,(R u1 Z5 1)⟩,⟨Z876,(R Z4807 u114 114),Z876,Z876⟩,⟨(R u107 Z1808 107),(R Z5374 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2825,(R Z6358 u24 24),Z2825,Z2825⟩⟩,⟨⟨Z182,(R Z4254 u90 90),(R (R Z7439 u24 24) u80 80),Z182⟩,⟨Z1119,(R (R Z5073 u84 84) u90 90),Z1119,Z1119⟩,⟨Z1977,Z5501,Z1977,Z1977⟩,⟨Z3230,Z6755,Z3230,Z3230⟩⟩,⟨⟨(R u71 Z361 71),Z4416,(R Z7587 u24 24),(R u71 Z361 71)⟩,⟨Z1381,(R (R Z5171 u84 84) u127 127),Z1381,Z1381⟩,⟨(R u107 Z2230 107),Z5625,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3503,(R (R Z6879 u52 52) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R Z596 u108 108),(R Z4652 u114 114),(R (R Z7759 u28 28) u108 108),(R Z596 u108 108)⟩,⟨(R Z1604 u127 127),Z5270,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2479 u64 64),(R Z5767 u127 127),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3727,(R (R Z6988 u24 24) u108 108),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4124 u84 84),(R Z7248 u28 28),(R u65 Z24 65)⟩,⟨Z926,Z4831,Z926,Z926⟩,⟨Z1848,(R (R Z5406 u90 90) u114 114),Z1848,Z1848⟩,⟨(R u57 Z2946 57),(R Z6510 u24 24),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z247,(R (R Z4290 u90 90) u114 114),(R (R Z7481 u52 52) u80 80),Z247⟩,⟨(R u71 Z1161 71),(R Z5092 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),(R Z5531 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3333,Z6793,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z427 65),(R Z4448 u114 114),(R Z7634 u24 24),(R u65 Z427 65)⟩,⟨(R Z1443 u90 90),(R Z5200 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2258,Z5656,Z2258,Z2258⟩,⟨Z3563,Z6898,Z3563,Z3563⟩⟩,⟨⟨(R u78 Z684 78),Z4704,(R Z7808 u108 108),(R u78 Z684 78)⟩,⟨(R Z1656 u80 80),(R (R Z5302 u114 114) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5826 u114 114),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3784,Z7039,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4165 u84 84) u114 114),(R Z7302 u80 80),(R u1 Z40 1)⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),Z4860,(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨(R u117 Z1900 117),Z5436,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z3018,(R Z6646 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z304 7),Z4324,(R Z7516 u24 24),(R u7 Z304 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5116 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2071,Z5564,Z2071,Z2071⟩,⟨Z3380,(R Z6825 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z493,Z4494,(R (R Z7692 u24 24) u28 28),Z493⟩,⟨(R Z1496 u125 125),Z5223,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5691,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3611,(R Z6933 u80 80),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z722 7),(R Z4766 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R Z5329 u90 90),Z1712,Z1712⟩,⟨Z2649,(R Z5970 u80 80),Z2649,Z2649⟩,⟨Z3837,Z7094,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z88,Z4211,(R Z7398 u80 80),Z88⟩,⟨Z1082,Z4896,Z1082,Z1082⟩,⟨(R u46 Z1939 46),Z5465,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6733 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4362,Z7547,(R u71 Z325 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5138 u84 84),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z5593,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3428,(R (R Z6846 u28 28) u52 52),Z3428,Z3428⟩⟩,⟨⟨Z550,(R Z4568 u114 114),(R (R Z7730 u24 24) u52 52),Z550⟩,⟨Z1569,Z5245,Z1569,Z1569⟩,⟨(R u107 Z2432 107),Z5727,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3647,(R Z6961 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z814 1),(R Z4786 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1759 u114 114),(R (R Z5351 u90 90) u127 127),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u117 Z2746 117),(R Z6162 u52 52),(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3884,Z7145,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4003,(R Z7211 u108 108),(R u1 Z12 1)⟩,⟨Z880,Z4814,Z880,Z880⟩,⟨Z1820,(R Z5380 u90 90),Z1820,Z1820⟩,⟨(R u56 Z2834 56),(R Z6386 u108 108),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4263 u90 90),(R (R Z7446 u28 28) u80 80),(R Z190 u84 84)⟩,⟨Z1125,(R (R Z5077 u84 84) u90 90),Z1125,Z1125⟩,⟨(R u7 Z1987 7),Z5510,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6760 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4422,(R Z7591 u28 28),(R u71 Z367 71)⟩,⟨Z1388,(R (R Z5177 u84 84) u127 127),Z1388,Z1388⟩,⟨(R u107 Z2235 107),(R Z5631 u127 127),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3512,(R Z6886 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R Z620 u14 14),(R Z4670 u127 127),(R (R Z7766 u28 28) u52 52),(R Z620 u14 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5276 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z5773 u127 127),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3752,(R Z6994 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4130 u84 84),(R (R Z7255 u28 28) u52 52),(R u65 Z28 65)⟩,⟨Z940,Z4838,Z940,Z940⟩,⟨Z1856,(R (R Z5417 u90 90) u127 127),Z1856,Z1856⟩,⟨(R u121 Z2951 121),(R Z6530 u24 24),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4295 u90 90),(R Z7490 u24 24),(R Z271 u14 14)⟩,⟨(R u71 Z1169 71),(R Z5100 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2023 71),(R Z5536 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3341,Z6798,Z3341,Z3341⟩⟩,⟨⟨Z436,Z4463,(R Z7646 u28 28),Z436⟩,⟨Z1447,(R Z5206 u90 90),Z1447,Z1447⟩,⟨Z2262,(R Z5662 u127 127),Z2262,Z2262⟩,⟨Z3570,Z6905,Z3570,Z3570⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R Z4731 u127 127),(R Z7825 u52 52),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R u1 Z1663 1),(R Z5313 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,(R Z5837 u127 127),Z2632,Z2632⟩,⟨Z3818,Z7044,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4171 u84 84),(R Z7333 u28 28),(R u1 Z44 1)⟩,⟨(R Z1046 u53 53),(R Z4867 u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1909 117),Z5446,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z3029 57),(R (R Z6694 u52 52) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4332,(R Z7521 u24 24),(R u7 Z309 7)⟩,⟨(R u57 Z1245 57),(R (R Z5121 u84 84) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2079 u120 120),Z5570,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3386,(R Z6831 u24 24),Z3386,Z3386⟩⟩,⟨⟨(R Z518 u43 43),(R Z4510 u127 127),(R Z7699 u24 24),(R Z518 u43 43)⟩,⟨(R u126 Z1535 126),Z5228,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5697 u114 114) u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3616,(R Z6940 u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z745 71),Z4771,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,(R (R Z5334 u90 90) u114 114),Z1726,Z1726⟩,⟨Z2660,Z6002,Z2660,Z2660⟩,⟨Z3860,Z7112,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4226,(R Z7404 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5058 u84 84),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z1954,(R Z5472 u127 127),Z1954,Z1954⟩,⟨(R Z3118 u108 108),(R Z6738 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 Z329 71),Z4371,(R Z7563 u108 108),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),(R Z5146 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2147 46),Z5600,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3443,Z6857,Z3443,Z3443⟩⟩,⟨⟨Z557,Z4583,(R Z7736 u28 28),Z557⟩,⟨Z1578,Z5251,Z1578,Z1578⟩,⟨(R Z2451 u127 127),Z5733,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3661,(R Z6972 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z843 65),(R Z4791 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1763 u114 114),(R Z5356 u90 90),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u117 Z2755 117),Z6206,(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨(R Z3978 u84 84),Z7155,(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4022,(R Z7227 u24 24),(R u1 Z16 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4819,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1827,(R Z5392 u90 90),Z1827,Z1827⟩,⟨(R u117 Z2864 117),Z6414,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4272 u90 90),(R (R (R Z7451 u28 28) u52 52) u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R (R (R Z5082 u84 84) u90 90) u114 114),Z1129,Z1129⟩,⟨(R u7 Z1995 7),(R Z5515 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3306 126),(R Z6781 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4430,(R (R Z7595 u28 28) u52 52),(R u1 Z389 1)⟩,⟨Z1392,(R (R Z5186 u84 84) u127 127),Z1392,Z1392⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z5637 u127 127),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3521,(R Z6890 u24 24),Z3521,Z3521⟩⟩,⟨⟨(R u78 Z629 78),(R Z4686 u114 114),(R Z7772 u108 108),(R u78 Z629 78)⟩,⟨Z1634,Z5290,Z1634,Z1634⟩,⟨(R u57 Z2516 57),Z5781,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3757,Z7017,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4142 u84 84),(R Z7268 u108 108),(R u65 Z32 65)⟩,⟨Z958,(R Z4843 u114 114),Z958,Z958⟩,⟨(R Z1865 u108 108),Z5423,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u121 Z2956 121),(R Z6550 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4310 u90 90) u127 127),(R Z7497 u108 108),(R u78 Z288 78)⟩,⟨(R u71 Z1175 71),(R Z5104 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2046 56),Z5543,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3355,(R Z6808 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z467 78),Z4469,Z7654,(R u78 Z467 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5211,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2310,Z5670,Z2310,Z2310⟩,⟨Z3589,Z6919,Z3589,Z3589⟩⟩,⟨⟨Z705,(R Z4755 u84 84),(R Z7845 u108 108),Z705⟩,⟨(R u65 Z1692 65),(R Z5317 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2640,Z5845,Z2640,Z2640⟩,⟨Z3826,(R (R Z7072 u28 28) u80 80),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4183 u84 84),(R (R Z7343 u24 24) u28 28),(R u65 Z64 65)⟩,⟨Z1054,Z4881,Z1054,Z1054⟩,⟨Z1924,Z5452,Z1924,Z1924⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6719,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4342,(R Z7526 u28 28),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),(R Z5127 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,(R (R Z5576 u114 114) u127 127),Z2083,Z2083⟩,⟨Z3413,(R (R Z6835 u24 24) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u107 Z529 107),Z4534,(R (R Z7708 u24 24) u108 108),(R u107 Z529 107)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5234 u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2401,Z5709,Z2401,Z2401⟩,⟨Z3632,(R Z6948 u24 24),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z751 71),Z4776,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1736,(R Z5340 u90 90),Z1736,Z1736⟩,⟨Z2664,Z6046,Z2664,Z2664⟩,⟨Z3864,(R Z7121 u24 24),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4232 u114 114),(R (R Z7413 u28 28) u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1104,(R Z5062 u84 84),Z1104,Z1104⟩,⟨Z1963,(R Z5487 u127 127),Z1963,Z1963⟩,⟨(R Z3123 u108 108),(R Z6744 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u71 Z333 71),Z4383,(R (R Z7578 u24 24) u28 28),(R u71 Z333 71)⟩,⟨Z1370,(R (R Z5151 u84 84) u114 114),Z1370,Z1370⟩,⟨(R Z2160 u58 58),Z5606,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3469,Z6862,Z3469,Z3469⟩⟩,⟨⟨(R Z572 u28 28),Z4631,(R (R Z7744 u28 28) u108 108),(R Z572 u28 28)⟩,⟨Z1584,(R Z5257 u127 127),Z1584,Z1584⟩,⟨(R u46 Z2458 46),(R Z5741 u114 114),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3670,(R Z6978 u108 108),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z851 65),(R Z4797 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u43 43),(R (R Z5362 u90 90) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z6306 u24 24) u80 80),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3983,Z7176,Z3983,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4031,(R Z7241 u24 24),(R u65 Z20 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4825 u127 127),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1836,(R Z5398 u90 90),Z1836,Z1836⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R Z6494 u24 24) u28 28),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4284 u90 90),(R (R Z7457 u80 80) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5088 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2010 71),Z5524,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3322,(R Z6785 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z418 65),Z4440,(R Z7614 u108 108),(R u65 Z418 65)⟩,⟨Z1430,(R Z5195 u90 90),Z1430,Z1430⟩,⟨Z2254,Z5645,Z2254,Z2254⟩,⟨Z3528,Z6894,Z3528,Z3528⟩⟩,⟨⟨Z641,(R (R Z4691 u114 114) u127 127),(R (R Z7792 u52 52) u108 108),Z641⟩,⟨Z1643,Z5296,Z1643,Z1643⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5818,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3776,(R Z7033 u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4151 u84 84),(R Z7283 u108 108),(R u1 Z36 1)⟩,⟨(R Z968 u84 84),Z4851,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1893,Z5431,Z1893,Z1893⟩,⟨(R u121 Z2963 121),(R Z6594 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z292,Z4315,(R (R Z7512 u24 24) u28 28),Z292⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5109 u84 84) u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2058,Z5549,Z2058,Z2058⟩,⟨Z3373,(R Z6814 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z479 78),Z4475,(R (R Z7688 u24 24) u28 28),(R u78 Z479 78)⟩,⟨Z1485,(R Z5216 u114 114),Z1485,Z1485⟩,⟨Z2339,Z5685,Z2339,Z2339⟩,⟨Z3596,(R Z6928 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z714 7),(R Z4760 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R Z5325 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,(R (R Z5856 u114 114) u127 127),Z2645,Z2645⟩,⟨Z3830,Z7082,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4192 u90 90),(R (R Z7358 u28 28) u108 108),(R u65 Z68 65)⟩,⟨(R u117 Z1064 117),Z4887,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,Z5457,Z1931,Z1931⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6725,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4346 u114 114),Z7532,(R u71 Z320 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5132 u84 84) u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2119 121),Z5588,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3422,(R Z6840 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z540,Z4559,(R Z7717 u24 24),Z540⟩,⟨Z1558,Z5239,Z1558,Z1558⟩,⟨(R Z2427 u43 43),Z5715,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3641,Z6953,Z3641,Z3641⟩⟩,⟨⟨(R Z779 u14 14),Z4782,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1749,(R Z5345 u90 90),Z1749,Z1749⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6094 u52 52),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3880,(R Z7130 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z162,Z4247,(R Z7428 u80 80),Z162⟩,⟨Z1114,(R (R Z5067 u84 84) u114 114),Z1114,Z1114⟩,⟨(R Z1972 u110 110),(R Z5493 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z3204 126),Z6751,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4400 u114 114),(R Z7582 u24 24),(R u7 Z338 7)⟩,⟨Z1375,(R Z5165 u84 84),Z1375,Z1375⟩,⟨(R Z2187 u110 110),(R Z5611 u114 114),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3475,(R Z6870 u108 108),Z3475,Z3475⟩⟩,⟨⟨Z586,(R Z4647 u127 127),(R (R Z7750 u28 28) u108 108),Z586⟩,⟨Z1600,(R Z5262 u114 114),Z1600,Z1600⟩,⟨(R u46 Z2465 46),Z5761,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3696,(R Z6983 u24 24),Z3696,Z3696⟩⟩,⟨⟨Z859,Z4801,Z859,Z859⟩,⟨Z1794,(R (R Z5367 u90 90) u114 114),Z1794,Z1794⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6330 u80 80),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨(R Z3988 u90 90),(R Z7193 u80 80),(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3999,Z7203,(R u1 Z6 1)⟩,⟨Z877,Z4811,Z877,Z877⟩,⟨Z1814,(R Z5375 u90 90),Z1814,Z1814⟩,⟨(R u56 Z2830 56),(R Z6362 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z185,(R Z4255 u90 90),(R (R (R Z7440 u24 24) u80 80) u108 108),Z185⟩,⟨Z1121,(R (R Z5074 u84 84) u90 90),Z1121,Z1121⟩,⟨(R u7 Z1981 7),(R Z5502 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3231,Z6756,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z363 71),(R Z4418 u127 127),(R Z7588 u28 28),(R u71 Z363 71)⟩,⟨Z1384,(R (R Z5172 u84 84) u114 114),Z1384,Z1384⟩,⟨(R u107 Z2232 107),(R Z5626 u114 114),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3505,(R Z6880 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4655,(R Z7760 u28 28),(R (R Z597 u80 80) u108 108)⟩,⟨(R Z1605 u127 127),(R Z5271 u114 114),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2488,(R Z5768 u114 114),Z2488,Z2488⟩,⟨Z3729,(R Z6989 u24 24),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4126 u84 84) u90 90),(R Z7250 u28 28),(R u65 Z25 65)⟩,⟨Z928,(R Z4832 u114 114),Z928,Z928⟩,⟨Z1850,(R (R (R Z5407 u90 90) u114 114) u127 127),Z1850,Z1850⟩,⟨(R u57 Z2947 57),(R Z6514 u24 24),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4291 u90 90) u114 114),(R Z7482 u80 80),(R Z268 u14 14)⟩,⟨(R u71 Z1163 71),(R Z5094 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),Z5532,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3335,Z6794,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z428 65),Z4450,(R Z7637 u24 24),(R u65 Z428 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5201 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2259,(R Z5657 u114 114),Z2259,Z2259⟩,⟨Z3564,(R Z6899 u52 52),Z3564,Z3564⟩⟩,⟨⟨(R u78 Z686 78),(R Z4706 u127 127),(R Z7810 u52 52),(R u78 Z686 78)⟩,⟨(R Z1657 u80 80),Z5305,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5827 u114 114) u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3787,Z7040,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4166 u84 84) u114 114),Z7320,(R u1 Z41 1)⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),Z4861,(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨Z1902,(R Z5437 u114 114),Z1902,Z1902⟩,⟨(R u57 Z3019 57),Z6678,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4328,(R Z7517 u24 24),(R u7 Z305 7)⟩,⟨Z1235,(R Z5117 u84 84),Z1235,Z1235⟩,⟨Z2074,(R Z5565 u127 127),Z2074,Z2074⟩,⟨Z3382,(R Z6827 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z514,Z4495,(R (R (R Z7693 u24 24) u28 28) u108 108),Z514⟩,⟨(R Z1497 u125 125),Z5224,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2347 u125 125),(R Z5692 u127 127),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3613,(R Z6934 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4767 u84 84) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1713,(R Z5330 u90 90),Z1713,Z1713⟩,⟨Z2655,(R Z5986 u24 24),Z2655,Z2655⟩,⟨Z3854,(R Z7096 u24 24),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4215,(R Z7399 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4897 u127 127),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u46 Z1942 46),Z5466,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6734,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4364,(R Z7548 u108 108),(R u71 Z326 71)⟩,⟨Z1341,(R Z5140 u84 84),Z1341,Z1341⟩,⟨(R u121 Z2128 121),Z5596,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3430,(R Z6847 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z551,Z4570,(R Z7733 u28 28),Z551⟩,⟨Z1571,Z5247,Z1571,Z1571⟩,⟨(R u107 Z2434 107),Z5730,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3649,Z6964,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z817 1),(R Z4787 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,(R Z5352 u90 90),Z1760,Z1760⟩,⟨(R u117 Z2748 117),Z6178,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3886,(R Z7148 u108 108),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4006,Z7215,(R u1 Z13 1)⟩,⟨Z881,Z4815,Z881,Z881⟩,⟨Z1822,(R (R Z5381 u90 90) u127 127),Z1822,Z1822⟩,⟨Z2842,(R Z6394 u52 52),Z2842,Z2842⟩⟩,⟨⟨(R Z191 u84 84),(R Z4264 u90 90),(R (R Z7448 u28 28) u80 80),(R Z191 u84 84)⟩,⟨Z1126,(R (R Z5078 u84 84) u90 90),Z1126,Z1126⟩,⟨(R u7 Z1990 7),Z5511,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6762 u52 52),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4424,(R Z7592 u28 28),(R u71 Z370 71)⟩,⟨Z1389,(R (R Z5181 u84 84) u114 114),Z1389,Z1389⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z5632 u114 114),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3515,Z6887,Z3515,Z3515⟩⟩,⟨⟨(R Z621 u14 14),(R Z4671 u127 127),(R (R Z7768 u28 28) u52 52),(R Z621 u14 14)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),Z5285,(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z5774 u114 114),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3753,(R (R Z6997 u28 28) u108 108),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4135 u84 84),(R Z7256 u28 28),(R u65 Z29 65)⟩,⟨Z941,Z4839,Z941,Z941⟩,⟨Z1857,Z5419,Z1857,Z1857⟩,⟨(R u121 Z2952 121),(R Z6534 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4306 u90 90),(R Z7491 u28 28),(R u78 Z284 78)⟩,⟨(R u71 Z1171 71),(R (R Z5101 u84 84) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,Z5537,Z2030,Z2030⟩,⟨Z3351,(R Z6802 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z440,Z4464,(R (R Z7648 u28 28) u108 108),Z440⟩,⟨Z1461,(R (R Z5207 u90 90) u127 127),Z1461,Z1461⟩,⟨(R Z2264 u43 43),Z5664,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3572,(R Z6906 u24 24),Z3572,Z3572⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R Z4751 u84 84),(R (R Z7828 u52 52) u108 108),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R u1 Z1666 1),(R Z5314 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u52 52),(R Z5838 u114 114),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3823,(R Z7049 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4172 u84 84),Z7334,(R u1 Z45 1)⟩,⟨(R Z1048 u53 53),Z4876,(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨(R u117 Z1911 117),Z5447,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z3031 57),(R Z6702 u52 52),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4338,(R Z7522 u28 28),(R u7 Z312 7)⟩,⟨(R u57 Z1248 57),(R Z5122 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2080 u120 120),(R Z5571 u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3388,(R Z6832 u24 24),Z3388,Z3388⟩⟩,⟨⟨(R Z519 u43 43),Z4515,(R (R Z7701 u24 24) u108 108),(R Z519 u43 43)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5229 u114 114),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5700,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3617,(R (R Z6942 u80 80) u108 108),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z746 71),Z4772,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,(R Z5335 u90 90),Z1729,Z1729⟩,⟨Z2661,(R Z6014 u108 108),Z2661,Z2661⟩,⟨Z3861,Z7115,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4227,(R (R Z7407 u80 80) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5059 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1957,Z5481,Z1957,Z1957⟩,⟨Z3119,Z6739,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z330 71),Z4372,(R Z7567 u24 24),(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),(R (R Z5147 u84 84) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2149 46),Z5601,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3445,Z6858,Z3445,Z3445⟩⟩,⟨⟨Z559,(R Z4586 u127 127),(R (R Z7737 u28 28) u108 108),Z559⟩,⟨Z1580,(R Z5252 u114 114),Z1580,Z1580⟩,⟨Z2454,Z5736,Z2454,Z2454⟩,⟨Z3663,Z6975,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z845 65),(R Z4792 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1764 u114 114),(R (R Z5357 u90 90) u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u117 Z2758 117),(R Z6226 u52 52),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨(R Z3979 u84 84),Z7158,(R Z3979 u84 84),(R Z3979 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4023,Z7231,(R u1 Z17 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4820 u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1829,(R Z5395 u90 90),Z1829,Z1829⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6434 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4274 u90 90),(R (R Z7452 u28 28) u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5083 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),Z5519,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6782 u24 24) u80 80),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4431,(R Z7596 u28 28),(R u1 Z392 1)⟩,⟨Z1393,(R (R Z5192 u84 84) u127 127),Z1393,Z1393⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z5638 u114 114),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3522,(R Z6891 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u78 Z631 78),(R Z4687 u114 114),Z7777,(R u78 Z631 78)⟩,⟨Z1637,(R Z5291 u127 127),Z1637,Z1637⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5782 u127 127),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3762,Z7019,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4144 u84 84),Z7273,(R u65 Z33 65)⟩,⟨(R Z964 u84 84),Z4844,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1866 u108 108),Z5424,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2957 121),(R (R Z6554 u28 28) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z289,(R (R Z4311 u90 90) u127 127),Z7504,Z289⟩,⟨Z1210,(R Z5105 u84 84),Z1210,Z1210⟩,⟨(R u56 Z2047 56),Z5544,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3357,Z6810,Z3357,Z3357⟩⟩,⟨⟨Z470,Z4471,Z7657,Z470⟩,⟨(R (R Z1472 u30 30) u61 61),Z5212,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2332,(R Z5671 u127 127),Z2332,Z2332⟩,⟨Z3591,Z6920,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z707 7),(R Z4756 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R Z5319 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2642,(R Z5846 u127 127),Z2642,Z2642⟩,⟨Z3827,(R Z7075 u80 80),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4186 u84 84) u127 127),(R Z7347 u24 24),(R u65 Z65 65)⟩,⟨(R u117 Z1056 117),(R Z4882 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1925,(R Z5453 u127 127),Z1925,Z1925⟩,⟨(R u121 Z3048 121),(R Z6720 u24 24),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4343,(R (R Z7527 u28 28) u108 108),(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),(R Z5128 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5579,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3415,(R (R Z6837 u24 24) u52 52),Z3415,Z3415⟩⟩,⟨⟨Z531,Z4535,(R Z7713 u24 24),Z531⟩,⟨Z1553,Z5235,Z1553,Z1553⟩,⟨Z2404,Z5710,Z2404,Z2404⟩,⟨Z3633,(R Z6949 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R Z754 u80 80),Z4777,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1739,(R Z5341 u90 90),Z1739,Z1739⟩,⟨Z2665,(R Z6058 u24 24),Z2665,Z2665⟩,⟨Z3866,(R Z7123 u24 24),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z141,Z4235,(R Z7416 u80 80),Z141⟩,⟨Z1105,(R Z5063 u84 84),Z1105,Z1105⟩,⟨Z1966,(R Z5488 u114 114),Z1966,Z1966⟩,⟨(R u126 Z3200 126),(R Z6746 u52 52),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z334,Z4391,(R Z7579 u24 24),Z334⟩,⟨Z1372,(R Z5152 u84 84),Z1372,Z1372⟩,⟨Z2171,(R Z5607 u127 127),Z2171,Z2171⟩,⟨Z3470,Z6864,Z3470,Z3470⟩⟩,⟨⟨Z574,Z4643,(R (R Z7746 u28 28) u52 52),Z574⟩,⟨Z1585,Z5258,Z1585,Z1585⟩,⟨Z2459,(R (R Z5742 u114 114) u127 127),Z2459,Z2459⟩,⟨Z3689,Z6979,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4798 u90 90) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,(R Z5363 u90 90),Z1788,Z1788⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z6310 u28 28) u80 80),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨(R Z3985 u90 90),Z7181,(R Z3985 u90 90),(R Z3985 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4042,(R (R Z7244 u24 24) u108 108),(R u65 Z21 65)⟩,⟨Z917,Z4826,Z917,Z917⟩,⟨(R Z1844 u52 52),(R Z5401 u90 90),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z2939 57),(R Z6498 u24 24),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4286 u90 90),(R Z7461 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5089 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2012 71),Z5525,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3323,(R Z6787 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z421 65),Z4443,(R Z7623 u108 108),(R u65 Z421 65)⟩,⟨Z1439,(R Z5196 u90 90),Z1439,Z1439⟩,⟨Z2255,(R Z5652 u127 127),Z2255,Z2255⟩,⟨Z3530,Z6895,Z3530,Z3530⟩⟩,⟨⟨Z644,(R (R Z4692 u114 114) u127 127),Z7798,Z644⟩,⟨Z1650,(R Z5297 u127 127),Z1650,Z1650⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5821,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3778,(R Z7034 u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4159 u84 84),(R (R Z7288 u52 52) u108 108),(R u1 Z37 1)⟩,⟨Z969,(R Z4853 u114 114),Z969,Z969⟩,⟨(R Z1894 u53 53),Z5432,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6602,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u78 Z293 78),Z4316,(R Z7513 u24 24),(R u78 Z293 78)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5113 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2061,(R Z5550 u127 127),Z2061,Z2061⟩,⟨Z3375,Z6817,Z3375,Z3375⟩⟩,⟨⟨Z481,Z4482,(R (R Z7689 u24 24) u28 28),Z481⟩,⟨Z1487,Z5217,Z1487,Z1487⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5686 u127 127),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3606,Z6929,Z3606,Z3606⟩⟩,⟨⟨(R u7 Z716 7),(R Z4761 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R (R Z5326 u90 90) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,(R (R Z5862 u114 114) u127 127),Z2646,Z2646⟩,⟨Z3832,(R Z7084 u24 24),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4195,Z7378,(R u65 Z69 65)⟩,⟨(R u117 Z1067 117),(R Z4888 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u46 Z1933 46),(R Z5458 u114 114),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z3071,(R Z6727 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z321 71),(R Z4347 u114 114),Z7534,(R u71 Z321 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5133 u84 84),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5590,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3424,(R Z6841 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z546,Z4562,(R (R Z7723 u24 24) u108 108),Z546⟩,⟨Z1560,Z5240,Z1560,Z1560⟩,⟨(R u107 Z2428 107),(R Z5716 u127 127),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3642,(R Z6957 u52 52),Z3642,Z3642⟩⟩,⟨⟨(R Z780 u14 14),(R Z4783 u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1751,(R (R Z5346 u90 90) u114 114),Z1751,Z1751⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6114,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3881,(R (R Z7135 u28 28) u52 52),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z163,Z4248,(R Z7431 u80 80),Z163⟩,⟨Z1115,(R Z5068 u84 84),Z1115,Z1115⟩,⟨(R Z1974 u110 110),(R Z5494 u114 114),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3206 126),Z6752,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4403,(R Z7583 u24 24),(R u7 Z339 7)⟩,⟨Z1376,(R (R Z5166 u84 84) u114 114),Z1376,Z1376⟩,⟨(R (R Z2188 u108 108) u110 110),Z5612,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3498,(R Z6874 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z593 u80 80),(R Z4648 u127 127),(R (R Z7752 u28 28) u52 52),(R Z593 u80 80)⟩,⟨(R Z1601 u127 127),Z5266,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u46 Z2467 46),(R Z5762 u114 114),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3708,(R Z6985 u24 24),Z3708,Z3708⟩⟩,⟨⟨Z864,Z4803,Z864,Z864⟩,⟨(R u107 Z1796 107),(R Z5368 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z6334 u80 80) u108 108),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,⟨Z3990,(R Z7195 u80 80),Z3990,Z3990⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4001,(R Z7204 u24 24),(R u1 Z7 1)⟩,⟨Z878,(R Z4812 u127 127),Z878,Z878⟩,⟨Z1818,(R (R Z5376 u90 90) u114 114),Z1818,Z1818⟩,⟨(R u56 Z2831 56),Z6370,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4259 u90 90),(R (R (R Z7442 u24 24) u52 52) u80 80),(R Z188 u84 84)⟩,⟨Z1123,(R (R Z5075 u84 84) u90 90),Z1123,Z1123⟩,⟨(R u7 Z1984 7),(R Z5508 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6757,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4419 u127 127),(R Z7589 u28 28),(R u71 Z364 71)⟩,⟨Z1385,(R Z5173 u84 84),Z1385,Z1385⟩,⟨(R u107 Z2233 107),Z5627,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3509,Z6884,Z3509,Z3509⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4666,(R (R Z7761 u28 28) u52 52),(R (R Z598 u80 80) u108 108)⟩,⟨Z1606,Z5272,Z1606,Z1606⟩,⟨(R (R Z2501 u108 108) u110 110),Z5769,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3732,(R (R Z6990 u24 24) u52 52),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4127 u84 84) u90 90),(R Z7252 u28 28),(R u65 Z26 65)⟩,⟨Z935,Z4836,Z935,Z935⟩,⟨Z1851,(R Z5410 u90 90),Z1851,Z1851⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6518 u24 24) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4292 u90 90) u114 114),(R (R (R Z7484 u52 52) u80 80) u108 108),(R Z269 u14 14)⟩,⟨(R u71 Z1165 71),(R Z5095 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),Z5534,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3337,(R Z6795 u24 24),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z430 65),Z4451,(R (R Z7639 u24 24) u108 108),(R u65 Z430 65)⟩,⟨(R Z1445 u84 84),(R (R Z5202 u90 90) u114 114),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2260,Z5658,Z2260,Z2260⟩,⟨Z3566,Z6900,Z3566,Z3566⟩⟩,⟨⟨(R u78 Z695 78),(R Z4707 u127 127),(R (R Z7813 u52 52) u108 108),(R u78 Z695 78)⟩,⟨(R Z1658 u80 80),(R Z5306 u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5830,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3789,(R Z7042 u24 24),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4168 u84 84) u114 114),(R Z7322 u28 28),(R u1 Z42 1)⟩,⟨Z1023,(R Z4862 u114 114),Z1023,Z1023⟩,⟨(R u117 Z1903 117),Z5441,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z3020 57),(R Z6682 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4330,(R (R Z7518 u24 24) u108 108),(R u7 Z306 7)⟩,⟨(R u57 Z1239 57),(R Z5119 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2077 u120 120),(R Z5566 u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3384,(R (R Z6829 u24 24) u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z515 u43 43),Z4506,(R (R (R Z7695 u24 24) u28 28) u52 52),(R Z515 u43 43)⟩,⟨(R Z1498 u125 125),Z5225,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5693 u114 114),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3614,(R Z6938 u80 80),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z725 7),(R Z4768 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,(R Z5332 u90 90),Z1723,Z1723⟩,⟨Z2658,(R Z5990 u28 28),Z2658,Z2658⟩,⟨Z3858,(R Z7097 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4223,(R (R Z7400 u24 24) u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z4903 u127 127),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z1951,(R Z5467 u114 114),Z1951,Z1951⟩,⟨Z3106,Z6735,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z327 71),(R Z4366 u127 127),(R Z7557 u108 108),(R u71 Z327 71)⟩,⟨Z1358,(R Z5141 u84 84),Z1358,Z1358⟩,⟨Z2136,(R Z5597 u127 127),Z2136,Z2136⟩,⟨Z3433,(R Z6852 u108 108),Z3433,Z3433⟩⟩,⟨⟨Z553,Z4571,(R Z7734 u28 28),Z553⟩,⟨Z1572,Z5248,Z1572,Z1572⟩,⟨(R u107 Z2438 107),(R Z5731 u127 127),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3651,Z6968,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z823 1),(R Z4788 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1761 u114 114),(R Z5353 u90 90),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2749 117),(R Z6190 u24 24),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3895,Z7153,Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4010,(R Z7216 u24 24),(R u1 Z14 1)⟩,⟨Z882,Z4816,Z882,Z882⟩,⟨Z1823,(R Z5390 u90 90),Z1823,Z1823⟩,⟨(R Z2851 u53 53),(R Z6406 u24 24),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4268 u90 90),(R (R (R Z7449 u28 28) u80 80) u108 108),(R Z192 u84 84)⟩,⟨Z1127,(R (R Z5080 u84 84) u90 90),Z1127,Z1127⟩,⟨(R u7 Z1992 7),Z5513,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3302 126),Z6773,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z386 u80 80),Z4427,(R (R Z7593 u28 28) u108 108),(R Z386 u80 80)⟩,⟨Z1390,(R (R (R Z5182 u84 84) u114 114) u127 127),Z1390,Z1390⟩,⟨(R (R u107 Z2237 107) u108 108),Z5633,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3517,Z6888,Z3517,Z3517⟩⟩,⟨⟨Z625,(R Z4674 u114 114),Z7769,Z625⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5286 u114 114),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z5777 u114 114),Z2507,Z2507⟩,⟨Z3754,(R (R Z6999 u28 28) u52 52),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4139 u84 84),Z7258,(R u65 Z30 65)⟩,⟨Z943,Z4841,Z943,Z943⟩,⟨Z1860,Z5420,Z1860,Z1860⟩,⟨(R u121 Z2953 121),(R Z6538 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z286,(R Z4307 u90 90),Z7493,Z286⟩,⟨(R u71 Z1172 71),(R Z5102 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2042 56),Z5540,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3352,(R Z6804 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z456,(R Z4466 u127 127),(R Z7649 u28 28),Z456⟩,⟨(R (R Z1469 u30 30) u61 61),Z5208,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2295,Z5665,Z2295,Z2295⟩,⟨Z3575,Z6910,Z3575,Z3575⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4752 u84 84) u90 90),(R Z7843 u108 108),(R (R u78 Z703 78) u110 110)⟩,⟨(R u1 Z1672 1),(R Z5315 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2635 u52 52),(R Z5841 u114 114),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3824,(R Z7051 u52 52),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4181 u84 84),Z7338,(R u65 Z62 65)⟩,⟨(R Z1049 u53 53),(R Z4877 u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1914 117),(R Z5448 u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3033 57),(R Z6710 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4339,(R Z7523 u28 28),(R u7 Z314 7)⟩,⟨(R u121 Z1274 121),(R Z5125 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2081 u120 120),(R Z5572 u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3390,(R Z6833 u24 24),Z3390,Z3390⟩⟩,⟨⟨(R u107 Z523 107),Z4523,(R (R Z7703 u24 24) u52 52),(R u107 Z523 107)⟩,⟨(R u126 Z1541 126),Z5230,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5701 u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3619,(R Z6945 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z748 71),Z4773,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1734,(R Z5338 u90 90),Z1734,Z1734⟩,⟨Z2662,(R Z6022 u52 52),Z2662,Z2662⟩,⟨Z3862,(R Z7119 u24 24),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4229 u114 114),(R (R Z7409 u52 52) u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5060 u84 84),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z1960,(R Z5482 u114 114),Z1960,Z1960⟩,⟨(R Z3120 u108 108),Z6740,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z331 71),Z4379,(R Z7568 u28 28),(R u71 Z331 71)⟩,⟨Z1368,(R Z5149 u84 84),Z1368,Z1368⟩,⟨Z2151,(R Z5602 u114 114),Z2151,Z2151⟩,⟨Z3446,(R Z6859 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z561,(R Z4587 u127 127),(R (R Z7739 u28 28) u52 52),Z561⟩,⟨Z1581,Z5253,Z1581,Z1581⟩,⟨(R u46 Z2455 46),(R Z5737 u127 127),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3665,Z6976,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4793 u90 90) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,(R Z5358 u90 90),Z1765,Z1765⟩,⟨(R u117 Z2761 117),(R Z6294 u80 80),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨(R Z3980 u84 84),(R Z7165 u52 52),(R Z3980 u84 84),(R Z3980 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4026 u114 114),(R (R Z7238 u24 24) u28 28),(R u1 Z18 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4821,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1831,(R (R Z5396 u90 90) u127 127),Z1831,Z1831⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z6442 u52 52),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4275 u90 90),(R Z7454 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),Z5521,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3318,(R (R Z6783 u28 28) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z398 1),Z4432,(R Z7608 u108 108),(R u1 Z398 1)⟩,⟨Z1426,(R Z5193 u90 90),Z1426,Z1426⟩,⟨(R u107 Z2241 107),(R Z5641 u114 114),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3524,Z6892,Z3524,Z3524⟩⟩,⟨⟨(R u78 Z632 78),(R Z4688 u114 114),(R Z7778 u108 108),(R u78 Z632 78)⟩,⟨Z1639,(R Z5292 u114 114),Z1639,Z1639⟩,⟨(R u121 Z2547 121),(R Z5788 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3763,(R Z7023 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4147 u84 84),(R Z7274 u108 108),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),Z4847,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1868 u108 108),(R Z5425 u114 114),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u121 Z2961 121),(R (R Z6562 u28 28) u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4312 u90 90) u127 127),Z7506,(R u78 Z290 78)⟩,⟨Z1222,(R Z5107 u84 84),Z1222,Z1222⟩,⟨Z2052,(R Z5545 u114 114),Z2052,Z2052⟩,⟨Z3359,Z6811,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z473 78),Z4473,Z7661,(R u78 Z473 78)⟩,⟨Z1476,Z5214,Z1476,Z1476⟩,⟨Z2334,(R Z5681 u114 114),Z2334,Z2334⟩,⟨Z3593,Z6925,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z710 7),(R Z4757 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R Z5320 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2643,(R Z5852 u127 127),Z2643,Z2643⟩,⟨Z3828,(R (R Z7078 u80 80) u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4187 u84 84) u127 127),(R Z7350 u24 24),(R u65 Z66 65)⟩,⟨(R u117 Z1058 117),(R Z4883 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u46 Z1926 46),Z5454,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6721 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4344,(R (R Z7529 u28 28) u52 52),(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),(R Z5130 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),(R Z5586 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3417,(R Z6838 u24 24),Z3417,Z3417⟩⟩,⟨⟨(R u107 Z535 107),Z4546,(R (R Z7714 u24 24) u108 108),(R u107 Z535 107)⟩,⟨Z1554,Z5236,Z1554,Z1554⟩,⟨(R Z2423 u43 43),(R Z5711 u114 114),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3635,Z6950,Z3635,Z3635⟩⟩,⟨⟨Z777,(R Z4778 u114 114),Z777,Z777⟩,⟨Z1740,(R Z5342 u90 90),Z1740,Z1740⟩,⟨Z2700,(R Z6062 u28 28),Z2700,Z2700⟩,⟨Z3868,(R (R Z7126 u24 24) u52 52),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z160,Z4245,(R Z7422 u80 80),Z160⟩,⟨Z1108,(R Z5065 u84 84),Z1108,Z1108⟩,⟨Z1969,Z5489,Z1969,Z1969⟩,⟨(R u126 Z3201 126),(R Z6749 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4396,(R Z7580 u24 24),(R u7 Z335 7)⟩,⟨Z1373,(R Z5155 u84 84),Z1373,Z1373⟩,⟨(R (R Z2183 u108 108) u110 110),Z5609,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3471,(R Z6865 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z575,Z4644,(R Z7747 u28 28),Z575⟩,⟨Z1590,Z5260,Z1590,Z1590⟩,⟨Z2461,Z5745,Z2461,Z2461⟩,⟨Z3690,Z6981,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z854 65),Z4799,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1790 u43 43),(R Z5365 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6318 u80 80),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨(R Z3986 u90 90),(R Z7188 u80 80),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4044,(R (R Z7246 u24 24) u52 52),(R u65 Z22 65)⟩,⟨Z922,Z4828,Z922,Z922⟩,⟨Z1845,(R (R Z5402 u90 90) u127 127),Z1845,Z1845⟩,⟨(R u57 Z2940 57),(R Z6502 u24 24),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4288 u90 90),(R Z7469 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5090 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),(R Z5526 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3326,(R (R Z6789 u80 80) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z422 65),Z4444,(R Z7629 u108 108),(R u65 Z422 65)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5197 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2256,Z5653,Z2256,Z2256⟩,⟨Z3531,Z6896,Z3531,Z3531⟩⟩,⟨⟨Z651,Z4702,(R Z7799 u108 108),Z651⟩,⟨(R Z1653 u80 80),(R Z5298 u114 114),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5822 u127 127),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3780,Z7035,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4162 u84 84),(R Z7295 u80 80),(R u1 Z38 1)⟩,⟨Z973,Z4857,Z973,Z973⟩,⟨(R Z1897 u53 53),Z5433,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6614 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z296,Z4319,(R Z7514 u24 24),Z296⟩,⟨(R Z1232 u120 120),(R (R Z5114 u84 84) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2067,Z5559,Z2067,Z2067⟩,⟨Z3376,(R Z6818 u24 24),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z484 78),Z4487,(R (R Z7690 u24 24) u28 28),(R u78 Z484 78)⟩,⟨Z1490,Z5220,Z1490,Z1490⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5687 u114 114),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3608,(R Z6930 u52 52),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4762 u84 84) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z5327 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,(R Z5868 u127 127),Z2647,Z2647⟩,⟨Z3833,Z7088,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4199,(R Z7384 u108 108),(R u65 Z70 65)⟩,⟨Z1070,(R Z4892 u114 114),Z1070,Z1070⟩,⟨(R u46 Z1935 46),Z5462,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6729 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4350,(R Z7535 u108 108),(R u71 Z322 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5136 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5591,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3425,(R Z6843 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z547,Z4564,(R (R Z7727 u24 24) u108 108),Z547⟩,⟨Z1563,(R Z5241 u114 114),Z1563,Z1563⟩,⟨Z2429,Z5725,Z2429,Z2429⟩,⟨Z3644,Z6959,Z3644,Z3644⟩⟩,⟨⟨Z783,(R Z4784 u90 90),Z783,Z783⟩,⟨Z1753,(R Z5347 u90 90),Z1753,Z1753⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6126 u24 24),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3882,(R Z7141 u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z164,(R Z4250 u127 127),(R (R Z7435 u24 24) u80 80),Z164⟩,⟨Z1116,(R Z5071 u84 84),Z1116,Z1116⟩,⟨(R Z1975 u110 110),(R Z5497 u114 114),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3208 126),(R Z6753 u24 24),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4414,(R (R Z7584 u24 24) u108 108),(R u7 Z341 7)⟩,⟨Z1378,(R Z5167 u84 84),Z1378,Z1378⟩,⟨(R u107 Z2226 107),Z5615,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3500,(R Z6876 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4650 u114 114),(R (R Z7755 u28 28) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R Z1602 u127 127),(R Z5267 u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u46 Z2469 46),Z5763,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3713,(R Z6986 u24 24),Z3713,Z3713⟩⟩,⟨⟨Z873,Z4805,Z873,Z873⟩,⟨(R u107 Z1799 107),(R Z5371 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6338 u80 80),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨Z3994,(R (R Z7198 u80 80) u108 108),Z3994,Z3994⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40331 ok40331)
