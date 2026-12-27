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
private def s35117 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94567328481320) (lf 7010528450110397169700) (lf 57349)) (node (lf 1351717) (lf 8265042148516679974936) (lf 1351717) (lf 1351717)) (node (lf 114912455614661) (lf 954863183272247350) (lf 114912455614661) (lf 114912455614661)) (node (lf 811059) (lf 7305541231908302716936) (lf 811059) (lf 811059))) (node (node (lf 79791760605869320014209030) (lf 119856096297012) (lf 15570763864) (lf 79791760605869320014209030)) (node (lf 8707709974640019669132) (lf 105559827677224) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972619) (lf 9150539929242110165056) (lf 14966972619) (lf 14966972619)) (node (lf 3449251) (lf 882780299661443080) (lf 3449251) (lf 3449251))) (node (node (lf 5435957257) (lf 1008911878976176192) (lf 5435957257) (lf 5435957257)) (node (lf 135802505322663) (lf 837764097147093036) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426865689) (lf 1117009263874310228) (lf 66526426865689) (lf 66526426865689)) (node (lf 3457325) (lf 855760900920426508) (lf 3457325) (lf 3457325))) (node (node (lf 84122707067016) (lf 126452897923174) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115691421881) (lf 1116998268757737524) (lf 106115691421881) (lf 106115691421881)) (node (lf 195719848542276) (lf 134703328296992) (lf 195719848542276) (lf 195719848542276)) (node (lf 3539301) (lf 101165136805910) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335429) (lf 123154362794024) (lf 999889283538681892) (lf 1335429)) (node (lf 1368103) (lf 9150593950447406153752) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 8043645209526441345082) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523817079) (lf 828744803935240200) (lf 8523817079) (lf 8523817079))) (node (node (lf 1400971) (lf 837769595577647158) (lf 999906875724726340) (lf 1400971)) (node (lf 12819226791) (lf 112158642372648) (lf 12819226791) (lf 12819226791)) (node (lf 114912724066449) (lf 8486421118188385828936) (lf 114912724066449) (lf 114912724066449)) (node (lf 3326221) (lf 6272559594774731063308) (lf 3326221) (lf 3326221))) (node (node (lf 10403111059) (lf 981894678989979720) (lf 10403111059) (lf 10403111059)) (node (lf 1116998273120780440) (lf 900814491930394668) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 120410617757850) (lf 1035951068054077536) (lf 120410617757850) (lf 120410617757850)) (node (lf 3391803) (lf 675621313871790100) (lf 3391803) (lf 3391803))) (node (node (lf 120409073868947) (lf 1116976278524985368) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 112158642372660) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288199) (lf 1103486373450989606) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408249) (lf 828753601236353050) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483101701) (lf 837764092583575559) (lf 7674737338654227218470) (lf 2483101701)) (node (lf 2751782949) (lf 102258474123304) (lf 2751782949) (lf 2751782949)) (node (lf 5167996941) (lf 8265096210403906191418) (lf 5167996941) (lf 5167996941)) (node (lf 25233924184) (lf 74772696530952) (lf 25233924184) (lf 25233924184))) (node (node (lf 7527046280383705464964) (lf 1116992772206690358) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 126452293746728) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 1035937872303915080) (lf 1728707) (lf 1728707)) (node (lf 3293463) (lf 6125012663782550487052) (lf 3293463) (lf 3293463))) (node (node (lf 954846693886673028) (lf 1117004865827602443) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855787295844155546) (lf 1008900881242652716) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101321435) (lf 1103490769484300296) (lf 15101321435) (lf 15101321435)) (node (lf 3162439) (lf 8191120062033862934548) (lf 3162439) (lf 3162439))) (node (node (lf 2080595991) (lf 837753097467363352) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342661) (lf 126450683117620) (lf 112713432342661) (lf 112713432342661)) (node (lf 16644907208) (lf 134706147819630) (lf 16644907208) (lf 16644907208)) (node (lf 94567060045835) (lf 936839987327189024) (lf 94567060045835) (lf 94567060045835)))) (node (node (node (lf 13221666949) (lf 1116987274916986924) (lf 891817192172601406) (lf 13221666949)) (node (lf 11745452195) (lf 1116992771199516712) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 7822320312737077985344) (lf 1695823) (lf 1695823)) (node (lf 69826438225983) (lf 747672310840082440) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433739) (lf 102263642112058) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 7527091331768779194412) (lf 34638307581975) (lf 34638307581975)) (node (lf 14161600663) (lf 1008918473428697164) (lf 14161600663) (lf 14161600663)) (node (lf 3309861) (lf 7010501415318493364236) (lf 3309861) (lf 3309861))) (node (node (lf 18143619768341) (lf 123152013983755) (lf 18143619768341) (lf 18143619768341)) (node (lf 96111964126363120197550110) (lf 100064014286900) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332287299617) (lf 1103489670777962516) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490133) (lf 738672804677025814) (lf 3490133) (lf 3490133))) (node (node (lf 10625756967207516225552) (lf 7084387477402337886232) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13490512067) (lf 8265006136212335362102) (lf 13490512067) (lf 13490512067)) (node (lf 1941677) (lf 1103503968455868496) (lf 1941677) (lf 1941677)) (node (lf 864774695634010119) (lf 127556636950560) (lf 864774695634010119) (lf 864774695634010119))))) (node (node (node (node (lf 548869) (lf 100059182333963) (lf 855785095276511268) (lf 548869)) (node (lf 55528894308389) (lf 918817893578801176) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912455614601) (lf 981884781036519478) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007251) (lf 666607513789169672) (lf 2007251) (lf 2007251))) (node (node (lf 684626317392527492) (lf 9060515892) (lf 7674728344649111994430) (lf 684626317392527492)) (node (lf 385063) (lf 954873077803057192) (lf 385063) (lf 385063)) (node (lf 16040845519) (lf 8486484164185122619456) (lf 16040845519) (lf 16040845519)) (node (lf 3383707) (lf 891787498916200456) (lf 3383707) (lf 3383707))) (node (node (lf 9731940489) (lf 1035933476472012864) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 8043645201829859950636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426767385) (lf 1117009264277127252) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244337) (lf 909804096448970764) (lf 3244337) (lf 3244337))) (node (node (lf 101165338624136) (lf 774702701744554008) (lf 101165338624136) (lf 101165338624136)) (node (lf 140750441922748) (lf 981894675969933364) (lf 140750441922748) (lf 140750441922748)) (node (lf 195719848296484) (lf 134705073340448) (lf 195719848296484) (lf 195719848296484)) (node (lf 3285391) (lf 855766398478565398) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335431) (lf 126452897726504) (lf 882806693175001126) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 94561490010152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 7527172404258653405242) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523800631) (lf 7674521149379438624776) (lf 8523800631) (lf 8523800631))) (node (node (lf 9887797105876965343236) (lf 900819985864507403) (lf 127556637098054) (lf 9887797105876965343236)) (node (lf 4362461229) (lf 1117009263874179112) (lf 4362461229) (lf 4362461229)) (node (lf 8265082710607389065360) (lf 8265096218100487585864) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3260687) (lf 7305577262904345001996) (lf 3260687) (lf 3260687))) (node (node (lf 14161240211) (lf 109960491728968) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629418) (lf 918828888695078956) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 745549) (lf 136347898544228) (lf 745549) (lf 745549)) (node (lf 3211583) (lf 891794094777696276) (lf 3211583) (lf 3211583))) (node (node (lf 12684845197) (lf 6862963498122637312024) (lf 12684845197) (lf 12684845197)) (node (lf 8338874188302428700867) (lf 1035944469373550644) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 1103496269055787046) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506553) (lf 909828290133966874) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630618117) (lf 918828887084204043) (lf 999890383050309670) (lf 4630618117)) (node (lf 1333088032240467976) (lf 116553870114856) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 114912724082829) (lf 8265123232001670463546) (lf 114912724082829) (lf 114912724082829)) (node (lf 9445854497302812360888) (lf 828752500516749320) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 647185) (lf 864793387331960843) (lf 647185) (lf 647185)) (node (lf 12550856883) (lf 900814488306352172) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 1117002667207360584) (lf 1744981) (lf 1744981)) (node (lf 3195163) (lf 693631314334793740) (lf 3195163) (lf 3195163))) (node (node (lf 10256524826167014998022) (lf 1035944471588290644) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12685107373) (lf 1116987273641754668) (lf 12685107373) (lf 12685107373)) (node (lf 15101321375) (lf 134705744773128) (lf 15101321375) (lf 15101321375)) (node (lf 3293511) (lf 1044939577087213588) (lf 3293511) (lf 3293511))) (node (node (lf 6375596055) (lf 954846689523826712) (lf 6375596055) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 126452293746740) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906660523) (lf 1103490773510832196) (lf 15906660523) (lf 15906660523)) (node (lf 9060728843) (lf 999892582073188384) (lf 9060728843) (lf 9060728843)))) (node (node (node (lf 188423) (lf 102258474123275) (lf 127556101013566) (lf 188423)) (node (lf 1417261) (lf 918836583665713192) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 9150485886046581620800) (lf 7449747535) (lf 7449747535)) (node (lf 1720444884026638398) (lf 1044928581165465608) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1695879) (lf 900825487650652224) (lf 1695879) (lf 1695879)) (node (lf 105015777091763) (lf 8486322023603420708908) (lf 105015777091763) (lf 105015777091763)) (node (lf 16577519767) (lf 1117004865827799116) (lf 16577519767) (lf 16577519767)) (node (lf 3260711) (lf 828753600296828940) (lf 3260711) (lf 3260711))) (node (node (lf 48930482233367) (lf 1117015860944044043) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691372703) (lf 954865381221548084) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101313232) (lf 1103512760522489876) (lf 15101313232) (lf 15101313232)) (node (lf 3342681) (lf 936831191234117654) (lf 3342681) (lf 3342681))) (node (node (lf 2885984291) (lf 8486340027006813945880) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 7822320307239519846454) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927759) (lf 16443572312) (lf 7449927759) (lf 7449927759)) (node (lf 918817895927611416) (lf 122052099637280) (lf 918817895927611416) (lf 918817895927611416))))) (node (node (node (node (lf 548875) (lf 109960223064104) (lf 7231979450987862016036) (lf 548875)) (node (lf 88253503491431971867082756) (lf 954846690597830680) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128106595131529) (lf 1116992771199893558) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023603) (lf 7231790284410349322248) (lf 2023603) (lf 2023603))) (node (node (lf 900803498022609030) (lf 136348502523956) (lf 936853182003937342) (lf 900803498022609030)) (node (lf 4228243499) (lf 1035937872303685672) (lf 4228243499) (lf 4228243499)) (node (lf 6510223437) (lf 1116998268758032448) (lf 6510223437) (lf 6510223437)) (node (lf 3260681) (lf 1044949471886704648) (lf 3260681) (lf 3260681))) (node (node (lf 1204243) (lf 1116998270033264704) (lf 1204243) (lf 1204243)) (node (lf 106115288719513) (lf 9150449846254446313516) (lf 106115288719513) (lf 106115288719513)) (node (lf 52232909840411) (lf 1117012562409193562) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424565) (lf 1071933684510818316) (lf 3424565) (lf 3424565))) (node (node (lf 10404368998033136959498) (lf 864774695634141208) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4765294659) (lf 1117002666804314164) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219110) (lf 1103489671851704356) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3441009) (lf 7674737329858134196246) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597579) (lf 9060728872) (lf 101166210547750) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 918828887084204072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198019) (lf 9150485882748046737466) (lf 13893198019) (lf 13893198019)) (node (lf 16712130743) (lf 738665108095631368) (lf 16712130743) (lf 16712130743))) (node (node (lf 112709673787525) (lf 954863185889493046) (lf 1071971067906162768) (lf 112709673787525)) (node (lf 4362444841) (lf 1117012562409111592) (lf 4362444841) (lf 4362444841)) (node (lf 1008921229187940496) (lf 981894676641169480) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3195157) (lf 8191020978444014092300) (lf 3195157) (lf 3195157))) (node (node (lf 46732801155093) (lf 1117002668079775816) (lf 46732801155093) (lf 46732801155093)) (node (lf 105016045559979) (lf 8265096202707324796972) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826911) (lf 1103464381204840456) (lf 1826911) (lf 1826911)) (node (lf 3408193) (lf 6125057704176870785044) (lf 3408193) (lf 3408193))) (node (node (lf 12617728140) (lf 7822194189957278826520) (lf 12617728140) (lf 12617728140)) (node (lf 55530505183301) (lf 119853479051316) (lf 55530505183301) (lf 55530505183301)) (node (lf 8781695141208057757862) (lf 1103489672254357546) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3416479) (lf 8191291202118238208026) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9463472261) (lf 981879286095626284) (lf 101166478983210) (lf 9463472261)) (node (lf 10994520702001000833034) (lf 136347495333928) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 114912724033677) (lf 9150593969139103825978) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105589) (lf 7674584199774221926408) (lf 2105589) (lf 2105589))) (node (node (lf 647215) (lf 954865384644313146) (lf 647215) (lf 647215)) (node (lf 12550824083) (lf 1008900880973856812) (lf 12550824083) (lf 12550824083)) (node (lf 12544182333624451366932) (lf 8486457149184428113996) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3178785) (lf 747674506507845644) (lf 3178785) (lf 3178785))) (node (node (lf 10268893331) (lf 116557293273172) (lf 10268893331) (lf 10268893331)) (node (lf 1548461) (lf 1116987274044571692) (lf 1548461) (lf 1548461)) (node (lf 1843297) (lf 1103473177566429196) (lf 1843297) (lf 1843297)) (node (lf 3244363) (lf 891794095985967124) (lf 3244363) (lf 3244363))) (node (node (lf 14966579355) (lf 1035911484024455192) (lf 14966579355) (lf 14966579355)) (node (lf 954875284611965060) (lf 7822257256844736544822) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16040681643) (lf 1103512763743715396) (lf 16040681643) (lf 16040681643)) (node (lf 83572212170776) (lf 122058139484192) (lf 83572212170776) (lf 83572212170776)))) (node (node (node (lf 1237127) (lf 109960491499572) (lf 1071964475802632260) (lf 1237127)) (node (lf 3020201997) (lf 102261292744744) (lf 3020201997) (lf 3020201997)) (node (lf 6375989319) (lf 8265060184905422045248) (lf 6375989319) (lf 6375989319)) (node (lf 141303889002688) (lf 127555697967112) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 7600842271574581133446) (lf 954868683179196480) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091735) (lf 7379535393577343860780) (lf 105015777091735) (lf 105015777091735)) (node (lf 135254024700054) (lf 8265123246295321624660) (lf 135254024700054) (lf 135254024700054)) (node (lf 3162411) (lf 7010528436916257636364) (lf 3162411) (lf 3162411))) (node (node (lf 48929945329673) (lf 136348502524004) (lf 48929945329673) (lf 48929945329673)) (node (lf 864796144299327662) (lf 102263037575220) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6913040483) (lf 1103486372377247766) (lf 6913040483) (lf 6913040483)) (node (lf 3318163) (lf 6125057705276382412822) (lf 3318163) (lf 3318163))) (node (node (lf 12013838499) (lf 8043645190834743672856) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 9150485880549023481910) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911055) (lf 5460866824533992112136) (lf 16040911055) (lf 16040911055)) (node (lf 1008889888475185176) (lf 130857453862944) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557292929064) (lf 1044939578160955428) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 9150566928849641881624) (lf 94569074278532) (lf 94569074278532)) (node (lf 8560226109437932765320) (lf 1116992771602710582) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1108019663920054450) (lf 675614713043927048) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 352267) (lf 8456142859) (lf 891820484265033796) (lf 352267)) (node (lf 7449600047) (lf 981896874993221672) (lf 7449600047) (lf 7449600047)) (node (lf 114912858317001) (lf 7822338331533634011208) (lf 114912858317001) (lf 114912858317001)) (node (lf 3195149) (lf 5682263784414951669772) (lf 3195149) (lf 3195149))) (node (node (lf 10134659219) (lf 918844280247222283) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897432) (lf 8043681230626878980140) (lf 105565532897432) (lf 105565532897432)) (node (lf 120410684874907) (lf 1035951066443448416) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408183) (lf 6051207677487115059220) (lf 3408183) (lf 3408183))) (node (node (lf 12550627475) (lf 981868287690604568) (lf 12550627475) (lf 12550627475)) (node (lf 13624713411) (lf 1008918473160097844) (lf 13624713411) (lf 13624713411)) (node (lf 128108608643239) (lf 134705745002532) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391859) (lf 999881586957287446) (lf 3391859) (lf 3391859)))) (node (node (node (lf 7158066364012550996100) (lf 94561490010123) (lf 855775194571587622) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 94564711235624) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 918836585276473402) (lf 1679437) (lf 1679437)) (node (lf 2039929) (lf 855758700152094728) (lf 2039929) (lf 2039929))) (node (node (lf 11610988677) (lf 1008906381418037302) (lf 130857453863000) (lf 11610988677)) (node (lf 532521) (lf 123153758814248) (lf 532521) (lf 532521)) (node (lf 14698586323) (lf 1008916274405441608) (lf 14698586323) (lf 14698586323)) (node (lf 3162391) (lf 6124994649384040972300) (lf 3162391) (lf 3162391))) (node (node (lf 14295408787) (lf 112156897542155) (lf 14295408787) (lf 14295408787)) (node (lf 105015911211163) (lf 954857687458938924) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913153249393756454942) (lf 1103473177297993736) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195205) (lf 7010510426915794632724) (lf 3195205) (lf 3195205))) (node (node (lf 2214846491) (lf 8486276976612030644248) (lf 2214846491) (lf 2214846491)) (node (lf 112713432342723) (lf 123152013983796) (lf 112713432342723) (lf 112713432342723)) (node (lf 136904835915977) (lf 134703463465030) (lf 136904835915977) (lf 136904835915977)) (node (lf 3441023) (lf 90165859352608) (lf 3441023) (lf 3441023)))) (node (node (node (lf 10000375941) (lf 94567328940076) (lf 7305793452179133595690) (lf 10000375941)) (node (lf 11745468587) (lf 900819985864507432) (lf 11745468587) (lf 11745468587)) (node (lf 936861435992506508) (lf 102263037919290) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007229) (lf 828753600028393480) (lf 2007229) (lf 2007229))) (node (node (lf 1302673) (lf 1035930175722176523) (lf 1302673) (lf 1302673)) (node (lf 1387137825643986964) (lf 94566456131628) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1098995421161226388) (lf 981896875664425036) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293473) (lf 76971719786508) (lf 3293473) (lf 3293473))) (node (node (lf 12282159251) (lf 1117012562409111563) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956087) (lf 918834384642424884) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018337) (lf 1103512759985618956) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244369) (lf 1044949472692011028) (lf 3244369) (lf 3244369))) (node (node (lf 999903581552459926) (lf 7084369463003828371480) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98531217785703672605851654) (lf 7379562420672666271798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857723052202) (lf 1103512763877933126) (lf 130857723052202) (lf 130857723052202)) (node (lf 83566373568523) (lf 127556100014112) (lf 83566373568523) (lf 83566373568523)))) (node (node (node (lf 40134926082057) (lf 116553870114823) (lf 127556637884486) (lf 40134926082057)) (node (lf 846771849111306380) (lf 918839882200645672) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448519) (lf 8043735284817523802176) (lf 14027448519) (lf 14027448519)) (node (lf 3252619) (lf 1044939576281907208) (lf 3252619) (lf 3252619))) (node (node (lf 139277) (lf 981890277923356683) (lf 139277) (lf 139277)) (node (lf 105015642841255) (lf 8264979109117012951084) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769429) (lf 981901275455766612) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309867) (lf 855785093665898508) (lf 3309867) (lf 3309867))) (node (node (lf 101715094462613) (lf 8456536075) (lf 101715094462613) (lf 101715094462613)) (node (lf 860289795624386718) (lf 981890277923356724) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007363) (lf 134705744920602) (lf 15504007363) (lf 15504007363)) (node (lf 3375461) (lf 828753600967917590) (lf 3375461) (lf 3375461))) (node (node (lf 15235080355) (lf 864774699795087384) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852101) (lf 918834386253217846) (lf 48933703852101) (lf 48933703852101)) (node (lf 24696963152) (lf 6124949611188743929864) (lf 24696963152) (lf 24696963152)) (node (lf 1116976279532273688) (lf 7453232293481722200100) (lf 1116976279532273688) (lf 1116976279532273688)))))) (node (node (node (node (node (lf 90117) (lf 9060122664) (lf 7231889378995314442276) (lf 90117)) (node (lf 55528894275619) (lf 900803495069286424) (lf 55528894275619) (lf 55528894275619)) (node (lf 128106595147973) (lf 9150539923744552026166) (lf 128106595147973) (lf 128106595147973)) (node (lf 1666396739890462770) (lf 7453115184498247565320) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 110510650499205) (lf 123154362794036) (lf 127558248497246) (lf 110510650499205)) (node (lf 1062952877763625100) (lf 1116998268757737512) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040714443) (lf 954868682575216704) (lf 16040714443) (lf 16040714443)) (node (lf 3482023) (lf 1044942874816839688) (lf 3482023) (lf 3482023))) (node (node (lf 270353) (lf 105562176782400) (lf 270353) (lf 270353)) (node (lf 135802505322647) (lf 7379562415175108132908) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769417) (lf 116556689080404) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522861) (lf 1044939576550342668) (lf 3522861) (lf 3522861))) (node (node (lf 101165338640532) (lf 126452293746699) (lf 101165338640532) (lf 101165338640532)) (node (lf 141300197744825) (lf 105561572507700) (lf 141300197744825) (lf 141300197744825)) (node (lf 195719848542244) (lf 134703462531104) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359079) (lf 127555698081814) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597573) (lf 123151745089547) (lf 127554355396644) (lf 1597573)) (node (lf 56628003282983) (lf 83571340247064) (lf 56628003282983) (lf 56628003282983)) (node (lf 12175202411205714526218) (lf 8265006138411358617658) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8121147495) (lf 7010438362724686807048) (lf 8121147495) (lf 8121147495))) (node (node (lf 1663115) (lf 864791193073483830) (lf 127556502880324) (lf 1663115)) (node (lf 16040452263) (lf 981901273039798312) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556881) (lf 9150503904843137646664) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162383) (lf 828743704692031500) (lf 3162383) (lf 3162383))) (node (node (lf 12013723795) (lf 981894675969933323) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261784) (lf 7822338316140471222316) (lf 136352328261784) (lf 136352328261784)) (node (lf 999919527894007962) (lf 1117015861346893920) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3440955) (lf 1044917586854330388) (lf 3440955) (lf 3440955))) (node (node (lf 8043618172539877081226) (lf 83571339755544) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235342531) (lf 981901273039798324) (lf 15235342531) (lf 15235342531)) (node (lf 128108608413863) (lf 1103489671985922086) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424633) (lf 7453232287984164061210) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630585349) (lf 837764092583575563) (lf 891803991590617126) (lf 4630585349)) (node (lf 22542605918217) (lf 105557411659816) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 954865382295502906) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303956300009) (lf 127552475889672) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 139275) (lf 1116992772475125814) (lf 139275) (lf 139275)) (node (lf 3691421747) (lf 819749693805723692) (lf 3691421747) (lf 3691421747)) (node (lf 1728659) (lf 1117002666804543560) (lf 1728659) (lf 1728659)) (node (lf 3326231) (lf 6272586616372495335436) (lf 3326231) (lf 3326231))) (node (node (lf 1237015) (lf 981901273039798283) (lf 1237015) (lf 1237015)) (node (lf 846779546229620890) (lf 8486511174787770613804) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025195727) (lf 1103492968507588616) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211591) (lf 855785094202769428) (lf 3211591) (lf 3211591))) (node (node (lf 4228112411) (lf 864774695634239512) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853765) (lf 136347495727156) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040960227) (lf 1103490773108179006) (lf 16040960227) (lf 16040960227)) (node (lf 105562176487435) (lf 91265370996768) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 13221798021) (lf 94567060717612) (lf 909831590682116158) (lf 13221798021)) (node (lf 12550791339) (lf 100064014286888) (lf 12550791339) (lf 12550791339)) (node (lf 5436465227) (lf 8043681241621995257920) (lf 5436465227) (lf 5436465227)) (node (lf 1720444884563640414) (lf 1044926382142177288) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1695883) (lf 102263037575179) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578662) (lf 7822239236948668891180) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577716423) (lf 9150593979034708475980) (lf 16577716423) (lf 16577716423)) (node (lf 3162407) (lf 7453223273088327909388) (lf 3162407) (lf 3162407))) (node (node (lf 13745439023113) (lf 123154631262304) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691405495) (lf 864793387331960884) (lf 106115691405495) (lf 106115691405495)) (node (lf 12986944728738332016672) (lf 1103490770289606676) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178841) (lf 101165136347158) (lf 3178841) (lf 3178841))) (node (node (lf 87046201075363972919787536) (lf 7527109335172172431384) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13893181639) (lf 864791190724673590) (lf 13893181639) (lf 13893181639)) (node (lf 15906480301) (lf 134705745363024) (lf 15906480301) (lf 15906480301)) (node (lf 864774700399067160) (lf 114355115524128) (lf 864774700399067160) (lf 864774700399067160))))) (node (node (node (node (lf 155655) (lf 102258474024971) (lf 909828290805055524) (lf 155655)) (node (lf 55528088969221) (lf 9150503878454858579992) (lf 55528088969221) (lf 55528088969221)) (node (lf 128106595147913) (lf 1008906378800791606) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007219) (lf 6051198663690790535176) (lf 2007219) (lf 2007219))) (node (node (lf 7379382255801213173892) (lf 6711312395) (lf 882809986475393086) (lf 7379382255801213173892)) (node (lf 516143) (lf 981894675969933352) (lf 516143) (lf 516143)) (node (lf 1712209) (lf 981890280339488832) (lf 1712209) (lf 1712209)) (node (lf 3178761) (lf 1044943974328483848) (lf 3178761) (lf 3178761))) (node (node (lf 14026940557) (lf 1035933474257109003) (lf 14026940557) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 8265006130714777223212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210304249880) (lf 1008926170010091610) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3309873) (lf 8191291194421656813580) (lf 3309873) (lf 3309873))) (node (node (lf 1269787) (lf 83566373699608) (lf 1269787) (lf 1269787)) (node (lf 140750441922744) (lf 1008916274136809524) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892455) (lf 16443572256) (lf 1892455) (lf 1892455)) (node (lf 3309935) (lf 1044939577221431318) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597575) (lf 126450682626059) (lf 891813892429758502) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 837764092583575592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893214411) (lf 7822320309438543102010) (lf 13893214411) (lf 13893214411)) (node (lf 7986798647) (lf 675614716802023432) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000834017446539126980612) (lf 900819990360948790) (lf 999910174259609674) (lf 81000834017446539126980612)) (node (lf 4362461225) (lf 116556688949288) (lf 4362461225) (lf 4362461225)) (node (lf 941365585509941392) (lf 954873078876897352) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293455) (lf 7453151215494289850380) (lf 3293455) (lf 3293455))) (node (node (lf 7748434236364146507923) (lf 1035937874518523976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629402) (lf 9150503889449974857772) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 794709) (lf 1117019159881777254) (lf 794709) (lf 794709)) (node (lf 3244351) (lf 936830091722489876) (lf 3244351) (lf 3244351))) (node (node (lf 12684796045) (lf 7084324427007554584600) (lf 12684796045) (lf 12684796045)) (node (lf 1613893) (lf 1117009263874179124) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 134701315194918) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539321) (lf 101165405241370) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483200005) (lf 954857688062918700) (lf 127554489614374) (lf 2483200005)) (node (lf 1400875) (lf 119852807651368) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 981886980059775034) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153058410315284664) (lf 7231862342004387381256) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 253963) (lf 864793392365174842) (lf 253963) (lf 253963)) (node (lf 12282388643) (lf 918828887084269612) (lf 12282388643) (lf 12282388643)) (node (lf 5973385285) (lf 8043735291414593568844) (lf 5973385285) (lf 5973385285)) (node (lf 3244315) (lf 8191048000041778364428) (lf 3244315) (lf 3244315))) (node (node (lf 10256632912558071889926) (lf 1035944469373550603) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1548475) (lf 94566456524844) (lf 1548475) (lf 1548475)) (node (lf 14967070927) (lf 1103512759717183496) (lf 14967070927) (lf 14967070927)) (node (lf 3342663) (lf 7305793440084505690132) (lf 3342663) (lf 3342663))) (node (node (lf 6375858207) (lf 981868287690702872) (lf 6375858207) (lf 6375858207)) (node (lf 918844288368394372) (lf 136347898544180) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906463915) (lf 1103496271069052996) (lf 15906463915) (lf 15906463915)) (node (lf 83565568262151) (lf 104465953177632) (lf 83565568262151) (lf 83565568262151)))) (node (node (node (lf 319495) (lf 102263909990452) (lf 1071961177267748926) (lf 319495)) (node (lf 3020251173) (lf 954865381221548072) (lf 3020251173) (lf 3020251173)) (node (lf 5302214727) (lf 900825487046672448) (lf 5302214727) (lf 5302214727)) (node (lf 17249018081) (lf 855785093397463048) (lf 17249018081) (lf 17249018081))) (node (node (lf 1433759) (lf 900825487919087680) (lf 1433759) (lf 1433759)) (node (lf 101717107957927) (lf 9150404810258172526636) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254830104774) (lf 112158642569292) (lf 135254830104774) (lf 135254830104774)) (node (lf 3309863) (lf 8191102043237306908684) (lf 3309863) (lf 3309863))) (node (node (lf 48929945346057) (lf 123154363039840) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911309487) (lf 1008908577555300404) (lf 105015911309487) (lf 105015911309487)) (node (lf 17181712606) (lf 134700240994326) (lf 17181712606) (lf 17181712606)) (node (lf 3162463) (lf 82469277925398) (lf 3162463) (lf 3162463))) (node (node (lf 2886000675) (lf 9150422813661565763608) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 8043681236124437119030) (lf 1646665) (lf 1646665)) (node (lf 8523735119) (lf 134706147213400) (lf 8523735119) (lf 8523735119)) (node (lf 954846692946640920) (lf 15569977376) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 286739) (lf 109960491499560) (lf 7305766427282834440228) (lf 286739)) (node (lf 88255274378863047984037892) (lf 9150539907251877609496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035209) (lf 100064014663734) (lf 128107132035209) (lf 128107132035209)) (node (lf 1859795) (lf 7305577260705321746440) (lf 1859795) (lf 1859795))) (node (node (lf 1138699) (lf 136347495333899) (lf 999903577189843006) (lf 1138699)) (node (lf 7449468971) (lf 1117002666804314152) (lf 7449468971) (lf 7449468971)) (node (lf 6510223433) (lf 105561572802624) (lf 6510223433) (lf 6510223433)) (node (lf 3293449) (lf 8781587002582412951560) (lf 3293449) (lf 3293449))) (node (node (lf 1543675923) (lf 105562176995392) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184567) (lf 864785694911365164) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066955) (lf 119855223963738) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473717) (lf 1044957168736649228) (lf 3473717) (lf 3473717))) (node (node (lf 85232590957989897410068490) (lf 900803493189976088) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 109959619084340) (lf 5033730115) (lf 5033730115)) (node (lf 13208400238163494748198) (lf 1103490771363348516) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457393) (lf 891795195497594902) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1335443) (lf 8456044555) (lf 999900283486847014) (lf 1335443)) (node (lf 127005338427555) (lf 954857684640038952) (lf 127005338427555) (lf 127005338427555)) (node (lf 14698537163) (lf 900822188511789114) (lf 14698537163) (lf 14698537163)) (node (lf 2023655) (lf 747672307484590088) (lf 2023655) (lf 2023655))) (node (node (lf 11611021453) (lf 981884783385329718) (lf 1044957173300052048) (lf 11611021453)) (node (lf 368681) (lf 119855223881768) (lf 368681) (lf 368681)) (node (lf 1728595) (lf 8486484168583169130568) (lf 1728595) (lf 1728595)) (node (lf 3227925) (lf 1044916486805815308) (lf 3227925) (lf 3227925))) (node (node (lf 10182836929063844724740) (lf 954875276826345479) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105016045559963) (lf 954857685714108460) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701915) (lf 1103466580228128776) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440961) (lf 7010501419716539875348) (lf 3440961) (lf 3440961))) (node (node (lf 103364428988556) (lf 8043555118842196099096) (lf 103364428988556) (lf 103364428988556)) (node (lf 55531042054213) (lf 1035947767908483124) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076843046387410583718) (lf 1103490771766001706) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359103) (lf 8781650062872800903194) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10000343173) (lf 1008900880973791243) (lf 999900283755282474) (lf 10000343173)) (node (lf 10994520700901422022666) (lf 8456142888) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130306155323533) (lf 1008908579568877626) (lf 130306155323533) (lf 130306155323533)) (node (lf 2105581) (lf 738665111585325064) (lf 2105581) (lf 2105581))) (node (node (lf 81605370723245044590002182) (lf 954865381221548043) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 837769598262853778) (lf 94564711301164) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 117112149942421) (lf 9150539935839179931724) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211553) (lf 765688905285763084) (lf 3211553) (lf 3211553))) (node (node (lf 10671562903) (lf 116556688949259) (lf 10671562903) (lf 10671562903)) (node (lf 1564735) (lf 837769590141796404) (lf 1564735) (lf 1564735)) (node (lf 6510338129) (lf 1103490769752735756) (lf 6510338129) (lf 6510338129)) (node (lf 3342667) (lf 8191246162823429537812) (lf 3342667) (lf 3342667))) (node (node (lf 12819095703) (lf 1116976278525083672) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 8264979114614571089974) (lf 1630279) (lf 1630279)) (node (lf 15235375275) (lf 1103496271203270726) (lf 15235375275) (lf 15235375275)) (node (lf 774702707851493400) (lf 15570763808) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 1368199) (lf 112155286732807) (lf 936857586492899398) (lf 1368199)) (node (lf 1351104630041640972) (lf 1116994970222805032) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731143) (lf 918839883811356736) (lf 7449731143) (lf 7449731143)) (node (lf 3162371) (lf 1071957875511640072) (lf 3162371) (lf 3162371))) (node (node (lf 1187857) (lf 954868679756480523) (lf 1187857) (lf 1187857)) (node (lf 135802505339063) (lf 7527109346167288709164) (lf 135802505339063) (lf 135802505339063)) (node (lf 135254830006422) (lf 981901273710936148) (lf 135254830006422) (lf 135254830006422)) (node (lf 3195179) (lf 7305676342096147333132) (lf 3195179) (lf 3195179))) (node (node (lf 48930482233353) (lf 136347495727115) (lf 48930482233353) (lf 48930482233353)) (node (lf 864796144299327646) (lf 900825483422728244) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6778806339) (lf 1103490770423824406) (lf 6778806339) (lf 6778806339)) (node (lf 3342687) (lf 6272631657866327261206) (lf 3342687) (lf 3342687))) (node (node (lf 15235063971) (lf 8265006119719660945432) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 900819989488533558) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911023) (lf 5534653800828964536328) (lf 16040911023) (lf 16040911023)) (node (lf 83571944226840) (lf 828753601907441700) (lf 83571944226840) (lf 83571944226840))))) (node (node (node (node (lf 1106053) (lf 119855827861544) (lf 7674737337554715590692) (lf 1106053)) (node (lf 11074289796) (lf 981868290106933272) (lf 11074289796) (lf 11074289796)) (node (lf 1044945627757707400) (lf 7379562422871689527354) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2040053) (lf 6051207670890045292552) (lf 2040053) (lf 2040053))) (node (node (lf 614411) (lf 9329164340) (lf 1044943978355015748) (lf 614411)) (node (lf 11745452199) (lf 1008918473160097832) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 8043699260418551283784) (lf 123709085573325) (lf 123709085573325)) (node (lf 3244301) (lf 666609712812425228) (lf 3244301) (lf 3244301))) (node (node (lf 10403094675) (lf 954873077803057159) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 8265042159511796252716) (lf 136352328261814) (lf 136352328261814)) (node (lf 122060489244874) (lf 1117015860944076896) (lf 122060489244874) (lf 122060489244874)) (node (lf 3424567) (lf 6124994653782087483412) (lf 3424567) (lf 3424567))) (node (node (lf 14698111123) (lf 1008889885857480728) (lf 14698111123) (lf 14698111123)) (node (lf 14161584323) (lf 112156897542196) (lf 14161584323) (lf 14161584323)) (node (lf 135805726957799) (lf 1103512761596231716) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424627) (lf 127553415872534) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1089541) (lf 94567328546860) (lf 1044939578295173158) (lf 1089541)) (node (lf 1035927981061849222) (lf 1035922479140667432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921925) (lf 9150503897146556252218) (lf 44535388921925) (lf 44535388921925)) (node (lf 206716307161176) (lf 882780298318970888) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 13758472325) (lf 100064618643510) (lf 13758472325) (lf 13758472325)) (node (lf 335889) (lf 136347495727144) (lf 335889) (lf 335889)) (node (lf 14295916739) (lf 8486511190180933402696) (lf 14295916739) (lf 14295916739)) (node (lf 3211543) (lf 6272568601973985820684) (lf 3211543) (lf 3211543))) (node (node (lf 10268876933) (lf 1035940073541779532) (lf 10268876933) (lf 10268876933)) (node (lf 102816351084699) (lf 8265123224305089069100) (lf 102816351084699) (lf 102816351084699)) (node (lf 105785658228184424664121374) (lf 134702523547656) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227973) (lf 747678907909849108) (lf 3227973) (lf 3227973))) (node (node (lf 2214846487) (lf 9150359763266782461976) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853827) (lf 1035951066443415604) (lf 117111478853827) (lf 117111478853827)) (node (lf 136355080093896) (lf 134704134553680) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539327) (lf 127554354970656) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11074117765) (lf 1035922479140667403) (lf 7453367404769078444074) (lf 11074117765)) (node (lf 102815948431523) (lf 954863182198259752) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062963875027697804) (lf 9150620990736868098106) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1941693) (lf 7231871349203642138632) (lf 1941693) (lf 1941693))) (node (node (lf 1433745) (lf 1116994971229945914) (lf 1433745) (lf 1433745)) (node (lf 1387137825643986964) (lf 6863008545114027376684) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 134154714382484) (lf 8486484170782192386124) (lf 134154714382484) (lf 134154714382484)) (node (lf 3326241) (lf 1071933684510359564) (lf 3326241) (lf 3326241))) (node (node (lf 12282224791) (lf 119855828156506) (lf 12282224791) (lf 12282224791)) (node (lf 69823216705591) (lf 954863182198259764) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332689952801) (lf 1103464382010146836) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260753) (lf 999880487445659668) (lf 3260753) (lf 3260753))) (node (node (lf 53330676293657) (lf 8043600154838469885976) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027736542807803314182) (lf 7527136373262611120182) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 129757540335786) (lf 1103496271471706186) (lf 129757540335786) (lf 129757540335786)) (node (lf 83572212269080) (lf 891820483057057824) (lf 83572212269080) (lf 83572212269080)))) (node (node (node (lf 79790579942186610048679940) (lf 116557292929076) (lf 114361558040656) (lf 79790579942186610048679940)) (node (lf 1062952877763674276) (lf 954868679756480552) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14966989007) (lf 8265096213702441074752) (lf 14966989007) (lf 14966989007)) (node (lf 3293443) (lf 7305793433487435923464) (lf 3293443) (lf 3293443))) (node (node (lf 5435957261) (lf 981890281211904064) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841239) (lf 837764095402262572) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332377) (lf 1008922871475208276) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326251) (lf 101164465717260) (lf 3326251) (lf 3326251))) (node (node (lf 101715094462601) (lf 1117019160485757030) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581121) (lf 1008911876090232884) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 134701180551200) (lf 15504007331) (lf 15504007331)) (node (lf 3391845) (lf 7305658333195195957270) (lf 3391845) (lf 3391845))) (node (node (lf 12013887651) (lf 7527172385566955733016) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 918834387998048310) (lf 44535120437257) (lf 44535120437257)) (node (lf 974947) (lf 6272523563778688778248) (lf 974947) (lf 974947)) (node (lf 1116976279800709144) (lf 747687704002871332) (lf 1116976279800709144) (lf 1116976279800709144)))))) (node (node (node (node (node (lf 155653) (lf 3489988619) (lf 7453250307880231714852) (lf 155653)) (node (lf 29140078370853) (lf 9150485864056349065240) (lf 29140078370853) (lf 29140078370853)) (node (lf 110514274869385) (lf 954863185017077814) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023669) (lf 630578720528236552) (lf 2023669) (lf 2023669))) (node (node (lf 110511187370117) (lf 123154631229492) (lf 130857454469230) (lf 110511187370117)) (node (lf 1433647) (lf 105561572507688) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 8265123235300205346880) (lf 14966972615) (lf 14966972615)) (node (lf 3514795) (lf 8781532959386884407304) (lf 3514795) (lf 3514795))) (node (node (lf 5436088337) (lf 105559827677195) (lf 5436088337) (lf 5436088337)) (node (lf 7010591510958326464662) (lf 7527136367765052981292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287234073) (lf 9150621005030519259220) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178801) (lf 7305793435686459179020) (lf 3178801) (lf 3178801))) (node (node (lf 828746454143238280) (lf 136348502573176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115624304824) (lf 918844280247222324) (lf 106115624304824) (lf 106115624304824)) (node (lf 1603336999258325028) (lf 134704133701664) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424615) (lf 1071957876451164182) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1138823) (lf 9060515880) (lf 828755801064947750) (lf 1138823)) (node (lf 56628540153895) (lf 9150620972045170425880) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175256455500821782538) (lf 864793389747929146) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 8121147447) (lf 7231799291609604079624) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 864791188308672523) (lf 936857580050448454) (lf 1155085)) (node (lf 16040583343) (lf 1008922871206674472) (lf 16040583343) (lf 16040583343)) (node (lf 123709085524113) (lf 918844283602698312) (lf 123709085524113) (lf 123709085524113)) (node (lf 3211535) (lf 7010429357724455305228) (lf 3211535) (lf 3211535))) (node (node (lf 14161207443) (lf 1008916274136809479) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 8043699245025388494892) (lf 1531963) (lf 1531963)) (node (lf 794715) (lf 1117019159478976612) (lf 794715) (lf 794715)) (node (lf 3473723) (lf 7453178241490100633620) (lf 3473723) (lf 3473723))) (node (node (lf 10403094669) (lf 774702702281457688) (lf 10403094669) (lf 10403094669)) (node (lf 14161633475) (lf 1008922871206674484) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 1103490771497566246) (lf 127008828350631) (lf 127008828350631)) (node (lf 3449251) (lf 7674611231267590848538) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 864785695515344940) (lf 8191246172719034187814) (lf 1409392645)) (node (lf 2751782921) (lf 109955995041832) (lf 2751782921) (lf 2751782921)) (node (lf 114912724082885) (lf 9150539925943575281722) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303956185273) (lf 6125057697579801018376) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 253969) (lf 100064618856502) (lf 253969) (lf 253969)) (node (lf 3959857203) (lf 837764092583641132) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 109959619313736) (lf 14698569923) (lf 14698569923)) (node (lf 3408153) (lf 7305604284502109274124) (lf 3408153) (lf 3408153))) (node (node (lf 30238650343447) (lf 1008922873824018516) (lf 30238650343447) (lf 30238650343447)) (node (lf 855786745484361882) (lf 9150593961442522431532) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025195679) (lf 1103496267042521096) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227975) (lf 891813891221798932) (lf 3227975) (lf 3227975))) (node (node (lf 6375596059) (lf 900803493190074392) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289221) (lf 8456536116) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040960203) (lf 1103496270666399806) (lf 16040960203) (lf 16040960203)) (node (lf 126452897726475) (lf 127554489204768) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1105927) (lf 94566456066059) (lf 936853188446388286) (lf 1105927)) (node (lf 12550758563) (lf 864793387331960872) (lf 12550758563) (lf 12550758563)) (node (lf 5436465223) (lf 900825485301841984) (lf 5436465223) (lf 5436465223)) (node (lf 1720444884563640382) (lf 7453250292487068925960) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1302663) (lf 102263910547514) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578646) (lf 8043600165833586163756) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14966907031) (lf 1008918475173527628) (lf 14966907031) (lf 14966907031)) (node (lf 3211559) (lf 738667310608580620) (lf 3211559) (lf 3211559))) (node (node (lf 48929945346069) (lf 1035951066443415563) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691405487) (lf 900822184887795764) (lf 106115691405487) (lf 106115691405487)) (node (lf 141302345490641) (lf 1103496267847827476) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227993) (lf 855766396733489174) (lf 3227993) (lf 3227993))) (node (node (lf 1335331) (lf 8043618169236979400728) (lf 1335331) (lf 1335331)) (node (lf 15503794375) (lf 9150449851752004452406) (lf 15503794375) (lf 15503794375)) (node (lf 1957999) (lf 1103512764549021776) (lf 1957999) (lf 1957999)) (node (lf 864774695634010123) (lf 127557308121120) (lf 864774695634010123) (lf 864774695634010123))))) (node (node (node (node (lf 155659) (lf 105562176487464) (lf 101166076330020) (lf 155659)) (node (lf 55528894341157) (lf 918817895323631640) (lf 55528894341157) (lf 55528894341157)) (node (lf 128107132035269) (lf 9150593966940080570422) (lf 128107132035269) (lf 128107132035269)) (node (lf 2023651) (lf 6124985639985762959368) (lf 2023651) (lf 2023651))) (node (node (lf 900799099506311300) (lf 126452897726516) (lf 7674737351848366751806) (lf 900799099506311300)) (node (lf 909359) (lf 1008916274136809512) (lf 909359) (lf 909359)) (node (lf 5436465225) (lf 1008911878103760960) (lf 5436465225) (lf 5436465225)) (node (lf 3211529) (lf 909801897425715208) (lf 3211529) (lf 3211529))) (node (node (lf 14026940553) (lf 1116998269764829248) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651826838) (lf 864785693166534700) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 9150593986731289870426) (lf 1794139) (lf 1794139)) (node (lf 3375413) (lf 999876089399148556) (lf 3375413) (lf 3375413))) (node (node (lf 50031738740763) (lf 819738698689347608) (lf 50031738740763) (lf 50031738740763)) (node (lf 140750441906360) (lf 109957874253876) (lf 140750441906360) (lf 140750441906360)) (node (lf 61029808136231) (lf 1103473179177041956) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375473) (lf 7305793441184017317910) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1204363) (lf 136348502523944) (lf 909828290939273254) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 864785690750451752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980291) (lf 8043681238323460374586) (lf 13758980291) (lf 13758980291)) (node (lf 16712130791) (lf 1044917586049024008) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887797121270329483274) (lf 918834388870463542) (lf 999913472794493008) (lf 9887797121270329483274)) (node (lf 385065) (lf 1008926169741606952) (lf 385065) (lf 385065)) (node (lf 1008921229322190992) (lf 9150539933640156676168) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326223) (lf 7674512144379207122956) (lf 3326223) (lf 3326223))) (node (node (lf 1220629) (lf 1035937872303685643) (lf 1220629) (lf 1220629)) (node (lf 1414164371814563866) (lf 918828890439909420) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 794701) (lf 1103458883646619656) (lf 794701) (lf 794701)) (node (lf 3309887) (lf 81369766297620) (lf 3309887) (lf 3309887))) (node (node (lf 10335977612) (lf 7379472332187444281368) (lf 10335977612) (lf 10335977612)) (node (lf 55530236715075) (lf 116556688949300) (lf 55530236715075) (lf 55530236715075)) (node (lf 9076870068535266394310) (lf 134705745018918) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3187075) (lf 909811793030365210) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 954857684640038923) (lf 855785095679164458) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 123151745187880) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871693) (lf 9150566947541339553850) (lf 130305886871693) (lf 130305886871693)) (node (lf 1121531563521933496) (lf 7305649318299359805448) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 385035) (lf 900822184887795723) (lf 385035) (lf 385035)) (node (lf 12282388627) (lf 954857684640104492) (lf 12282388627) (lf 12282388627)) (node (lf 5973385237) (lf 8265096220299510841420) (lf 5973385237) (lf 5973385237)) (node (lf 3277083) (lf 1044919785340747788) (lf 3277083) (lf 3277083))) (node (node (lf 10256632915856673923078) (lf 1117009264881107028) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12953559213) (lf 9150620983040286703660) (lf 12953559213) (lf 12953559213)) (node (lf 14967070879) (lf 1103463281961631756) (lf 14967070879) (lf 14967070879)) (node (lf 3162443) (lf 882786896731209748) (lf 3162443) (lf 3162443))) (node (node (lf 10671579287) (lf 1008889885857579032) (lf 10671579287) (lf 10671579287)) (node (lf 954873085387358340) (lf 7379535399074901999670) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040878283) (lf 134703328460868) (lf 16040878283) (lf 16040878283)) (node (lf 83571943735320) (lf 108863999754272) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 581639) (lf 105557411659787) (lf 936856486981271620) (lf 581639)) (node (lf 3020251149) (lf 981886979388424232) (lf 3020251149) (lf 3020251149)) (node (lf 6375989323) (lf 7822338327135587500096) (lf 6375989323) (lf 6375989323)) (node (lf 17249018049) (lf 891813890416492552) (lf 17249018049) (lf 17249018049))) (node (node (lf 1695903) (lf 918839882200645643) (lf 1695903) (lf 1695903)) (node (lf 101717107957911) (lf 819749698637578284) (lf 101717107957911) (lf 101717107957911)) (node (lf 122059885166742) (lf 9150621000632472748108) (lf 122059885166742) (lf 122059885166742)) (node (lf 3326247) (lf 1044926382410612748) (lf 3326247) (lf 3326247))) (node (node (lf 18143619751945) (lf 126452897726564) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911309471) (lf 102261292744756) (lf 105015911309471) (lf 105015911309471)) (node (lf 17181712592) (lf 1103472078725873686) (lf 17181712592) (lf 17181712592)) (node (lf 3211615) (lf 999881586956828694) (lf 3211615) (lf 3211615))) (node (node (lf 11208532131) (lf 837753102030815256) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 900819987743703094) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523735087) (lf 134705745477726) (lf 8523735087) (lf 8523735087)) (node (lf 981868290710913048) (lf 130849266401312) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 548883) (lf 112159246352424) (lf 7674701308757696561188) (lf 548883)) (node (lf 94569074278532) (lf 954846692342661144) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044949476249747652) (lf 9150620988537844842550) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1859763) (lf 666607517547266056) (lf 1859763) (lf 1859763))) (node (node (lf 106507) (lf 136348770959412) (lf 127556100227134) (lf 106507)) (node (lf 4228243495) (lf 109959619084328) (lf 4228243495) (lf 4228243495)) (node (lf 6510223377) (lf 9150620994035402981440) (lf 6510223377) (lf 6510223377)) (node (lf 3326217) (lf 127552476348424) (lf 3326217) (lf 3326217))) (node (node (lf 1812111379) (lf 105561572507659) (lf 1812111379) (lf 1812111379)) (node (lf 136901614297241) (lf 7527172396562072010796) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245066907) (lf 9150621008329054142554) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522869) (lf 8781650055176219508748) (lf 3522869) (lf 3522869))) (node (node (lf 12550660251) (lf 918817891967893528) (lf 12550660251) (lf 12550660251)) (node (lf 5033746499) (lf 954875276826345524) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 1103496268921569316) (lf 131407277777123) (lf 131407277777123)) (node (lf 3482023) (lf 8191246163922941165590) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 94561490010119) (lf 127555698212902) (lf 1597587)) (node (lf 127005875298467) (lf 981879282806915112) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698504387) (lf 7822338323837052616762) (lf 14698504387) (lf 14698504387)) (node (lf 16577781943) (lf 765686706262507528) (lf 16577781943) (lf 16577781943))) (node (node (lf 13758505101) (lf 981884783653765174) (lf 8781650092559614853200) (lf 13758505101)) (node (lf 4362444817) (lf 123152013983784) (lf 4362444817) (lf 4362444817)) (node (lf 6107586627) (lf 9150566955237920948296) (lf 6107586627) (lf 6107586627)) (node (lf 3277077) (lf 8781316788803793485836) (lf 3277077) (lf 3277077))) (node (node (lf 10182981044251920580612) (lf 954875276826345483) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015911276715) (lf 8486457131592242069548) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701903) (lf 134699301470216) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522881) (lf 738671708655091732) (lf 3522881) (lf 3522881))) (node (node (lf 12617678988) (lf 8264916047727113371672) (lf 12617678988) (lf 12617678988)) (node (lf 55531042086981) (lf 1117012562409111604) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266164902) (lf 134705745051690) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3383707) (lf 747687700647411744) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 94567060504620) (lf 127555698245674) (lf 11074084997)) (node (lf 10994520702000933650442) (lf 837769590141796392) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130305886822541) (lf 1035930175722520634) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105533) (lf 1044925282630533128) (lf 2105533) (lf 2105533))) (node (node (lf 1187979) (lf 981886979388424203) (lf 1187979) (lf 1187979)) (node (lf 169328347856932) (lf 1035922479140732972) (lf 169328347856932) (lf 169328347856932)) (node (lf 134154714497220) (lf 954875279644983372) (lf 134154714497220) (lf 134154714497220)) (node (lf 3244321) (lf 882782497342226444) (lf 3244321) (lf 3244321))) (node (node (lf 12282175639) (lf 119853479051275) (lf 12282175639) (lf 12282175639)) (node (lf 35738356244535) (lf 864791188308672564) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338081) (lf 1103496267310956556) (lf 6510338081) (lf 6510338081)) (node (lf 3178833) (lf 7674755343157132083220) (lf 3178833) (lf 3178833))) (node (node (lf 14966579351) (lf 83571339853848) (lf 14966579351) (lf 14966579351)) (node (lf 56630151028807) (lf 837769592960401462) (lf 56630151028807) (lf 56630151028807)) (node (lf 130857723248842) (lf 134703462678598) (lf 130857723248842) (lf 130857723248842)) (node (lf 774702701744422923) (lf 130854232637472) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 1630343) (lf 112155286732811) (lf 108863999901766) (lf 1630343)) (node (lf 95119232770189) (lf 102263037575208) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 9150503900445091135552) (lf 7449862223) (lf 7449862223)) (node (lf 3187075) (lf 7305766411889671651336) (lf 3187075) (lf 3187075))) (node (node (lf 1140957193) (lf 954868683447631936) (lf 1140957193) (lf 1140957193)) (node (lf 101717107859607) (lf 7822257251347178405932) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568218308758) (lf 8486484175180238897236) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3244331) (lf 8191120057635816423436) (lf 3244331) (lf 3244331))) (node (node (lf 10330573015638421438472) (lf 136348770959460) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 864796144299262110) (lf 918839882200645684) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6778806307) (lf 1103496267982045206) (lf 6778806307) (lf 6778806307)) (node (lf 3490145) (lf 738672808166719510) (lf 3490145) (lf 3490145))) (node (node (lf 11476983971) (lf 864774698050256920) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 7822338321638029361206) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407076245678) (lf 630578716770140168) (lf 131407076245678) (lf 131407076245678)) (node (lf 1035911486239457304) (lf 7231871364596804927524) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 1138821) (lf 119852807553035) (lf 891802892078989348) (lf 1138821)) (node (lf 94569074278532) (lf 1008889886126374936) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044949476249747592) (lf 7527136375461634375738) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2007253) (lf 6124994647185017716744) (lf 2007253) (lf 2007253))) (node (node (lf 1155211) (lf 837769595309211702) (lf 936856480538820676) (lf 1155211)) (node (lf 12819226795) (lf 112156897542184) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573321) (lf 8265060189303468556360) (lf 123709085573321) (lf 123709085573321)) (node (lf 3260685) (lf 6051198665889813790732) (lf 3260685) (lf 3260685))) (node (node (lf 12013707411) (lf 954873081225707592) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780440) (lf 900814490185564204) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122060489244826) (lf 123153758847072) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522871) (lf 828744804740546580) (lf 3522871) (lf 3522871))) (node (node (lf 14698373275) (lf 83569594925080) (lf 14698373275) (lf 14698373275)) (node (lf 15235326147) (lf 1035940071326974004) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777095) (lf 1103475378334548006) (lf 131407277777095) (lf 131407277777095)) (node (lf 3252619) (lf 909811792090497050) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 819749693805658119) (lf 7305793449980110340134) (lf 872488965)) (node (lf 1035927981531652230) (lf 1116987273641295912) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921869) (lf 918836587021303866) (lf 44535388921869) (lf 44535388921869)) (node (lf 25233924214) (lf 891787497707929608) (lf 25233924214) (lf 25233924214))) (node (node (lf 112711552835717) (lf 100062269456395) (lf 112711552835717) (lf 112711552835717)) (node (lf 532497) (lf 8456536104) (lf 532497) (lf 532497)) (node (lf 14295916691) (lf 9150593976835685220424) (lf 14295916691) (lf 14295916691)) (node (lf 3227927) (lf 675616915825278988) (lf 3227927) (lf 3227927))) (node (node (lf 14295441557) (lf 1035940071326973963) (lf 14295441557) (lf 14295441557)) (node (lf 855787295844221098) (lf 981879283478380588) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12913288357932668928030) (lf 1103486371437723656) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3260741) (lf 1044926382947483668) (lf 3260741) (lf 3260741))) (node (node (lf 4228128799) (lf 774702707247513624) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289283) (lf 1117015860944044084) (lf 117111747289283) (lf 117111747289283)) (node (lf 16644907238) (lf 16443179096) (lf 16644907238) (lf 16644907238)) (node (lf 83571943604235) (lf 101166210138144) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 13221601413) (lf 1116987274648551468) (lf 909820589123387434) (lf 13221601413)) (node (lf 11611234467) (lf 981884780365135912) (lf 11611234467) (lf 11611234467)) (node (lf 1062962225558880396) (lf 1116994970625966138) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140753864851644) (lf 7305658325498614562824) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1695889) (lf 1116994970222805003) (lf 1695889) (lf 1695889)) (node (lf 169328347742228) (lf 7084369473998944649260) (lf 169328347742228) (lf 169328347742228)) (node (lf 14967005383) (lf 9150566957436944203852) (lf 14967005383) (lf 14967005383)) (node (lf 3195173) (lf 6272631652368769122316) (lf 3195173) (lf 3195173))) (node (node (lf 6715326495144419672198) (lf 119855223881739) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216672815) (lf 1008906378532012084) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510288929) (lf 1103473178103300116) (lf 6510288929) (lf 6510288929)) (node (lf 3342673) (lf 127553281654804) (lf 3342673) (lf 3342673))) (node (node (lf 10625612834976808763408) (lf 819738701776470040) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12027736546106405347334) (lf 7822284278442500816950) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 130857051963562) (lf 134705745313866) (lf 130857051963562) (lf 130857051963562)) (node (lf 819738704125280280) (lf 107758045659168) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 79791760533807327459983364) (lf 116553870114827) (lf 999913478834339920) (lf 79791760533807327459983364)) (node (lf 1062944631225090188) (lf 981890277923356712) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040730831) (lf 954868680830386240) (lf 16040730831) (lf 16040730831)) (node (lf 3318163) (lf 7453367386077380771848) (lf 3318163) (lf 3318163))) (node (node (lf 2214731785) (lf 1008911876090232839) (lf 2214731785) (lf 2214731785)) (node (lf 100617327796375) (lf 8486340038001930223660) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865737) (lf 9150593983432754987092) (lf 66526426865737) (lf 66526426865737)) (node (lf 3391789) (lf 7453340366678639755276) (lf 3391789) (lf 3391789))) (node (node (lf 101715094446217) (lf 1117019159478976523) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592289) (lf 105559827677236) (lf 4362592289) (lf 4362592289)) (node (lf 1859779) (lf 134701314785312) (lf 1859779) (lf 1859779)) (node (lf 3424613) (lf 747680007421476886) (lf 3424613) (lf 3424613))) (node (node (lf 15235113123) (lf 7822320290746845429784) (lf 15235113123) (lf 15235113123)) (node (lf 48933166948361) (lf 8043735279319965663286) (lf 48933166948361) (lf 48933166948361)) (node (lf 974931) (lf 828739306377019400) (lf 974931) (lf 974931)) (node (lf 83571944439832) (lf 1044926384021225508) (lf 83571944439832) (lf 83571944439832)))))) (node (node (node (node (node (lf 286725) (lf 100064618266664) (lf 765702102512386084) (lf 286725)) (node (lf 55528357437477) (lf 900803496814116888) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107132035271) (lf 8265123229802647207990) (lf 128107132035271) (lf 128107132035271)) (node (lf 2007267) (lf 5534689829625983565832) (lf 2007267) (lf 2007267))) (node (node (lf 110511187435657) (lf 6711312391) (lf 7305793463174249873470) (lf 110511187435657)) (node (lf 385067) (lf 918844280247222312) (lf 385067) (lf 385067)) (node (lf 16040714439) (lf 981890278594658368) (lf 16040714439) (lf 16040714439)) (node (lf 3547567) (lf 7674737322161552801800) (lf 3547567) (lf 3547567))) (node (node (lf 663569) (lf 105562445217856) (lf 663569) (lf 663569)) (node (lf 9076653869361651925158) (lf 7822284272944942678060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769369) (lf 1035944470984310868) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211569) (lf 8191246158425383026700) (lf 3211569) (lf 3211569))) (node (node (lf 101165338640520) (lf 136347898544139) (lf 101165338640520) (lf 101165338640520)) (node (lf 1153027620231151800) (lf 954873077803057204) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1603336999258325028) (lf 16442392608) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457383) (lf 7305766419586253045782) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1204359) (lf 9328951336) (lf 855785095410728998) (lf 1204359)) (node (lf 56628540203047) (lf 1035911485635477528) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175256455500754599946) (lf 9150449853951027707962) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523800679) (lf 7305586267904576503816) (lf 8523800679) (lf 8523800679))) (node (node (lf 9887652990688889487364) (lf 900819985864507399) (lf 1044949476047454278) (lf 9887652990688889487364)) (node (lf 1071961176664260774) (lf 116554944118824) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1008921229322191048) (lf 8043735289215570313288) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3244303) (lf 7231790286609372577804) (lf 3244303) (lf 3244303))) (node (node (lf 12013756563) (lf 109957874253835) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 8265060173910305767468) (lf 34638576050203) (lf 34638576050203)) (node (lf 745557) (lf 126452293746788) (lf 745557) (lf 745557)) (node (lf 3522875) (lf 101165002129428) (lf 3522875) (lf 3522875))) (node (node (lf 12684845205) (lf 6715389545532692463640) (lf 12684845205) (lf 12684845205)) (node (lf 15235375299) (lf 116554944118836) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941351) (lf 1103492970520854566) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473785) (lf 8191120065332397817882) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483134469) (lf 864785690750451723) (lf 936839987864404006) (lf 2483134469)) (node (lf 2751766537) (lf 112155286732840) (lf 2751766537) (lf 2751766537)) (node (lf 130306155323595) (lf 954865384040333370) (lf 130306155323595) (lf 130306155323595)) (node (lf 1153058410315284712) (lf 6272631650169745866760) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 385041) (lf 100064014286859) (lf 385041) (lf 385041)) (node (lf 3959873587) (lf 864785690750517292) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 9150620998433449492552) (lf 14698569875) (lf 14698569875)) (node (lf 3162395) (lf 7453178237092054122508) (lf 3162395) (lf 3162395))) (node (node (lf 84022336846697872777953286) (lf 116554944118795) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559227) (lf 1008900882987483180) (lf 12953559227) (lf 12953559227)) (node (lf 15101321423) (lf 134699301928968) (lf 15101321423) (lf 15101321423)) (node (lf 3260743) (lf 855765298966937620) (lf 3260743) (lf 3260743))) (node (node (lf 4228112407) (lf 918817891967991832) (lf 4228112407) (lf 4228112407)) (node (lf 954875284611965122) (lf 1117019159478976564) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16040960171) (lf 134705745215550) (lf 16040960171) (lf 16040960171)) (node (lf 136348502523915) (lf 882798990016725024) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 73735) (lf 100064618266676) (lf 104465953390654) (lf 73735)) (node (lf 6862972516324592599178) (lf 900822184887795752) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6376005711) (lf 8486403099391829803072) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884563509310) (lf 765686709349597192) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1433735) (lf 900825483422728199) (lf 1433735) (lf 1433735)) (node (lf 11437512780695877238806) (lf 819749696892747820) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16577716375) (lf 1035940071327170636) (lf 16577716375) (lf 16577716375)) (node (lf 3227943) (lf 6272640659568023879692) (lf 3227943) (lf 3227943))) (node (node (lf 18143619768329) (lf 1117015861950873696) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691405471) (lf 918836583665713204) (lf 106115691405471) (lf 106115691405471)) (node (lf 140752589668560) (lf 134705744871444) (lf 140752589668560) (lf 140752589668560)) (node (lf 3277145) (lf 891795194289324054) (lf 3277145) (lf 3277145))) (node (node (lf 2617548835) (lf 837753100285984792) (lf 2617548835) (lf 2617548835)) (node (lf 15503777987) (lf 7527172402059630149686) (lf 15503777987) (lf 15503777987)) (node (lf 8523735143) (lf 134705073340504) (lf 8523735143) (lf 8523735143)) (node (lf 900803497418096664) (lf 1071971067906097184) (lf 900803497418096664) (lf 900803497418096664))))) (node (node (node (node (lf 286731) (lf 105557411561483) (lf 127555698196516) (lf 286731)) (node (lf 55528894275589) (lf 8265096191712208519192) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912455598217) (lf 1008906380545622070) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023635) (lf 828743704423596040) (lf 2023635) (lf 2023635))) (node (node (lf 900803497552822404) (lf 126450682724363) (lf 891817185730150462) (lf 900803497552822404)) (node (lf 3154468903) (lf 109957874253864) (lf 3154468903) (lf 3154468903)) (node (lf 5436448841) (lf 1035933474257403968) (lf 5436448841) (lf 5436448841)) (node (lf 3227913) (lf 936823495189987336) (lf 3227913) (lf 3227913))) (node (node (lf 114358941221000) (lf 1116998268757737483) (lf 114358941221000) (lf 114358941221000)) (node (lf 9076653868811560468630) (lf 8486367059599694495788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376087579) (lf 1008926171754922074) (lf 6376087579) (lf 6376087579)) (node (lf 3391797) (lf 127552744783884) (lf 3391797) (lf 3391797))) (node (node (lf 10404224882845061103626) (lf 837753097467265048) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1597507) (lf 1035937872303685684) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219142) (lf 134702523777060) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408241) (lf 882787996242837526) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1335435) (lf 136347495235595) (lf 936849888703545382) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 900814488306286632) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698520779) (lf 900822186766958650) (lf 14698520779) (lf 14698520779)) (node (lf 2040055) (lf 7453178234893030866952) (lf 2040055) (lf 2040055))) (node (node (lf 9731940485) (lf 954863185621057590) (lf 127557308186704) (lf 9731940485)) (node (lf 532527) (lf 119853479051304) (lf 532527) (lf 532527)) (node (lf 1008921229322158224) (lf 954873080621727816) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3178773) (lf 666609716570521612) (lf 3178773) (lf 3178773))) (node (node (lf 29138736029715) (lf 1117002667811340360) (lf 29138736029715) (lf 29138736029715)) (node (lf 1414162721943142426) (lf 8043735273822407524396) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 696397) (lf 1103463281693196296) (lf 696397) (lf 696397)) (node (lf 3350935) (lf 127553281196052) (lf 3350935) (lf 3350935))) (node (node (lf 12617728148) (lf 7527046284777389129752) (lf 12617728148) (lf 12617728148)) (node (lf 46734412161093) (lf 1008926169741606964) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266394278) (lf 1103512761730449446) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3219847) (lf 936833390794637338) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 981879282806915083) (lf 909828291207708714) (lf 4630814725)) (node (lf 10994466657705893576714) (lf 6711312424) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130306155323589) (lf 1008908577824047162) (lf 130306155323589) (lf 130306155323589)) (node (lf 1153058410180968632) (lf 7453223270889304653832) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 647199) (lf 918836583665713163) (lf 647199) (lf 647199)) (node (lf 12550824099) (lf 981879282806980652) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 954875277900152908) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293467) (lf 8781343810401557757964) (lf 3293467) (lf 3293467))) (node (node (lf 10256632915856606773254) (lf 1117009263874179083) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581245) (lf 1035922480751755308) (lf 1581245) (lf 1581245)) (node (lf 1008928926708908190) (lf 1103472078054785036) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195211) (lf 7674737328758622568468) (lf 3195211) (lf 3195211))) (node (node (lf 12819095707) (lf 83569595023384) (lf 12819095707) (lf 12819095707)) (node (lf 954875284410613892) (lf 7527109351664846848054) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040878251) (lf 134705745264708) (lf 16040878251) (lf 16040878251)) (node (lf 83565568262155) (lf 12348751904) (lf 83565568262155) (lf 83565568262155)))) (node (node (node (lf 1122439) (lf 105562444922932) (lf 107764488273988) (lf 1122439)) (node (lf 24741897609229) (lf 1008908577555300392) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 8043699256020504772672) (lf 7449731147) (lf 7449731147)) (node (lf 17248821441) (lf 101164197281800) (lf 17248821441) (lf 17248821441))) (node (node (lf 1695919) (lf 918839886428602432) (lf 1695919) (lf 1695919)) (node (lf 105015777091751) (lf 7084387488397454164012) (lf 105015777091751) (lf 105015777091751)) (node (lf 135254830104726) (lf 1117004866230616140) (lf 135254830104726) (lf 135254830104726)) (node (lf 3522857) (lf 828755799320117260) (lf 3522857) (lf 3522857))) (node (node (lf 48930482233365) (lf 126450683117579) (lf 48930482233365) (lf 48930482233365)) (node (lf 7084410014100092207262) (lf 1035930175722176564) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1859683) (lf 1103473178237517846) (lf 1859683) (lf 1859683)) (node (lf 3277151) (lf 127553415413782) (lf 3277151) (lf 3277151))) (node (node (lf 11476967587) (lf 7379562404179991855128) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 8486403093894271664182) (lf 48933166964805) (lf 48933166964805)) (node (lf 13503584176538181550126) (lf 134706148212846) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 1008889885857349639) (lf 127558247759904) (lf 1008889885857349639) (lf 1008889885857349639))))) (node (node (node (node (lf 548899) (lf 112155286634507) (lf 855774095059959844) (lf 548899)) (node (lf 11544076450) (lf 8486484142194890063896) (lf 11544076450) (lf 11544076450)) (node (lf 936859236700815496) (lf 1035927978309894198) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1728691) (lf 1044916486537379848) (lf 1728691) (lf 1728691))) (node (node (lf 221195) (lf 9060728884) (lf 7674737355146901635140) (lf 221195)) (node (lf 7449468967) (lf 954875276826345512) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 1116998269160849472) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178765) (lf 5534689831825006821388) (lf 3178765) (lf 3178765))) (node (node (lf 1812127763) (lf 918844280247222279) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184537) (lf 7822320301741961707564) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245001371) (lf 1117012562812010586) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359031) (lf 675621310113693716) (lf 3359031) (lf 3359031))) (node (node (lf 14698143899) (lf 954846689523728408) (lf 14698143899) (lf 14698143899)) (node (lf 13356277955) (lf 981896874993221684) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643271) (lf 134701180977188) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359091) (lf 936831191771381782) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597603) (lf 94567060111404) (lf 1071957877524906022) (lf 1597603)) (node (lf 819750800901554310) (lf 1008900880973791272) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8043708269824413548682) (lf 8265060181606887161914) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023607) (lf 101164196823048) (lf 2023607) (lf 2023607))) (node (node (lf 112711552868493) (lf 1008906381149601846) (lf 127558247759960) (lf 112711552868493)) (node (lf 532525) (lf 1117015860944044072) (lf 532525) (lf 532525)) (node (lf 1745107) (lf 981894678385999944) (lf 1745107) (lf 1745107)) (node (lf 3326229) (lf 6051207673089068548108) (lf 3326229) (lf 3326229))) (node (node (lf 10268876947) (lf 981896874993221643) (lf 10268876947) (lf 10268876947)) (node (lf 105015911276699) (lf 9150539918246993887276) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451359) (lf 1103472077786349576) (lf 69825364451359) (lf 69825364451359)) (node (lf 3547567) (lf 828753600833699860) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 774702705502683160) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 119855223881780) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 134703329247300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408255) (lf 765702099425329184) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221568645) (lf 94564711235595) (lf 8191210146121038413866) (lf 13221568645)) (node (lf 102816082665643) (lf 864791188308672552) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062963875027697860) (lf 1116994970223149114) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007277) (lf 6272640657369000624136) (lf 2007277) (lf 2007277))) (node (node (lf 1187975) (lf 102261292744715) (lf 1187975) (lf 1187975)) (node (lf 169328347856916) (lf 1116987273641361452) (lf 169328347856916) (lf 169328347856916)) (node (lf 134154714497172) (lf 8265123241897275113548) (lf 134154714497172) (lf 134154714497172)) (node (lf 3277089) (lf 909804095509102604) (lf 3277089) (lf 3277089))) (node (node (lf 100615985488019) (lf 1035947767908483083) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823350956091) (lf 900819985864507444) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690018385) (lf 134705744805900) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211601) (lf 936830092259754004) (lf 3211601) (lf 3211601))) (node (node (lf 14966841503) (lf 6863008534118911098904) (lf 14966841503) (lf 14966841503)) (node (lf 12027628456416746422278) (lf 9150422830154240180278) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130857723248810) (lf 134705745281094) (lf 130857723248810) (lf 130857723248810)) (node (lf 83566373568519) (lf 104459510726688) (lf 83566373568519) (lf 83566373568519)))) (node (node (node (lf 1122313) (lf 112159514787892) (lf 999907981276201030) (lf 1122313)) (node (lf 130303739076749) (lf 900825483422728232) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448523) (lf 918839885556187200) (lf 14027448523) (lf 14027448523)) (node (lf 3227907) (lf 855758701897170952) (lf 3227907) (lf 3227907))) (node (node (lf 2214731789) (lf 981890277923356679) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669479) (lf 8043618180232095678508) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332425) (lf 9150566961834990714964) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260715) (lf 8781415867995595816972) (lf 3260715) (lf 3260715))) (node (node (lf 84122774184073) (lf 9060728932) (lf 84122774184073) (lf 84122774184073)) (node (lf 864796144030826654) (lf 954868679756480564) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892579) (lf 134705744887830) (lf 1892579) (lf 1892579)) (node (lf 3514795) (lf 6272640665065582018582) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 9150449835259330035736) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 8043699250522946633782) (lf 48933166964745) (lf 48933166964745)) (node (lf 909393) (lf 6051162634893771505672) (lf 909393) (lf 909393)) (node (lf 1035911484024225803) (lf 7305658340891777351716) (lf 1035911484024225803) (lf 1035911484024225803))))) (node (node (node (node (lf 1204357) (lf 123151745089543) (lf 936838888352776228) (lf 1204357)) (node (lf 11544076420) (lf 8486511163792654336024) (lf 11544076420) (lf 11544076420)) (node (lf 1663051) (lf 7822284280641524072506) (lf 1663051) (lf 1663051)) (node (lf 2023543) (lf 6272568599774962565128) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 837769590141796363) (lf 1044949475913236548) (lf 1269899)) (node (lf 16040452267) (lf 1117004865827602472) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556937) (lf 918844281857867848) (lf 123709085556937) (lf 123709085556937)) (node (lf 3293453) (lf 6124985642184786214924) (lf 3293453) (lf 3293453))) (node (node (lf 14161191059) (lf 954873077803057163) (lf 14161191059) (lf 14161191059)) (node (lf 136351858475160) (lf 9150485875051465343020) (lf 136351858475160) (lf 136351858475160)) (node (lf 122060489179290) (lf 9150621011627589025888) (lf 122060489179290) (lf 122060489179290)) (node (lf 3359035) (lf 7010438369321756573716) (lf 3359035) (lf 3359035))) (node (node (lf 120409073901723) (lf 1035911484024356888) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624729795) (lf 1117004865827602484) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 134702523793446) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375481) (lf 936833390257373210) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1409359877) (lf 819749693805658123) (lf 882796792335859750) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 94566456066088) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 8043735281518988918842) (lf 42336231399437) (lf 42336231399437)) (node (lf 206716307161176) (lf 936823494652723208) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 13758734477) (lf 1035927976698888203) (lf 13758734477) (lf 13758734477)) (node (lf 11215908652483279650832) (lf 1117019159478976552) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1794259) (lf 1008916276150272072) (lf 1794259) (lf 1794259)) (node (lf 3277079) (lf 693631310576697356) (lf 3277079) (lf 3277079))) (node (node (lf 14295408773) (lf 1117004866834595916) (lf 14295408773) (lf 14295408773)) (node (lf 855787295844221082) (lf 9150566939844758159404) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12913288357382577569822) (lf 1103489669972656136) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3342661) (lf 7453250299084138692628) (lf 3342661) (lf 3342661))) (node (node (lf 6375612447) (lf 819738698689445912) (lf 6375612447) (lf 6375612447)) (node (lf 117111747322053) (lf 123153758814260) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638249672) (lf 16443572408) (lf 15638249672) (lf 15638249672)) (node (lf 9060024331) (lf 891803990382395424) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 11074183301) (lf 1116987273641295883) (lf 882809992917844030) (lf 11074183301)) (node (lf 12550774955) (lf 100062269456424) (lf 12550774955) (lf 12550774955)) (node (lf 1062963875027648652) (lf 7527172407557188288576) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 69826975096895) (lf 7674593206973476683784) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1302667) (lf 1116994971498381370) (lf 1302667) (lf 1302667)) (node (lf 1499191) (lf 7379517379178834346028) (lf 1499191) (lf 1499191)) (node (lf 14967005335) (lf 981896877409255500) (lf 14967005335) (lf 14967005335)) (node (lf 3227941) (lf 828752500785184780) (lf 3227941) (lf 3227941))) (node (node (lf 1253401) (lf 123154362826848) (lf 1253401) (lf 1253401)) (node (lf 69823216672799) (lf 100062269456436) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510223393) (lf 134702523645972) (lf 6510223393) (lf 6510223393)) (node (lf 3391829) (lf 7305604289999667413014) (lf 3391829) (lf 3391829))) (node (node (lf 10625756950164884619280) (lf 819738703521300504) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027736546106338197510) (lf 8043645207327418089526) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941709) (lf 1103512764146368586) (lf 1941709) (lf 1941709)) (node (lf 837753097467133963) (lf 108857557303328) (lf 837753097467133963) (lf 837753097467133963)))) (node (node (node (lf 79791760605864921497911300) (lf 119852807651339) (lf 127557308973136) (lf 79791760605864921497911300)) (node (lf 1062952877763674252) (lf 1008911876090232872) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 13893198023) (lf 8486457142587358347328) (lf 13893198023) (lf 13893198023)) (node (lf 3350935) (lf 7674728314962298044424) (lf 3350935) (lf 3350935))) (node (node (lf 139273) (lf 1008911876090232843) (lf 139273) (lf 139273)) (node (lf 105015642742935) (lf 9150422824656682041388) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972287513) (lf 1008922873220038740) (lf 48933972287513) (lf 48933972287513)) (node (lf 3440941) (lf 7674701295563557027852) (lf 3440941) (lf 3440941))) (node (node (lf 828746454143238280) (lf 1117019160754192486) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 175926223028256) (lf 1035933474257109044) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859747) (lf 16443179040) (lf 1859747) (lf 1859747)) (node (lf 3457381) (lf 891813891356016662) (lf 3457381) (lf 3457381))) (node (node (lf 8338730055520019054755) (lf 8043681219631762702360) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852041) (lf 8265096208204882935862) (lf 48933703852041) (lf 48933703852041)) (node (lf 974899) (lf 7231754255613330292744) (lf 974899) (lf 974899)) (node (lf 94567060045864) (lf 828755800930730020) (lf 94567060045864) (lf 94567060045864)))))))
set_option maxRecDepth 524288 in
private def p35117 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1baa351c103013646d42b091710d4548c620484f0a45f0824868522d806e0f3a915c1ed04351aa61f284f081a7034c35487890ede14e286ec05721b948a603780550119489e35480d2a36b118c8da5225822a063a911c47b01e119fe33f80aa811305dc04446b58f121ad2910c37d03b9487e04c918ca43b1d04345521b887212aa90cd1d703c5485e1ca8426a317462c0695157851e455a90ac17303bd484e3a1874f8f5e1d3a908c06701a61a8c3d6868b00fe001c8fd520f81e202740d846b9a2e21ae2906c3fb092d482e0409209a376078a903c2e122c54816170918ca40700f4055520188c6019c1ca83f507b11a9e06986a70d1e01fa356c6ad01a514fe330853e8293019c0b38148a3ff1a3c3ac467980ce19e28fec6a301a547ee10f822a8f331ec43cc860294ab0d5c52a51d982ce47628fcc0670486010403d51f78d1e1c228cec16701fa0914144916380ce46743b886eb0452004c0039162a33b019c34986c12339462e8c5822ea3eb019c0b3814ca2d3034c8b481e2a3e71af436546f98ee21be239dc79d0e7547c60f7827ea3df04648de474b8e5e1d2a33fc67f01a547b602d91eb84ea47a60f782148d4b1a9406951e7a37607728f2c1ed2305478e03380f5014e01f48f0c68f0d35477e08b8146849b0c9c12651dd81320932387c7b10e1d476e3db87218f621c828ecc06701fa06ec0ee814723af1af436a46f78f121bda16dd13b05b547563ae872f0d41474e37c87710d3d47463d18732a39f0d5c8d9467b8ee219ea8cbc2c505ae1c5439b87ab06e51d8606c80e5232d1a163428760a39b1af437a47a38f4a1e8a355c6ab01a546b68d682d68ebf1ec43af51cb858a0b5a8e4c2c50655471e16282d4a38b073c1bc51c3858e0d6c19547b38f6a1ecc89e46b18d621ebc346514b858a452a8e0c47d01e146fe244854ea37b01c40e982f102b946ce16291b2a2e7093c06991730de51bc63d686f08dcf1e7437351bb8daa1a3e3ce868ea35701ac12291aaa37301a40a451b782ce07728c6c069231946d608380d2a3670b54892832a8e3f1ed438f51b181da0de28d7c2d5235b44ec31e51ab807e01ea387c70f05a91a663d78698a343026403581eb2342093c8d4c6e523231ebc379518ba3221b9a371c06b234119fe35187ad0d2d19f63a580d30cfe1ab233ac6e30dd619d433e868b0e92462a3a2c6a701a519e606986a30d4e19d433c868b0e8a462e8c5807ea34f034c1ec86a7234b1e743a251a38dd61dc43a451a183d608aa8cfc39507bd467603d8005028d466e02a90f0a333029c15f86990e0f1ebc383519780a602228cac0a308ee03c28c9d19301a5463e8c780d28d7b1e7435e51938d7a46463ce86a6a31f1aa487f8146a31b034c35386790d7a053a385c67d0e15462e00483d8a3131eb435c516780d2459a8c3c069008203f40b3918580f6455606991550d15460e150807305de08da8c0c7890d9945fe0bd84f0a2bf457c371517d8382051a8bdc7ad0dc545e603780888d931ebc36447418f5a1d028bbc0d30d4e19e43a283d6a2eb034c36491738f5e1a928b8c67522df1b440ef516d8dc61eb4368516b81a645a68aa86d0a2cf045c8b2c0d30d4e19e435e81488d7f1afc3c486e8a2c7051c03d91618d72457e3d6868aa2bb1b4c8adc7af0d61456633e86ea843f1bac069867d0d55085e10b8021043d068e04f81a2a2af07ac11441a38242068a382c2bf01a61c148aac7ad0d45454e06c915181b60de23c9c073054207b411b408f80de023a341c6830f25453e31091370cc9438602b90e0a29b027c0d150c78c42431a1b9c6210c790dc61b980eb06e11c7630e83bf09a91a1e343871ca2970cac344c71f0d121e7c31e5125a24a1c7a8a4c61d0c9507de0fb81f90c31451e1a79118a28b186c2dc86468d0b1a143d45143a25a44de89b87b2a2830554185513f816a117a89ec6210ccd446e88d871ea2771e8489cc7b10e1d44de344879f0c7d44d6318861b0cda0c4c32551338c4218fa898d0f7007144be2958b32a25b18a4333512b83b60dfa38bc7b50e2d44a630e84b7027a135a893c7b3224b1ed4386512387ce0ea2890c2c305ad1e6e3cd8602a23f049c30c511d80be086288dc7b50f3d1a06340871b05c91c463d28710a23302d40d851178c0e435288ac29d04cd444e2ef842f08ad444633184b18bf21ecc3da878c894f129c06e84b0a21f18a41ac82e2a21b139426e812a89e70e7c279464f8cd6193a885c34906854426317864ca20f0d3432e510587e63a2a881c0750c660fa2880c74721ff1e2435f50fd87d243ee2cb85a10c3143e607180e9007143de0f881f30c3143d63178646a1e71224078476b8f5a1daa878c06f08260232877c61b0c9d43b623d84aea1d701bc208808c89e7028c23f843689db13cc30784eca1d3159432e50e78cde1972872c4ef09da18cc87150db81460e6486d50e388f201d4200839707d14386037810d081e023286fc06f08f210241f450dd80de0434207808aa1b7111423b8436a1b30d4432e50d78c1243561a7865ca1a707d413350d18c7a160c867c7a10ef71ec43bd50cd8c12178c32e50cb80c206d224ec49d094a03c2864c6210b6e1794863c63d0cca43163cf90c38f6a1eca860c6250c7d12f625d84bd007142fe1638355065142f60fa829b047d42ee247849319c5) (ReplayFast.packedGroup 6 0x4c4a98fc42f0a354c760ce851ca63744cc4c153198f4218fa98bc52512ae14ac4a5931589721352989c2d7111d4c461d58580a61f04fc26c530d8972146a985c19d261312fc28e53078a5e252a97cc09701320d2497c530586921972981d1d106fd4c0609e84d6a5fb025c04a80990a52149c49e894b0bbe4bf297fc25f0bad4bf630e865d06a20d2c447885b11b20b1419787250e0209cc102882aa5f7097c19e52f991b24bde44792f5858a0cba8e2c29d06724712979c06b0e9246948ac8745001e08aa978c09b08de1d32907d147069e483a948c1dd2522029a977c05f04354bb634c8742a5d70f64974d21d00fd1e76034879d2202053a973c28b06fa0d82972c5770ba94b8e355838b06c14b8607c843f009202aa96fc04307e20f6496ed21d00f94b6e2a592d9897e146a96bc5e308b94b5606e857724dd4b4e053929103bd43ae02b90eaa5a305e40ae52cf897e150428d52cd8312057290bc28f03d6485a965c0fb0092110c05552c9817e06c2963c04100fd48ce2bf9232a58b4afc37252c387460e8430c52c18e960f5a95fd19104a94af623c83e8a57712dc26a52b984d2085a95bc40307d14ad6233874ca56701c40e980f0a56300f41fd8443255f01f4956d1e101514aae0ea815ca553177c2ed526980a649a2951c37506ee0d2c95152a785261d12952c32705221b1c378818f002609520c7c3270386063a951c2c906854a861b380f0a53f075c87946df83d2093c36f8212a53b17d494dc5770bb54a6625b871ca52f158424b529587220f5a8e0c1d300e24702949c1df01524a4634c86d2a51f1224937430386060bec30c50f3854a43ca946c6b30d354a2e2bb85b2a5131b1c0c85287858a0ca2942c443015143c608690f0a507462492b52818ac2077a93fc479095149f61c1865ca4f70204922d2450d1549e616f831aa4e71d34356868b0e9649ca93bc6910dae077a93ac3ff010149ce03f927180120f5a099d1b30265475e2ac81df23ae46e2935c10524d549be15285f4a4db133c09a526b8ac245be3a6916ea4d305f48bc5267a37247cc0c8514b81fe09b48a551fba3f60202932d0f70439498e03f915f22ad4986243839707d1497e1c883d8a4bb178413d525b83a6496608c815ca4af070408b91b884fb0114053427984fa196c13c5255842a07cc2ed5253854a0dd2928c39708060f32927d0ff237149362ef865ca49700cc10e524989ee077a923c32506f60dba922d1890291490e0858451018149061cb83cca47f178413f523d8d7a46e290bc24f0df21a7c053520d8e6a0dfa905c39d0736186222ac05b04ee11540605203854a0dda8fec07b23f71a2c8c491b88dbf1b7c37a51e380a645e2882c0f9008e09c488251a384e2029a8d0c699014d467e37490ff029d46760b3917ca33309a4383518b8c6e0c3a186c637060d0c1618286110619461e8d183d8a29700f4053510980ce482a882c095233119fe04a867ea1fb01ac8fd50f580d6462a3dac62522951ec603a90fc8ceb01b433a47af8376461a126c09904991eb6080920c8f4b026c90b453f88ea14fa3cec46d233d1e6e04a91e28f2f186c8844149837605223cac1bb23391e2e04a92028f130a3c8d0478787fe441203fc06700fd01ee033807a80fb019c03e408180ce02020c7c097031d08a603582288157025405542538132094a127c099049d064604b81908327025c0c943db80da0f6a1ecc06d07b1029e04a80a68847026c21143d780da0f5a1efc06d07bd0f7603683dc845b01ac116423180d608c2115c06b045508be035822e829f01a40a7414b80d2052a0a6c0690299051e03481468843026c210442581361092054c095015102b604a80ac84ab026412a44278136109a128c09904a11e1630d90f4811301c404447838f4a1e6a3bec7a50f091c6e3d2871a8eef1e943be46fd8f621bf200cc79d00311d963ce87648dbf1e7436f46b38f3a1aca3a6c7ad23f919ce3d686728e6f1eb43a647358e6e1cd2393c7370e4d1c5639b87148e071cdc38146ef8e6e1bba3bac7770ee91dfe3ca87868ee71e543bf46038f6a180a3b8c7b50f051cbe39787728ed31cbc3b4475d8e5e1d7239fc72f0e7d1dbe3b8878a8dc31dc437047678f121dba39cc7890ecd1b5e3c486d68dbb1ebc39c46778f5e1b72301c7970c05006633b80188ce719cc00c51e781fa019c8f3523b864e070c1488360a2af01ac8ab517d822e01a48be52258372489291cc10900a245e291bc62d228945263179148a22b028488a464f8c36193a91ac06321d510de051843681830274060423780e608da11fc073047d08ee039823a847301cc11c423d80e608f2133c0a104cd434e05090d28c8f186c32344d78c3a135a1f4c07507d10576038815c811701bc045409180de024226dc61d09b5135630e84d489b3187426c408d80de0232324c61b0c91193630d864c8c97186c32551ef82f247ba8cdc10d233542f603990bca3830a948e051e7a3ce01ea912c0972449482e2b083ff241548ce2be8038a443114425547018f2a1c028d5c0ff23551c1e145810306fa0afa379c7070de5477e06d85f4a36b040c9105171838601ac17091de8e5b153c37bc4bf0a411b3637b86cc87171dc43964385871619541c247538e5e1d4a044c05301111b1e3d686c68dd7025407c8271008e029a33dc0190cf6)) (q (ReplayFast.packedGroup 6 0x1e9c16c85ff0c794e8e32d93a1836206bc02c80c0a73f10bc22e539d8c6e13aa3bbc7110eee4cbc16b539b86a2178c05f827ea7330d641bf529b8146028494d53979cb240a41f8902a8f231ddc3c853958cda1e129c9c3e50b6519263368648a72309c4777538f840e16229c6c48f0bf14e2e051809f0a3d4e2624f856ca70f430c332538181460274018801d0bbe4e029c2c5f50bb94e0e2f28664a703117422d849f07994dfe16b92558e2a1eac31f51af8b0641463b987128d5318cc354504d858646ba7d5c35b218d244694e85d892031e8489c91c691f709b477048f58146027c477c4b90a4123ae1a788e4919700f403d45958b2a1862461c01d005e086a45cc8ad0c7922c631288b08d031a043dc48b5915a0b92458c2e50c7e22b634387aa915712bc22d46f78146027c37b48a1807a01f48f0878a870f228401680df02ba050c04e809f1222230c45588cb070d22ae06f80e1013a027c1b78719869e06c21c3c719069e0e1a38cc71906a2239238ccfab2252028c455871911ea13e427e890111d64b3c2b6849f11f614a447747198c4a0b1c04e80a1013e0d548268ef905ca1c640d69139025a0b5c136883a915744a405188b109f213f445c88ab259e15b424f88b50a5222b27d5c0a1013e3eac828832720cd230e01680df02ba244445080e111ca196c32a8351069e0dbc4614911813a027c0bc81ac9187028c04e801d01424df4461891110c20d548268ef904de495480448e5813a027c0d848a1805a037c0ae809d013e4dfc0bc88a111be4df4465c6550361228604e809f03624dfc43588a10c4a0b0c0968143069e0b5c465870d0e2e2394172537f813a027c0d6537d8c5e192a9bdc62f0cda192a472c35911c94de614d81f504714dde02e80c0a6eb2a9c54b83b115114dce328937183f607f430c536f83da08e29b6c35126754dae235839507be484c2135369873612dc1e7467380d6079c33952b7872e4ada9b3c46f072a16341ef53658b1a0f729b1c29503961d129b0c0f9020637d29afc16b029914f62ab853ca6bb189c332507ba0de0fec83d535b88f212aa9acc1ef04cd1ece3d9879ea6af1624867d0cf0c794d260389348a6ab10f421d8ea6a6a71a0c3d35351872a11ac1fb934fa5ba0f5a9a6ceaf02d63a5a9a5c5dd0bbe10da9a4c07509d94ba623283f525d20f727b8c1e91ee14d1e01e843d01514d1614382891dcd4d0e02f8140a4db0134936534181420a74078533f89e64cde2ef85d6a66b0ff4267850a8d630ff426786b100f94cb619b8370a64b044c08b8e988d631ac409a5317824e45328d0d1a10d1945960349164a5fb018c10d52f980c600e28c9c5790c6a186205bc34d0bc602dc13f46f3850e0afc37991dca2870a1c0f4826b049d445607780dd0472008404648d988fe2362771c1bb232605324bec1cf06720a741b7496f86724452399c7110e6525961b182c90679255e1ad9142929702fc0da493d8ae2160a496c59112171dc43bc482b8cda19723e2c3bf09b50f463e2897d1056259433583d125fa255a42dc66b0f0920ae1e8852512ad0f463e2897d1056186c42d865d0cd625941e8852d0a5624f44a5871d89721c72447c29d06ed216e4b785e110b620ac485812d0bbe24f4297894b0972135444783ab1dc5242e48589650a564cb2485c7c512fa186c33593290cba252c29785df12791fde08584ac87a31f144be87f70cd60f4246cc39f07d10f464b283d1262d1fde99f885b125a0f4499b812d12de4aec4a583b326810f4699b812d0f8a25f430d83d12686216c2f187f70cd6197497c83490e462364992888e8fef0f449a1885b0bc61f144be861b21b225941e8933512964d0c42d9337125a1f144be80950cda242c05f813d0fee076c2828ed8a6874d0c99b53358a564cd44b25343875604b44b79341911e3b8e04a8099041a09cc37f87110eee0b64300858687a34cdc3e2897d127a0f44269852d0a5225944ab866b267e216c4478061013602544b783cb041a00dc1cc821d0a420694771533f8f8a25f430d933d86a24c1e2f0865c87a34c1c49e43c7878e008c1e853379306252c99b852b12c94cee08580c0a6730174225839907914cde4c1894b266b14bc49e85df0f8a25f4335861b0cba20ae1a8834f10b6242c158882aa65f18042c047c58f8a4cbc4b2852b266d4cbe3e29335265e24f299ac7c5266a4cde4c1894aa66b149c4ab842f0a4e4b3c4ab533389721362998c35706594cbe294852f12ae4cb64a593298972135a98dc0bf033a06ca98cc66f0acd4bde161835905c9260e25b84d68f8b25bc4c184b3265e4ca44a5852f127a14ac4b287c512ae04b498d87a10ebe13441d583b3125a127c8894983a65e4ca44a5852f127a1f144ab89830c424c6439092f726594c6e98d932fa652252c297893d0a5625943e2895709fa24b424f85410ad14cae21792cea6531f144ab84b9025a223c995893d0a5a259499488d9033a150428e532b911e04f43fb87c512ae12e4096932b0f4244e48e5932d91b24c4e0ce88bf885e14823e2c12d0f8a024c2948527127a252c30e8139027e04f43fb888f26561e8489c931305ae0b0c45f84b70c6e135430c920b0afe00e2995c9830c4218fc284929912594ca697b93278e464c9638891caa64718dc0aa8308a643097c88552f7812e026497b53138582) (q (ReplayFast.packedGroup 6 0xdf43ff942b1ce9111e1f5807300e201bc1f78e5b1c4a38ec7258e8303ce05a40dd87c10cba111c2298e7d0b7e37fc04d846b0b1603dc6fac24127ed1f0603780711c4a06ec72580e700520d440d5834b04ce37fc07b901b008e4b4a34fc5631c2217f49a48439088a114422783eb1e961a7ca16813d28320c8a34fc565276e1a7c014910722391a7e1bd869f069a0a0a34fd01f00de4d84073807500e2019401482670f8237d46fb869f1c9a386c7298e311c9e06ec6fc846b22d51a7e039807100de011c055869d0d3e1b5c38582bf048239847198e1d1bf305a40dd81e29bef01cc0378289050e395a6fac06f26c201d4039807100ca38046fa8df71c0637e46f99345037609042358704a03f039c037802904d2099c80d8df704d637ea422c84505721ffa80dc26d04e2391a7acd42d1ea7513ca0c85ba9e9700ac00d861d07993a4e22784aa92f7009c00d861d028122de0ce82c9067d111e07480d7088e12aa3afd255239517f645b8e930ac63c9c4b383eb01d2035c037894509fa3d2c2fe8e8107da25ea2fec0730ac63c9c4b3894509fa01bc7a58e6100e238ac03a83ab0c821e843cf875f2186134425985fd09e225ac31b8f590ccd3d2e2b18f2712ce251427e8e9307d650b41f883f507d603a406b84af21393a4e2b18e111d2622dc2458f2712ce01d40378029128a13f47a58f4c9d27158c70880e901ae0fac2578e92916f158c7938967282e220c4b5863706e622dc7a8c7a11e9f44e48904e9380ea01cc037802920823a4c7434f4b9d123a4e9778e931e953d3603a8073208650a48204f4ba03a0ffc80d4e13a14e0ffc8544e119c2201d40378e131e963d3c1ff8f508fdb260c3f585410a4e1fb27a5c06f00ea38447098f5307d63d9c7a883fd1e9600ac00d89830a820f247a6845103593d6617088b69d27090c4104e1187d638441f883f71d253d3607480e501ae009c8a6834b244206d2749c983285a3d32708c06f1d260fbc70883eb130650b2749c06f1c2916d63a391a521fe1d1400691b88ac715442b1849307d603a406b807500de16d42578e8692f712bc74745b58ac60fac07480d7095e16d23d4c6130c1a13c23bac2411cc516d62498f2701d2039c039806f1cbe3a3c281945112f616342fa8e928ac716d424983eb00523d641fb940d0c821ea43ba856325de407aa0dc5710b01479e14a9206a03f03f407480d700e601c42578f97208e407c0b381bb0082090c0f3807b23ce1a2c1bd917b00e6411c0388f9705121e5411582df283550367ac83f70b6a124c1f58f2701d2035c0398029095e411c977901f048620b27accf2728a63d6428184f712f62534a0b8891130a187c31b88c1224250343864f5989260fac7ac545389260fac7938f5928a3140c27b894d289f18cca0b4f5981d2035c03a84af214916d624983eb01d2035ca2784af1eb116c62da860d0b61513e1f58f270b81513684093fd87ee41e27b3c3eb27f93ca603a80711ece058c794544b8c42198aa24c42f0ba9511e17082951dc551162f180bf08bd19f633e83dea8870d5c89e544186960dd2a1fc3950841459e0e09166a87b039401393d5229950ee07380e507020ddaa1cc85d112208344b854378e1e1e82a1ac209238d50ce1068588a51b02a49468134a863005c00392eaa80f0d2ca034e0f80e201bc7075413a8262062a17c68b0e820f5a976d2ed015150b6015801b0799192631883130c9150ae1a4836ea5bf0e4496f4ff780ea01cc0378e5d048e3fdaa14c07500e601bc1f983ff1cb9509e03a807109e150962958948a84714ac45748a38572228aa10c8bb044a25b2a0fc93d283b414416a541b81ca01d40388f97214a0b842c69091240642c2a08c0e901ca01d40389410a83318bca0b4f1b80e601c40378e611efa059c7e14e0d80e601c40378e0d1c3a05c478d4e0d80e601bc0b581651c19505e03a8071282b12dc278541392920894457541189e212fc2a74f27a69203a4072807500e2153c31784bf09e13c76793807100de388673781691c41383e78e94111c1e01c403781611c4150460388f1d1e4f01bc71b4f1d9e4e059c0b68f1c9e4f3c9c0b18f62a33f467c118540f804e006c0a0540da186502e2f38662a8131cd43dd494b86a2252aa03c19d035d2156102820910a9501603a807100de3dfc7368fcd82ce3f32a01d0fd2803005c1ef53ff803600a410d53fd81d2035c25753fb8d221d1c1fa83d7001201f2973c1bd25cd4fe68b0814ca7ef0a2487e46758cea08aa9fac6130c2e07fa9f9c127023a06ba9f8c39107de0f5a9f7c1e727db0a5c11553eb89aa05029f4c3d901a208aa9f3c0510212022a9f2d0f907d14f8e24383e8a7c315dc2ee53df8b464dba9eec44b27b70e6421b53d98a2a45329ebc1f7046d4f561a5865ca7a714440c953d189820e9c30c53cf8a2e13ca9e6c28f04614f2e0e3814e885310a496d53c9821202329e3c1db260619029e2c5cd0c314f0e2b3934909394f061a881b1036a046c8a64965868e25929dfc07100de06029ded3bd104a081444453bd841a081c40153bb80e608e401780f0a7731e843bd8580a76f0d1c32e53b58c4618ea9d9c4b7276318dc30c51078cde441a9d7c053011d4eb625d83caa75718c49d4c5bf0c8d4e9e30082d8a74b18dc27742dba74a1dcc2c185fb0c020b6c31e53a58e26) (ReplayFast.packedGroup 6 0x159603287bd0aca0cca3f4c9831e4e251427b84fd12cd15960b283ef022604b41f5807500e201bc0c084ed0fe215942a08e5b1c7606ec8dc86bb0d861af434c874b0daa1fa46ff4e5b9e963d9c1b7943d1cb51fc63f88f270a061fe272dc12d035937fe1f783eb01d2039c039806f1cb637fc3fa858d0bea3a126ffc0e901ae01bc2c583df095600241ca84391dca39f42248dfe8fd303241ea87f5289e49243f547bd80ca044c199812d07d601c40378f7b1c8206040dd87bd08ca0f542358e8f0fea46e4746944f0d763d4c3f586991d020ebc02687e91dca112470247bd9ef601bc032812d00e206043de8e41037601cc0378e6102260a247c3c10322c93dee037806502c239027b3c0e901ae48827afc1bb022646e27acc1c923713d4e015801b1e53111486d8f1da6520f22782c9830791397e84d83fb214d389e0e391e686670194713833300ea04b40398fbf048a3ca40378d7380e206043e643339c4e01d403883331ae606ec7c883ff1f2535ce713806502da01d403980711cbe41047c881131ae5397e713806502da03f401f83eb00ea01cc03883fb0926077c36a868f0d6646ac7bd903d285a044c26481349ae749148d5433381ce039403a80711e0a06ec0dc81bd1efe3d7c7c38d7307020ccc1ba4d739e0a06ec0388075037e3e546b98065025a0fac7b390e91cbe06d2782c3eb01d2035c2578e2700ca3c1436a868f02da01d403980711e3a3dec7a6c11324793c760b691aa9e0b1544713806502da03f40ef4e2780ea01bc0328e271d113b9607b80a89c4f389c264807500de133c73d83eb2859389e037807500e2389c0b2812d1db306044c187ea928b2514281894c9d7b011409a4e938d661b2a73ac04501ee4a3272fc0e901ae114c2554e5d85be053272bc2e10f2912360b3848c9ca318cc27a40ab84e202aa708c1e70451163e2f3858e8d0b1a143204e018bce0d649ae406580ca37e62989348908b44ec16b47c181fe0914144874d22ca1a2c002807a8bfb19bc2b54447a1360ff4854433187e20fdc851421f87ee0fd48574065843e38442fe84470ada38442fe821f06621f041fb83f100e601c40328fdd20de3e3c81f80fd02ce06ec3ca82450512481c16f943b2115158e0f590fc80cb38442fe821f06620fdc3e0807300e200a40328f7d25de09147ba835103563af413887fe80cb384410f833107ee158c039802901fe01947e18f1b25de06ec7fd8041048e123693b807a80cb087c19883f71c22123421c84451bf21144134884500ca026c7844df9843e09147008df89c9b083416e8e3da0a21622700c34f0f9112361f5848c9bf309143ff4845851209141fb8029087211140328ed91e124bbc23587af1dc90196144824501fe0fdc0328029007a02ac34d868f0dce01ec0b392ef1f72079c6fc814504511f061f583f107ee380422388450f8138067a58dcc908b0fac07480d70cba177c25547c187ee0fc41fa83eb215e3d6484e43319c2217f410f8447066215b2371c28f0dc50cc610f807100ea0cc47c98e111fbe059c07e80732086158c01487c123f24bbc80e47c180e201d47c98fdf0376059c07e80732086039c07286910dae078c1bd879506fa0b7c1bb908e8663384410f83eb00ea01c40378331289a061c7a9940e891b03a406b84aa86df03a406b8e928663087c1fe85fd1c22111c2b183eb00ea12347ed807500e23e340dd816701fa3724039903d01ae03a42558795048a0b7c170908706620dec1c081e30cba1b54229868f11963c12198c0751b92035c07484ab01ce03941b7924d00ea0d2419881ab108a41641368f04891b035c1f580e9095617f4708821f088e00a47a592ef089e19741a7848d0f811f2615b880c8f8f0adc478448d848a3fda223c3eb01d2035c039807100ca00a407f844707ea0fc41fb848d048a1f0c85090ad1f324bbc25590211fd210e42288041037637e478647c38cde039c07280710aca3f8c7cb879505be0b841bb9090891b41242b29046888f01d4039848d088e41142b28f4c891b41d483b83ff0aca41ca223c289048a111c07f866b0cde01d42468fdf24f21e52246c16b091a071c903448d8cd620c46fb882c888f01d40388f931f2a0ffc2b28f90843f17f4708807500e201bc01484470f863d347438e2725de39340f3856d0cde19ac71e810504821f1c246821e8f8f20c441685f7218d1f0e03780291c023a3c23292ef1ca615b4039806f1cc2079c0388e2b01ce0394032866f0cd639040dd81050512090410f8e7706ee0b7c11486e70e8a1f1c3e485f7229d087e14481bb00ca0b841be82290f86087a700c06f00e601c401483f31cbe38a49778e510ada19bc3358e3f02d20904418882d0206019431083730f3e430c331866708e60df43e194469bef1ecc1b944478bfa4d2403a807300e201bc2b284471cda396473781871e3a4df43fe87f90c420dcc27e879f0fd6430ca2786630b1a1fd2223c3eb01d2035c22384aa8d3f3a2c1f78e82888f17f470893490ac61a7c6fb84469bf30a240f382710cfe02ac1ea869b0dce08aa6fbc07500de351c6a083ef1a7d111e9ff8565088e49340378e5300e63984120834f0f83203415b83510ffd111e9ff856507d601d4038806f088e389c71e8e4d02d23a2c2ef85c121d201cc03a806f1cba039c07282410f9a0c5c18a880d056e)))) (q (q (ReplayFast.packedGroup 6 0x12442fc54e38a5a14945cb54e1867e0d0405094dca9bf027c0508340a9bb0b3c1688038a9b704d48ae81dea9b34a6425754d785662ac2a6ac6372091534e10282d499e3179c2fc4ccd99e214a466653c9a7921bfaa68c20528dd533e01c82cf1f21533610694cb8c42532a16dc12d05b5532e1b9870fa1a21e84300870ea99308349ab9433283b17fca0e54c7827a136a66cc52d0a4a3362a62c20d041228daa61d4c30a52149467154c39a1a14b466e54c18c6a15ec30c54bf9a22149468d54bd841a082451e54bb973214a45d754b981760f1422f54b79816149460454b5841228eaa59cce10a52342aa58c20d146952be30a833ca95b0b2492a54ab840e291aa54c4b909aa4ca4a53c399294b01841e554a3825a4482a50c2051569527e1388b4aa35f46bc16e549d82062512a4dc12d2651526668e852d19d5525e25c949580c6017c26c4cf599ea14a4668549399f214a466a54918c360b243188618a91f1c44a37548d97fa14945ff548b965e14945984a2d841a082451654898a4e14bc66c54878a4e14bc5cb4cdf8a4e14bc66f54858a4e14ac5d74cd78a4e14bc2958cd69a1f149c2958d0ea90708145535481841228faa3fc7710f3d51f62b8862321a151ee27c8bbaa8f3414416e5437841a50dc860547789fa4302a3ac63307ca13aaa39c6230c7951c6106946f85860b52850c34b214151b61a382c906c60cfaa35c2c328d3080416a508fa122423c1f6908aa41b48343dd5437858650daa33c6330c3151961be86611229518e8e582d705862f52a30c0a3097a135426b8399027200e250ed4611972142450e54618a06141c501545f81da0dda987c3c5261d51761a6882a925f019449748e980ca23a2a2dc3592689516614e81cf06e9515e086808ca8ab062c97a5453806a008c0a0545180664532a26c52518f550f616182d8a8771284078543182620b5aa16c3530ccd50ae30d866b0cb950a62608038a81f18a41ac8664a81b18cc2db5125a24a4a1aa05c35706e6446c94353fba7a64c6e98d87b8a7db179c8a753d98f4219029e9c62728154f3649e82410b214f2638882dca78f00e416893b9898618629d9c3531bed41ee83d8e6ea6fb008c10d482b8c3620aa9b2d2f5224a471a3d9c7b30c7d4d8e1ab8c56a6c316e42d7535d89424d2e1e0845e9ea33d448605345a606430298dc7a306e54ba62f3935c9dc701a477152d38c5e186248ec06512393d6e20385b70b7936268ed86649b0f361c2ab85611b113d5e7968f570ab63d6a6f3c6210c4a2d826c3cd870ab6379a968c4f709f22e42246c0fd09194b3628393c692af18a44ab52b181ee4b4a948c1d52599475e0df91d6a213040488451a38206468a2c7c6270b1d4a1608093fa91f709ac47d527980d64d8a90ac0fd242914f6233853c9f7f0404974479d83921e723c3c48b0f0d396e04e8fbe888f178472d40ab808e02aa198c331088d49de0e293d2a4ab18749d9524988e64d92922c0fb250948861a5931aa3f303ec958424d852209328f9c46f084d14fe0e5853e8f3700f43cd4f4b83a23d2a772c0451dc946ae07f9360a2d70d64896513b83ae480a3c5c0f50f153f0e0e88fc2a26f19ac9be50f380a24f22869c31726f542b614d90d2a157163433a50a9833a147a850c19d0a3a185c1a1509b812e026497a5077891241d614f80f09c9f09041228e4ea0e70834139506f833a3e4a82cc1ed046d41261648306a08f08242c15045840e24f2821c033003e086a820c1ed047540fe30a85b2a07b4d2c2eb502181fe19d280fc617061540768b0807c9fef0e441ed4fdf84d61c1a33ad4310ce93f762448e5f83ae153a709c1eb27991e1e1fa8e5e843f087c74887871d29087e10f8e129fb70ed41d98a869ef700f47bd4fc382524f627dfc06f021243ca7ccc6bf02993e5e028841327913e560f3829504513e4e25c851c9f2318649058f8f8af600e271dc6211c753e361bc8377068e0d0a7c3c59d27c53df6086841301153dee07a91a100f53d9e094851922993d4e17891c49e97120428b854e9e1b04848de4ed98bbe15f421685d49d1b008c1cc93ea9d0b046417692d09cfb18cc2d64e5b84be09ea714c5e70cca1ee438d877d05c618042c8492d8ae224f42f3892c9c4b47cc0c94df387f2110c02480fb08ca0e449f88743234a1b743ac83b709f6125a3f4d1a507ad159602b841101150dbe3118571277218f2199c58d27d9019603880730aca0ccc032836f07ee3df40378245025a06047b5816d0f990dbe038806f025a0fac71583f307de38a4712836f1ece37cc3f4934900e201bc7158d31025a43a40c08e1927fe05bc70d827106a21f4a71dd1370cc537d631a831c928b079c6fa47f1825a260a3f6c1bb1f0d1f0e16f897c8f7b03dc9484673a2020f7a2b2c7bd066615941fa83f70ce601cc8238df9215a15b419983f507ee1f0a339c7bd00ca15940b18113025a01c403781811bf21fb41f5833307ee0fc4032812d21423d4c7b3833300ca00fc1fb807320923c348558095072a46ac345867327fe40823dec3eb01d2035c25780650aca0ccc1fa83f107ee04b41f5909d285a01c403a84ed01d203943f8456580ca04b43de85650fd11fc6994854e8acb1ef42b2806502ca1fc44a28dff8cd615b24a2c06f025a01c40c087f88fe31ef4037806502ca04b403884fd1db1) (ReplayFast.packedGroup 6 0x130caf555fd82120302aeed5dd18de14bc63c55fb81b2575aafcc35716c957de31b84f0abeb1b2434655f3869e06d2af8c35713ad53de28d852125b607440784c9da9ee14ac2978c9cabdf18d42d94c97836a06c408d93429833306464b55ed80720664a7055eb82a204aa8a0c2c9228157a68a680e50071579e0cc812aaa0f18dca8355e5827a15ac0d68fc309ad578e2968a46abc314c42b555df8a8215aaa43c54126112e8ea438ba30a522e52aeec5270a5231b2ae7c2c52b9d576e09e9328abb314bc52355a1896e4c3a9dcc6332771514604f80a106854e4632a81b4a0034e447ff4ef1a8a2099a47dc8fb1de209c48004ce5ab423392aebd14d03613c860518f20abab075c19f55d38a562aaaae8c35906ae2b6aae7c35706555736534852f14d5572e583852b161557262968c6c96c30d545b055c78a624b62ae2d5a5276155be0cd956ea76312fc9d855c38e5a147aae0cef904e24022922c04924893dae0e6812102b93cb60e7914c9e430e6401c4e159c563cb470a81671e4138ae7208e2b02da3daa720c16102c63902adfc3a5086d5636333912d2b1956f67378245206156eea089348ab730a8411c55b7834a062297bc48507d1317631492f6983331741aa8c18a1270d5c1bf4fe99fd20df484955b5832e1472ad9c34b033a495444748b58c4222d489955b180823efaabec6352b4a18625f2d57d17c9567e1ab8bcc950b044c0dd916494cb298c53a83551509295e102936494ab299452a8a5699ff567c72482451fe533e667c8cfeab5f075c27655ad85da13c2ad5c637277156a658d84f9162d569616595a4aaeb01cc0739574a487017492144f7963e2d1427b8b36ab4f42e484a8661216d56961668038aa1b11ec2544a6586b20d6c53254f580ca2042654c2a3047127f6a7a89fd0a0e32a2a7ac50109f228023e0c06b0f812f96613835b17c953bea7a94ef2a1a33f2ad1c19b0a41476e1ab866723b60cb2ad0c52b0a5a3352acfc24704823962acec197035d566e18d9080ab3339c4acbc245206956564a8898509f225aaac9c63709860b3430c558f897a00e409c84d69c5314c498d4cbfab1e32fc71441d982a607628a0c6372281564605f845a860f18dc30b83069b130d5c6c4832cab1f332468484f71a4532fe27e84f9197d56363138c14ab17419c1be8fceab130d5c194558786aa27b2ac2c2b91499560e169920aab0301840a0557f983e0d6c5ee557d86b20d5c5eb557b832e148238dc71b0f71047608e811f0c3155e626083a8a24b471c1ab9124920324041b9557786ae4ba2abac07101ca0dd41825573816606c29e0c0f101664f02ab8c2b9102155be263851caadb0d5c8634b5596aa0d6c5b1556b8de21b42950c365254155a62f09106aacf0d44059827ea927337ca495565803600ac0378075079e105aa64c01b005601bc03a83cf0835132e26594c8aac7122c2b651af841a46baab0c359218d557e4e48509170d5576aae84fd0a0226b2aaecb170a1226c2aadc6330b5d556671e82d4aaaf113c95d555589e24aac27555538b824202aa8cba10a522edaaa7c19d0a413dee1388f7aaa9b036c06c8376aa972d341068bc697ef149c2978bf6aa830ed4aa055498a824c2aaa3c66f0ad9551699d856caa871ee433351458c5a19ac8a24cf78cd64e2266eccdd0a4e14a46694cdd99ee14bc66e55418766328a24dc4a3093603c2a9fc52d19d154f61de84d4a2470ef4891541da83a160aa9dc6330c323e3e2bc8f8eaa73067419f5537877a13623d9c6210f6554d62958aa2aa670d2c0ce930b0a9a223a3c1c2c30c521e0aa98c3e5082954be260857928cd54b62609192aa5714ac68053878a4e342a3c6d3870f19343e59d8527166133fe6878cfeaa532a6c2948aacaa4f02ec0da5431858650c2a40c20d290152c610494b0a91f0834a475525831606ba925c05f24955206a408ad8aa470eac2c3548b8a56522a9e4c20d279209caa90c3150c951c0e106943304e61c0c3c0551f8a561494679551d840e262aa8dd12b0e671ccc16b5519844a1642a8bc179035d50ee1df94c689331264a1d551587564aea477c19d11dd544ea378205151d544610482c3283d543e584820714f954362828cac9367076c4d9550b856e0acc53d5509856e0acc53e550789821862a82d15b0e852ebe5d7852b0a4a2e8aa81c2b91469540602e81b299f314942958cf8911f0d0c447833e99cb33fc2978ce4a9fb0adca7e54ff837e5272a7ec2b314fd53ee295852d17294ed65d2852f1731338e9da8ce2a6374c6ca2553b58a5614b46694ce399fa14bc671535399e24d4c9da54f98f4e1dfc2c853938c664e4aa6ac3112645335e1f28e7c975f2ebc5d24ccd86c65352665ccd7199a14b42928ccaa9ef32642968ca8a9eb53d4a7754e989f213f42808a00980f149c2958c069a1b3434a7454f589f613fc65e4e2999fe140c65746858c5238a2268c68509a153ce161862505c52ebe2938bae9a1b14ac2938d0ca9d353a467e52d1a5a22e445de84f717554b46a7992d10a062e1aa79cb8b09fa2e92a78c52b0a4e3212a77ca21140a13dc50948ab813a028c06a80e311551f9e03287e6804b027c01294e0a9db42bc7f5855b216d53aea6e833ca9d3149467b4c178c4218943118c16a9c7140c4e254bba9c652ea888c6292221539e2928b88a9cb)) (q (ReplayFast.packedGroup 6 0x92c13d56858c3a4362b41c2a127ad5a06106870e84b7096c885567f8bca17e2b3ec2090e1d59ee3f891caab5756ac01c50a9885e42a2456c35b0c4a23444568372abab0744aea4ffd897e56fa468c22511a139567fe87751ca93ff612282471ff959e615c8a32acef156c0f0567580ce03fc1439226a20b0df41459104ace700dc017802900420d2ca75567183da4bba8fbd635048e47dab37c4b72cdb18dcb35c15509e159a630e865caccf14cca2554db822606eca6d55fd80a257f2b32c05b2675598e57d8ac5041228aab30c9832cbf018426a565d86b60b1c194565b8c4a18f2b2cc44900b24ceab2bc295045d42ae23990aaacab03d403f5653837a04143565651a01e090481a564f87621602a04d4092731593694585f4ac972aec528820d1479592610282071785591e4ba8861041a2252b1ac0412c693886020807c9c3738840b981671f0123c670d817311e1386e72981691c355916122960eac8743dc9775641822e0642b1fc5f304c2175ab1ed37104cd58ee240851727b558e624093da9ebb0fdc7ae563783ea167c11c51f7a3ee0afab1ac24700f558ce36b81e2ac631a4439c850aac5f0e5423583d8ac5b00f403e432b858e0caab15c099012e3b0aac1c037006a560a90cc1bb2432051a39fc73f0d4158a61a885e128554a060829280ac4f07d414d82368ec304643b0815cac4b014c0a05623a5e60f64b10c011002e43f294bc3f3252d198e034806b05cd14d62f585350cc5587e151823ca83b05540c3470f8e1e17eca0e470f8e1e18f2916c063245a08722d9c11d028115e62bc83e70b6558762408436ac3358644da84f91361586e59b8b4509f626eab0cc5070a022cc2b0bc53903221b243b656158bce3eaaad9c5df10551e462fc87910b0116be31a85770b5d4b8e0e5846725c5565625e84d486d30da41c25539886a146aa99c1cb06ba507aa65c4c309e150961888384a83f041c2338704a80b018c79047f788921fda9eac66b0c8d4abe2c69078a0430a2481046818c521a04896527b8bbe4f52353c0670d4d488e0fb823a9003028404e82791001449e2d192b69eeb00fc08a80fd032257d403e4f4f88e24fc2736c46527e138ee086806f03ae488a707c0a1053603c26fcc46b072a0f5a4c0c115037206424adc3fd087e4aba0fec26703fa17524a6c559037e4852358c03f0d6124fe0e4814e9277133c1db492f925e1cc2478c1671ee9238607f807e91b70824a0f489d8d2201f2444c57725fd21160ce8617067d1f8e7a787b68c3f18bc410861f1112141c27c8845113a23c489487e2913b208430f88890a0e13e431b93490a62227446d835922d61eec39a855d06fd236e45791290fb92276aca91290ff9222630f88450c22208407480e500e201bc31f8891111215640ed87f9030226149a4812d0a9e18dca9988c111b645ac89391ca9113211431f861101d203944c293490a62153c31b95331182236c8b594092125187e422861f0c7e3c9c07380e50c6e23044c2837706b20c6c833463f8c5e243230fcdf90c3e18fc3cf90c3108a18cc444890927a6244a444c63701ce0394422888906ee18cc30f863f0f3e430c30880e900ea01c449d88e1118a13b41ab854f2a662272470c0e901ca01d4038916b06aa238427695330a9d24ee31f87ab0e6a1e7c38b806502be01bc3d988c51302225c16194f305ca39dc9bf822502260dfc07f927a911318dc410893b108a24fc31c8073063a50143198fcf03b624244449030927f24ec42287e30f660d6431b87dc927718e44228637063a24ec70787fc9277006c0138141025a187c41088450c7e1e8489c860d0c22039444b893f2b6624ea4a4c34b067d24fe292895a9277472c470492f8e424722495c36f0fe5234616382e29113163471d487b87e2427a422c87b108a18bc410892f253214b449f484590f618cc4108065108a24ac94c852d12752116319887b111218dc07480e52692260c2a7812d262a0eac46882c3108a51ca468c36f1175222607480e5111a4d242a7931507560dbc444487b904221ec07480e52692153c3198821129a2524a1293490a6223443f587fd09f2179c71d48d1a69214c4308807100de0604096834f0a5625446fb919706a654e44684949904225349a485310c66187c283863f0f3e430c295894927a625424a6c62f104214ac4a6487b8a5621ea4b5c16302c2390a4b3c07300e21854306830a8c070b1430148839cb216347364821910620824afc2c706aa0b8a441c88312be08247938967299625aa9e6c34925f51df62b887b70f721dec3be93ccac274bfc12f94aea5ff178497f4ca98b5232a233dc1e70cf63e52496c6271259468e02291a2a50b11949424f5f82c23d7a96bc0bf25ad396e0eb8e5a888f0d2422340ab81f202aa9cfc5df273d5486335856a84fb03dc13e4e8d8c6219aca9043a5874a3a3291ec1652479511e0359446a31f01a48c745b580d216d2946c0452519461e2c69187066558461fd804300f9583e37486912c1b01ec003822aa69f059c94283f521fe052400a8005269d459e04b9166a6074c0c31e47338e66424ab05c533225958260598282ac0f015c04756058bae42b42db560386623a52b00c8d9257a115aad5d5a52b5504ae3078611025557fe05a845a804b0d2c04f80a101be03849518024abd7537401c81370332) (q (ReplayFast.packedGroup 6 0x11cc0f58245230d5bae74c96e983723a6ab73d5870121574601190f0ab0f05ec75154ef8b1a0e4423983de842307a4135821123ba53a699391c88b2b166c2ca536388063e1a740c351016606d2507ca0f1d020fd484e4a0f87da0fc474749fda9de27f4a7485090a06283a5f1d36319212c4e6098c9306aa3162577caef17c60d6c6124aef86b20d5c5ea4add9eda2b74577835b16253db6ae88aed06aa2c027b4c4dd09c607da7b1c9d92b0e27e271bcf690aae3db24ecc9d913bd30667e78e3702d63d8a5f2cbe518315b968608c1297c32f841ad8c229e2f05ac0b881731e2d46de07e91b6ac3709ac1368eb6ac335864b0d56e389d218629d2c15b27493d56b718f55087e3ab2b71c44308763aaab70c32704a95b7e69f96d71a855b7601183e8adb706ec0a656d980c60f3a450c0f511415b5e02e861d2d455b563ab874f08455b4e0af8322ad470e64b5156d18c360c8c6af56cf870e37a2b66cd472d970e1c69756c98c360c6c6df569980ba5a62b63d1650b6a57c600a83d693b357c44ec4f8d8c2a173c7c64bd386ae0d645e956c58a9e570c078559f86b2567ab61cc05188e0d5464156bf948628b454056bd87ea0fb474156bb80ae0232a33c4b728cd23ee1ab88faa237430488d90bea81350248b555c381c6037c051809f2b855ae632a88e4ad6b027405086530caa0a02b58c34728a15abe2f0929aa1b3178c86c53e1814602849f04733858a1ccab53d1a51bf15a5e1649450ad27028404f82c9221523ee04e80a111f540fe308903ea70b038c07080a301424e12b29c58b07bd58c63a59652aa1b0d1c1a054c5827a252a497c357125e424a918c6510ad927ce6a492311bc527c6295852713e615044f854a1854a175a9e1c48324dd4bee8f0878aa4a30fd41fd9250a51b10ac2ea5251ad4e375a918c3f51bad45fe20584f0a09b079c121822c9b0b186c2e08dbe9b0318948264d4f949a2ee41038ad094b75314a508b40870f13341c348b98c020b521c3d6af025a353c0c086050c36187430488b9070e36040aa8c0309d614c452d83531bee301252dc61d14b6300430d8c030c1619646029689299a2f4497d8ae29b0318740aa8b5a870f0e1c45c86070c0a182c32c861b0c3a195c3048d81175613ac31285310c7a1e7c861917f175a44f41ad931b16d217946c2517f8c3a186c5d583531bee2eb26c0d6af025a353c0c0818911723604304860509d614c430d861d05860b7c18d814319fa0d4c3408d089b0b0cfc7a585d49b030b0cb57812d1a9e060416f861b03120c6c0a186250c7a1e7c38b82e506a633f6328865907112ffe30d85bc91730e1cb57812d1a9e06040a181890cb2194430d861d1b02055418d8d8519fa2e945ff8625058622e41728ded86a60e226c2c61b1b0a37b47ad8d8a9bdb361430d85591bda3d6e20385c09b035abc0968d4f09ca06021c3d6af025a353c0c086510ad6154430d84e5070e17046a796af02be362c6a48dd7007e03f41fb8d7fac6201f21c3d6af025a353c0c08155070e186c0c4831b0ca215ac2b681d50aa201c40af83eb2d265a5c28587390d2235fc6c58d49007e03f403e4d7f8cb219441c486070c0a186c9e182a11eb5353eb57815f1a9e133c6bf8d811b7e373c0bd90e11aee378c7af81bb0d7a1b549404d81ad5e353c26786050c123af4205841122fe36da6bfc6050c3a18246bf8d8b1b0205ec02b925109e1353eb5786050c3618246a78d7f1b1605ec278840b0b81353eb588d4f2d6a5abc2b0923102f636fc6dd84131d7948c6b5a85612d5e057c302860909e213bc91890f31d7a355c6f18d7701ee0434a86811308724a32918c40b0812378a75ec61b0b81353eb57815f2d7a48c46cc8d8f02f635b40898f5f0d761b0c8ad87692d7243cc75e8d4ead730fac209850b0ac23652918d6af02be181430496b907d65aec6df817b1aee3d7c36187690a1615849188de2ad775ae402a821b03de085c8cd96bb2d7d5ae602a821b03de085c32c86572d715afeb57815f07d61044b5f817b1b6e36ec6dc856108ca142c9f896c18e821d8ab5fc6050c1213c2b5ec6050c1235fc6c58d7b02f6085c02a821b03de13c4b5dc6590cae102cb5cd0f304fd5ac632885510ada5ac4b5c8d8b233635eab5cc10d2d5e057cb5c922921e602346c78d4f007605ec07b94db1ad95ac6328856d0aa25abc30d804b2d625ae487985c102be36fc6ab817b01ee536c6bb56b9ad5e057c1f584130a1636fc3b1817b23123d7c6bb56b18c36362c20985c0ad5f5ac4b5756b7840e2b32b5ac61d19f62a941048ba4ad670674a3656b182e205bc096861b2d620c8c6bf56b1abe648e469a56afad5e186c30e84cd14255abe30e96af099a2722b57c61d2d5e1334b3e8996ad5f18742668a10ad5b48746fc56ab8892042c23b84aaad53097c4b253c38ca24a7c15293c2ad4f373c03196989bc3079c6c3c289045536166c38de11b095a962a884ac9bc315642b08de0ad47112c1e756a18802101c6e752ed81f637e421e92ecad3f35242018d3ead3b0404b08569b8c4a4c0ab4cc61d24815a5ea1386510ad615b42a4849c870f182c32c8386a84f18143049426870f51441c35695944a04c45e356938ca25a46252856cad1f18d4187555baab650341f285c0ad1b1784b45c5770bad5a261048900aa3318aca8c5687a17e) (ReplayFast.packedGroup 6 0x3a7c14a806b036e1b4c36891910e9a4d7c3d78eb4a3cf5d440ab8e9f048a055c74f81b701fe479a8b0d16101015c960e9934ca33b5d440ab8e9f00d606dc8c280971d3207340e7919cadc31114255535f819203440ab8e9f036e11d475881d503ae46769038ea49cfb0b8475247af819203440ab8e9f036e11b47559207039a3a642e88ea103d65b82339c1031d350bde0db81d3039e0bdc74b42fd81fe58d20c7c1d3039e3a6c8ce8e9682af063c0ab8df12e325caa0abd75102ae063c74d80fd03a63a9473e80eb00f61a4c38582fd046e589c0f68ea11fbe3a7217ed719031d055e0c780eb01ca037c6a6804100863a7475381ed047208dc31a82fd02ae4be20c7ce7d1d2e063c75a86731be24d7cba887af1d3519ce96186731d654406b898ea48ce75cac16f818f1d6a3a5c06c80eb2e4a3aa4339858b0472008401b910101195c9607597252e97168c11c535f9d2e39f40db80eb1be25d4474d80fd1d5e4d7c87f8691010201ec1fb80411d663aa49ef8e9c831f063cbac52c39d2e47f6ba78e9a831f036401091fd031e45e28fece9b1be23a5c0b391fc94573a8474e827904d628aa17bd3252371063eb958d4d03060bac17b818f25865d7a0c7c18302be3a5cb9582df1d365b6c35d86c909da3aa4b9582f705de0744992818f03ea4de4bac858b0aee3ad433985ac831f074474c8ea5031e3a82b95d72b03a206b2b95c0eb046e036401091792e4a054c2764e7d81b203ac73e8e972eba5d2cb9582370042561eac39178ae5739f4b95575d9cfa3a5c06c80eb02be5d446f8917900425c6411b4e7d9cfa5d746f897512e9539f606c80eb046e008473e815f22f25d446f84e7d81d608dc01b974b1cfa5d7e88a8eb29cfb03ac11e90df1d5203ac11b802101b25d2c04696271d4202640fc823d036e3ad423982931cfa0fac74d84131d5a0414b63575daeba162c74d8eb30b3e168c75a8ea90ce65d3e0b48eae8ce711cc06c90eb1d4e0b7c74d975f1d5a104c3398ea502065d3abafc473072204141f6974f07b23a943a381cf03ae43fc992893f1d615d7606c80eb047208f4010803705be45e4046815f22023acabadc4731d69440674d90eb222a104c7578ea71d523ab4b6d91011cd95d2eba58e9aaeb303acbabd0df047156be0e995aea3fb37c40db81ed1d3a0104b7b97571d4a074c0e78e9b1d2e4c9407e91fcaeaf3a6c0fa8ea11be207b4b7b8e9d008203f403d86930e163f7abaaceaf1d3605a474b81cd03595d4e3b38746aea33abc0b98e9a8f5f0b7cb138ea105260264075823703da3a740fc8021047a17940db80d90f5e0234b9283eb1d5211ccb6381051d5a104c73e47af9be21ebc75984730b463aa2ba5cdf12e965bdaba7c1b7053211cc771c5b51dc60264ba6c0111d420f7c2c59378ae973acc6f880fd01d607b49ef936f1d52162c2cf8eb508e64b7c97e8ea6a33b467474c5749ac4e0264750574785be08daba2c1010d4d5d0e23197418726108ab9fc4650eb246949f846738542043474d81bb21c202347538021072208e42c5867302995cf6376874b1fed5cee0e3806905c2467c3a2918d0dce004c118519f801a003c8cf55d19d6a03bc06d846908e611d47568ea91d620f9c1f28577207a150425753ef84f209ac1238a2e85ff3a5c17f8ea4a2bf457c03f524782be059c8eec15d1d2d461e143826b23ee491c8ee511f837e3a6a86fc59f1d651d2675686e9880e3aca33bc3391f86075c6a686771d56145c271914d0ba6447a33bceaf00d205a43514211852e04348c387491d5211e410893ef0b16437cae88eb2842301bc37286e9232219dc87f814d23720b840028117264a3a9491481cf26823a741088ea0a7df4fbc9148e9c8e93461c14b858d08e61d249b394ef07be3aac753838f088a3c1602b8f048e931d1c3a490ff22b246e4927c0130455461e1f58409081e3aa4753839108e653bc8c387470026493ab9bd73708263acab9bc10d24525cdab9cc0552e6f090474e51158816168c88a83e8ae6b06f4145874cae6702641488744ae63457c117572f8452457c04052f9a4164be2b96c1c72e573a8c17a8e96ad4f5c6c082839500da118c04d96372d4e1d443a281b7037606e474b8e9908c6109c28696fb034558de142828705120a347508e9f2c6e3ad2b94c26b1d415c96b9280212e4e0232b92c0dd2e4a5c9e2058eb2ae4b00dc1f497238b463acab90c5f71d595c7e2098090ae3b040403f571b87e63abab8cc2f51d455c5e23983dcae2b416474e571385de3a8ab88c4052d75158e04c8562ae1f026404d8ea11d5611dc9a0570da3363acab85c241048a3acc74e8df10bee466c75657098b1a11cc8d286e707b2005c1995707820e0a5c12283f521555c16120826b0f115bfe0dd96feae073a5c2728eb0ae033a6c08781bd253e3a92b7fc4e51d2d481e74b934d240d5bf60db81bb03723a5c74c81210a2e4534b7dc34b03695be67a98ea2adef091c74e56f586fa3a92b79c1d32de2057400f8eaf07e60fdc7568df11efa3acab78cea32ddf05ecb76cdf12d070fdc7574f539ea63a6a96ec5f71d693d4e0db81b9037e06f474c8eb11d4a137c2738d4d1ea65a0c74f4f5389ca3d4c7508ea91ed605ec6f88eaf07ee057c26f84e7013e01c46a692dd1d6a0a9494f8379066e4b5430c52ddadda492400492dcaddb))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac35687530e8a469429e85111d62121423d8ea91d5a16341ca83d9091e108a29ec461006a007c2138425072a0e4c21c8ea91d4e0f2c2018eb283871184243848909063aa475887671d5505462d58e9f00d6048474c80972202070c0a8853d0b9a1184243848909061ab47548eb11d561d4c3b3c5110f4917360a88125024635342e685951d6517362fa81508a7f1734b71453d804e00b406680f3031e03c423e8eac82a3048474c85ab1d3e009c01680cd1d6a0544079818f01e23ab423c847b08ee3aa47588eab0a224d9cba9853e82a33ad40908e99038616ac74f806b012e4404a23919d244e1d143b391a502a214f475494ef24923a9c1f596072dd914f60908e99038600d4013802d019a13947588eaf0cc214fc29e850d0a223ab475592bd093213caa23c633024a048c6a685770c314676091812108ea11cc758910d1d5116aeb8c919c8b4b16942d58618a67f3534319861923af1664759519d806608da880d72b050a00cc11b972b233a3ad414c9100a33b5cac14280332ead459e0e58f5305e23a928b0c8d91be2155c233818f1d66100c7539611223e1a2c34a876b0eba14e43d6850d087213ca8a8c0670aae119c0c7874d0eaa1eb448b843909e614340694f559a9a3da475881f91d5e155c75a81f51d420a4c04c8469031e00dc8a883e9224e0fac2058ea71be2019c7aa933f097e07dc2748e97269a07248aa96109eab11a42458eab1eaa245c1c996d4a2a311fc2ee4f998a824532736c24511c11afe397874b1d4e1afc7368ea88d7f0fac2b0818f1f323ac423381bf092e10e435f84f29f333acc96e83eb0ac2063c245848700ea102c2ce92b71be2043c75381732c221a4434a86d70eba245c0519701253e5bd40f14917831e122c7558f5508c6125a351ce9b02d201ac0df82890d451afe28685388cef3a7c0f38ea906661bb4373874b08e60a5c2c6815f00d653bc1ef83dd1d4e004402b86771d620844b8d8eac8cef3a6c0df874501e60232291c39108e60fbc2c583d90e961a5402183a19d360bde07e817300f909e6149824e84474de474f42119d5e3acc870919b021a11ec0ab8ea900de0334753839107de088c75580a301e23a8cb1b8e9b02063a74bae8e970376089c2398eb505460a7c74f8ea104f2090410842278b6a0f5a111c1571d523a9c1f796371d36040c086809b08d63a8cbae8e9703765b1a108c26b145d055e0ab80231d6643c40e9d6371d36040c1cf8eab01360e5c7538ead08b23d542318eaf0ac20fe424b89170eaa5bfc3a64157a5ee055c0dbd7231d3d055e24284e51d2e137497b858b1d3601bc0668d4d036e3ab40ab818f1d66165c2ce87b11d6a0a5c8b3973b03a63a647529739013e0cdc046957d22a1074e97b858b09ca3a5c0dd81d31d4a063c2b191671d4219dc74c4157836e3ab4234815683a70b847cc9656836f13940a381579d6a3e1c75941479d363a5c0dd9737042103360a38df1019a0fac35f8ead01b23abcb5d83f91d4d051e06686bf1d5a0ffc75740cd9d5e055c74f86bf1d5a03342338eb103ae3a940ea8e9705c23a6c0e89325031e15840b4837d2431033635f8ead031e3a6c0668ea503a6073c0eb8e97264a3ac4ba791d71d5d033635f8ead031e051c0668e9b02ae3a7c03581b7052a489c36b82231d2e0754758855b06fa5d540f1422382ae3a7c35f8ead031e0a54b9d40cd8d7e3ab40c781571d3e025c0668e99039a073c74b973b1d49063e0828e9a828f162c17b8ea9028e37c4b938e9b05ee3aa435f8ead02ae3a7c07680d907d22364011839707423aac22c808b01364d540af81531d2e511c75281cf03ae3a642918eb10a22326a0a3c14702ae3a7c14a822704463a94b929161031d051e2c582f71d5203b40a391719d4e4adc7594147aea21afc75681571d3e01ac0db80432c224674345822523121d3404b800d1d32051c0e68e969cfb010c75342f79cfa0bda80ec3ed25290bde35f8ead05ee3a5c74d81d51d62156c75785692eaa0fcc0a98a009cfb1afc756846505ee3a5c0e68e99012e06dc0ab8e9f00d63a6c08281d31d4a0a543a291a501da03ac1f583dd2492162c2fa8eb485ef3abc74d86bf1d5a0fcc23281050ac205a417b87af8d861d743b484970a5e142a35fc6bf1d650bde0b481571d3e5b6c17b8e7c8d7f3a6c0ab8e9f0512040c3d78df10826036435f8f9582be024235fc7af1be2104c0ab8e9f1f2a3ac48f39759012e003474c81cd039e3a5c752901d05c21afa7cacf9503aa3a5a7cac1d11d32075c75281571d3e0b848b886bf8d7e3e528f3c47123ce3aa27cacea502ae3a7c3d78df123363a741208f94aeb31ebc6f8841302ae3a7c03581b7244e43fcbaf97591d2d5d7e06c96e6aebb05ec04857599d36055c74f901d264a073ca238ea4a03b06dc8dc47af8f5e3a940e981cf1d363a5c992901d26bf43fc0a4501d9d661ebc75281d71d625c940e98e97039e4c9474d80fd203a4d7c75491e71d32025c0ab8e9f00d606dcbac9226a3cf11d42368eb523ce3aaabacc1572e570a2474f535f8f5e3a940e78e99012e075c75881d31d2e5c940ab8e9f036e11c43e0501d87d610347538043203a3d628f3c39f1f0d1ebeba891e71d2e3a6c07e81d51d62055c74f81b7048a0df43d781e30ab23aba3d7d1e71d2e3a6c07e81cd1d32025c0ea8eb102ae) (ReplayFast.packedGroup 6 0x64e1a28673024a3a5c1508ea5038e0a6c750809903250d160958e99025200d400f8027005a00cc6a682370472475cabe4301804e00b406680f3031e03c423d8eac82af00cc1a28e9f09860a84ba383451d3e130c15081251d2e07240a58ea902563a640948127220204440198d4d127e1b0c3a58157231a026404d80111d423aac1ef858b047e174c180861882af00cc0ab858b0471130e752814b1d5204440928e97098624fc361874b0d7a0d1474f81c900d24404339918d2e665d32261c3451d3e0b7c092814b0a6204ac74c81290066394411d4345824a3a5c0e49101022219cc74d83451d6a0ccc1ead74f22c90d1633981251d2e07240a58ea922021634b8581b68667026404d8ea10ba23aaa0dbd2f32c420f7a095c125031604ac0a594ca82af052c75481251d2e0444013802d019a03cc0c780f11d5a11ec23b8eb10f3a3aaa0a7c39507bd052e0928e9703860ccc74f9101036e053c2c581571be2049474b814b05c23a941a28eb3029e16842cb814b05be00d400f8027005a00cc0668d4d278e0de21a2c29d1d4219cc122856286675c8c0a74157829e0f941998125006a007c0ab808d01ba440c26184ee836f049474b83451d4a47f40db4345829e052c16f81251d2e00cc1708e9f0b52589cae88236836f06dc6f88461029e009c01680cd068a03c49a082a52ba10d16b93810d02ae3ab42338eb08667049496141b7824a0ccc9a681b68667053c75985a3048a3a7a0dbc0c9019e053c2c581251d2e440408891b921fe583c0db424d9d4a4d04750414f806a053c1f48749024a3a5c0e1824c864f17dc9478eb4849b00d409283271be24d340c78e97022246e412690ff08d21a4475a96111d4e4d8c7594327806a053c33b424d806a053c1f483eb024a3a5c8808111049a46e48b290ff00062272126c1252699053e0928e9722020444230848508fe11e47588eab1d5a072404d818f258645920a5c1251d2e4404088814b08c2121423f84791d623aac75681c90136063c8c6414b803e053c1268ead0296515c6f8414b8ce600d40a783e90b160494880934d029643fcb2281b6849b053c0928e97049a3ac47578333064e37c2199c15702d23a6a193ceaf024a44040a586c121fe4d348ac83ff0d220ccc10c8e9e849b063c01a814f07d2162c26181251d2e44040888d4d0392119c8c68097233e3a6474f81270b49053e092814f21fe1a441268df1064e3a7c3748ead269a0cce33996111d4e449c7594327849a37c40a790ff0d221b048ac83eb22020862126c14f0d861d741f58409080a3a6c7568ea71d5e158435f89168433091473680070451053e0928e97029e070e0dd8e9a8297049474b8111269a052a0a7c1251d2e04440a74193a2020444019918d02a30b7c11d4125a20204446a681210246049474c809702a2070c1998eb5054a0a7c1518ea51d423a7c339832700d6064c75484e51d6214fc755927708da45d20c9c15106663ad41518e9f053e3a840f5801f01b617bc0908e99054a3a941938123068a070c088803314560f540c986cf0df20934134821887ab007c0a880db06663ad41518e9f0bde0a7c75085cd1d4607ac880822b0d5637c403586730386048474c80970a1a14f434686a508d611941ea8eab1d5a39b486d8e7c8a7b05441998eb5054a048414f8e991d4a3a8419382a30a791aae0bd91788bdf0914ac38df08b9b05441998eb505463a7c0908e99054a3a9414f8ea1064e07ac88092c48a7b3a7c0f59101257d0cce1998e9f1d46048c092803305ea4cfc11d4333ae1619cc0e1815101de048474c8097006a14f47588475066637c42e68ea90bde162c33bd72707d117be2e68ea90ce6036c4a28e9d2e4e48a22e6c6730b1a251474e85f72e1a3ab2199c1c300d6048474c809722021d148d286ab22b21734754858d28020cca2e6c1c302423a6404b910102a203bc0928123006a35342d583eb0f623aca2d5d2110d4e162c02191708a7b4674110867302a203bc0928123006a007c6a6853d1be217dc7598ead2336104c7be8e9d0f6219da29ec1c300d6048474c809722021d142728ea92d065c220e1c1212dd5054674d853d1d6a46740908e990372173429e8eb5005a009c06681c301e203cc2d58e9f00d6025c88086ab0ede05442f745cd8d5a3aa40e181211d32025c0919101006a162c1f48eb3221a0fac95b840708163abc7588ea71d5a45446f8415182423a640dc853d1d6a179c2d58e9f220200b401380cd038603c407986ad1d52054475585cd024a048c6a685631d42174cb7146ad8a7a3ad42e6802d004e03340e180f101e616ac74f81211d32025c880858d08e63a6c0dc92f32805054629e8eb508de00b401380cd038603c407981511d4a16ac74f806b02423a6404b8123220204443568ea902b244341bc8eb1064a07148ba92768d5b14f475a85ab1d3e16342e6802d004e03340e180f101e6054475285ab1d3e048474c910108d65ba404b90f52c460b7cb7945cd8b563a7c29e970b1d6914f60e18eb3024a048c6a685950be9070e33981511d4a070c75182f11ea5070e23085ab1d3e01ac0908e99012e440435587450d5a45648d2875303863ad429e847f08ee3aa4756858d0b9a005cb8583328b9b1184b8d83d88a7b048474c8097220211842d58e9f00d61ab43a981c31d563ad423080972202)) (q (ReplayFast.packedGroup 6 0x5cb43534233829e0a8c75a8473053603bc33981471be2162c2cc82330a7a3aac2d38ea700860e441f882ff25d514f620f85dc85ff051c6f882471d3a4bf475385231d5d053e0398673028e37c403380cd0a7a3ab48ca8eab01360bfc754814f08d60e5412381291d3a3a8c75a936f23ca416417a828d0b163a9474b81c70cf90bfe29e8ead00e6033423c80f100623acc2d184072579053e29e8ead00e6051c6f880cd029e3ac423d80f102523ad417f83eb04463a749f0936e85ff051c6f896831025053e0a38df12d0611ac04d853d1d5a19cc0a38df11d6604a475a828d029e19e4353858b00824dbc74e414f828e37c409280cd05fe072c0e48ea51d2e053c0ae868b02be02022aec5b51d4514f6759853d0b3e4b7229ec53d1d5203342fb82390aba4eea29ec5a30a7a168c0668487277516d68b381c91d2d169e20696e08b4b051cb7645a187ea5c721efd2471d35084eb56807e8423090c0f380412e3a084c370869283ef01048af41d382be05720c7c1f70471051e0a38eb282a30a343a24147828e3ab42d28e9704223ad40a88ea9081616747c388d9006e074c7558ca91d623a7c3518eae82a358dc0a38ead031e3a6c2d28e971d5e11940dd816907e6054400896c68423051cb90415182d20fcc2d0414782a204a475a85a5082604347ca808d004644540a34151ac6e19cc0948eb50826169474b8e9b021a3e541088eb108ea06ec75490f10042015c2da8ea729de0e4474f83df0b16054477145a58b4a3ab4209810d2dcd169674d85a5037e3ac42728ea92d4e5bf475545a5824a03346a685a51d523a8c205817b2eba057404780dd09c20bb401187b08b4b1694753805708223a8c0bd808e8b4b0e441f68e9b08ca063c75785611d463a6c092817b237a3a941eb837d0e8e1b5c0f045a18376089a2cbc46507da497a29fcea91d3e0a24036818f08c217dc75a848309123aac758809b072a5c6c29f455d9d6a120c75584891d625c6c1ca809b00da063c23081f51d420a1c29fd11f22ed0bfe0e481cb05fd14f67aa974a89870ff475743d581b64dbc74e86930e161a2c37883d51d4a14f474b82f5098514f634586f107aa3a9406d936f1d3a1a4c3859189038e3974261d0bd1d423f7c74d43d581b64dbc74e80f3019a0bbc11f90bd03ca461c75043a180820e8210cc245051219cc09280cd0d1e1b9c040821902be4d3416f815c868b0e5c75985f726c63ad2199ce97038e481a0a5c4731d5e0a3433983f702963a8404c83331d3e5c2c85543339d5e0fdc8f290411d4a0bd474b934d038e5b1a0a5c28d0ce6052c9bc970b1d3d08be1fb83fd1d523a9c23c92b6828f051c74f422380820a3433990ab00fe3a7c34580730de20334146914321563a847078e9e82970fdc855822282530f547578eb30b3a3aa42c5814b021a37c423e83451d3e09141448e9b0ce605cc19980812c1e408434586d7019e04a48bd853d1d6208bc1bd837d05be44ec75243d5829611f48ef434581b6167c2fa414b88fa3acc06683d51d5e3acc7518345098637c4144806b1d3619cc23e80cd02e60ccc04086910dae052c2068ea70086157429f8ea51ae603c42cb809f03723a622cbc47d019a03c4b87812b230914fe0b9853e8abb19cc1528ea50a7f06f41be853d8aba078a0a5c67308fa0334257881329ea154407882a51d4a06f40a544c3a1e2104c04880232eba057c7c3821109d90d1623e80cd068a3a7c12297371be10f5674f83458546167c9dd433387fa0fdc7538ea90b3a4ada0c9c39726c5053e37882a1029e3a840c98ea927be450c74e414f88de053c9bc43018bc20a0a0a7c7410b16168c0a78ea883270a841ca87410de211bc8a18e9d2ca64dba0abd14d1d31052e1be81e2825311c4754840723cd034674d8df102520344095c125005e007401880a31d563acc2358ea90b3a101c9f2412980e6052c74f40d19d3637c409481670192033c230814b1d3e04ac752837d01a20b7c0ab85512432078c75785f5000a1b542d4859f0d1e3aa47ae82f682af0b7c74d837d1be204a40678461019a35342a781571d3247d4360838b24763a842e793b105d63a8a068cea506fa37c409481670192034482c8eb31d3a167c8fb90bd2e51055e6a6819282573a6c6f8814b1d3e04a46a681570256064e7a58eab08d63aa42d48f69047104ae0668129264a3a6409583252e260de20abc14308c2033424d928f0b52169c754846b1d563ff4278414b8f2a395c16f8ea52be644ea095c0cf1fba1434712814882530a8c1528e9f1cae3a92092c0cd005a009c01a81251d2e052c754812b1d3204a4230847308e211ac2328eb51d623aac7568517086e3d2c74d849b093e3abc15182a502d23a7c75282111cae37c2094ce9b032604a475a833302ae3ac418081251d2e440408881bb07a904a60a58ea902523a7c2c681571d62064c18081251d2e4404b8581c3036d064e0948e9f02963aa40928e972202064c33983451d6a1634b9d8ea5053a3a84b8585f70dc63ab4376874b26ce53bc75590db1d4d0d160948e9f024a3a5c8808111054a0a7c7528ea1038e0b8490f419382523a7c0ab8eb102563a640928e972202044428b8eab013619cc0c98eb5054a3a940e39204832704ac74c81571d62145c755850d02523a7c0a58ea90b1a4daa094c19302563a640948127267d) (q (ReplayFast.packedGroup 6 0x4ac00b8e971d4a071c0a38df100ce001c079800f024a03341ef91848297051c6f88043029d003e0958ea5002e3a5c00380db0132000c0078ea102963a740f78157029e1a2c8bd818d20b23a7a0c6c2e10451055e00380db028e37c412282371d3d053e00380f3028e37c409280cd07be01ea0a5c12b002e3a5c75281471be2091c0a58e9f05c220220a5d74902573a94095800d05be005c74b81471be23a6c1be91d88257005c74b81c7000e03cc0a38df100ce1d3436880171d2e071c0a38df11d360df48db40179d5e04ac74f8289028e37c4122800701e6052c1ff8ead1d66005c74d822f0dae05cc2c5960e8297051c6f8812b1d3e086436a8017802e3aa42728eb11d5e051c6f8800701e63a6c0b981bf0ab2078c751837b06fa3a94178954c802f04ac74f8289028e37c4122814b0d161d048bd85a5029e0a6c115801707b5053e0a3810f000d052e0a38df102563a7c122800701e60494066814b02ba057cb7880808297051c6f8812b1d3e091400380f301ae03540928d4d0c6e052c75884df1d5e0fdc1d0807f01023a74021846121ee4be4753414b8512051c6f8824508e2447c00380f3028e37c403381b705363ab41fa814a82570494066812b2e3205720a5d27300061682095c00701b635340aa812b1d52138427493d6825705540af800701e6036c0a38df102561a2cb1a9714825705540af800701e6036c0a38df10e823a8cb7790591d3a091cb1a83d50b160f7423990df1d69001e339814f1d52055c00384850aba3ac2003c0071d5a053c7548075028e37c40a58e9f048a19cc066818d1d4a4d04750812b0b161b8c8bd868b1d5e5d4493a412b831a3a940ab80071d5a04ac74b81c9064e3ac2095c0071d5a04ac0a78ea902963a7c33981471be213947578eb12ea20ffc2ab916104323aac3ac8497068a4d520c6c157029e109c754415782ae3a8405080071d5a053c7548075019a0634078829f25b906360a78ea9000e3ab424392dc82af001c756812b029e3aa40a58e9f0512051c6f882450ce6019c04c85630e8a162c34781291d4e0e5c0ab93e325b9055e0a38df102963a7c1f582188253010c1fd971c800f04a40a78ea908f201d40a38df102963a7c1228673019a001c26193411d42055c2c590e31d4e010c0c687510d1e1b9c03d83f122ad0636199814f1d5211e40ab858b07d20e3c1538eab0256486c2114157854e3aac0a78ea908f2033403a8333000e130c9a08ea102963a7c0f5812b0512051c6f88245024a1b8c37291910e9e095419284ab08721094286818d02ad001e1538eab0136053c7548479025601d40a58e9f0512051c6f882450ce603340e98563000e09320e9c14b1d3e0a2433982a71d56026c0a38df10256053c7548479048a16ac759858b045e3aba003c12b02963a7c14481471be209143398067024a033487e90f5000e0b7c170918503a63a5a261cea5084f071c0e597028667053c3748ea8854f053c7548427029e3aa42c583e5029603340a78ea900ea465475a8333054e3a941cf80a308f204ac74f82890ce604946a691032e763a5c2709371007200ec75983331d4a053c754812b0ce6052c74f82892e763a5c2728eb10cc2072c270839f08f2051c6f8824500ce35343d8846110664612230c125019a057c0ae82ed1d450cce0a78ea908f201d40a38df102963a7c12280cd26823a84759840711b2162c2d386e31d4e45ec021868b098639b2095c14f1d520ccc756812b08c23ad42378eab084f1ba446c43338a463ac40a58e9f051219cc0a38df1048a109c1998ea5029e3aa403a846908c63ad475580a3253d1186066814f1d5201d40958eb508de3aac8ca846102963a7c1448673028e37c4122842706663a949a095d08257148c758814b1d3e0a2433981471be2091421383331d4a053c754807502564a7a291c14b1d3e0a2433981471be2091421383331d4a053c7548075019a119c23a846d1d5a3ad475582a52329109e0a78ea909ca3ac4233847504463ab21f8c2df024a03340af814523b90e8e23b85a685371634111414f828e37c4b41814f1d5a052c74f8289028e37c412286732156088e0948eb4829f0f4c0a58e9f0512051c6f882450ce60334b83853f07ea119475a86750b16053c75080a1053e03c40388e9705361efc111429b838e0e8c752414f82963a7c0a38df1048a0a24232867307ea19d42c597071d6a0f4c29f81eb029e3a94152829b07463a5c959809f01463a64755839504321bd43a88255031a109a1d1c1c9251e3ac214dc14b1d3e026423281471be20fd414482450ce6088e0339272829f052c74f81eb013211940a38df107ea0a24122867300ce49cc23281471be20fd40a58e9f051209140a782290dda45ec3458e6d00124b020a7c1c71d2e19cc16f96f88297053c1518eb52e42053c14d8ea105463ad433981471be2088c1f582331d3a3acc7518407081a3aa47578ea70a46052a119c041048e01fc34586f12285088e759814f05360a8c1118ea90b464af446c83a30bb9088e0a782a31d6a08cc07781471be20fc417f8e9d0b4a088a1f8c1471be2091c74e82ff83da4bf2119c1471be23a9c1f88233029e0a6c75082ff20824fbc74e42ff828e37c475383f1008608cc0a782a31d6a11cc14d8ea101320a84752828505fe091c74e814b1d450bfe33981471be2) (ReplayFast.packedGroup 6 0x75c3a4802b237e06741bc8637282100ae9479427043a19bc1a7838d054a075c3a4821d0cde43541a781b504a617842e3826f0b36162c2a8807500e200ac00d80290236027c1a985e50a6215b424583752bd25054192814d091a44444c2448da18e218c44b968112ed0dd60eb82a50a2a06742ca82e906f109be06b834f091220ac793866b251e45142ef84ab0ad9094e94782a5091201d403986332c99087615281d70e9244ec1ba834b033206d431b8253003601c403a941502820a940eb837506961d240ce8fdd036a12241299427251e162c89d863700e201d4a0a8551025a0ce419282df06a6179474684f109660534874827f253a1d4422f83ab043a25c442e8e4d11210876863895110c6225c4bb84cb09a10536039807100de00ac00d80290bca177c2e285e1079e08740a6826f0d7e12343e09439277a431c431448d81ee03d471a426fa3561ae20a6c26f23560534709828f03d64b120a6ced1029a3ae2137c6bf235609ba129d28f0df244ec0eb82a506ea18dc16487670cae4b5430c84dd054a075c3a4809f22760dd40ce819906720d2c0da8fdd0df21d9c16486572a5a1e742ef961d0ca603cc2a8832509be12dc2b68e3b094a56043d280390076017c246859f05de08e43df83311cd237f41298e48891b162c16f848c84df09bc36646b99da6053475d448d8d721b3413787c10f8606ec2468e67203605a495847c3890a1a8c7e3448d8376091c24647c1a00a391c8038fb7200605cc4ad426f84a609bc136921684df39147fa8ff91ff63ed40b3895a84a709bc0f480a723a6094a366c6cd014e1a6c34b86e70de21f0490b8f7104a51f067b98e1f209a3dda35cc6b9029a3ae475b97051d751ae624286a31da905360dd87c10d7205323e0c16702d238123dfc9ff0a5227ea3d2c23526864fd23cec6570ca604ec74680391f1e55f42b6823509ba12942e095ee8ecf1be415281d70e920dd40ce8fdd227612241a581b506720664164809f0aee49542ed87510936117c0308f21046a07fc3b3934302fa043a3c8c465269d1dbe0dd81de8ecf45040a047518c6e56fc9e784372cd6514a3a4c1b10e32510237cc1d7054a122494f9341013e1c6495146f582de4a02374c16f24d91b8e0b68f748dc30b14aac46cf8b3e587a355c46f2e811a8e35186ab15391b36052961b04e23dca360c0a504da400235fc03d008e012472546ad83761232355d3750d460ebc54746a39fb64dd233ec66f276d032628587630eca1d0436a83d7019e03240ef467988e215641eb96c10a1519d62798675082d19de1aa835b18d519d623b84368ce711b42ac85388bdf0ff44a691bb05ed17360b7928122ba49b22dac1150d6116ae0d88059035d169e78790af214647e474a45a5823e50a22ccc5470ad2161623c84ec8ac71784a2e455d8bb60a0424193dc8a7f1514ada453d8bbe5122291c03704ce0a7c76c43d584120f5416e44c38afe070a242c485048e090471944859c6209147da446180aa023a213c77b22724e9c2c14425a8da25941b1812126f20c3a211c3b50b010fc61e284d887bf0d440d743d5a0a216121d0c4c107ce13c21a2c34b06790cce2978cda864f127c22f42e18bee42ca153c1d122990a6e50783fb1d1109562f184aa849b15c43c842399c36306211bc2bd27ed08beb2e91c3049e1b340c8422b822e499a114c5e104be176a111c2f307060dda10cd39f077a074e01c857f04ca070e21792a8836f02ec1e2845c831b178cac841578c3e56ea0a8c10302a1053e4ec8f6306b20d6c4f0414b869e0e220a3c105256904ae2fa84830bb5049604e834b017657b2068c42b019b177c972400f88964dda003c147001e001c087828d0445005e0c08318801f003c0a38df1048a049474f400f801e051c003810f01a23aac74d812b1d52005c74b8df1019a3a7c0a5868b231245ec37488d90b16493c0a440d1802e3a5c0a3846f08da03420a5ce9b019a3a7c00b8e97028e37c40b38007021e055c007812b1d5203cc03d814b000a3a9c871858b26be5912066c157000e036cb8a80171d2e051c6f8816702ae001c07980db019a58d434586930de21c2c0c68ea11fbe053c752418d82ae003c0958ea92e4642f2092c00f028e37c409296f682af003c16f81571d3e005c74b81471be21e5474d415785be033c00b8e97000e03cc0a38df1024a3a7474d816727f258d2095c0171d2e051c232847308e23ab4068ceb501a23ac2092c1ed000e036c11c8eb327be167cbad8ea8801f003c0928e9f02565c4c0a38df10f265bda095c0171d2e051c6f8812b02ce3a6a095c0171d2e070c095414f83d2461a095c00f024a3a7c09580171d2e001c07981471be2019c8c280050082463c74e82df029d04ae0038099012e3a8474c81f51d0225ba092c017028e37c49a680171d2e051c6f8812b06f6049434886d71d3606ec8db4125824a001c07981471be201ec0c6800302ad04ae092800f002e3a5c09581c302ad063600b81c31d2d055e00b8e97028e1f046f8412b802e3a5c00380f3028e37c404c809701963a8474c87c322c504960a382451be1003e09581471be2003c123824502ae3a740f68e9e801f001c07981471be2019c00b8e971d4a071c00787450dce1af40928e9f05c2063400993ca824b04ac0a38df1024a010474e814f83da001c06d8236824b)))) (q (q (ReplayFast.packedGroup 6 0x4d24298807500e21ea4264806f030e01d40398027003605043fe8f451e6e27643fa858d26352436038806f04710396039807101ca283c4b394912ae9039607288a38c7e0194ab8464b8c5a192a072c63f12260394451880681cb18fc3cb85b901ce03941bb80e90bea0fac1ac890c92270ae4418490d80ea01cc037906b20c239ac81382b9055e0af4855490980ea01cc316928a920715c4a7c463f8c7e244a406c53d0c264c7a31fc80d00ea01c49a487a90a625044880863e91d3091c730480d91d201d403893490f5214c4880890d0cd648dc406890912a2240a880c9d927f624224ecc07500e62764a0650f58c2e4134878c2650685429e030950090f7097c99083410c2a0b240eb920325fd0cee30c833b2c791e1e3c38e9110f6429a0c2c06f00e20612745c5d50bb60a7cb1e47878f0e5af474550e58c3a04742698dfca1bf13e4566478b887a1e2a6a7c1b50cb6117a52dca5b1a9d43160aa8182a1673fbc2b090b2a14b05f485250c1ad9e359a852c659036940f625f903ca133260c1e642278a5e328a008d6c70022089a763c09501363b1a289c513090256fa84bc63709e21ea430b9084a0ef0e4483b5085aa0e56aa83bc06d08e6469a83ac619209b131c2628038a083178c1934a83947a0adc541503f80aa48aa7f0cff11fc216347e250219d4e1cfa80fc22909064bfa80ec05b0435406e0f5828f049d401e4c095f51ea940162f0857f04ba175a801c16b23f5400603f8e47007e001a7fcc34904be48fa7fac0a120ed3f7e1fa90209fbb036407684ae9fb70d1c19e4fd5a1824314a074fc789fa13e458d4f959f2a3f942ab94ec9f6f59245394fb5946e14ac5194f958ab253b27c2d48114a63df6103820915b13dde09b81ac9eeb16ec8404f73a10a4abc81a4f718afa10d42ee4f69946e14b45184f6386e253744474f5d81c610cc28f8521253e184c2ee4f55807e03f40b6807a9ea7026414387449e5f194c2b64ef3813202547794e579cae484c6fc438da41a4ba2179c66f071a0bcc0a54ee389161be276ac2090dc1033621780cc9da3092c1964ebb8c4a46b275cd59f18653adead280390afe495275ad67d14f53ace24184369d63151c2b54eaf8a924e92756cf1702de381e0b48e069d570dfc8e883729d5316f472a4ea78be64b92752c4f32b7e13c2465c0f511953a8e086971e9d4312dc87284d49d3f149c4e44b6196c22dc274ec4bf09dd3a6e2968ab89d332aac2958ab89d2f0d541954e898bce5392743cf2f12d63dba740d0650bee41aa73fc1311e8d0a4614a82912049187e30f9416962708048e74aef95de2c4a73ec35b225937c60dc8df0884b0b3421246e383721b8a2f7c0430bdd39ee0dd91f49cd31874a334775848e1dd2733c0992ce939761a796089caf11aca1f4e5188765d0a725c465203915ee2bd963e9c9303d4b16476182ee1d82723c03d2ca915e631985788fef11dc3fb401d80620072722c0952c55390625b9660834707340d14e3b822648f271ac34b2bd938ce89e958c9c4b1954aef4e1f82e64422012c1651c81007600e80249c370b2ca6040b181624d72243c5d50bb6121c83a4e0f868e5382702c40124fd37f602f91309be303dc0ef4d738ada194c22b4d4d80ba0e6422583ca99b711dcb704ca98672036406d8f2d1de2046c7404c6b839e4d02507c60f203d0a6e14d8a0f07ee0fcc1f78e7e85370a6c63583fd07f23a1a635d09707fe39ea14dc29b2131159e3358566983304fc09c8f8e95ff104c208944494570a8411e49ff8b8e4522468c62b11a127ee2f386f893b3179498d495b878613624a8c6270efb179c3be93d2927f19bc48bc34f071922762f1968490c704b4a92485d8bce431a404c3e50c6612dc27547c38bc64c123e0c5712a311efe0c5948685370a6c85247a5a92e49923cecfd51f0a059c739479988fa12ba3c6c6e50d321baa3b3c63309e11d460df81bd0f651d26a7b843301e215362a695b48e7f176c2ea829f0be91be63c685f88d9b179c12646bf813245ca35cc4f1023255520ffc26503fd19a6a3c893c86130824a3c9046831f0c2418582a1031d19267de8f7902ce39622e3c4b71306135403083cb006a0e741cb84eb09e207540bc815d1d0a49522d3c36305924c8a2cdc52d164514562a8948a89a30d6c57f44cb858e1e62258c4bf263d12365998b37146659f4566437580920edc39f80a885d308343bd91391172160a137c56f0bf64e0c2eb42538386184c45f421d8a0e44ca0a6d67d14cd00ae0a686510c3a195c01582a503ae1d2410e834f036a046c04f848904a609bc7a5929d08ba4714ac08311071909be24d923084a7094c947814d0c0a1944304821d069e06d41f2838d23de13c2129c14d0ca2195c01586f9043a0d3c0da82a503ae1d2424482531e96129c94e91c5071a043c18893ae84a71814328861d0cae182408d81d7054a12242a0914d06724a749e7843728a613c40bc838c829b00ac37c82a503ae1d2410e83530bca14c40a68379033a0cdc7ee866f251e19f42ef92d528ce15b42459493096219a20a6c2a503ae1d2410e834f036a046c1b18f2d00561be404f85410c6e0534324928f25aa4ec417d82f9207e0ba42bc83e52b8a04ec0308053027e4e7c11c89fd094e169a0a6c637054a075c3a4821d06c63f0c947859d0b2a0bec278402b854a) (ReplayFast.packedGroup 6 0x330c6328bed0fea2e3260ccb9128fa2e3a547cb850a522e220d6d5e5260204f426d856d0ad601742288fc30359283e2e08de893b3080449e4017802e43d24c2c01721c925ee00b8ff492ef005c84b4971802e41d24b6c0172099259e00b908492a3005c75b492b802e37f2490c0171c1d247600b8f5c9227005c7b14487802e121a486c01718311d2600b87489213005c63545a5802e1692462c0171f1d230600b953a824b005c09248bb802e465245cc01725f122de00b94049167005cabe48af802e5b12451c0172b29225e00b94ea9123005c71a488d802e57aa43dc0171e41219e00b95c490ab005c950484b802e563a24dc0170935211600b95a49063005c9e04499802e1262416c01729b920a600b94ce904b005ca304821802e3e4240dc0172681201e00b920e9007005c94f40f1802e03c224ec017093900e600b8038897b005c25e47fd80524bfa3fcc24b27351fd61aa8625058a46b43da812d03160adc1ef8b1c8fe702d4afd414d829a2d923f5c5772c091f9e1a795b28fbb092c2eb47d38a4e2a2a3e6c5e3017e0a023e4c2b9151d1e0e2938cb08efb30ac2938c2c8e5b1cb464d852719311cb6294852f194d1a161a4887a80df0ef41e2806e883b097ca5782288433005c1a5819d11de10d4a7041d3802e08641e2939e82af12e40ab418586962114aa74157802e0d2c0ce954f086a16aca7040d781ae0ce445f40e989121cb206bc5df085e070c2ec8577251d01d66569541198501c600b904d2a7200e2037c017079622fc0d081d280cb1864014c0172465009e15b8a2e803706647bb401782ae005c014807500e244dc42d862f06264d2427880650a6212cc00d841d1006201c4148831104a4f4c2b887830f71006e0ab802926921504032941901ae1a140c280e90036005c01490d3004e50640a08157226e0c4c9ff807100de4514a09888d12da04c41048e0b1e3205ac79a4685830a00a40ab93490a62005c89b83130b16089446286270efa50820c2c0e90036005c01490d3004e50640a0807100de06147068e2a81d300a40ab93490a62005c89b831321a61f9c3ee87cd0ffa451431487f50efa1fca014c685005220c407487ea8ebf14c49d94685805220b2242c1310ebd0c2e29885fc81af035c48e42f3848234e216dc31f070905160a281cb11610856112868480e717842eb402982ae005c16d830b062201cc01482b30fa500a616d801706160c4403982f3025a00a400d82150f910bce014801b042a005c013834f05e6505c0a0881b10aa2082039c2db002e0c2c188807500e601c403793ff0bc2441c30586050c0e25ec1878353090a39542de884b0ff243243fe484b80e601c4037884b1ade0914698484b82ce058469747c980e601bc242807111e238541208e0c86170b6c00b866f06161f2441bc34d260d1f26039806f003600a410a8cfe861701cc038860b0c0a0c2a16dc7c900e201bc16d895104721f7216dc7c91176230418f8867277e082416d482180e601bc79882451c15206e15988368f931f2429885fd002d1f2600b866f069e1f243d087b72cb6005c4c28ded22591f2616f87c9063e4efc09691391036224416182d9041225c240dd3bf025a005c1a7866f103637b46fb481ba272225c16182d9041225da3e4c9510f9224349a487fd0a624fec07487f48f93254448687f8830b01cc7068f3a81af149c4904017a7fe1f2406b806f002e06147294017802e091406b40178f923c6c00b47c9802e01c4037802910364bbc75687c89037005c06b807300e201bc31fc48502e605a447882411c3903969ea860f09ad005e07285e1002e035c40d863e81cb005c06b863f01ca206e15887d281cb039400b87e70c3601d403883512692506431784f11e4e19ac87490cd2ac920560c58e9690230d2c45b47ffa2f61a2c73647a988ca0f5a2d8c50d086d039e286819081af035c073441d8b722042074c07500e24d243d4853113b1039600b832301c9039e20e801701ca2424073807500e616c40748df52c991076414841d01ae039c2c580e90bea01d40398fe0883b035c31f807500de53d4418841d0c4e179c1be8ee281af205406b882c8f9301c40378f171c32059470440d781ca186c32287c90ffe4364a7a80e50c8a178407480d72c5212b4b429564903309ac85f481581ca18e400b8322835b06bc9b681ac830b01cc03782470482398200bc63f057206140728017062a20b43f5c82900ea01c4276853127f620c20c2c63f057206123e3c77b227222e4823418581ca005c18a882d030a18d403a8073106215dc8644185802e01cc03883532d1e185c0c2401791464ffc00b461f85863aea00bc0170fd61f1ca1d861e8f8f1f1c42547eb8846187e00b863f0572206440a95db0a52206a211c351115d005e30f80e50c7e01c403788210fd6186c2dc8645002e04b415b82b9100620a43ff8825224243642b88713102a1dcc21148af817e178c1414821899201d4037841d02ae127ca6447eb8636039230fc61f00e201bc0c0813d115e4d242a085271165187e410861f2845061603a80712bed0396072890d030a25443fc87eb2576513c1d5892b0fe9061648680e50c7e244c0968184860b06fc0ef418580e601c40c287f9269214c43fe8df706a60d6418287dc92a301c4037818692270394486807100de244c0c387f89227)) (q (ReplayFast.packedGroup 6 0x2c761b5836d01e12c6e1a88280921b184c48684d695e309ec80e827e924f149c2958c48924714bc55048cd8a0213f44e248c19c820f2c95d472d89721cb2454c1d701e1229e24e856c8f6b05644bb47a58772115a28dc5430866146a3afc13900711cb630e87a4857b14b42958cce846f0f94b37422f8692584a101c4c11181061611782bd046e080c06681850e5a53342658c2d1c1e31aa396c4cb163614b42928b151c1e2c620c2c7b50e5a10bc854875f03091cb63968c9c8f6b1fd4a6687b48feb2e1c2938b888f6b2c5c2938b188e5b552439644cb9e420d7e1a984b2857b0334101822f046e3c641bd87a70d06132c3da82bd0b761fd4253835f19391fd612f87cd04021c3c60c47b591d60d1c2f0825f0cfa559c3058607067a407c42a435f9e32178412f95672252024418f8e7120aa41fc04c835f19761244650435f82021e7c86187a70efe1e843bd93d30bce15c449e941b25d2119ca8c804f06be0d74353477d863e420215ed6af0579132e19288a711521df4863931b0bf20a2c08392e2857b178412f88892ace0af211bcbed045e03341018f190f4244e45c682372a262c7211bcf191252178412f9567046e330444482bd8be217cc42a80f1032a543211bc79f21861e9c34193d319e214c424590a12632132c658422f8f6a3312101c8cd045e1fd40668af10406318c5b994cd1606097c294870f18be08043e6420386e61e7c861916b281e11d42f283590e2e38044938d81057a3174a79967d0406248c0e48236924f249c15b8ac895e306741a5837315e22dcca668b0316ae0d4c12f834096af0dcc3cf90c3218e4ba42f2888918cd2bc63cf90c3033a00741a5916b0a62005e98e85ab002d0af61b9879f21860d64b0587170f4244e4387912118ba3aac10782bd0a4e2b7e0b094da924f22245c748cd845e1fd40668c6506b22e3416188cd1956249c658906f097214c43d98681281205a49808a02924f1fd41178c65171a0d644938e2b06e6431c6fb8eab0f3e17ac2f38537293a1c5ca7948cd8a56149c65c9549196108be3fa80cd198a3c643d09139119a2e4cb409121164204b44a58ca50a5208ba466cf190f4244e46578b932d0244842978527164204b46529221196d1fd65f68bf3019a23343fa906f0a622d5c98d94cd0efa2b7a3facbeb16ae1c3ca66852904021fd456f48cd97da2fcc5f488cd15be53345ab48cd96ae1c3c29782010feb108c5f3477d8bca179c4448bee8eef150474e463ba39a495a242c31f127d0cae21a85d483e30d44964414d8a021212066c0cd029a330c5f88cc903e22e44618863b196a0a3c3868eb6851f0d6c861871f225a14c4147832a8c7730c41ad86290a4a32f44c192bb025a17f41d587770a62550a0f8c0cd225205341b88c3117e233241ad831d20d216ec06684b70c6605345c88cc3126218744c18e41257604b409c8ded10420eac72682d303e2326458f428f83163e4a117d329196d0536066828f029a18ec3be87b506b60b1c3128f191f5637dc3d0879f0bda14c439087172cba470c17282e30316071408b81eb045d1ed65c9967d15291df66598bf28c770d3c6628bed171a0d6c3da8863232d143e09681ae8653149465c414d829a30ba147c0cd0cee1fd478c87a10f3e1c8438b863b0efa1894163832b06520b94171818b051e070408b81eb119a37dc298822f9f2637dc195850f1712533411748cd8c4a2e4c8d69681025a0f7c590477d9e321e843908bf316ae53348cb91c915be04b40c583de8c773c643cf8717218619dc4668bcd16ca30cc60d90c70e1e53cc6fb92e92d3617aca7f44cb8a6632e2259c66f029503362598c3117e233241ad8629195a132c65a80cd0e4e1df2265c527195912ce57884b3195e32ac5f48b8706b60dcc3da870f299a465c7d58df70f4207142878203022a17b4390822e89672bc46158eb90c7630a416384b30c4214bc26691ad25a24cac5c244b386b61884899852f0f661e843cf85310e421c5c8e1965d0316092c28e84b3099615c47939689286e1e24a794f2784a62e1231dcaf118523ae416386210c76149c26691ad17113ae66158af1185232ce5ab968914b130ae5788c2917da2e341ad91970f6a1fd4096818b069e06ba614ccc517e62e4c31282c7235a5a04096852f1642252c6524af1985e30ac5e68b65186618a416194cd235a2bc4297812d129630a2653c5410bf903363dd866525d214bc2f28cc7019a328a3bed1c3031614aca438cbc8c773ae43be863b06b63c9c657463b8c4a18ec3d08721065632cc6578ca712af143c4ab4cb3858e189431d87a10e420ca41258f271f56179439685272c2a32cc2bb93369e4f149c65b4f21861637da78dc1af0346060a78cc63d06e618945f94eb997d2149c5f54bd98be217cc07846779d7219dc5ec46ad80821ab233bceb90cee306a75cceb906aa567c5f94e779f1239dc0b38fd69dc709fc87b901c9d77187486a4eb7a86a2a4a756c5df2cd1398625b88c09c6b12f426b4e31891659fa715ccc3171a36045f648f191e238ac7dc816b1ec138ae4788e309937326c5224e1da95223ba707c42f11dd38368908e0b825a252a6fec52d193d37d610686e09bdb187426b84d5027e560c1e54c9b841a28ba64cd3710f992c6e5c59681163531aea738b8a985b2e2c2968b848f9b0d443e647f5985e) (q (ReplayFast.packedGroup 6 0x491e89494e3139948f65528527155948ee15b9678964b149459252339cba0d443a4825904f5166e2cd852f0a562c9a915c63920d548a63389684a44340341238e6ea43f4bec4655219a012090481351f5840a3602657c0b301722f641954a15a3ea19da503ca15195e14045034b119a0e340c55590451671157612e855c95072c445414fa38bc2427a22cd2391d461162727ce4f1f45483690693aea42f104422f5157a2ae46a68d4901aa42715dcaad4b1185722c42598c42b01e1166e2cd8b30a41f483ca944afb95b62bf43e08afa96230acc58852118c261752907c5250a5a2a62906d69122f133d624d845a875f12848cf4075875e01d25f1cbe31a51168602085a0991b15bc9884c538052323401c432b9ff60284014832b00710cce67a852706653106244873e84a7092c12948b1858e0d544584be18a5e31025e9cc5317a62f8266bc57719ad481e08b90e49ecb10bcaff8748885310a4217873e9c7314c42f2880c9c4738e40b981691c4538e671c816b1ec9073e19e8377067a073c1a151198bbe036405a911908b610bc7784e179ed606ba46cc8d924c2175214bcbd90ba9059e0b382971c2d423e05c81b4a11b10342b645c38afe170a743ce870ad54226844835b06b23072844cbcf06ae2f6a843d08f211a42241f99086a11b0fbc1fc908c8b8700a42e180a11ff53e0e8408fd302d23e0a902c54100e10ee61dc85df085a127c22b51fd833a131421a8520a3f703bca2f51f98afa323629191de98a7314c6468355181d47de06d80dd0be9170e01485cf0b86038487c496b84c6477a1d7c96b075e34028facbe509fa47a6b6191a7aafe0d5c1ac8bd0a177177c95491a70ba90ebe1d783b319d125ae1d883b319a50fa685d896a83fb0fa49f188d901de07f28f3cf6b24b60cfa8f2c59f0bad27ee0b98fd28c4f189c4fd50f98afa3fec87c85f4a3bf10b495451ddabfa06c28ecc43325b5475e60b863ca3a7177c8d54f239e463a0a8e6c5c12399474695d83971181427e94d909ea39f177c4558028a39b27f484051b79ed606c28cec4511fba575a791d19d07993a1e23d84aa82cf3a1c0b681671e450cc61989602a13f15dc101d3b9040600e274ad3db0e7d3a462bb8e689d073a5474183fd07f23a42741ce8307fe427a27fd55d166e13fc4dd478788ae23643c350af830a2a4a851c18327cd3a5685190af07f63a524b5cca3092232f214bc96b1c59090e121829687eb0fd472c464b8cda192a8d8d03102d63de21fad02b07ea40ba8d5c12b0bad469e14f82669ff7175c2ec80a30051394e7f58e9502ce3e6a474c8e90482091472948e991d23fea8cfc061079945a607b9168a33b0e5c10f469f81fe0a2415f87090d1e1b9cb06433186621a7a8cad3fd1ce142e685c85f7215d464607791b0a31f216c8c6c4b7130618bc95d84030d71461e31b81550eed4616a3f863ca2ef14245115161827a45828bad193118a22ca486c90d29592ff699791ac97ef2fdc5fe5173814202741404c7ba1e63962638cc7b0a5614bc6384c7bab9231ea67dccfb2a3e4e1a8b8cacd0a562b428b3c52d186945965b4852b16d5458e32a834b035945861a881b50172252c98093ad09b5457e0df916ea2bb48e420b5159939614a44e35151939213e44e6514180be47a2898c20928dd44be526852b149129fe53f852b14f5449e5d6852f1741447e9f393af03694456aec8a48945b28b4b5f8207158d4446b408ae2a21b041456f5109869a55ca881c3eb24a1435608290d49f8f04147e3479181fa1e4208fc4d3023d10761a4841ca20315242b44ec7812e3b1a87ac4bb2a6d15762ae85d68cf7019c8c2406b80d619ea1d2c035074927fe31789fe9f1b0a947c650e5838a585a3a4c4bf0e9119ce0df86728b6b05c42da50ab82065cd20a3c1bf028d074e47a81d2852f0a5c85550d588ca4a5a7e3c1bf2ced1ac60b886b089ef3f1c27b4897a9be225a1d6c3ad0ae616027e3d5a91f8e140c59850c987ce55e284bccd9296542161ac9068942b13f42848a14a0eb44bc5a04f19806a0f9c78c4c3f987e14946204c07980e523267dd51f19f541ae49f9129063d413609e83de9feb14ac55a4fe1abc629327dccbef154a14b454b4f91977614ac5d44f8f833a223a7bbc4bf0a8251d27b1c66f27113d8652684f914913d7690e962e99e70efc22f4ccfa38e51bc5ea419f833e333c28f86172ba9333e0cf852099675224667852919e530a66598c00857b0af46148ce0944f341c2808a269a43341c27c8d209e8b51ec5d44f3ba2523cd631983e5096e1ae44c14f31a9f64ed2797cbfb0a5e3012793cceb0a5e340a790c0351e331304aaa4eb9981e13e460241858c72061275bc5e32cd13abe3f88f509cc318747304e9d8c421992715c3591529383e32d8f2f248606d26f6c52f17092ff65fe852917e9343e31282c3026214049bf4cbba24231740b0945a996f142427e8a109967149c6044ca596f614b45ba45158a2a343a650c05b1933017c0da4c6b8a562a32633c66f21a9047e08f958098c7036c07784ac87030e0493e4c5f896e3aba624c1cf24a530ce1dd884a9857097c9cd4c298a5e33ea2a6c4bf0a9907f60fe85d89837060c0c3813b01193066293852f15312fbe295852f15352faea588a4a97d3036406e854e97cf2e845e6c52d177d2d5e30e84bd1165) (ReplayFast.packedGroup 6 0x23ac31c831f1d520e12598c34f0c2a51442bf857d024a22448658b30974b117422b841327cd2cc62bf857d0c2a177c7ed81250ba61172580c6392c325a048a885010a0e2e9257ec5df266e17541318b309083177c2a791bf251903a6217853d215206740cf80e886bb2be44208adb10862c041ae8afc9d5307cc2ef84cb1d522d0488b4ea98e0a336421781c3238a147a6f3c5df085e14f47548bd90e7d2d06265857703e62ea4309842f117e55ec0cd8b41017600a266ccde722ca33e466c8c069d5310bc0cb851e97532ea46f3d6810a2933d61b78f90975333e4a428ba9180d2d069c88719023656049cf914c899707cc5a084ca853b02fc38c81d10bc623ac28b939b09660a7467a4b418bc619bc88b80b70bfa1c1425944cb83e62d04aa3849f030a13f46f3968109962ce26f3c4cb17592d060f986390cde0d3c9268f63141d1c160eb8379053a0a9499b41f383e62f3417541f385d608046f3863d0f421dec2c483ab257607ca29ac03726f9120eab3885483e73cc41758bcd05d60d3c650821b03de07cc01b88eb040228fc6f3863d28fa1e843bd85e12ad22a9c80285890bb6559c3048b4109062f6429f8436892b472c43191c886bb0dcc3cf90c30c4214d49fd935327da072c24a835d0e09303e100835304de160a00bc19d002d2ab65568bbe97e712dc95d96610776225e44b889089ef18e427b8cbe95eb47bc78681ae83a75a0457a41a1981e3ae4281929917e501be25c88f50c3a0d1c2ef9299263e22fc873806f034243b408581d29c73453c71c87b29d370804223489784ca225a576c6210c4a2bb46f3406f897201bc88940b78bc64e04883860b0c0e02da576d68115d910762f2888881af10bc114841d0c26035a05bc25f279a407c05b88549cbb49343048e298c0e3382685c4b919c314f498f85e51c5133661b987a10e423eacb2e85e504964cda5d4cba92c2a2da20e7c25f111217cc0e74bcd84021c3a5ced2bb191a49525aed67d14612d5ea4d9196916715dc4594b47849656221f6ccf107da163a594c10315bd2ab6b408b46919b2334aaf41ff8afe07fa456c245115925ae2be896a953715f48ef491d897654f2038d38b00e1035e06b90a8915b11947ef487781ba2472218c5311f2908ce07f8232884f28ac2de9650865708246c042eb85d60cac43b94990862109a43bc32b0cde21dc55085292bbe2aca43bc2eb2cfa19bc1958ceb0a52577c6894431acfa3a6a213d67d15410cae43b84cb06e61e841758a3f069a178419596852d6a22b4218852d084e5a24919920e884f1784b4296b50ef6109c534443185d621dc4568a3f0bc20cacb4296b509960dcc3d0834d08622a6cb44852924662ab254dc5e12d0a5ad43bd8a6f084f08242c48427075604b492e84d904ba423c25e48ad947e178419596852d6a132c4568ce124663362456c52d147e178419596852d6a132c29492331a150cae43b84cb05d622b454d832b0a5610c254dc52d0a5e59f455248ad89960af243bc447147d20262948aa2886330dcb448a9a86d308a480f8436865730d4b448a9685f3189460242eb85d62e845e6866f05d62e8451f85e11d7614bc5d642eb947e132c17c8f31173221dc52385e11cba0dcc3cf90c3069a18e4223827b05062d9c12c825d017212f44048ea905d617942e88bd92cce55ec5cb42eb8c3a12f42bb8b57232600d431a92e5065613cc21885b701e20bac1b44809948e18e45ac9627115a3eac5ce85e524250be651f84cb1e621784b4296b506e61e9c341834d0c72111c13d828304ba02e45ae82f90bca4e34a72931b1716293429888091d510be629684bd0c3a18e45268ea90b1615dc31a8b290c320bac17c83849d534de42de8ea92ca20c4491c4ea9a6f23aa25aed62716ba17942f3852d16512d761b987a70d0653948638b6b06b62d72594c63924262eea553c61d2ad1298e2f09232947f2ca45318aa72d0259f451f4aa794c62b641598a5294c72ca45318621154e3d14a668f6914625a249178af30ade52b27b4c4cb299a3da42968a369ed30dcc3d082090fe2109a7a2caa716523d142658fe106e61e843bd927e9e8b2b2c265852d15a12a9e5948aa7299a4a5ca66927c954f49dc1598aa696832e741da8ba896532ca45a582b315792ca659484cb05664992594cb2909962d02531ca631e8a47d47b49266a3eb0acc5318f4523ea59f456551f594c63d142968a5b0e1e2b427a2d26523ea0dcc3d09139240e3d14594520786e61e8489c852d14b62ee4a378c0a968314b45a04b3588ea481a531d22b166a44a45538aab147e2af45508a6314a60ed49299115a0a250ca553caa7252e533488a5297946214bc5194aa7953a14bc55351f5978a304c8fa8b4aa4eb5a045d6522ba45649d293fd515271d49d6159927524fb59f493bcacd0a5e2b2a93acb3324e714bc5944f699ed253347f05267947e2af4b408a52a4cb2ad492fc52d1539437e2f387c09ec358c41eb4f45973653445fc4b358c721212588cb3514b6437c27c8f61162253345194b358b1224f47a28d2106e61e84a668427099e2cd286fca5b040e082486f44f78c724b44a6684f6a4a728fc55e947114a54946252924f810e043a0c7c5ab105905660ac818e846b08d41875249827e06d20bfc31102fd169e18885a689eb080c01c861707ce13d20bfc15502fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x542a17ec1a1064e15b432a86510ad2177c0ff86ad097a0ee421385490aee0f9431985150a86112c8ae41ff803606840ff849f0c721704b6483270bbe0c6c10b900f05fa19541a5856b0a620efa17ecfd30946127c0af835d21d202348418e71129a46ec17e41ff834218e42b481ff23f23b6454d83b912d612242fa96270b8215e20ffc01b034215a49c0856d0caa0d7425085df0c720c6c10b81ff1e3604dc62987f3003618e418d85692202151c2d980f10af616f20ffc167112e20b4aea803906ee0a840ff4499834218742ef90e925763a8492191b688b7006c0d08aed0c7a1e843bd92bb0bbe52e448e856911ca212c25080330a8e152422d844b0362453424c882d1d211ab6aae9681119912f605d934a884f068419385490a8e006c99593810932006c576863d0f3e430c29884270a4e14044f88a1b13b6380450b442780362bb431e879f218618e421391e91c65116e2ef8457191a14521dfc18509fa006c31c8427142a37da193c1a10036177c31c845b06a202fc21184bd06421ab419383bf192d12f600d845b0c72057c18d84bd21011ab631c955288b718e400d845b064206842a885df2102170424f856d0caa1ab491c92168d5b085c8068fcf1cde4884b5f86ad2b16201c7c0445b803618e422d943b0ecd116e00d81a10c72116c24f87678b82566a22dc1a10bbe18e42b6865506ba1d9c21683b908b606142e090f31e451d9e00d81a10ada4e042b4865506ba128431c831b042e420480685bd0aee1e1c0b387668f0f0dc4833958b23d2149ca874767912e44ec5a045b380360dc47e9906923d22b741be85272d022de224cc82d093206644474543864e06d41e085b28a2b177c22d85d5255202d44bd44f7a3fa47e2250c5df085e150c2a2845b016a03c481086130052066c45f449980522d049378896863b31042ea41f3885a00e20d0c01b0bbe18e40d0831d03e6126491491cc8933108c05f929903fb0d4464b41f3803618e40d0831d03e607f494c955283fb07cc0d092991306061495d812d0a12140c1d592471c9a26d20f9c1f303422c040fe41a1a252126405f8351003618e427b81a1085e4e7c0c6867121b23974b64840d197d068627b81a10942126227bc4990c72006c18d815f097a36fc33890d8897b02fc13484390b820fac57f8efb114239ba24cc4bd2252177c0f984f72b861d9c2178ea70a9a12647b244bda25207f40f941a18c420682250c63d180e2ebc3d091391c190a5ea268c7883fb006c07484a11c72469c2958bd281d30d2c989861301d107ce28a9681175d01c6ab78070835b15dc3f54167833204dc0d7406f8bbe10ac23e8456803707cc00d806f069e23ac4a5892102722bec1de803904ba4e6a0a9c44f18cd01be31c806f0cde006c30e81f324f606b4242406f869e07cc00d892111d618e48949299096e177c0c2816700de054c1de882d112e3a44403836506ce07f446c884109d907f63068029097a579a0a9c5df253244a426d8153027200a45a081fd1d2220b421690c883fb1e1c8fb879882cf07cc00d861d069e1ef43d0877b253206142ef84b7225223ac31c8afb075616042b7857102ce18cc7488e8b27e610bc22582970e3207447b584ee82cf47e41a785df253244a40fe85bb08522c440da81af27ce3dac0b38a1f0a4a285a588c34f124204e458844298bbe10a2588c34f233a087c04580d9229a451a3c3c5bb0f0d054e0a9808a95f74aec00d4921827e549a14bc5df069e45340d891471a9a0a5a25ec61d027204fc01491d304ca0cd425e8064900f496c70b47bd86e6190431e81a18c4a0682382c5351255006e0f9801b0997252c9cd842304ba4bba250caad0a56109e93a8b3882a7043489f401b82a6085c0f985df099618e400d86130c0e15dc5989313070216f41a98427201e499c52d8df70a662faa00dc1f30bbe006c94d9384803707cc2658153100e1c1400d84f70ece1fac05a84a1249d1d9e60b90cf16211c161a7835d01d603b41b381950e0a2524a8b89210c2e3b642fa83e70ecd006e1a781f3100e0d74265815301d2085c1bd863910822bec3f580b5228e06d400d8b410bca1ef41c2835319520cdc8638a9b24ce00e47be81ff0d9e403a3dec15f02f205f408784a10b823e6c7f59023216e3c3c0e4804704e21ef25a0ced916824cda57dc1f302a6201c1a7835d15f6177c06d80b523ee46ac00d8ed91683099401c4afb8c7216f4265834f03e6054c0748afd2c3e085c57d90230482412a57dc2172046296c2928bea900f054c31c84cb03e6177c1a7831f1602473438290810b7a1fac05a9147016206d40cc81408fd72f6457e470586ce0e120a9c8eb099607cc2ef834f02a6445c2bf857716820d746298137035e066c5d4435d8276549a0a9c8eb03e647e4265815319b22bec1d791910e0a379a0a9c35d1d5223ac0f991f90996177c27b83e50c661fac2f2880702a615342768531263633e2403c5f10be60d3c5ec8807016a0ebc8a6813703692bee1ae88eb03e647e410b84cb069e336429e81c30bca17c4b1383af17b2379cace85312636499c1c2926911d10ebe21785df016a57cc9cf83af08b50d762658c170c7a1e843bd8b110996305c31e87a70efe1e8439081f30bbe0dec66c842f0a7a070c39f85e50912092c23e851f2226062c1d58cf52d024bd457d835c9d53) (ReplayFast.packedGroup 6 0x39e47aa81a51e910a5609082df052a0c3c1b081cb037a3fbc26f824100ca598427c8fea861f0b7c1874203868e259413282c901622bb41b182df1b8e36b414a8203061f1cac373841484070d8c6e3832506f60b7c1b081bd1b15047e05896a9226a047c2de814b842e3664092c1252c95047e1a3896504ca0b240588aed06c618dc18796b3023e177c2e4861924aa137c2fe8cca823f0d8c1a3896504ca0b240588aed0c6e0c3c21285a72d6244d433e811f0ba6186492a896709c232840a581b52a4e1fdc403414bac4a16f472a89da823f0d1c4b28265059202c457685a70cba19f41b18637061e5acc13196b1226a052c30c925512ce1754270845d0bea201c7049391023e080a403d23900ba080e20b880682970d8c1a3896504ca0b240588aed0c6e3334b588b3119962fcc2e340b185920d8ca6a836319fa5aa42bb814b01622594132821705d6177c31a821705d60b2430c96b1068e080c22ed5270176047c22e414ba26a5acc05885770c6a0b24a36814b0ca6194433786191242047c0d2845d298524860a5946d059215dc32880b10ca64b944b282652d620d1c0ca8bd9036a02bc4b340b186c60d1c1c4946d059215dc4b296b101621744b59819515fa49543378cca824b379cb2494bd15ad02c64b285d10b965acc2bb863504ca0b24b5896a928da0d8c1a3913501ba052c328866f0c324f447a595bf024a225c058892113fa32842e095a71e1e408c7c2949e82970d8c0a54de7957659245a44d4f83ae206a67ac5e5218d1c6e31482e30e3644b266cc2c306b2546a65fc5e7198d32a610082ea91a30d6c4684b0d8a6a0da2580cb01161908d630b860f04692c3654082b31619327695d8a06914f57e45b944d189a22baa433c86702b9134e07e8080882b0a241208e10877f1a6c8d285970b1616f202ac119241624aa003c15f2472001c1df810d20ce05bc7a193af00aa1e5a1dfc00702be45e40298f4302de419a02ac40b19e6419c77c906520be37cc830400782be0efc003903f08c201542dc862d080a4a2a02ac15f00aa45e408684610b7254c2003c3bf0b16057c91c84d30b7233649d78cbf05ea229c003816f1e02105480b4007800e105479948a7a07205bc79c44d3877e162c0af92391e06406420a903b212a32a40b482f51f1510560f3878d0482361a1dfc15f247233d43189135077e02448bc926900ae01549c886471d46102c2b68d4f1c0e0d440da43bf99ea44d4318861b02be48e406a80dd021a379c45386470ca6195433593911c124ebc02983bf082a134c87b8283193a076c51690150ac2405a64eca5b2031229e0af8cf501aa037491c810d1bce036406d91350c8a33cc64e88a71c1b4aec7044e079c0e076c52d4e09836a06c408d96249c0f085c5168d4e914f0d4445382171a9e296c0ed8a2d945a5afc5be82051619353e80a90131dc240446f99016993b04340af8cf3210e15b40869239275e353c26d8c9c9bcf18c46f3864708165b740474de7a47219549c881b1275e046c20292bb2c4933d60af83190cda052a679c4112c0d33660af8091011e4ebc06c801f02ba32fe65f816102d23d1a65fcf1f02de3e22654d09502e605bc0b48e791e921d847c54c8d9666520c5d34b5d96ba52ac5654b5dad022d724dac9b5193531e625b8c6d8c3a4c3c4594b4782d205ac72147b189ba1ec2198ce83257a0cc2530c19f01d114563008b4704dd067e1a585df085e4c4c854819f0c12184c8748514840f081c5304c53827a458c0da4aa5893e33ca2c9c5710b2513e627c85070a022a9227cc99709f2266a620c4df09ce43da13bc4e309ba43da02dc05b26da599413b90e8830f061c11c89928f5b118c21d87ac98670cdc98b4c17a3121d0423895f11eb12fae021807d2d3a03f47e049ab85660ae44d540259c2a3c5c5f5802502de38625f5cf171c0e38225e9c2b905662c1a532ce231ced18fe31f88e894ab29545324ba99d4637fa1c6ca7715220e3454a49f99356270c4fa94cd13f117d623e85f4962340ac238903296030ae415b8a3895ff3f942fb8ff095f7262415b899095db4de4adc833c82b318dc422815900712b762978d04844f089c6564ab788fa1cfa54dccf10aa64f4a50fc12d2721286e0318038890f11fc2434a178aee42b48f24a15998a14cc65849f184122afa4edcab70a562aa24dac209040e2b224adc2092d6d233691e85252a69228ea5a8ad491032faca588207159d210630b82cb0f79150e2a1898904122692403c9fd00ea0f1c1f484a721391fce18e930c8fd704e403247bd8f320efa3d2c13f214e13623ccc13f12b51e1e2938d1487830f0405d939e86bb47e41a780bb06ba4e7a1f3cd1f0a5a33b21d4c57707ce10b41d444298bbe10a445f819b0b850ea61de83a88ecf0ecc5ca46ad923a568442545b385924f322bdc5df263e10bc18e4579910a14944404543841a547214bd4f1052d128612e80708933043422f445b8172492205ec0bd07824102213c3b3076231b21e6c36320910efe61988a28773177c21687a486bb0f348cf9526864f1edc17ed1390e4212520ffc3cd2c01068626583270342006c31c81ff05fa127c25181850b8214248948321012239c410b84991306403c1a581ab048e0dc40a795c113110bf60ff81a10ada195422d41ff80360c9c0d081ff05fa127c0c2955d09fa)) (q (ReplayFast.packedGroup 6 0x42c774803d012a3ef407983fd05ee1a2c053903308ea06fc3a640a781e604340858ee91f7a09dc8148e59007a0ff417b83af0d1a1a641e08fa12296029c2da902504d2450479b43c18d1a1a64345827720520a340868e5900ce042c774803d012a3ef407983c121561d3481381bb1ef202a421f902d0a2e068c8a5833920490f0606c80db01aa11cc237902b205a4f3c28b849b17d10ebe3468699078109de146810d1cb2019c0858ee9007a02547de80f31b3e09dc815847320620fdc17b868b0d1a1d04855874d0d32409c0df81b9037640cc7d08f79075e0f063758ff2875f048408680d5075e4a4431b82fb188222e21d7c12101aa139c26f83d7071e24aa13bc401051a043472c810b1dd200f404a8fbd1b3e40c40b983af09ca3de413b846f205a111486d8541094d09de0dd839701e6035433d87ed19fe044413b8a1a875f043472c8fbd206205cc146806702163ba404a80f32066156423a915e86bb3ef472c864902da496479b42bd8da203fc2b082b903c50a7e6b3865c852f0a5c14f835d056e29fa129d24d273e02940d4825320e50a7e1d7829f057a199c1d7c29f084a0a5c13480e906ba130c74c912f2d0224047fa8c8c86bb0acc14b429f884a0a5c134834f094220ac67180e909ee0ebc1ae8425069e20ac671819b2b8600a429e829f03850d761e0835c853f1094050829f0e91130e537852b14d5128625085df19c512863f3829705663ee2212c8cd199610943f38d0c884b2ebc14b820519f224046c084250162301a14bc59b052e34342ec8cfa852f0a5c25084c3017e0d3c0cd939f2b860c0439485cf03861c8c2114729817e4e7c30381c314c61c8e12e92fc8db310bc0c6834f01d2570c180847d017e4e7c0cd85e30b9e070c39f825d0c66108c16988b88b9f1854306857f0b9e22e43e64301817e4e7c0cd853d200a1854303860d11720c02261c59b09863ed48b8967d20e9166e25087e7052d128614b859b0ac61282333d1350943338c33387a122721b642508f311952471a36ccccb2d660af600d82bc8ccf338c1b98ce4836706cc125945487bb067412f83dc8bb32ebcb3e88cc8b9359f453745a786a20dcc1ab87a10e424b240c58ed127350cbe8e5870d0e3e0b141a887cd04960cbc0c592c889f325b4ad1803889872cdc2958b44852f0a5cae582b91f69066e0cd84c7117d0a5e14b84f92b8602fc21185352086130c01c8063273d130e27c842303de130a27ccfb9057231c2250c4a117c230da250c52b22cd11762f083510506497405c84a0885308042114297852e0ae44664425924e30fa1f3c67111390f7634290a084af172412b8b4d016e0adc64a425787ba33b405f82571ff2316a1eec25718b614a4aa48d1484af095c6954365929604b48e5870d0e3e1fe49434257978e02dc64a835706ca471c89291b32272092c0c5873107ba347c12b8ced27360f9a1b2c0b7192a0d941f3c2b716990d9605b8c9506ae0d9494387230e22472c0968201084610921b2c201049609ac5a687cd06ca33b48e5812d07cd109667683e78a5e11721eec0b7192a0d5c8958a25225213e21b2cced016e32541ab8bc70e1a1c7c8e4818b07ce095e294825685b34b24211818b1625095ea438d14816f0d9405b84250966347c16c8c5b04ae0d341ee8340884b0d9416c8c5b016e17849e6825f0c2a46aa1b2c3651a490f760ce85a686cb0b6462d8365016e25fc2f0825f2356184c30a86070c1a15fc88583dd0bca176463384470332347c45b870509b213e21eec56f1a560f7460a862906a62f1c33287b70ef6411c55f42d9884a0b6436c442585b2345405b8aa708490b6605b82d91a0a178425c8aa707ce10bc0db842885b32f1c69580b7069a0f7460a862906b6199c39382d910c6470a333c7bb0cca199c29785e50a62203467642d99a4a0f7460a82c70e2a27c416c46d98f0e341205bcbc70b9219bc5a686d91a4a1ca43898701016e177caf99117014a41cc259824b0bb64f0c99b47299a4a0f74a388c148db333b456e85c907ba41aa2e4c3e71a3e14942958d150b9234121eec6d90cde347c0588c5b07ba2f1c55f942506a60acc5a68729031646cc100842307cd1ca682684f88db30f74188891689f314ac68243dd89f234141ee852b1a3d0f761ee8ca71a290f761ee84f989f2347c29283e71a2a172625c930f085113e627c8d250162316c5e391cb0e261dcc30e9569169a5454a1945a78a4a345227cc12d2d2a11764c18d04884b149468f40b78cde0d3c7568bc71a4a109405f80b70e32316c0c58abf04120d7c8d944258cde4e241a7866f1a4a552c21291f91d5a34149268cc7233e0ecc10b8d90884b0d3c3378ead1a0a067c3c343dd8a4e34121e6c0fd22dd0e2e7158a588547167c151936e86c7145cb0e436188f622a2187c9cf0d9a275214ac623120651ca101c099254d047e94a83dd20e2163481440b1823e02c4b548363226a0c9416f85bd042e080c80c8fbb02064b9c1c586d920323eec0de837b03ba07842839022840702c41a3896504ca0b245768363231618dca36811f2d52085c17585df226a02c42de82030cfa0d1c21c896504ca0b2457696b106c60c941bd82df079a0c4414a903b1f8a4b9c39587290d1e1a640558eed247239547318f55034a3cf214ac2df052a3f6412084150f1a45ec781868b2472) (q (ReplayFast.packedGroup 6 0x154043902706fa3f1c368876b0a71021e09181bf05f6057429c815f0e5e1b6c0ef4055814e40bc00290331f7a156c0848e59094203cc06e8f790c921dbc36a86d10d1e305c5f58111205617dc81492b70b3a40da002c0a7205e0154814808702923964b4e868b0d221d048c486d71c9640ac27290311ef2001481381c71f7a158490a4149810e015481480a7205e03cc08481491dd23ef481584e520623de42b081e10d3a1b5c3b74087810e3ef40a4902b09ca40c40b48f788293015481481091dd20124053902f0886392c3a186990781021e0af805520520024053902f1cb2052481584650c92048c955903105f637cc81380871dd1052627291b080ab029c817805508d21194192903682233964250959909a5015681881110292396402a81731f79052600486110c2e035402b814909e20e5c416884522a505260848ee900ae002430886170942029c81780d505f6048c2729555205605dc79b804525da40b41cc882d22a501560888009014e40bc72c8fbd00aa3de417d84e520564a1436b928103723e8419b915280ab029c8178fbd0ac2128407987af000b3ef40dd80090942029c81780f31cf6052492b82df000a3e84996837b00a904467de90270222396402b838520620df414581bd010e3ba404a80090942029c81780d901aa15840ac815f02de05a479b8f7909ca4964815884500da0e3c7b04159812a45a447e88e724a21f82088c1bd010e3ba425080a7205e00f4818856101a70bdc34886d72429021e25080a7205e03cc0848e591f7a0df40de90311c3e015400180d280ab15840b9920905ed002625080a7205e03cc0049031022239647de856102e6056402a808705ee409c348837d037a58ca0accd9f08d211942319037205640b426e84e32789021e0ac8ee9010e40a402e9031022239647de80a7205e158400484a101e6367c02a82f70d2a17dc3ae9037206a125c947843926d2165202ac08720523ef40888e590012029c81780d51b3e001401f80411e6e3fcc0c3903704ee40ac3c88f7909ce137c02a4277810e40a47de81111cb240c400484a101e613940c98f792b3206ec80140d382e6019c0de90ab0579021e81881111cb205647748fbd02e6021c06941599f7a044472c803d2062002425080a7205e158417b81730d1a1a4434c86d71be23e84157902904ee10e421e8158855f044472c9031007a128417b868d0d3207860539245205d04460848ee9014e40bc0f090290886044481590311f7a158400484a101e6491434e86a10dae1d7424b80cf250205a4136c4e51ef10786088902b001203746cf8397080a1ec481a411182123ba404a8fbd20620024053902f01e603546cf826d2052015c1f08439087a40b41cc85132c720d8c2868fa1037207840c88111022e01942738f7883c31194036856123021b1c91386d1055e07821f0c0a7205e11947de9031094243543ac8757234a1a6493883c182123ba413bc0f3015109b67de81091dd2029c81784432e7e43520e4cfa102b358ec81640d38212396481584a101e6010c03e868b014e40bc3a08e4a8013029c81790330012155c8184009a066021c81580091dd2034c7de410d84da09da069c09500da029c8178467094203cc0df8159028e1d143aa80d3092e396421c843d088640b48148057206a1044086415982b2029c817846709420a1c81281c90eb246942e88df92059072625080a7205e03cc24b843d0ba240b2069c03d09421a3c0694159830e40da004c087205640cc004902d02123964053902f206607240ac902883931eb43ab874f1ca1056681683951f7a06fc03680a7205e119c25080f302b240943f48f5282b301748168109014e40bc0ac91eb1cb233fc2d08ff282b30e54053902f08ce1284a1740099f7a06fc03680a7205e119c07980090d1e3d4c2fb815880133ef40df806d014e40bc23380f30bee40dc2e890251ea600248d281c880133ef40848e590942002406941c98942029c817846707ad056613b903681a70bdc8184087814e40bc2fb9037206a16748fb4083814e40bc8198467094203cc04a80831ef201a40e4808681073ef481981bf012a029c8178467094203cc04180878e9a034c3aa850d092e10e421e83c08107128405380d51b3e019c72c84c30816021c2028083206215a43f7881f02de5944a9883e109d2138479b90f702b21d82261c56912491286053902f20620fe41f99029205640d40c983cb8bee40da1e0c4f32059061e05385f7205d04361cc83ca814f03cc085810d1dd2396401e80a7206e0f040c3807d11961094ade4187814e40dc0868e59030e40c4212c3fd07ee40a4192d035032640aa0c3c0a7206e042c7de8187037e06f4819802b204d061e34886d70d1a1a6434586c70782043472c8fbd02163ba407980db030e3cdc8d1827d03ba452c7f9826906fa40949ac81ef204e0c944b792251f41061e3468699014e40dc0868e5902163ba40c3914b04ef174481241878d1a1a640858ee9205a5ab48158187080240a421f92e1015609a41368ff3228240920c3d02d2d5a40ac81690310d221b5c3468699014e40dc0868e591f7a042c7748277030e154490a4277ab2e064c13b9028830f04348188fbd030e2a34272855920650f060868e591f7a0ebe0b99030814f029c818427785664b82053c27720520a340868e5900ce) (ReplayFast.packedGroup 6 0x49b202ad69d23fe1eb2024c04305ed00f6818808d007a3ba40568005009240a402d902f1f7a06947d081b90aa204140ef86d50d1e5a7472c86db0eba469436883f90ad2022402a808709e6125c21d902c81130014024902900b640bc01e8ee91f7a06947d081b9011a154408281df0daa1a3cb4e8e590da61b24000850d2c820222043c46908c640dc043902c815b0014024902900b640bc01e8ee91f7a06947d081b9011a154408281df0daa1a3cb4e8e590db61d743688439206215a46b983f9092e11a481b80879cb6174481392a52049016e0249029007a3ba47de81a51f4206e40468551000a016c72c804301fa077c36a868f00fa0ff4818405b807a3ba40d28fa103560164046800100b611e4204808b02ee3de425581170aa2367c2248453205a43a4819851108da439202dc03d1dd206ac02c808d0002367c815805b093e114c04590e902ee13b202dc049205240c401e8ee91f7a06947d081b9011a154400280010206077c36a91a51e9e40cc23d80870955012601e8ee91f7a06947d081b9011a000402484510222016c053d0e11cb1016e8158551000a03f40ef86d50dae1a3c02d8ff31c420fdc818405ba48611446cf827500b640945888e66809300f47748fbd034a3e840dc8097011a1544002902f020a077c36a868f009240ac036846522de029c72c83f5055a134a053d02f009240ac2328fbd011a15440028105000240c41f980f28093000402497111cb1012601e8ee91f7a06947d081b9011a1544002902f020a077c36a868f0356000403b804909a638847f984552856566420185c0809302b4817403d811a15440249029014e39647de803d205e02b4086c0f5000a3924091869120661b5c182403d821a3e840d38fbd014e39640249029011a40c407a8551000a000401e811120560fdc724868d0d221a6436b81df129a06f4819902708f624248a59024822310049ad403d807a03d46cf8439089e02a4874869d20661b5c4a6410d9f7a029c72c803d01ea02940468551000a00040c58df103621b5436986550d1e1a6472480a907d610e4743856c819f40bc72c80ad87fe40c2053cfbd015a40bc04680492052033c0009031014a154400285690ada19540d880a720560fcc23280f381e602260448f7881e706ec3b781470da1029e030840509ca029c09e808a815b02340249029019e00042a88005081e044486e8f79027a3ef43b786d50d7a029c05640498092033e07b8fbc809340c4000810d1ef201240ac8fa1011a154400283fd1c921a4436b8df11f7901260868f79075602342a880050002367c0d38fbd01e640ac1f78049088610fc817902d011239642f78e4920661a2c34890e90e821b5c0ef85c5019e047a024c049000a00040b7815981123962079cfbd021a3de4024808d0aa20014079843901521a7436b81df037e0562079cfbd009202342a8800501e602a434b869d0e6e1b5c0ef80cf037e40cc9e79741205903ce221843f205e03cc816410d811a012400281870e8e1a740869245015240ac8178439087e40b4279850d01e63e840e0822a81e711e400093cf20663ef42f780f30955061e0468551000a1b5c3b78fbc821b0e441f780490aa200141eb8df9019e11cc81690371f7a0434958416f9c9203d495641698556078a0aec47327e10566272903282930a1407841478e8246241eb80152371048e0828005007a392434686910d321b5c05493471be210e40e4408d811a0a5a053c0610236306c0a0408d800a029c8179031024602340a3813d1401051e053902f028e40c2046c00107f20ffc8148e5900c20232091d03507d640c4053902f0992001400084b7024640ac98092bb0aca396494287390a16051e2b08fbc8247100c95d40a7814e4aea079c4091cb1029e053800101e611dc25640f381e60fac05380011c0a40ac81884c9205a048c819847b0959048e1ca80050cf23ef2079c4a7014f0004053902b08f25362053d2bb2062001422884451dd240b407980a7022305dc86e40f3888a40b47de9031087213240008f7901e640d409e83f70aca3962079c395000a19e46fc8e5720661d1c286847b0a9e43fc0e880ada4ae3e82053ce5907ee0e54235942f1c9100160028fbc810f104c81a408391861c1202ace4b205500160af8001075e39640028f7902c2478c79b400988860dd2002c0051e6e05bc8184005875e3964044800180023ba40848e59000a40cc7de81bf014e40bc23384a101e6015436a86d70d1e399c81280091c4201f47f9803b23d5002600480011dd2042472c80a7205e001481984671f7a06fc02a86d71cce40940fd80d901b6057c1ae82c90166099a02ac0011dd20154084800520663ef40df80a7205e156c00480f301b23f1c0ef837d02be409c17d835c800300148198fbd014e40bc2ad8467094203cc04a8083092e1d5c3aa875b0d321b5c7e380a90002051c15480ac8107029c81784432052020c053902f01ba10e421e93db2059020e2868fbd014e40bc002903308ce002407980d90ab606fc0419027010e3de429c872f0db6077c0b490308107001481980a7205e0444774808306fa3f1a041c005206606fc053902f0ab6025423384a101e61b4436d876b0eba14ec24b8661087a40dc81685d10522020c3a6806d20550446053902f000a40cc233800901e603647de855b037e)))) (q (q (ReplayFast.packedGroup 6 0x23481b8e5b10063ba404f843f1cea04547d0408d802640cc0eb8001011211ec40d805b205a40948148001206a104c8cd8ff322861bec3a9921b0d55004e04480a72066075c000808908f6206c812903100b640b404d803d1e6e001407e801307ee1094815903709ca0a4c5428f78802700f479b803f2066075c000808908f6206c812903105ee1a3434c801322963ba2009c68d22b61a2c378868f01fa00f479b803f00ce075c000847b103640941a98005013a490c401836104d240dc1428279040609448a18013037204ca044c0091dd240bc8198001013a200c1e54087a06200f41f583f327ce0784815407b9eb21b0c3a5929480b700f40468ee900f6014402d80872052112c20280fa810f016c1cf847f014a3e840449033038a00f479b8115011a3ba4818800524da1abc36381910a1a10dc224902f0b9a3ef202dc089206640c4815803d1e6e02947d08115011a3ba4002805b038240a203dc089206602947d0808d1dd240c420f800100f640bc23b8449021a40acb5280868113023477480ad089640a40448fbc815b120401e8f37014a3e8408a808d1dd240c40028001015a40a406480c12bfa008c72c926d0b6a10dc35780c50a1a4a22064c0a50191022601e8f37206202947d08115000a49b435981b90b9a40bc08b81d50111032601e83de815b02340e08ee8814b02948179031011a3ba405690330902145c9ee9029007a3cdc267804d01923de47de85612219032605690330a2e1204051803d000204840d180c925220b2458e830c8193023477480ad20663ef40d485170346048424093dd2052074400080a301e20294817903100a2032421c844d019e098c44b88031ff5033e1fc803d1e6e133c026838f073e0edc815873b0eb24352064c08d1dd240c4052902f015a40cc7de85610a2e12049ee902907f200f479b84cf000a58749e7838f019240aa056c0a5205e40c400285571f7a06fc08281df0daa1d94056902902ba033a056c1050aae00140df81df0daa1d941fc80ce80f73964080807a814b02b428c8d9f0002023477480a52b6a000445d80ad1b3e00040468ee9014a40cc22490310146107cab78fbd037e039c0798e5901fa01ea079c28500a257f401c826904b207948029025049e55ac07940e78ab200f479b8005071e0e641cf90292056133c1f780c8815b367c000808d1dd20294819844908ee40c401e8f37000a4f742798437205240ac1c78fbd099e0fbc33c40a58892145c0e88363006a008c2be81a9229a03042f092ff21d246fa046d031007a3cdc05280451f7a03dc0568009206602347d0851721b640a426780e71ef22b7c2a88f4a81cf145c0ac408d9f7a02b4819803d1e6e00248188115037202240ea81170d661ba404690290da6436c36480e6822f1b5408b40ad883e061c01e8f37008a40c4002800101ee06fc2ac92930012077c21c80ad0daa40a48d28f4f205610240b741879cb203d403d416f88fe12aa086d6ab080e40d203dd031205a00f479b8e59007e001403d902f07fe01f43488739019f155c01e8f37000a1334285407ba0623964000847700f612b401e8f37007e001421c8449088a3ba481483fd02dd01ee2a89031007a3cdc72c803f000a033c03d86910e72043499a9028821b00041d19034819f396400080cf07465662067c551206200f479b803f000a40a41fe84cf1afd02a601e8f37007e001423b8479205a4d44815401584e23fca004c0a9019e02a472c8009007a3cdc00a81151f4240bc022800502de10e421e902d07320d8c819810d1f7902a600480a9000248d481a40a9a06a0724004800121d5005601e8f37008a0014004801502ba02a472c8e490d1a456c09a84c90f3609a40b78439245a0722054c00900025c4405440fb87323c7427940a9a05e0024818801502ba00f479b8045000a02a421c80fb026a1abc35b86c70ed2061c81985570a15061e1cc803d1e6e0d8cb1c8fa10a1a26047de40fb802a00241cc80a90872015c26481e3079102a68178009002a03ec01e8f37008a0014054869b0d6604d4264818703c7104481a4015a0620024817803d1e6e01140028001205a10f400a8e5903c60facb5d41e38012001401e8f37008a40bc818902d087a005472c800125da5c44815401587fe05ba004d02f205200241fc9030801340bc8148005007a3cdc81892450d361acc07d84cf24da005400441e189ca060a0e4ce591fe6001467f8f7a838300f44c1805d2d4504362ad810c830f4ce47748399205600f479b8057079210e48188fbd1dca475486a417787e640c20aec3eb073200040ae817719b640ba0bbc48b07d600f478280ce82bb0fac00084452d76033a0acd6fb0345051e7bc8123807a3cdc7af86bb0d321104772411f9ebe3de2046c03d1e6e04540029031011a49b472c80ad2051045e01e8f37022a06e436581910a1a000445d80f3206e001408181df2062436c814803d1e6e0454002808924da156435790330e8213940ae902a81e7001415291b5204d02b61cc8057081e3ca2046c03d1e6e06e437a902f011203f44a685b5206640a427290db205614341fb86e2811306e401e8f37022a3de40448e5901fa38ec2da86cb2052064428690da811300f40c18f791e6e045400290dd205249b494186ae810f00f479b811508e20014872850d21b640a402dcf4f2a0a) (ReplayFast.packedGroup 6 0xfdc73540f39f0a2af45a58205178900b62a1802c81cf21547ed40cf824a403a064c2071821031e2bb87dc818b06c42d5801582160052056d3e71c1102a686b8ce0814f18dc25b861d13061e6442087ea814b19bc75d409d8972066c685930f005102261a9835901110236863956106a602261ab89bf0b662702043c527139501ee995829680ef41144c5406986a202fc0d987cc80cf188c8c2859080b702e413f4057910639ca02aca8d09f62a22026ca8316020134b4082b70566290a026ca83160201143878a831602011402682b9158d01363878a28808b085c541804514b628b415b82b910022c0402a87a10ef601340d080572cf2247402d83ab078a0dbc4228e911475016e51682b715062c0415c804514b601543d0877b009a015c95d967880af015c1d989b5093e0eac29391131101015e51485810a4e15bc44081c3033e092c7c2940b2cc501365148a31009a14bcb3c405586e63e12026c7a10ef614a4440931526523e141d5812d0c422ff2022ca2d056e2c0454180450a5614b4b3c929916b901162a88b01150617044da850321020c8c01ed129052d00b64db89cf040a2672005c431216653b2004c02d00661ed2002cbe51f9500067de800100123ba4026902900ba011401e800500160004817902b02ee016c8168395234a00043d4902e80170e5c84c40058002002c817855b020a06fc00286d503bd0136022800100123ba4005902f0ab6016c816800500aa31ea022c00b000240bc2ad810500b640b4236803d1e6e0fac0229029009a0e4c21d84970eb21cec49d9030808b011481583eb0002002c817855b037e00f479b84052062004c72c404587d60004005902f037e016c8168005072a40c43d487470dae4a0200ac45304aa4cea000d031002a40a402d902d007a3cdc00580671f4201a404d846d037e015c0448e59008a000428681a3206a0d2c7cb81b480d3016c816809b002a40a4005846d037e015c0448e59007a3cdc2678393000a0fac20486792055000600a9029001640c401e8f37099e156400280690ec600041f5850a800340c40348763007a3cdc02d902d00160054814846d099e15641c98005000219cc285876d07de1d3c815842108f2486a034c05b205a002c3b5867280cf045428886e91d26260202bc0571ef200041458287051a409c81290370142470202bc05b205a0054814803d1e6e002c7af80571cb2048c77490f3007a3cdc089805b205a11b400283eb081201ec8154057a1fe1a4435e86d5018e00f479b80152052013400581bf000a000403b807d1eaa4e5c1f58479095e15440b44015801606fc01e8f37000a00547bc8f5f0d7a43fc36a869100ae031c0ee90e11cb20aac7aa4057801600547bc803d1e6e044c02d902d08da026c00287ec802b438472c80151f42027c0e6903101fa019c02d902d001611b40df809b000a00042ac80a902920f3200ace5901fa00f479b806700b640b4005846d037e026c0028511200e26048c086c7244e1b4415581dc802700fc069400b80b640b401e8f37206640c4005846b08de40ac81b80150026396401f82f70d164624272811e802740cc02d902d001611ac8158463205e00f4204801320521394022c03d1e6e40c4267805b205a00147bc818302264f9c0568ee8802b40c401e800107d6109472c90351f0e139401181830115004e0f090dc801740c4819800b206e004c2128e59002a40bc00480871dd1005600590372062004c2128e59002a43848144015801640dc8188013084a3964819805b205a0fbc81580a51dd213940a340138026409c0de903100b640b404d803d1e6e005472c803f01fa0a2c02b40158026409c04e804505160052022d03300da40ac034826c802b004c81381bd00b640b404d874d0da206f400291b48017004c81381bd2062016c816809b007a3cdc14c800b20520234774804501ee002400a80a700af019c0624015807a3cdc0468ee901ee004c8138299037a40c4819805b205a026c00a8e5900ce0fdc3a2902b1c7609b200ac3eb011a3ba4004803d1e6e03dc00590290026409c14c81bd2066016c816809b0002015c045818309ca40ac03686a5206a1a648cd801504f902360059029206240cc0008d9f011a0fac0678e59010e40bc23d924308a20322067c00107fe0fdc817902b08a20442046c013204e0a640de903100b640b404d803d1e6e023472c8067007e03f4062d15505ed023600590290026409c14c9031206600f40008d9f011a40ac03680c5205e11ec9218451081e03261a8825521d212a2062c1bd00b640b404d800524d5023620284e52145002e0099027053206f4818805b205a026c01e8f37000a0eac26780891cb20234005806d205602b477480a5018a10ec81784db0812246a062c05b205a0e4c01e8f37009a00141db873d0d6a04d2056c43f1ce902961f590f2811b016c816809b2062004c81381bd0532022472c808d013b041407b902f1dd23e5c81a408d80b640b40de8299000a4bc436891b48113019c1fe80fd22aa0122009d0312066016c816803d1e6e00040eb808908f6206c8128013205201342678393011a39640c4806707fa03f4024868b0d1a1a3c39b86dd076e10fc774809d100640dc10191f3037206ec2868fa11ef2068c0908b1d2555023601e8f372062004c81484cf2066016c81680050002)) (q (ReplayFast.packedGroup 6 0x434c1898547223e264c0738a6528563dac06240e7830e204c54a9137004e29dc1898a590c52434c4c9954709160d3c88f85fd0a9215042a3862f15ea0094a1580c50df2046c8e28c33054e189c2f280e71522128c2bb8ea50bb9009e0c38027132644a4a908a890a821f4a013c37b038a0d4401341c5830e057c42d8ba90cd60714a158a6503ba577c54581a30a5206c46ff8453150d07761bd8187226e057c18c885b1752071453282ed2a920d145458187102619ac317861b0ad6137c29393710a522a243568a86838b0dec0c3913702be0c64522862f05e21ddc54581c5025a07740ef8a6729d2062c6ff80c52855077e0c3881306da0dac6ff849b0a522a1a0eec5470b0a159a0e2c1870c5e1ddc5458983038106e62998a8a830f07140998c9b030e2a1c54981c504022a540dc8a7706e61e7c86181dd14ce510c294853108ba2a2a0eece9b038907261ab8514838b2914549870f026506e65228a93030e0bac10081b914ce240454a41b99526061c52282eb040202c46c08a58830f06e40c341c18a4e2a220dcc1b90265061e0998187052d06e654a8a93037219bc52294cd145e0d348668ead260e2a24303852719c22a2a0dcca93152a07045448527151606e40cf8a6683832a4c8578a9506e61e843bd81b914ce06ee1648b9c837329dc2d38026830f42bc5228a8d030e14b45434187952a2a4ca668a2f06e61e84390913907ce02c4533890102ff472c100812d00d105be02087ff0829057615b8b1e82671f24632813317da057489a8cc282bb05746558783198a18840998bed02ba32ac3e48c65171a05bc6179197029a04b4501834f036a43cc0bf416f82662fb43e496b318c905760998bed0f9231940ae80b1185d057666287c918ca04cc5f69135198605745ab8b8c82bb32c40ae853102662fb43e48c651252331425b913519864fec98d8cc10bca14a464f8ed918d905763e48c650bfa0ca2099c7c918ca0b7c0c28cc30cda04cc298816f02ba04cc2988b8d198a41bc7c98c2f03160d6c3f894e882df28542b58cb882bb0a5c3e48c65061604ce16f818519861f246328b8d198a0d3c0998cb902ba05bc617835b064e39f20b7d5470cda186c33e955713fd05760998cb902ba0d4c3e484b318c9057665587c918ca0d3c5c68cc5225a1edc89c82fd185e528ca03878282670b7c5c68cc50aa205746178e7d0f6e44e4099946282d3260c14b415d8f92319416f8185198619b430d927b1bf9029e0b78187177a029c00d8bb8814f2ef40c3816917762ee40ae80a682d3061c2c58169177105be0b78563030d04060808116836717849144191a5320a5a0c4c16f110a4e6c12e86ad052d061eac28b7a82ef0dbc1d592bb052d05be52682b315a105665688bb902b2006c15b8b7a82b318e45dc8159009905a65dd947d040218e4053842314b5057631c8159069e221414b845b0c3a12dc1d488b2814f2ef45df83730f421dec14b8b99177a22140538b8b076232a42c44159977a05640ae8bbb0c6a15dc5df82970e5a342c175415d97722ef452d947c82b32ef4082888502ba2eec2b8815928e61e9c14b877f0d062efc1f680a7171505764428297297647e463c415986de2ef20a4c4b70f79051e0c594e8826b26ac57d4027804e29da048d3e70122581c24c41338fe20a5a08fc11f18a229bc15c82b31846158c57c41238762082471e9130823f2dac2e48c4e822f506c3bc90c325d21b349e98e012a65044e89c913082230e0c30e838106a64ca409c812d0972598447a91cb0e1a53a438f818b250e3e4c1258803069e23d430e88371d5a00a47b893a306c6177207ac0f523424002064c0c915d502a68028070811b360403b4087ab06529203bc08700ee274a043c08713aa02a44e6866b139e558c04640a9810e275405489c7092202344e740a9810e275494c89c5139e124c046407780ee273a043c9c9010e14bc4e34087852e021c4e4408d811a273495d81110756451418789d0811b02340544111896e186c3ed866b226e4aec72089ff0756247418789d111661f9c18c408d8222044c04689cc8223186c317931507560c3c4e88117096e59843ed835304322704088835713fe19b44e14117896e1f6c98a966107560c3c4e883e51e6a00244209174822712dc31785510c361f6c29685252576260cb3089c713960eac1de8139061e273c4e88829139a275403b89d30c361f6c38e89c50926189c4e8862d022312e42bb85df085e070c356825d1d15023603b89d3011319acaef407793aa01dc2a887db0a5a271c2928297013a272a03bc9d5139a18e43ec87d700ee04444e1808d011217ac2f68df71d5606fc081916e822318e403b85e10222272c3378113069a441c8668e288223143408891588227271c17589d50402085c3109357154e0ed44e441118bbe04443378ebb1d3d044631c89c313aa01dc08885a7138104369cf84b92666069445f40a98a4a272a03bc9d3021a270c1b987a10ef62694054807713a102a600d85770c6a02a44e391590a5e272439682ea8153177c054861d1a16272c2928c67139902a62ef89c9052e149c33780a9139504464e989c30112431c1b985e50f3e222486192e913a1043615b89a4820b02c400d408d93a602344e141018f82242ca0d4087a656021a07ed6270f2609ea07dc619108a488a07bd06720c2) (q (ReplayFast.packedGroup 6 0x5260ee82852252043c47a814923b2401493782da852347c414141dd85220d444c192bb07860eec94c8139005e052412e81dd290e0a4e0d2923e800b0dc4002429183660a1695d9129021e12dc008862f13061ae420183190c9909f61ac8b6084ef00dc0eec5e10afe09f2017c5e1005e028407088f503ba09da13ec25d04ed096e01c882d04b509b6a4a821a82b74dc458d410f896e09b416582cd1306390408780a310f600e41cf966f27d5043e136861505960b344c18e4104f20b242f08637096e17542ed80a104b200e495d8397077659b49ce84f10912056c4bd80b304fa178430a85d50bb6043c4bd427d8a8220c2087c4a7275e043a13cc5e103e6176c0508039077a4b5a0f9c0a303e509de2eb8eb30bb509b6136898284eb239401c426d827218dc2f08351096e187404191732cbe0192133c405299503be7298b4701dd09566af865c84a718cc78c424994c206748ee422583da40720fcc855067d070691c8e0881df38b40b98f6e818b4454a384015a0a2506a008c0110fce00545f78ca71831005689a866d26f60c5c00a8297152e329c40440158c5e191c8c689fe802300443f38014815f15dc2ce84f30ba90056336923713fe15dc14b834f26f60c5c89a85fd2a8e151ca1584b3002a12ac062915328a6042c1b18339005700ac2ee4011802203bc057913526f60c5c336862f0c8e463414b8ca7066502be077866d0c5e191c9bd8317226a463467b8296802300440e040158a8e0d3caa3942b2be612ac05780148383162c077c66d0c5e4ea2008c0ef272a4dec0e0913507d60c5c8c682b30cda186c0088b330fce49ca008c5710412411c008878115c61c548e3852f15b649ec57041c1a26a4dec18b9395231a03ea0b1c52d17f103eeb14829680230894161862b0ae2082482387790f021c5c3b886ef0e2a0b8c17385910b260924a1e81c7053217a415d8163002103be2b1866d0c5e191c9bd858b062e03bc07d834f038233cc91c8e0c8383085c47440fba6f61f9c336862f0c8e0c5c03b80fb0382029c27d852d13062e520e0c34f26f60c5c89a9547035e3a8c7b5802481f74dec3f3858b01de19b43178647062e01dc89a80fb2c5217f40e082170a92496431f40fb8c5e01dc053850509f614b45ca8b852576100c12740ef8cda18bc32391350c361b3c85e823b047a0084017803703f203bc81e80fa84a3410c9a1424f896e1ae2115d4fd146d081e8e3811e824733a42948d10812304d408b89e10122047c29687e713c502464f68135024645144f48207226a275c004822513ce02444964207822e2782091c9e700ee081c0918134840f081c09a87e713c20ac40044219825a3932103c9e3026a19ac29495df13c904d64f389eb040e01da091d6290cd603942a18123026a0eac1d98218826b186c370927b1351048e0728009135e04d489a8123134d086695d89b081cb01dc0728a050266081eb3e800881cb002407282b3135903962b180e4822f0ae400440e580120ae44f74091841201da016c23919fe00264d1822b0432186c3e880090ca619ac4cd852d0a4a26544cc84b90e3a04340cd842f261e0ef48e787f3255213e43169370801308ac10c80090c5a02444ca852d0a52266c4cc962927aa4ca4016812d040d0246004824f0456177c048899b0456086430d889d18ce04d2048c2190fa214944cc889d0fce13dc25c8c6d0631002611582190c3600244ca85df249a02444cd8525133212e445f81a71305024610c899d0456267c004899500ee1f3c3e5891d04a2001c2df809127560394198898d075604b4726811684a31f140d58aa4849f08ac8a482188457086414b866b132e14bc4ca861b0a4e266486c802d131201dc4ce927b131e0b1416a87130e1a1dcc38090c30e3e177c3f3825313220eac1ab85150b0d08664d189a100ee26743878201005a08644ca82eb0a520d444c8899924ba0f74125940b131d086603b899d13421c3c214802c840f01dc16e9051133a162449e83b1133e16e400340098c3a10e43e8852d133619ac42d92bb1c8227fc20183bb231e254400f800880b70d4402d4203862a43120b3c34b02cd078e679845880930ff402440d18be203420f0c63309e9077e2f08cae83bb15dc87c41c5894644620e0c053241906e62f0855c828f1bdc902411186b237da073c5770b850156122869e804f0fac27f4007804e29dc02a800706a6061c317861b10262a541ab8a67069620441648a8b067a070495d84b709ae04fc9059371109501560038027071629da013c187004e2a3429687e7150d009e1af8007804e001c01e8992800f009c5468187148a204c0038055151212dc26b9135025a29dca8d81db058a299c486838c800f29140af8007152a039c54481310a4e2a2c9859309028e299a073c027151a291452c82c3030e18bc25b84ef02863dac3409309037101560138c6a800f291452c8007151204c42988a45152a1f8c896400780aa001c5228a590586057c0138a8d030e18bc30d8813257612dc26b813f027204b435c951b072e4bdc53b864b1052299c8a981111cbd015600381d7030e186c077854b06ee0de4545866d24f6149c4ff8a88800f057c013818701ce581c9d7800709b601547eb40e794ca057c01381870c5e291426f84e50d72135c54480551cfd009e0c39137004e29dc2fe834f2a8e) (ReplayFast.packedGroup 6 0x179c04441658c5a4d82028cf670ba6174430d80511ece174c30d8c630c5e0cea028c53d262e4b4a005c00b030205a400994590bee02541428efe801706042e985cb002617440b4861b035206943fb865d01a605b402881210c8a002a090c1a52b6e060cafe853d034501460d2861b0356024c2ab8f2b043e05c40b28e3f1c6e0144afe8121034607342918866835717dc7f1416d8ab2156c0b6820306e25194848416d8ab2156c7ab821f02da48e474741818026174406981ab0fee06042ad8559216106ae04a801301a6174476d85d1012a156478841a781b614f477841819fce155c7f6416982d2174404b809503023b2c7d987f70bee3ec20c0c181012e02543fb8ebf1d9215640d34181812e06040d38f9f012e15647d741a78026034a0c0c1690ba6004c069849103020adc48a88ed0a6614f447c41819092219429e8533109d05a604b80991c8a3e9c3fb8fa50026154c069c8ff01970adc42940c3834a05a2044c52512b9014e04a8099062a3bba012c8c9213621b2011c52d11d9004e0438296800758a4001400d9dd63c542c68f068007056c6ff801304ee022425291450cd615442b593a3001a046c0d2800300a6104c20790ef0c8e05f430793ea80070fac001851706c60e9c01b8513279e046c061809501320a9c2e585c5223a52446fd8edd1de63bdc11d82431dcd000e00180cb013602547848ed701a6380a006c0930cd615ac25293a303a2127432d80c3001a026c04c81b52bfa490c99d801f00460d8c96782a704c63cfc732905d0d62416a009c277011250ac6ff8013034e0604012841310b506061a58e250345004e1a5914507d6154414981ab2bfa490c99d80230026389433a40138196025c04d8fad1e4a3e740098e2e804b0604012821e85270f4404b809501323b0c76390ad0ba23b04767858d1d8a101c76642858cc209e643282b7122909de33593890113022443682b7107109362948942811319ac04a8099011210e429789ff128e213448f83b10e050226335808913fe0932044c0890cd6186c926424d812a026449c8935109224641d9870281130d2c04495210a623a3404b8099049a211c421886504b720fc31491da849b025c04c824d11920ac440540898696087c12d813102ee149c04488d484b7096c4798275856e213212dce250cd6260c95d81ab034e15b486d8ec6849b4d9410282b7101d08ae9988898843f1f9415b87d482b700440b9815b2ad21824553894f0a5e149c4a08959053a4c7a0dcc5e104be120a0b9c173105d0626839948f0dfd05ce159885e82b7056c0b980110a4a25620bbd327213505ce008896902ee29840b9417792e6224c04a809911ba426c392870120e6056442f41738a5a25020adc01112d103de14b800501ca006c07b8b0b057208aa07bc52d01ca006c14b80f70342056458a8ae1164e189431e87a10f3e1c8438b815b02e614c48378b2482e7039400d81a102b22b84312863d0f3e430c582916b1659056e2818625160a2bcc88d895f1d2e0d54458901b259a18ea0acc005052d053e5b38acb07ba2e5a0a4d0bf12be0ae43c440f7852e05240729129000a4aec79d80f713060eac096836f169e2ba44dc8cd915a9052600d80e5052e001495d8f3b07560dbc58741478bca14c4802807186a211746508070826b00bc14b40f781ca05dc5a140e5852e03dc07282692d02056409a83ab0a4a4c545db413583425a0444d861d06de2f242928bb70972386c35640f781ca5a045f340e581ca03dc95c82ea81ef03dc072801b299a09a414b815901620dcc3cf90c30f4e1a0c292857923f22a6c63c8bb281ef0a5cae1809c81cb0a5c15b94cd01ca06244378525013a2de2072d4cd056e329205dc5df08ae117c05d81f2816f18e402640af9aca17dc6b4408b8142028c07080e3122101e613b821a80630e5ca524005896e135c0439129021e001418f80ae800b043c018861d005e44a40a3808706a212dc3d2808b09aa4c1c2f0813901ce0014475863300f2560c4c28a62815f043c0179129028e021c1a884b70f4a022c26a80310bc204e407388d9019a3dd42dd919480f3043c1a884b70c3a18cc74881b905a500161908671290e00140578677029e1424737807914a902be1b88321025a39ac83380af02e63f2a057c077026a465c30f89de800b0dc419085e117ca00140728077026a03dc1b288d9015e41a2002c37117ca419c7358173000900c625b84d50272021c1a881470f4a44a4017810f0292442401888eb04b500c625b84d5075644a43d2808b027200c448e83972aaa184431991e703f216ec276854708f602da0a4c351003a096c1cb95550c222524ad7888e8117022c08481b0810f4aec8948983021e12dc31786b9072e04e41a881470f4a00bc30e81492d7209d412d892b26e21f340434147a252043c25b861d013e3dac4c1813f027206940a3862f257613c41cb8149007224ac329815a816f087c05b4147a252043c0a3831f0499051e4c18139013e04fc01485e12252043c7b5861d25761664142825f04ba0b4c01c8279028e54bc74a428593060d44149424d93060d440d2923f0c3a0d449838671021e47141c240b7826606146648cbf07d2093405b41b9a1ee15fc0dc41dd9dc609ea0a4c3511d6e27fc017c10f22523cd40a484b709ae04e495d83c307764a6413b802f1095))))) (q (q (q (ReplayFast.packedGroup 6 0x188c3208373144e341c8c38527012905967b18a3e82b713041cf966c82af04cc0728b2082a32ab468e41319886074c5b44003800645ba093c00320ed04860018150821b000cba2406b800601aa080c0030d4d03ae001941e81b7000c4a240d7800649e2069c0030e89006600180188197000c87e40c387621d9a052cb0913662cea04dd14900220c6204cced51561025ea8495031611025655980951a2e344cb3e8bb6812b2acc00882b9191501be9259342801b0d34337800c80a301440378a0a8113177c044406f8bbe00b44fb87fb00de18746338a210a4a2864044c42f253204340cd84b9036e0ef48e7857b1cc213e40fd81c280df00b44fb834f0bbe1fec50982970a4e19bc50c90d7222e067c217931f0a3614fc0e19021053a0714078405180a217844dd82b31341014e001810080a300b44fb852d0a5e28840528a12805b0ae44d040258aee070a006ceb7017e325a001c003001a1e841b98979106659f444c40138bbe10ac03785d4801b004c006800306f602da011c61705820b5c09690f507e220b2009c0050e42004c0298023126a014446980d7128e008c009805310fa000c5e680248047004c0299139012e080404a802d0046382c16e402d8402035c04480d7085e1c8489c877b05aa00b4300952325ad02562938721001a0dec04a40978a4e1c84006837b0846025649b83dd119e426c43a4025888e0092044c721001a025c04c822b10d1014e006827500a61bf400680950132022483982b11009022642488390a4e213c390909b14c2210a029c0890019004e009805281130adc42b40538a5e251a009c52f12a614bc390800d06f6025c04a80992662234c12683dd280e213409693c910f9003600180130c7a000c31088990006188431288c700a602240064093821e0a5a044c0030c4202c4471405382ee000c0098641025a1884266898312a5014684d887c805b222c84d88d6804b1c84011802d21360092016c72111a6426c01140258a4e2352009c00d00260094001801b0f421c8484d802d12aa1c8484d8003003644e41a788bd11ae44840ce850e805b149c29485251272235c4a38961068e19bc75640258006006c445402390fa149c43f40138006003400980232d020acc40240238f4200340098721004602c43d08025000a1c8484d88d3052e1c8484d852711aa000cab486090c0e238c670852f119d0096001800510fa149c43f82972ad21824303889919c214bc43a402380060414421909b1071004e3d087211116426c05888d6801b21b40068847012a026400987a10dfa036c139400d801a000c009879f2186245401285b306a6431c9748022804b004c3d087210049004e00183731229003643688a50026211c00689048027000c45286250c7a1e84390802507ba23e4293800511e5003604a80990311000e001817302b6004c1ee8003001a2562011c41d07a1004e001835102b6243c049809b012a23740068959130e0d5c0098941017e10bc1808efd18923b1a009c003000a14bc4a7400d8006149c002894e801704f414b400382b6000c00680130196004c006800b0a4a213c158881c8017002c0ce801314c20d2c30d802d0c620b24408802306860bbc1329407223a014402988230a5a205a029c61b012e026c72a86450cba172c727405186960922016c00b01260a5c0ce91fd069612e40ab87a50a9a244a011c2c90696024c04b809b033a3ea41a182650ba616ac4b8400d91fe002c006852511f1003647f8a610045002e029800d0016004c04b809900a2022418a802d26620d5c39087312126030c158885303b61f52061c82322561f3a016c097013200b44324089812e026c04c8fa9209e5164831835704f1014600982b710850036009800b01120034009800b0112014429882b710a6149496c884e8113025c464891511fe22941ad91c30e4e1eec292912d2b8e23e2028c2b7012e026412d88428017014400585310026025c02982b7108620e44978177025a0222029c013108e232404b809901d5002e00980d3002609e404c800b00a63f2406188c903b61f7c0908371113e0d6482b4121862a414a075c86d26ca036e102880e81870264029800b02d2025477a81a51e82030c4c188f301b60dc4452835b20ad036e101886d02621f92061c01300a605a404a809900163bd40d28fc9056e022604b809910a6211c421886503b6476c3ea8629040620fa029c01304f2014c08f853311aa14b421788ce80a7004c069801300a609e404b8099065a1c8439885330aaa14b41bf88ed085e23e2029c00b02d2014432f80c30026198406d808900a6211c1ab884281b70d641ad88c8811322941ab889e80a7004c06980530112203c1ab880a8113025404c8089119202440ed8ed28113025c04c8d8914ae21b2028c01310ca238c04b8099005b226452b8832801b0adc432400b82d2004c2e8800b001a034c028802d05c22bfc85c8561216900b60d485cb0c3619742e885d328b2190c3228121247200b406d80eb04c2003c7b38619024e02ec0118fe91fa2158483e402da15a4d64b1e802d0a32068a028c5d10016003404a8f150bee3c2a006c00b0ba617440b484770fee025478a8013215a0224789800d094e069c257400d812a0594203800d07a1002e2e980130ba242b40b4818100160144044c01301a6065c7ee816507a2) (ReplayFast.packedGroup 6 0x10412380ff1b9a01fc1c8868b0e8245ec1ec84731bd6167c6d581e727d1011e0a1802d0c36001c0d28a0f000e00b430e80271a7a3504145806d07de34fc1e3844508a210e46a18d2d08d6011c07c82710cfe06ee0de8d34804f001c32c861b0c3a195c1fe83f71b920f1c228824708720a0c6a98271243e057c01341a59a6e364c1fb8d96828701240a1861b1eb5050e6a48de907ca040632c86510cae001c0e9821500c20e1c14f408d846636d2024cbff1a9200b46cc82471b8e02346e786590ca2186c6c5838900921a4c385870704d20132024c0491bd1013e0dd8d3f009e34da046c61b21c6023420685ba811b00b46cc8dc71bae01be6a48041048e0a2c6c581bd00de11ac6ee96d7220a355a037cd4901fe01bc080402d840e00b2037c3f71bd101563038657156e1752016c22707d607ec10086590ca2186c30e865700aa101cb508d491bd2010c07f8143053e59c46d68245051239b4345868d0d26462434c870b034a4d0c0378119023609a46bb8d79057e05ac8be808d00590696b388dad0512091407f81a506f64ae415f41a5a31205e46bb96711b5a362c3ca82df048a03fc0af8e271b8e495c6bc81a512fa355c8a58db48287089c02a84072d9d0156113822b00aa106a07ecaf1042d0156113861b0c1216f402a81430d51015630d81fb0b7a162c10b82691186181c30286590ca2187432b80fd04a259c4977823702be16dc6b7829103de4e6c6b5847d00aa042c256856b06fa200c6b840fd8c3607ec2de858b042e09a411383eb0cb2194432b82431ac2356c02181db06360c7c1bd815f0712015407e8d5c83b70b7c17a81db1ab9090e30d81fb0b7a410c11386590ca2090c1918249237a0e22124c6090d51090e30d81fb0b7a162c11383eb0c121aa40af803f042e092416f82f50486076c6d1424984d21964328861b0cae0c6c1bd838901fa0e1c02a8daa848700fc16f82f50486076c6d54243807e133c30e82df06220bd417881db01ae36841be8d7c8457089c1f581fb0c36350469f8d49072216f46a3858b045634c4b6582378c3a05e4128422b842e196430e8657070e0f6c697874704a24bbc87f815f0522495c0d28d32844f3af40038d4903a637a210fc61d073211141e741fb83f6081c6db42158c3a1004920420780c6196430e8657042e14d410d83cf08a20a420fdc61b1a76010c6df85c10b7a101c1f5858b1b7236f40fd80011cda080e34587411fed07ee07f86590ca2195c15196711b820954239817125bd076e12282892e6239b20e9c3fd1b9d06ee02180411b2106e67b182968297186c0a541878c3a0a5a0aecde31a920574003418597822d7c5278bc511a22db20aec9f324c20fec6e7400d84b248fa003c15d001a0614003801116050616006861b267a00343358158800f0ae4003415d8566001a099c65313fd02ce05980b90b660b2458e9321203e0664014400d801a04cc0c2815d052e21c45c980a7185a149404e8b88830b00340c28133030e001cb3e8b9300ce2e3c2bb81b905662b220dcc5e1220e2a9c3048b870fea33846f64187801a061c0dc8b9316e6229c5b290c71bee0adc2f28531159240142d38071151d06e6006815d0265061e0068187001a061403b87a10ef606ec09941878266061c5c396810e1e3a6c58b41878266149caa487f52d021c3c74d8b1882bb59f40c340cd86ae125203ace0102d900365c8800d019a0014113400d80ea30c400680cd07ba033465a8527000a32b2066c00d150501d6664800d18d20d5c1b2815c801b003465e89310a4a14b414b8cb50112328a006cb91037230c409980cd000e170476a8209001a0acc58f400d8cde2a9c99e80751b7e3664188800c839b02c424241b981622fc42598cc906a624c40e68b1f000e085412b81b90aee407a0e6c2b3030d07161a882d8838703e413882be836f028405192a883570b3c87841a9974e149c5d841a784021172067c217019d068e62585271885066e52d8207014d065e4c18cb6831318e43be418380ee475a0bbd1a91c2505b6a07916b08ea0d6416187350e2a1a1c1bf946f221e040c0df80da81af31f45bb81811d6a3202033c5e70ae20b7c03b806727f651f486387a7082a1dfc34186e70b1e33c4232810701ad05a65ee8b77058605b40b48c7e82e70d2c44b416d82e631f40b68c61030232045ee86250342109c9ab8201190618f43cf90c302ee14c422e95dc83030a5cb14817397a629ea0b6cc7d02da3204641817318fe15dc0d08b772d022c1c1a88a7b2d12307c1ee825f06d214d492e4177a63644f42f2888923d105ce5ee86250c7a1e9c3bf90df14f505b60b68c7f228a0a5a0b6cc7d17ba2ddca888a7a82d329ec46d8c7c82a3431c3a885eb024101de31e862306e605a40878077169e2f24b408d2680ef05a495d83ab130604b4087863d0bfe17ec1b98077169616043c08715021e0b5c56c407782d219041b98151253244a403b968122ee04ca03bc0770a122e4a0a8c16902a20dcc0b680952aa25a042948cea82db4b3c7bb94a882af14242949129141905460b4810f06e605440b68169021e19041b985030a0e055c11b89bd01ca288a0b6c169021e18f43118373169e039469341698c7a188c320837302da05a4690416d852e0dcc0b680950a4e340c555967d175905b63208373230e3ddc50341698c7a)) (q (ReplayFast.packedGroup 6 0x1d6486a8d34808f195c32c821704fe14d430d861d048a36a46d685c10086057c1288d5d02e236aa021c58b0086368cb4e868b0e82165c1f28da48087187405f96d8807700ec02081ef0436017c031821704d247b4019802d004e186c02182451b5235446d18d5d1b5a4b2c22183fb077e22846d281710bee16746f54043804e01048f681ef0436018c10b82690066186c023403b808247b401381ef0436018c02f803b042e09a4019802d0c36010c023cd451a5a34fc2fb92cb1a92352c1df859d1a81010e32b845f0c3a010c6aa8dcb0d460fac07a40438b1617dc0218dcf1b463744456859d1b91010e2c581290d161a343a086990b2e4b2c6ab8d590b3a354a020c61b005a0114019858b004e196432b80470082351469c85f71bc235246a586ed0b82010c2ce874b07d60a0c024cd412c5e165cb6f40418066186c0168045008e162c01386590cae03fc0208da90bee36b46d785c1008616741f582831b4a4b1c34587412402165c6d396d71b450106019861b005a011402380410b16009c6f086e522f61a643458e6d07d601242e08de3015604a4b4c8dce808f162c01680271a6e36346ca88ad0bee364c6cc859d1b3501160228d37048a3632022c24705e5010e019858b0c3617041f58043005a162c2fb80451a6e36346cd88ad0b3a364a022c1070c36049407990c726360a2c23381cb01b634e4020810c808700b40138d451b52365407f824503ee3782019c02d004e186c30e85bd1a92378c6d680ff051209142fb8def02ba0fac01985d11bba010c6cc816f258e0b7c34996c90e160dec15f8269029606e451f4043842e47b41348d571c8e47843c540338c3616f46f182450bee37bc14480ff0cb2194430e86571b6a00cc0f580430402085c0228257157624f43c08715008e0b7c931972f007e057c128829e808f186c52896c906f6471c37940458c3616f46da80330c0e182c32b812b03060a949e6879f0f12455c38b947d05be36040c240438066196430d86571b3209ec108812502de013416f801a805b009c32c861b0cae088401685bd26f235246f180330086366413d8247024a28ec51c85f70529010e32c865703da03f2019c269042e36641358db4805b009c0198043009200b4013804700890126013861b07d617044f94047842e162c023859f1bc6375c6cc82472b61011e30d804d06f6085c2c580470bee366c12380411f7e3762023cde51ba636541468247008203bc34586930e821c2cb1781c31bb65b5c6aa40458c36010c01682170b16009c024859f0b82011c1f580451ba501264f98419000d011e027858b0c0e181430d85ad0b820fac2fb8dd91ba2366c2cb921d01dd010e01385a30b52378c2fb8dee805b009c01680339a92167c6a585f71a8900b6013802d1ba6375c2cf85f71bb100b62c580270cb2195c019859f1bc627cc003841905fe0a0c6cc96d7008203bc0168ddc806709a42c580270c0e181430d85ad0b820fac01980450bee374402185970e861d2c34c8695259603bc6ac82251b35011607f861b1bca372c146847325be049c0af8dbb063e0bbc17a8dc5038e35d2019c6590cae0bfc14196d7006636546ed80411eba03ba019c5f71b36377c02080ef005b487490040278c0a182401384790201009e013802d0c3600cc6f48d97080e03e42de403380de009c023802d0066016402a840d009e01141f5807d0d161d048bd808d07d6091c6f080491fee368a022c02d004e011c037803300b20154206804f07d601140fa918300fa1a2c3a08db91fee36da03ec2f701de35ea022c3eb008a1a2c03e83eb01df091c47040458cb2195c13d840d07d61d0404680451b623fdc6d9408d87d6364c7fb8d90808b0fac30d824701fe0a1c135807f0d261c2c15f837b008901561f58d99048e03fc020805480b300cc037802707d6011c016840708023664027824701fe015603f868b0d1a46248bd86991bc236b404682a11b32015408586eb1aad015605092b3121235dc07792571af100ce01383eb005a0484200804f00de101c6cc824701fe01fc349870b0d1a1a642c580470cb2194432b8387053e02ac02c803300a902ae6cc86590c36195c1418d57009a049451f8439015500ce07f8247006636b4144816f05be5b241bd82bf038609a4b2c8d568067182415095b9047a00cc177941d27d50486037802707d600b432c86510cae04846cc841b1bae091c07f8041070e084c14f8ddd00c2087a090c58b17fd040623d84ea80df011c30d8d490b7a009c30496cd0d5247bc69d4027805a186c2e08d491b3237a40808026809337846d240478092162c0168143008e0fac0378d371b32364c6cb840d009e3644101807d81fe186c736807d1b1a057c0b58d8f063e0bd46b6406f808e0fac0a180490b1601bc6a48d3d1a8210340368d3f0722069412081211a71069603780471a92103469f8049028635041f5858b034a34e4b9e8de0834b35042068d3f072201b469e83eb0b1604862cf8d4b08e60f648d281bb024234d2037c04707d6050c32c86510c3601040378dc3048e03fc03f86930e160e246c19199008901be02381a5081a01bc6e341a5808201240a1804707d6162c20d81a5048e03fc03f868b0e8245ec6f08da30b3e5c5c6e841a5872201041f5858b048e03fc03f868b0e820f6a07cc3eb0b1637a46a38dd5081a) (q (ReplayFast.packedGroup 6 0x14bc6148a6117f1008e00380450102008c00d802d00ab304c5118d0f1a0500b6010801b069e00b4508852f14120a5c337924c805b006c65b802d007e149c6008f51025a0a5c010801b18020d3c04387a10e4219bc0d7818b2386068c9db85df196500b600d80870f421e7c38b90c30e42143414b8551005a30041618f5100c604b4a038c42805b188400d80870f4244e40a694310a5e2f540cf8bf880470204022801b000e008c284819713ba04b430f4023804602340228eaf0cde006c01f852917f20d3c756402380360234a5b801b0102023401f8a1d010e1e8401185250e42347408f89572385008e00d804500aa0204046803f143a025409680870f4244e429289631a3a136c84b90f500460f147488173005a0d4c42e40959ea2006ca5b408d803602040228ca7143a021c3d091392936472c7a88bd50036302c0748162810f44ccb724081a252015404080450036021c57382b314bd021e010834f0c3e04b40da829718ce114caa3408180aa28fa03ec525007d0156029801b0c720154175807d063e28742308005000e0f1c253907a80fb44a4037c053052d017e293803e80ab014c02a94c5052d0156029801b0c7228742e0818880a70084ab440458042006c5278043014e149429682b3007e2e6c36c8ad2808700841a7866f260e493451f403f8042014c00380810086321c01f805f03020114247849318de3214335927b18424cf4584805516f1017e040805e808b02040218c8700de322401f8053000e01f40c083b30aee29f45bc8ed5010e30840228096810f010c0408a7d1daa3084615809680fb0204021803f010e4aec4c18b7916120eac10c406f807e0254040804300de01f43664081802200fa03ec3ab25760602037c053000e02541d986cc80bf010c5bc92bb000a260c1d58b09025a39346434053807e010c008805314fa0acc584810f01f5014e01f80430022321c04a88f717be18a402f826900de02fc03e8c890bce014c1d5944509161be41ad8ff9184101f602f806f017e0d4401f85b90aee108c9c9800d20b101be01f80110086321c0378c8518de124404a805f010e06041da86cd191216e45ef86290aee335c9c985e50be61be482c835b088e3082037c03f2c52017e01f8011012d01261a585e104be16cc0598c0f0501010e02f8081007e010c04a807d06b201bc0468dff0092122c313408d807a01ba040c03f00de19ac01e404986b20b0c0af85512a420124298946f22625024340871b02061dbc8b68de080fb00fc037807d1d1a00f203ec2b914b901be15b806f02b201f203fc505000d01f6010803f0c5e01bc1bd80a51676214404a81170a562cbc4c184b7257604b4030813919b21ccc5728af705920192037c06f06f6025a037d629007d010e03e806f167a025402180051965010e1a8803f0cd60b640218c4a80fb01bc0ac8b3c80df0acc557406986a633d2019c3570066502a022cb0d088d00fe01f8045190e0ae45574045807e01340228201084600140348209174501a654c852f1545011601f804516f2017e15c8a4a808b1c3c02f403f80be01bc04a803f008a28d4a668a4a808b008402f806f020a55a4536805f00de006c03b87a10e420254525807d232e08040968069241d00fe03f802100be01bc04a8105147e177c63380e5008a00fa03fc0212ad2056203ec05f012a292c4808a6c80df00840379569155e0acc59e406f80de312c03e80b118122cf4557805f012a188431e87a1227253445d8407d80de312c0588c091762017c04a86210c7a1e8489c946b088d01be5d88aaf00be02540378b3d040a2402037c09500be0dcc8cb89010f4204b4100872100d2425a01dc3730f421c847d5803b2cb9017e02f8cdd29ae001459f40638c520d6c73e91c30cca2cd4172405f9a22018c3c7807d00de4b5c2119445091617e42f290051296017c0f9811b03e101f61d5807d189a02645da407d985601bea6b8b3e80c72ed40208ab080b3382c1974055876637d2027c02124f5012638690c32bc245aa023c3b3000d0116b448af6808700843e1404184121f1a01fcacf01ca2ec201dc5e5018d00ce8639197120217b4025826b0dbd00b668c80e51685008601086590c3a070401d803300421814304917f004200b40be90c0807700cc01086510076104c2b681868077008432c861d038200840bd8dbe806700848798021005a429401086590c3a02b2016c187246200846c284131b7d009e1fc80068043186c022803b0066162c01680270cb2195c0208217208609a4578802103ca011c07f803f1b520a246c386e722f61c2434582bf06f601241f585c11bc500fe07f86570cb2085c57881e5004209a4821858b0ca21874027804306f6015403f8081007e057c0a08d5d053e02bc456859d1ac50156345869322f61c2c6c382bf050e3672021c04f000e186c32b8659042e2bc40f2802104fe14d4821858b00921a2c8bd8d8700025b4c021404f8c360fac2e091028093187403f8081007e057c0a096d0808f00ec32b86590082085c57881e504fe186c02280330b1600b40138d451a7217dc6c38d491a961bb42e0859d0e960fac0244045807600cc2c5802d004e196430d8657008a085c13f80471a8a35242e0804f00aa0f946a0405587560f4c20b404f87d614d430e8d3f2d3e5b5cb6c8d411a8e350c21c962f234a) (ReplayFast.packedGroup 6 0x5e1a5801680f701ec07c852f05722a8207cc2b9155501d61b9879f218601d43d540f3807e14a46598ba30a4e59f454b4089811200fc0798c91297e19bc2938d01257615b406580fa81e7022401f80f306f60132044c1011786022407f8c5717c60d9407c40ffaa9203fa07ccb49011232441588aba811302241bd80f88113346ca958975011254fa07ccc910cde0d3c08180a919d2154429780f882073244337834f0152048a080d53f19d214a4297803f01f303e468040ff9a3654fc53094be81e7001407940fd8a5200fa07dc52919d103e668d8d2909724ca4b30812d178603e438691cb18ae0d2c0ce88ef0356209207ccbc30e3e5524a43854118ae062c2fe95cf192103de0ce825f07ba5434884887710a903d61a8804c81e7149c68040ef8bc60172073c29b082e001a06dc17f238d008601081dc81a7008499e40838042020a065c02102a5031e0109306818700840f040b98042439a032c02100c902be01090fa815b008484f40ab80420e02054c021249902960108e8a813300844bb409780420c0a04ac0212c85024601090d8811b0084ac9408780424ec2040c0210239018e010882080bb0084883405580421972022c0210c3100ce01086372b5a1862011c02118cd00661b982f90c79000e01680f7000e008c31c8019000606841e38033008a0ecc2978527010200fa022c007005a00cc1b9879f21861e84390877b0342006402a8045010e2d6c5fa85e12c9e1c3c0e48201088e2f42022c639000e00b4001803306e61e7c38b87a1227200640d083c700460c8402a80f70aa20d6402280c3172a417c8fd954d0956123c836404586b21884a379121041e3174594930280670064016800303420f1c0118055193a19043d08721006630145d68cd52d021c3c2948b39040200fc2f0835107ba5a1c6234033a27214bc5fd8a0d28622e82001c01900aa001c016802302be0114096808d0342000c02e8063010d000e0d080f70aa20dcc3cf87ab21861cd401980870c3e04441ac940f051a2b3443c837f08ea0ad40df8002806703dc2a884fd0a5e018c7ea811108ea00ca046c0210032008c016800700aa011409d85e1026e039c134812d0342024431083730f421e7c3bd91390e42430c38b808d2242503c06185e506de052480292ff16de0b4c7d1408d834202345ad8bf505ae1804b274091805a068400c80550046001c02e808d18090176312863d0f4244e48909126808b00840af805d04d24cf44a583df2722062c05c80910c4a18f43d0879f0e421c5c74b809509fa14bc293814f007e01141ee8c3c812b02545d68c471d361c3a04ac6250c7a1e7c86187ab0222503c04a85310bca02a204ac075174502461a8808d16b63014387837304021e8422391390e4203345e8408d86a213f4320852f17ee3cbc3d08b5907ba44e439080cd179d017602e80870342018e27e852f00c64f62043d11116b50176312863d03421e843cf877b0e421c5c02e83b106de593c2c486010a5e14a401f940723d204c41719705217d0176312863d0f561e7c86187a10e421dec02e83b30a4e0dbc2c4803f280e021c565881916cd021e174816d165901765ca82e9164500ce312863d0f561cd43cf8717008a2b2c43993990ea2040c1548002803300b407b8019027a00ca00cc02d00ba0dcc3d081a100aa00640028063010e0adc565408786b20dcc3cf87170f4244e41748c5d224226bc0b08eaa80c72d641748ae08033001c016805d06e61e843bd83ad034201541d8836f2c9e162430085750a5200fc70e800506e61e84390862100c6021c17491ad041e3db441e89a7025e3aac284801902a1021e5618b5304d65622031c3730f561e7c38b90c30c420444147816d06b2503c1718ac501220ad4144824108ea14240a280ca80bb018c01f802d034218e40118321000e055c02e4063805a068407b89832576529c9674055805a001c011863900c6021caed832103420154aed805c80ab001402a4087800e00b401180d7076613f407b806303420f1c2978c772a920dc4844908a81030c84aa483712112417a031c023007e018c29380d680c700b400380230c72260c09e83210342001402a805da3a2230479086331ee9015628489f880674c0462994c722c623948b08e0f0c26353402e9243035e176c71a856904ca3f0a016c02d004602da016c0050046001c016803301ae324c27e806315de1ecc8a7853100a9018e2978c7314c2017a02ac5e50a4e00fc406852f18e500ce0af8033110e2d7c5e28ba706b213f4a3b93450f66453c3d08531037e11d43908103051a000c299803f26164c2440a8b6c806700cc05b40459ea20b0c312866328b63f541ac87b3116a11d414681bf02063d3406940338bc20d440228aef0066021c3d0879f0f5644e439090c3199e080413d824b250e2f5403a8c58806713f46818c43057200ca022c04509fa300474d8d80808b021c3cf87ab2186011460080751a0501161ee805e805b008c0038cb7005a2f140118007196e00b45af8023000e32dc016804500aa0adc56940558046001c65b802d16f901160118007196e00b45be8023000e32dc01680870f3e430ca07916b0bca14c48028071035100b6043879f0e2e1e8489c80550c4201140168c011976035a022c0870f561e7c86189dd00ea27d2016c0870f4244e40a6943117aa)))) (q (q (ReplayFast.packedGroup 6 0x15dc033822906925abc00b8019005a10b403580bd01de20b40e740678bc2019c1a680b900d7005c00c81350059019e00c801715de019c2f290c70036005c15c8c9280cf18cc2bb801900e6589c00b802d07ca16da00cc0670096019c00c810f01e5017e00b85291871006600c805f2d5e178416682cb0582185c03b87a12272006c02e806d01a614fc0ef806a80db005c15c8b7c80d7287c16b406780be019c16686170c6a02fc1a88423010606d2033c0670033017c16582c900ee1e8489c85770032024c0cd90bb085e01f2034c0171696534c5e2401980be0b2c30b8639052e00640d9804a80bf017c03485770c6a0114734808706a215dc0db808d017e108c0f881b503fa32842d28155046a3fe4796406980be15dc734829700cf177c31c80230099017e2bb80871cd203ca025c639147e0132024d2990005010e1b987a10e4244e448080db195100ee087804c8037006c00b925f003601f401d801b0aa203a201dc01b0aa20a5c00b8abd0076005c53880430f4244e4b3d40438036005c10e9129133900ee00b8a4e804b14c4258803e8037006c03b87a10e4244e400b8639149e0094540804d06a200ec54e8529007e2af406683dd14e100ee03b87a10e4244e400b80db017e3fe453840258086005c55a401b8036005c01280531569009600d8017156a005c0b2802c8037005c5278a5f002e2a0403a8abc803309b41754017802e00140124017803200942f0808b00be005c02580490036019c5ed803b14f1019e00c8017009200942f0808b06a2012c134806717f6189431e87a10f3e1dec390871700d230f40a489d92d0d01a607b8cde80cf006401285e10116017c1b9879f0e2e430c3d08721002e0124012801b0096422474e8df70bca14c4802806700e22fda033c0490036005c025908910ba18840128269029201ea00cc0170092009400d804b04d205a45fa8cd50c4a0dccab085e70f421e7c2f28cd10e421c5c44481491869005e01285e10116005c07b80fc802f14bc0338049003605a400c87a10f3e1c848618529007e01a400b8c0480d300942f086210392510c8688531034d019e024801b0a5e05a403d8bd080930124297806900ce012401285e1011601ac0258c1d00960ae4534406b804a017e07b805e80d301bc0124067804a1784033805d052d019e02480770f4244e402580670a5e2e848e382091541019e024852f004a012403b87a10e4244e40258527007e019c1a8806924ba092c5ba91cb10c64bd2034c201238e2dd2033c02500ee1e7c861806a809301242f2806c809301240258cd500ce33440128069186a01dc3d087212d1a092c0549287172902a60128049009601a461a8cd506ae01bc06b406d804a01240258069186a335449980770f3e430c3d3868304d255b4863944b0bf20a2c0e580eb2d122e52034ccd500ce334401285b300d22222024c04b00da0094b4980770f3e430c3d0877b009203dca49406d809601b4b3e95cd00ee1e8489c8721004a0a5c02980d700da59f41a880cd155501b60128077052e014c06b8529007e1e7c8618bad16d201aeab681472885012e265802480830d3c0544025816e006c03b87a10ef600942c483ab0b0615bc51f87a70d06010401f853d1c62444a020c0b7003628fc2ef80b100ee1e8489c85250046066a012c0b7003628fc02080770f3e430c3d386830f4244e47c280670162177c451804b215a5a2c01285e5007e14942fc944b0336122c29893188097010405b801b1f0a019c4518a3f0c42012c18885430872085c31c806b0412090441a806d0b824a644ad85010a4e00fc21781e311d101b610580770f3e430c3d386830b5e17942fc90c728960a2c3ba81070396119c91c867f1dd901ae51f85df011602c4b3191f91452053463c8a32809702dc00d8a3f008201dc3d0872122721e7c0358f850c42019c0589663114601b400082411452012c8e5406d816e006c03580b1215a28fc2ef8f85008201dc3cf90c30f4e1a0cb458a17004a17942d49055007e17e4a25907903d214dc143810708ce01b435f406b816e006c51f821700ee1e843bd86390b06403c2b785bd016201ac00090ad0b3e4cda035c0b7003618e410b900f0b7a01dc3d0877b0b0615d42b78589127a01043d3868305be08840bb806b1ffe1b943a780e50bca17442fc8e512015039631c955a80d701dc3d0877b127a0b7c11682ad0461012e02582df0002455c97a9287031604541a9806b060e15cc45f8603096a00fa020c0b7147e03942ef802280770b7c00d863901ea0b7c00d86250c72013431e82690bc21e843cf877b0e421c5c020832b01f2080449e814916fe00ec5c140f985be18e400d832b058e189431e879f0e2e1e8439085e106360dc4b438b8316aa0b8c11092188083189416f801b0c7a1e8403d804116c501eeb2d87a305be006c31c804d01f20d4403d40f985be18e41bd831b06e2189431e90850f4229d45b8811318b101ee16f863906f60c6c3dc86250b7a18f42c587ab00f603e407f80fb2c4e497207fc16d14ea082462c40fb85be0dec18d837116e229041ac921881f30b7c1bd83712012360413e407b8402360415c8a40802f0a5c03d80170f7e03e200bc29700f6005c1ac90c706b2179415c8df70a622034ae640f98c4a1a248e1401785be0d2c00e819d23fa005c2a2818f1f1d) (q (ReplayFast.packedGroup 6 0x4c31b84b712a200dc1ce83bb072e026404b85c70709004e001806b01b61b84069400180ea004c01e801b016200042de800b863e033a000c013003602c400b85df00020654045800b035a02d410b80eb063e0e1476f83390d81005e058831f0036005c058825300323cd4460401980260a5a00bc5bd019d004e00d80130ca6177c03a80b1004a12142bb88eb069617f449f801f027605e4aa280f7036222341b1817304ca00aa009c02300e9003e38c933b2631002e00d804d0036002c01185df0172003c894852f0919003e0e6800b852e006c042800b003600fa005c34b0202005c3d2834b0202014c0d5875f035d0006a36801b00b60d2c0d5808b001e037400c81b1035e16ac9d080d1047e007419f80ab0016034492d80010c1a00b418e84ec8003014492d85a501a203bc0768013008a00d409c8f8d007200047b98ba504ce4f9a01cc3e303fd004e014803900ca0e6c009401d81a2185c3088615005a0c74275401981ba006c1a5842b2741003e00d834b0032022c0d885ab003a1fdc00780b5021216c41cf839901cd00063ce800100ae16347e68f7e801f0d2c0d5800f018203e416880ba803b0d2c00d808b0b5606c400c801d022603641b381d501822cc40b980f70e7d00761a5808b035e16ac0d5801d0b4a016c4888335069616ac0d781ab0116015408c80ad0e7e1834277405580ca00a4319873e803b0d2c04581b1035e16ac00e80d903560cfc1c2861505a23a14061873e803b006c045805b01e2030407c88550c2a0b44416873f018a07640a040198032028c06a80df01c2038c00e8111004622ba00cc34b00aa016c00c810702220434244921080b70d2c131834306821854a50401980a60d2c0d581b1035e16ac448882d00720d0c00c80fd0232059c6a781d7021a014408485d30102088c11c405381fe0414086403f8a4a023200dc15900a600fc0ca819900f2006c03885e1003a480c02d4079800a4f340ac803f0592040402980bd0f7208bc2f2852700f2035ca078092817b1c4402e82c128d2111a01fc00503e200fc29480bc807f046c07d803e82370564029868480b7016c3fe40bd8a4e02f2088c101022100b607680dd01c6121a012c05301e6000c077857101d6009433482b300850096001802d235e0092039c07305ad042e081856a81e717f4096801f869e19bc1c495f32a8e042c3378eb1069e06bc0e8805311d62154079849f2676007c7cc40f3abe6551c085866f1d6212ac2298022810f03cc04340078c9e014400390dd1ce227ec8404007a0fe193c02890810ad23e0c00384e520f1001e1f98006822f0fec00341158926001a089c50d0a9d00fe28e803e8223147c01f410d8a4200fa083c433007d041621a803e8207150401f4101833a00fa07fc4c5007d03f6263803e81f712fc01f40f9868e07e2034c4c900d103de31983a0818b12ec89140c3918a030a05fc15b0749017606280f700ba179400180bf085e4e7c0c683ab091617e43c7877b0852162202ec35101ee034c2f08301016e14b4053805d01520ae401240f7800a00fc293809c818b02dc002852f01390226062808280e70b14161807280fb01f429780788007000c04440f580063eda067c003019d014600180508193000c06440f380061342077c00304ad03ae001812481d3000c1f440e580062f9206dc0032c8d034e0018894819b000c61340bd8006334a05cc003165502de0018b9e8167000c63a40a980062e0204ec0031755024e0018c02811b000c5a2408780062d42042c00310c1020e0018c0c80fb000c677407b8006348a03cc0031a1101de0018c3a80e7000c5eb406d80063112035c00311bd017e0018bca8097000c539404980062a7a021c00315ad00b60018a3c804b000c528402180062aa200dc33928b10066ab7803e802f12e401f400d85920112001c003002e00b400c801b03061e8489c8721004201b40068025007e010c62c91cb025a4ca479340438006006c00b804305723092021c02d06a2006400b91c7019a080464793fb0a621172012c01903061e7c8618003002e017c2948ceb19ce55dc639400d86a202fc211800d1932086a010c01903061e7c86187a70d061e8489c802d0006005c02980210092012c0218c55004a047a025c019002e029c5e080258bce4fecb33802480931c8489c802d0006005c62c80db17890086001801705d608040108c59238e2f12010c02d00a6000c00c80170092012c02180208097029c7448bc0809300b400180171872010c5cd400d8bc215fc802825d001a04aa016c639005a013402585df009201a2016c04b0bbe00b431c804d00d3008c14b402d8c72013403b87a12272000c51f85df005a022c011809d00fa066a001c01900d201ec31c85bd00e6000c00d8079042e012c2ef804f0116594472a831f070602140b3817300d62cc45a0896b0be901eeb13823b145659ca03cc63900eb0134039c25f0bc2022c07b84472736016c03c406980d201c61a5969700e5000e1a580032d2e01c4039c0b31ff101c60018069816202da033c525014d00b600d80172532000c0588069178a0b1462c4021823e31547448c3880330064010804a8033005c00c802d004218e4033849f2a8e0132035c5df097a0ee40b94067802e00640c8802c8043019c12f85770452407c1a485e10c6601ac7fe802080d7) (ReplayFast.packedGroup 5 0xe0088001800a0004003809d00d214bc2ef80b680030004037800680030004003800301e60a5a001c007000600240204003800e0d3c0098297002a00348e585ab00061c34007807d0612430c25985310bf650b2009c18b000e0a5c00a835f29d1001e00980070a5e0ae40104013800e004c15c8048800f035c0098006802b01b4297807680270134009805d00b208048e3870d0e3e07c40c587f925e9004e00080cd0572012a006c0210a5e0122005c005052d00263378296800f14bc0594005800a085c00291290012002c009800d0916001caa3801b002e000c25b80150756136409691af0ae20064077401b822a023200cc633001201440058013001a122c0039547002e03a400184b705d246bc72686c50f6e15bc013811702ea39a4000834f0abe4fcc02085df05a6020c08f807b26e60d6c1374017822a029a003d129000a001c4c14015822a0062003d515001a002419092bb0002004c2458003001612dc0968115002e001c07283710b7618cc35c81931d01004e00a80130012002c006800522520074aab92bb0196114486e8fdd069e014400081b524b208e447880ab0036299200ec009000a013200ac009003a001400a80a9056e010a00ac00925760eac4c1812d00162304001800d225200041298073002a03ba00ec0132252002c004800d094e23041298024802744a4004800d063e004a00dc0c90006021c10680f506b6017a009c01320fd006605380890119004e00485c10017003479d8009005e16f4004800d2252002a004c9830c5e00340099129049e4aec018800d0c5e44a41278013002212dc48e966100320c6404d808f0f2e194c04a85bf115602bc2d1882d000a0dc467f800914aa419c804807f14b5006600691290cd6026a009d1290c5e0044006824f2576100c18c8796801b043c00980110032003442c89070562209a006c983257604e4030802900264aec31b8983096e003400f40198032260c0098637096e15bc00692bb003645243c2801f0066028405181930bb9006e31b84b7003215bc00680132576260cb5c801e8033043c10b80191306004c95d8061075612dc00d8139003a007e09c80610c6e043c25b8951005247e405f83bb0266029200ec0292921006e096809f0146043400d80668033004c95d86370cd64f5489b8019211a171a00cc10f002619ac10b898302724aec31b8c5f00c20eac008812d096e4a6402793ab0032027c05080e12546006c41d886f10d623ec44d401b87aa46bc4004019877a21140314013802600ea00bc08d1c9a029a009d2bb021e00041d58013130604fc09c8017077a254200bc983027204fc08780010756))) (q (ReplayFast.packedGroup 2 0x291a009d23b00050046008810a800f004c0034001aa420002009c6450001004633580008007000c06b400f800a0a5c42d8000801b149c08140098012248c55e8a53001a2ae400295d2801b0004335804f012229d47c282c505aa1c4c3b9800515561b8449e8047246e2b02004c0051555001e00091370015) (q (ReplayFast.packedGroup 1 0x3c00380150012005c1a480c6802f001404895cc802b0014524852f002900260028009002e149c2948003038a2a5a00bc005052e001c08540158122) (ReplayFast.packedGroup 0 0x1c15c800b000200140068002800f0014003852700220a5a003c0050026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35117 : (runProg 6 (evenMask 217) (s35117,get4 s35117 0) p35117).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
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
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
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
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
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
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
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
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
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
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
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
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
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
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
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
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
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
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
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
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h52 h56 h64 h78 h80 h84 h90 h107 h108 h114 h117 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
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
  have u88 := (R u24 Z1182 24)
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
  have good : Claims4 f s35117 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4124 u84 84),Z7503,(R u1 Z3 1)⟩,⟨Z864,Z4842,Z864,Z864⟩,⟨Z1845,(R Z5467 u114 114),Z1845,Z1845⟩,⟨(R u57 Z2946 57),Z6724,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z166,(R Z4284 u90 90),(R (R (R Z7764 u28 28) u52 52) u108 108),Z166⟩,⟨Z1127,(R (R Z5121 u84 84) u114 114),Z1127,Z1127⟩,⟨(R u71 Z2018 71),Z5615,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3333,(R Z6859 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z341 7),Z4444,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1385,(R Z5234 u127 127),Z1385,Z1385⟩,⟨Z2258,(R Z5777 u114 114),Z2258,Z2258⟩,⟨Z3531,(R Z7005 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4706 u127 127),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1633,(R Z5350 u90 90),Z1633,Z1633⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6318 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3783,(R (R Z7253 u28 28) u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4162 u84 84),(R Z7561 u108 108),(R u65 Z22 65)⟩,⟨Z917,Z4887,Z917,Z917⟩,⟨Z1893,Z5513,Z1893,Z1893⟩,⟨(R u57 Z3019 57),(R Z6754 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4316,(R Z7812 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5147 u84 84) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2069,Z5658,Z2069,Z2069⟩,⟨Z3380,Z6889,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z424 65),Z4482,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1445 u84 84),(R Z5257 u127 127),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5846 u127 127),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3591,(R Z7049 u108 108),Z3591,Z3591⟩⟩,⟨⟨Z644,(R Z4766 u84 84),Z644,Z644⟩,⟨(R u65 Z1700 65),(R (R Z5372 u90 90) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2647,Z6414,Z2647,Z2647⟩,⟨Z3859,(R Z7322 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4197,Z7613,(R u1 Z38 1)⟩,⟨(R u24 Z971 24),(R (R Z5074 u84 84) u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u46 Z1933 46),Z5544,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6789 u80 80) u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z296,Z4362,Z296,Z296⟩,⟨Z1235,(R (R Z5186 u84 84) u127 127),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5693 u114 114),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3428,Z6919,Z3428,Z3428⟩⟩,⟨⟨(R Z490 u90 90),Z4547,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1497 u125 125),(R Z5292 u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 Z2428 107),Z6002,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3642,Z7115,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z716 7),(R Z4785 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1751,(R (R Z5403 u90 90) u114 114),Z1751,Z1751⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6566 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3907,(R Z7418 u80 80),Z3907,Z3907⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4248,(R Z7734 u28 28),(R u65 Z70 65)⟩,⟨(R u117 Z1062 117),(R Z5100 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1977,Z5588,Z1977,Z1977⟩,⟨Z3231,(R Z6814 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z325 71),(R Z4418 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,Z5211,Z1358,Z1358⟩,⟨(R u107 Z2230 107),(R Z5732 u114 114),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3495,Z6950,Z3495,Z3495⟩⟩,⟨⟨Z547,(R Z4651 u114 114),Z547,Z547⟩,⟨Z1574,(R (R Z5326 u90 90) u127 127),Z1574,Z1574⟩,⟨Z2472,Z6138,Z2472,Z2472⟩,⟨Z3713,(R Z7188 u80 80),Z3713,Z3713⟩⟩,⟨⟨(R Z782 u14 14),Z4813,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u107 Z1793 107),Z5436,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6678,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨Z3997,(R (R Z7472 u52 52) u80 80),Z3997,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4131 u84 84),(R Z7522 u28 28),(R u1 Z7 1)⟩,⟨Z879,(R Z4853 u114 114),Z879,Z879⟩,⟨Z1851,(R Z5482 u114 114),Z1851,Z1851⟩,⟨(R u121 Z2952 121),(R Z6733 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4290 u90 90) u114 114),Z7771,(R Z188 u84 84)⟩,⟨(R u24 (R u7 Z1135 7) 24),(R Z5128 u84 84),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R u71 Z2023 71),Z5627,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3341,(R Z6865 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z361 71),Z4450,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1390,Z5239,Z1390,Z1390⟩,⟨Z2262,(R Z5788 u127 127),Z2262,Z2262⟩,⟨Z3547,(R Z7023 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4751 u84 84),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5355 u90 90),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6338 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3823,(R Z7261 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4170 u84 84),(R Z7589 u28 28),(R u65 Z26 65)⟩,⟨Z938,(R (R Z5057 u84 84) u90 90),Z938,Z938⟩,⟨Z1899,Z5521,Z1899,Z1899⟩,⟨(R u57 Z3031 57),Z6759,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z269 u14 14),Z4323,(R (R Z7828 u52 52) u108 108),(R Z269 u14 14)⟩,⟨(R u24 Z1184 24),(R Z5155 u84 84),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2078,Z5665,Z2078,Z2078⟩,⟨Z3386,Z6894,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z431 65),(R Z4492 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5262 u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5862 u114 114) u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3608,(R Z7075 u80 80),Z3608,Z3608⟩⟩,⟨⟨(R u78 Z686 78),Z4770,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1706,(R Z5377 u90 90),Z1706,Z1706⟩,⟨Z2658,Z6430,Z2658,Z2658⟩,⟨Z3863,(R Z7356 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4211,(R Z7627 u108 108),(R u1 Z42 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5078 u84 84) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1954,Z5559,Z1954,Z1954⟩,⟨Z3119,(R Z6796 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z306 7),Z4371,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1274 121),(R Z5196 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,(R Z5707 u127 127),Z2136,Z2136⟩,⟨Z3443,(R Z6928 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R Z515 u43 43),Z4570,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 Z1535 126),(R Z5301 u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2434 107),(R Z6022 u52 52),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3649,(R Z7143 u52 52),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z723 7),(R Z4789 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1760,(R (R Z5411 u90 90) u127 127),Z1760,Z1760⟩,⟨(R u117 Z2752 117),Z6602,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨(R Z3971 u127 127),(R Z7431 u80 80),(R Z3971 u127 127),(R Z3971 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4259 u90 90),(R (R Z7739 u28 28) u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z5104 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z5596,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6827 u52 52),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4422,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1368,Z5217,Z1368,Z1368⟩,⟨(R u107 Z2235 107),(R Z5741 u114 114),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3503,(R Z6961 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z553,Z4667,Z553,Z553⟩,⟨Z1585,(R Z5330 u90 90),Z1585,Z1585⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z6166,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3732,(R Z7197 u80 80),Z3732,Z3732⟩⟩,⟨⟨(R u1 Z817 1),Z4821,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,Z5444,Z1814,Z1814⟩,⟨(R u56 Z2831 56),(R (R Z6694 u52 52) u108 108),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z4006,(R (R Z7483 u80 80) u108 108),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4142 u84 84),Z7531,(R u1 Z14 1)⟩,⟨Z885,(R Z4862 u114 114),Z885,Z885⟩,⟨Z1860,(R Z5497 u114 114),Z1860,Z1860⟩,⟨(R u121 Z2957 121),Z6740,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4306 u90 90),(R Z7787 u108 108),(R Z192 u84 84)⟩,⟨(R u7 Z1143 7),(R Z5133 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2044 56),(R Z5641 u114 114),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3355,(R Z6876 u52 52),Z3355,Z3355⟩⟩,⟨⟨Z387,Z4464,Z387,Z387⟩,⟨Z1426,Z5245,Z1426,Z1426⟩,⟨Z2310,(R Z5826 u114 114),Z2310,Z2310⟩,⟨Z3566,(R Z7033 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R Z621 u14 14),(R Z4755 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u1 Z1663 1),(R Z5361 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u52 52),Z6370,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3828,Z7273,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4186 u84 84) u127 127),(R (R Z7593 u28 28) u108 108),(R u65 Z30 65)⟩,⟨Z943,(R Z5062 u84 84),Z943,Z943⟩,⟨(R u117 Z1909 117),Z5530,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z3048 121),(R Z6779 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z286,Z4332,(R Z7845 u108 108),Z286⟩,⟨(R u24 Z1193 24),(R Z5170 u84 84),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R Z2082 u120 120),(R Z5681 u114 114),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3413,Z6898,Z3413,Z3413⟩⟩,⟨⟨Z456,Z4508,Z456,Z456⟩,⟨Z1475,Z5270,Z1475,Z1475⟩,⟨Z2401,Z5962,Z2401,Z2401⟩,⟨Z3615,Z7082,Z3615,Z3615⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4774,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1724,(R (R Z5391 u90 90) u114 114),Z1724,Z1724⟩,⟨Z2662,Z6462,Z2662,Z2662⟩,⟨Z3875,Z7389,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4224,(R (R Z7648 u28 28) u108 108),(R u65 Z62 65)⟩,⟨(R Z1047 u53 53),(R (R Z5086 u84 84) u90 90),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1963,Z5570,Z1963,Z1963⟩,⟨(R u126 Z3200 126),Z6801,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4382,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1280 121),(R Z5201 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2160 u58 58),Z5712,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3469,(R Z6933 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u107 Z523 107),(R Z4586 u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5312 u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2454,Z6050,Z2454,Z2454⟩,⟨Z3665,(R Z7154 u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z746 71),(R Z4794 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1764 u114 114),Z5421,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u117 Z2761 117),Z6626,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨(R Z3980 u84 84),(R (R Z7450 u28 28) u80 80),(R Z3980 u84 84),(R Z3980 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4268 u90 90),(R Z7747 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u24 Z1088 24),(R (R Z5109 u84 84) u114 114),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u7 Z1995 7),Z5601,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6846 u28 28) u52 52),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z333 71),Z4430,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1373,Z5223,Z1373,Z1373⟩,⟨(R (R u107 Z2239 107) u108 108),Z5761,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3517,Z6973,Z3517,Z3517⟩⟩,⟨⟨Z561,(R Z4686 u114 114),Z561,Z561⟩,⟨(R Z1601 u127 127),(R (R Z5339 u90 90) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u57 Z2509 57),Z6198,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3756,Z7202,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z845 65),Z4830,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,Z5452,Z1822,Z1822⟩,⟨(R u117 Z2863 117),Z6713,(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨Z4022,(R (R Z7488 u52 52) u80 80),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4150 u84 84),(R Z7537 u52 52),(R u1 Z18 1)⟩,⟨(R (R Z913 u84 84) u114 114),Z4881,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1867,(R Z5508 u127 127),Z1867,Z1867⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6749 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4311 u90 90) u127 127),(R Z7799 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5140 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2057,Z5653,Z2057,Z2057⟩,⟨Z3373,Z6885,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z415 65),Z4471,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5250,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2339,(R Z5838 u114 114),Z2339,Z2339⟩,⟨Z3574,Z7039,Z3574,Z3574⟩⟩,⟨⟨(R u78 Z631 78),(R Z4760 u84 84),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1692 65),(R Z5366 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2643,(R Z6394 u52 52),Z2643,Z2643⟩,⟨Z3835,(R Z7287 u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4191 u90 90),(R Z7601 u108 108),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R (R Z5067 u84 84) u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,(R Z5536 u114 114),Z1924,Z1924⟩,⟨Z3071,(R Z6784 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u78 Z290 78),Z4344,(R (R Z7851 u52 52) u108 108),(R u78 Z290 78)⟩,⟨(R u56 (R u24 Z1200 24) 56),(R (R Z5177 u84 84) u127 127),(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨(R u121 Z2115 121),(R Z5687 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3422,Z6904,Z3422,Z3422⟩⟩,⟨⟨(R u78 Z473 78),(R Z4531 u114 114),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1487,(R Z5276 u127 127),Z1487,Z1487⟩,⟨(R Z2423 u43 43),Z5978,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3633,Z7098,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z707 7),Z4779,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1739,(R (R Z5397 u90 90) u114 114),Z1739,Z1739⟩,⟨Z2700,(R Z6542 u28 28),Z2700,Z2700⟩,⟨Z3883,(R (R Z7407 u80 80) u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4232 u114 114),Z7660,(R u65 Z66 65)⟩,⟨(R u117 Z1053 117),(R Z5090 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1972 u110 110),(R (R Z5576 u114 114) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z3206 126),(R Z6808 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4403,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5207 u90 90) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2187 u110 110),(R Z5726 u114 114),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3473,(R (R Z6942 u80 80) u108 108),Z3473,Z3473⟩⟩,⟨⟨(R u107 Z535 107),Z4643,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1560,(R Z5316 u90 90),Z1560,Z1560⟩,⟨Z2461,Z6098,Z2461,Z2461⟩,⟨Z3691,(R Z7165 u52 52),Z3691,Z3691⟩⟩,⟨⟨(R Z754 u80 80),Z4800,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1788,Z5431,Z1788,Z1788⟩,⟨(R (R u117 Z2769 117) u125 125),Z6650,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨(R Z3987 u90 90),(R (R Z7459 u52 52) u80 80),(R Z3987 u90 90),(R Z3987 u90 90)⟩⟩⟩,⟨⟨⟨Z161,(R Z4273 u90 90),(R (R Z7752 u28 28) u52 52),Z161⟩,⟨(R Z1123 u88 88),(R Z5116 u84 84),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u71 Z2010 71),Z5609,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3322,(R Z6854 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),Z4439,(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨Z1378,Z5228,Z1378,Z1378⟩,⟨Z2254,(R Z5767 u127 127),Z2254,Z2254⟩,⟨Z3524,(R Z6992 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z575,(R (R Z4691 u114 114) u127 127),Z575,Z575⟩,⟨(R Z1605 u127 127),(R Z5344 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2547 121),(R Z6286 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3775,(R Z7217 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z853 65),(R Z4837 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1829,(R Z5458 u114 114),Z1829,Z1829⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6718,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨Z4042,Z7495,Z4042,Z4042⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4126 u84 84) u90 90),Z7504,(R u1 Z4 1)⟩,⟨Z873,(R Z4843 u114 114),Z873,Z873⟩,⟨Z1847,Z5471,Z1847,Z1847⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6725,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z180,(R Z4286 u90 90),(R (R Z7766 u28 28) u52 52),Z180⟩,⟨(R Z1128 u88 88),(R Z5125 u84 84),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u71 Z2019 71),(R Z5616 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3335,(R Z6861 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R Z4446 u114 114),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨Z1386,Z5235,Z1386,Z1386⟩,⟨Z2259,(R (R Z5778 u114 114) u127 127),Z2259,Z2259⟩,⟨Z3534,(R Z7007 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4707 u127 127),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1639,(R (R Z5351 u90 90) u127 127),Z1639,Z1639⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6322 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3784,(R (R Z7255 u28 28) u52 52),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4163 u84 84),(R (R Z7562 u52 52) u108 108),(R u65 Z23 65)⟩,⟨Z924,(R (R Z4893 u114 114) u127 127),Z924,Z924⟩,⟨(R Z1894 u53 53),Z5514,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z3020 57),Z6755,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4318,(R (R Z7813 u52 52) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5149 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2071,Z5661,Z2071,Z2071⟩,⟨Z3382,(R Z6891 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z427 65),Z4483,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5258,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2347 u125 125),(R Z5852 u127 127),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3593,(R Z7051 u52 52),Z3593,Z3593⟩⟩,⟨⟨Z651,(R (R Z4767 u84 84) u127 127),Z651,Z651⟩,⟨(R u65 Z1701 65),(R Z5374 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2649,Z6418,Z2649,Z2649⟩,⟨Z3860,Z7326,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4199,(R Z7614 u108 108),(R u1 Z39 1)⟩,⟨Z973,(R (R Z5075 u84 84) u90 90),Z973,Z973⟩,⟨Z1937,(R Z5545 u114 114),Z1937,Z1937⟩,⟨Z3102,(R (R Z6791 u52 52) u80 80),Z3102,Z3102⟩⟩,⟨⟨(R u7 Z302 7),Z4364,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1239 57),(R Z5193 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5696 u114 114),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3430,Z6920,Z3430,Z3430⟩⟩,⟨⟨Z493,Z4559,Z493,Z493⟩,⟨(R Z1498 u125 125),Z5293,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2429,Z6006,Z2429,Z2429⟩,⟨Z3644,(R Z7128 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z719 7),(R Z4786 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1753,(R (R Z5406 u90 90) u114 114),Z1753,Z1753⟩,⟨(R u117 Z2746 117),Z6574,(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3923,(R (R Z7419 u80 80) u108 108),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4250 u127 127),(R Z7735 u28 28),(R u65 Z71 65)⟩,⟨(R u117 Z1064 117),(R (R Z5101 u84 84) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1981 7),Z5590,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6816 u52 52),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4419 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1363 u28 28),Z5212,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2232 107),Z5736,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3498,Z6953,Z3498,Z3498⟩⟩,⟨⟨Z548,(R Z4652 u114 114),Z548,Z548⟩,⟨Z1580,(R Z5327 u90 90),Z1580,Z1580⟩,⟨(R Z2479 u64 64),Z6142,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3725,(R (R Z7192 u28 28) u80 80),Z3725,Z3725⟩⟩,⟨⟨Z783,Z4815,Z783,Z783⟩,⟨(R u107 Z1796 107),(R Z5437 u114 114),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u126 Z2818 126),(R Z6682 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3998,(R (R Z7479 u80 80) u108 108),Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4135 u84 84),(R Z7525 u28 28),(R u1 Z9 1)⟩,⟨Z880,Z4857,Z880,Z880⟩,⟨Z1854,(R Z5488 u114 114),Z1854,Z1854⟩,⟨(R u121 Z2953 121),Z6734,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z189,(R (R Z4291 u90 90) u114 114),(R Z7772 u108 108),Z189⟩,⟨(R u24 (R u7 Z1137 7) 24),(R Z5130 u84 84),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨Z2030,(R Z5631 u127 127),Z2030,Z2030⟩,⟨Z3351,(R Z6867 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z364 71),Z4451,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1391,Z5240,Z1391,Z1391⟩,⟨(R Z2264 u43 43),(R Z5817 u114 114),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3550,Z7028,Z3550,Z3550⟩⟩,⟨⟨Z599,(R (R Z4752 u84 84) u90 90),Z599,Z599⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5356 u90 90),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2613,(R (R Z6342 u52 52) u80 80),Z2613,Z2613⟩,⟨Z3824,(R Z7263 u52 52),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4171 u84 84),(R Z7590 u28 28),(R u65 Z27 65)⟩,⟨Z940,(R Z5059 u84 84),Z940,Z940⟩,⟨(R u117 Z1900 117),Z5522,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z3033 57),(R Z6760 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z270,Z4324,(R Z7837 u108 108),Z270⟩,⟨(R u24 Z1187 24),(R (R Z5156 u84 84) u127 127),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2079 u120 120),(R Z5666 u114 114),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3388,Z6895,Z3388,Z3388⟩⟩,⟨⟨Z436,Z4494,Z436,Z436⟩,⟨(R (R Z1470 u30 30) u61 61),Z5266,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5868 u127 127),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3609,(R Z7077 u80 80),Z3609,Z3609⟩⟩,⟨⟨(R u78 Z695 78),Z4771,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1712,(R Z5380 u90 90),Z1712,Z1712⟩,⟨Z2659,(R Z6434 u108 108),Z2659,Z2659⟩,⟨Z3864,(R (R Z7358 u28 28) u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4214,(R (R Z7628 u52 52) u108 108),(R u1 Z43 1)⟩,⟨Z1023,(R (R Z5080 u84 84) u90 90),Z1023,Z1023⟩,⟨Z1957,(R Z5560 u114 114),Z1957,Z1957⟩,⟨(R Z3120 u108 108),Z6798,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z308 7),Z4372,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1276 121),(R Z5197 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2147 46),Z5709,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3445,Z6929,Z3445,Z3445⟩⟩,⟨⟨(R Z517 u43 43),Z4571,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R (R Z5302 u114 114) u127 127),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u107 Z2438 107),Z6026,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3651,Z7145,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z725 7),(R Z4791 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1761 u114 114),(R (R Z5417 u90 90) u127 127),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2755 117),Z6610,(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨(R Z3977 u84 84),(R (R Z7444 u28 28) u80 80),(R Z3977 u84 84),(R Z3977 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4260 u90 90),(R Z7740 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u24 Z1077 24),(R Z5105 u84 84),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u7 Z1990 7),(R Z5597 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3302 126),(R Z6839 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4424,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1369,Z5220,Z1369,Z1369⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z5742 u114 114) u127 127),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3505,Z6968,Z3505,Z3505⟩⟩,⟨⟨Z555,(R Z4670 u127 127),Z555,Z555⟩,⟨Z1590,(R Z5333 u90 90),Z1590,Z1590⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z6174 u80 80),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3750,(R (R Z7198 u80 80) u108 108),Z3750,Z3750⟩⟩,⟨⟨(R u1 Z823 1),Z4824,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,Z5446,Z1818,Z1818⟩,⟨(R u56 Z2833 56),(R Z6698 u108 108),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z4010,(R (R (R Z7484 u52 52) u80 80) u108 108),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4144 u84 84),Z7532,(R u1 Z15 1)⟩,⟨Z887,Z4866,Z887,Z887⟩,⟨Z1863,(R (R Z5498 u114 114) u127 127),Z1863,Z1863⟩,⟨(R u121 Z2961 121),Z6741,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z194,(R Z4307 u90 90),(R Z7791 u108 108),Z194⟩,⟨(R u7 Z1145 7),(R Z5136 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2047 56),(R (R Z5642 u114 114) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3357,Z6877,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z389 1),(R Z4466 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1427,(R Z5246 u127 127),Z1427,Z1427⟩,⟨Z2332,(R (R Z5827 u114 114) u127 127),Z2332,Z2332⟩,⟨Z3568,(R Z7034 u52 52),Z3568,Z3568⟩⟩,⟨⟨Z625,(R Z4756 u84 84),Z625,Z625⟩,⟨(R u1 Z1666 1),(R (R Z5362 u90 90) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2637 u52 52),Z6374,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3829,(R Z7274 u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4187 u84 84) u127 127),(R Z7594 u28 28),(R u65 Z31 65)⟩,⟨Z956,(R Z5063 u84 84),Z956,Z956⟩,⟨(R u117 Z1911 117),(R Z5531 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6780 u80 80),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u78 Z287 78),Z4338,(R Z7846 u52 52),(R u78 Z287 78)⟩,⟨(R u56 (R u24 Z1195 24) 56),(R (R Z5171 u84 84) u127 127),(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,⟨Z2083,Z5682,Z2083,Z2083⟩,⟨Z3415,(R Z6899 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R Z461 u14 14),Z4513,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1476,(R Z5271 u114 114),Z1476,Z1476⟩,⟨Z2404,Z5966,Z2404,Z2404⟩,⟨Z3616,Z7086,Z3616,Z3616⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4776,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1726,(R Z5392 u90 90),Z1726,Z1726⟩,⟨Z2663,Z6466,Z2663,Z2663⟩,⟨Z3880,Z7396,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4227,(R Z7649 u28 28),(R u65 Z63 65)⟩,⟨(R Z1048 u53 53),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1966,(R Z5571 u127 127),Z1966,Z1966⟩,⟨(R u126 Z3201 126),(R Z6802 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4383,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1282 u90 90),(R (R Z5202 u90 90) u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2171,Z5715,Z2171,Z2171⟩,⟨Z3470,(R Z6934 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u107 Z526 107),(R Z4587 u127 127),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1553,(R Z5313 u90 90),Z1553,Z1553⟩,⟨(R u46 Z2456 46),Z6074,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3670,Z7155,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z748 71),(R Z4797 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z5424,Z1765,Z1765⟩,⟨(R u117 Z2764 117),Z6634,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3982,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4269 u90 90),(R Z7749 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5113 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z5602 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3317,(R Z6847 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z334,Z4431,Z334,Z334⟩,⟨Z1374,Z5224,Z1374,Z1374⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z5762 u114 114),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3519,Z6975,Z3519,Z3519⟩⟩,⟨⟨Z564,(R Z4687 u114 114),Z564,Z564⟩,⟨(R Z1602 u127 127),(R Z5340 u90 90),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z2515 57),Z6206,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3757,Z7203,Z3757,Z3757⟩⟩,⟨⟨(R u65 Z847 65),Z4831,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,(R Z5453 u127 127),Z1823,Z1823⟩,⟨(R u117 Z2864 117),Z6714,(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨(R Z4026 u114 114),(R Z7491 u28 28),(R Z4026 u114 114),(R Z4026 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4158 u84 84),Z7547,(R u65 Z19 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4882 u127 127),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1868 u108 108),Z5509,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6750,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4312 u90 90) u127 127),(R Z7801 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5141 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,Z5655,Z2058,Z2058⟩,⟨Z3375,(R Z6886 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z418 65),Z4473,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5251,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5841 u114 114),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3575,Z7040,Z3575,Z3575⟩⟩,⟨⟨(R u78 Z632 78),(R Z4761 u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1694 65),(R (R Z5367 u90 90) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2644,Z6398,Z2644,Z2644⟩,⟨Z3837,(R (R Z7288 u52 52) u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z35,(R Z4192 u90 90),(R Z7603 u52 52),Z35⟩,⟨(R Z967 u84 84),(R Z5068 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1925,Z5540,Z1925,Z1925⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6785 u80 80),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4346 u114 114),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u56 (R u24 Z1201 24) 56),(R (R Z5181 u84 84) u114 114),(R u56 (R u24 Z1201 24) 56),(R u56 (R u24 Z1201 24) 56)⟩,⟨(R u121 Z2117 121),Z5688,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3424,Z6905,Z3424,Z3424⟩⟩,⟨⟨(R u78 Z477 78),Z4534,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1490,Z5285,Z1490,Z1490⟩,⟨Z2425,(R Z5990 u28 28),Z2425,Z2425⟩,⟨Z3635,(R Z7103 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z710 7),Z4782,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1740,(R Z5398 u90 90),Z1740,Z1740⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6550 u28 28),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3886,(R (R Z7409 u52 52) u80 80),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4235,Z7661,(R u65 Z67 65)⟩,⟨Z1054,(R Z5092 u84 84),Z1054,Z1054⟩,⟨(R Z1974 u110 110),Z5579,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3208 126),Z6810,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4414,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5208,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2188 u108 108) u110 110),Z5727,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3475,(R Z6945 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R u107 Z538 107),(R Z4646 u127 127),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1566,(R Z5317 u90 90),Z1566,Z1566⟩,⟨Z2463,Z6102,Z2463,Z2463⟩,⟨Z3692,(R Z7167 u108 108),Z3692,Z3692⟩⟩,⟨⟨Z777,Z4805,Z777,Z777⟩,⟨(R Z1789 u43 43),Z5432,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6654,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨(R Z3988 u90 90),(R Z7461 u80 80),(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩,⟨⟨⟨Z162,(R Z4274 u90 90),(R (R Z7759 u28 28) u108 108),Z162⟩,⟨(R Z1124 u88 88),(R Z5117 u84 84),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u71 Z2012 71),Z5610,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3325,Z6856,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z338 7),Z4440,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1379,(R Z5229 u114 114),Z1379,Z1379⟩,⟨Z2255,(R Z5768 u114 114),Z2255,Z2255⟩,⟨Z3525,(R (R Z6997 u28 28) u108 108),Z3525,Z3525⟩⟩,⟨⟨Z580,Z4702,Z580,Z580⟩,⟨Z1606,(R Z5345 u90 90),Z1606,Z1606⟩,⟨(R u121 Z2548 121),(R Z6294 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3776,Z7220,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z854 65),Z4838,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,(R Z5463 u127 127),Z1831,Z1831⟩,⟨(R u57 Z2939 57),Z6719,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4044,(R Z7497 u108 108),Z4044,Z4044⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4127 u84 84) u90 90),Z7506,(R u1 Z5 1)⟩,⟨Z875,Z4847,Z875,Z875⟩,⟨Z1848,(R Z5472 u127 127),Z1848,Z1848⟩,⟨(R u121 Z2949 121),(R Z6727 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z182,(R Z4288 u90 90),(R (R Z7768 u28 28) u52 52),Z182⟩,⟨Z1129,(R (R Z5126 u84 84) u127 127),Z1129,Z1129⟩,⟨(R u71 Z2021 71),Z5625,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3337,Z6862,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z343 7),(R Z4447 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1388,Z5236,Z1388,Z1388⟩,⟨Z2260,Z5781,Z2260,Z2260⟩,⟨Z3545,Z7009,Z3545,Z3545⟩⟩,⟨⟨(R Z596 u108 108),(R Z4730 u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5352 u90 90),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6330 u80 80),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3787,(R Z7256 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4166 u84 84) u114 114),(R Z7568 u28 28),(R u65 Z24 65)⟩,⟨Z926,Z4896,Z926,Z926⟩,⟨(R Z1895 u53 53),(R Z5515 u114 114),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u57 Z3022 57),Z6756,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z247,Z4319,(R Z7823 u108 108),Z247⟩,⟨(R u71 Z1175 71),(R Z5150 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2074,(R Z5662 u127 127),Z2074,Z2074⟩,⟨Z3384,Z6892,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z428 65),Z4485,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,Z5260,Z1447,Z1447⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5855 u114 114),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3594,Z7062,Z3594,Z3594⟩⟩,⟨⟨(R u78 Z683 78),(R Z4768 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1703 65),(R Z5375 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,Z6422,Z2655,Z2655⟩,⟨Z3861,Z7338,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4202,Z7615,(R u1 Z40 1)⟩,⟨(R u24 Z976 24),(R (R Z5076 u84 84) u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1951,Z5549,Z1951,Z1951⟩,⟨Z3115,Z6793,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z304 7),(R Z4366 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),(R Z5194 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),(R (R Z5697 u114 114) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3433,Z6925,Z3433,Z3433⟩⟩,⟨⟨Z499,Z4562,Z499,Z499⟩,⟨(R Z1499 u125 125),Z5296,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2431,Z6010,Z2431,Z2431⟩,⟨Z3645,(R Z7130 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z720 7),(R Z4787 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1756,(R (R (R Z5407 u90 90) u114 114) u127 127),Z1756,Z1756⟩,⟨(R u117 Z2748 117),Z6582,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3955,(R (R Z7421 u52 52) u80 80),Z3955,Z3955⟩⟩⟩,⟨⟨⟨Z88,(R Z4251 u127 127),(R Z7736 u28 28),Z88⟩,⟨(R u117 Z1067 117),(R Z5102 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1984 7),(R Z5592 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6823,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4420 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1364 u28 28),Z5214,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2233 107),(R Z5737 u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3500,(R Z6955 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z550,Z4655,Z550,Z550⟩,⟨Z1581,(R Z5328 u90 90),Z1581,Z1581⟩,⟨Z2488,Z6150,Z2488,Z2488⟩,⟨Z3727,(R Z7193 u80 80),Z3727,Z3727⟩⟩,⟨⟨Z811,Z4818,Z811,Z811⟩,⟨(R u107 Z1799 107),Z5441,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2825,Z6686,Z2825,Z2825⟩,⟨Z3999,(R (R Z7481 u52 52) u80 80),Z3999,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4138 u84 84),(R (R Z7527 u28 28) u108 108),(R u1 Z12 1)⟩,⟨Z882,(R Z4858 u127 127),Z882,Z882⟩,⟨Z1856,Z5492,Z1856,Z1856⟩,⟨(R u121 Z2955 121),Z6735,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4294 u90 90),Z7777,(R Z190 u84 84)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R Z5131 u84 84),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨(R u56 Z2036 56),(R Z5637 u127 127),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3352,(R Z6870 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z367 71),Z4462,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1392,(R Z5241 u114 114),Z1392,Z1392⟩,⟨Z2295,Z5821,Z2295,Z2295⟩,⟨Z3563,(R Z7031 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z615,(R Z4753 u84 84),Z615,Z615⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5357 u90 90) u114 114),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2632,Z6350,Z2632,Z2632⟩,⟨Z3826,Z7265,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4182 u84 84),(R Z7591 u28 28),(R u65 Z28 65)⟩,⟨Z941,(R Z5060 u84 84),Z941,Z941⟩,⟨(R u117 Z1903 117),Z5524,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z3046 121),(R Z6762 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z271 u14 14),Z4328,(R Z7843 u108 108),(R Z271 u14 14)⟩,⟨(R u56 (R u24 Z1189 24) 56),(R Z5165 u84 84),(R u56 (R u24 Z1189 24) 56),(R u56 (R u24 Z1189 24) 56)⟩,⟨(R Z2080 u120 120),Z5670,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3390,Z6896,Z3390,Z3390⟩⟩,⟨⟨Z440,Z4495,Z440,Z440⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5267 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5954,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3611,(R (R Z7078 u80 80) u108 108),Z3611,Z3611⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z4772,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1715,(R (R Z5381 u90 90) u127 127),Z1715,Z1715⟩,⟨Z2660,(R Z6442 u52 52),Z2660,Z2660⟩,⟨Z3866,(R Z7384 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4215,(R Z7643 u28 28),(R u1 Z44 1)⟩,⟨Z1044,(R (R Z5081 u84 84) u90 90),Z1044,Z1044⟩,⟨Z1960,Z5564,Z1960,Z1960⟩,⟨(R Z3121 u108 108),Z6799,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 Z309 7),Z4375,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1277 121),(R Z5198 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2149 46),Z5710,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3446,(R Z6930 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R Z518 u43 43),Z4582,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u126 Z1541 126),Z5305,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2440 107),Z6030,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3661,(R Z7148 u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z742 71),(R Z4792 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1762 u114 114),Z5419,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u117 Z2757 117),(R Z6614 u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨(R Z3978 u84 84),(R (R Z7446 u28 28) u80 80),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4263 u90 90),(R Z7743 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u24 Z1079 24),(R Z5107 u84 84),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u7 Z1992 7),Z5598,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3303 126),(R Z6841 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4427,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1370,(R Z5221 u127 127),Z1370,Z1370⟩,⟨(R (R u107 Z2237 107) u108 108),Z5745,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3506,(R Z6969 u52 52),Z3506,Z3506⟩⟩,⟨⟨Z557,(R Z4674 u114 114),Z557,Z557⟩,⟨Z1591,(R (R Z5334 u90 90) u114 114),Z1591,Z1591⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),Z6178,(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3752,(R Z7199 u80 80),Z3752,Z3752⟩⟩,⟨⟨(R u65 Z840 65),(R Z4825 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,(R Z5448 u114 114),Z1819,Z1819⟩,⟨(R u56 Z2834 56),(R Z6702 u52 52),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z4018,(R (R Z7485 u80 80) u108 108),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4146 u84 84),Z7534,(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4867 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1865 u108 108),Z5501,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u121 Z2962 121),(R Z6744 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4308 u90 90),(R (R Z7792 u52 52) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5137 u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2050 56),Z5645,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3359,(R (R Z6879 u52 52) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z392 1),(R Z4467 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1430,Z5247,Z1430,Z1430⟩,⟨Z2334,Z5830,Z2334,Z2334⟩,⟨Z3570,Z7035,Z3570,Z3570⟩⟩,⟨⟨(R u78 Z628 78),(R Z4757 u84 84),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u1 Z1672 1),(R Z5363 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,Z6382,Z2640,Z2640⟩,⟨Z3830,Z7275,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4189 u90 90),(R (R Z7595 u28 28) u52 52),(R u65 Z32 65)⟩,⟨Z958,(R Z5065 u84 84),Z958,Z958⟩,⟨(R u117 Z1914 117),Z5532,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z3059 121),(R Z6781 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z288 78),Z4340,Z7847,(R u78 Z288 78)⟩,⟨(R u24 Z1196 24),(R (R Z5172 u84 84) u114 114),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u57 Z2100 57),Z5685,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3417,Z6900,Z3417,Z3417⟩⟩,⟨⟨(R Z462 u14 14),Z4515,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1484,Z5272,Z1484,Z1484⟩,⟨Z2409,(R Z5970 u80 80),Z2409,Z2409⟩,⟨Z3619,(R Z7091 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z4777,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1729,(R Z5395 u90 90),Z1729,Z1729⟩,⟨Z2664,(R Z6486 u52 52),Z2664,Z2664⟩,⟨Z3881,(R Z7398 u80 80),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4230 u114 114),(R (R Z7650 u28 28) u52 52),(R u65 Z64 65)⟩,⟨(R Z1049 u53 53),(R Z5088 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1969,(R Z5572 u114 114),Z1969,Z1969⟩,⟨(R u126 Z3203 126),(R Z6804 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4391,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5203 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z5716 u127 127),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3471,(R Z6938 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u107 Z529 107),(R Z4627 u114 114),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1554,(R Z5314 u90 90),Z1554,Z1554⟩,⟨(R u46 Z2458 46),Z6082,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3689,Z7158,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4798 u90 90) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1771,(R Z5425 u114 114),Z1771,Z1771⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6638 u108 108),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3983,(R (R Z7452 u28 28) u80 80),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4271 u90 90),(R (R Z7750 u28 28) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R (R Z5114 u84 84) u127 127),Z1108,Z1108⟩,⟨(R u7 Z1997 7),Z5606,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3318,Z6849,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z335 7),Z4432,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1375,Z5225,Z1375,Z1375⟩,⟨(R u107 Z2241 107),Z5763,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3521,Z6979,Z3521,Z3521⟩⟩,⟨⟨(R Z572 u28 28),(R Z4688 u114 114),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1603 u127 127),(R Z5341 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2516 57),Z6214,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3762,(R Z7211 u108 108),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z849 65),(R Z4832 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,Z5454,Z1825,Z1825⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6716 u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4030,Z7493,Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4159 u84 84),(R Z7548 u108 108),(R u65 Z20 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4883 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1869 u108 108),Z5510,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6751,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4314,(R Z7808 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5142 u84 84) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2061,Z5656,Z2061,Z2061⟩,⟨Z3376,Z6887,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z421 65),Z4474,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1443 u90 90),(R Z5252 u114 114),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5842 u114 114) u127 127),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3579,(R Z7043 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4762 u84 84) u114 114),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1695 65),(R Z5368 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2645,Z6402,Z2645,Z2645⟩,⟨Z3854,(R Z7301 u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4193,Z7605,(R u1 Z36 1)⟩,⟨(R Z968 u84 84),(R Z5071 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1928,(R Z5541 u127 127),Z1928,Z1928⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6786 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z292,(R Z4347 u114 114),Z292,Z292⟩,⟨(R u56 (R u24 Z1202 24) 56),(R (R (R Z5182 u84 84) u114 114) u127 127),(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨(R u121 Z2119 121),Z5691,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3425,(R Z6913 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z479 78),Z4535,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1495 u125 125),(R Z5286 u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2426 u43 43),Z5994,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3637,(R Z7105 u52 52),Z3637,Z3637⟩⟩,⟨⟨(R u7 Z713 7),(R Z4783 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1743,(R Z5401 u90 90),Z1743,Z1743⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R Z6554 u28 28) u108 108),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3895,(R (R Z7413 u28 28) u80 80),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4246,(R Z7674 u108 108),(R u65 Z68 65)⟩,⟨(R u117 Z1056 117),(R Z5094 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1975 u110 110),(R Z5586 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6811,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4415,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5209,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2226 107),Z5730,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3489,Z6947,Z3489,Z3489⟩⟩,⟨⟨Z540,(R Z4647 u127 127),Z540,Z540⟩,⟨Z1571,(R Z5320 u90 90),Z1571,Z1571⟩,⟨(R u46 Z2467 46),Z6118,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3696,(R (R Z7168 u52 52) u108 108),Z3696,Z3696⟩⟩,⟨⟨(R Z779 u14 14),(R Z4807 u114 114),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1790 u43 43),Z5433,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6666 u52 52),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3990,(R (R Z7464 u80 80) u108 108),Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z163,(R Z4275 u90 90),(R Z7760 u28 28),Z163⟩,⟨(R Z1125 u88 88),(R Z5119 u84 84),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u71 Z2013 71),(R Z5611 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3326,Z6857,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z339 7),Z4441,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1381,Z5230,Z1381,Z1381⟩,⟨Z2256,Z5772,Z2256,Z2256⟩,⟨Z3528,Z7003,Z3528,Z3528⟩⟩,⟨⟨Z586,Z4703,Z586,Z586⟩,⟨(R u24 Z1614 24),(R (R Z5346 u90 90) u114 114),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6298 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3778,(R Z7223 u108 108),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z856 65),Z4839,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1833,Z5465,Z1833,Z1833⟩,⟨(R u57 Z2940 57),(R Z6721 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4046 u127 127),(R Z7499 u52 52),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4130 u84 84),(R Z7508 u108 108),(R u1 Z6 1)⟩,⟨Z877,(R Z4848 u127 127),Z877,Z877⟩,⟨Z1850,Z5481,Z1850,Z1850⟩,⟨(R u121 Z2951 121),Z6731,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z185,(R (R Z4289 u90 90) u114 114),Z7769,Z185⟩,⟨(R u24 (R u7 Z1132 7) 24),(R Z5127 u84 84),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R u71 Z2022 71),(R Z5626 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3339,Z6864,Z3339,Z3339⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R Z4448 u114 114),(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,⟨Z1389,Z5237,Z1389,Z1389⟩,⟨Z2261,(R Z5782 u127 127),Z2261,Z2261⟩,⟨Z3546,Z7019,Z3546,Z3546⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4731 u127 127),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R Z1655 u80 80),(R Z5353 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6334 u80 80) u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3789,Z7258,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4168 u84 84) u114 114),(R Z7588 u28 28),(R u65 Z25 65)⟩,⟨Z935,(R Z4897 u127 127),Z935,Z935⟩,⟨(R Z1897 u53 53),Z5519,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z3029 57),Z6757,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z268 u14 14),Z4321,(R Z7825 u52 52),(R Z268 u14 14)⟩,⟨(R Z1177 u88 88),(R (R Z5151 u84 84) u114 114),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2077 u120 120),Z5664,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3385,Z6893,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z430 65),(R Z4491 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,Z5261,Z1461,Z1461⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z5856 u114 114) u127 127),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3596,(R (R Z7072 u28 28) u80 80),Z3596,Z3596⟩⟩,⟨⟨(R u78 Z684 78),Z4769,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1704 65),(R (R Z5376 u90 90) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2657,Z6426,Z2657,Z2657⟩,⟨Z3862,Z7340,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4203,(R Z7623 u108 108),(R u1 Z41 1)⟩,⟨(R u24 Z982 24),(R (R Z5077 u84 84) u90 90),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1953,(R Z5550 u127 127),Z1953,Z1953⟩,⟨(R Z3118 u108 108),Z6794,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4367 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1248 57),(R Z5195 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z5700,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3441,Z6926,Z3441,Z3441⟩⟩,⟨⟨Z514,(R Z4567 u114 114),Z514,Z514⟩,⟨(R u126 Z1530 126),(R Z5297 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2432 107),(R Z6014 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3647,(R Z7141 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z722 7),(R Z4788 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1759 u114 114),(R Z5410 u90 90),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u117 Z2749 117),(R Z6594 u52 52),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3967,(R Z7426 u80 80),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4254 u90 90),(R (R Z7737 u28 28) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,(R Z5103 u84 84),Z1070,Z1070⟩,⟨(R u7 Z1986 7),Z5593,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6825 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4421,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1365 u28 28),(R Z5216 u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2234 107),(R Z5738 u114 114),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3501,Z6959,Z3501,Z3501⟩⟩,⟨⟨Z551,Z4666,Z551,Z551⟩,⟨Z1582,(R Z5329 u90 90),Z1582,Z1582⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6162 u52 52),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3729,(R Z7195 u80 80),Z3729,Z3729⟩⟩,⟨⟨(R u1 Z814 1),(R Z4820 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1805 107),Z5443,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2830 56),(R Z6690 u108 108),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z4002,(R Z7482 u80 80),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4139 u84 84),(R (R Z7529 u28 28) u52 52),(R u1 Z13 1)⟩,⟨Z884,Z4861,Z884,Z884⟩,⟨Z1857,(R Z5493 u127 127),Z1857,Z1857⟩,⟨(R u121 Z2956 121),(R Z6738 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4295 u90 90),(R Z7778 u108 108),(R Z191 u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z5132 u84 84) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2042 56),(R Z5638 u114 114),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3353,(R Z6874 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),Z4463,(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,⟨Z1393,Z5242,Z1393,Z1393⟩,⟨(R u46 Z2299 46),(R Z5822 u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3564,(R (R Z7032 u52 52) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R Z620 u14 14),(R Z4754 u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1659,(R Z5358 u90 90),Z1659,Z1659⟩,⟨(R Z2634 u52 52),(R Z6362 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3827,(R Z7268 u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4183 u84 84),(R Z7592 u28 28),(R u65 Z29 65)⟩,⟨Z942,(R Z5061 u84 84),Z942,Z942⟩,⟨(R u117 Z1905 117),(R Z5526 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6773,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u78 Z284 78),Z4330,(R (R Z7844 u52 52) u108 108),(R u78 Z284 78)⟩,⟨(R u56 (R u24 Z1191 24) 56),(R (R Z5166 u84 84) u114 114),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨(R Z2081 u120 120),(R Z5671 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3412,(R Z6897 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z443,Z4506,Z443,Z443⟩,⟨(R (R Z1472 u30 30) u61 61),Z5269,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5958,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3613,(R (R Z7080 u52 52) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4773,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1723,(R Z5390 u90 90),Z1723,Z1723⟩,⟨Z2661,Z6446,Z2661,Z2661⟩,⟨Z3868,(R Z7388 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4223,(R Z7646 u28 28),(R u1 Z45 1)⟩,⟨(R Z1046 u53 53),(R (R (R Z5082 u84 84) u90 90) u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1962,(R Z5566 u114 114),Z1962,Z1962⟩,⟨(R Z3123 u108 108),Z6800,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 Z315 7),Z4379,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1279 121),(R Z5200 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,(R Z5711 u114 114),Z2151,Z2151⟩,⟨Z3447,Z6931,Z3447,Z3447⟩⟩,⟨⟨(R Z519 u43 43),Z4583,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5306 u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2451 u127 127),Z6046,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3663,Z7153,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4793 u90 90) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1763 u114 114),Z5420,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u117 Z2758 117),(R Z6622 u52 52),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨(R Z3979 u84 84),(R (R (R Z7449 u28 28) u80 80) u108 108),(R Z3979 u84 84),(R Z3979 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4264 u90 90),(R (R Z7744 u28 28) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R Z5108 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z5600,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3306 126),(R (R Z6844 u28 28) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4428,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1372,Z5222,Z1372,Z1372⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z5752 u127 127),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3515,(R Z6972 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z559,(R Z4675 u114 114),Z559,Z559⟩,⟨Z1600,(R Z5335 u90 90),Z1600,Z1600⟩,⟨Z2507,Z6182,Z2507,Z2507⟩,⟨Z3754,(R (R Z7200 u52 52) u80 80),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z843 65),Z4826,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,Z5449,Z1820,Z1820⟩,⟨(R Z2851 u53 53),(R Z6710 u52 52),(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨Z4021,(R (R Z7486 u52 52) u80 80),Z4021,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4147 u84 84),(R Z7535 u108 108),(R u1 Z17 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4878,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1866 u108 108),(R Z5502 u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2963 121),(R Z6746 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4310 u90 90) u127 127),Z7798,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5138 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,(R Z5652 u127 127),Z2052,Z2052⟩,⟨Z3372,Z6884,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z398 1),Z4469,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1439,Z5248,Z1439,Z1439⟩,⟨Z2336,(R Z5837 u127 127),Z2336,Z2336⟩,⟨Z3572,(R Z7038 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u78 Z629 78),(R Z4758 u84 84),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u65 Z1689 65),(R Z5365 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2642,(R Z6386 u108 108),Z2642,Z2642⟩,⟨Z3833,(R Z7283 u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4190 u90 90),(R Z7596 u28 28),(R u65 Z33 65)⟩,⟨(R Z964 u84 84),(R Z5066 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1919,Z5535,Z1919,Z1919⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z6783 u28 28) u80 80),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z289,Z4342,(R (R Z7849 u52 52) u108 108),Z289⟩,⟨(R u56 (R u24 Z1197 24) 56),(R Z5176 u84 84),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5686 u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3420,Z6903,Z3420,Z3420⟩⟩,⟨⟨(R u78 Z467 78),Z4523,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1485,Z5275,Z1485,Z1485⟩,⟨Z2417,Z5974,Z2417,Z2417⟩,⟨Z3620,(R Z7097 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z705,(R Z4778 u114 114),Z705,Z705⟩,⟨Z1734,(R (R Z5396 u90 90) u127 127),Z1734,Z1734⟩,⟨Z2665,(R Z6538 u28 28),Z2665,Z2665⟩,⟨Z3882,(R Z7399 u80 80),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4231 u114 114),Z7657,(R u65 Z65 65)⟩,⟨Z1051,(R Z5089 u84 84),Z1051,Z1051⟩,⟨(R Z1971 u110 110),(R Z5575 u114 114),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3204 126),Z6806,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4399 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5206 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2185 u108 108) u110 110),Z5725,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3472,(R Z6940 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z531,Z4631,Z531,Z531⟩,⟨Z1557,(R Z5315 u90 90),Z1557,Z1557⟩,⟨Z2459,(R Z6094 u52 52),Z2459,Z2459⟩,⟨Z3690,(R Z7163 u108 108),Z3690,Z3690⟩⟩,⟨⟨(R u71 Z751 71),Z4799,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1787 u43 43),Z5429,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6646 u52 52),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨(R Z3985 u90 90),(R (R Z7457 u80 80) u108 108),(R Z3985 u90 90),(R Z3985 u90 90)⟩⟩⟩,⟨⟨⟨Z141,(R Z4272 u90 90),(R Z7751 u28 28),Z141⟩,⟨Z1121,(R Z5115 u84 84),Z1121,Z1121⟩,⟨(R u71 Z2007 71),(R Z5607 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3321,(R Z6852 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z336 7),Z4437,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1376,Z5227,Z1376,Z1376⟩,⟨Z2253,Z5766,Z2253,Z2253⟩,⟨Z3522,Z6981,Z3522,Z3522⟩⟩,⟨⟨Z574,(R (R Z4690 u114 114) u127 127),Z574,Z574⟩,⟨(R Z1604 u127 127),(R Z5342 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6226 u52 52),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3763,Z7215,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z851 65),Z4836,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,Z5456,Z1827,Z1827⟩,⟨(R u56 (R u24 Z2888 24) 56),Z6717,(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩,⟨Z4031,Z7494,Z4031,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4161 u84 84),(R Z7557 u108 108),(R u65 Z21 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4884,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1871,Z5511,Z1871,Z1871⟩,⟨Z3018,Z6752,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4315,(R Z7810 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5146 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2067,(R Z5657 u114 114),Z2067,Z2067⟩,⟨Z3378,Z6888,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z422 65),Z4475,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5256,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5845,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3589,Z7044,Z3589,Z3589⟩⟩,⟨⟨Z641,(R Z4763 u84 84),Z641,Z641⟩,⟨(R u65 Z1698 65),(R Z5371 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,(R Z6410 u28 28),Z2646,Z2646⟩,⟨Z3858,(R Z7302 u80 80),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4195,(R Z7608 u108 108),(R u1 Z37 1)⟩,⟨Z969,(R (R Z5072 u84 84) u127 127),Z969,Z969⟩,⟨Z1931,Z5543,Z1931,Z1931⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6788 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z293 78),Z4351,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u24 Z1203 24),(R Z5185 u84 84),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5692 u127 127),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3427,(R Z6917 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z484 78),Z4546,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1496 u125 125),Z5290,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2427 u43 43),Z5998,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3641,Z7112,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z714 7),(R Z4784 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1749,(R (R Z5402 u90 90) u127 127),Z1749,Z1749⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R Z6562 u28 28) u52 52),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨(R Z3903 u84 84),(R Z7416 u80 80),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4247,(R Z7733 u28 28),(R u65 Z69 65)⟩,⟨(R u117 Z1058 117),(R (R Z5096 u84 84) u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1976 u110 110),Z5587,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3230,Z6813,Z3230,Z3230⟩⟩,⟨⟨(R u71 Z324 71),Z4416,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1341,Z5210,Z1341,Z1341⟩,⟨(R u107 Z2228 107),(R Z5731 u127 127),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3491,(R Z6949 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z546,(R Z4650 u114 114),Z546,Z546⟩,⟨Z1572,(R (R Z5321 u90 90) u114 114),Z1572,Z1572⟩,⟨(R u46 Z2469 46),(R Z6130 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3708,Z7181,Z3708,Z3708⟩⟩,⟨⟨(R Z780 u14 14),(R Z4812 u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1791 u43 43),Z5435,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6670,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,⟨Z3995,(R (R Z7470 u80 80) u108 108),Z3995,Z3995⟩⟩⟩,⟨⟨⟨Z164,(R Z4283 u90 90),(R (R Z7761 u28 28) u52 52),Z164⟩,⟨(R Z1126 u88 88),(R Z5120 u84 84),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u71 Z2016 71),Z5612,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3328,Z6858,Z3328,Z3328⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),Z4443,(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨Z1384,Z5233,Z1384,Z1384⟩,⟨Z2257,(R Z5773 u127 127),Z2257,Z2257⟩,⟨Z3530,Z7004,Z3530,Z3530⟩⟩,⟨⟨(R Z593 u80 80),Z4704,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5347 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6310 u28 28) u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3780,(R Z7250 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z859,Z4841,Z859,Z859⟩,⟨Z1836,Z5466,Z1836,Z1836⟩,⟨(R u57 Z2941 57),Z6723,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4122 u84 84),(R Z7502 u28 28),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35117 ok35117)
