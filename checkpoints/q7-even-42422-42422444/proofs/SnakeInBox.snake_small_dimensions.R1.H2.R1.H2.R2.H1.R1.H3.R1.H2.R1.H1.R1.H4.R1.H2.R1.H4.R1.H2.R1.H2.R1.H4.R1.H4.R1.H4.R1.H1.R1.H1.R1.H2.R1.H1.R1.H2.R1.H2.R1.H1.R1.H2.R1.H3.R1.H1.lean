import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s39237 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227975) (lf 828755799991205910) (lf 90117)) (node (lf 11611185315) (lf 9150503880653881835548) (lf 11611185315) (lf 11611185315)) (node (lf 40136939708425) (lf 123152416637018) (lf 40136939708425) (lf 40136939708425)) (node (lf 123709890961569) (lf 5903633718300100444168) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 352267) (lf 3187075) (lf 8781415878990712094752) (lf 352267)) (node (lf 130304007577765) (lf 94565114232876) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132458688525) (lf 1130491476795719692) (lf 51132458688525) (lf 51132458688525)) (node (lf 9076843046387410583718) (lf 828759097586614280) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812111379) (lf 12214255627) (lf 8781559997477323096102) (lf 1812111379)) (node (lf 135802102669463) (lf 7527172404258653405242) (lf 135802102669463) (lf 135802102669463)) (node (lf 8265082710607389065360) (lf 138001058627616) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056439) (lf 7010483400919983849484) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477261) (lf 7114276871) (lf 999917876880851032) (lf 33537319477261)) (node (lf 5033730115) (lf 954875277229064268) (lf 5033730115) (lf 5033730115)) (node (lf 123159866671304) (lf 1130514569895690302) (lf 123159866671304) (lf 123159866671304)) (node (lf 3187075) (lf 101166210138132) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 3473749) (lf 972878684648833046) (lf 1597575)) (node (lf 1035923583015338118) (lf 8412724189696705167388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99135754527527676485861384) (lf 15033253984) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369789635) (lf 6125012661583527231496) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552966797) (lf 9060401163) (lf 6494001601647080685604) (lf 112711552966797)) (node (lf 4228243495) (lf 1116987273641803820) (lf 4228243495) (lf 4228243495)) (node (lf 121509793800333) (lf 137999849668628) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835915977) (lf 7305766411889671651336) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5838725143) (lf 102263910383674) (lf 999900283755282474) (lf 5838725143)) (node (lf 34638710399019) (lf 1026922976333447226) (lf 34638710399019) (lf 34638710399019)) (node (lf 102762974726248130400632900) (lf 1130517866685792292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147495) (lf 882806691430170636) (lf 8121147495) (lf 8121147495))) (node (node (lf 2080595991) (lf 1106026) (lf 8560226107782356140102) (lf 2080595991)) (node (lf 1613893) (lf 9150593979034708475980) (lf 1613893) (lf 1613893)) (node (lf 6510321755) (lf 1130531063107223622) (lf 6510321755) (lf 6510321755)) (node (lf 3293453) (lf 1044939574134423572) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 7969903249436533407766) (lf 2483200005)) (node (lf 58827831877675) (lf 9150404810258172526636) (lf 58827831877675) (lf 58827831877675)) (node (lf 128106595131529) (lf 137999850315814) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307497681061) (lf 7969714090555602108424) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1695883) (lf 10470121500) (lf 855785095276511268) (lf 1695883)) (node (lf 1369121227842879504) (lf 8486421108292781178934) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6375989319) (lf 1130496975025029142) (lf 6375989319) (lf 6375989319)) (node (lf 13355938164705535475786) (lf 8191264170624869285896) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 5972959253) (lf 1117002667811340360) (lf 7674737344151785357360) (lf 5972959253)) (node (lf 1126004372998013082) (lf 126456320278586) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 52232641372183) (lf 138001058709546) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693419988130267224) (lf 909809593067159572) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 8191210140627843104918) (lf 94568469331996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111478853765) (lf 14227816532) (lf 117111478853765) (lf 117111478853765)) (node (lf 1008927826794610844) (lf 1130534363923857512) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3211553) (lf 1044953867785797652) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1368199) (lf 3457387) (lf 6494019610548032061466) (lf 1368199)) (node (lf 33538393350187) (lf 8265060173910305767468) (lf 33538393350187) (lf 33538393350187)) (node (lf 99739700883462732043010058) (lf 1130494775062216712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61029808136231) (lf 7231871349203642138632) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288604689) (lf 1026915282100977708) (lf 8560081975002093977638) (lf 3288604689)) (node (lf 12349489316) (lf 1035927976699183158) (lf 12349489316) (lf 12349489316)) (node (lf 53331750412361) (lf 1130496975293464602) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449960527) (lf 5682272791614206427148) (lf 7449960527) (lf 7449960527))) (node (node (lf 87421711769747) (lf 14228217940) (lf 972885284000301124) (lf 87421711769747)) (node (lf 12819308721) (lf 13422477384) (lf 12819308721) (lf 12819308721)) (node (lf 8120901719) (lf 1130517867491098672) (lf 8120901719) (lf 8120901719)) (node (lf 2056413) (lf 1044919782924828692) (lf 2056413) (lf 2056413))) (node (node (lf 3422871587) (lf 837755298638151708) (lf 3422871587) (lf 3422871587)) (node (lf 98530627489893313900199942) (lf 7114276950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843297) (lf 720650709317615624) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 7305631311597431685142) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3195211) (lf 828759098526138390) (lf 286739)) (node (lf 15369347237) (lf 116558702215196) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745223) (lf 1117018059967332442) (lf 57730333745223) (lf 57730333745223)) (node (lf 141302345441441) (lf 6493929528659879837704) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1400971) (lf 3416479) (lf 891813892027105312) (lf 1400971)) (node (lf 1062946280693907620) (lf 1035922479141044268) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510062301387) (lf 1130500272888872972) (lf 121510062301387) (lf 121510062301387)) (node (lf 66527500755045) (lf 7969786148149640167432) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3422773267) (lf 900822189115768890) (lf 8560262118987189125158) (lf 3422773267)) (node (lf 135802505322647) (lf 109963645616186) (lf 135802505322647) (lf 135802505322647)) (node (lf 1008921229187940496) (lf 1130514567882424352) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056419) (lf 8560027917512914272268) (lf 2056419) (lf 2056419))) (node (node (lf 121506840682651) (lf 136348502523994) (lf 1071984267011932264) (lf 121506840682651)) (node (lf 5570650179) (lf 9150539935839179931724) (lf 5570650179) (lf 5570650179)) (node (lf 1117015867454554312) (lf 1130531062570352702) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3252619) (lf 792726996127137812) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 3408215) (lf 7305766419586253045782) (lf 1335443)) (node (lf 3288653861) (lf 125354795368476) (lf 3288653861) (lf 3288653861)) (node (lf 110514274869385) (lf 15301689444) (lf 110514274869385) (lf 110514274869385)) (node (lf 1035953273856082082) (lf 7231817306008113594376) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 7527046286980976582794) (lf 819740903416971292) (lf 7969741127546529169444) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 837769592020877366) (lf 11879702695) (lf 11879702695)) (node (lf 8707800064226900869260) (lf 138001460477972) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108541542600) (lf 7453367386077380771848) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 819742003734659206) (lf 918844284206678088) (lf 8560226092389193351210) (lf 819742003734659206)) (node (lf 34638576115739) (lf 1008908577555562554) (lf 34638576115739) (lf 34638576115739)) (node (lf 102762974726248130400518164) (lf 1130500274633703462) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974935) (lf 1044936278015803404) (lf 974935) (lf 974935))) (node (node (lf 6375596055) (lf 16644104312) (lf 8781650087062056714310) (lf 6375596055)) (node (lf 97926090784102505085681668) (lf 126457528238156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321749) (lf 999910175803162698) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 909835981346619412) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 8191327228716233981974) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 837764094462738476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107668906121) (lf 138001997799494) (lf 128107668906121) (lf 128107668906121)) (node (lf 130307497435301) (lf 6272631650169745866760) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1433759) (lf 819749699509993516) (lf 8560226089090658467876) (lf 1433759)) (node (lf 1466419) (lf 8412670160794827784246) (lf 1466419) (lf 1466419)) (node (lf 14027448519) (lf 1130507970141470742) (lf 14027448519) (lf 14027448519)) (node (lf 7315742821) (lf 8560226073697495678984) (lf 7315742821) (lf 7315742821))) (node (node (lf 1261056275651919880) (lf 1008918476045942860) (lf 8560226095687728234544) (lf 1261056275651919880)) (node (lf 4094009373) (lf 918844280918343752) (lf 4094009373) (lf 4094009373)) (node (lf 103367511405016791359471638) (lf 1130514568553513002) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153058410315186392) (lf 1044917583901540372) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 6509830161) (lf 7527091322972686172188) (lf 6509830161) (lf 6509830161)) (node (lf 125907840311429) (lf 123159530176596) (lf 125907840311429) (lf 125907840311429)) (node (lf 6510338135) (lf 6051162634893771505672) (lf 6510338135) (lf 6510338135)) (node (lf 3260711) (lf 1071984262045827092) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4899020805) (lf 3482023) (lf 936849887898239002) (lf 4899020805)) (node (lf 59926403964941) (lf 9150503889449974857772) (lf 59926403964941) (lf 59926403964941)) (node (lf 113813212455107) (lf 1130507969201946632) (lf 113813212455107) (lf 113813212455107)) (node (lf 128108608643271) (lf 8191102041038283653128) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10805715085) (lf 1116987274916986924) (lf 909828290939273254) (lf 10805715085)) (node (lf 1499191) (lf 8412724203990356328502) (lf 1499191) (lf 1499191)) (node (lf 12396576851988690042896) (lf 1130511268944838682) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040902862) (lf 7453160222693544607756) (lf 16040902862) (lf 16040902862))) (node (node (lf 6862900449933387776138) (lf 123154362794070) (lf 936857586492899398) (lf 6862900449933387776138)) (node (lf 17248542881) (lf 13422510152) (lf 17248542881) (lf 17248542881)) (node (lf 66526426865737) (lf 1130534360165761072) (lf 66526426865737) (lf 66526426865737)) (node (lf 140754267504860) (lf 101165807435796) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 11208532131) (lf 9150422815860589019164) (lf 11208532131) (lf 11208532131)) (node (lf 113812943986883) (lf 123152416637014) (lf 113812943986883) (lf 113812943986883)) (node (lf 53332287299617) (lf 792708304429285384) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506491) (lf 8560009908611962896406) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 7969786155846221561878) (lf 1106053)) (node (lf 1368103) (lf 85769021210652) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 868442) (lf 57729796874309) (lf 57729796874309)) (node (lf 9445746397716005191840) (lf 7305586267904576503816) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 80999653353768227677749252) (lf 3539325) (lf 1044936279357980704) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 1008900881645305900) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 1130514566540247052) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121032807) (lf 882806691161735176) (lf 8121032807) (lf 8121032807))) (node (node (lf 14161207443) (lf 954865384644313146) (lf 828759099868315690) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 112162668904506) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5704933443) (lf 1130494776941264932) (lf 5704933443) (lf 5704933443)) (node (lf 1859763) (lf 8560036924712169029644) (lf 1859763) (lf 1859763))) (node (node (lf 990879889489084556) (lf 15033491552) (lf 8560181070686570725444) (lf 990879889489084556)) (node (lf 14161584323) (lf 13690912844) (lf 14161584323) (lf 14161584323)) (node (lf 52232909840411) (lf 1130522266879852612) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 1044931877552914452) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3391835) (lf 7674728322658879438870) (lf 1089541)) (node (lf 7046832167) (lf 10469851164) (lf 7046832167) (lf 7046832167)) (node (lf 128107668906183) (lf 136354877866086) (lf 128107668906183) (lf 128107668906183)) (node (lf 107598678076773038304280644) (lf 8559982879317617229832) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81605370723245044590002182) (lf 918820094950866972) (lf 6494019616045590200356) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 8486340043499488362550) (lf 12819226795) (lf 12819226795)) (node (lf 1695823) (lf 138002668584980) (lf 1695823) (lf 1695823)) (node (lf 61030211084331) (lf 8560172030501967134728) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 819742003734659206) (lf 109960491614280) (lf 891813893100847152) (lf 819742003734659206)) (node (lf 11584834534455804051482) (lf 12482986042) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 120960776315090) (lf 1130512369261789222) (lf 120960776315090) (lf 120960776315090)) (node (lf 16712130791) (lf 693636807732150292) (lf 16712130791) (lf 16712130791))) (node (node (lf 12819112095) (lf 7379472334386467536924) (lf 8560289160376162697290) (lf 12819112095)) (node (lf 117111478853827) (lf 116554273046612) (lf 117111478853827) (lf 117111478853827)) (node (lf 6241820701) (lf 1130525566220091472) (lf 6241820701) (lf 6241820701)) (node (lf 3227925) (lf 1044943972181000212) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221798021) (lf 3424613) (lf 6125039693076896153626) (lf 13221798021)) (node (lf 102815948431523) (lf 837764095804915756) (lf 102815948431523) (lf 102815948431523)) (node (lf 8560262142083443769480) (lf 138004682154094) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1062975421309026468) (lf 7674584199774221926408) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1187857) (lf 918828891312324652) (lf 6494019617145101828134) (lf 1187857)) (node (lf 1466531) (lf 100061598629942) (lf 1466531) (lf 1466531)) (node (lf 14966972619) (lf 1130517865746268182) (lf 14966972619) (lf 14966972619)) (node (lf 7315693613) (lf 8560289124092278980616) (lf 7315693613) (lf 7315693613))) (node (node (lf 50029725442067) (lf 1117004867103031372) (lf 891817192172601406) (lf 50029725442067)) (node (lf 4228341791) (lf 8265096218100487585864) (lf 4228341791) (lf 4228341791)) (node (lf 48934106603593) (lf 1130531061228175402) (lf 48934106603593) (lf 48934106603593)) (node (lf 1153058409375531192) (lf 765696601867108372) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10805813393) (lf 8486322014807327686684) (lf 10805813393) (lf 10805813393)) (node (lf 8412634141899923931268) (lf 1035944469642133588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376087583) (lf 828739306377019400) (lf 6376087583) (lf 6376087583)) (node (lf 3260715) (lf 7010456384819777716246) (lf 3260715) (lf 3260715)))) (node (node (node (lf 900799099506311300) (lf 3252619) (lf 8191210137324945391642) (lf 900799099506311300)) (node (lf 90673421238059478307602444) (lf 8486457131592242069548) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112163810721930) (lf 1130517864806744072) (lf 112163810721930) (lf 112163810721930)) (node (lf 135805324288167) (lf 828755799051681800) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11879456905) (lf 954863185889493046) (lf 1044936279760633894) (lf 11879456905)) (node (lf 65424633159703) (lf 9150593966940080570422) (lf 65424633159703) (lf 65424633159703)) (node (lf 114912858317001) (lf 999883787524096026) (lf 114912858317001) (lf 114912858317001)) (node (lf 131407076245678) (lf 6125012663782550487052) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 837756402512576650) (lf 9329000534) (lf 1071965575314260038) (lf 837756402512576650)) (node (lf 17248428193) (lf 8486529204579442917448) (lf 17248428193) (lf 17248428193)) (node (lf 6510288969) (lf 138002669437008) (lf 6510288969) (lf 6510288969)) (node (lf 7449862207) (lf 972865486348091412) (lf 7449862207) (lf 7449862207))) (node (node (lf 11476983971) (lf 900805693421453340) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 1117018059967332438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123710025212121) (lf 891787497707831304) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277119) (lf 8191093041535610290198) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 882806692101259286) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1035913683048022044) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333810761) (lf 9150612004428334268512) (lf 57730333810761) (lf 57730333810761)) (node (lf 6913040483) (lf 8191029983444245594120) (lf 6913040483) (lf 6913040483))) (node (node (lf 95118293082253) (lf 3441023) (lf 8560181050895361425440) (lf 95118293082253)) (node (lf 7449485359) (lf 125355869110316) (lf 7449485359) (lf 7449485359)) (node (lf 130306155323589) (lf 1130534357749841932) (lf 130306155323589) (lf 130306155323589)) (node (lf 7047258185) (lf 972878683709308936) (lf 7047258185) (lf 7047258185))) (node (node (lf 5704491029) (lf 1026922978682372154) (lf 855785095679164458) (lf 5704491029)) (node (lf 16711622839) (lf 116560715481146) (lf 16711622839) (lf 16711622839)) (node (lf 116562394103954) (lf 1130507971080994852) (lf 116562394103954) (lf 116562394103954)) (node (lf 958565) (lf 7969759128750899150860) (lf 958565) (lf 958565))) (node (node (lf 2214846491) (lf 15301959780) (lf 7674755370644922777670) (lf 2214846491)) (node (lf 15235342531) (lf 13690945612) (lf 15235342531) (lf 15235342531)) (node (lf 12765570287955624935450) (lf 1130514570432561222) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3383707) (lf 118759604551700) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 7969885235038023893014) (lf 4630585349)) (node (lf 7046733833) (lf 7527091331768779194412) (lf 7046733833) (lf 7046733833)) (node (lf 128107132035269) (lf 137998776573974) (lf 128107132035269) (lf 128107132035269)) (node (lf 107598678076773038304034852) (lf 828750301493461000) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1433745) (lf 1035913685262712860) (lf 7305703376888051138596) (lf 1433745)) (node (lf 16040583343) (lf 7527172402059630149686) (lf 16040583343) (lf 16040583343)) (node (lf 7449747535) (lf 1130488178931875862) (lf 7449747535) (lf 7449747535)) (node (lf 61030076801099) (lf 8191246156226359771144) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 2214780937) (lf 1035937874518523976) (lf 7305766433879904206896) (lf 2214780937)) (node (lf 105015911276699) (lf 9150593969139103825978) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232775721031) (lf 1130525563401519142) (lf 52232775721031) (lf 52232775721031)) (node (lf 2039929) (lf 792716001010696212) (lf 2039929) (lf 2039929))) (node (node (lf 14966579355) (lf 774704903854850076) (lf 8781695128555888640080) (lf 14966579355)) (node (lf 125908377182403) (lf 14227783764) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101304989) (lf 1130531064315183192) (lf 15101304989) (lf 15101304989)) (node (lf 3522841) (lf 1071967769371164692) (lf 3522841) (lf 3522841)))) (node (node (node (lf 319495) (lf 3457383) (lf 7969714100451206758426) (lf 319495)) (node (lf 837764100167843978) (lf 900814489246040108) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 50032947060803) (lf 1130485978969063432) (lf 50032947060803) (lf 50032947060803)) (node (lf 61029942616103) (lf 8781388844198808289288) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5435957261) (lf 94567328825388) (lf 828759099599880230) (lf 5435957261)) (node (lf 12282388627) (lf 100062672371766) (lf 12282388627) (lf 12282388627)) (node (lf 16040845519) (lf 1130491477735243802) (lf 16040845519) (lf 16040845519)) (node (lf 15906480301) (lf 765688905285664780) (lf 15906480301) (lf 15906480301))) (node (node (lf 85231410240267290920763402) (lf 1035944471588290644) (lf 1044939579503476798) (lf 85231410240267290920763402)) (node (lf 12819325087) (lf 109957203279944) (lf 12819325087) (lf 12819325087)) (node (lf 66526963769431) (lf 1130507971886301232) (lf 66526963769431) (lf 66526963769431)) (node (lf 761917) (lf 891797393312530452) (lf 761917) (lf 761917))) (node (node (lf 1335331) (lf 7379535384781250838556) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 136353669906516) (lf 1630279) (lf 1630279)) (node (lf 15034212510) (lf 7969624018563054534664) (lf 15034212510) (lf 15034212510)) (node (lf 3309873) (lf 6051252714582900473878) (lf 3309873) (lf 3309873)))) (node (node (node (lf 109960827576452) (lf 3449251) (lf 8560027928508030550048) (lf 109960827576452)) (node (lf 95119232770189) (lf 94564040491052) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132727140427) (lf 1130534357481406472) (lf 51132727140427) (lf 51132727140427)) (node (lf 131407143297191) (lf 7969759126551875895304) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14027202705) (lf 1035927978913873974) (lf 7674737338654227218470) (lf 14027202705)) (node (lf 105015777091751) (lf 1035927976967716918) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912724066449) (lf 1130493677161185312) (lf 114912724066449) (lf 114912724066449)) (node (lf 974931) (lf 7969687071156861091852) (lf 974931) (lf 974931))) (node (node (lf 51129505521691) (lf 136348502523990) (lf 972891881070067792) (lf 51129505521691)) (node (lf 140750240481440) (lf 13422641224) (lf 140750240481440) (lf 140750240481440)) (node (lf 136904298930389) (lf 138004280049768) (lf 136904298930389) (lf 136904298930389)) (node (lf 17249018081) (lf 792723697592205332) (lf 17249018081) (lf 17249018081))) (node (node (lf 15235113123) (lf 7822338307344378200092) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 136347495776342) (lf 1646665) (lf 1646665)) (node (lf 123710025179297) (lf 999873890375335944) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195205) (lf 7674593214670058078230) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 7453250300183650320406) (lf 155653)) (node (lf 125905692565667) (lf 8265096193911231774748) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852103) (lf 15033172058) (lf 48933703852103) (lf 48933703852103)) (node (lf 123709890896033) (lf 6051207670890045292552) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 614411) (lf 3219847) (lf 8560081971703559094304) (lf 614411)) (node (lf 130304007577741) (lf 11543429164) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 1130493675819008012) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 7305703361494888349704) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1812127763) (lf 12214951990) (lf 7969930279830390702118) (lf 1812127763)) (node (lf 105015642841255) (lf 900822185827434554) (lf 105015642841255) (lf 105015642841255)) (node (lf 941365585509941392) (lf 1130507970812559392) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023651) (lf 7969714092754625363980) (lf 2023651) (lf 2023651))) (node (node (lf 51129505521677) (lf 9329000538) (lf 1044953873154637912) (lf 51129505521677)) (node (lf 5033746499) (lf 8265096220299510841420) (lf 5033746499) (lf 5033746499)) (node (lf 136354476007636) (lf 1130517868430622782) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195139) (lf 891803990382395412) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3490133) (lf 999900282413105174) (lf 1204363)) (node (lf 1035927981061849222) (lf 1008892085552283676) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614661) (lf 1117015860944126048) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369789603) (lf 6272586614173472079880) (lf 15369789603) (lf 15369789603))) (node (node (lf 6346382602072256233604) (lf 1105931) (lf 828753601907441700) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 136350985551916) (lf 7449468967) (lf 7449468967)) (node (lf 130305886822541) (lf 138000118136852) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835899593) (lf 7969849198544423469064) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5838921751) (lf 12482723851) (lf 1044936280029069354) (lf 5838921751)) (node (lf 34638710399003) (lf 102261695627322) (lf 34638710399003) (lf 34638710399003)) (node (lf 102762974726248130400632852) (lf 1130525563267301412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147479) (lf 909828289194442764) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228112411) (lf 868363) (lf 8191327255104513048646) (lf 4228112411)) (node (lf 46734412161093) (lf 1026932872340865100) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241869909) (lf 1130534361642156102) (lf 6241869909) (lf 6241869909)) (node (lf 3326221) (lf 891820483057057812) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 8191264178321450680342) (lf 4630683653)) (node (lf 32438747488291) (lf 7379535393577343860780) (lf 32438747488291) (lf 32438747488291)) (node (lf 128107668971721) (lf 138000118751274) (lf 128107668971721) (lf 128107668971721)) (node (lf 130307766132933) (lf 8191075019440519381000) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1302663) (lf 1116978478555529244) (lf 936849888569327652) (lf 1302663)) (node (lf 11879702701) (lf 918834386655871030) (lf 11879702701) (lf 11879702701)) (node (lf 7449731143) (lf 1130500273559961622) (lf 7449731143) (lf 7449731143)) (node (lf 13355938164705535475754) (lf 8560199052099731406856) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 5972860937) (lf 954875280248963148) (lf 7969885249331675054128) (lf 5972860937)) (node (lf 1126002723126591642) (lf 12483117114) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 65426780905495) (lf 1130507971483648042) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775325369) (lf 936831191234035732) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1318945) (lf 9150359765465805717532) (lf 1318945) (lf 1318945)) (node (lf 125907571875973) (lf 1117009263874228308) (lf 125907571875973) (lf 125907571875973)) (node (lf 1826911) (lf 630578715964833800) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 1071975465952673812) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1630343) (lf 3506539) (lf 828755800259641370) (lf 1630343)) (node (lf 26941055131661) (lf 8412634126500250615852) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 1130496974085505032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 65427854647335) (lf 7305658325498614562824) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 5436088337) (lf 94567328989228) (lf 855785095410728998) (lf 5436088337)) (node (lf 1507506) (lf 100062672404534) (lf 1507506) (lf 1507506)) (node (lf 53331750395977) (lf 1130500273828397082) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449960495) (lf 6272568601973985820684) (lf 7449960495) (lf 7449960495))) (node (node (lf 102815008792731) (lf 1117009264881107028) (lf 999906881764573252) (lf 102815008792731)) (node (lf 12819308705) (lf 1117002666804428872) (lf 12819308705) (lf 12819308705)) (node (lf 53332287332425) (lf 1130522265537675312) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105581) (lf 1071941381091704852) (lf 2105581) (lf 2105581))) (node (node (lf 6644097059) (lf 8412553052910864777244) (lf 6644097059) (lf 6644097059)) (node (lf 98531217785703672605851654) (lf 737366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332690018385) (lf 738665108095533064) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391803) (lf 7674566193072293806102) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548883) (lf 3244363) (lf 7231916392896497319958) (lf 548883)) (node (lf 125905692565637) (lf 9150539909450900865052) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964745) (lf 126450951569498) (lf 48933166964745) (lf 48933166964745)) (node (lf 141302345375905) (lf 828744803935240200) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1663115) (lf 3441021) (lf 936849888300892192) (lf 1663115)) (node (lf 1062946280693907596) (lf 94565114265644) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323595) (lf 1130507969470382092) (lf 130306155323595) (lf 130306155323595)) (node (lf 57731273498697) (lf 8191147077034557440008) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5570256915) (lf 900822189384204346) (lf 8560289140584953397286) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 918836584605384762) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728595) (lf 1130517866417356832) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 6272640659568023879692) (lf 2056403) (lf 2056403))) (node (node (lf 121506840682637) (lf 136348770959450) (lf 8560262132181328658494) (lf 121506840682637)) (node (lf 6644392003) (lf 1008918473160179788) (lf 6644392003) (lf 6644392003)) (node (lf 52233044189259) (lf 1130534361105285182) (lf 52233044189259) (lf 52233044189259)) (node (lf 3285391) (lf 101166478606356) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3424599) (lf 8191210135125922136086) (lf 1597587)) (node (lf 2617548809) (lf 9150611967044938924060) (lf 2617548809) (lf 2617548809)) (node (lf 119311039013063) (lf 136354743648356) (lf 119311039013063) (lf 119311039013063)) (node (lf 1876069) (lf 7305604282303086018568) (lf 1876069) (lf 1876069))) (node (node (lf 7527046286980775231620) (lf 900805692213133319) (lf 8191102056431446442020) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 837769592289312822) (lf 12819243183) (lf 12819243183)) (node (lf 8707854109071898132620) (lf 138001863180308) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136355080093896) (lf 7674728314962298044424) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 86871553228934) (lf 918844284475113544) (lf 8560262121186212380714) (lf 86871553228934)) (node (lf 34638576050203) (lf 1026922976333479994) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311307530437) (lf 138001058676774) (lf 119311307530437) (lf 119311307530437)) (node (lf 974903) (lf 7969885229540465754124) (lf 974903) (lf 974903))) (node (node (lf 6375858207) (lf 16643981323) (lf 8781695123058330501190) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 13691076684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510321741) (lf 1130525565817438282) (lf 6510321741) (lf 6510321741)) (node (lf 3260687) (lf 936857579513495572) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 8560262110191096102934) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 837764094731173932) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7969930299079227113608) (lf 138002266234954) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1062977070778040516) (lf 6493992579054663139336) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1695903) (lf 837764092583575559) (lf 8560262117887677497380) (lf 1695903)) (node (lf 3959873587) (lf 8486457137089800208438) (lf 3959873587) (lf 3959873587)) (node (lf 14966989007) (lf 1130511268676403222) (lf 14966989007) (lf 14966989007)) (node (lf 7315742797) (lf 8191327221019652587528) (lf 7315742797) (lf 7315742797))) (node (node (lf 1261056276323008520) (lf 112159515033676) (lf 8191327243009885143088) (lf 1261056276323008520)) (node (lf 1564735) (lf 918844281186779208) (lf 1564735) (lf 1564735)) (node (lf 103367511432038939215052822) (lf 1130517867088445482) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315186360) (lf 1071939182068416532) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10625756950164884652048) (lf 7822239228152575868956) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377182341) (lf 9150593983432754987092) (lf 125908377182341) (lf 125908377182341)) (node (lf 6510338079) (lf 6124949611188743929864) (lf 6510338079) (lf 6510338079)) (node (lf 3309863) (lf 5903651740395191353366) (lf 3309863) (lf 3309863)))) (node (node (node (lf 139273) (lf 3359091) (lf 972878684917268506) (lf 139273)) (node (lf 26941055082509) (lf 954857684774584364) (lf 26941055082509) (lf 26941055082509)) (node (lf 927853687049044106) (lf 1130511267736879112) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407277777095) (lf 8560036922513145774088) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879456909) (lf 837769595577647158) (lf 936849888703545382) (lf 11879456909)) (node (lf 34638307680279) (lf 8486511180285328752694) (lf 34638307680279) (lf 34638307680279)) (node (lf 12396644407632502292496) (lf 1130512368456482842) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040902830) (lf 7674521151578461880332) (lf 16040902830) (lf 16040902830))) (node (node (lf 711654513434574986) (lf 123151745466379) (lf 972886383511928902) (lf 711654513434574986)) (node (lf 12416589985) (lf 1008916274808094792) (lf 12416589985) (lf 12416589985)) (node (lf 5973385289) (lf 138001461477438) (lf 5973385289) (lf 5973385289)) (node (lf 7986864223) (lf 855771894291628052) (lf 7986864223) (lf 7986864223))) (node (node (lf 11476967587) (lf 7527172387765978988572) (lf 11476967587) (lf 11476967587)) (node (lf 127007083520195) (lf 15033172054) (lf 127007083520195) (lf 127007083520195)) (node (lf 12986944728738600517712) (lf 101164196724744) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522875) (lf 828752501456273430) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 8191147084731138834454) (lf 1138821)) (node (lf 6912532515) (lf 10469687324) (lf 6912532515) (lf 6912532515)) (node (lf 44535120437257) (lf 136347495776346) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445746397716005126304) (lf 7453160220494521352200) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 81000833945388945089052676) (lf 3359103) (lf 1071957877122252832) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 123156845821996) (lf 3288719403) (lf 3288719403)) (node (lf 112713566560397) (lf 1130517865075179532) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047274569) (lf 891813890416492552) (lf 7047274569) (lf 7047274569))) (node (node (lf 12013756563) (lf 102263641784378) (lf 7010555475006696325162) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 9150503897146556252218) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6107619411) (lf 1130496975964553252) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 6494019602851450667020) (lf 1728691) (lf 1728691))) (node (node (lf 120956816408716) (lf 15033171979) (lf 7969930296323065118788) (lf 120956816408716)) (node (lf 15235326147) (lf 1117004865827684428) (lf 15235326147) (lf 15235326147)) (node (lf 50033349713947) (lf 999906877268279364) (lf 50033349713947) (lf 50033349713947)) (node (lf 3449251) (lf 104465953177620) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 3440987) (lf 7969876227838769135638) (lf 872488965)) (node (lf 7046750217) (lf 1116978477548781596) (lf 7046750217) (lf 7046750217)) (node (lf 119310502125705) (lf 16643981418) (lf 119310502125705) (lf 119310502125705)) (node (lf 107598678076773038304280612) (lf 6051252706886319079432) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1187979) (lf 918820095219302428) (lf 7969759141945038684196) (lf 1187979)) (node (lf 16040452267) (lf 837769593363054646) (lf 16040452267) (lf 16040452267)) (node (lf 5436465227) (lf 122053643190292) (lf 5436465227) (lf 5436465227)) (node (lf 59930565173323) (lf 7453376393276635529224) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 2214780949) (lf 109960223211592) (lf 972878686393663536) (lf 2214780949)) (node (lf 11584825526706189451290) (lf 1116994970223067194) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 118761551708356) (lf 1130514568285077542) (lf 118761551708356) (lf 118761551708356)) (node (lf 16712130743) (lf 720658405899026452) (lf 16712130743) (lf 16712130743))) (node (node (lf 14966595743) (lf 7527046286976412385308) (lf 8781650089261079969866) (lf 14966595743)) (node (lf 125907571876035) (lf 1008922871206690900) (lf 125907571876035) (lf 125907571876035)) (node (lf 6241755165) (lf 1130531063778312272) (lf 6241755165) (lf 6241755165)) (node (lf 3227927) (lf 972888576092618772) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1105927) (lf 3457381) (lf 6272613645666841002010) (lf 1105927)) (node (lf 6862972516324592599178) (lf 102266124582956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8560262142083443753096) (lf 1130480481410842632) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1062977070777794724) (lf 7969732104954111623176) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1140957193) (lf 954857688062918700) (lf 828755801064947750) (lf 1140957193)) (node (lf 1466515) (lf 1008906378532274230) (lf 1466515) (lf 1466515)) (node (lf 16040714443) (lf 1130525562327777302) (lf 16040714443) (lf 16040714443)) (node (lf 7315497005) (lf 8781695088973470040072) (lf 7315497005) (lf 7315497005))) (node (node (lf 50031738724379) (lf 116557292945492) (lf 909831590682116158) (lf 50031738724379)) (node (lf 11732412989545260630046) (lf 954873079279550536) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66526426882133) (lf 1071950177655177258) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056379) (lf 792718200033984532) (lf 2056379) (lf 2056379))) (node (node (lf 15100813469) (lf 819740901202378780) (lf 15100813469) (lf 15100813469)) (node (lf 8412670170696942895236) (lf 126458065109076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 105784551419033653416149022) (lf 7231754255613330292744) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 7231817313704694988822) (lf 3309867) (lf 3309867)))) (node (node (node (lf 900799099506311300) (lf 3375481) (lf 6125057710773940551712) (lf 900799099506311300)) (node (lf 97318390292645) (lf 954857686116761644) (lf 97318390292645) (lf 97318390292645)) (node (lf 113263322349706) (lf 1130522262853320712) (lf 113263322349706) (lf 113263322349706)) (node (lf 128108608413863) (lf 7010528434717234380808) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14026940553) (lf 100064618528822) (lf 1071957877524906022) (lf 14026940553)) (node (lf 11437512784544503578662) (lf 1026920777712959542) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709085573325) (lf 1130525562596212762) (lf 123709085573325) (lf 123709085573325)) (node (lf 131407076245678) (lf 6272586616372495335436) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1286173) (lf 704519) (lf 936859785516154954) (lf 1286173)) (node (lf 104465954111648) (lf 125357748158536) (lf 104465954111648) (lf 104465954111648)) (node (lf 8120967257) (lf 138003206307928) (lf 8120967257) (lf 8120967257)) (node (lf 210014640652382) (lf 999887084514967572) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12013854883) (lf 8265042150715703230492) (lf 12013854883) (lf 12013854883)) (node (lf 1035937878814244998) (lf 126450951569494) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 123710025212113) (lf 909801896485748744) (lf 123710025212113) (lf 123710025212113)) (node (lf 3350935) (lf 828753600967917590) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 891813891356016662) (lf 1138823)) (node (lf 127005875298467) (lf 85769021243420) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852041) (lf 1035951066711900256) (lf 48933703852041) (lf 48933703852041)) (node (lf 7181475939) (lf 8559964864919107715080) (lf 7181475939) (lf 7181475939))) (node (node (lf 112710479126669) (lf 3473791) (lf 7969930276531855818784) (lf 112710479126669)) (node (lf 3154468903) (lf 9150611975841031946284) (lf 3154468903) (lf 3154468903)) (node (lf 114912724033677) (lf 137998775795732) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121032777) (lf 999900281473581064) (lf 8121032777) (lf 8121032777))) (node (node (lf 10182981046450943836164) (lf 1035930177937129530) (lf 891813892698193962) (lf 10182981046450943836164)) (node (lf 16711622839) (lf 9150539925943575281722) (lf 16711622839) (lf 16711622839)) (node (lf 1744981) (lf 1130511269615927332) (lf 1744981) (lf 1744981)) (node (lf 958549) (lf 8560054939110678544396) (lf 958549) (lf 958549))) (node (node (lf 2214846487) (lf 1117018060974129252) (lf 8191264204709729747014) (lf 2214846487)) (node (lf 14161633475) (lf 1117004865827717196) (lf 14161633475) (lf 14161633475)) (node (lf 12765561280206010400794) (lf 1130517868967493702) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3178765) (lf 122058139484180) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3244383) (lf 8191246163922941165590) (lf 1409392645)) (node (lf 7046832137) (lf 7822239236948668891180) (lf 7046832137) (lf 7046832137)) (node (lf 114912455598217) (lf 137999045009434) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307766132963) (lf 7231844327605877866504) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 1695889) (lf 85769020735495) (lf 7453277329477995986980) (lf 1695889)) (node (lf 1450033) (lf 109963377180726) (lf 1450033) (lf 1450033)) (node (lf 5302214727) (lf 1130491477466808342) (lf 5302214727) (lf 5302214727)) (node (lf 61030076801067) (lf 8560181037701221892104) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 5972959255) (lf 109960223342664) (lf 8560145030894435418160) (lf 5972959255)) (node (lf 105015911211163) (lf 125356808634426) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232775720983) (lf 1130531060959739942) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466164312) (lf 101165136265236) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12819095703) (lf 8264916049926136627228) (lf 8560289168072744091736) (lf 12819095703)) (node (lf 117111747322053) (lf 1117009263874195540) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832804045) (lf 1130534362850115672) (lf 14832804045) (lf 14832804045)) (node (lf 3195163) (lf 972891874627551252) (lf 3195163) (lf 3195163)))) (node (node (node (lf 581639) (lf 3359083) (lf 8191075029336124031002) (lf 581639)) (node (lf 837765199679471754) (lf 900814490588217388) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 58829979623499) (lf 1130488177992351752) (lf 58829979623499) (lf 58829979623499)) (node (lf 57731273252903) (lf 6272640657369000624136) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731785) (lf 94567328858156) (lf 7305703377987562766374) (lf 2214731785)) (node (lf 12550824099) (lf 12214517814) (lf 12550824099) (lf 12550824099)) (node (lf 8781650092566125297862) (lf 1130493676758532122) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307430383788) (lf 101164465160204) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 85232590831888008332066826) (lf 116557561544788) (lf 1071961177267748926) (lf 85232590831888008332066826)) (node (lf 12819292335) (lf 1008916274136924232) (lf 12819292335) (lf 12819292335)) (node (lf 6510288983) (lf 1130511270421233712) (lf 6510288983) (lf 6510288983)) (node (lf 1711431637323710524) (lf 936833390257324052) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 2617548835) (lf 7527109337371195686940) (lf 2617548835) (lf 2617548835)) (node (lf 47834058006599) (lf 123151745499222) (lf 47834058006599) (lf 47834058006599)) (node (lf 123160269275294) (lf 8559919828922833928200) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359031) (lf 6493974572352735019030) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1138699) (lf 3473785) (lf 6494001599448057430048) (lf 1138699)) (node (lf 130303739125925) (lf 1008900880974135340) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162635) (lf 137998104690700) (lf 59928820162635) (lf 59928820162635)) (node (lf 9076870068535266394310) (lf 8191120055436793167880) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7674638256168252833928) (lf 100064618692662) (lf 7969885243834116915238) (lf 7674638256168252833928)) (node (lf 105015777091735) (lf 126456051843126) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085556881) (lf 1130494776672829472) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 8191048000041778364428) (lf 811091) (lf 811091))) (node (node (lf 15944730714125) (lf 136348770959446) (lf 999913478834339920) (lf 15944730714125)) (node (lf 140749837828256) (lf 1117002666804592712) (lf 140749837828256) (lf 140749837828256)) (node (lf 136903762026697) (lf 138004682702958) (lf 136903762026697) (lf 136903762026697)) (node (lf 2105593) (lf 891802890870751252) (lf 2105593) (lf 2105593))) (node (node (lf 8338730055520019054755) (lf 8265060165114212745244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 16643981398) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345490641) (lf 1044909887320129544) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227973) (lf 7969741119849947774998) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 548869) (lf 3457353) (lf 7969759134248457289750) (lf 548869)) (node (lf 15369281699) (lf 8486457122796149047324) (lf 15369281699) (lf 15369281699)) (node (lf 57729796874311) (lf 1117015860944044122) (lf 57729796874311) (lf 57729796874311)) (node (lf 141302345441489) (lf 6124994647185017716744) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1155211) (lf 3375485) (lf 855785095008075808) (lf 1155211)) (node (lf 130303739076749) (lf 1116987273641639980) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 1130494775330652172) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870067985174806694) (lf 7453277314084833198088) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3422740499) (lf 1116992772206690358) (lf 8560226090190170095654) (lf 3422740499)) (node (lf 105015642841239) (lf 900822186095870010) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008921229322190992) (lf 1130511269347491872) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023635) (lf 7969732107153134878732) (lf 2023635) (lf 2023635))) (node (node (lf 33537050976269) (lf 737291) (lf 1044957171689521246) (lf 33537050976269)) (node (lf 5570617411) (lf 954875278302806092) (lf 5570617411) (lf 5570617411)) (node (lf 136354006204616) (lf 1130522266477199422) (lf 136354006204616) (lf 136354006204616)) (node (lf 3219847) (lf 936839987327189012) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3539285) (lf 1044936278686892054) (lf 1335435)) (node (lf 1035927981531652230) (lf 123155772080156) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125765) (lf 136354475212896) (lf 119310502125765) (lf 119310502125765)) (node (lf 15504007363) (lf 828747002958528520) (lf 15504007363) (lf 15504007363))) (node (node (lf 7526974222789667537028) (lf 774704907143184412) (lf 7305658340891777351716) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 7379535399074901999670) (lf 7449600047) (lf 7449600047)) (node (lf 8707854109071898132676) (lf 138000520839188) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1117020816129425608) (lf 8560145008904202862600) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 84023517546408279781031942) (lf 12483387450) (lf 7453340383171314171946) (lf 84023517546408279781031942)) (node (lf 33539064422427) (lf 12482953274) (lf 33539064422427) (lf 33539064422427)) (node (lf 102762974708232082422267924) (lf 1130534359360454692) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147447) (lf 936849886958714892) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375596059) (lf 1138794) (lf 8560262136579375169606) (lf 6375596059)) (node (lf 55531042054213) (lf 125358016593996) (lf 55531042054213) (lf 55531042054213)) (node (lf 6241869901) (lf 1130517869235929162) (lf 6241869901) (lf 6241869901)) (node (lf 3162383) (lf 972885277557686292) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630814725) (lf 3440993) (lf 7969930271034297679894) (lf 4630814725)) (node (lf 58827831894059) (lf 7527109346167288709164) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311039013001) (lf 138000521404464) (lf 119311039013001) (lf 119311039013001)) (node (lf 130307766132901) (lf 8560009900915381501960) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1433735) (lf 1116978478823964700) (lf 999900283352629284) (lf 1433735)) (node (lf 11879686289) (lf 112162400469046) (lf 11879686289) (lf 11879686289)) (node (lf 7449862223) (lf 101165137043478) (lf 7449862223) (lf 7449862223)) (node (lf 13355929156955920744490) (lf 7969930263337716285448) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 5972959241) (lf 112159246434380) (lf 8560181059691454447664) (lf 5972959241)) (node (lf 4094124077) (lf 1116994970223198266) (lf 4094124077) (lf 4094124077)) (node (lf 103367511432038939215151174) (lf 1130511270018580522) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956054201) (lf 972859988789870612) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6509830173) (lf 6863008536317934354460) (lf 6509830173) (lf 6509830173)) (node (lf 125908377247941) (lf 8412724220483030745172) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332690034775) (lf 5534653800828964536328) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326241) (lf 1044957166320730132) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1122313) (lf 3285391) (lf 828759098794573850) (lf 1122313)) (node (lf 59926672416811) (lf 918828889097732140) (lf 59926672416811) (lf 59926672416811)) (node (lf 99740291233317385855918090) (lf 1130500272620437512) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 108203214782563847118798918) (lf 7674593206973476683784) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5436219409) (lf 11543085067) (lf 882806693175001126) (lf 5436219409)) (node (lf 1458340) (lf 12214550582) (lf 1458340) (lf 1458340)) (node (lf 53331750363153) (lf 138001058578458) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449927759) (lf 828744804203675660) (lf 7449927759) (lf 7449927759))) (node (node (lf 102814874558611) (lf 9060434006) (lf 1044942878038360132) (lf 102814874558611)) (node (lf 17248542905) (lf 1008916274136957000) (lf 17248542905) (lf 17248542905)) (node (lf 66526963769429) (lf 1130525564072607792) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105565) (lf 765699900402040852) (lf 2105565) (lf 2105565))) (node (node (lf 3422904355) (lf 837755299711893532) (lf 3422904355) (lf 3422904355)) (node (lf 98531217821735768226848774) (lf 136347495645270) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 53332690018337) (lf 747672307484491784) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440955) (lf 7969714098252183502870) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548899) (lf 3260747) (lf 7305703369191469744150) (lf 548899)) (node (lf 15369281669) (lf 85767947468828) (lf 15369281669) (lf 15369281669)) (node (lf 57729259986953) (lf 15435874394) (lf 57729259986953) (lf 57729259986953)) (node (lf 9445746397716005191888) (lf 7010438362724686807048) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1155085) (lf 3473789) (lf 972878685319921696) (lf 1155085)) (node (lf 1062944631225090188) (lf 11543461932) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082829) (lf 1130511268005314572) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047274597) (lf 8560081958509419560968) (lf 7047274597) (lf 7047274597))) (node (node (lf 10403111059) (lf 918836587625283642) (lf 8781650069469870669862) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 8486421110491804434490) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839167571) (lf 1130525562998865952) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 6494001588452941152268) (lf 2056371) (lf 2056371))) (node (node (lf 87971467575436) (lf 1035951068658057312) (lf 7674737355146901635140) (lf 87971467575436)) (node (lf 13356277955) (lf 1026932871938097228) (lf 13356277955) (lf 13356277955)) (node (lf 51133398212635) (lf 1130512371275055172) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293443) (lf 972870983906312212) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597603) (lf 3490135) (lf 7305793441184017317910) (lf 1597603)) (node (lf 7046750245) (lf 1035913683316555804) (lf 7046750245) (lf 7046750245)) (node (lf 128107132035271) (lf 15435907174) (lf 128107132035271) (lf 128107132035271)) (node (lf 59930430971973) (lf 7674539163777948139528) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 385041) (lf 900805696441352220) (lf 8560036937906308562980) (lf 385041)) (node (lf 16040468655) (lf 8264979114614571089974) (lf 16040468655) (lf 16040468655)) (node (lf 8707854107422429315212) (lf 138001997414420) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136355080077512) (lf 7969876220142187741192) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 100065692762246) (lf 954873081225707592) (lf 8560289142783976652842) (lf 100065692762246)) (node (lf 32439015923739) (lf 1035930175722438714) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510599237829) (lf 1130507971215212582) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798647) (lf 8560226075896518934540) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805829787) (lf 16644137080) (lf 8191291228506517274698) (lf 10805829787)) (node (lf 97926681115941660810297348) (lf 1117004865827848268) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510321693) (lf 1130531063375659082) (lf 6510321693) (lf 6510321693)) (node (lf 3293455) (lf 972886377069330452) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074117765) (lf 3375461) (lf 8781623039076013375510) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 8264979109117012951084) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8560226109437932765320) (lf 138002668888144) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1062977070778040484) (lf 828752500516749320) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1695919) (lf 900814492802809900) (lf 8560289139485441769508) (lf 1695919)) (node (lf 1499315) (lf 954863183674900534) (lf 1499315) (lf 1499315)) (node (lf 16040730831) (lf 1130512368188047382) (lf 16040730831) (lf 16040730831)) (node (lf 7315742765) (lf 8560262102494514708488) (lf 7315742765) (lf 7315742765))) (node (node (lf 1269787) (lf 13691314252) (lf 8560262124484747264048) (lf 1269787)) (node (lf 4228341815) (lf 112163608428616) (lf 4228341815) (lf 4228341815)) (node (lf 1777753) (lf 1130522265135022122) (lf 1777753) (lf 1777753)) (node (lf 1153058410315055288) (lf 720660604922314772) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10805829789) (lf 819740900128636956) (lf 10805829789) (lf 10805829789)) (node (lf 8412670172896167502018) (lf 125358553464916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376087639) (lf 6272523563778688778248) (lf 6376087639) (lf 6376087639)) (node (lf 3195179) (lf 6272586621870053474326) (lf 3195179) (lf 3195179)))) (node (node (node (lf 598025) (lf 3391859) (lf 999900282681540634) (lf 598025)) (node (lf 90673421238059478307651620) (lf 954857685043019820) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 927853687049044106) (lf 1130512367248523272) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407277777063) (lf 8781397851398063046664) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14026940557) (lf 900819990092513334) (lf 972878685722574886) (lf 14026940557)) (node (lf 30239992635415) (lf 1008906379203444790) (lf 30239992635415) (lf 30239992635415)) (node (lf 12396644407632502259728) (lf 1130514567479771162) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 131407076245678) (lf 7969669056758351577100) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 837756402579759242) (lf 125353386082390) (lf 999907981276201030) (lf 837756402579759242)) (node (lf 17248493745) (lf 123158724870216) (lf 17248493745) (lf 17248493745)) (node (lf 8120901717) (lf 138001998348358) (lf 8120901717) (lf 8120901717)) (node (lf 7986864191) (lf 882793492458504212) (lf 7986864191) (lf 7986864191))) (node (node (lf 12013838499) (lf 7822320292945868685340) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 1117015860944044118) (lf 127007486189767) (lf 127007486189767)) (node (lf 12986944728738600517664) (lf 855758700151996424) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211583) (lf 7674584207470803320854) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 8560081966206000955414) (lf 1204357)) (node (lf 3691372583) (lf 1116978477548617756) (lf 3691372583) (lf 3691372583)) (node (lf 48933166948361) (lf 16643981402) (lf 48933166948361) (lf 48933166948361)) (node (lf 9445746397715736690848) (lf 7674521149379438624776) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 8560172043696106668064) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 9150593961442522431532) (lf 3288719399) (lf 3288719399)) (node (lf 130305886871693) (lf 999876090942701580) (lf 130305886871693) (lf 130305886871693)) (node (lf 66527500738633) (lf 909828288926007304) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161240211) (lf 102263641817146) (lf 7969786166841337839658) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 954865381624414266) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916739) (lf 1130500274499485732) (lf 14295916739) (lf 14295916739)) (node (lf 1126035161941164210) (lf 828755799320117260) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 120957017759884) (lf 15301927012) (lf 8560226106682844512324) (lf 120957017759884)) (node (lf 13624729795) (lf 1008918473160212556) (lf 13624729795) (lf 13624729795)) (node (lf 12765570287955625001034) (lf 1130525565414785092) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3514795) (lf 108863999754260) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 3473755) (lf 8560172038198548529174) (lf 1409359877)) (node (lf 3288637449) (lf 136349911810076) (lf 3288637449) (lf 3288637449)) (node (lf 128106595147913) (lf 137997837049864) (lf 128106595147913) (lf 128106595147913)) (node (lf 107598678058756990325784612) (lf 6125039683181291503624) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1187975) (lf 85770967367708) (lf 8560054952304818077732) (lf 1187975)) (node (lf 12819226791) (lf 102266795671606) (lf 12819226791) (lf 12819226791)) (node (lf 5436465223) (lf 138003608223764) (lf 5436465223) (lf 5436465223)) (node (lf 59930565173291) (lf 7674737322161552801800) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1543675913) (lf 109960491647048) (lf 1044936280431722544) (lf 1543675913)) (node (lf 11584834533905444192282) (lf 8412724206189379584058) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 120960574963908) (lf 1130517866820010022) (lf 120960574963908) (lf 120960574963908)) (node (lf 16577781943) (lf 747680004065902612) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671579287) (lf 7822194192156302082076) (lf 8560262142076933308496) (lf 10671579287)) (node (lf 117111747289283) (lf 1026937269984608340) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101305045) (lf 1130534362313244752) (lf 15101305045) (lf 15101305045)) (node (lf 3326231) (lf 999910174259494932) (lf 3326231) (lf 3326231)))) (node (node (node (lf 73735) (lf 3506533) (lf 828750302701420570) (lf 73735)) (node (lf 783720904639398026) (lf 9150422824656682041388) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1663051) (lf 74774642589704) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 8191093033839028895752) (lf 1892455) (lf 1892455))) (node (node (lf 2214731789) (lf 954857688331354156) (lf 7010528451209908797478) (lf 2214731789)) (node (lf 12550856883) (lf 1026920777310191670) (lf 12550856883) (lf 12550856883)) (node (lf 14966972615) (lf 1130531059885998102) (lf 14966972615) (lf 14966972615)) (node (lf 15906676941) (lf 675616911396077580) (lf 15906676941) (lf 15906676941))) (node (node (lf 50031738740763) (lf 116557561413716) (lf 972881985465417790) (lf 50031738740763)) (node (lf 12819325111) (lf 116561655005256) (lf 12819325111) (lf 12819325111)) (node (lf 5973401685) (lf 1130534359763107882) (lf 5973401685) (lf 5973401685)) (node (lf 893021) (lf 101165404733460) (lf 893021) (lf 893021))) (node (node (lf 15100813457) (lf 100066027552796) (lf 15100813457) (lf 15100813457)) (node (lf 8412670172895966150788) (lf 14227947604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15034212558) (lf 7305541231908302716936) (lf 15034212558) (lf 15034212558)) (node (lf 3391789) (lf 7674539171474529533974) (lf 3391789) (lf 3391789)))) (node (node (node (lf 109960357789828) (lf 3408249) (lf 6493992592248802672672) (lf 109960357789828)) (node (lf 97318390292621) (lf 116559775957036) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 1130525561388253192) (lf 1679437) (lf 1679437)) (node (lf 131407143526599) (lf 7305676339897124077576) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879587985) (lf 100064886997046) (lf 8560145025396877279270) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 125356540198966) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709085573321) (lf 1130531060154433562) (lf 123709085573321) (lf 123709085573321)) (node (lf 958547) (lf 828747003226963980) (lf 958547) (lf 958547))) (node (node (lf 18143888236565) (lf 1106006) (lf 999910180299456586) (lf 18143888236565)) (node (lf 140750240546992) (lf 9150611991234194735176) (lf 140750240546992) (lf 140750240546992)) (node (lf 8120901705) (lf 122058139672670) (lf 8120901705) (lf 8120901705)) (node (lf 210014640652350) (lf 1044923081459761172) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 15235080355) (lf 109961632350236) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177416278150) (lf 15435874390) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 123710025212065) (lf 936823494652624904) (lf 123710025212065) (lf 123710025212065)) (node (lf 3547567) (lf 7231871356900223533078) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 909828289865531414) (lf 1204359)) (node (lf 127005875364007) (lf 10469720092) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 126458870415456) (lf 57729796874249) (lf 57729796874249)) (node (lf 7181492323) (lf 8781325793804024987656) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552868493) (lf 3506559) (lf 8560262115688654241824) (lf 112711552868493)) (node (lf 4228243499) (lf 126455380754476) (lf 4228243499) (lf 4228243499)) (node (lf 121510062301325) (lf 137999044263956) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835916005) (lf 1044936277747367944) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1237015) (lf 102261695397895) (lf 909828291207708714) (lf 1237015)) (node (lf 2039993) (lf 102260621885498) (lf 2039993) (lf 2039993)) (node (lf 51133264076869) (lf 1130512369127571492) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023543) (lf 7969786150348663422988) (lf 2023543) (lf 2023543))) (node (node (lf 4228128799) (lf 126453166194790) (lf 8781560015069509140550) (lf 4228128799)) (node (lf 15235375299) (lf 1008918473831350348) (lf 15235375299) (lf 15235375299)) (node (lf 12765570287405265141786) (lf 1130522267014070342) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195149) (lf 127555697704980) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3277151) (lf 8560181045397803286550) (lf 2483134469)) (node (lf 1400875) (lf 819749696221659180) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 137999447662624) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108474425541) (lf 7305631303900850290696) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1302667) (lf 85771235967004) (lf 7969786163542802956324) (lf 1302667)) (node (lf 3288719405) (lf 9150485880549023481910) (lf 3288719405) (lf 3288719405)) (node (lf 6375989323) (lf 1130493676490096662) (lf 6375989323) (lf 6375989323)) (node (lf 61030076604459) (lf 7674755336560062316552) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5972877321) (lf 109960491778120) (lf 7305793455477668479024) (lf 5972877321)) (node (lf 1126004372998078634) (lf 9150611983537613340730) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 48934106488855) (lf 1130534359494672422) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693419988264583272) (lf 855766396733407252) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14966579351) (lf 8412490002516081475612) (lf 8781695132953935151192) (lf 14966579351)) (node (lf 125907840344261) (lf 1008922871206723668) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832803997) (lf 1130531064717836382) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 1044949469739221012) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122439) (lf 3391851) (lf 6272640667264605274138) (lf 1122439)) (node (lf 1417261) (lf 109962706092076) (lf 1417261) (lf 1417261)) (node (lf 58829979639883) (lf 1130491476527284232) (lf 58829979639883) (lf 58829979639883)) (node (lf 56631493189671) (lf 6494001586253917896712) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 3288473609) (lf 1008900883591462956) (lf 7969786164642314584102) (lf 3288473609)) (node (lf 12550824083) (lf 1116992771199778870) (lf 12550824083) (lf 12550824083)) (node (lf 1712209) (lf 1130494776270176282) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 855760899175251980) (lf 1957999) (lf 1957999))) (node (node (lf 85232590957989897477251082) (lf 14228185172) (lf 909834889216999492) (lf 85232590957989897477251082)) (node (lf 12819292319) (lf 1026930672914841672) (lf 12819292319) (lf 12819292319)) (node (lf 66526426882121) (lf 1130512369932877872) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105595) (lf 972862187813158932) (lf 2105595) (lf 2105595))) (node (node (lf 2885984291) (lf 7822257242551085383708) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 125351037190230) (lf 56630687899719) (lf 56630687899719)) (node (lf 123160269275294) (lf 675614712372822024) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424567) (lf 828750302432985110) (lf 3424567) (lf 3424567)))) (node (node (node (lf 106507) (lf 3506553) (lf 828753601639006240) (lf 106507)) (node (lf 130303739125901) (lf 1026915279752052780) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921869) (lf 1130485979237498892) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266394278) (lf 8560054936911655288840) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1204243) (lf 100064887128118) (lf 8191246172719034187814) (lf 1204243)) (node (lf 135802505339063) (lf 12214681654) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085524113) (lf 1130496975696117792) (lf 123709085524113) (lf 123709085524113)) (node (lf 679987) (lf 6272613637970259607564) (lf 679987) (lf 679987))) (node (node (lf 18143888187405) (lf 123154631229530) (lf 1044949475108126800) (lf 18143888187405)) (node (lf 1597507) (lf 136352864600136) (lf 1597507) (lf 1597507)) (node (lf 136904298930377) (lf 1130511271360757822) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105569) (lf 765703198936973332) (lf 2105569) (lf 2105569))) (node (node (lf 1351717) (lf 918820093004709916) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 1026943867054456922) (lf 48933166964805) (lf 48933166964805)) (node (lf 123710025113761) (lf 1071931485487005704) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162439) (lf 8191102048734865047574) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 548871) (lf 3162443) (lf 8781415873493153955862) (lf 548871)) (node (lf 11611185285) (lf 954848890023739420) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453641) (lf 15301640282) (lf 44535120453641) (lf 44535120453641)) (node (lf 123709622460577) (lf 6272568599774962565128) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1269899) (lf 3391869) (lf 882806692772347936) (lf 1269899)) (node (lf 792728653582860428) (lf 1008900880974168108) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082885) (lf 1130496974353940492) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908841) (lf 7674638242969750470664) (lf 1908841) (lf 1908841))) (node (node (lf 5570224147) (lf 1116992772475125814) (lf 8191327237512327004198) (lf 5570224147)) (node (lf 105015642742935) (lf 8486403096093294919738) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008921229322158224) (lf 1130512368859136032) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023603) (lf 8191093036038052151308) (lf 2023603) (lf 2023603))) (node (node (lf 88521223397517) (lf 1138778) (lf 1071978769453793374) (lf 88521223397517)) (node (lf 6644359235) (lf 116561923440716) (lf 6644359235) (lf 6644359235)) (node (lf 136354476007624) (lf 1130525565012131902) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227907) (lf 1044926379994693652) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3359063) (lf 1071957876451164182) (lf 1597579)) (node (lf 8486322024707295297670) (lf 9150593952646429409308) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147973) (lf 126459138850916) (lf 128106595147973) (lf 128106595147973)) (node (lf 15504007331) (lf 7010456377123196321800) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046280383705464964) (lf 819740903148535836) (lf 7674593222366639472676) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 7527109351664846848054) (lf 11879702699) (lf 11879702699)) (node (lf 8117504253868195217548) (lf 16845832212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136355080093924) (lf 7305793433487435923464) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 100615985488019) (lf 1116994971498381370) (lf 7969885246033140170794) (lf 100615985488019)) (node (lf 34638576115755) (lf 1116994970223034426) (lf 34638576115755) (lf 34638576115755)) (node (lf 102762974726246480931749908) (lf 1130496976098770982) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974951) (lf 999900281742016524) (lf 974951) (lf 974951))) (node (node (lf 4228112407) (lf 136348770959466) (lf 8560289158177139441734) (lf 4228112407)) (node (lf 55531042086981) (lf 9150611993433217990732) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241869853) (lf 1130522267282505802) (lf 6241869853) (lf 6241869853)) (node (lf 3211535) (lf 1044942872669356052) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 8560226081394077073430) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 7822257251347178405932) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107132035209) (lf 138001460928574) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474179749) (lf 6125057697579801018376) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1695879) (lf 819749693805658123) (lf 1044936279626416164) (lf 1695879)) (node (lf 97318457409680) (lf 9150503894947532996662) (lf 97318457409680) (lf 97318457409680)) (node (lf 14027448523) (lf 138001058545686) (lf 14027448523) (lf 14027448523)) (node (lf 1941613) (lf 8191291192222633558024) (lf 1941613) (lf 1941613))) (node (node (lf 1261056276323024916) (lf 112159514902604) (lf 7969930285327948841008) (lf 1261056276323024916)) (node (lf 4094124061) (lf 136351925076026) (lf 4094124061) (lf 4094124061)) (node (lf 103367511432038939215151126) (lf 1130512369530224682) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136904835801273) (lf 999881586956746772) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 53328528777233) (lf 7379517370382741323804) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289221) (lf 1008922871877861460) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510338139) (lf 5903588682303826657288) (lf 6510338139) (lf 6510338139)) (node (lf 3227943) (lf 1071978764487606292) (lf 3227943) (lf 3227943)))) (node (node (node (lf 73733) (lf 3309935) (lf 882806692369694746) (lf 73733)) (node (lf 24741897609229) (lf 112161729380396) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385788735498) (lf 138001058430984) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108203214782563847118798886) (lf 7969741112153366380552) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9731940489) (lf 11543863340) (lf 891813892429758502) (lf 9731940489)) (node (lf 1507492) (lf 1116992771199811638) (lf 1507492) (lf 1507492)) (node (lf 101553310987325458780586000) (lf 1130507970409906202) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13503516619794991923246) (lf 7231799293808627335180) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 102815008776339) (lf 9328869462) (lf 1071964475802632260) (lf 102815008776339)) (node (lf 12819243169) (lf 109958277054536) (lf 12819243169) (lf 12819243169)) (node (lf 6510288981) (lf 1130531061630828592) (lf 6510288981) (lf 6510288981)) (node (lf 1941725) (lf 792721498568917012) (lf 1941725) (lf 1941725))) (node (node (lf 6644129827) (lf 102265050841116) (lf 6644129827) (lf 6644129827)) (node (lf 98531217821735768159698950) (lf 1026943867054456918) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332689952801) (lf 765686706262409224) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473723) (lf 8191075027137100775446) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 7674638250666331865110) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 1008892084881113116) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852101) (lf 1117019159478976602) (lf 48933703852101) (lf 48933703852101)) (node (lf 8302034753247350751392) (lf 7231799291609604079624) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 42334217805837) (lf 3506557) (lf 999900283084193824) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 1116987273641672748) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121509793849541) (lf 1130512367516958732) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500755017) (lf 855785093397463048) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 12013723795) (lf 918836587893719098) (lf 8781695105466144456742) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 918836585679126586) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6107603027) (lf 1130534359092019232) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 828753600296828940) (lf 1859795) (lf 1859795))) (node (node (lf 120957017759898) (lf 123154631311456) (lf 7969885260326791331908) (lf 120957017759898)) (node (lf 13624713411) (lf 112157300277324) (lf 13624713411) (lf 13624713411)) (node (lf 52232909905995) (lf 1130514570298343492) (lf 52232909905995) (lf 52232909905995)) (node (lf 3318163) (lf 936845484885409812) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7453367393773962166294) (lf 7158066364012550996100)) (node (lf 3288653833) (lf 126454307012636) (lf 3288653833) (lf 3288653833)) (node (lf 114912455614601) (lf 1117019159479009382) (lf 114912455614601) (lf 114912455614601)) (node (lf 57731139018789) (lf 8191047997842755108872) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 253963) (lf 900805696709787676) (lf 8781397866791225835556) (lf 253963)) (node (lf 11745452199) (lf 8412553067204515938358) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898083468) (lf 138002265882644) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61030211084363) (lf 8191237149027105013768) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 100066162565254) (lf 109960223178824) (lf 855785096081817648) (lf 100066162565254)) (node (lf 11584834534455804051498) (lf 102261695660090) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 990910679573217476) (lf 1130511269750145062) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986667575) (lf 8781650055176219508748) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805829783) (lf 6715389547731715719196) (lf 8560262138778398425162) (lf 10805829783)) (node (lf 97926681115943860034904068) (lf 136353133035596) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6241820749) (lf 1130534361910591562) (lf 6241820749) (lf 6241820749)) (node (lf 3326223) (lf 999907975236206612) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221601413) (lf 3391845) (lf 8560289131788860375062) (lf 13221601413)) (node (lf 102816082665643) (lf 8412553061706957799468) (lf 102816082665643) (lf 102816082665643)) (node (lf 8560262138234951729288) (lf 138003608412254) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1044961022799544484) (lf 7453223270889304653832) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 7600842271574581133446) (lf 918828891043889196) (lf 8781695104366632828964) (lf 7600842271574581133446)) (node (lf 1532083) (lf 116560447045686) (lf 1532083) (lf 1532083)) (node (lf 13893198023) (lf 1130514567211335702) (lf 13893198023) (lf 13893198023)) (node (lf 7315693645) (lf 8781623031379431981064) (lf 7315693645) (lf 7315693645))) (node (node (lf 32437539397651) (lf 1117004866834595916) (lf 882809992917844030) (lf 32437539397651)) (node (lf 4228341807) (lf 954873077937373256) (lf 4228341807) (lf 4228341807)) (node (lf 53332287348821) (lf 1130525563669954602) (lf 53332287348821) (lf 53332287348821)) (node (lf 1121531562716496056) (lf 747682203089190932) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 15100813471) (lf 8412535038512355262492) (lf 15100813471) (lf 15100813471)) (node (lf 7822338331541218279556) (lf 9150611997831264501844) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376087631) (lf 6493884492663606050824) (lf 6376087631) (lf 6376087631)) (node (lf 3244331) (lf 828747003898052630) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79174032212100) (lf 3424627) (lf 1044936278955327514) (lf 79174032212100)) (node (lf 90673421238057828838834188) (lf 8265096202707324796972) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 113263389532298) (lf 1130514566271811592) (lf 113263389532298) (lf 113263389532298)) (node (lf 135805324288199) (lf 6494019600652427411464) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10805715081) (lf 918834388870463542) (lf 999900283486847014) (lf 10805715081)) (node (lf 34638307581975) (lf 123157516910646) (lf 34638307581975) (lf 34638307581975)) (node (lf 12396644407632368042000) (lf 1130517866014703642) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040706222) (lf 8191029985643268849676) (lf 16040706222) (lf 16040706222))) (node (node (lf 837755303000948874) (lf 126452897726550) (lf 1044943977549987910) (lf 837755303000948874)) (node (lf 17248493729) (lf 9150593976835685220424) (lf 17248493729) (lf 17248493729)) (node (lf 66526963769417) (lf 138002266783818) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986733119) (lf 891800691847462932) (lf 7986733119) (lf 7986733119))) (node (node (lf 15235063971) (lf 900805693153017884) (lf 15235063971) (lf 15235063971)) (node (lf 927851487757353094) (lf 15301640278) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 12986944727638820388896) (lf 882780298318872584) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244351) (lf 7969732112650693017622) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 855785094336987158) (lf 1335429)) (node (lf 6912663591) (lf 1026906483659063324) (lf 6912663591) (lf 6912663591)) (node (lf 57729259970569) (lf 125359358771296) (lf 57729259970569) (lf 57729259970569)) (node (lf 9445746396616225063072) (lf 7969669054559328321544) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 81000834017453136398098442) (lf 3408255) (lf 7969885240535582031904) (lf 81000834017453136398098442)) (node (lf 4228259887) (lf 1026915280154820652) (lf 4228259887) (lf 4228259887)) (node (lf 121510062301381) (lf 1130525561656688652) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121032805) (lf 936849886690279432) (lf 8121032805) (lf 8121032805))) (node (node (lf 945853788618670227) (lf 102263910252602) (lf 8560081977201117233194) (lf 945853788618670227)) (node (lf 1515703) (lf 954865382698156090) (lf 1515703) (lf 1515703)) (node (lf 14295916691) (lf 138001058660388) (lf 14295916691) (lf 14295916691)) (node (lf 991349) (lf 7453250294686092181516) (lf 991349) (lf 991349))) (node (node (lf 1302559) (lf 15301640203) (lf 8560262135479863541828) (lf 1302559)) (node (lf 14161600707) (lf 112157300310092) (lf 14161600707) (lf 14161600707)) (node (lf 12765570287955625000986) (lf 1130534361507938372) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3547567) (lf 114361557975060) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 7674737329858134196246) (lf 2483101701)) (node (lf 7046832165) (lf 6863008545114027376684) (lf 7046832165) (lf 7046832165)) (node (lf 119311039013061) (lf 137998105485324) (lf 119311039013061) (lf 119311039013061)) (node (lf 107598678076771388835266596) (lf 6493974564656153624584) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1302673) (lf 85771235835932) (lf 828759099465662500) (lf 1302673)) (node (lf 16040452263) (lf 9150422830154240180278) (lf 16040452263) (lf 16040452263)) (node (lf 6376005711) (lf 138004682096660) (lf 6376005711) (lf 6376005711)) (node (lf 59930564976683) (lf 7969885227341442498568) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 5972877333) (lf 1008916276754251848) (lf 1071957878195994672) (lf 5972877333)) (node (lf 105015911276715) (lf 123157785346106) (lf 105015911276715) (lf 105015911276715)) (node (lf 120960776315076) (lf 999890384593862694) (lf 120960776315076) (lf 120960776315076)) (node (lf 136356019617974) (lf 765694402843820052) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 12819095707) (lf 774704903586414620) (lf 8560289163674697580624) (lf 12819095707)) (node (lf 125907840311491) (lf 116555346788436) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101305037) (lf 1130525566756962392) (lf 15101305037) (lf 15101305037)) (node (lf 3490073) (lf 1044946171204288532) (lf 3490073) (lf 3490073)))) (node (node (node (lf 188423) (lf 3408231) (lf 7010483408616565243930) (lf 188423)) (node (lf 837765199746654346) (lf 7822320301741961707564) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 50033081294923) (lf 137997836255240) (lf 50033081294923) (lf 50033081294923)) (node (lf 61029942616135) (lf 8560027915313891016712) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288473613) (lf 94567060389932) (lf 7453250308979743342630) (lf 3288473613)) (node (lf 12282388643) (lf 1035927976699150390) (lf 12282388643) (lf 12282388643)) (node (lf 16040714439) (lf 1130534358420930582) (lf 16040714439) (lf 16040714439)) (node (lf 15906676909) (lf 693631310173995020) (lf 15906676909) (lf 15906676909))) (node (node (lf 50031738707987) (lf 1008922874092453972) (lf 999903583229689918) (lf 50031738707987)) (node (lf 12819325103) (lf 9150539933640156676168) (lf 12819325103) (lf 12819325103)) (node (lf 53332287348809) (lf 138001058758704) (lf 53332287348809) (lf 53332287348809)) (node (lf 892989) (lf 855768595756695572) (lf 892989) (lf 892989))) (node (node (lf 1008894837821505680) (lf 9150404801462079504412) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172896167501956) (lf 1117009263874359380) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123160269275294) (lf 7674476113383164837896) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457325) (lf 8191048005539336503318) (lf 3457325) (lf 3457325)))) (node (node (node (lf 109960827576454) (lf 3424633) (lf 828752502127362080) (lf 109960827576454)) (node (lf 130304007577771) (lf 9150539918246993887276) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388921925) (lf 1130531058946473992) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805726941383) (lf 7453250292487068925960) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14027071633) (lf 1008906381418037302) (lf 7969876236634862157862) (lf 14027071633)) (node (lf 101717107957927) (lf 9150611981338590085174) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085556937) (lf 1130534358689366042) (lf 123709085556937) (lf 123709085556937)) (node (lf 974947) (lf 7010456379322219577356) (lf 974947) (lf 974947))) (node (node (lf 18143888236557) (lf 704523) (lf 1044946176573243466) (lf 18143888236557)) (node (lf 140750240546976) (lf 126457259802696) (lf 140750240546976) (lf 140750240546976)) (node (lf 123709622493385) (lf 138003608961118) (lf 123709622493385) (lf 123709622493385)) (node (lf 210014640521278) (lf 747687700647411732) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12013887651) (lf 9150485866255372320796) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177349128326) (lf 868438) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 123710025179345) (lf 972852292208459784) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178821) (lf 7305658333195195957270) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 936849887629803542) (lf 1335431)) (node (lf 819750800901554310) (lf 1116978477548650524) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745161) (lf 9150621011627589025888) (lf 57730333745161) (lf 57730333745161)) (node (lf 15504023779) (lf 5903651732698609958920) (lf 15504023779) (lf 15504023779))) (node (node (lf 112710479093893) (lf 3539327) (lf 6272640672762163413028) (lf 112710479093893)) (node (lf 7449468971) (lf 11543593004) (lf 7449468971) (lf 7449468971)) (node (lf 130306155323533) (lf 137999446966292) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108608659657) (lf 1071957875511640072) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3691241495) (lf 102263641948218) (lf 972878685991010346) (lf 3691241495)) (node (lf 1531963) (lf 1008908577555529786) (lf 1531963) (lf 1531963)) (node (lf 48933972254741) (lf 1130514568150859812) (lf 48933972254741) (lf 48933972254741)) (node (lf 991351) (lf 8560081960708442816524) (lf 991351) (lf 991351))) (node (node (lf 6375612447) (lf 15436144742) (lf 7969930297422576746566) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 123158993305676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1810525) (lf 1130525565549002822) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 891817184522125332) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 7674755344256643710998) (lf 4630618117)) (node (lf 32438747504683) (lf 100067101294636) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502109321) (lf 137999716098084) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108474425509) (lf 7674566185375712411656) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1433739) (lf 10470088732) (lf 8560081973902582349860) (lf 1433739)) (node (lf 3288702993) (lf 918834385582129206) (lf 3288702993) (lf 3288702993)) (node (lf 7449731147) (lf 1130494776001740822) (lf 7449731147) (lf 7449731147)) (node (lf 58830516477995) (lf 7969903241739952013320) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214764553) (lf 13422878792) (lf 7969876242132420296752) (lf 2214764553)) (node (lf 1126004372998078618) (lf 1035930175990972474) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 47834326425623) (lf 1130500274902138922) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693419988264583256) (lf 891795194289242132) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14966841503) (lf 774704904928591900) (lf 8781695136252470034526) (lf 14966841503)) (node (lf 125908377215173) (lf 116555346821204) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832738461) (lf 1130534363252768862) (lf 14832738461) (lf 14832738461)) (node (lf 3178785) (lf 999917870841004052) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1237127) (lf 3441003) (lf 828753601236353050) (lf 1237127)) (node (lf 26941055131685) (lf 918828888023990316) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979607107) (lf 1130493675550572552) (lf 58829979607107) (lf 58829979607107)) (node (lf 65428391780423) (lf 828753600028393480) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 5435957257) (lf 1008900883859898412) (lf 8191147093527231856678) (lf 5435957257)) (node (lf 12416606373) (lf 1026920777310224438) (lf 12416606373) (lf 12416606373)) (node (lf 44535523156041) (lf 765696606900404250) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449960551) (lf 972854491231715340) (lf 7449960551) (lf 7449960551))) (node (node (lf 85232590957989897410068490) (lf 14227767307) (lf 936856486981271620) (lf 85232590957989897410068490)) (node (lf 860289795624386718) (lf 109958277021768) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 5973401673) (lf 1130514568956166192) (lf 5973401673) (lf 5973401673)) (node (lf 2056429) (lf 999883785980035092) (lf 2056429) (lf 2056429))) (node (node (lf 2886000675) (lf 837755298369716252) (lf 2886000675) (lf 2886000675)) (node (lf 56630687883331) (lf 126450683035734) (lf 56630687883331) (lf 56630687883331)) (node (lf 14966964382) (lf 693629111150739464) (lf 14966964382) (lf 14966964382)) (node (lf 3522871) (lf 7231844335302459260950) (lf 3522871) (lf 3522871)))) (node (node (node (lf 221195) (lf 3539321) (lf 8560036935707285307424) (lf 221195)) (node (lf 97318390243469) (lf 1035922479141011500) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 1130488178260787212) (lf 42336231399437) (lf 42336231399437)) (node (lf 8781695141208057757862) (lf 8781415865796572561416) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1543675923) (lf 12214919222) (lf 8560181054193896308774) (lf 1543675923)) (node (lf 101717107859607) (lf 136351656640566) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008921229322191048) (lf 1130500274231050272) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13651122103079349665842) (lf 828750301761896460) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 33537319477269) (lf 125353654517850) (lf 1071971072872398928) (lf 33537319477269)) (node (lf 4765294659) (lf 954875276960628812) (lf 4765294659) (lf 4765294659)) (node (lf 1117015867454554312) (lf 1130512370872401982) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162371) (lf 792724797103849492) (lf 3162371) (lf 3162371))) (node (node (lf 6778363941) (lf 112160655638556) (lf 6778363941) (lf 6778363941)) (node (lf 57729259987013) (lf 1035951066443415642) (lf 57729259987013) (lf 57729259987013)) (node (lf 123709890961617) (lf 5682272789415183171592) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211591) (lf 8560036930209727168534) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p39237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bbe35e8ccea5d301fc0408ce0a5cb039406e8c70a5af1c341714d579aae0ad4030870d25ca087a963c54102494aee15a806125430be410f4d578ebe0ad404292a1051249e400b8029005a4ad46ab80b70196065c0df81b1014e028c239847502e64aec0dd92d6a57700a495a81d9002e1d7c15a92a105120184040829f25d2015c95d92ed19c635946af8103098a164435e8465258e056a976c23504be4bac0378c6ea5d70a7c04084bf0d7a2a2c12487cd0f0a1e9c05880e119b2164468652bb9a2a336c67c8d231a3e040c07092ba9aaf0ad4030875306be0be4971806f1a2e355c11a8c66a5d31d7c15a92a105121d4c973835f05f20c1c66352e780524ad401680cb037e06ec2398cc3197a32e46678cd304be1af42c88a8aa5af4b5c66052e585f20b82971c75d01d20dea970cd1b18be100468e52d799fa34fc6708d4f1a92038414c807f02064aee2628591000d4a863a992e0a4f31d7c3a992a125ae021493c92bf056a4aec14492e183e2096a96dc65507cd4afe93c8d2525ae4afc69e822b18f2011c9075279a5ae4a8413f8d69009a4afc93c8d3d045e4b6a93cc061056a07a493c821ea5bf061c96252dd845e35a296dd20f18f14b660998cb6a5af4a8495d92d2a5ab220c3dd52d38ebe1d4c145828f01120ac496752bfa5421d7c3a980b301720b1495f828b25a30a3c967c1eb04b54afe95082c51ad24a543ae80e901ce0dec95f8c78a59b11d491b8493091a368c6cb8db506fe0fec9648dbf259713442ef47fd91021ff2964c4b500b6069405887a50f521e043c488131002139c2e283e0901b1eec3c5c8830f4d001e0ad87bb0f7a1e143c587a7101a02c40038460a5434a846bd52c78f7a219440652878eba4a1a951c0b125461efa962c7532587021c0b652c18e1a1c0402f806106224a6295fc2f9257b08bc69e52b5836e49fa950c31725424ae46aa929525320d8c1b08d0f1ad2097c1318d251932013465b806f027e31e2950c753254235ec18b929906be02e495e52a1a56a4a8295ec2b5055634f46b4822f045231e4692804900dd4a860df81bb036e06c46df8cd7254236bc91b8da30a8229e295dc3611af54ae63a992ab81124aaa95bc48d08dd1f2e3c787caa56b1d843ae80bd019606fc0db81b11b7e33dc68785cd0b8e164494f8daf08de26dc53d8191091a184a959c04700dd4ac644b885d91122172957c2fb02514ab607582c6a54b1d4c95252ab8562095a954c43f25154a9e04392a5821a05c2951c8810f494a8667b8d0f253e1d842c8818f13714a7e0ba8cb6a53b130425e929b9b4648dc6d752998ea6030c062835ea52f4a3469252958ea64a4e05b929181720d7a947c061056a4a360f4821ea517017403a528980c20ad40f48220a50f03c41bd52858ebe1c24024804b0ca14a0e025843aa50303bc037527f8ea649f60438170a4f713542ef51d98e3e476293cc2f91af549de1dd87df8b7614ba3cbc7970fbd07d60f981f50e2949d610882f2a4e7148c411873f0f2b1e5443e52718b5a07142f6479990e61e64449926f8e3e1dda936c2cd05c549ae399877b06361d32934c1eb009a083a933c72b0eed1f6e44a87daa4cb03342ee52638bd6498640e88891085497e38b873ea4bb048c17a486f90de1bfa40fc879103d1ede3ca87b6a4b701b42af8e168fd320dc42487e8a4b3206c417c895105d495e0e986168f271e4c3ee82f4a4ab206c929c895104d49463a9833f06820b6c12a524f8e5e156c926c1230a8d492e38491f2a4930ac41295247855e0952422c5bb0daa0f14252450990ee21e442244ff89fe02ec28452458c961d9c29752438e3615442868520a483005401583ce83db07b40f58342a47f0cfc1a1808903d60ac412a523d80ba48ee078806ea4730174224807488d70e5423552378116133c1ca8472a46b2e945d78689175148ce3488b40a46348c476284051d6d1d463bc8750a463106476484091d690d0e3a98342a45f02ec06581d6883310642018eba87df018c1f7522d80ba03bc03846698cd219bc38a522b859e0b82914c0c1018e00ba913c75b10a221e4445522583da07bc38a522380c6133c1f75221811631d42688472a43f1d1c2c4521d8db22a6290dc05d01ee1114038521989b2033a90bc5b7095548563bd87508e9f1cc43a7521381de06bc0eb521181de483e02e806ea41b03bc02e843f00e1482e2db84aea4131b643b452078d5a1aa4398874d0eba1c52902c44100e5480e4408812a4030ab4378446b8116133c235460b8c16180c3b445fb8bf617cc3b451fb98de164463a45f58366075c3be85f50ed11766045838f23f517562ec80cb0ba947fe0d985fd0996176a8fec05d099210bc1f8443b80ba03cc21d8070a3f7121c263846aa3f3132421783eea3ef0834102802ea3eb1c942b9873ea3e716fc3b451f18b4a116c36591ef8b2a1d6c41791ed912a22128f5c7170e7a18cc8f4c875109f2224427426d84da1d6c3eb88691119479e38591e58db2478e2db8768a3c3169422d859aa3bf16842cb51dd822a063a8edc4f509fa033a8ecc73d23af1dd48eac87323a7225444951d18e2e1c8c2b0873ea39f04540b551cd8e1e1c14340867b056e087a8e4d1c91792472e2a98beaa39315642b28bb8a38f1c5c392873ea38b145428b802ea38716842e291c18a26165239dc7170e75) (ReplayFast.packedGroup 6 0x338435e8cec815f0aec9918d5724f202bc9608d2b045208bc1188d1718ce35e49a380ef250d4d1e02487090e0201cc21a9368a64702bc15c93231a5608a41178d1718ce346e0248d1aa68b47ec62d53238ea60ae4991835f015e0c1c3758679198e4cfc6bb8d6d0a822a0a99fc4d90ddd4c8e05782bb0eba06c41bd52c7899a033a950c293052a349a3e4c0571a9e351c95081a9258d02be15d80af11761f2499147cf8f9e0d7a99cc4c1097a4d1a991c2b9263a0d8c3b08753031e4c8c03082f9252a0d7c10f80bd037e005c0518da7137226bc4db8123266b17346695323997e4d3c67d531d8ea606ec17d835e8f930aec45d82b90ea606dc3e452f5846a3442957c0e72639488615c86ee9b4f369c9108c7b02ea31fa910c17d02ee32726d3cc9f19b205ec6404d1b80ba01bc05d86ee90cf017c0dd92ae8f0312c437740af815e0ae43c087cf81961bba3c0c0af05721d4c3e440af80ea065c057805d0dca49fc00a928100ea02bc372819724fe0054043875302da01743b0934b03291b9602e81970dca00541b192af0f091b9602e86e48ba301742e846e5a4221e142e8c2fb252a01ba057c075015e065c14a805925721d4c3728a8b14a208bc118935902aa17446318c7718b6077c93f82490052005401580fd0f9e083c9108c5710e2191c637878718d60e04021800e8dcb01d40cb927925721d4c1b186e70f021e1404386e5019a1f2618b835e8f0b4ce465c819919751e0603a8363032e4a949a9819926891b9e0cb8cfd0332066c67092a519811b9635e822f032e316463781a108e6316c015927e81c301643d587c901621b9410c4075857600c693c88bb00b20a649ab80e10dce219c03a808301621e943c0879b0f0a00c4023804900964b4c95c8d130452320c68d847f0129344e6899335190d1e16373805d00de0c5c94a40758dce01749ab927911764d5402c82991b4e48dc3c292f500ee01d4073804919224cfc03e92eaa5eb48dc21a82311b59369e02e88bb1aae49e43b0875f0e121c04342932325ea369c045847308de00641c7934b095d369e6678229046204ec68f8dad1b4e48e60249238a5eb01743b0875f017603040378019008e012402592d3095e11c499f92f4a647355c38087090d0a017493c80f300de004c00c804700924b4c97a933f098e11ca433c4b1097212fc26284c30f0a367c3c7c1bf0bbd1e1602e92371b4a03cc21780768dcf49e445d822f0dce12fc26193008dcf49e445d935526ae08bc62c80e100b20a646ab936518c6020405887a70f5a1e143c787cd10ce4d9c1188c7705324dac9918c6f0d7a1b9c32a82170cc231b457e831b02761aac2188c72a6471c243808455246e4c04342866126454dae0ef80810e121c0412486bd18de48dc9b4c68525e94d9e0ef808100b20a6412e92d304921af463792b70fb14d963a980890562095c969827926b14d8e6a492371a8d4d5e45d927926ae0d8c9a2536188de4cec23a803301254d7e0ef866104314d7643887c6a6b7037406b8c52a67f4cfc68f5359845208bc62f4d1384d6098c689535786c6017402c829926ae01bc07380f325a6320468592b900fa4bac1318cfca6af01241148cf8a6ab06ec17d9350a6a708bc62d535180be04ba9a2c22f18b94c06637923718d922ee93c82991aae1d4c9a2930126a2017c0dd82fb06c60d7c05f80cd0562349c09492a519ba33ec0cc93490ec200ac2398ca1031e34cc0ba86bd1176286c05885910f4a34e43c085db0f7e17840e553018ea601ec03f808119ba349c0db9300a68b034406e8c6100ba4d129a8cd57197e4d3c1b18cfaa69f04cc650534d8d7a34ca9a5c0e700dd4d2625f84c3268f34cc91b8d30a5e7015c05892f302494d1606e80d718c24acc642534381ca02c23f0c8950fc14d0632c86611b414cfe12e825f25723522972c0dd01ae4b9495b8c52a67b032c1af533b811648dc2378c8f091a366a99cc19b0342336299bc53b17c14cd612f8c82a6671d4c386870103620d8c188835ea66334cc3308d98a65f220c3ce532d99ba33b4330923719d547b637f875b23da21aa995c77711271d6c8f68892a653366c93d8db0a64f0134051532583a60dea991c753260e30b2990c19902ee02c4049931f8f4a22043cd531d810a011c051531b8ea630345a08153145d4c6602f8071262f1d840238192a56f131c95b5315897e130c6cc531390061e4605887910f5d1e263c493118f5202c2987c0b107c61ea4986c87110014c2e02c805b1a614c260ec825aa56f021495b530784822d02982c3830a820f9a981c66107c54c0693f82b125ff00a412d52fda5be33fa97dc4bf09864be66af92371ab94bde35e83830b22119a952c08725494bd654e86df153d4bb691b8d9ea54303f408192b519c1355e93c8d5725424b5a975c0e509720b023ecc7d9097231c2973c08b098e033a950d2d325720ad403087610ea60be41b1929506be087c05e80cb032e06fc0db8017005a07640f4819108e64a849738cff19c6322468a8d3f1aca357c0bb859104ce26e2973c05725ce4bb4975825f04c6320a976c05725da347a973c7610322321c6898ce119fa35246a7826b02ee16444dc52a1837602f495c92e71981355e15a80611aae07a495092d6a5e71ecc43887a88fb30a6497282c181621eb4160878f0fb14bc60d081a519a5)) (q (ReplayFast.packedGroup 6 0x4b3c1b58d179a824e7468b53ed8ea64fb455553f7a79e04e49fb8d03045e35ac1b58d58a7f31af46a153f78192047409c93cf266608bc680836119fd4fd60d981bf1a0521b6444886d0dfd4fce0ef832b04ba091a9f8ccf3036633629f6c7530b9a2aa29e7c0c901964fb49e753ef86d634aa9f6c13919f606cc69c80c9023a4ccc9f5c7711a594fa61958352a7cf032c06486eea6df032405e875303b2077c9b753e582ea32a29f1c5e10ba94f7e01993dea7c3195437953df82ee02429eecd55273a34929edc6f31ad125ae3b0875d010201f40418cfd190e35249b192b70a82184c6a585e712d54f6614e82931ab14f5e09c8d0ca7ab032c06484bb097e367c6df93d38cf21bca9e8c6bd1b554f3e3778d3ca79b00d465052e1854a355296dc0cb017a01540328d1f246e11cc68e837d071e150497083e0844f032c06480c3017a360491b84731afe00b41be854125b6089a9e5c1391a114a3606480c325194a5e17480c901864a5a6d0c6792772347411c8da0a79310041f153c78caa08829e2c5e709d94ee606580c90cda1bca418d3b910614f0e262929ca77b342491b8d06a7734ef49dc53c18ee2355267cccfd273a33e29dfc0b70192036c0698cf9190209fc16353bd835a06e406580c9027234343b886ef1a1d20c695281b71992032441853bb897a1304667923719994ee60db81ad276f04e468153b59ab20bbc661483f8ea61f4e15593568f17003c058878b0f051eb63d68247107e1f4a653c13f194d4b3e3a98d151a7e022496753b1a76233da9cec1eb27394ece02f81bd02554ec61958d54a75f11cc6af47fb90e21fea9d6c7f310054eae042875304ea095a9d4c2ad0ddd4e9e98f80b0a74b220c9d1c7a70161203619580b1101a0562901c0b109da480c3d253a19a7e0cac6ac539f811223ea9cec753011209cc12c539b85f20de295dc1e925754e661958158a72f04d4653539581b6034c67f8cf9193a32029c9c5a10a2617142cb537780c24dda9c5c081048d4e1638b9384a703329409a8cc298f71d7c3a9828f051a0a9c12d48fb8ea623ea3f1c8890fc505b6043875302da1d840ca808d254a31ec64d813f1975327e65d8135193d4c9e09c8c9aa5b32064951c7f30f451e863e9883f0f41327604280eb04fe4c9a3c8c79110312d160fe82e48e7f1cfc01848fb83e20abc12d473f8e1a0c5c171403180621cfc1a6875d00620d2c9c081c306f223ec3b0818f13a6369c0758c9d0e7e4e2c09f8c5a91f71d74018834b2702070c1bc873f0ec21d4c04388fb168a06e40b68195011a03ac951938b18f6315a951c0310e7e4e0409988fa968b00c439f938111f60d345a2813319692d1657181c306961dc42e38aed168a4b6247dc34d15c64a940e1834b11f606e466987710b8e4a8c66b48fba54a23ea3c6c7d3001e20fc3c64831a54a20c29c1ccd30ee2335a47dcc9b010e1d741a581c306f223ec3b0875302da49fc0ca801501d601bc9c153918552087a9c7c73d271b1d6c43a8889110d4e069c0873f069a00c29c0d381271a23f457180310e7e23ec3a9938f193a06b493f816d0052074c6538aed06d6171c6528cb5045e176c65080cd043d4e3e018873f271a23ec09a937506d64e3c65c81af025d4e3e47e8ae30ea64a940d6927f198605b4014822f03a632fc576821f0b8e03342ed8cd2a71b4e3447e8ae30ea6316c0d6816d03a62bb42e385d518e94e3639f803101de4e2e47d93898e1a01bc02482e4a70323f4018873f11f60d2c3b0875d0ea60de466c8c9f254a32ec09a8c5d01e24dfe0379335802a011c0ca816ea5472d14576491fa546072a47dc34d11f51cfe9bf873f19724cd467981bd0ea6247c09753358ea64e045974b458ec21d741bc861316470ab49914831819606e46698771104f1bbc66b473fa6fe4a943a98ab30ec21c2c41885310ea64cd45a2854d18721cac597873f10e622544138b230a2617342a353358ea62cbc2bc8b230baa4cd2418d2a50ea62c5c9bf93750ea62cbc2d1850f18722acc395831d168a15b439f8875111220c42cb93818b9a2c8a9bfc7531566048c59152738e2e143c2b685a324e51e563ca8822a6ef0aa494646e58a1217b22e8c2291a3100c63b087530ba223ec47e9381252a4b5c1b183610dca4a940db92b506be05b400a82b9032a0234037937718f631740cd8133006237a2372c36126fe0ad415c86e511754dfe571875306be06fc9bf8cf2a7034dec9c09388a70b1c7c39e45d18ba24b5a372cce3045e316c37280308ba34e242e8937b27034e04654529984fe06522e8d389253217440439384917722ec69453898e1a0b929c3c88910614e069c08135009231a29c2d2a50ec21d4c1b18361036e4ad494a816d06be00540ca82b900de02349bb811f18f600c4632537799764ddc9c1c13f18b117466738c9d06c63364099813f1972316c02485d0a70304cc09a8d03242231a29bfc5cd15b121de43c8876a6fb1eb4058537b99ce4a94664537986ce4b4a9bbcc9b254a32729baccc726e74a946725371905a212444e481d911220729b7c25b1a854db667b936b8ee233ca9b4c1d306f14d9e39485c90eed4d966c084bf1b154d4e043875326a54d5e0db835ea6a7096412b8029019249fa952c1b525494d3e165834d066131ee09c8135193e4b7c63d534785724c8e26686eea50f) (q (ReplayFast.packedGroup 6 0x341464080391b4e024aa06c29d280e20c4034939f25d20154a0a81bd19e63654a068c96a82b0a74a03883100d24e7c97480550272332c63e8cb9281b00e49905407a7ce130c2608dbf036606f49edcd0f0272335a9dcc4731a91480e2f39202a53b4fd46c381b11a194a5e1b08d76988b0d84663426584ca31146ac81b103764a7467f4c4584ca032c0648c4525f61bbc6b44c4580d24e7c1328d3f053a20c4671832b188a4ba40cb80cb019201543a980b10f4e220c3dd87cd10124a5c6ae92371abe117c9e98d690d7a2cbc126824b08c61db42c685930012079c0f286d302b24ebe1a491ec88bf0a74195800b001a057c22f824ca52f20c4034939f25d2099469f829d032e015405887a910e2200406580bd252e359c20693b907c60df41c193aea773032c06486550cae4f6a94bc26500d24ee46b4929719fe1dc46b281bd253b04e4661529783664a363b88d6484cb032c06486ef280e20c4034939f25d2065c02a8d5727da4a349fa8d0319ce311c6c58d431b0e06bc3f78cc90162040c3d3822711061af42c887bb0f9a20240af815b08ca119c19683250b661dac006838b07120994124528d80d24e7c6ab93ed280e1d7494b87ef251a0de23f7c4bf0fdd4a360d9940700d2355c9cf93ed252e20c4974819700aa02c43d588650fe21dc49f88d4f06560d4c174928d046a348a94bc83100d24e7c974819700aa343c9d881b31b7e4a7405887ab10ca1fc41a98235252d4f2606580bd00aa36ac91b84731b3e0df41c793c88fdf1fbc262940ca8270edc32854118366503e3b88d4ea81b130c0d992eca81748dc6d5426584ca47b2113c197277e02c43d4887110023604113923705d235fca04c54125e5501e3ae81c300d2032c06486ef1aae0de2a02c7711a9e500e0de9401827233029ffc13919914c5698a8da3097636ba9fecd87037a33229fdc7a501614fde95b8d80a7db4f6414b8d4280d3032c06486ef00d14fae6b3866b1ab94f7e1958b28a77f12f42608d8101c348dc6bf406981c206ec0348c3998720a8c1528d2c987334f41508d8a80d330e407081af03764efc06480bd0ea601a469e8d0f1b1636fc9ef8d5504b607ac1158d24a7bf20c467b807f032e015494e80b10f4e220c3dd80cb017a0cac94f815902ba002c00185911b5e48dc23784731b4611d41c793211b2e326420092b7259236d2034cc3901c206ec9df883100d234e46c38cf327be353c19593eb097e130c976d2ed1b554fae9ef8d4f03be20c4679807f032e032c05e805501621e9c3d4888310e21f34400824d0d7a36ac91b84731b3e0df41c7866127934f246ca53df819202f43a9825b191b07ac1158d2280d303840dd8c8d00d24fac064822f26c308ac9674069991a20c4034932d99ba08bc6714c8d898a30e44188197019602f402a8c8d0e7e33749b092e919c24a1c05886bd246e11cc3d4932d19d60df41c7887119d220049e4536190624c0e9ce822b19b5323607081af037632343b88d02991b131461c819700aa01fc05880690f4a22043cd80e103761dc403f80c9017a1d4c6a18257275609749ef8c8a82f31dc46a14069898a30e40cb805500fe02c43d4887110021e9c44188090f9a1eec3d288810f3603840d781bb019602f40bc923708de11cc23a837d26060e3c26e92b727da32340348c8f02ee4d82646c07f1a5e321401c8177012501a603f80550cc20f8c0348401264232329f6c05519f6341c68293bd8cc24f22981c0bd019603840dd81af098a065c02a807f01621e9c44187bb0f9a20240bc847306fa48dc3d4887110024ef467d8d0b1a0e101c98153bd81c206bc05e80cb037613140cb805500fe02c43d388830f761f34404817908de11d491b87a51102204c3b88d831afe179c20384e682f301fc26281970ea6209c3b88d2d26de311c6c085910d7a2cbc124846508ce0c94196876b02f1209e3a988271a054eee35e8b2e987303840d781bb277e20c4064875301b6037406980df19b2340c6868d0f19fe320468593ab256e33f4413cd0906561af42c88b2e81c3038406480bd0ea632fc4138cc104b607ac1158cbc904f038406580c9104e038465f829b277e334c9dd93bd106232e403f8c39032e032402a875327da333c2c886bd165e1dac3b88325065a33249998cbb01b602c43d388830f761f34404824908ca119c0bcc6d300160e241c591ed02f2056a9f6d3bd106232e403f80cb017a015491b8473199a0df41c78661199600e420083e30ffe220c3c1800f0202326a9dfc0e110621c343808753037e06f418a8cc9197232fc117822b198632f49ce8cc106564f9c66b93bf042e1b7c55953bf81c206f465f822f19864f9c4188cb9037e33241158cbd273a330419593bd00fe0a840d98cbb01b6065c02a93bf279f335c38487010ea6093459f87cd0d0a220c91b87a7199e12fc05853bf837a038465f822f19864f9c4188cb9037e33241158cbd273a3304195875316821c243808cd70d0a1af491b8ccea77b032405e875303b2077c12d8cc081c31c34380811d02724f3c9fb834b062a03823f7c4bf09864ef2070c831045e038466c8ce506d6338a070c22b045e0bbc15081970196032402a807f27da33fc9df8cf903be0cac1a987ef0fe221c443287c701c208649f08d0ea7db08ac11782ef03664fb46bb836b1ac94fb606493ed0656) (ReplayFast.packedGroup 6 0x32402a87ef035e06c40d98c9f25de31149ea832b01621e9c44187bb0f9a20249f38cb5246e3684a03941102060562a08cc4f281b1dc46d54c4f8b4e0cac35e85910b26117c125824d08c6313c3b68349283d501e6698591199d36866df8591253532d66d187711b3d1fbe0a780690196032465a81bf037a4bbc6d09399246e4f4c9f281390fdd4f9666b84bf199d4e660de93e4a5df4bbc14e829f1afe4f4c6c552efa73e350c6a393d325c136866d08cb5037a06fc0a7883100d24e7c97481970196032402a80b10f4e220c3dd87cd273248dc9e99403280e05640048103049a4bbc66b5407996a500c0df85c306565034681540380d24e7ca018cfca73333346a38d7f02064e626d0cda127ce501c3f7c7ef1a1d501e0a780cb02ea05dc94f84b9097e4cec657532790e21e1a6d0ccb5037e01a49cf8da1264e4fd6970942ea64f32d40df8da102a605cc0a7883100d24e7c9748197016e02f402a80b10f4e220c3dd87cd10124f5ca029237264e343c9fa8d0908be1af4231824b08ea023c12e80a919014c9e0de9326a80b341c0ba8caca7af01a49cf94051a8536860b9814f04ca01a406580c90de64f4c6838177191e32746d04cb5996a501c9eb8cd2a80f32d42c893e5246e4ffe6848139199d4f960a792f79a0e04e46664cb580d2053c9ea939f188a20c4974819700aa06ec64f832b053a02c465a87a711061eec3e693e702b2002412692f71b3e36fc91b93d0a5ef053c97b53d58196032437793c31b3e4f54a054cb5829e06ec9f393e51a1a05d465a53e5993e4bde2c887712535327e6bf8d87246e16446c04c45a6c616446a7414f906201a49cf92e9032e01549f39407029e33dc670942b053e02c21a9c6bd1b01053e622814f0ea62cc497b8353193e06fc9ff93f4993f311497b940727ce20c4034939f25d2065c02a8c9f284202c2665c1031981327e6658c45a5ee0d4c9f38069273e070c0d8929d1a86362c64f8cc90a82360435e859117c1053e0a792f706a6501c9f3883100d24e7c974819700aa504462280b1286207049f29278988b4bdc1a98265106201a49cf92e9032e1e9c44187bb02b6040c6228cc8a8234bdc1a9940727ce20c4034939f25d2065c02a941101625084a18c1bf285f350c14f8d8aa84301a49cf8831038249e414f9401a80233f2a08c3531996170c0df93f5281b04e49fe4ccba5ee099441881c106c2340409c92f7280e01a406580c9018602f46698591199e11cca06838f19954bde1a9940727ce20c4034939f25d2065c02a811d03764ff46a18d8b053e02c43d388831012327c97b8d80993f20c4034939f25d2501c0cb805506a64f9c6c58d43053e02c406580c9018602f4113c473281a0e3c6be414f86a64f9c4188069273e4ba402a8153029e327c0e181af03624a746648d431b16150414f8be10d7a089a9f2c29f1982353c2a086e317c1327e64f81bb04ca0d849c1cd010272331a64fc35319374f946814353a80e4f9c4188069273e4ba40cb805525c202c43d388830f7650ac64f81af03664b6c1a9938302b204040818c9aa70701a49cf883127620caca0852dba5d24b6c0af810327054b6e9d8832b281d0d4e0b9883100d24e7c9749407032e01549f392e1016250ac64f81b3035e0d4c3d4887110021e9c44187cd0f7609940a9942d285e50c4a10943304ba091c96d81dd197950ce06580b7017a1d843af80a3015200640278473094950c664e9421a8421dc464c542f811a05eca108771196d4b6e4188069273e4ba4123824b03ba349469186bd25b550b6a078d54a857501c9f380691062032c06480c3017a5064239940d071e33a264fc069273e4f9c64f9405a80a355264fcc9f106201a49cf92e9280e065c02a93e725c202c43d388830f9a1eec13280b701920cac0ac8009048e09741634cab88ea11ba64fc83100d24e7c9749407032e01549f392e101621e9c44187cd0f7602dc06480c3017a05cc64f8da727920caca13815f001204041238cab04ba013c05153c9a79233f264fc3530ec21d74a158613037a4c9c64f542b8baa50aa993c175264d50ae9f38153285605d465b8771196950ae034939f27ce4b841a5940710624ba40cb80cb0192030c05e8d0f19fa3434a1388271a0a0e3c239435380d24e7c9f383531aaa5044a0253c982ea328a1a9d3e7279250644188069273e4ba4a03819700aa4b8405887a711061f341958353048e0974a154353a7ce4f24a0c832b106201a49cf92e9280e065c02a92e101621eac43287f10192030c0ec939f25c20d4c10f542b84ca50a605b80c9058d509e02a80b10f5621943f887a910e22004200837f07c6509632a822506a70ba41a95423802e0882a10ccd3196a325c081817b02b1507e0f381e5283b1b4c8f6541b8a82333aa0cc069273e20c4a0bc73f250e33daa0ac6bd08cd500e034939f28055016a028cfca5c30a7497053c9a80e4f9c4188069273e4ba40cb80cb0192030c05e805508aa11bc2398487256e11d49e48d551a8a0a94a0680b0a79300b4a0393e7106201a49cf92e9032e03240618055053a02c49e4940d0ee2365aa06c7a910e220041be802d00aa10049e383e2a79320c4034939f25d2501c0cb8055053a02c43d4887110020324061940d03664f1c9e4540d906201a49cf92e9280e065c02a829d01621e94440879b281a)))) (q (q (ReplayFast.packedGroup 6 0x33c0f593d4a773017c00d878d053a4fdc377807f0b22369406f81a500aa12dc05887a910e220043d388830f9a1eec3d288811026017c03480c10176135c6cc84071b0a091c646815901fa04aa6c2c05503b200340ef83e3278e34ca646c1730ec21d7c12e8c8d014602a402784a4991b369425b8c91011e171c273478d8b22090c9db8d8526c5090e3a98d490112053e47d814e8037090c00d8cd3191a361c09c8d0d06c635da00dc15302aa01fc02a801b0f1a13749dc8291055a0ae41598d051a864efc6ac80d30066098c9d3809090630084067478d803601fc3b0875f0f1a022c269846f08e611d41be838f095e02349dc8291057234144188c9ea7734fdc3c6c01b0b22090ca038d81027234241b18d6e803716443a9832b0f1a007c00d8021018a031c12d93b88487090c6468d8705724f9698e8d76991b1d4c1958d4f011223ec159878784b6323469c424380be1e341218c9f0572500a121c05f0f1a16440ab815302aa01fc02a84c127ca506426e84cd268e34146c080d30066022c237847308ea0df4049879f0f3a21c444187870f4e003c12180b0a833164402f878d0ec21d7c99d808b09a611bc239847506fa0e3c257808d28060a4415c8ccb1a09500e2c8933b27ef134c377533b9b020ae499d53e5a7ca133499b92211a854f9602f80690ec21d7c9f2808b09a611bc9db84731a860e3c15c931d095e033c971c0eb25c54f966a48d8105624cee98e8d6e8f1b16443a9832b0f1a311404488fb0566096c0f593b726754f56076828ea76f1d4c04482b304b600b42698472a67702b4699478d865616440a9815500fe01a402a84c126761e3426e80f7099a4cdc6a48827011611bc0698033019e11d40498291274d1e362c880690ec21d7c1a9808b09a611bc2398475005a0df41c784af0f1a03a466580cf0566352a99dc4c10b2201fc02a8d8509ba133499b8d4919fa209c045846f01b600cc23a932105221bba99bc4cd25930acc3774d858b2201a43b0875f0ea60d4c04584d308de11cc23a802d06fa0e3c257808d0f1a332c41382b304b5332e03f883181be101c964478d8ea60a4414b80cf04b603ac69f43538ea6352404488fb0566053e12d8d3303d602b61158d1e80d303240658831029e034c06f806918fe33bc95b86ef283101a60a780df01a6032c06487530f1a06c40d980ad2676332c377806906a6361c6d58dbf06564eea1a9c0691996053c06980df019602b499d878d03621d4c6c28b2f266e1dc41a9533799961d4c6c280c90196053c06f86ef0f1a06bc66b8db5163a14ec2e48dbb0c0e2ca26c2c0690192032c0a780df015a1bbc66580d326761e340d881af065633246c58d810d7a4edc99b8d84a76f1e340d880cb029e037c05680690656360c9db8d7e80d3032406580690dde1e340d981b1273e5042665c14f01a6037c06580ad26761e340d981b10192327c3778da1281a02b43c681b3029e034c06f81af199616446cf93d5027a36da9eac14f01be06cc6d880cb276f02dc21586070a0d02b63c681b3036206bc0a780df01a601a49cf875327ce02b4a0893d506562cbc58e93d70d7a4edc13253d79b7e150466b53d59b0e33246c58d831916150495b835317c102b69f3878d036606c40a780df01a6037468293b704ca16440568d64a76f4e543b89399992e4adc6d8539599324adc6da4265a81a36ba056c069273e053c06980df0f1a06cc41381b11a0a0cac0d78ccb02064f9c056883125d20e0c2c88dbf192e1af41328d23039a3272682cd871b06322c2c893f69997501c63e92b719a1209e6a78c871a96164495b8d488fdf150458e478d829e037406d8cff0f1a0d84680478d829e036c0698c8101be342c95b8d0900d24e7c67e93e71a1e1af43a98d030f1a0cac1c08b2f1a0a116424d8b0e8f1b053c06d80d31902037c68592b71a1201a49cf8cfd27ce343c35e80dd015a20c497487611a06209c1958d0d037a32ec0818265031e4e52132c055006e07743c6824c829f01a441880cb0192053c1328ceb246e4f4ca0c4265829e20c4034939f25d2065c06580c900aa1fbc13281af036206cc97793d501621e9c44187bb0f9a20249cc93d327ae056c9db8ccaa7af4e6491b941119364f5c081815f068e0cac1968c471b0e360435e941508ca00341c4838b0b661daca0e82489937335c64d8d8aa73333346a38d7f1937040c195815e84cb1fbc0a7883100d24e7c97481970196032402a875304ca06fc0de92ef27ce326c9cc923728064edc3dd88830f4e4f9405853b782b60574081832b1991326e9f38265037a06fc3f7814f01961d4c64d93b7280a48dc9f2d3e526ca0cac59786e10272343aa02cda31a0e4c5425c817726754ede64d93e70192032c034814f04ca06fc97781bd0fde20c49cf92e9032e015405887a711061eec3e68809283e501491b93d70206057c19593b6a7af3324667845f2829326e9f38265037e4f5a132c069273e326c9f380c90196053c9779279053e0994a10c3611a81326e9f3806904ca053c9ea87ef10624e7c974819700aa02c464d836103764e0a64dc7a7110620243dd92e9032e326c0ae815b001650441958d7f1b1648dca0a8d8099375044a0f8c9b0ea60caca028b2f246e4f463b893d0a83f4a7c6875411a85a350a3d7c7af01611fbe0a7883100d24e7c97481970196) (q (ReplayFast.packedGroup 6 0x34163c48c4fa52e332a413c01b0f1236fc25f807f00aa068c15280b10f4e220c3dd87cd1012209c9cf8d4f0d7a0cac627824d00120562413c01b0f1236fc25f807f0346015415280b10f4e220c3e68d39104e353c35e832b03be0932413c7891a72006c6df84bf00fe068c02a82a50162209c665c22f1ac9209e04487a711061e0c3d288810f361e2403f80550ea60a9c9d5825704b6325c12e81d900661166a1f809108b205460a8800e8f13006c03493cb0f12332c697882701b6034c06f8d05056a4c6c6ab48278f12006c9e58ccb1a5e311414f808b2786069403f805501621e943d4888110e21e6c4098801263a355c6ac8c9f104e360ca188d04a77b098c9de531d80364f0c03f81a50f124f2c6658d2f188a0a7c02a80b10f5221c440087a51102204c03482a9106250f46b8cd8306c235c2697c1a500fe34bc15494491a5e0aa4a204d2fa63a0a7469794418ee24f0c14e805501621ea443888010f4a2204409879b246e368c6b4882701164e546da943184c6131c9deccab287d34be3b8806910624f0c02a80b10f5221c440087a51102204c91b8da3104e36d2665d3cb0036332c69793bd01ba034c06f8d050556511a9dec01b2796332c6978c4501160334239838f06fa0a4491b93c3034a01fc02a80b10f5221c440093bd05564ceca18866111754ef600d8c4500aa327c69693bd1af934be04580cd08e60e3c1be8291246e4f0c0d2807f00aa34bc058931d81a6037c3b893949a5f1dc43d4887110024f0c02a8da31b2e10042e683e099974f2c0348ccb1a5e036c06e80d301be3414a23931b90620d9c6854d2f8f12006c6658c45053e4f2c91b93c3034a01fc02a80b10f4a1ea4440887110264c74697933a917722ec6954d2f8f8e200404580690b8e209c98d85d9098e11bc239802106fa033c69784fb0dbe308298ec01b278601fc0d287891996311414f805501621ea443887c710021e944408813279648dc0348831263a50f691b8827278335fc1b08d6ca63b4c6c6cd4831811620c298dc29f00d201543a98d351b06077c330835f05d20862665c01b27961e240d2807f0ee2332a966c38f01d612ba665cccb01a6037c9ca4ccb853a4f0c02a80b10f4a1ea4440887110262004a2192371b46022c9e18069104e36d4418c4c701f220c4239482780aa101c04585cd0b8e0f84273837d08ea11c23c4c01b00d21d4c4138789273e350c15a835f1aae0c1c1b394008f13209c3c48ccb05620a9c6c5cd2d045e3562665c7890036209c62293cb2882332c61c8299054634a41b08d2a9997022c3a9825b005a11c423a8473098e07ac12b825d0e0248dc38486852786069403f805501621e94440879b102650fca1e80a10b8e4c6c2758d350cc2366a622d2791b151e2641393cb246e006c9e181a500fe01546aa8d271a860a8c66594410f123112665c8271a860aaca154c458f6601a43a9835f05d21f24660931d1a81209e9e5808b00364f0c0d2807f00aa1d7c96680cd052211bc2398475005a00641be838f27824e7c1548c451a8a34fc66580390802037441380b1011a1e9414588810f361fdc04a83ab1a2618ac10753c1a59a4f041539444a893037406f9447a85e4adc6b0544580361dc4a21d2dd1a794f0600d93c0a59b4f2c00d9441259a4e7c9e05441811601a43a980d101ba034c06f882704b6007c06784c71ac24eac64952cd80360d2c61c93cb2786069403f805501621e94440879b0ee24b32a1fc033012950f6642822b19054b36045807f00d21d4c6aa825704b6097401681eb08e2349423a92cd006e025464c53cb8b224f2ca1e8d81056a0aac121543d8b22006c9f253cb80361644034875327ca36041af943b1a66355c18383672796501aa1dc22f1ade0d846af53e58ee236ba00dc01b27ca50ec9fb53e5803650ec991801b27ca50ee15682b728733594a1bc22f1a714f969f286eea83312cc02a8383283150d602a9419880e0f8a9f2c01b1b5636c406084d71b3e50d46c387871a9e50649f292f0a8331d4c034835f080e006c6d5838309660154a0c8dab0966037c03f8055100221c43d480b105260a6c6b28d3906ce0c1c6868139280d50d600d84d71b3e101c1c180c10966037c03f805503461e1c6a7829d286702c43d48871100250661f193b98caa1baa3c3c75311f61e1a00dd3b900360adc1568291019a02fc2c881a500fe506491b846f256e121c239837d285e1ba432a933b2863015426087891a5d50be06e80d3191134be02a880107c61004697822f1ab550ae69f941d845e349aa0cc2b7055a090aa01c26123d94ee600d82b7055a0a4406680bf0b22090c91b846f08e611d41be93b8a7ab204c27453b9a7724f1e69a93bf845e35829dccccb267734c4646c22f1ab9090e6af814f845e34ca00dd3230dde006c121814f0b22069403f80690ec21d743a984b109ae134c6cc8d81267636941af940701be0ba408185410b8e4bcc58f82930c260d9c6af414f8b221bbc3a980c109a6053c6a44243a646090a3c6c7530112096c00f93be84874fdc121829d277216440d2801b00fe0154a038da50206037c25b80b10f4a1e9c3d48881110621c440987bb0f9a20040ac86ef1b4a12dc06f80c1018e02ec26b8d99080e3614646824684871644121878d0116134c0108472a7734c8c9dc53bf8ebe1d4c044825704b6) (ReplayFast.packedGroup 6 0xa641518d2882a301940a8939f28410546032801b09b2311426884d5099612c403f80550e121c04342824b161e2c340a88d051a86349c1b382a3288a1b9c989415180ca322c0a8836703323202586c7610ebe023423e84ab16192c3e3a99422961b1d4c58786df1619092e032801b096201fc0aa81531b22092c0a88d05284350846a1415180ca006c26c8c4509a212c4643815119093646032801b09b2311426884b11a9234cc0a8c2a302a1092e019847d01261e74441881525b9019600d80690496036c06f80651b2247fc93d8d06a8bb0bbc9cac6bd156536462e19328960f132c26a8d9a80cb006c12580db01a6037ca33808501ba33fca31832b01a201a403287090e021d4c1ec945d0bb651a49d49465272a1a1495b846f1a1634d424985f90cc236442258b06a8d3018415480cea8bb006c268945ca8cf324c8ff8c80a8cb0f6438487010ea64ea4342931b23fe34246878cfb0d7a4a5a98dcda51b6a1af498d4cff99fe47fc6b05463a8c247fc67e8d05190151866498d051a95517e6aa8d051931517612580df01a6037400d875309964f8c6d28d61192634146a594598656515e35e8b4283cb1eec3e6880903c94c6e1ec87090e021d4c98d8d34a7d712e49cc929aa7a7022c2688473071e01a42ed846f06561d4c9d493c70bee13dc5848d91881610046c8424b803601a4965824aa77f104c27351ef811611cc1c7802108de1d7c1548831019e03ac905424b803601a412584b10bbd323615b93d28497323414e81a3003601fc034805501621e9c44187bb0f9a202412591ef03ca49ec6cc51ef849647ba8f8c2a90ddd47be00d80691b0b30dc2ef4c418dd230fe117823327d51e260d1807f0f1130de26a84d91b45092e00d80690496177a130c7cd0f7601fc005800d070a056412682470b4e0d2435891ee8497323414e807f0346015405887a711061eec3e68809277e07946258c4100c21ea443888010f4a2204409832b0036170c06684cb1b4a101c6c2824d048e09740f38d5f1b2a09841f184e9070a47c20f3c0bb019a0b1a0f2c32b053a068c03f87530b26163422f86bd08c60934490824b08ea1b4c00481dd03ce079412e876d02b205cc1a4808f23da30dc61f804d015531069df86dd07b2323414e807f0346015405887a7110620243e687bb06561c2438087530d0a3104a11d3311681310636e870107b21c24342832b053a068c03f87530b26163422f86bd08c6093459f824b0da600240ef81e703ca197c0ac8c41275d4efe00d9457277e36bc26c9398a77f006c03493bf2845515ea2b94590485516e44b8772a8af006ca2d82a928464cfc6d7542380c2323414e807f0346015405887a910e220043d388830f9a1e9444088130656006c034875328ae506496e865508ea116c23e94231242092c2ef825d017613640538c98a8b7006ca2c88271b5d5166646829d00fe068c02a80b10f4e220c3e687a51102204c195801b28ae01a496e845b049a177c0ef84d91a79515e03485df27c7132c26c8db4a5bb101c9f184e6991b006c96e8c8ca8ab11541a5875d26c6130c25a8d551a964fdc8ff9447855a0de296ec0692595323600d80691b7a323493d9314991b4b7415281a3003601fc034805501621e944408813191a4e7ca239451a8a2514e03485dea8a34e7c2658d4b289b101c2ea85e109d9323696e82a50346006ca248151289a006c646944f80d249ec6984c8d80d249ec646544d854a068ca25c24300fe01a422c8d2919064efe06685de990702243a9825b03d64bd222cc05501621ea4438880100d21984a0c85df09964efa0a8c08900fe0154058801b00d21d4c153939d1a0a095c12d825d03b2054493d8d990f4e220c3c187a511021e6c03f80551a3a323c01b845882a301fc02a80b10f4e220c3c187a511021e6c6418037045634cc642838302a1320e3d388830f061e94440879b00fe015468f8c83070600cc0a8c15101215126152807f0346015405887a910e220040348d491a4e5114a23d27b1a8d511603486612832352ca20c4cb0bbd4b7600d8dbd1aaa022447d8d3d25ba50c66aa808911f634f411593dc9b7b13646de9399856e1bba6dec4d9104e4b24a154d2f9a4636646a384b3266e366a691c4bb096a352499b8da499970a5c1508d28904f13649d4478982060bbc979401b80361e244138ccb1236361c627cc4f1a5d246e691807f03460cac48d4d2381a6037c9cc491b9b7e0a7ca1892371b3e130c02a80b10f5221c43e3891b288235946918d958ea61b7c5a14d2380aa02c43d4887110021e9c44187cd07c608ec11a800d06fe36f469182471b2a07a4323805104ba083aa20d237286236fc6cf84c3053e015405887a511021ea443888010f8e246c03087a711061f344098069055220c46d89441286a195411081d90dbe0932a20c08b06fa50f623893ab88ea13a248dcdbf053e367c03480550e121c043a98d390d0a077c330821912360ba4177812f19a5332e3c488271a9e022c47d8d392756332aa18d2371b3e10042038d950bb236c29d5c08b054e1e1a413c01b0f1236fc6d5882701b603740698d0d1aca325c1b38d871a0a353c35e832b27554f2e32b8b3ea7571d4c5a1531d9a7236fc38487010ea6367c98dc685252f198459f4d05854e4eaa413c01b0f1236ac4138d871a0a34be69c92971aad))) (q (ReplayFast.packedGroup 6 0x5124330939d283202b2002c4dd003601fc02a8353000a33e464d8d871a5a35fc0d292371b024ea461c8c4501621e9c44187bb10123474a314cf9896e12cc9764c9b800a0d4c9d48c39196a4eac91b807f0346015405887a71106202400d8cf927e6512ca2681a300fe006c3d388830f760cac0af80fd00c601a40958c9aa7e70fe4031807f0346015405887a910e21f1c3d388830f76006c1be800b001a0fc49f9815e99f348dc3d388831012006c03f8cf928ca51349ef8d7b86d635eaa32d23728971e9c4418809003601fca25943099f31e9c44187bb0f4a220440981a319f11e1e07580ce800b0d4c00d807f00aa030406684b10f0e361c6238d7f034a48dc26b8d811872311405887a50f4e2204441879b0f761f344049463000a002c00683890716057c0ad834728ca350c19686bd049211943b586d308f247b2a32c7531a0a095c645825d08fa0252a31d41508c2350c23e8d051915347691b8d81003601fc3b0875f06fa002c1c0815b1afa08cc11581731b123464213864700a2327425583d08f0f12c41a9801b00fe01540d18d1d187202c43d38883101232d491b92db0f0e512ca26d4152819512e3b88dab1a9e1184682847d192d1e1e1a9805500363474258807f034630e40588cb50f4e220c3dd93ab0f0e0fe43d488710f8e031c1be800b001a057c1f993f38caa0d3410c52db8f4e220c3e687bb034601fc94d943108be4b6a9d5cd391a2f1dc469e4787a46e1e9c44188091a2e1e1c96dc7a7110620243dd81a3096202ec060801b00fe4a6ca188461065611d423b847d02ba365c64c8173009e02923c3c4b1019a030400d807f0ee21e1c6d594151a9d345e3d388830f761e944408813034612c467cc01b00fe002c0af815b04560cac68b836b19f207142764d1d834612c406680c100fe1d4c26984d71b3234c415080b10f4a1e9c44088830f361eec3e68809160a1184002845f1a8e341412b8c8f04ba0252582c2a10176030403f847508ee11f46c68c8f1a0a013c6a393f3014d0f7e0d1807f08be351c115939d1a390d4e03f8055096a101c1a993a918720f7c6c381a501621e943d4888110e2204c40084ed0b92512a1efc353275230e420384b5003601fc0a6806900aa068c05887a70f52220c43887bb1002512c1ef80f5160a022c23980210056033c153812b25b52c163d4887110021e9c441880907b212d400d807f275650d458293310cc211849e2d41508fa36ee6938d0519092c163d48871100212d400d93ab286a1e9c4418809080e01fc3a98dbf1b5e34f4a18853908c2196c1958dbb08ee3704582843d1b2d4eae1c1826487bf015425a840707b24ea43d488711002512c3d388830f761e94440881303461c04384868527be0f7c04593ab08dd0f7e26e875d0ec2184c20384b507be50d43308d39278a33ea9efc4dd0eba1d84309801b0ea636fc68794310bce4f7a1efc01b00fe002c1c183df02b634240e28bfea8970f641f083e506fa0e0c6c893311b5d0d4e20384b500fe01541a98d871a5a0694a258c451872198405887a50f5222044388813100213b42e483e4a897033425a801b00fe01542698d8107064a8c9e4d3b928314a8e3ff8801110621c440487a908c202c423e829b0cbf322c6828d4286a712d41ec84dd00fe01a402a81a306a630e426d80b10f4e220c3dd93c928964a8c063801b00d2197aa25c07f0346015405887a711061eec06680c10036053496d8787273a150465e822b197d4f263d4887110021e9c44187bb0f4a220440981a30176030420384b5003601fc034805507c20f941be800b08e2057c0ad8475065605cc27394310bc2071433081d719f50d4e0d180cd018e030425a807f00d201543a98353279202c414e82a11a72349c2a0825b197e00a409552a3818e200e3868701025f04bc1b5830c86a7134c0d180cd0182101c25a807f00aa1d4ca2580b1053a0a841a98d270706341412b83e1190a0974401847d254650faa25c0550f4e1ea444188710f76200403283e0a793134c06684b50f4e1ea444188710f76200403293b9286933fe063865f825605460d180cd018201fc3a9802901fa096c0af815b06564f22032c1a3003601fc005838302be0cac1a9401b80d2006c032815101a2036c06e80d301be508467f946705560d9c0428d0b06c2132c32f5445a44231120a8c01b00d205442ef54238cc22c3aa10cd8323fe340a9e0c6ef0572362a3c2c14d0ea606643c28d0325830c1c1af4d95a3fe0d9c6c14d91811611ca32fd2c1019d0546032801b09aa13640a88d7f0cbe35746ab8d71845e34c232fc065003613549e0815180ca006c26c84cb02a2360c32f8d611aae32061178d348cbf019400d84cb1ae20546032801b09b2311426884b10b8601fc02a8753080e054414f8c811b22355c6c08c470b1a1af45a18155064a02c43d287a9110221c4409880109d2506423d865f2655364600d84d9190201946228151053e1344258807f00aa1d4c12186bd1ade02c40aa8b429903019400d84d119023644032801b09b231140a8875328ad3646258807f00ca006c26c8c4502a20a7c02a8155016235be3d2888110265132640cd8106c235ba0a8c01b09b201940a88c81273e355c6a14c81803613640a88065188a134426a84b10e121c04342942b0dce05546ca8b0f8ea62d02373d44b0497) (q (ReplayFast.packedGroup 6 0x4e7c00d807f00d2015411393f501621e9c4418809189a31466a18d83188a20c423d8d80989b01fc02a80b10f4e220c40487cd0f76038400282a900c2006c3a993af06562cbca13815f02ba1dc43b78d9700160024085810918a236d42ec824727ca0d2436686bf26121182113c07f0ea6134c2668da51b0631346a58383053a0cac0588b2f0f4e1adc35f876f11061eec3e6880902be34040ae40e1800a0aa403480e1044e068c3c283670713177c65a4227844e001403482a90ea63502113c0e1000a01a4113838927324bbc6c3927b1afd4e0e96e8d80a5df4e7c00d806925b7177c8f8c7531b3e353c6df923706564eec6d5438980fe015407080050552089c97780b10f4e220c404939f00361d4c96d9383188e350c6228d7f246e0e246c0422781c200149cf801b00fe01a402a822723e24fd405887a7110620249ef8d43188a361c23d85db23de36029efc7a711062024002939f00d2177c48dc01b00fe36fc6a7891b08f636aa113c0e1000a0aa49cf8061003601fc02a92db27ea02c43d3888310124e0c6a18c4508f636040458226a707038400282a9273e018400d814d00d21d4c9c180f5019e245c3b893b0a707170c3b893dea5b703848f8d1f1000935b623e894681c3001415480690ea603846a0c36706be0d8418393828ed7135c6b6447b87065052092c3e100160e0c0928cce87171d4c59485c9163903866a080e1034632d426a8d7e81c33504002939f01c24fd400d807f00aa1d4c05887a71106202496d8c471a8635fc622923709aa36046c383898d7a518c597846507120e2c19683250ed611e423d91eca5b700149cf80e127ea01fc02a80b11a82006c3a992db0ee24f149fcc32b16614f166a784d51a8d35060028069278a068c0d08d4119914f16002939f01c24fd400d807f00aa02c49e287a7110620249fc8d87188a13446c0838328c54fe6002939f01c24fd403f805501621eac43287f10f5221c440087a711061eec9e282a900c2006c9f9832b02be002ca129434a7e74e7c6a787a51102204ca2853c5880e0384002801b00fe01a402a80b10f5221c440093c5188a4fcc6a0cd411ad54fce664854117c21b7c1f253c580fe015405887a711061eec00d93af0656057c3b88b04a75f1dc4a184d4180c20bfc9c8802902610386002939f003601fc02a875309b2134c26b8cb501c235fc6248d471b3e3664195829d165e02c435b86bf0ede1e9c44187bb0f9a20240ae815f08be340623085b30012042c08493af048d32d60d181a51b0d038603f805501c202c465a8d01053a35aa680c005273e32d46a04ca789ba1d843ae81c30bce184c65340e189a6038265ac4d309b200149cf807f00aa32d407080b106d6340c14e8cfc996b1374002939f003601fc02a87610eba070c30980e10162329c2f38d87053a353a653c75316523004122834f1a85038600282a9015b4ee4032c7a910e220043d388830f765064a1a80651b010016002836106ce329c6804005803602b400284b127524d946ce80e0800b00140568d8300d232d4a208d86996b00140568d8301f2311c696801b00fe01a402a8753034a32d49d48c39188a02c43d388830f761f344048d9d1afe018c91b8d8125ba033c1538d4303be1af4a0a8b2f04921194005838907160cb4192876b0da6056c984c5b323d94b7604493f9130536766228d2d0e121c041ec92dc996b00140568d831a5a006c3848701099213346bf868526123112056c069015a12c42ef8cb49b1b12c403485db003605343b093151b36022c23792b70bb247fc2fb84f703223634a028d9d082a27c265ad3c5278636fc26184bf281632d29e2c4b1275102b6056800528a6006c38487010996135426c93e3160e34d496ec685261102b605693a92756068c03f8055000a02b49d48c390162006c3a992dd07b248dc9e293f306564f4459753f380c601a43b88db11a9e03e41ef53c5834601fc02a80b10f4e220c40487cd0f76006c3a98db528624a6c07c832b03be117c230891702ba091c23a808f02e609740548c98a5bb006c38487010d0a32d496e93098cc2303296ec7a711061eec0d1801b00fe50c4195815f160b040465b40ad800a02b461c8b05196a132468ecdb10ee236d2582c7090e020f6434293ab034601fc02a80b10f5221c43e380cd0182006c3a98b050cc22cb4195834d0ee2353c9848218960b068c03f805501621e9c44188090f9a1eec00d87531b7e31446da9431098e4f9419581df08be2cbc0ae815f048e04be23086b70d7e1dbc2d9810b02124eba056c0cd018e068c002801b00fe01a402a870d0e02134c26684d71b4a36c469a8d9b054202c43d387a9110621c43dd880127724c14668812f19fd001658280ad1a5a001403485df003601fc26a84d909a235fc6228d810cc20e0ca0c94630ffe326e4418808815b02b4582c4b1096a12e425993a9253502b60028069015a177a1efc089054e033a1a9c08b08dd02b60d18005003601fc02a84d509b2134461c80b10f4a1e9c4408883102620240568d311a6634f41c193c525b902b603f81a300aa02c43d3888310121f343dd870109b21c2426a868509a2031c00d80ad1b322c141ef8460815b01fc0d1805501621e9c44187bb003601a43a980ad0656057c59680fd020619840958cd6815b01fc0d1805501621ea443888012862) (ReplayFast.packedGroup 6 0x12d46b840ad86560bbc5554065800a02b41228d5700ca0c9611788ba80cb019400280ad048a355c95f933b064a34a21c4d27b1ac90c961928d3f05624d82192d2371abe006c1924245815a019400d8069071211e49cf83e5048a1dae3b892da848b02b423c939f003601941f2814d048911e623c822708f201943b58771045e513c69c476b815a4af423c4389815a019400d8389273e1dac1f2cc451afe350c91b83e48ed74e7c0568065003605343e484d50ed51f263a993f91a8d0e2623c822700360194056838909aa08bc9d547b58ee234e23b5d1f10ee209169d8824487131c2438083891b4511e600280ad00ca35646ae8d6908f2514c9464479800a135494640ad80ca01a43a980ad05720d7c23c939905f21daa23cc00508f21ed491044799aba135c91040ad80ca001400d807f00aa1d4c05687c9273e4e649f684d909a6135c65a8c491b32367c6bf8d4701620cac3d38b2f11061adc35f876f0f761f34404845f02be1184004810b021211e4a0182468f93019405687b5000a1f246208d2c8f93245403280ad0f6a1bbc159941c8f6b135c6b840ad800a357426b8c8d188234a2032c00500361c2438083d900ca02b46ab92bf07131a1437340ad815a01a41c480650f6a4e7c9fa801b015a101c03f805501621e943d388811106204c40487c9188a350c23d898709d232ac6c047c980ca1ed49cf93f500fe015405887a51102204c056840700d21f2448ac32b04891f266aa84ed0ee217842ed8d4e8f6b001403280ad00360f6438087090d0a01a42ef87b30dce4af23d9cd59251a35a2032c0ad24420014056939900ca068c9e0406580ca1aee070824504970cac113c22f1a59038603f8055000a4f6405887a711061eec11e801b00d21d4c9d0891502be03f4081812b1985019600280e100ca332c14a8d2c80cb0384056807f00aa02c4a0e93b705664f8403240e1800a356469f93b70566089a056c0050036092c9cf80ad1aae03840d18cb5188a350c26883e59b020c9635e8c1081c3006c002824b273e02b46ab93f5080e01fc02a80b10f4a1ea4440887110262004070824506560cb41928c45188e304427684e90d761ac436f85ab286a0f94394838523d9091600d81258ea62cc2070cd431aaa30443b886df1a9e50642688d48815b092c06680690ea613640568cb525824bc2056c4d309b2092c9cf80cd080e001400d806900aa1d4c056835f05d20be418380e1024a0a4c3c28be1048a2c72092c40700fe015405887a910e220043d981251aee3654a0d47859aca150466140e187b2353c6a48cc107061f242a087b5275a0f82056c4d3019a001403f805501c2134c125939f019a001403f80551a8634fc14b80ac84970f6400d87090e021e14342824b03463114373cc110dbe3032125c0050f0a092c066807f00d201543a980b10dce1ea443887c71a020d7c95f82e926be22ea680c0050f0a092c373823d00fe0154058801b1a02345c1178d6f1a71345e1ec87010e121a143a98d29274235a43308b2c9a030014680822f1a2e34b2680cd590ee235a2125cc3904964afa373c005019a03043a984dd0f0a50ac12d802d07b201fc02a80b10f4a22044098d011b16136c37392bc9b17101ca1e4785800a13643c281a528711e160028d8b047a1e14950829b1a511e16066878509a63654a1d8d329b2b01fc02a80b10f5221c440093c89b171d4c06680c1000a01fca15825b03d6362c6ca829525e9365606680051a01362e06684d300aa02c43d488711002362c3758655045e50646994d8b819a34069b08d288f0b134c06680051b16089e002807f00aa332c05640e1a7b202b605680b0800b006c034800500c24e7c15480e10962089c68086ef2786365462284bf0f0a03e406786e1130536569e1801b00d247c46a0d27b1b19340611384b105520f6425d84c10f0a20c49d493148f0b36c46d291ef0bb5089e25884b5097212cc67c929b0bb632348f78d9881c30014154806901c2089c0d1878506ce365465a422781c20014154939f00c2006c0a680690ec21d4c1138d0106ce0d7c1838d970dde49e4a008d4101f220c406780851306064435e88b71a1205dc6484d979a82132497b4d419a1604e46684d01844e038400282a9273e018400d8069160e1bbc6cb92ef1a0235026cbcd83188a03e44189383019d34063a98d009a8305e46aa4b07960e1b8c6288d410ee247c26a0cd83099235fa628c6e31b6a13246d14c4f9a9613246a346e3899a135c6cd4227800a0aa400d80690ea6089c1af82e918a24ea493c8d970dc6177c6274c51844e001403482a90ea60d7c18382e906ce03849cf801b00fe015462892791b2e1b8c62784cb09a2352c6d2829f1a81365e113800500d20aa43a9835f060e03849cf801b00fe01546688cc110620a7c6678d41816211ec64d87a68dc701fc081854117c21b8c9794c5180fe1d843ae84d9099a31343098d4b19a20e2c081854117c20914979422781c20014154939f003601fc0348055044e1bbc9fa80b10f4e220c4048c5127be001415480e1044e1bbc030801b00d21d4c9d78d018656245c3b880cf01f236d2113c0e1000a4e7c03f8055044e31349fa80b11a02360c2658d869a031e9c441880901c23134002939f003601fc9f9891b099613449f1847b1b49313626c84cd1b61089e07080050552))))) (q (q (q (ReplayFast.packedGroup 6 0x34c47d44658ec21d4c23240e1800a505a01bc227000a1cfc03480cd006e30dc03580e1273e4b844188c51189e1af46248d9909923692418c0cd018e089c9cf8c81254a1d4c060806902e200a407e8c3709621c34380939105d20c3c64188310d7636c46688d4b0a8202049794c83800a1cfc1b5940127b61af49ff4c81800a1cfc0348cef19ee20c494340e1806e30dc0704c49a46e20c46cd4c37819a0304002873f00d21d4c26593e309a233bc6d281710d7a00a412d8d4a81c3089c01b80cd00d203844188d1c81c3089c06680c100d21d4c07092a502e200a43e4c25b12350386002873f19ee33749819286806f089c00287c901c201ac61b939f25c200dc952939f000a1cfca168c0b0d7a311e3b892ec986f00143e480e100d6089c61c8c4681c3033406080050e7e01a461b927b09a2038435e8d98988f033406080690ea600dc95281710052096c48d92370dc1246e002873f064a302c35e8478806f037c25880cd0182001439f80550ea633ac67b9237250e33b49ce8d0504ae020c66d8c7f04ba02c401b847d263e02523e4c70d0e02089c3e492a5048a031c3a980c100d205c40149391061e0dac0b642458ea60334060806902e200a412d92a5000a1cfc48d84d1048a069c66b8ccf18831af46604245a5c2001439f8987117609143308c0b99ae2d9e09a8cb6930f037c258801b08f1246e1ec8753019a030403481710052096c970802b080e037c26e84b1000a015403584db08e211d4a088081122b02c43d2888127a923ee68792df193122ee6aa86611a4d1f26002873f19ee1f249cf88ba8f93001467b873f19ba1f2445dd28709a24daa3e4c00526051ed6002936c8f671d843af8087010a022c63f84ab1ada33b23c0c2a11a4d089e11380050dc74dec09a8ca888cb021c9628171003a11940674227855a2c8c35d82270ddd1aee002806901b6034c06f8d0b19264b7c6774227800a136403584d709a612c4113829d16460ab437186bb19de4a943b5ccd1026a32c2371c00519d64a94370cccd026a32b235dc00500ca33b49528479999e04d465743e585de5022113cb23044e4e7c1f2446581d603d40ca43e5800a338495283259982092e09a8ca2844f4ea41f282ad000a030426984d909ae092c070822700d60a8419243e581a6037ca304325810612c4156800500aa02c43d48871100201946778c4d27724a949828cd081c30014034875319d603846a3424b800a01a43a98cdd01c2349a113c00500d21d4c6768d4901c34bfc0b8406b834e06ac66992a519e501969dc801b80aa020c9899418800b01ac002400d9a5a311438487010d0a35fc3308c0a800b0014006801b00ca49e46ab8125045e4d22032c01b001a12c4910401b801a001400d875d0ea6038412593c3044e01941958b2f0dc20f946df4065801a092c9e1806526ca31146c3923709863632125c00d04960adc3c0424b864a00143ae824b07cb47fc1bc424b87ca50dc12543e5801a092c11793388713098c525432581c2003403280691b060c946cd92371b4a12f49944325801a12c49cc8065097613046d293d31b61092e00684b1273200146ac80e1001a01a41258d5d25f212f41c4424b801a019400284bb0982357c9e98d6481c30034032800500d203849e181250492130c25f8d4125d909266aa808911f64af2113c00d278601946da8db1098612fc6c692371b49049697d8d6881c300340708d43024a4d8c25e8dbd1a9d04962608d2328aa353a070c4b12591003600280e1001a04946ab8324824b003415c806500d21d4c1af80e1024a0a4c23c932305d201fc69a8307273233443718c4d02060684a04412581c2019400693471a96022447d8c80801b03840328005003601fc02a83e5044e4e7c9f680b10f4e220c3dd87cd1012092c35d876b024a360c6228d7f246e360496e86bd282a1194005800d08ea056c124817304ba098c64580ed01511dae35d824b00ca0f9403f805501c20014113939f27da02c43d3888310121e94440879b00361dac6c18c4508f6360404592b7098e4ef4645476b922a1aea092c32b02491aee1258065044e4e7c00d80691aaa350c35d8b070ed51aee35d8227049601a49cf878d8bbe504235dc227273e01946a58d43049635541f2807f00aa038400293ed01621e9c441880909961dc448d424b80ca0f9403f805501c20014113939f27da02c43d388830f760adc12586bb1b061334379866d0476362235dc2b700ca006c03f832b02be04049918cb084970adc9cf8d4b099a1bcc336823b1aa109169a68d3c844f0384113824b048a11e469e944f0f69092e12280e107b21aec12587010e121a14002801b0ea62cbc59686df28851aee0708227048a038423c8d3d1a4e1aeca2987b48d7703346414479845e0382122c065048a0f960d18199284232d2122c6bb01c2091499b941c848b03840328c8081c30194002801b00d2358407082451ad2355c69483e51aba4be426484791a7e1af41198d67085a01b45b3447985621e321f2cd571a5235a438487010ebe1d4c1ec86610d0a302c596822b07ca08f435e82411abe2a2495b828a87cb34fc15892ce848b03841a58065000a358436e84cd2889038600280e100ca35843d984cb28a503860028d59034601946b0933701c234fa032c00500d2019425884b5096633e49f592f924f6) (q (ReplayFast.packedGroup 6 0x89c122c2651b01089e1138d871b7e0cac121c6bd2639089e38087090d0a164458381c7001a1af462241c78ea60cac3b88b2d1a7a196c6e04179888e1aa49428072825f001438487010ea631846348c6f18f20cac35e8b2f268a49ec342929718d9036e1b5830d025e04a2004c0db001105b602f812b025f005494040db80be200a01bc8090f9a1eec2c8800518c231a461a81df0656117c12680db02be04bc0ae4009964601a40048cef19b2038c01b93a880134ea4591807900d24ba425884d909ae00dc085814f001234340718c4c829f36940718d0880130cac985875d0ec2184c3a9859100122ca444185c90ffe07246838d0b070613941f0410b9b06038c681400990121f343dd85910ea60cac22f8009048e2ca4126815f02ba11843b786cd0d7e042c08485b30692071c61e91ec81c3001462e80e318e101e697480e100f21e340028c631a92355425f8d2700b2017c034816d016250448ff814f1a9505b60028c631aaa12fc693805901e2350c02f87a910e220043b893c5070622ec1f183f900e20054095407981c24ba403c878c82a3011c078805f00e501e667e8d491aaa12fc693805900d201e405880e31a96132c0bc8d4e80f3355425f8d2700b2001463180f10f5221c440081791a9e4f1426583831176352c1f183f907f63514025807881c3017c9d48d491646352c2598d2700b20014631806925d2136426b80e10162053e06c8c87024b011c9a540e19a92351c1c18ce11a9e1644259800518c64ba43d388831012118423b847d1a8a321c025934a80d301a414e829b1a5901a63c08d42806f135c98584d909624ba405887a70f521eac441887110ca1eec3e387f100d200da06dc247001300240ef815f1a66164469c406989b202ec02f800500d20ba406d80e118b5036e05d805f000a036c63480e180de005409440db8176017c0028129002a0544037934480d3135c98580db27d201a466e40db89ae4c2c6968069855a077c9dc821880cb0fe403b40378f4e220c3dd8d431a9233846a7859119fd001601b800500ca01a41218d5680d3053c0348037024a0196002808b00d21d4c06d8171005611cc06680e0800b019401b80690ea60ad41af82f9272e00dc0348753056a0d7c17c800526e9053e034803706ce05b2092c753056a0d7c17c800519c90196002873f00ca00dc06d80e105620ae41a8927928561af40a740e180d24a9401b933302d9036e1138065806e0014034870d0e021d4c155835f06c24dcc1884037800a1b8c01b800500d201940708061273e11bc12180db259601aa06dd2370116115400280690ea6036c94d8ceb02e200ac23984d1188d036e045806900aa1d4c122812502e2036c015847308e212c426384d108ea0924058808100fa33046a78c8725be25aa124c7a51102204c3b5840709d10496002806900aa338c65c92e919ee037426180b10f5221c440081251b220df41c78ce908020f842a085df19e5091603492a5024a3644015812a8487134c9cc40e1806e019491b845501c235c497c40e1806e0194070808b00d21d4c1138171005611cc12284c709a23472092c4d10f690386002806909a63644015927f265901960328125273e0384952847900ca04949cf80e1254a001439f939f049504961218037000a01a411392a5024a069c035927b1999049601b8243024a053c97c412580ca30e401b8227064a08f42c58125097e09222c5d35304ba020c03492c502e6036c952805501621e94440879b270208bc9e68091190a09e497a4325864a302a121c06504864e7c07092a51235092e22c824b0d7a2d9a22ccc4119ad0d466af8d3f0d7a35a2121c065006e001461c824306a201ac4188245186d0d4601b80651872090c3a9808700d205c401492a506a2177c0328c39006e090c95286e100ca00dc61c8243254a1d4c043806902e203f406d83d9262a08bc6af93b519861e1404192f286a31d4c06687c884870f6438087090d0a4c540028cf719da3374330824306a22c3a121c083000a338c06e845926d501960329399006e0194121858b1a5234c4374866b047634ea2c5c03700ca090c113808700d21d4c0b8801d005608bc01b8d5d187e0fda232c58f0b1647b2121c065273201942328831006e036c37782b30d76090a418c00500d2177c03540db80d2036c06e92fd285d1aee1c184bb0106332c952805501621e9c441878328561aec370ccbf026a328235dc753010e01a40b880fd00aa077c0078035045e3292232c065273200dc113c0052659019601b84d7044e4a9437080370ea603340608069044e05c4014825b08de4a9400284d900d61334063806504421954336846488df4f649f68d3e88cb261c6d9823b1ac1019601b84cd278e090c25880371996001426c806b099a1aec0668064844f001426c806b099a1aec26b84b1019a338c6768cef19d60a5c0324037800a1b8c11380690ec21d7c01b8831273e0aa42328c8101c21374045846f08e64b34a3448319062089c01b806911f611942ef82a71816311c192d2a5000a1cfc35e832498174a9460548fb800a01a46758cf724f64daa418c03700d2177c1138037000a01a4418808b08e600ac93f936c9063089c1ec8c39006e001439f8069262a1ed423282a7285a02049e88753010e01a40b880fd254a00140358cd727ae34f417792f301b6) (ReplayFast.packedGroup 6 0xf94570445f8cc2366c647845988fa1b7c56143e595f2116c560432580fe335c6da945f27ba368c081832487171d4c0048089054e096c00f939d1a0a095c12e806500fe068c1c580f103c90e2e98a930b000a31bc0a88327065303e426580ce844f03c41134327800a31e4130c77118e901963a9800901120a9c12d800504c202ec032822718b50196004826109ae02ec3a98089054e096c0028065044e31a2130c2a70ddd019603f80651646002404482a70ea6095c12e8d05273a08f49858d2f04c24ea405d875301120a9c113825a864b0e0c01e847d01b202540078323a64e1e7a132c75f0ec212ac3a9940719a231f423e8b0b069a2afa130c00502a231ba113c01f03cb005c0374151800a31846388c5f18a60a8401e847d01b201a69d3809480131c24380875300120194a0b81a3196a36046968d43188a49ec35e86851afe00343308155167d01960328ce7104e01aa032c82719690026974800500120194a0b815100d207946348d81188a03c435e8d6b06d6089c2ef8245800a31a41ec8063193e09142178073008e4c5c6d38a1a844f018c26a822683cb07946d7877124f636aa0f2c32b07b21c3438083150ea607941308265165e116435e82ef1a7909961ec81e50bbe090a130c70d0e020c54195816d07b2018c26a82270497090c8f887711af5090e2c8940705de34e20f2c32b0ea62aac55985910d7a36146df406982a20194a0b8701000a1c243a9868500d231a46c08d2d1afe311402e80f10cc21af4125800c80d31c0403287090d0a0544a0b870d00120c543a9832b00d234cc6678daf26620bbc558406982a20194a0b870d0e02002418a806925d2053c2ef84cb065605b43a9824304c2079455542618e021c2434293ef04931d4c1778ccd19ae116494b424386561d4c1248b2f15561af41218d3c84930cac0b69315261607941218d3d1a6a099467d4243a616077c1778ccd1976334466b84590cc2038c9e741e58176031c38087090d0a1d843af875315662ac435e845b1a7a368c553865b095612946e08047240905b6002875318c23164a2e8c78829f0cac3868701062a02b402e81c7029e16441218dbe82a30194a0b870d0e02002418a8d431a92349c6608d5505de036c93d940e825f011c03940db9aaa310c38487010ea6351c34288bb15622b8457c807986520c8c2c9858d0eda1ae435791ec80cb1c343808009062a00143b0875f055a2c8c032873f19ce33b462d8cdd19c232e4677805d01e20bbc06d84d7019e021403c87b281b7337465c82ef0e7e1afc35b8c3b0ea6209c6758cf30a822aa4568876f06420c9c23240658012019406d806307b2135c93d8b23055a1c3438083150ec21d7c05680f1019e0214255812f1b02327c6c18d6d191504be3a9832b11d6245c490890f280e116c1778d3281b72c8c3868701062a01a4974930b2752209c25880ad01b636046968d7f1b0e33246c183830a8216445688d6b042e0f9c951836b0215036e41393a916461d4c19580db029e501c0978d331b3236ac17785411551053e3a98aab163a0dac0918cc6825f1d843af8753280e164469c8d9f05de2acc554845b0a7a2a9c6db84ab094a011c90640db89624c2c3b0875d0c2604bca0380db020634cc6cc8dab029e0f92097c75315560e2c69c82ef19a5036e25887530b22501c69c8d0d189a040c17780e3155a02c43d388830f7607140ac40ad8e1a1c0418a80050ea6318462c8c69268a02b2032cb23055a1c343808315000a1d843af8c631a8635246938cc100ba03c4177806509ae033c04288fd11ea01e6255845b11dd019666088271a8e353c2a0859115a1002603c8009282e04bc0b680790012505c03280db24f60f6409780f100d207946c08d03193e311435e8245085e4c640a88a1b02ee322a122cd871a061d843ae86131b06179c60041e5a4f60f64a0b92e9048a311c195927b07b21d4c25f86bd123a2cbc2c881e51a1a220c3d380b101aa038c64b9329085e0542122c32b24f60f6407887531a1e3684122842f263205444f08177193109166df87610eba091206dc12f0492017c386870101b5092638087090d0a04bc078805f0ea609246c08d2d1afe31146ce86610d7a092e59f8153145a4c5c03742498e021c24342832b049234cc6cc94231b5d092602f85df038f0cac0e386bd0ee24c720e3c7010e121a1407887610eba368c6df8591038e05e4122c613049236d2032c00900f204bc0b68079001204bc25880bb00be01a497487090e021d4c11385c324f6132c9858685048a36046258d331b32053c6d7832b0cc202c459687a70f52220c4388261100201941f142458e02002438492e900be01e4097822724f61a1498584cb0b8612c405d80690ea609146968d7f021631141c1866101621af43d4800d167e21c40a98801145a0f8c1fc9318848b4c2c25887530656092c1228b2f0d7a343c07180b10f4e220c3dd941f02b9092e98d9328848b0cac38087090d0a4c2c2588753048a1af40f28b3f11061e9c05880e319f6198468342458962343c07180b10f4e220c3dd929f160a0562113c22707b21324122875d0ec2184c25880690496361c69c8dbf1a1a36c48f8805904cb038c126d3a503c9092e2c88b070492340c62285e70d7a3002124c75306561dc459485e71a1d089e05d87090e021a1426d84dd02f2))) (q (ReplayFast.packedGroup 6 0x68c0028c631a7e349c6a78059097a16440e0800518c601748ff8d4f01ee01fc64380d701621eac432883d00f2075c2f086070ba6353429d85391982351c095802b23f101e698b9210801b002403c814f001a05e2113c4b32685071e22d8a4482f305e40e0c0472421065e023805d269505e63b0875f0ea60a2c2558179065605b40cb8d611b62098c2c88a4a82db1d7c14587531912325c2c8816d1495065e3a9847d148a2c2c13185911ac905e63af828b1a7e321c6a78d4b0b2211f452f816d9a2605460249210829f0024097c75d06f101e666581a300fe00146308c7118c6319402c80e509660cac0ef80b10f4e220c3dd87cd048e0974131825f18a6317c042804d00f203a462b80a3020205cc0ac40798656036c006c4d90bbd00263a98009017a03240cb800d19ce33b466e808300b20a849f3941719ee4e74682825704b612fc66d8c7f04ba005c01e807900d203543b893f080f3001462d847f08fa33a421d8cee801b0024006800518d202dc061938880cb012491e400d801a002406480bd000a1c3438487010ea605e40328c6f1a6636bc1138315199e0bbc03c8d4904b6162c33e8dad0cb22bea03cc75306562ad2032c1791872003400480c9017a1d8438687090e021d4c1138315038206cc032939d1a0a096c0c8802d00f2092c03f800518c2316463c8c5d18be314c02c82ef097e00f40bb80d513a64c8422d89cc80f31d4c00480c9017a019412d802d04ae09743b081c1036634140c8939d047a1c343808227062a05e4006807f032e032c06187090eba1d7c0a884ab0b1619f432683f108661d2403c858d069a071c1778d35161a36ea03ccdb51932370423e923480cb00240e081b30e1a1c04113831502f2003405b80c302da0194217812f0e1a1c0418a87610ea6064403c832b029e1af46d389e4829f1d4c69e8d0f1932335c1778177138901e63a98d551886349c6438cc119fa0bbc0bb89cd138a01e44e9406583661d4c032814f0656515c3a98d3d19ae0bbc55a41c18e1a1c04113831502f200341ec8009032e032405e87090ea60704124823d273a341412b825b04ba00b412183270497162c33e91fc84870f6403f87090e0205442c5867d04850926a16832b04961d4c5598aab0d7a3682113c009037a05e40068327019602dc06187090e0201bc03b8019086a19f41fb4179a7ce00220a7c0b7018600149598c6280cb1d843af8753095606440bc832b00ca071c1778d3519f6053c64241c78ea632ec668814f18f905e66a58cfd1a4e321c660847d02ee0bbc4e4414f82ee11f44ed40db8eba1d8430980050ea64d1463a8c7118ba179c59440658ea62acc555845b154d003603f8009032e032c98593a9262a30e40328d811a5a31146bf936f0706198406d8cc90206003435e8d430cbe4e7468c803d001e1e0c44187a70ffe02c498280d5253900363808d2d01964ea46228d7f0cc21c2434287610ea6003459f859102a6361c51681b3031d036e69680cb275231146bf86610e021c243428761023a06bc9fe8d030b22003435e8d430cbe34140bb819114310196380800901964ea438486850e1a089c032800901964ea438087090d0a4c2c03f80b70192030c05e87610e1a1d4c0e38315029e06cc12680db047a4e74682825704b6064412e81d9049205e46988cbf19f636ec6888383020605dc01e80d5001e0c8c0484179800a0bbc62c8cbd02f208b466a4249800a09941248d3118c2195c0bc8d3a849309941248179268109963a98ab115c2054c4e84249800a31b46298c5d0cc205dc4e840db8e021c24342875302da036c0bc82491a62349c69d832b0d7a4f2a126c7010e121a1400287610ea631e469e8cd71b4605e41778dc10cb62ac457093b102a634140c889d0829f071c00480cb275202dc06480c3017a1d4c0a783272822079412d40658e02002406593a90e121a143868065044f34cc6d79331044e0c5466782ef15f5089e0de940c80cb002406593a918721c043848685262a4c2c03f81970e1a1d4c0e38315044e06cc032808d1a0a099406d82491b7634d467d832b0d7a038c1268b2e84930bbc124832b1981036e3a980db06564e520b6c00518c60cac0b642658e021c24342931500fe00143b0875f0ea631e469e8cd71b6a368c68793b105de040c0718ab315562ac4979845b0cb60f745538dc1154a110425240658e021c24342931526161d843af84ab032201941328d35190a33ec23e8b0d02ee0d344e442658ebe1d84255846508be0f92032c7531a7a335c6da8c9900ca0bbc23e832b154d089e3868701038e0c5400480cb27521c24342930b019202f43b0875f0ea6053c0e094111a0a095c12d84ab04ba0764192845908ca4fba0e3c00901964ea406480c3017a1d4c0d781bd064e071c113941080cb01fc6da945f27ba343c23e80d9007a4c82004c009000a11bc62d4009801200142378c68801301fc032875300120224153825b003e095c12e8d05273a068c1c5847308de11e2121c75f0ec212ac132853d0b1a090c373458d87ca1b7c57e453d9a7a0bbc29e458b81e2007c00b843500e514f66da945f1b4211f455f4479800a0544637447381f21324067446f801202243a982a7044f089c12d4151800a31e425f8c6100b20542232c2ef19a231f41a68b0c88b3341411e83e508be36ec22c8d3487cb) (q (ReplayFast.packedGroup 6 0x315a123c00518a509160028c5a848700146344227800a31da0ecc6d50ed104b602f812c838f01fc080817502b105e643487d682e3083c36a836f0ed105b63be91e2829f18243b44125836617e40eb410b80c60fda06dd0e905de4072058c7f3101d01be03c83610011003603e80d704d600f40484009801a002404380050ea601bc0d68171003a00549408c6f18d2020c0d692c502e64b7c952800518ca31649ad8c5318ae0a5c02b81a70076036c048879d11061e9c11380b118e212f48ff8c7481b7001412e826326a6318a037c00901b605b402e876100de4d2c05b812481b74a940028c5918ba04cc62b400d801a018400492a5010e1c34380875301b606b40b8802927220dac18740db801a002406d800518d205b4030923a81b71d741bb800d00c200240a6831700624e4400b802924fe02dc037800d273e00240028c6f18c6036c35e8c7881b7001462e819d01060aa49cf8061010e1d4c06d8b23029e042c32a86f30442032c0148170801b0034386836b05c501e60028c66801b0024006800500f231a20b6c0870ec21d4c99a4125832a4b12006c009254a1c343808315001a01e6078805d010e1d843a9937e801b053401892a5010e00143a98c6118de317462c82a1033a0bbc0068c790d7a318c153825b005249fc0dc8260801b020c02c80050ea60ab45918c7101c212cc05887a910e21f1c006821903b2077c12d8c62801b0ab49dc400980124e7c006941700f20adc0028c5b1a36338c15b8cdb0dd608dc3368cf480f300346768009273e505c06d8ceb070612ec15b8ce719c20a740028c5b25d201840788b23029e33bc67a840500f2049466c407980b606740719432801b05b4004800d00f235640028c6901de4e7c6a18d8100c21d843af815100de34641448047262e012c12f8ca9191609146be4079800a31a4077939f00c21d7c03c416d801a05b4386815105c905b6123832b02da0034004939f02f200243ae83750486005c0e34179800a31bc0bc8c78838f4e7c0e380e9010a001463280610ebe1d4c15b824303d2317c144825f0146292c0e692192689090e00280db18da0adc0308753043e0bfc99f8c59268a1fbc63a41c7800a319463787610ebe1d4c1458c530486098c8ff8a51149612ac0e34247801a00249cf816d00c2001463180ef1a9234fc3b0875f02a201bc1448047262e012c6518c871a263514122c4ad02f611fc4d9416d801a00249cf80610ebe03d40af807982da01e40f2c0f505520b1a092d2b301ea0aa49cf875f02da04920e0c1af019d05b603080492501057e002836b18cd053e154866d0dd500363ae800d06f104be0f4820e825302dc056c0bb0bbd00360068009000a02b4634400d801a001463780ad00110036004800d015a001463c8005273e057a006c00d00120aa499f410b800a318c0708c7118da31dc14e84b300b60e0c202930e801b00249cf92e900c2001465a800d18d236046a18d031b0e03c425e8591021631149fa86bd130209146bf847b1012220c3d380b101aa4acc645410b9b0e12f40028c6901e2340c9cf80611646036c6c1810b1afe329c02d838301621e9c441880908c211dc6be804b00dd0036004800d015a0c9a092c28d058d0036004939f164602b400640db89ae3232056c06501e20aa49cf80610ebe0b1c03cd2b3051900360028c630656036a004c14f001a002466e8ce3000a316c0a8822919b50036004800d029e34b46ac800518d205442e8407185661bca006c009029e00346998d5f000a01e4637400d801200340a7807123fe068c03f80ad025205b4097805d024a0544077805d01121d7c3a981e4825f0224002875318c201643ec825d04b207ac9ac4129999602b43af8753025205e40a88289025e349c688832b04be294a097d1ff02f2054402e81a300fe049402c8d13025d05e6002815f8ea6516463141298ea60d449d08b42815b001463c81291ad101c60a78009000a01c46378d331abe01e60a8807880e300240a7800d00e205e40af80890ebe1d4c05680c5017207040a881e5851e079412c41c1800a09820bcc16d000a31e4094c151025105b604480050ea63194077815102da005c0238c7b04b105b6002920f18c901c6006814f00e2057e0e0832680e300240a78071001a05b4a084071800a319469f807102f104a60948d3c825f4bac1148d20825308a469240ad81121d7c3a992d104ad00363af8009001a0224159875304ae096c0f5828f003e005c056934b0ea60acc044825b03d600da056c0052696319203cc2291a3d00de002935918c100369f380091996068c03f8005001a31bc6998d4900b2077c195812f038235246af800518de1d843af87530516324413180d71496091c3e688830f4e02c42e78dab23fe369425584b5148a366426f8483148610a46c7400d801200340a791ff00f201c40b681c123fe002466581a300fe001463080ad268a31d402c81df097a00dc44187a70fda02c402f832b034601fc9f482e9025203f40af87bd10ca1f4415f824682db0cac0048ccb034601fc3af87530516090c0b6826301ae292c4658a510b22117469c80b103be1eb2121c0050ea64d141c48c5280e30cac07b91ff000a1d7c3a9870b18ca359402e8591122e05441448d151496099c6448047014e01c421d921b24ee32946ad8d630a3e2c5203cd1ff1996) (ReplayFast.packedGroup 6 0x5ec7814ca7855e07c41104ca5809e029a651c6cd0dbe162c44b8c8883f31b34120853d0fc20cba0fbc1f703f21c52650d1c30ab2171464fd387108617b264cc1e90441325e2fc85dc992701640ed84729923020c25e876c991f08ec87845e58bca17a47634c8d860a04c2645c1b7067605a2644c7270ee9321e07a8c858362033a248c5b709221da2641c0f5190306cc0674c7fa2c2104c8bc4c7d89ae0fd263dc4c90a0531e60f5825298ef0dac1b1913898eb1a545bb4c738d1e1a245b94c71a3d21cf231bc61b0c6d21ae4358c71026a050c82686bd200931c6638813d1e6e1af47a54c719f1a1af47e14c6f845e3fea636c59108c11e8613180910f424e2a635c6ff0b1931a604482b1019d319e15a821e98cb127c2824c638c4a318639a871498bf02ec05c86ee98bb06d4086813098b71b0c1a5823d067931661418c5781d6029a629c35505aa0cf2628c34d238e47543bb4c4f8b7e02840ca4c4d85560d7a194c37b0652185a625c6190c653126286854f0a45311e2e493670bda1bfc44e4c45903e2262621c77b0ed131062da896a987f16d42974c3d877614da61dc52f07af1c3c32543cd879a00641eb4c3981da029a61bc7110ca130d63bc87689817207442786310df614822cec5cd0b392d9e10482e4967f0b3c1724b2f877e14da591c77d0c192c761e28650962b1df40e98376961f0d2c19f4b0d908617aa585c3bf24892c1e311802e960b171c2cc4ae1903e148a560c71f24bd2afe1d58ab38b262052558c6230c4200ba556c5d10a792aa626e85ea9237159429083a1032a12bc0e184dd0bdd1f9e2d1891a82f305e43f34aa78d8e1da2552d38d0e75290e167833c945b07ac12a49db83860de24e8d3931066261e43b925e9303186c362496b8efa1da248ec2cb069a0cd248dc50f0b35245e158833b26ad23ee04280e9019d23ae1c6842507dd232e02780a4834323ac0d088ca91d723ac7e881a920e123ae0d381a303563f5a465c1a5034640aa45dd32f0ffd22562dc8194912322448a1841522792246200840b227d223e02380a48ddb0ab426686ec8c2b1b64256460f8c2a1d94307488d85560b1a445c113059e05a2444c20f05a20b8a404c38d1011221e06c803f09060252442c2c7019a140a441c6050ed12206222807690f306ec0954871837e1772437c0f9058d19de33b84b70982466233bd1ad096a466a33ac6750cee1c52314c6290e2921ae435813502864102435cf41027a3eca1ccc399072e1c52406c081053a203206dc0db22a521a61c983ce90cb0dc43b447d785061f5a3c6c78d10661652430c36d0ed1216e287859490b30b34170485389aa042a428c4b70ed9212600a920e908f004c907483d855a0b1a0e0c05f038120de2dd876890630d64067482d8e220b8a194c2ab037e0ca2408c1bf102120ae2f484e6904f0dfc1f04823825600ac1f7481987260f4a408c2b92431203e26a83f4901313541f748078906024a402c4c907dd200e16f87149003191c3fcc7470d591fd614287688fe71f8429e47f1805a0f423f7c7470b0d1fb615c86f08fd70e3408547dd859e0d0a3ecc37f07c51f5e24f80a68fab204c27347d1877a1b54925864a8f9b191c1e947c983764d423e3c38d07a11ef6076849b014d0e4e1c983910e291eee02682850946029a3dcc1a50ed90c4e25c84e886170c2c3838312800f020c003406980fa01a23dac0d52641006e25d801a8f67037c9df478985421e223d8c4bd26091eb634392308f571d4c91f47a9896a50d23d3c07d287d1e9600293448833106c20c479d800a47ea31ac7190c6918de38c863682b301fc0ac409580fa02520adc07f02b50f8e02d83e2812301f404844638106118a1f0c05b07c10f9e02d83e682bb01fc0ae421980b20862230c08308c1024e03e8092812f01f404b45258e361492294c71b0a51149e38d85268a471c6c29144678106119a39ec7170e791d0638b87408a431c6c29046398e3218e2318c7190c6118ce38c86328f1b21e4437478590f220aa3c1c8790fb91e0643c88508b1722242c5477f91121f523b7c8710f611db644093fa88e72204239476b9102201a3adc7f50fd51cfe3fa87b88dff212442346e7909220da371c84910591b8642488228d7f21a443046bb90d2216235bc86910211abe43488048cbf21a44294479912a11e22e8c89510b5173e3f98818801f220c007459391061fe22c7c8910eb51636447875a8b17221c3ad453d910a1d6a26fc88d0eb511ee445875a88f321ac37f400f8f06003a239c77f001d071e0cc81c688e301849c8446f8112491a236c0892491119636a921c8157021405540a7810a029a10fc061043d117e045846c88bb022c238422380c2088a110c06104410896030822484b7022412d42538112094a12ac08904a909660448258867f1d4c19f43f180c60fc2098c05f026101de02e8076814b021405240a3810a028a054c085015104ae02f812a80e7017403943418ea60d0219ec7530679116604391ce82d7021c0b54169810e05a20b7c08702dd0fce03183f287eb018c1fa406b834601aa21dc00526010fde1ca922287cb001463c438b800a31d21c4c00518e50d460028c70864f00146374325800a31b2191c00518d50afe0028c6484cb00146314261800a318212bc00518bd09360028c5c8497001462c4249800a)))) (q (q (ReplayFast.packedGroup 6 0x417a0f2c65f065a32bc19588a511820b2c1a28717010a021c363876311b2169c0a9858f0fe63bd47e7875b04c60cc4832834b05de0ddc0f2905e91b332bc195832d11aa0304013801312fa236446d85770c0e259c49a83ef245a048c80d8e0b080e407a46dc8db196215844b348db817e02f41af48d98ec633e246ac65f065a0cac45288c111aa23644b048b7859622da46cc2410d9a0b2c1a28085011216c43f98f1502f63e2a46ac95b0cbe0cb419588a511820d142d887250e2e32fc47148d18e260b8a45bc34d03f1229647b808b011233bc2df894912fa263c120845b22391ace37085208bdf16bc670432d8cbe0cac19688a50bde0d1438b894b116e16848fa88750b161b3445e45ef8656229446085ef0b5216844aa45ef8bc20d1466186b30aca17ba359c9570d9a256a2f7c1c3068a1c5c04580850d661bfc2f784dd238e21d42c586c70da6339c454c5bf095522962f083450e2e32ec454894b196a23c42d4858d0dc21bfc0428087114a070c0c648a58b52022c04285ef19de16fc47788f50a1e236c290432d8656229447a815302e6178405e80b3010e0cb2452c32b0cbe229438b85ad068a23443688cec91a316b41a2871719da022c04286c70da61b3467388d112b616ec1e284ac91a3178406080bd010e25fc2ed81530b8e41b2452c65f0aca16b41a28717114a240a464c58b10ea1d02452d1c710ea32fc2c546b3868a1c5c43e858d238e32ea32fc32b19d6232446c88d5199e22942d8834705961c9435988df0efa333432f46b59ed23d540bb8eda8cbf23541a385b10e2e234432f858b10ea1c9435a4ccd91be16c41a387250e2e16dc55388e38b1621d435ac56d24bd1ace38b808b0112159492f88750b16333443688e30d661ad488e4ccf8e4a23dc46f8ccd0aca16a40458085010e497c43a887d103a1bfc6618521038617bc0c985bf11a2236e24184771e452366464832b195e236c46c85bd0b6a22940a98cce91b3236c0438cef114a054c7e7812311b1333e45280bd0166021c46f832d83ae071482a432b995e0c744d6832d124a0cac4734ccd8a1e236a665c58f0eb64d3a661c085010e063232fc6cb11c50cae195865e9957021404486d719990cae05f8025043e0dac1b08903010a021c0c688c1199e32ac1958cd08cbf0214044828b050e1b1c3b386d71206269439282cb0cbd32b62bb852e8cbf266430d81fd0e2e32b434b884d0cbe11e443d850b0e7615342b6853112c10cb619689249297021404385bd032523de042808719d1211e2a98ce0865b0c744d68caf11ee0cb44a58089017e009410f80bd016602144238ccb06d60d8c0eb8cff0b6e330c6828cd9011e34046e6822f1e15336604580891152336445b4ccb999e22a445e8ccb0596167c38b81f8908f02cc4234cf78e2e0d348ec494b817e097405982c712953346042808719a232aa4a5c32d0eca32bc18e89ad11ee02fc05e894b19ed33864c3847a9297090466180bd0166021404388bd03ae16d42db895b129604640478ed6865b32bc18e89ad19d6004c196836b2422338467d8cff817e009410f8089010e4174830822f1c453386009921106d623dc05f8025043e022467d8ce119fe341c72d823521a1341e11582291cdd33fe05f8025043e022484f90b1045e3922670ccfb002648441b1836b017e009410f825d010a02240b88cff1182338476c8dcd026a3b8a670c0850112021c0bd808f19c23df417788ee9a0302140448f1302f63e2267fc089222643541178e7299f709044d2432d995e0c744d688f719f633fc1968ccf11810cb6120832b065a3402682c8b302a6251a681c71305c934064c788fd0ae632f4091897099ff02cc009808719fe090490788bd131e07147e58f4d026a387a67fc089010e3f34044808720a604cc7a84cfd8c3618ca67dc77d04ba33e605f80bd01660b1c67bc35f06f1333e0448ccf19ee05dc0bd8f6499ef333c04280891db205d477e4ceb817e02f4045835f0011330e66188bc91ef021404388f719d316e40e9819091ef021404388f719d616fc0c948f7817e009410f83450e2e021404386d319d233bc2de8957031a0d8c47b856519eb11ec43b8ac091ef022c04488f712fa33644c74cef810a021c0c949578e2e23c44ab8ceda71a47d2674c085010e33a2675c3450e2e021404388ef129247d443b8ce708f633a62cf819299cf1b344a54ce588b61b02671c50f0a4533866708ce306c63cf2671cf311daa05dc7994ce19e6e0cac7984cdf8e5e497266ec50d0aaa148a66dc5b10e5e048c2aa81190a8e49542914cd98482116c892900305de435a66bc45b0d8933563b3819099a333441778f311f9605f47704cd38b86165a668c085010e41447a7817d1de11fce04480870666337c3f94ccf810a02240438ef320a605f47a84cad8c3632b2666c2090519332e1a688a8955b2ab43614cc985ea21fc39e489391261dd20fcc34503f1330e0a9898299831c441724cbf934a1b344734cad8d2e18ca655c085010e32ac6564cbd8e4a32f2655ccab1ed605ec78047938f262262656ccad20ad32f617a925f10ff1e5c43f4cbb8d9a23f265cc507095532de2e38596996b23c42b288f699630224043906b223e0cac8aa47958f2a148a657c023017a04c2570cae108f52a9638b8aa4995b3d5c0be8ef6995705d40bb8edc9953) (q (ReplayFast.packedGroup 6 0x1f2c083410580ba37dc6f5874700c2379462a81db03c604146f1884d10e6191c31a873b1335041e0918218820b078c0f08478801701740308de500be377462a8053114225e417682f105420bbc98892f3261a002c082810707ce198c32e8d9885e3017462a91d885db19841519311261a0f9c0058387070a4bcc17882ed1b331cec23c88729b2f17e42fe8d959bee100c6fa4d8f87f234026c6c3ff1d55362e30d86c90c65362630f864c9b0f1ab4355861f0ca1361606280b50d5a1b5c16346838a0e3ef233fc6830e0619fa6c1c40b22dd360680c8139210d359e810813921191f3601080110f99228e451841b07f2001406380c30b0e17746b3494d8ed21b544a64d7f8c861da26bec06300be3f8409a8f6e9ae31c7c3b948a38ae2018c451805d1d6e0fe46be49a18db2028425748a389c213940028403080a101c1fd89a90e8221d4439887d103a474c37f89a112ba16a492185290a4217b437c85110266228c030805f00ba014c70287770ee60674150866126260f9a4d0c9a1000a100c271894d07f6101c1fc805d1afa35c47564d7d800a161a6b8c3c50d59268600289a9080a100c3a0887d0dfe21d442784e3129a0fec203805d1a923ac46fd8d71078a265409985ed0eaa18c430d89a09ae301742028403080e3b341fc8d709af716f429a4d77818600748f9816a9ae300142c44d6f8c860f426b6c1231ad3085c7f94d5f80c6017474984051d39353e031805d1bf610146f84d4980c6017c02e8e1b080a38426a2c06300ba39142028e3c9a87018c02e869307ba3aea46ac6d111a934d6209902c800b35840024d2180ba3a424c6c063131a101c2098fa2931b018c02e8df107f637ba47cc05f00ba352232fc5a1265500164c68d4f11f215ec32f87470ef6001268ec1c51fb90016002805f1a3a351a4c6c65f12ea23fc0918d4f0e8e017c02e8e0a91f3197c47c8d4f0b021a846af48f99a9e197c3a3806100ba397c6a7865f00c21d1c02f8ff300c223b609a8f808cbf1dec6a7865f09ba018c02e893911da15ec22683a1063a353c2a6874b0e3a1cc46a28d351a8623e432d918491f323e44ac898d12de16a428681231a4124e6399831b11e123b649c88ec9a7f101c2028ed09273197c031831d1a8a34fc203916c91db1dec031806100be23b46b4831d0e961cc46a289391ffa40ec32d904e9ad71b5c3b44d69824624ba6b3c06300ba3b2c20391a29acb018c02f8407207204e484b4d638a1a14826a7c31d1a9d358639983191a25357e47f8217133d3576031806100ba398c852823521b5356e031806100ba100c20d8e629ab308a41158e889aaf018402f805d1aae38140a18f349aaf018402e813d026e37926aacd5512d215c44974d558ab6157c49b465f863a197c6a74d5192de085c4794d4f818e030c02f8d4f1aa204f42ee90229aa3031c06185dd2301353e06380c300ba177474d4d4d9d3204ec705465f9a8a197a6a4cd471a9237ac02f805d1a9704cc7054d4980be351c02e8e389a8f351c09c813f1e75351e7b481351fb922e68f988b89a8b031c06185dc9a8304d480f4d3d8272423a32fc65f063a34f269fc05d1d3534e602f805d1c32390c0998df89a673a6c81181351f35197e06180c70bba34fc02f8d41063a34cc69c88f90cbe25ba6a1c061063a43ba6a0c0c7018a018c03086550de2350488590fd0cae44326a0cd41234e19648d44d418cb619848df4d3f8e8e110c8bd4d3d9a0245ea69dd16d0cc2461a69cc0c7018a018c03087310dde1a0a69ac06322d934ce39988f09a0b34149274d31827204fc7a14d2f8ed216f42df83ce9a5b018c030840d046643e2694ce09026637a2693ce35046238da692c233047641ea691cf911bd208cc7bf4d218a8e49542904d1fa14e08cc7284d1d818602d4010801103ae16f43b482e705c6191438988890a6a1b641e84d1b80c6017c02e901b1d2604e48444d19845e08ac85b4d178dae082468acc3705c1344e030805f059a0c42688c05f00ba407c74b81392115343e1158ec89a1b018c0308d0b8c3e1a02684c06300ba3a4c683c22f2261341692988409a03031c05a850699ff112403b4cfb836a04aa67cc37f07fa0f82661c047198533b602592a890171fec40543f189ae0fc2674d083045e41fa673c2af04ee0b1a379c0bb01721bca66cc49319a30e3c22f4ccf83ea087a3d0c2930f4133361b1833c9987039c0394cbf8d7e20d265dc05f0256008c0674cb58ea61da2658c7210e7532be1d28c6b8c3618c24c7c5b90c2525fe0d88c6892cf49e415c86ea9183187c460496185a60b924adc5a10b8e16524abc6d901420a2a4aac3b3078600ba4a4d1671d3e10048b849038dbe199a06dc925065632bc05f80bd06be02fc012821f0182022c044890301b60d3488c89a50dde1af48ad48f58e6223c63bd874a83cb079449248e3a2463ca4131913491bf1b7c81348dba4a6151a46cc5b102323372460c69f0c9522de2d4871b116d07960f288c1135923560ff863891831dec19580bf017a02cc1af82c706e922964528eeb08ee3b9a452c47d08fe40c23f9c34d22ad197e0919022865b0304059850684d331ac2f641e5920632bc675832b0cbe0cb445288d5118207941348c4112f909a638b80bf010a022401280870b4e054c165834520c63bd47e782690b1e1d6c19882ef043e) (ReplayFast.packedGroup 6 0x86432a86ab1a85076602e80630c12180419283f90e8e15e40ec83e68a77041c02e806300be3844005853b1aab04cc71e453b80ba018c02f8e110bfa181c75c853b1d6d353e32587b58e1e14d2083c05d00c63a4c02e806307f2355475b831d0b0d002e1fc80c7016a002c283810683930724988410780da041c3da4c8b80c6017471d8e3f07f638f21f3c06300ba0db47538eb508223aea1b6c8831d620fec76442619bae0fec6e9400b80da041c1b6800b00c6017413083e71be201746f7805d0f6a181c1ff8e450e8e18143c88d4f07f21a0e3b485c30d050f9e130806d020e0db4031805d1d263a4471c83fb0c0e3a5a130c26100da041c1b6800b07f2018c02e819f1b1a01e47498e9109820fec1bf8e970bfe0f9c6458da71ba1322e3d180c7016a0174029801d00fa035401f87af05420a6c2818e8f1ce211d4049817302ee322c71243e780ba018c749805f1c16150426080c7018a4eb41f386550cc21bc474f4d8d80da018c02e8d8d1be1369e3028d670ed136361b6810700da002c6ce84869acf031c05a849f0a05179614a85e49a9f17fc3da498d80be017470783fb1c29220e2028d8c8f6b01744c68df48f23170c06380c300be0174010801d0496364493f85410f4a2592341c7630ece0e1c30945e5853639ba243c3f900be01741258e0f07f60ffc70a8e1b0bfe18143a3848684c301b4083836d07f2018c030805d1cc6397c73083fb07fe399473585ff0c0a1d1c02e806104c2121e3b48387818e02d41c342a384d602520edc2950f69041e1fc81db0016041c06380b500be0a8c20385031b3a3d0a151c05d020e002c02f8d4e83b7002c08383f906da017412481db0d0616dc3c885e5054610344418fbc854706a426080c7018a018402e80531bea37946d38dfb090e126c303865b1be6370c6f087b101aa4c3498882a30dde37f22f2c00b020e0db42f281db0d061e442a083a10a9a1a1c3a38d6708421abc43d874112f1359e1b685e50d060fe42db87471ace0fe435686471b56018411782351eed36ae0308f7f04563de26b3c05d049225366c288608f2316dc02e824907f2017c4418f428d07076c08385e507f20db43c8840d0d06017412483f91a021d1c4a68f8f1b0a2184296921e929b01841178f848d07031c05a86828f23017406380b50a0e37d20edc00b020e13042f2836d07f2017420384051bf6359c1e281db0bc2487a0edc05d1b4e0f140ed805f1bba06a4124847507f2014c3c880d901c6370c6f084a1243e18244a647918f2213aa6d3c07d0106370c2498df29acf041c20385e5080a01746fd836d0e8e0bb2083c5e506da018c6b38fab00c601746f8841d1f621d1c0308f8307f2041c3564d6786da0fe46c785ff00c6017419288828bcb359c1fc85e500ba01e41b680c7016a141c441c7cb110536563038d009acf018c02e8deb1f2a101c7cb45e580c6359c2f28f949acf01746f545e580ba01e43b383f9004200441b6852d079e1d946bb848f092e002c02f8407203e45cc83485410b2225921b6c36d07f2008400885e50b6e16d41e78d951acd368e391925e9b2b018c02e8d951be210547d14d9588160ff46f745e58bca0db41fc80c7016a140424b8d551acf018c02e8df71f5a10047d2436d86da002c02f8d671b2a102c6d18da7045e40426d3c00b1b3a36526d1c06100be36747fd4d958016018c030805f1b4643ec6ca8ff69b470db46b3806300be368c117900c9b47002c1b680631b4636548a14da584c6449a6d1c22f1acd368611791329acf002c031805f00ba359c75b8d9d1c2d359e6b3800a9b3f031c0108d9106c600226b3c06300be01746b38e111b2b14ec4ba4d678a7225d26a7cd9d1bb9338e1fc8d548bcb018c2f28ce31f5a106c7d54ce38816101c7dd45e580c601746ca8df086db19741fc80c7016a018c02f805d06da17946a78e931c163a641fe8e910a0e1f2c3058ce29a9f179432e83f9018e02d4031805f0a0e353c8b5813d2035353e2f283f900be100420591610f96182c6b345e580c6353c2f2840b080e45e22f2d16b083645a21b6c00b06da17926cec54112e9107e6ce918f083e46426cec415082e46926b2c401081a102c8cb45e58b860dac30885e492d3102c6ce45e587f234042f28d651aaa017c02e8e411d8a385c2f3854112d1359602f84070816426c09c90448bcb0fe468080630bca35546b2919e8bcb170c031805f00ba38f475b85e51c2214ec4b44d9d880e10348da47cb818e02d43e548d7857608bc6ae406980d2048446b4d9b84523a1a6cbc7992709356e2db83ce9a9f018c02e8e931d32100c74b4ce3827638e266cc06100ba0a541498e5a9337098c1358e488f97126428146638dae1ab232ec0c700ba00846c8806e8a87168c671453f804200441e986d5079d0e1e28183858daa1ab20ecc02100220f4c0ec83ce85e30fe42c342ed87f21ab20f1c06300c243ec6ad90f883c3078420d841d234907868cf841f2341002e005806300ba01b46f841078c8e08ac7bd400b80da002a082c6471bc5002e02e8df907f2002c0028d550b0e37da005c05d00c2379402f8ddd1bd6031c0298d971bc2066c09d8df70bee37d44c68d4f096a10141fd80e30e8e002c1ee853f0a8604140ed810700fa020c6e18cd91be5076e02e80611bca0a8414a8ded06c237a2083c19b26fa))) (q (ReplayFast.packedGroup 6 0x53e1f383f9070a053a176c17111720fe402e84dd0c0e18142fb8e431c760ffc34182ec85370bc40b8c3f900ba1d1c1b684dd1b2a0bb41ff8e3a801f05c414a82190016003c29f800b026a0fe410c829b052a20046ca800f00c201741c38e648e87168c28785208a7f0fe406380b500ba04d471f87cb0a0e22e4092429b801e0a5410c8107001605c409a83f90a7e0a6c02e87450e861f2c71f85870bf236747634745818e02d402e88d306de141c71f4743826a0fe429f852d11721da229fc8b900ba008400883d3079e14fc3a287ef1a1a1d0c2c247458e8a1624469c6050c1238fa45cc05d1b3e09323f7c06100ba0bb43f7865b1cca365471a47ef92b2046445c429b8e860fe42bc80050a820a6c4b6869905db01747648d951c890a6e06380b500c201741e28d0d0a0225bc764865b1cc905c6099800a80d31dcc8ea925e801f002c0998107080a101c1fc82950432003c03481710fde35120b8c0c3016a017401080111b3e075c1b78171079e0f4429687690c861b5c0538dda82e30dac6cf806100ba004400f85bf0ed2128c36c8dcb1b9e05c41148dc880d3003c0838405080e0fe414a821900ba04840348d9f0c120bb414d8dda85db1d1c17685e58c861ab2176cd9f0ed10a6e0e988d280d30fe4090840700c2017401080111c6a09346a28747129a38dc03483d10c8e08a4719406980ba101c6e3849307f235143a384dd0d5a21142c2400f820e101c26e83f9052a002c07f8219007623842968c9305da15e40078d4500d22114356406980ba09340308e3507f2008400883d10c86191c719822910c238da007c52d07f200840088d9f0c1217e400783d11afe1014203805d1d8634fc23e85411289003e2fc80d9011a01f420284b5080e13741fc80c500c20174029801f08ea485c36c825500d239ac7618e7d1a7e0e0c14d800f03524e8a034c07d00c20174029880106d601a472e8e8b1d0a39bc2f281a90706235a034c05d00a633644cd806885db14b41fc80210022007c1768d9f06de0dac3b488dd07a21b640b887f9080a101c030805d119d2376202840700c201743218649119f39ac74682291cad0bb6296840707f201740108011049a35143a382ed07a2190c46742ed89ba211420382ed1a89233e00883f900420f44046805d1a8a191c4a68e33051e38dc13588dd09c6233a649c021018e3642470c4070042031c0468d9107f214fc0108011079e137406180b511c2485c2df858903ae1d1c6a24c778f360e0c64948e1804200441e7853f0955235e00793a28cbb197406380b50e8e361428385ff10c1228628c8714912305f40ba8ef8852b002c09a8294870f39441b58d9a852b002c09b805d07120864083800b07f204cc72082951d5a0fec1ff8ec5070e3b323c4c6d523e50e1e68083870c150a5602e800b026639040308e67071208641fc80c3016a0084008829503ae0dbc1b18ea305de34bc1fc806100be1d9c29f853111fe1c143898314852b0fe4005821900ba04cc7208295018e030c090836f0bbe183214ac05d07121f2c14a42198016017410c8789026a04dc74c47898432041c02f805d1c16102c8104219801623e402e810707f2017c10c8e0b080e36546a04219801604d410c805d11f2041c1fc8d2107f6365474b421980ba002c09a83f911f2365474b82e700220fe4010800b026a357c32383d10f9a14b400f82190db2083a10cc06100ba002c09a8e5f11f201e402f876906d20c2c74782ef11fd078e0108011094208620efd18722ea1af489041258c0a17fc3b44107820e002c02f8063024a04d480d4125824a041c1fc806306d622440ef81e32286106c3c4914083c7077c4488125020e0fe43c4822f03c51e263e5878883bf0fe44488107024a0dac6ca88a11002077a469c0c3016a00440eb80a50c02128c4b548a186d6018c03088a1114743fc1179144914310746964891824a041c0058891026a018c02f8d35206d22461b5806307f2031c06280b5003e36544488d8f0c0614dc4508d670a061b5436c825512ea228c47088d3074a15448c748a380c625742a88da51e550e1e18e838691430fe43c4c0c7016a141c031805d064a182a29dc53b0826105c8d0453ba31a10748c84295818e02d43058506824b041c0928d7c83b317840ec42198a5a0f3a0efc8d700c6357411590b8824b041c09f800a820f018c02e800b00be3a4c7088107024a35520ecc5e71145069e0be81a6801f02040ef800e834f0354049412580c601740ec8eb700be384407f83f9043204946808eb4824b0174031805f1c220d8c75081a700c2398c1b58e83052a0bbc09280e50a764bcc3c4807d1c56061c6ea453b89c2264210cc05d00c6017c70880ff03b23adc0e9812580c2018c02e8e6300be384406180b5024a075c75c836b06c6181c0d48e831d423ad414a80e505de12dc45092f283b30174031805f026e3842083c00b00ba018c02f8e11020e04dc75b4121804200442da8d5a820f0174031853b1d6a041c005805f1c223a4c19283f9004200440918133024238f430086090bf23ae40ec876904321b6436b83d10d5a0f9a10cc4b700c2018c02e8e631a86086414a82a118ed08666d3806100c6017473180c500a6007c988935d043236326d3c0c500c6017400f80811b1b095473a4d4380c60174072836b1d0508660ef829b07f2) (q (ReplayFast.packedGroup 6 0x16a46004d858ea647ca6bfc6df0e4e1dca6bec3a7181535de0ff91ea972b168c2d785a91729359e07480a29a93352442a4b0785aa314c1aa873306360db418646e38ca619341e48b0688331bfc37186e10e5214342e484189acb209439f814a9abf01340554ba38aa615945f349fb8d9227ea54bc61d0dbe1b02531c2d506aa0cfa501ca030da21b3c5324a03952e1b4c5d149fb8d9a1b2c53149f993f6357c4fc85ab1405357e2d685b3170527ee2d785a90b6227ea6aec04d0149356e50585b3171135568f487409a931b842944d458b9209a26a1d2270c6535062af8b7a9a6b0dac90780789a5f1cc43424d2d8b9a1652692c7290b9a4caa257cd91098e12ba690c5c917b934362dd83c70a6934064c885c912e933fe014802b04b603346c84b0da70e2c324c0c6c91301246e2df887510fa207437f891a99f7141c07b819099d71b8442a4ce9873a0e3c3254c6598ca2262671c56916d9336e1de88c099b303dc2834caf8dbe2dda656c5cd12d132a636f8bd2992f15642b78b4e8a8b143c4ad44198a4215141fd85ea83c3078420c491581ca245263fcc7f1d3121064178840991704649394c87835a0de263dc2c5051d142628487408f331e6492f4c7790fa1d0263ac3bd0ca131ce1e4820b84161942632c877270931462c588752709312643a873a986b07c4157825a96e3158c2b2854f16c52c163958c50901b068c40647a181ae1e82559cd2519d1006e06f801a8c0b1b2430245498e461522280c4dd0a010a8e01e82a291071034441441f9aca107a4d0c6c9195d266e0768c648d131a2463a480781b2201a4c6c0f918f525b61558c8692d3143466d49658366325a2cec5130b3925662d08b048f63016c3d8494d8b6a32b21c3c4b3070d069e01d81a691c316fc4d048dd835e04aa31bc6c90c6d04360868cfa8faf16a462447a781da1f5a069c0d30f4d235e3a9816f00564b0c0658d91036e00223c8c0c300ba018c19280c70f22177c1c548d38e2e47d2247c1b9091d22e60dc845891231d4c675427d892a09f444880a7002e006412a80cd08bd224605c80bb04aa00b422f488f911e393c11790ba911f08a41158e8490cf135447548018aee18323f7c1d3131d1f360f4821e8f971a340ff86d118951eb615482248e8b07a411146eb859e0cfa374c0ed01511a0e26c88708cbb45dc8c486bd224518161d386368bff17fc61486cf175517fe36586c9174915262a9850d0a9117ee4488ca920b114fe2da85308a03101c29d449d8e6a187c33d41e183c21eb220cc1e11d92106476641e192d2078224bcb7518e62dc2247c11524f91226073888e890f07ac107446f8c4e00ba1f8c38d10090e1e1c0847708c10e1633583f086db07c4237429b81de33fa130c10d10cd086637480cd0dd5078e02780a283b7103c241803f01b212d41bf81db19f21ffc9868593102e0ea42b384e683b7103c241803f01b215542ad83a91566139a0ecc5550ab615845e5414f92d6075a090c0f119fd041e03b928b017600641f740358d9e18c2007c6cf23d5002e06380b500be0fe4083800f006a04842058407208a141c01a800f020e002c02f81210816053c0b8c13f1fc9053e1fc81210816017c2039045080240cc3e5805d0496182a090c05f00ba092c1fc8e1708060ff470a8e0f0f96338c090814f1c3214e40b88c3512f105c602f805d0aea385a0a7c05f00ba092c2fd403580be01740078219020e0fe40308261006a05c47028e011b2a053c70a836b1a923824400829a82e3017c02e824b07f2031c05a80210022101c20681710a02053c7f19047079e0f441b7852d1afd05c61fc8401080e05c406180b500be16fc0ec81d71fc5076602f8d95092e3f7a0b8c3f9018e02d428383f9081a101c02f805d049601840a78ff9208e20043a3894d1fda08a4807403584c2017c02e800f04960864083800b07f201840ec80350802101c206817103c6076c6808ff9208e1d1c4a6836c83b711d41fc805f00ba092c03080530ece1d946bb8385092e12247fa90351dce3f4c817865d00fa12ec0ed900a870b16ec23a83f900c2017c0a78ff9208e3bac7ea848f0f9a01f40d38101207e31dc7f641e382e20fe41c281e3093a053a1c2c3f9018e02d4283840700be01741258061029e3fe4251886106db08bc807417187f21034203805f018e02d40308021002214040a78ff9208e0f44323817085e316fc0ca429b8452380a0ecc05d001e017c1308d8f1c2a07644c84261801e041c00583f904c20a6c20085ff0c0a181c02f805d04961da43e5813f1fbd0a6e130805f00ba003c1258219020e0a6c09242ed8b22384a14dc3f90f96121a130c05f00ba003c10c810707f2053c1308e151a921d1c2f28107001e053c02f805d07f20484125896a852b0b34172426187f2041c007814f0242017c10c8407081a411c3a3800f020e103402f8407208e0fe402e824b043209844a6900e84c3003c02f8107080e01841178ff882e308ac7f6414f80be26342008407206100762dd8534801f002c09a8107001e0a54005821902660a6c0b888b907f201742c285b505da322c2fc801d07f63abc2a0814f12ca0fec06380b500ba0084008894508be3aa423e859104c238a40c380a4803b17e406380c300ba008400e8ec71d5615044b2814f128a117c75e859108fe38b4130818702d5) (ReplayFast.packedGroup 6 0x370c8e143a38ad21b541d18cdb090a106461089291c7e1c7c1678bc9183a15b465c4569890a300c2428c21090a24a45e484190e3e12141678b9f0ada261c41982e51d5e33ba242c5690746106449484850b122f042d4856e8b131b5466d85c71df232a46b8889910ee2f4c2b98691196115a620c89290ad212162428c108ad324a458684190ad215be5e085650e3e497c43a887310fa207492986ff17c614342e48cdd0a8e04cc2f64569925210641678ef90e3e2e1c22d85731b79106620c8c21083215a46eb877b186515a620c8c33182224a42e382cf1ba62f5428785671c3e2c1c4148afd249e2fda20cc6b708323af46124419874624a420c8dd70ef62f646eb877b1cae1b5466d85bf0b8e16846188d7f0ace227476d86ff155110664948ebd17b23af41d185c7059e39442d08baf08b6159c2a28d9d1c3e20cc6188843112e207c2e385a10ace1d0c2f683a103860b8c17288c1062e1d9c57f819524ce0d2c72443e789a20d4a1d1c41918220f9c20c8ebd059e3b9c494848516d62f1c34d85a30a1e15a43a08875103a1d0c1d18b9d0b12375a242cef917a90f9e20c8ebd12522f5c5bd8c13184616a41f385c71dc510662428841180624a45b4869b178216a42b7874110fa10645f14841890a1ade75e8c148ac717245f244e3898e0d4a242cebd059e3b9c494848509c6375c2b18bc916da168c28785898ad20b3c34d874110ea207429182e305ca0c5c1b787ab0b124a2c0b2816300da04c472081331c2d158e36a85bf059e16842e38ef916aa15bc4ae8ca10d363bdc3a0845510fa1bfc2f584dd094a191c17244e39252138c5e48b6d0ad22e7c1d187430dc21a6c63b44e3859e24a477c84e30ade2e1c22d869b1de1138e4948ef916a9121675e8485184a24a45be8bd907cf16846eb86d50b7e0b3c77389290ac60f9c27184550d6e0e8432387432456206c1b2882f0dd6053465b46b78b8e16846c384a50f5613740a685eb108232da271c5630a1e168436a85450d6e20cc26e881f05ca1d0c32383fb0826162494584a5246e3ada242cebd12522c3461282cf125212145c48b5708b63bdc5e5814d09c512167288b7d090a2eba65cc98710be226462d4ca1859e1b5465c81651dce2504650864b0c9a0edc8fb4ef98b8e16a438f8565130e20cc44c8cb724de05341a586ea9db735fc6ce889708aa207476d84a487cf158c2e385a9059e3b9c4a08cb9029a32dc4199387103e210c3a185eb0742104c26e864b07ce328277bc68717b215bc778c74110ee367a771cee317593b1e3d582e09c3f143c40e93870a4232dc1d0814d1c3d138e2e3845b09c615447634319863249b2775c82f0b2d3b9e10682e49dc70e8c271856324c61d0a770c833103e1d0a76ec5130b8a493a76dc3a10e852f2e5e58db10f56005c01683cf0c9d3b664aa864a85f30be419e4ed78786193a76ac1e90d0139f63b1837a9cdf162ca2d4e6b8746490a6eac14d1ba911ce23987f707552e0e30f864e908f1c8c4234b0d972a2e0a410c2a706f11ade2e38b0d12b51216287845b0ac60e8c2718521090a1adc4104e1f97961eac6d88651002e1d9c6d0c18f032603a40534cef8a1e4782671c017005a0f3a5c1cb830b5616845c04b83970616945de4cb997961eac3264c618c3e318265bc50f196d328631186211cf9325e5ea86cd14e92f2e38886231b612dc605e8e1e8aaf021404580b3018232e22a8c55116e2325c2ab455d9cd60cf22a8c55d19c615422aecbb3179615745a84c9387de19fa4a0c087004a36c22a8cb6f0aa22fb249dd0ed1b423a622abcbbb0aae2d5a49bca6306aa058c499c12b061524a675e8c9307960efc1dc83c50b7a0b3c67782e5040a39bc73e81c3001624a449d8937128224cc2d5845b194224ba670c71719c13b1e2d085eb10821662649cc931d7b0b3c18e82e29d53017403180b5018e3aa2757c14d0f55324e64985bd0a6a33bc38985150a2e0b9417191f7040a083405a80c5014e095466681949d5314142264ea18362063a743c2a72559324e36a85bd0a6e14d42c38cef0e1e145428b8b1d0c96110c2528c9323ed3a1619f8341011239aa741c55b150939f6735802f1ceb05946d84e738ac215d45ad4e6f99de06540c78ca502ca02d40174e6b85b60b7401741fb8c4607ea257c4af0959398e15382549cc31c8c3928ad29b9b373436586cd14cd32262718b7898b7187436f8c5b1911396e60886cd1519395e61986cd1545394672886cb0d9a29a2728caa10da62eb2727c6cd147d39263b1804d014e3164721c1d106f138fe3668a929c7b142c2974e298d0219f4711c4d707dd387e06481bf24a137be36a8cda9baf1b546c2459b829a166a696c5131a5937560e1818e9ba716a42d08bbe9ba317249384dcd97561b4c54f4dc9838a09a23c2c8330f0a493a6e3c38f08b9370e3c288329b8330a43688a9e9b7f16b42d08a1a9b7b261c6cf4d218b8e34826ddc7350c4e1c526dbc5cd0b8e2fb26dacdb5180a169c5134db58b4216b450f4db380da052a6d8c343067e0ac412a4daf8dca497a6d6c3a10a6936ae8f4873a99eb1c5c67a4da784a20a326d2cda5140216ac5134da58b6616b45d04d9f8b8e20cc44c8959161f49bc0a68b0e98e31b246388c6a9b3b2a5c9588d7e9b371b442c54d9598d61ace35988549b1f14345f24d8d8b46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x98c8594fa587ee19fa7d1c04b251502be95c80af04c60992403c03f100d3e5e16782e29f2b06dc93e4f91871e00ba7c7c45d0c420e3c3284f8d82e23dc46fb8f8b82723d120b8cf8902e2385a7c4c133026a39027c2c2b104b53e0e016802924fa4ad40658f7d9b22002243cc31110f20c3254bc6cd152d05860b0818f035e045a464c71711913dee1a2934e87ff0ffc75b4d8f9942363c5e14f799eca0b8a7bbc7351e6e1c52789c38d1ec934667898e4d1a32428a739c5731ce53dbe18881110e2934fe8d38d3f236d3dae202841d1d253da6660864c9ecb0b44169802e9e9b0ee479e4f3785ae3d323dec04f0f793c4e79b8f129eab46f48c5877123753d3616c802e9d4b44ec752822f21e93d2e70d85411d753a2e74590df047639a2745c23104663a2a2f5c71f0bd501a638f80689e871be42904f3d92c20b94168802e9e6f08d41148e5e9e6b3a7489a822f21e13cae2de91c50a613c56104828e9153028445448418ace2102789d0d91a323a0277bc18b0ed13bae3998eea93a31c7c4e84ef1822a1c52775c2d90619370e6b890d904663a026bbc5bf0c29307e10b8c1e9a4b16946924d71846208ec72f45ef8e2e154c2f74c6598ca35c2418c357106130be2dc896a96e315b461740ad815a0e8c2dc854d0efa074c3088b710c2e13cc2ef4d419a822fe267ec71f18e1334e38f8a8a987b13542284b538ada2d4a617c56117612d7e2ba856d16a92d4e2b08bb6952330bc548456b96a615ac2aa8b5e96a72edc2af8b52985f15ac2aa8b6095232eec2af8b56930f28b4521472f8e5e144c22d85a50b9a36746e18594928316e461e46c5847a11543624833871a0fca056c0ad074616e43a982cf12820b8c17287ab02c6074c75e877d15321da449b81951522013410781eb067a0d2c36d84a30a6e3bac6bb8577069616e40ca804d041e007c0fe86db0ff23bac04d85c30bbe204426a867f13a21ddc44b884f10662a843e58c2e906733f45be868b8d1630c2178d109229a08bc76640ad926e0bc41d1877d015a16e43a987690db61c7c7788c110b46143c4c388330efa074c2dc818f032a05346698eea9de31c7c5668bbf238e21cc9298bb71b3b173477842f1859e0bc256cc50f1b390bc649b83a30b721d4c3be876903a602b436d8ad91dee2a3451f850f0b461c943a9925f161e0bc42e18eea95b329d449b8acf0e4a2b62785c12320413c0e39a867c9e032f042d28b869dfb170c286924c9def1c7c56c4ef18a264932775c5b90ed2127c4c74ec78efa3b1a275d2d909d53b8e8a59107045e3b2a6bfc77d0b7235fa763c6db0ed102b60568ec696e3058c5b84ec7982a3b1c5fd4edb9dd614f2763c5cd0746074c2dc893717b22dac57f4cdb82461dce3948cdb0ee52dae2d1850d19622daa4e8c7290e562b72056c9d102c602b2757c31d06ed02b605683a29ceb326c40a4e498b9a2fda3bcd2590b2d02b60e98779063a0ddc1bd835710de0b1c05687ee9b3b14345f14d059a0a168c2d28b889a0b2f0c2d78b9a9943143c2898bba959313ec27980ce913315845f34637997e47821d1c63711320e8c60b4899859e2262537c61d0d85226631b83a3113216846034899913216f4537863707460b942b9871f1a42497c439887d23a61bfc3bb85ed0696070c521926903292a46947836d1485226649b85d5074618dc5378ac91d7a2a442c18ca11a4241246829267113221dc4694d0586960bbc521836d220d2b265d1855917692a465648ef915bd29be31b8ebd07460b3c17287ab1812053449b878595ee1e145f84637859e18da237c62508dd18de31b8d050e3e29bc2de8d9d15221b4417281fd180224dc576869723d64e1437d887510e6213c92988d5074214dc2a68be90b9a49326ddcdbb005d367668286c90c361ade38f82e503fa1ada537c6371842341438f86371b3a2a2c2b68a6e9b3b36746824e3d8b46143c70fc5cd161d374e1d08e3c9b7b0ed429a4d5580a20f44016820e9a0b3af431b8c2499b74dc42a34b0f90ea21cc9c391d3161e165a571ccb127252b6636481ff1b792a2e30d86c91a091e6638f879891b73554319482f91b621ca31bc3a305c60b940fe8637062e20bc54c85c70e3e1eac0a685890b4207f45458ad90d2e234c8f588750df6336a545c71f03fa2a2a417c5730e3e20bc36885730e3e497c43992531ba62b8c5f086970b9247ac37d924e9ba71c7c2b98dbc9517186c35b482f95161b246de46b78d2e47aa2c4c5590b1118de17282e3062e1adc3d5814d1d7a2fec3c28afe8b3318dc22d884d105e16626cec71f0d921a5c5a28d9c9aef170c34b8d969a0b1a5c6bb4937859e3414629831706da24da6e0d2d909cd36f634b8d9d8e7647a467e4ceb909e2d1467e4b6b8e5e048c5b5460599d618125b5cb6b0b2d35fe36d8cb49a0b00a473a4cdba70e165a65ccc030b462f22658c14d031d328662e812d00520b746d84c9f8b42156c64f91c29533370436686c9153131de2e385c917c5308e30d86c2979716a42d08bc090971cfc4254b7b8af630f2333c2170ccd2dae6e18546969f32fc3604b078d16312a501c39307a127ee4fd8a028f0b144c2e2878527252746167831d1d8d24a615b8cce908315c42ad8b4e905315ac2aa8b5a8bd7475c92f45898e4627422b7c34b148515a668285ea890b0d2c11e8a428833) (q (ReplayFast.packedGroup 6 0x17641848fa8820717dc0a28fac8007035409285e10b6a01cc0c0819903961f049978c9b25aa040c1a581f1000604262fb81bd0811000e62a8df90bb213046f983830b22119c0ad815d08c2000c084848103f202420f8c10301aa04942f085b500e6070c0c0819903961f0499792d507f209240468fd10efa00cc2058093012207c430885790bb204e41a7830503760dcc09580fd02b50d3e36981991e8e0c247a041f189961e3a081c0d5024a17842da8073030206640e587c125aa0fe41a7810303e217dc204840b1f1510266fb83db82763772081c3db0206056c2ec83730bee18f46fb84091bf518f6205840d1f810f6e6ee840d1e910d3e02d80d5024a17842da8073030206640e587c125aa1efc1fc83f1011a3f4403e81bd03e217647a88373141a05741ed834f0ed90dce1b9840d1bf217962c88df286e73f142c88fb6837b16d42fb81bd0a62145c09541f180b6035409285e10332072c3e0932f0f7e01cc12481c300fa1df42da86110af217640f88df91f6a00cc25d809106e61db20f8c05b01aa06640e587bf049201f4260876d052217946f682a1054a0a746f28dfd1bce07c433682208bcb03540cc81cb0f824cbc019809106e7097418343098b22120450f815d068a33d2183c29103860c1c2f28378860f070c437837283030fe41f8824901aa01f40e1877d0bc2377c7ac8055081610347ae8f610bee3d7c0cf84c103961efc3b690d5060a3d5c6738376824b0494553818107f20fc403989db02e605dc86f817d0efa16d46b78f59081a3d8418281391e610c1602f81bb0f9204ac17d8307060a0c241ad8023002a00ac7b78ac90c7a0f427d0c19f03363d1a6b7c17302fa198e0db810d07f20fc409c8f3f081a3d24961816b196a005401584991add0496553818107f20fc40e1807302e605dc86f817d0efa37c46ef810d1bba22e42bc85f71bf21504092849907f22e445fd808f0d362a0c3318dfa917316d445c4f9f871a0fba236c1f708d93d4e39c86ac9e9f0d7c05c850293b7070c3be89db06ed22e630888b90a61276e039817302ee437c0c083f9154e1df42da8f4f13b621846988499019a032c961816b00520054015811307a20cf436b825493b71df44ed4f519bda3e7c2068fa09e9f05dc0be806d1bbd17962f2886099cf0a5c150829d1ea63d3c7a880f919ce218286fc8d7048934c63b4849901f2140a1f1c42307e1060e1c184bb07c506060be80730efa16d4124876921be14fc2bb854d1a621b1c0c0818319e943d605b80cb0a05437e0e1807302fa05dc0b9877d0b6a14ac30888b91bbe05147ae4d3182fa05dc0b9807303861df42da8b7d0af249ac30885311e7222e486a4aa783861df42da86170aee15e45538b7d00e6070c3be85b50c2e184c43385770af2437c0bb817d1eb604346988df11bea10142f28dfaa1bf05f4124896a9a6304e469884071e7d42ee00a90ba9eb73d647ad84071bbd436e1658330954f01cc0be81c30efa16d430b82490a9a06040c18aa719e90f7e1ef8a42a1af094c6f34f39837a4d42694cf391a51435679881391bbd43460e18d4680e7070c3be85b5009601cc07986170aee4a2a85dc02b07a101ce0e1877d0b6a01ca21fd0e705de4542039c04b250601cc21f8616910303cc44050b98dae192a157c1f1055e087a859c7cd009202e490750b1835e063a853d351025a02dc00a8072899f133c1ca810a9057100c41542b7856e0892852c56d0b62338284fc4b309d1426e2d68268a1073594294506b966a0d3457450658d76226a831c31724d941861a3858aa0bb1c5c1a385b318a11fa63f485969f9b154c7e68ac0a0b3198432c916e8f271cac3c99266a0af093c1d15053835a05a2828c1f5044533e62608cf8a09f12ec1c183e0a09b04040cc815a86d30da43b4504186fe0ff428f83a89e7304fc09c8f389fdf04e47f749198dae24627b9c7471fd134e602f8d3920823dcc09c8f46a08304d409f8fe6a0771ca43c99366a06f405c2a091509a7b408c69e8e9aa063456c3309150a05b054c9c9502b85960bca245c06300ba11342458ea8a03b10048ca500f801617244974daf8b5215946d7500d826a402e0998e449d27397c3308e92a00b017c02e8f49046637723cac7950e753f3643a881d1ac5344e39a8d129f070efc4604d77814235da611c6c918451fbe3be87ee98e71b646394c6b8d9231aa58ec6d516390a8e06b82a2931b10b44c644a98dae3f32253c7531f050eb62548767094d0106020840906fe18bc28f83ac9b371c646cd5003858a0b0c0674ffb8aee1842735c5af1cd53fe616982e299070ab46414ff783aa0de27facc330d962eba7f6cf991d3204d48104fe3851e0a34161825a9fc3171c9334c7b813231ea7ebc085011612b21ffc41f1d5a0ffc7664fd581ce029a7e9c6210772192a498c5610aea24c27e8c1d311293f3e39a86809e9b0f2c7a64fcd8c46080c32647738a1a1dca602c1ad24f9158e6db856318093f2e871822b1d1d3f0e384864a9f7b00bc0b28e849dc3432c766822b22113a0e1068f788a8b3b842a24c63859a318a6a5ce831529351e6a38e391a9637aa057c2bf015e091a7ddc3b90a2a14d27d9c08701120d0a7d5d14f22c61dc48b34f9181163e4278ec1bf067d3c660b281929e0b3c1488a8f1d04ce42f2782cf0504be09ac78c4f059e0a) (ReplayFast.packedGroup 6 0x423471c813d1fb9372e09e8143028a3cca6c0cd811d21370e782815d137d094e23b825287ab01441ea4dbf88ee427a274d2d909d136ae6d590c721e208ac74e4dab9b5608cc1168e4c9b57428c11c8e5e9adf41f47f981391cbd35361a181b70679040e0818d4d1b9e08c46e54d4d846608ec78641039e3e040c6ed4d279b863cd2559cab31a4e3912691c881046d33a611682331cb1339e83982331c6531ae11c822d1c690a9669182a51bf608bc7c34a0d822605a2152cc6b0462379211bc2a5046e283467382a5046e28347254237854a08dc11c822d1cb9339e1188e46994b101c1fd8eb08bdf1c8c2f74c838a1a154c2914a638daa298a5a7c2410bf7022c0428089010e023c78b8ef308b6054c490415d8bf60572531c5bb078a3f5a4ccc5b50aee2cba473c5770a7d02fe4928999062e1f740598013241e02fc163808911ce39c411d9110933332ac4cc869714c5165622d86cb169e1652635c23304763dfa62ac6d923e52c7638387110cf52b262bb9276954f04d47c9453b8d0e103429d4a63935a1a1c49c8924941b08cc11d82392141276e2898596934b1b542ab83bd1fad249606d87dd8112021c3ee48e791ce269412089248dc71b54371491f8e0e0b82467c6d50c951ed62dd83c50f6a2c7245cc6cb0b66162a455cfe51ee63f7243fcdab18d5082e36b83cb0415202e14687f981d602923f8c62304062c723e2cdbf1446169c60047c3869216b42c547c1874e31aa3dfc06506f51ec614c85cb05811e7624680ed098e140a357c1d30c21199e3fe87f68cc7126c46540438086410231ec2410665179639686668b3333a422f454b856a4a3c0f9c21f03e60b82261c1ff1b150e6e1cd8d9083770c3418881bb1ede04aa240cc0b1891108638a868503ea1082233c2010db5115e00b87f088430ad4181821e88130b4417043f18dae08246c443738dae19321a7c0ef03ad0c7e209913e861316ec1e2852e860f13646414305869a1c9434882ff10fe4e12180c1b91e390bfe10b902a85db3bdc25186d719490a9646782a5045e08ac85f42a5a15a08d487042a18b7205aa129c38108c6202c1d5423f808e3f520fcc04d1871072e1a682cb065d056e26c922082b3072c0ac815a83e31b5432941cb82fa056a0e3c2b304b506f626483f4833b06748639135045243c20cec19d046e08b486c419da16e08c485141818b7614da0aecedf1eba05dc7b8415b9dfe05d477a415982f64152092c1250d221a5c613412598561a34618411d8d3230aa081c22f1e2103566a6814502724082049c093028a04e4808409381263822039c073028a3fba049c13b1d1101ce729813b1c0500f601383d0801b16942cc400380e6070c3be85b50006050400686170c2206f47c6400d8006035403981250076146c2f08133001a01f401e85f710ce024c0868f39276603f4081819903961f0c3b7811a820738ac7128e2d00b612d417d82ff1c4e38840ce82a1123d024e06a877d0bc238541258e11096a024c709847d09d6069a049c491021100f62bb800301aa01cc092808d1fa200ec2f08133001a070c03e877d0b6a184c1f8803d1c32092c7088d47033e016c26081cb0f821efc96a932f0eda02440498dff0206381c0828e0d054a0a5c70e8d29099a34c2082c1b706764b0a081c29d04c638341b08d288127386482685d905d900f62bb877d038616d430983f10a56000c06a8073024a00ec2f0800d00fa176401e819903961f043df92d5265e41340e380930122041408e805b0eda040c74a85911d35047675c85911d65041622b8ec109823aca081c25d063e1e74148823f020639ec2c88e768207094c01481f7060204b201ec0d500e60434001800d007604942f0851b1c5e38940cf81cb0f861dbc08d80fd062e04b2006c13f0007070c03981250efa16d400186170aee15e4081806d0b6a01cc09281c300061df430b85770af2040c30985e1007a00346ee403d9bea219c6f884051bf612d402d80d500fa043479c93b31eb6298c0148015005603f40cc81cb0f821efc96a932f0eda056408e8097012211d401e810507a10476148825d047e435a006c5b500e604940e180030efa185c2bb85790206184c2f080d50336072c3e0932f023a37d44338df1080a37ec86887f90492190c32388611bc600346f441038efa070c309861710ce15342e1808d1fa203542f089ef13ee040c6fa8df1096a056c6ee819b03961f142e784ec82b7219c6f884b501aa04346ef819903961f142e784e708ea11f46f9810989a23342081c8ab01aa01f42f081390206072c3df87230f3201a456082a510e61db492984c30a95040e0ce879880071df40398125011a3f440e18003020616d408486110aee27d2084c1390bee06f40a28f448207070c08485b50c2237e42bb83f113de37c42a08ddd021a377c2ec85e513e1000e26e81c301aa01cc0468fd1024a1df41d085b50bc2000c08688b90a9a15e42fb81031f42072c0ad87c31bba37e49868541142a1c7c92f85d910f637cc35787b10d1e10820adc103081a00cc02d810d07f2092406a807d03961f043df932f0122097409c8f470982198c3b683071e91040e08683f907e237c409c8f3e80070fe41f881c301aa01cc0468fd1024a1df42da85e1030206640e587c125aa4cbc0018df10066024c04886d3020618447d7854d0af2))) (q (ReplayFast.packedGroup 6 0x1abe3be86ae9be312d46f84dbd84ea3a1a6cec27924d136562dd8dbc815f4b4c0574b7b8b762dea67cc4d3259132de29c8cf8836b06d49534787a4fe235c3b08791010e00ac7be896d032a0aac3c3466381da198a5b5c55516d52d9616c8f6e96bf1b246ca4b598e523672548c1371f11211e5af8a908d6b168c65b441b871a0e5c29a441596b217245b2440b81d2232a159c2b314590ff620a86b50816100c1fe8eaa882b211c20d8415081e3ad220dd18d08363a9a423c847231d38f62db86d509ee38be1de84a48ea31dec3a84441888e11044704d85856a0892240c5ab074e159424045098ae61424938472d87461b646c242ff8e5a0bfa6d1c1231c5d1b963728da29b5f143439185650b52497c6d7887510e620749298c830266151a71ac09901f51fae22987eb08a125f635088f4836706cc4be4e2f869a0b2c81d4e2d8596337a194c77d0b720ca458a482f905e1cea715c5a702a63b6a658c5b924ad165e2878cb10b2d35f62d78d7c95c31c6c5704e27824615547a2479582321e52628c71718a11abe2dc86ae9c431b6465a4c85899a321270fc5af1f99211e423919e976730c436f8c329207133428348418c3a240a414c84110522d442af8bb29c2b0aac16380b71899384e32186a88ea30c7417087070e991b062bc87508c6f116c31b86c09c1b15cc5604a6f8dbe29ba6fecdfd0cf9153e2a78e0c8d0706542dc86828cdb1dec75742b78cda0ada703c3bd03e129561a4834714a937e60318f129bd722948174dcf87320fba6ddc029005a338c37183d2815303a40544d8d9b220eb268fc77d196931b625e8c6c8fdb01340c9407180e21fb419e4c63859a318c6dd4c37956208242bf4c2784123cf25a2c2d302591a561648b448d1f0824345c7671e9a30dc1724497892e1a2c34a868f184d1a2e3458c2a9a1f15945524ceb99d6343c71b822b20f5343e11a82291c6933ae83a8e33045e41ca674c33b091d339e0148015041d327e024928a99030d1c670439d873a117211cc239221e433c1158ed2847333a47368239215d31ae6408c6b19ce327c2f38d1e993f42ac1198e5498d731ac11c822d1cd2179c7324c81990241e486685e7219132066408c9f045641fc2f3910a993f39142f38ed09903343c8824bff9982193a5efc61f0d3e3b5a5e2c207167d2b862d8811915c12ef60ec8b290ada15cc5d94bbb8116134464042678b8a327a12fc2671e3e3c2412f8f1a97471d8c1ba4b2983b22ca45f64b9589ee482a594c1d90ace2eea58fcbdf0b922ffa587cc7718050d3e2e38c1c835b06b41a74a879fda2a1c79d81431c152a1e09e81371bd525f691785dc91ab09041ee911a90db3b2c76787711d45211e35a84131d6d1ae636c85028ce3056c93c463589aa21c206ac0d51b9d17ae1698b668b3b0eec0c0457f8dae1942034c5eb00d209741d142eb8a26387a034c6710e0a1c1c2f5857f0b7a384c17285311af607f42a683a1158221d44278069150e2d9c5fe8635180101a62de87050a621534560887324a6474c43a93871af61c1c17280511f661c5c4c8871d0a26173493380690a8e2c3c1a582eb0b4a1bac19e886d029a05940f5859d1c0e1ae45ce46718e0a1c1c2bf85bd0e620b942988d7b03fa15341d08ac110ea213c3388a7b16ce2f9c5f486358d2e186c31a46718a9a2b0443a884f0742161c1df8be70d2e23522f5c57f1c261cc43828e27163e0b2c1a686710b7a1c7438285311af61534212843d158217ac43986dd0fb649d433f46718b7a38522bfcbeb19d61cd4383857f178a2ff45d185cd15821e64716906a8aff15fc1f88beb1c261c1c3388ac1177a14344238a870b9a168c5828b0f1499211e7098671158221d45de87e30afe2fac4c887030e0e1c0477388470eb2167c2d18b9512fa1b5446791f31b1a0edc32691f71ef2081478c83651bf1211e56087170e063f341d0864b0d8e211c1d183451c422ca2338cbeb1c26154c5de457f8d0e4e1443992530e0e19c45f58ceb1c261cc438e8e2b0baa38b434f85510afe300c28985cd0f32151c17791069c5b2f1471e8bfc9c572fac713ce13197a2cda675c71d19d621d434b873c99d7384c5de87071c4e2fa43648cea9c4f472c5608e131c4e17346014ceb8d2e33aa713c50d10e6494c38e924c997b0d3416581230ac232f2197c24105960d341a2832e977b2ecc5de85610e3a2b0443992531b3936362d18b29039609046c64e2190e6494c38e8d9c9c3b154c7064e158b0e14c2709c73515dd383628683a70b5e14826d3c2011b4d382610382e49c0f00bc8e283b51af537fe36c83a291531b644544dfd8e221c0c18641ab896e06ac3b64c8585723212249c4931b8d099e6fe911704ce42fa6fec26b04c642d2428c76503291a260718850892f125c3448b7c9bf3021404f8fbc9bef140c6fb85070db225aa0fac1f50441012e025920e9be7111c6f947d9896a0fec3ec4385871a0e126fbc5030b6e141a648c19f192137d607c8df49bcf067c6f34df5855a4b1a6f9c0f300ed37c61fd88269bdb07dc12d410b89ae042a6f4c21f005204b20e0c0f50381118e259838108c5379e25b9202853b020414e93109bcb02dc05d85d69bc70394276439b89a20e6a1c2c4270709377e04c81948d6b1ad4756840723251ad61fd84011d8905660ac86b49bbb08ec11a90ca9b9f) (q (ReplayFast.packedGroup 6 0xb92031c5f10122018c01080c3016a031421e80d703ae03fe17287131af5035e06180c7107503162f8806301270b94389853080c717c406b80c3018e008429a85d701221e4403186450ed20dbc04940638e1e1c140318061018a1a9a06bc0910be2018c03083bf087a14c435387050e1e03160628684812322942f880210f22030c05a806100be0174008801f089e122c11b82a51162083c12e85250ba62acc0eb836f02e61fd4081803b01ae02443cf876f023603fc70d822f1ffd22c661d83bf1d5122962f880210d0e031c061806100ba122c2eb8d011d15031606380c50ddd122e227879100c60174008801f06d62184245844d077e33ac4c880c70186018402e85dd18d5113e06380b500c60174227845107761412115c06100be0174452822b1add229683b90c50bce430a30ace391d36179c74b448b818e031405a8443086e266c24582c70c2a14122f8c5f10042031c0618bbd0b0617746808ec906d64602413c0211a0117c601085830be10d961b287688be3008402f805d177a3e3229cc6d51c5d14464a282e48043418c010443f9a261a9a174c7f51fa1008647f877d0f2200842e182e90a9a15dc2fc85f10ed226a48e38875103a031405a8799160a0d2c1bc82c704ee1b64521890d1222244c70e891885d325d421f805f00ba048c288856113510086174843f0efa018c02f805d00421abc45289790246230c4a185b50c220dac41388b11c3214e470848b182863b5c6ab84392009209e02f805d104e385a452c05f00ba25d42b081230a23385c413836b1f19008621f89a912ea15348e38875103a15dc3be8791018e02d401080110246144445a8443087a1fbc4588769114a1b6445fc0a31b19229606380b500be008400888a49163031c05a805f004200442db88a588be22c405288a4916b018c030805f00ba3ffc759822f202a0dac7f485d3200914462bb877d0d0e1a4434b895d133e265477a8def117e074c637898e887f031405a806100be017469188b5087e25e40918ff31c1608bc115823320123fac81282c704fe110c21e8ed11dca407c80c8483129d10fe2bb854d07f2018402f805d238e10fc28881231fe608cc70548b58bf223e2288c54d238e21d440e857707f2031405a806100be017421f81231fe6382c812822f0456110c21e90091fd61fbc80f9019058e09fc7688ee5090622c221fc87d0f6e21d440e85e100c6017c4a98d63116a3424288901b05de10fa684c11f2046067c0a348b580be017408c8d4703a622d2288c5e10a223e6a21fcd1b087e0d9c6844d6380c6018402f805d1fe6439c72f90ef023e04d4288c4c10a21348e02f805d150d33ae140820e98df1e442dc8769016a01840088fd10f4e029c3fa8d2292c715546b149458e2614fa461c8c3120a258c2aa805f024604647a249438d5e230c02f880112c6046471348b19286251477a88b09077175c049cd011a7101ce6758093028a04ec03982291c09209e030805f18de40422e9c05f00ba04cc09f8e1a8a4b017c02e8e8d026a405208dc5830a36046a288c5430ba620ec986882707c214442924f118e2614d20c6c0a703193c362ac86e489031b3c24045978b46165a58ecb1d24be21f437f88f3114e15049384f0991a235ea6c0c05f00ba360221fc06300c2017c21f4ee38e621d3221fc43f205136662868d98900316d4400460d8b6a1832764c06100ba3b8a75dc5a720c1353e11a8e66963b1c8c39288f292530d141a389c28a031404764901d23411a0638887070e1a1c4c340892916392226028888893630d141a389b085630ac461a4ca5819a0d7a280c501194a3aea4e2ca370692271261dc6d5078a16ec6a74115822a36823a4c6a3077e15ec3a487630eca30ea77bc5bd0a6d2c2e38187050af62c2a77ac5b10232320a779c47d01a53ba681281391d3914662da85189dcf15448c1411d823a3b7e34b869b16e5047608e8b7c8ccf120c01f83fb06fe1f6433383aa8fab179c3ea4edb8252183a587c5cd161d3b6683190b2979f1c6438d8bce812b12cc23e84e725b2025276bc5770b6a14da6f5d1c50a6922964528deb1dd2120c81f4ed18db22e5260bc697182d3b0658e82e289db12e427646718ce2002275cc4a111953ade0e289e89a43348460b4eb39e963b42553caa71d1d16ae2d589ff0b5a2e7a648c717271d2836269845e917737c445d88868f7301fc3dc47d58966038c64887d4867306dc19c8a0c907b03e441e84cd1bed3abe05b80cb0a0d1a9624b86a523053aae8c4905921e1356e6ad85b10b5e2802523c349148d245625c89149d0f44a47968263229139ee7ca818c9cef05441734e6d81f2141a5d3ce730ab62dba54dce7316c615c45f644d18372134493f802b1b2112ae38387110cf9078e25581e3094929a65348ba70da62a6a534c6d10d9e29a23bbc7290eed39a66e7868486631f8c9c383310dfa477a4e4c9c90d9e273a01ec0130079399634f8d889cbb18742f242218442329c15482868fd31fa486d45ab8b5616cc5124e599eea40347f44e558e220b6476c4e4d850e329c11b4e4b8ca2109c3264ded9f2642140999016986b1c1c38687131bd907de38887070e1a1c4c0fb8c35038e19f2723c34d26cd35f63678d7c990b03dc64248418e4e2102652c405194902b631580ac928315dc4a04c8f845e323a231c47708c5) (ReplayFast.packedGroup 6 0x2bac2b28aca86730ce41714d7d9e120b8c6b4c3c107621b926b1c6e505c5355e05c81d696a30b4417249ed9daa10fa34dc69b13d92b5e391872515ad220e5a882888d37418c39c86870d36220c1f889789a2338a461bc3ef16d3033410f4b4d840a113a441cd57186e1a1c34d90630e7225e444180bf1ac215346888b79169a2d843978b689ac316f47dd80930a62145c2454d578d0e30dc34d90630e7225e44418d57169a16cc4fa4d578d3629746ab87251a26338434d8d5d8ac22d8252eca5d069227d26abc69b1a21354636c88369a7b34e44ff85a5143934e62d985a71731348e56285b313a9312e09486129107187c625453b8a76220c75384111d6910367b58e97081a45a261bc6871dbe0fc461b869b16a930de831869b15763b7c61b82050e4a187c343856d14ba2de4689925f10ea20749c38d23169a16bc670834516120b3c6d8814d19de2da2691c8cf07421d0c5b44c378d363b7c3438d890daa2e0c1d08c369a3b28fc1a28ab49a3728fc1a489d49a272de43668a5c9a23418c55d4d0999621ef47e84d018b6216bc4ff498781920d644c34ceb8a660004672c5b50b0d332e1db88ce97a71a445e94cbb8d222dda642c7d91fed31be026819498d7187c6858c69871a38a2631c691185a1b2c5d44b1d8daa2c72625c3c5119d312636b896a8a431d0c2908c3b8b5e2e6261bcb5516c2387c5a64c278dae3c52611c691153930163438bfe97771a445e985a9183921be154886e96ef30b43668a9c8a0b02e4066850493db1a6c3488b768c9f27b43274bb5843a1bba5d3c0af0011240e62f890296bb04447c64b5b899e0eb25a8cd5d05150f5e1e283d706112c7605f86870ca60edc2f84ae18ac215b45da4ab18b5e338254dc02d0032083a188c2fb0621049e39a830d061e08740938cba93e7239c2ea49ed9db211324d4c10d0dd50bee16682fb05c5267e1a28b40875316841d4499b8b9236ba4cac5730ac22faa4c8c50d15c1263e39a82ab055a37f218ac2d5067e043418a49898b7625fe1dd891286bb0d740674979823a25e24aececd1dc23774238914c8437086c4ae89ec92f34e1443a884f16e62de46c581fd12eb2cfc49f496f8ede15723cac56d0f290cc61a3834d1fc2171c0a98331112d25b60d8929103ad257610d85ad16a125561a48d9a92a70d146cd4415882a171c2e68b5a929f02842df8190927f24fc5be465f8b8e197a3c9c1230b9a1e4a4a2c1530b4e332a4a1c77d26d124fe55d8b09197a2d82194c1d311ee0ca435741578b7e055a2acc051089d0ea62ac83a8925f21342e88c22925b1c4c61f49198ece0a3a489c5350122145c28a8911840e0804017490d8d020b8a484c1af26a12416482890908fa11dc7904909a2ba120c79149059e4a45cc23f915e80c301840c948ff96ea15845ae48fb8d5a04748c148f98e1e1c4c73448f3836e3a82461c16b19ce2cfa346c68d189500060008dea9177000472a48b580023212194c001065122c60008c268d1f000434748ad800230da453c001177522960008dba88df0004237468b80021a2a443c00118c520ee00092e6906300046fa482780023dda408c00115610f7e00083de8abb00042ae47d98002400a183c001060d1e460008f908f170004741476f800220c237cc0011e551b960008f648dc700047a646b980023cf2359c0011e6d18560008e848be3000437145dd800225522edc00112fd174e0008c688b3700044b64525800223ea28dc0011021122e00091f6819f000406744818002476a017c001005d113e00091c4887f00048e643a98b8a1b92115ce210159086e2d885a913e5085636c8c42806b16bc1d384810dee1be43598034839335f46244157814235dc0c984550b35055636c80a10519047e0aa81570f15046e05580d7809a2cfa063cba715350186602819480bb1b54905400b8a8222ea002c21b1e050006000831d00160174002892e80bb00046b08005000223cc4be896f00c201746a8811f00bf23b472f400580be01745438005000215e42bd80d6800b031c08d899100021724002411f80c2017c6b4411b800215f469140c7818e046c005892d0a1a348c47c892d00021dec3c881d30c0222b43b48f970d8e24241a38ae08237000406bc005201e2642063c001063a153469140c58ef6030e3a680b58e0e0b8a033cc590329018e35c82c680a71b540b640218efa4c92000c00b000224fa00fc6ad046d0006000801f20c600844c880c70186018402f805d120a048c4c485d70b8a38648118ffd045e404c1b58d38803f00044bc40118d963392000c0010b3e00844c888270ae6383443e86ff0bda070c06380c30bb634e2000c021132217c4031844f016a030c78481d7023603142a680d7087e017c68d8001120a229c58e8d1c800302d401080c30be2018c2278f0903ae360406b811b1a360dfc4c880c50886344425a805f00c201746b7851b07f2014c10b82150fb21ffc986932f0b26004423a83a90002019c7058e39023e0722008c991018e030c05a8011014a007c2ee805d0456185200fc991018e030c008801f041e097444385dd1dfe179c793444f80c6046c02f805d087a2a1a08dc06301ae1e44030805d0022007c6938dab041e0a0443288f881af008403185f1077e031c06180b500be017478481d70bba340469e40c580be017406a40919e22)))) (q (q (ReplayFast.packedGroup 6 0x343e784894b07721b12686d025026a3e7266acc9f05cd210610b8840986b4a3c1578a428f2323843c888a8931f30d41444979823228c2458d35118ba42c2452d04b26a2429c0d78fc11d9a04fc84e418da6a2317405b81af03191f0e36687c28f1725843c5857f0e223822348ccab0dae3f4c32983cb1161059e38986908047008c0b345658552263a276c73912f100d62b28034845716fc11540e581ca13b2012c025114920ae071882a8be32f3c2f846e38dc6246e4a5891a9997252c6be4cb18efa32c2313c94b1ac100163138004812716f40494b0b8d462c2a65dc76103292f3e3108cca866f1c5c5e742b1866e0ac2523c5151b290f7e3b783de922b16a468748ad8532245231bc6cb0c6d229600b88a48d13067c34445958b4a1652176c0e905d911b695c846c905712d4415468f99561a3a3c5ccab11591b163c582e682ab05543628d7693bb0d2453949b5936a0d1c52349b593ba0d144da4a519ff204b24dfc9bf06920d144f249af868e26ba4dfca51068e26fa371c94b0dc531fe2b089de91f31c1447c4c63976e0bac5df4a1b93a628445ac8a1a98af13fc63f4c238e221c1c389839f27ee1a12501ce0914052f4e232894c8c5b18b45674aef95263084577832f166d2f364a580ff1ad20b925d2c13520952b665e385ad140d2ac60fe8dad0c71293e2d085ad142d273e3898d950d211f464e785a715bd1a6e4f185a716551a4668686e48bdf153430b8bbc8a93048c5db45478a8e286c2d289fc8a8f169c2d98b968a43232464885731cc111961e0843f889e239a1cbcc5100d3119403486d70d0e0824326871116cd01a623285ef0eae1a6c831868700d2308c1a483451b56360465d872524660b3c1d1877d0b7222540e987d1196a2f4c348856d24be21d4439938710ba474c62d83970f560d0c66a82af032e36f411b4397829a33bc60640698d3611943438549087e1524831869b08ca2f7c7068ab100d20814172411593362c92034c68720c61a6c23291c90bde0e8c68e872524be21cc9298875270e20746f7861f017e151c29083a111820e5c3b3802f1b4204540a6806918ee1ad45828b308a8f151c5e04549a0c61a6c2328bdf1c1a37bc2f78d1b169a305c56c8999132a293c2b6854895b317bc232869b1bde305c5a690631a362f7c7068ab1239226545278549a38e36c443a814d103a4e1c3ac8ad90a4604645188cef14390e5e6f7861f072e1522558cbdf017e0efc7c18c0511a71d9c10280008f7f05443df454987d62ac41cf454797923b745dc41158ece1d7c08a871488cb37f439c81251b1a234c3be90630e3e17bc34d868708ca16e40e98895179a15b492f887324a6389c091850d0a92151c1ec85c31fa2063c34087ef032e317417284f704961fd40fc44659b5e0d1c1a48c571c4e474443a881d1dea2f3434b85b51a3e36342b08465174a1cbc6034c578d2e2cea469c8d31b19055e1d08156987728c41a48a9e982f27fc1a48a66949f28241a48a74937b26f44f18349149d26f61a283471379234e34b8c1711a621cc9298e271dba301a5a6cb4d13ce0d144e04b4d868e0d245294ab18c3e138c1a9864f09a619fa44cc573113126561028b50919f15845bf48b98b4630ea316cbd514ea0cbc58c45efa0c63624558862d0bde16f434d80bf117217fc4bf8a989173233c5588995182e33842d088b8956302fc31685ef0d360efc48dc0ff1af608345a648cf8bde18b434d88958aee16f4049853f1dae1df40e98fd10e1634243b48ddf0f7517be3168895179a3634392856d0bde305c2d488d3119e33843638a990142246c2868e268bdf17bc71348cf9b1a1c942ff8ab1174917be2b68d8d0d3618b48e3887324a61c9428681230a8e170c2f784f70fdd17be2ff85ef174922e634b8c06912b1a6c44a8def119e472458688b919e92eee6378ba984fe315a467c62d0d0e1a6c21f889597a636042b68725117222545dd8ce0912b3604392856d0d361a1c45c8ce10b5e1a441de88cf0daa1c240b6443f97be0fc46f781d3112a029c07680b70176177c3f74397805a0e5c21f46918d222ea2316c62d18c61a6c1df8c05040a083405f844f1c3e418c7038d890a9a22e46704e1f8b3e14d2703c3bf0a6532ee3488c2c98c718b445c869b0e3e318c5048dab0ada37bc30a8ce098c71c7c31688b918c642945e94c638c5a22e434d8def1b76185467a48b98d361a1c45c8c631976082470348b99bde0fc46e6462d9b5e18b470f8dfd0d361c5c71391d110ea22e46f58ba58d2e2e92713c69717dd387e6c68c170ae6234c43e86970dfe34849384e1d825a145c29f4e19a6a21f240d783769c2f144c2e68e2a9c231b1c41b85fe8c5b38446d78bcd0ada36343928119238e322c43a881d0a5233843168c069c2336bc2d88bcd8d2e2f32706c0bf0d0e37d25efc20d17bd37f634b8c289beb1a041f586e49bd715dc2ce4dbb8ac215b45dc4daf8d2e28a21ebc6d507ad34066808a070b5e27f2680c5b10b662e1230acd010c2936ae3488a2e9b03418c6c04d9b868e25126c6d0630d2e2bd2290cad90a413626391872515b536063488afa8c2b2e1c2d98a088017423c8458eff210e42240058fdc89571c4c3838ccf095515763758a4302c6415c0674167805600542ae8615049e059c0674b1f82ce185256bc72115ad0d3e1a78b1e9597) (q (ReplayFast.packedGroup 6 0x1da43228090898f28d45fd8aa315fe2ebc036808f0246371213bc3b90796191c2f2406389c216d43be8cd500f21da414d8277100a13241f185150a5e181c1bd837701f20aac031427799aa01e4210877d0b6a1da431d83ff0c0e0dec1bb80f905560b1c34782771bee047489184cd098e45dc35e89488c77335403c84210efa16d43b4866301b604748c18f290c0e000c84840db8c920ee41e582e110b248ac06d86e488431df42da87690d561ab449680530c8a18ec30382e106f60ddc3898707107a2634210429b99aa01e436f829b0e7e36443ba841d08223a423bace9d0826459239fc833071a0fbc71180cd05c649b425546df89c21df42da8cd500f21da4356864505cd1a4e5f885cd181110365fd85cd18290a6e206829a82cf0ed40b344e189c215c62b8855f17d9179618b86b9167e0caa270c5870bca0c5c23384e08bcb161c66a806d1d3113866128a3517f62bfc0e2812300da496c4848e4088cf327c7d182b185ca1c4c299414987fe078427f8499106d030e18e877b0292153406141498ef60c74158814909c21d34398846689cb0c747cb877b18be4f9c0eb866d06f6418c62644e185620c7427088f50d3a1dec5e8807919ee3e5c5b689f516c22dcc58481c50b921c641a3909a89c30c74233c21916da27d45b081c5195e119a188c54122e10c265b68abb16c2368c58442b1863a15e46b98ad882931dec18e81490ea21d3490a87050e0e1c0c184920685373a748be840722dd052618e82b102922fac4bb897314260714036831111ea2f4439f8e3904ba48bc0d983670536488474d8e8109ca13843d88e9e86230d2c1888bf515b6187439386df0d261794832877485631dec18e866d06ea48bc0d980f51cda075c03b93e710523a6c8bd8407082645b44758faa82930c740a488f517a201e47cb9063063a1cc43bd887111a6488441281b1105a0dec4b483f71b9e0ac40ef882998ee25e2412cc4d06be355c1bd473f8ef60c748318f9712da2a020a4c31d02921a3c35480b5816a23c20a4c311063a3e5c0a44311863a0a54166873306b632641884149a556294446983f502910f76388839e82931cfc091900120360f740a4473f956a2bec46a8a3e82934c1c54e40c5818a1df40a4854d108e056618e80c2829303140ac814916f91a663be93510f923ce485380c9016e032c0e783790c1e0e246fb82c6874b048c92d8cc31f46041c6f98eed206640e43339044829303140ac8585146a2fec5ec811911b2209439f83a5062e05221d2cbd9146a04647cc414995fe048c0a44159863a418c528815913ea2aec5b08b550232048c79d4159a0c620a40ac8a130b62046403688df17de1a641d248dfa0c60c743be8995171a3e5c541825915022c940ea824100ee39c21d2c3a51a9226820acd06310520c74528815913aa048c81088df11ea1a74514806d074a382c676901891bf086446f8a2e82b3418c414831d11b20464412873f1b66070c0ac482997720c745288acf0246408441488f500da382c5e8d23905cd20a610c8ca9204d0316062831d10522df46128a3517f62f6403681c50232359446c4a738db2053a062c829018a309451a8bfb17b229cc46c40c58b020312587cbed038a285253bc24114ed26762d885a3143d25e65878bea92d31a1421093770e260b82469c0cd267921c60df8ca510e1175e26a85d682b31dec336815906f50ce64bc8339186522ae1df869f17be3e0c4698b8288cf172484981b3230d0ce618e877b12fa0ce42a6921524d61d443a686a314a21d14382870108ce2bf46b68bf688cf15345f9899d0aaa156c5e88c1b24ee25342da846508ce25aa19cc8ab0af615f48318c2114622bf45fb8bd50b9225a20acc2e7067232740ac497992f235042a68c29863a03124bcc215186524b63228643125a0b82291c68f0d59085618e8523184228c40e282151272294457e8bf70b92048c7ee81b3204522ae18e926b14a22bf47858bf6842b1a1c4bc9063063a1dec5fb8a310a4630842d681c514a22bf40918cc5198e22ac67b922f19b2407c6448bab0b7608546d68a9e92f3418c5ea89791462148c61085ad038a2de46d78c29074a01b48414daf97aa25e457e831d132a1a741118c2d042e3e0262bd22f19b10c263238309193e315a6d6c3491a8936468be8e97082e457a67bce110d1e33da14dd22f0536336474b4cf78d8e20dc6e64b8d84120b9a291c77b063a148c0614ad9863a1dec3a687310e0a48542da8c3f1c261da2291c57920c62bf45ea8a3117ee2de44bc85b10a1a048c29188250e7e0526036814895030dec70a837694e720744218dd091732f042d38a08908b22e478047f18f6a298c1e285bb0daa3eec257804d00021fc405180bb01da36444224a658ac22e3252dca6514e62a047358a5a8e872b642d485b11445055e0ab8742851b0224042828c98e7082436c82e518e61c44a094c73841232ac17286b90e2231ca358ccf70d62072a5fecfbb01220f2c35c4a2197fa169c5104dab841232ac68b82e107660f0c372444b899e112a6cac2010d7118c630d86311ba611e2347c68f195608243c58b671f760f2c3724d8d8daa0b946c383b70dc917c65e7848b0be136260dc92ca9b033b5c23282010a2107c636a8d8703e135f62ee857e82cf059c1714d7b878a246a6bbc54d0c4d358610483bf0f15) (ReplayFast.packedGroup 6 0x3abc62b9351213a0d9609c904a836702a406287390b0a211c1c481b3059e0d9402883d310320e3483184ed186a1cdc21081e086cb031439c884700d216140548ecd232e145418b84ed082646d47578c570abd0c862098805236906ce06287390152211c2c280690642418c02881b309d90c8606287390152211c2c280690a2a0c5c2768fc103660f4c015838d025a07848258c57152106ce766919707fe104c8da8eaf120614ec2eb8f5482e301a48c1414b8afe1b5c250896a81530d9459f80c500d21ce44238515062e1c7c39d88771ea616141c4817100a61df41b286ab0c3e265438b81b31b9a096405486430ed2167c5a6847a8153373439c871f0b0a361c3b381f103860d8c1b580a90c2a1ce4423858500d21cec43e87b710ea207443b87170dca11ec0368e791d5a394c6ec8ea31d12052c0ee8321008a06143d041f18efa185c30880f921ea132c7a78378836715fc36b896b1fc6102c3318edb1d7105c628a817106c603147a987390d560d9430589950a0209545218317245e161442381b306121bbc036886c82e30d9459f80c50e72211c28a80690e820c5c0f883a11ea61aac1b2860b0b0a1c5c31292411b9a27e409681710a5118967a9873906560f261e48d8c8a5321d440e88770a5226d423d41f1818a1ce41b28f5303e2361c36386ab0a2a182c59f8739108e01a44fc8b4d1191182e30f80a50afd12867f1804f09423ae43fc88690172263a052c6d7018a1ce42c288470712182c4308c270512013c59f899504b602e463980a48c171b5c4ca8b3f1fc612842e043658a2a0c5c0628f530e721aac30f89950b0a211c1c480690e2e0b7c323864504120d94029896b0d3237342cf862506c6182c0e7871f0e7621d443b881d0dd21bac22c87150cde0ff423d8775138e27bc4f5872f13e11dd61a48a571dea2962374c0690e72211c39d8875103a21dc6e6858504b21b941fe83f70cd621ac11046e58e2e11ec4d889b513b23bd4581462586ca031439c8585108e145418b86991f190d960628f530412191c28a82df062e1ce43558585108e0e241b2922f0a02315c5168ccd0dca0c221b2c0c51ea60834323851505be0c5c39c86ab0c3e26542c288470c4a0d9437486eb0ddb31747c646e98e72211c355858507120c241fe866f050a2d7438a4365818a3d4c39c86ab0a2a191c32286250412083416f83170c3e26542c2884707120d942cf86e90f561c7c27083fd0cde3bc414246e98b3e1ce42c2884707121c7c46984e10dcb0ff4348c66f1b9d138603484e08c4b0c5c06287390b0a211c757855fa6a23e32280c0b90a0114ee4698eaf2522141a28ac0c50e721614255c4ab150d140606481d6865b13fc19685f089c3344c52e8aa4898f03341568c92895749b45284421920619fa20fc6250cfe4fdc1cf4405841e0b1c01680bb18be324a1ccd22f18ae0fbc1fe42858cde0e649148dce84bf0ae43e742219cf23b3c35e8ebe820714ec28040db80a20b9a031c0c5018613842da80630a9a036c29b854d062e38742da86df04420a14331810312c2097c08e8b1d0955097e2a68285044e101411b82af050e097c2af8a84880b1df41b58d310537132c3084285964620240f04221862e16d43be86ad078a190c4b58cb51b8e00241b1929511a6140c30b40db8442153427085b50efa335414d80790ed2108406d8c3f0e26145428b82e10916201408e841f1d39036e66a83e301b604746c18e9c8443157c4bd4063818a030c27085b500c603ec2028221012216d436f8285062e0c9429a863b098d0cae18b87dd065518ee387870513d9131e5d9821900da3b4a110c4050b6a1b7c18b8663020625840968221078a12ae34884c689233b346ee914c84430c5c1f185b50dbe1df408e82270ed2126436d84570442106e34082e48443088472686ed176608e2081c5d90b6a1b7c08183c50c92082407c8ba712d5040e02885b50dbe1df408e82270ed2126436d8457007a0a0422785310c0e0de495d80039566000c08144058b6a1b7c18b86ad04ee0fcc4b0878b03e204b437484c6874b2a141d28a4081f303e444243f38b6a191429a870b12d503ee06280c309c216d403186df062e18ec07d82850a020244192c53508361c1438783f307de38a406687cc850b02fc08e8c05040a083400040fb8b6a1b7c18b80fb0e161c04384870d11ae089c1a88891023a101417283b9064a122c1f983ef1c52045c0668de881f716d418b877d0ed203ec1fb8833071a0fbc71180cd09aa12ac17280510c9204741e891e5090e10348df912d0d7a46c207dc77d0b6a1da407d83b9079619242f240fb8b6a1b7c0f0852b0efa1da418b811d01f60b9459f87070d020cac82889cf0db60a142488283046d124639f8bb3043246ac20391b8850b0dac11b40fb823a16d436f877d0ed20c5c16f8775092247941428281007a1b9430980fb06f2146c95d867e8dcb07842fc840d1a7d124602885b50efa1b6c6738487025e128c248812d0cfe1b94309815b288e4cfa372cccd20a61b923bac2df0b6a1b7c3be83170eea479439b8a028eeb0c5c02881e10a56083c39b92248e7f39140018dda8dcb07841b585f91a7e1cfc37290471d0e46842a08a848e7f3b0c7598e310b222f92372c40711451b7e64f8fa3012118ee03186ad09c216d413b863b0e1614d231dc5b50efa))) (q (ReplayFast.packedGroup 6 0x1ab410683f3089e161c299408b99aa022c17340c38732397a045c08b014a030c028906303ca06cc04588890187029406185b5084107963ee81e4843713b45be415980d22df2061c0c305cd03ee12d8ecd082646d2062c05107a1030e06280a5018603ec04586ab083a0144419821b07ae0ee427f8d6303c21f740ac421b818e1a9207dc0a5018a09cc063808b01f6014410d864707720f141f18d6301821f741f781e102b1086e13988fa818f11ec06341b38772358a097c6ad041e04bc01684c7080903ee05280c50839022e04582e6818b161c061c739014a030c19c408b814a031404582090d521b0424b822718820a045d192891a4d031604582070412029435480c5043603ec24b88330516078427f86d903650a2e0638219237a32bc5bc40fb8436125c07d41b38b760ed42ab8d6281f7035423d81b281ab031c20a85d52375031605a85868117029406a83f701f6081c100808b1ac600ac1c7844f187e15e43be82090a4604741138c41110e0a045d180c51f4a0ae420f40fb81aa0294103808b1ac60e3c14580a50402081c0458d63071e113c1d6858701f60bbc5d181b10ece101a1d6c52f0fbe0d4c3b2922f06f50a2e1618201040e022c22783f720c60b8c00e84711846117206ac0d5040e080410480a5075a0a2c3af87630db22e8c1bd803d21760f442278887071a031425084ab04e61ab433f88b505724cfc30644ab8af21ab448644a181aa0eb41458763014a1d7c10382090db242ec100803d089e221c06284a104e61ab469344a181aa0eb414586d90ec602943af8207041242ec100803d089e221c06283d1071a20b42c384e51a5d0a2e052828b25ae3102145c2070402082407d82730d5a418c7cb82e303ee1a0414580851bf10f8e1f189031d810eb605283ad0ece10864688534880f075c0598912875b035410080a5075a1df42da8c4106f60dd468f870b26f24b8c7c28c3f1106181c25243ad81aa080405280fb083909ce3bd8ee281f7161c3bd82ef06ea140491781b10a4a0a2c7cb8f8481ab080410480a504e60a0416182c501f623d408e82271882035483182e3043e1c1c3888c690d01035605288f50b0e04741138c9d075a13fc8318a5101aa24141b385f51486101c210847b9ce615c220ec8d10a650eb62dd84ac81f70a0410480a50d5a1dec398874d01f614b4171870d188503ee64e80a505020b1410486ad0ef61cc43a68579083a0eb42a68f530baa418c7cb847b06ce241420380fb067111ee5288d46883b13fc28385bb095a03040b3440795722c0420387f28817102c32c865b22e1102e873865721e5101e5a585cd16910f3e08e895c8733439c20390ea86cb4d544d4431f823a0a12177c31d0ef60dea143d09d06ca3b3212dd197232610747564215863a247c47841f188e2319c1bc417182e23564729822f217905c686e8d4f215105a618f9146820f041c7334159927a24ac48588cd115e2d3c49a4107a1ee104c88140a9a2ae408c17790ee814b0564052856b0152335464f810700ee0c5c18e82e516a21a0407885850732088c8a690cb045244220acc0a9198602942b58cd5193e3e8c03b831d05ca2cfc5a88d87017202dc07780f10b0a1ab412d86d71116370a054c0a502d215ac0548751052a2d441cc895d014a05a4054875107320a542b583890d5a0854195833902b205c40298d011b9a2cfc14341718e862cfc4df85210d5a1b1c6e683c91b0d05660b480a90ea21ab436b86ab0c3e15fc0528b51052a15ac1728b3f18e60b4c7f1812d08163e32054c0a50ad605a40ac821b07323b348c18317015105660b88169014a15ac1c4868702b21ab4104805320c60ce46e68d010ad61d04464887510e620749298a5b0692286a0acc1710efa05a40ac4171814a15ac0b481f102e2086c142839980d230ca142cecd015302a47e0421b863a48520b8c0a502d215ac935831702e230ca0f8c0a502d215ac1c481f10d5a1aac4ca820d0c8e2de410a82df0436315c1cc83fd00560a1210dc0a503e21ab4104874302d215ac83183390d0e191c106821b1f1a0a1c4c39350850f26fc464421b9b9a3e340969351005602dc0658eaf117d08560b484aa83e330a40b4c0a50a9a08542c2415d868e385a062d377251e0dd2052c0a51986031439c88470b0a327c9458077167e2d4400a80b9016e03bc078825b02d205741438f05138106ce8cb8ecd07fe104c0de91b482970f3c27f838d03c102a609a88a4814b06cc4ca80c50e72211c034858501523b341c4821b052a432c17380a500a60b9459f87070e22052c326876703e208d41b5914c814b086c06280690e72161442380a90366265414a847b05ce029459f825906121454895447b9706088c770421b836626540628739108e01a42c280a91d9a082423d906309421c7c39c88470b0a01a4294912b0a2a086c2704529855e095415382f08a2b14540f083f7235e1af41c68e23237914562ec8903235e1af48de447b818a1ce442380690b0a02a47669063094203140d9871f04121ce442380690b0a02a438b873b10ea11ec10d8d1314ba162a23dd1971d9a0ffc20991b509fe2f3c40241b3818a1ce42c28069108e02a40d98ecd08f6128634c904b026a3f0223dc3170a2906ce0628739108e01a42c280a91d9a06cc14a82e51f820b4c0968ba488433b348cb8413236a) (q (ReplayFast.packedGroup 6 0x1df46278d0880db009416f832b062e000c01e85bf00da031c1c4808b0f1217c41b791dd02c2157a045c0c7063d0096036803d004a1b547b440258006024c423809b00da009414a83ce807b418c0458003013600f43139241025a2a1a045c003013600f4313806d0116014442383890c9230bc0a583170291022e001812f0006026c01e8627052a01b4671884709fe029441981e101150296001809b007a189c14a8ce300da0b94383868118d60e3461b408b96fa01a44ae403d81160f3401e845701261564298406d80da026c356864705cd01b604d832b0d5a191c1e4809b0d5a190c0018627108e49040368003062e04b41c48c2f020d01b600183170d5a189c04d9241025a211c06a8003062e1ab4313809b248204b442383890c8e2cfc7c6806d06d60bb4613406da48204b4671884707121aac32a86ad0c8e18ac3438f8d06d60bb46e382591e0a01b43a083a480db21d440e8a5b00da05c415b82208137418c00180ab01363bdc42380a50293056414240a5800602941ff81bd100a0fc45c1802b179e07e47e8832c8137418c04d80f994a22a1a04dc0031dee026c658855101f21d941b786ed031d03e60018ef7013632c42a8838901561e2405580031dee026c6588551071203e40a48d6b000632c41d18308829303e40018ef7013632c42a880ab0ece361c104820d031a041e2ea84151d96412409a8fbe81f302ac35580031dee026c658855107120ff433980f90ed2191417282d3025a3e341b5817081f33bdc2a886ab07fa19cc083866f0cd60e243b38d8704120b7c1d18dcf019a02ec06584d5058e0d7c436822f02d1026e05580031dee026c35784cb108e0e2402990f50bbe1aba04dd06300063bdc2a8838909fe16fc05586d50ed23abc9a8809b01ab0dbc7c6409b800613fc36a85bf0136269468b8d150d8a18fc1d180f911a20e7a055c6ad00063bdc06a877d0aa202ac0018ef701aa1df42a886ad0ec61d9404d83ff09ba052418b811d1dcd05262a884ed16c62dbc55e8b570a1a16a42e48568813713fc1fb84c9095a026c28340f99d5e13fc015879d08d249f467d40d580063bdc423838901f247cc06a8cb1093e3f4206ac0f900063bdc423872d0d5a0524052893f01aa0a520a4c14901ab1ab400180f90e5a3bdc42383890b7e482408e8a9b01aa418c49f414981f2000c77b88470d5a1cb414a893f07fe1324736811d092103e600180f9025f1abc65884cb0a0603b47e840f980063bdc42384ff0d5a02ae0528b7d20c613b2052c25b014a10442098ecc814b3b1420b91b4811716f42df83cc80070294045831d0006119c67286de8007022c18e83170156000c0a482050435018e1a48c508007029404580ab005a0c740a4820503de07a4356811d044e03e422b85bb000614c43828e291066078424c816d10c2031c1784003814a02ac0a4820501f2115c2dd808b063a1ab408e822704020c5c168854d0a5609cc91286c70946018c38e873b10ea213c55887370b0e047435681eb03d2005c097800306c6333475289bd072e1f441a6869a81f3022c18e80ab0292081408e86ad005a029407c853701aa16d406340f9814a022c0a4831d01560814356811d044e07ac0f4820103fa0c5c014812d005a005c195854d0b0e16d44b583250a6a1b1c081863b0c0e03e427d84f300c625bc56b873b10ea0a2c4278d8b160e30b207cc10301f20a9455983d102660e6470d4149811602ac01680170bc903568cb83ff06423b32055c08b063a0c5c05280d50366052411b80ab023a24fc2768365186a2af45b181231e92386c7ff813f045e3fa41b5901481570294045832b01aa052411b8051089e06cc18e8317078a082432480ab048e09cc29f80c7050a175420a8ecb047608cc8a58471220d091e46b8245048e0924113806902f627da11bc08b063a0c5c4ba4149814a022c06a81b306560c7413b811d044e08dc028844f04f614fc29880c70eca16ec3e3814884f7029411b808b06560354028844f0a5a06cc18e8277023a089c13986c705be083c36c8a030e3a1534031873b10ea213c55883170b0e1df43fa827b05020ce461a828a8673000c666828b96762bd465e8bee846f029404580d503660cac4b08d03046e0a2c41981e1067200bc29f83c709fd0ce611b80a5011603540d9828b1066078468183b50a7e13fa145c0a5011603540d983170516006417287070e223444340428b814a022c195896101aa06cc18b802f071a106a11bc0a501160c5c06a81b3063a09dc08e82270b0e09cc17283390032013c1dc8223046e0dac14543b98e221c1c3408e2916d223aa19cc32b05ca273c18b8df90d02088c11b836b18b20a2e036873e84ef09dc034806284ef0354052808b07720f2c19585e50c92113c0d9831d062e089c139853f018e0a12139c08b063a02942c3852d12d506ce18e82770d590606681801c81ab035468180d501160c740528273012103ee1a682cb0f250356045832b063a02940d9828b002a0064106811d067214cc0c085370a3213fc06380fb01a90ce60d9808b063a0294195828b041a0c5c00a812d0b0e16d4192833887a340d47d3813321290ce608e821b0206181c19c8399075b37ec8058e1a8733100481e8fb10266426219cd0351d6204d47d3406380c60ce2145c44f19d509ce67285328367022c195831d014a) (ReplayFast.packedGroup 6 0x41745a187c116310ea651887c114110c7e9c2887323a621d438b85ab18a20ea41e5906113aa0c7c50e43cb9662171c1e544158e3e2cc458c8c8b13cd101e4ff906116210f5614a8091167e0a2a12ac255192107262d783a71e8607221e6c56f1b2d0ed62bb8510874b0ae41bc43998b4a2dfa04ac0d901290a6e14d861686731b4c5cc430b835e0c2a19bcf8f00110c7e1a68fe084b315d46ae4229a182438c114912e812302443c5809119560c7a048cb3f012107c635784430fdd024614a8091066e2e0c34f800281230a5404886e30e7233041e68dbb0672024437180690ca21d9c17282590e8221d43f18b0d0eb20b240e9862d031e16bc0a6839903e218f45d5439994724d3c52242599b9a1c7c39d887b10e61aec3ed88c91a3a09641a2834d07a9096612c8b4086730a5419bc1e5063f000c1e183b30d710be665382f885eb373467a42858c2a37346284091852a2cfc048427b9cc60d8419e409183ca1ce404880031bde33041e6425990822d0a0b4c56d0391024e2e38508812302440b4825901360cdc5348d5b0b1a1b8413d809b14d2024a13dc9e916362364593425982d2024417282d10e26000c5e98a690136096438c827a84b336942c686ff012627a45938b390443156c6e84169812200946ad89d101360b941688003074a394412c8bb304320a145a38aff069a224a048c3b505ea0b941da80030e260b445e98d690e3e0244299859f0a9a05a411083b9137a497c4399253082a497c439925310ea0ce418f42218b3e32446708697113105a60b488990e3e05a492f83991a4221d43cc8b05270e088483543b585ca101c38882d305a2000c2ee86510ece3c4217ac61513f62d346dd8cf485db1c646154093876a024c5158a1f13ae28545008719069a3492049c9d101261c6429e87db05da2b7470b8ae685db0b2c1a6894505da0bd2049c09315ee302434986f5069a054c3f44415882a31fc1a485611491105620a834914962d64524441593be2d644f044099f964302203cdcd0e3e01a430a8405969a3242198ca15164e0cc456e41e199ce0f8c030804d03c11006391882e879b1b54200864c86b30d646a5439387260f32200cc750d550ffe4978d8a87fb36c40f4845887e70b3c1a18d4d11850fc6912862887c71fb46d043dd9772048c56743c19296244c1e083b1005f365401743d785960d1431e43d585fe38b453f43d3809a2ea21e8cce712c10f3e44a80028437232410d8c90879b0f5417243cb966e14244f343c98e4a0b2c66443b9938a0d144d743b7842e2cb21dac3b5143e169450043b58b66169c5cd43ad8d3e0fc21d4cb37068e28921d2cbdf0d3e37d219cc7251902254c19c89b8863f254c18f403580d22bcc5668aed006a2b0a111c2230e8a10221cccb351642278c59581c507510e462b98390856f0adc40043918ac2283a110c9c904422aba1b8ca85011e2e4a13dc27b18122cf40a98a2a86b315cc2b08a7a86733b744db432d8a020de2192c45b170d0c865278a20863f293464089ba861330cc3648c2a85e3270c2d68a9485db048c5f242b7987a1faa142c71b03a2354a083c107175d09ee60c8785181109de6948f671c6e04d47ed42738726228212dc7390aea23fa12ac6f702b1091e45c85b10b46287211bc44b0949088656f902d15a9086e3908725159507c658885af163107be5e58cb883d3032412a8d4c81f303e4551405180a20eb20f0c061014e02dc93e41d197ae29dc58d41bd99522f520d9c71307b9066661586cf175d0636405828882db26745e185a7141505a636886cf1366291451c8a610662297a0b3c8e90482249a0acc7191a85052e5518349146905262b688ce825f2ecc4b3411d940a0d245384107874e2f6207fc16301fd040e3b28371032103fe1ac86ea81f31b4461540db954630cc5a38c2515fe22dc5ec40d58ac215cc5c540c785ce081c6b140ab8fc23dea052caa7202d026e4948a5513d1024e5158c09167a366c57b408b89163f4c3b38fba80db074c12680670ea6250c15f825f00e9019e0cc819b048a4a9412540519cb204fc09c8f48807b1eac4c388c2804f1dbc7c240258d162ff200fd0951d6204e481a4003803e000c64f928b00ee330c59f801503a203c44288e7b06f1007e0018025003e0c7401385bf007a16040e98021162a418c7cb87d3031d00f64a581671e11009e001801f063a009c01085b903a60b9c5dd8fd0804f000c00f877b063a00942c085bd1e120b9c6878f9705c642ec3868769004e07443dd8060804f16f43bd831d05c61c343b48f0901b6019c177401f804a000c00f858703a623dc2dc8021162a1614784926d032a063c06d883f185e059c62c401f804a000c2c2801f1af6000c01285850656007c4e782e50b0e074c62785bd031e3f443be83170d5a04741138c2f0946127c00e83250c26040c24784ed015a2dd200fc003004a16142c38fd10efa074c2de832b003e246c3478bfd041a1ef4013401f800600942c285bd0b0e074c7e8877d06560c5c356811d044e30bc01e804f08ae31640f8801f0fea355201ec5bd01fe244c63781f9004f312c05340259852000c04d803d0b7e01b41948025076e269436240258006026c01e806d01160ca40638389004a01441e9802700560e4404988870d49024e03680f88117252c0b3406d807a026c001806d03a6))))) (q (q (q (ReplayFast.packedGroup 6 0x43947cf90e6803303cc87580bb01860064878841107f5006606183f90792030c05d90f300320fee47590e483371dc48714019803243bc07990eb097203442098e5f01e2039c07790d91e1e41f424184ed0bce13aa00cc0f321d612e406183f901a202ec05b886707ee439487483ef0826020c23b802b0032397c91680f101ce04ac83e90d91e1e3fcc276829900ae066c9d340c387f203cc87580c321ce0fec7d190e489db0a8c91c90a281ef0acc86940f381e603dc272ce5f09c741f4270c13f1f01132e0a28e5e8993050c7c044c7a0be04347f944c188ea069e0d38f80895b418c01a44ab863a25f400144a180ce093224cc6a30005125e12880ac89231cac1a6865e88f70b2c197834d0fca1e0c66f42698b8a16842c682690dce070c5714311a30e0c4481344719bde1662234c51b010a1a0a233d429190d110628985cd0f190e263988388882b082404842ff869a0bfa18ac2d505f20c52203ce8f21c608cc8ac440188ee36fc1c08abe87c715f400143dd9d2a3a6c2c88e24827b303c10b8ae6827704ec09e8e4487b70eb400143d3877e246a1e5c3c71cea0e1a107c04d0fea083a1e4c66b18f90f1e25984770f650ee63fa83e2854b04b49a88015016e483a0b8cf8d1b9605c454881411c0105c66e583db1bc101ce039817084ef16f4489423b84ee01441528ab3047608c40998e04856f15dc15b41818e0a06021d4d0e7098243ba0b3c167134d0e9e044865d134d089e3538125044d0e2634e874a84174c8c32742038406082c4a6432984320f9218fc6a31271080e36b862304061942105c70f0416113a036c12900d90c3e30e8aac861749c451a41bb8ef606ec1bb422b91c222a41d084550a89081e3eb92610441078e67388792512326418780c9025506ee18581ba83932a540e289c283773bac49941818e1e1c4c0dd41618c0a112a049c6f9078e14da036d2cb03c500d634b8003001e08ac0b48093040e00d43be85b902c21534658832909fa483c7e887f504fe01b20b0c00f045605a401a862b0bfe0f3c0fe874111b621d4439861b103a494c0b081c915862e3c5ac8b9682c32b345db8b59177d00d611581690126081c1008003001e00d4665894b0b7a0f0416f844f0002058429883a10e3e4d442a6887f022e053418f40358e722ef4115816903fa1d0443a884f1b16207431585ff006a236c37d81810a922edc5e385c9080106060e483a8812708ac0b4800f0c5606042dc80930db6347a049c5b903a631bc3be8fd1014e0f4c049422b8e72003c11583b500060e9c5de83b500060e9c1c443b581421df48f281d319750e9e2df894b12fd0e2636c85bf0006160c1d3844107121da4627886506de255c157893a874f1b642df8db923061da41b78c4e8457003c2df80030e7206043be81d3079e13dc11585ef0e3e1cec43a884f074e130c1e543a78302003c00184f70fde170c3be822b1b2e28fc1a68a5284c30eec77b4181801e0e8c9c28875109e000c0c08bcd03fa362c1e542558d0a10c433e4181801e0e8c3158a99270a21d43f1871f0c5a2bbc48a8d1d13362fdc54188b71649024e9498e42806309840c7400f8d2e003c38f938510ea213c0188d8b18e207f41d0818100624e1443a884f1b1607f40498b3f270a21d43648719048e418420a409380624e1443a884f1b1607f430d89d501262cfc4f3409394121c7c16583c9142500c612a938510fa1bfc00783a700620f2c16787c50772024c1da43b9880e30021dac22117c100c600186d90e3e16dc3be91e523ce347c0188ac91822054c6458b16874f000c12a800f13a622f44c483a71446281c4cd8a10874f1b642db8d1f13ca32f45084255a70a21d41d382550c562a6438c8a8d1d76169c9c28a53059e0bac54143a78e3e2a2c12a938510ea25542d38c1084ab27046698a30807b00f42d085a7144900f660185ad1439003e34b862b001e00f49c2887d0dfe27fc5cf82211721003e34b816903fa00f438f9385001e21f430d86ff076900f634b8003007a05a438b82550402081c2ff83a7087e1f7447789471166366c48743a7807a05a40fe85ff0e3e47ac37d861b170a0f744fe425582d2095400181fd13f64e1443a884f0c720e8476b4255807a305c0b481fd13f6185412a403d8d2e0ee439280030d9e05a40fe8717001e1cf430d8875109e18e41d3854704aa00f4100820708ce10fc4b887dd130622f40ae892088cf281c1a38b17059e318a01ec03d137d115e4ee8a068773000c367816903fa348c12a83b90402081c367871f270a003c43a861b109e23f431c843f074e2b321dcc3b9007b0b3c01e444b874e149a210c5770b6a1df41b181bf0c2e13d42ef441f8b6a3fea20ecb0b0e910b663ae87610baa185c27b84e3001213d43c7411f80fe047a093c2d9024d106e0598c84882f15544c843dd8b621e521eac0e31bcd0bee17d87c885af0b5c45d43c98e2e154c6cc431f98422fdc2c48c10806f00dc15f416987aa1a5c1ea8169063d0ea65ce899b171d05a659f8003179a4e1443a884f052a05a41d487c1158a2c4465e8b9087532c6456783dd069a0f220b4c003179a1c7c5ea816917550c7e04883d50bfe0a541d48b3f063d101e1758be8876b3084518822117ed0ea60018b3f076a0ea21e5cafd168632f45fb43a9812217fc9c28875109e1c5c30a84070752) (q (ReplayFast.packedGroup 6 0x4d42009c01900264394025805e80ab472490a8b288027006400983f9082601dc72f4013802600fe72f8f81006641f409a8ff3035e49b49a840139e1e015400980150092428c7c0807121e218bc016819d090600fc019907d00ae025404b90e70ff610cc1d7851f21d9025e24180d9006641f43cf8817100e139c0b9817b0bc206b482f4095890600fc019907d07b20dfc33383ab08161fdc18387fd21de37c42a088dd1fe501c600c8077089210d487681db21cd015e25c84b721e60c1c87740338066015a02ac019241d00ce08684e11cbe00647c0814121da212467690e520be3e040ba93b321de00b41fc8445086643ac1d480e30bce01540cb8f0e805b01dc00cc019005a41f40198ff301de017a019c10f11b900b600c80b70066438c01680579fe604cc7c04055890637044034033825243bc3b88c5f21e500b60878c8c8033006472f802d00371324876401981ce03bc787907d003205f47c0401981ce3c3c07990eb00364394241802d21da03bc83e85e90032034440387a30b9e13ba00dc01b071a439a00dc0e71e1e00b4876801b01e643ac01990e500aa11d423e810921d1015607990eb01de41f40738f0f005a43b402a882a806703bc83e80e71e1e03cc87584831056205c3fd80431f0100b600d802d21ce015c7878033012a439407990eb090601c204acced006501c6077907d01e643ac25a801901a237942f0805509cd00ce00d80bb0066259483e405781ce03a4272403389c2397a016c01b017634ac01680331e1e039c0758d26806702ec00d886721ca006407990eb01a2120c01990d901ea015c18990f32402439407990eb0906006c00c80d11a5619d41cd90e90966139c2f08de480af41f402ac815265e069a019c01b1a5602ec01682bb000610cc693402d88621a44407401b81e643ac05d8d2b21de006c2f385e320fa43b407780f51cbe436401690e7191e10c41e483f511f219a2016c0b7017202ec07990eb21de179c83e85251e1e03bc72f80f521b2178c876802d21d200cc23a848321ca0e3c6478d190c8e10f40624033816e02e405d80f321d6179c83e85251e1e01f40778e5f00aa03d486c80190066097413582632146434c15990f30b9622b2019c0b7017202ec07990eb0bce41f42928f0f01de397c25b801901a213a4069402d81e643ac2f3907d01ea436405b80b90176149478780ef1cbe12dc00c838308fa00b4779879f0f364c343b5904f0b8a1182016c0b904ba09ac13190a3145a434a00dc0f321d643bc00c805721ce006c787807120fa03bc07a8e5f21b200cc01690e903560af404a402d81de397c07a90d9005a03cc87584b70032034404b84e7102a346499780d304ba098c07b409781e643ac05d847509063344872407180fa016c07990eb00320f5401680f321d612dc00c84e11cbe03c486c82970526438c86980b3102e20549868c9b265e01c4874838308fa413c636854120be3fcc19d81b480e303cc87580d1017201c415190a303d628b40e3825d067605dc04b407188ea120c506838f21c900b687982a500fa016c07990eb096e0064068829901ca204c3b687b90352131a00dc05721ce016c877801901e643ac07580e921b241f401690e90106006c879829907a9006e874838301d241f407590d901ce397c02d80f321d643bc00c86dd00e2006c872407180720f1c23b8817102a1f546b882350ff6326c14983ab07fe118a00dd0e901d241f40cf80eb21b2039c72f80f321d60274869829300e2006a04ec04f01d6039c68c8279090e191c693402d81d6436407990eb096e00640168de280e31954379402d81d2039c02d80f321d612dc068881710264c3406180eb21b2039c72f80f321d602ec14c829321e6434c04e845f005a0df40e387a90caa01c204ec0eb21b20a4c869829921e6039c04e4057a1de015c08290e9072a070478780e701d6436414c829321e6434c506809d813a0acc68c41c1a1de03cc87584b703821e8c2e780b3054b436407a80f109c907068778057020a43a41ca81c11cbe03c407790d920fa0a6487984c11419070608290e90382436407a84e283830e5414c90f3141a11d415e80d282ef05dc82f410581e643ac25b81c1102e20543fd8c9b265e041486c80eb01ea3c3c83e847d034d041607990eb052e0a6414990e321e6434c1528f0f020a43941c28c8f071a397a082c387100e16440b9810520bd0e3605d838d08520fba152c2bb01ce397c69390f3003203cc8758687070a439401c84770702118c1d5823507fd070600c80f321d60344273847d1e1e03ac6f190d880af03cc87590ef096e015c78780e701d603a486c80b31cbe015407990eb096e034440980c38f720fec6b740b3803203cc6f190ea80af03cc87590ef096e0064068807d01663fcc02b81a90eda204c273847508fa11ac87440b381e643ac87784b701a202ec05c80b3018641f407781c11cbe436402a82a50f720fee086905e854b006407990eb01a2204c27380e5191e120c879838521c906ae72f803300aa436403e80f321d612dc00c80d1017211f404a84e704ba098c4098d1921a61ee40d58c7920be0cec87140c380fa03cc87590ef096e030c34480551cbe418c15240c3803203cc87580d10176204c273848308fa439487488eb07ee43b421484ca803303cc87580bb07f20064876840f0806) (ReplayFast.packedGroup 6 0x834245808b01e2204491c8737100634ca01dc07b192a32cc69b8d931b5200ec02c8213070211fc2394083997e03ca040c84110ae1aec42e889b18b5017e02f822b10862aa203fc6d71f86312203ec6cd14dd01ee03d817b23a225da03dc07b02f612b44cb407b90ea4e1c43b817b00fa000c0488205041a2614167817b00f601fc04187e71b3e257c21f899280fb248c0bd887503021dfc03e8081082a0a540fe88e5068a09bc36689a2830305ec20a87e31246061c0c088c6830f01fc040834506660b2c480418180fe020448e417b82f626ac0bec3e3185105ee4d58ebd1326248c0bd8319120105ee03f808105960d3419a875b113e4d9c4bb415586ae0cb209dc35b06b901de143813b00ed05269cd837a828b2a1401a8a7c821f1dbc19f40d5885a2d6a068c2af0f5a0a2203bce1b028a3fa2031cd850f5a0dd201ec03d0a9a01a439c8dbb00ee034406a88990c4e10541c883590d9a018a06ac54d1b76035404885b5040a08342988b2f1262113a06ac0770ac22fba03bc07701a315845fb40778c361b2401a82cd0d6d00f601e8149021e1694068854d01aa15845c78ef707421c7c03b403d807a0354068894104b10526068854d007a03540a489410c4e096a0a4c0d10a9a0354313810f0b4a2992087c1490a9a01a438f873d10ea213c43980d10b3e1c5c0aa810f0d2a362a0aac56117c1052606880d51aee15845ee40d196e216940a48155007a167c2a6873915c2211c36a83bd1bde03420aacb5300d2055428e8cfc82ab05542b083991761055630d80d50eaa01a40bd8bb90e461cf403b91eb10ea0e840fe885d02a905ee0bd8cd314d505ee03487230e7a21d442784c314e903562b08a130b4e2f8a01ec03d1ce607bc2b9854d0ac22f6c2d2826101a905de10482e082eb3f7c71d81351ed9055e2ad8568829f252c13b41438b6a119429b4141877e080a049c5bd012504de2d7844a825716f41e041018efa0402094c5a310b5049e65581e4821f1b24318410b8e260ff2084c2f705f104163ee855c820302dc20d40f7983e2bc2008c61d0021017e40e938700bd03ce3658cd681e30ecc46040ef878a16ec00040e9844601c2073c7db109903961b88a1480bb0ef402e40e3964e048c55b40dd97f63b7457f409d813a290206cc4191db9034e2db8e2081a313dc9058197046d0316157928f0511030e06184bd098a4672061d19b097e46a205cca33143e116c50040b3867a0d0416e82a0813f102c755409d83fe2bda04bc34709bd02562bb8d80810b2344473407780d231c2038c217000d017e287815680af3a7c117913680ab3a4c74f404f8446001a021c4990429010618d873300060a5416684ab063e078a01fc427106500ce71f8c20805b068c14e401b904e333a00cc7631cfa22341bb40139f2e234a003c03f002643ac440801321d600cc83e80070bfa43bc876928321ca00b4223842f21e2439c65b87ff0b2605447c080412145001e7c090ed002643ac94190e5006641f400c81370a3e3fcc0d792131dee006c2df818920be001c87485051075001e0038f0f08fe2e042c88094803700cc83e90ed026e3fcc9098007021a064a003c01321d600cc83e8d2b0036062c7c0804f00aa11d404f848d093e126c87490e50702001c72f8cc324360fe421790ed0b3a439c25d80430fee1ff462181d907c1001e00990eb00aa1234874849f08ea013c019907d0036061c82f8f810202062c0b98d2b012e17541b4886521de438c86c84bd0b220a5c06e800680ab013c00990eb09fe00cc83e8f8100aa397c09a8ff3009e004c87585d521de06bc042805710620d9c0cd90f280af004c8758f8100aa397c0a190ed0886349a02ac04f0036004c8758cc3250611142238ef700aa43b2027c03320fa3e0400990eb0c0e43b40a1805e8037004c875803320fa00640cb8e5f00ae075c303801a8027004c027805f832e397a027c05f009e00cc83e801900e2075c300801a80e300cc83e81af11da3fca02bc1970066015c83e405f80be013c009803320fa006469581cf00e2397c03b8d671f02005409a812b1fe501de6958019006641f4009804f00be073c038877d0fea053c1418d1880e3122453992ae80bf004c0cb803320fa006402781d700af06bc02b404f80be439c25a805b002600cc83e8d2b02e6061c0c58f8120be04040388e5f026a050c7f990ed035e01dc02782fb26a206040dd85350b05025e0d280958baa43ba027ce5f01be34ac027836910ca438c40690d31a4e34643238d9c809f013c00c809480ef004c019907d1f0201c472f814321da062c00c8d2b0c121da403b90e5009e02563dd84a318b2346203bc013006641f40c3905f1f0201c472f814321da17e487786090bc201dc8748591079501de695803320fa004c0c5876900e2397c06f8f81030e417c080817300be439c25a805b092a09f41dc90d31a3220341b390e280e3065c009405f8026065c7c08e5f00be439420980df006641f409a8ff311ba0434015905f00e2214c267810b21de43a4879859108ee0e1c73a831280e300cc83e8e5f026a3fcc0d7814321da4d4402f90e511ba01c42188013010a00641f681270b36349a038c10d20be104c1fb882316c243a426a90ef0b2217241e5405f9f02050c87684250005015e02f8ff28027015c0098ff280af00cc83e81af20c6))) (q (ReplayFast.packedGroup 6 0x158c07d83310ab60cc406c86c70db2026c176810881b3144c06c8455094a13740ab8afe81b3036413381c513ad03e644a83d30b760eec29a85170a1614dc2a690630216003c0b98061014205dc07c80fb02f62b7457b8ab714821c641a2826882f703e40bd8bf1164e2a1438c8345092105ee6d18b4681f72cdc57880fb17d905de01a8ac110ea21cc43e938724a61bfc0bb8be716b22ba20bbc5a123be37542f641738ac600d4690410b821605cc1dd8dff0b76291c25780a1074505ce44a810b9bd6003c831810b0daa05dc01a871f007a01a419081730e7505de08586d90daa1b1c6da856318561c640a581090a9a1672084c58b10860422085c5bb02ee0eec7eb853512262cfc1f981eb021505de00090630e3e00d4007803d00d21cec3f8832102e70b3c1758bee82db210c1108a34828b05140e482f11a8a2a520b3ceb7166d04261858c2481d339fc8408139200d02e656689cb0f8628ea038c2eb001d00e638980b8801f000c0078039008315f46144039801e1dec18c831d0956018c01c8ad100e22fd201ccae5001e1dec03185d502460104038834e801f30542568c07001e3054034938510ea21743f180e900d22a346088241065e000c03e8ae5181a0c5c01c400f982a01a49c2887324a6301c074871f001e04245988025126e0f3c01e8be30fde2b9477e8bc0821303a400783a3166103a620a8c1481a3153c6228e468087082466085eb0dae0b3c9158003075a35f412881fb02120342020ce192045003e00784ab0082003c18e8c0d01d22b92020c319001f3054001804102ce2cc4831800f15ca301c1828042808334f40b68041072d05b60b68339151905b68318415001e301a0b3c167180e000c167841500d24e1443991d310ea21740208e5b143a30441cb8c5b1a72010e6f78c0c8083010c0208c068087010c0b68c148087010c7cb8317001d05b675e804380860d1c0b68b330632013c25583b7155505b602183470082059c59540438082285c0218a1f02cf418c00740438632013c25589cd042e2862020c04102ce1054104816d068e010c50f416d80862cca0b3c16713720d1c5254167868a0d244f0415d842e013a020ca1d00820d24546404180820b3c20a8177063a304a020c04102ce3054167831d02ed01060b3816d02ba28741a48a8f0082013c10b8a3c82db05b41a484ab151d05b62558a1e82cf1f74167875700061c7c20a80690e7a21d4439881d10ba474c62d815d115628741a48a6d11b229e20aeca890692286202fc56700bd020e04186b4827b0464103405f8b8e017a088c23d061d03161aa80c481ff2d4410f40bf825247045dc407b855a0e92024c61d0c6d001618b8004805b01ec3d7401b80f60b02002c61f0d3e006c85c864b000a02fc016804907da03fc18182e281ff1d8c5d18377285203d4a344049843a1a7c30f820b093900b634f861f00360014325875f10b202fc39a8b651a160fac245401b8766001405f83c30d660b8a002c8590d3e006c002802d099a187c07f402d8c3e1a7c00d8fcf1db245bc0028451005a113200dc69f000a19e41f6801b0866012200dc01b0d3e10a4002867907da012669385650ddd006e34f874f007200146f7846b22ee006c8be867907d60fb439a8b8322ca114c23b804912a21acc910830c803719e434f8def0c3e10ac21784230e9e2e0c85c916503f23ca423f8d2712a250a4418400580721a7c6f7861f0e6a19f424e8005043a11ac00d842b08461d3c5c190b910de07e41b688e30cba2a8200dc69f22fa0fac30f867d1bde11ac08884250852006a088c69f22ee37bc30f90b90c9645941b6876308ee19741c48bac8037187c34f867d1af21d3c22983c3074e006c2ee8111150d00e60ae80390c3e024434f8fcf22de087401e9183041600b634f8ed91d3a10dc324917d005a45dc2698470805b037c25a869f00b60fe432a8183261a04f416a82d703ee0c0c043912322b200b4837413d877e1a7c6bc861f0e6a318413981111a1900e634f8def07da0fac09e917d007a0fe43159183084a10cc8b28e9d08be00e406f840122ed057630f80910d3e37bc1fc862b0e6a462433e849d1db20fb41f5813d1d3a45f425c803d2306109485c916506da117c01c865d04a645da09ec42b007a460a07fc7351f9e2ed433d40d18e8a034207ec7cd03e503c636b8c73066d03762e385cd15a502f668283b502d902e6704844e809f0c74255804e8117041c615403b86e635f4355402591ee074c3be800301fe13f427a876f07be0de200ec40d003a009404a85d4804b00940a9906d19e233cc000831706de0d8c6a89071069a2bdc56e8ac70d9e0572012c15320da0d1c2d3817320b6071418b8025161e2bc4289834d0fd100963be841e803b021c05e80c112961f7449388c513160d1c0a985a712f6177c2e689db10721d6c9a78907062e41b2000cd6107a600043ee8a6311d223144c5895102ce17ea000c3bf004a083410280010ece3e0c61887271ac20f4c227801d1abe1d8476b85631b6a175431583f91ca2037416f808b062e03f439b87450e2a0e7410c8bb3236600ec7e38f2f1cde061405c40dd87a635847cb809b077e3b5c2ea85631aea36d4102820d089e0004936801d0ece39447c1853d009e04f492980dd01ed022e1df894d20c614d44f98533004a158c09687670ec2) (q (ReplayFast.packedGroup 6 0x2543858ec682ef45ec2c8906882e701fc8e180f081ab16842d280b681131ca422040278112009a01fc03f01a9010e3ee8042828715dc0a1410181760402000c41d000105b61aa831482d306dc23341618b5e0582085c16d021605a20b6c0b90b66028a0b4c06b0b62028a0b3c7811b15057e8448747212d007600e80ad00da368c037415b8c3608f40794033806630aa0abc03302cd0556019816c828b00cc0a2401d80660072000c03300010276019809c81ef00cc07b40e580660392071c03301c5052e0198c30829300cc0e441078066041a0a3c033033104be01981d081b700cc06d41298066052a04dc0330135049e0198a68823f00cc5d9411d8066328208ac0331cad03fe0198db681f700cc4d640f180662fea070c033164d03660198bec818700cc5c440bf80662b1a05ec033172502e60198bae816f00cc5d040af80662802056c033144d028e0198a34813300cc4e14091806630ca045c033152901fe0198c2480f700cc578407980662c4a03bc033168d01d60198a4080e700cc4f4407180662a12037c033142901b601989d680d700cc5ec40698066019c639830880cf00cc7fa40619096051a02dc033015a375c615404580662bfa01ecaa30067418c02d841500b600cc06c8033000600d438f8067007a16ac0348dcd080900f602d8033000602441df806700d201141028127059e113c171853504f61d940aa8829145a0f32019c05b082a019c0308033007a0e8c61d403d80d600ce02d803300ce000c01e8def03de0bd2030c00300ce01bc1d1805b006637bc0368069270a21d440e8071069229d45498061150501c65128a091336284a037d06300ce07bc034806b18a24e1443a87e30d9a294c3588e4e80d7019c0358b37022a2c62035c34500d24e1443991d320c6019c68e8a931c8e2a0a019d06300ce07bc034803300de01ac5bb821b133e2a72037c03320c6019c02d841500d24e1443d88730d761f6c0378a9f00e20bfc51f406f80d201bc5a1830515f901be9c2887b0d7607bc366806f043501c64208a3680df210468e403380b61054037906300ce01a41d1938510ea00cc61d83a3059e1d5c0348d1b010201c460e403383de1c5c2c5803300e33be4007406fa0c6019c0f780690e2e2f249c2887510f61aec03583a3017206f464b858b023a397422b406d80d20a12033c06700b626640014067801e1c7c02d806700d601bc0348003008a01b46e68c91012208149c28875270e2d341678db1029a30ec038834914ce33bc53a407193fe33bc504406d8efa1b542db83bd172a13dc0518d670c2602dc036406f800634f401a824680d7105402d406780b6105402d8069270a03640338a9f17aa01ac6e68bab0b5e31441a28b43059e01c45fb406b80b6019c06c80031c7a37bc00784551c9201aa033c05b01b2000c034938510ea217400780671c7a37bc22a806b0b9a2fd454b8a8280d701a49c28875270e03ec09481bc80cf003c02d80d9008a16e4034938510ea4e1c42281d300ce170c2cb8325017d019e0e985b90fde30e40ca40618b5a1724786817f1905016e2568069270a21cc9299063007a2bd45f78b59001d01161068090806f16f40f082e4804319dc25d80c28037006c3af8021051e065c00d875f00420a249cf803680431d7c00d8c7b0ea601147f18021002e34d2022c2c30036007c050819704ea09940af819700de095c1268045254a0924099824a808b09341c581dd001e1d4c12287a50b220d4c95b849327ee117421d84b106a2038419183e506fa016c2f38045053e047c59b40218ec21d7c3a98fe3094e064200dc01b0ec205440cb8194803701e401082430012006c3b0836b2531006e22a843b00b6097415f829725ca01841a983e7096201ac00d40618ec21d4c050895719fe0182010c36306c2128415f80750ea60c5c12f401f8006007c2dc8c490dae01040108e650063024409780f08043082400fc01f032e3f4200fc08b128601ec0df85b90006074c0108031076a23dc0338169003e17dc24082b500e5019e04580670efa16e4174401f80f6000c02085b903a6022c4a18021003e10843be85ef0d0e170c1da85ff069630ac05e8d8f020e2f646058b5f112e1ddc5fc401f8116250c03d81bf0006056c00f8077013202bc2ef407780f616e4001808b03a601044a1802100620ed403b8069079e01fa00fc0030082022c00f807b1286056c09280af0f1d007e045894300f606fc2dc800303a6056c010803111ee01dc6588e35013202bc06782b50cfe219c00f40af9286074c010877d019a0fb433f92bb029203fa04cc00300f6022c02080670042250c1da877d056e026426a844d062e234c39b82cf0725026604589430f1e01ea03bc5f700ed01ee2dc80030116074c4a18021006207c403d82b5047501ee001808b11ee250c3f785b911e61202033c0211286074c3be824d00ce02bc15f809900ea01ec23493230fdd022e0018041076a0b0c04587010e12089c0ab806f0fde07c421593230cf501be1f3806e82af074c16c86ae811716e44b582831fa101fe34383a100fe022a085c0350005040e0a6823d0206255a084c3491b9103ee0348c6481f308045a840efa2c645742c8906681b30f4c001403596f6418c06c803502160a2c53187b5040a083407740d99bd603e4085800f20c60eec2dd8db50002) (ReplayFast.packedGroup 6 0x1ac38d80670b1e1d6c029801b0142315483180450396040c9a74053804e418c06d4027800a005602980910efa005403580f10a1a009c00f80d30216028c007807719ba054c2e68778804f03c403c803d00d611ec03b8027001e32b405140538006014c02e8def032e047c194404d87b6004201dc033002a00ec09b881b0e3603c4394809102c2186c0fe8479052a2cfc02282cb00ed00ee28680f0800b02e403580050066019c38d85af020e1634370896301e10016035871b00ce02e42d7858d0dc2137c35f8005007600f40408003009a09b434f81fd170603c41d089628077019c035871b017216bc2c7879707b608240a58295008a2cfc17f8076800b0aec048806700d61c6c05c85af09be1afc2c7875b000601f401e804d0076028c0128077065e00140224081800602441208077004a01d601d80a2809b00f4048814b009a01d203ec09100ce1b5c1ed82090296047c088828880eb01f41208076807701ac033841701e100c6018803a80d3368c078406780ce01a403a803280f3418c02240758d920242034c0910d9a31cc01e405d89ee017202dc5cd17e9014609180f0809b052c0488115023e328c242830e80870b3c0214049859e1eac02481e902d5012e023806c809300a416d81ed03d635340b540439a9a05ac1a1404198b60242012c017126e009c000801700760e8c3b381d3004a003c3f785c300d601145b580f080771d4c00b8c2f0745009e01380170745009e0138031002e35fa018c763002e016a013c753185d005e00f8016804703cc05c4017801e010c0198091002e0354011807f0172116c013804505aa0d0c11e898110c61b9c0b940278172116c02180330c361c6401386fd0592256c19f86e7069622747f04023804601fa013c0b908b602240784023804e05940a680170b4202440228031112e4e1c9c98023017900c602180330c360b3c7f080b906960cf4001823d0256020c0354027808600cc0138031106a1afc0208c528063009c2d0814d00460242013c087004e02e40218033006a314c24b85870125009e05c806b0b42017a011c45b12b234b406c401982ee45ca00bc7dd059e1b642df80a1178a3c646d38791000613c427c8105002e033c2e982ab12ad005e0b18d4d0bb6253a008c04d0412000c00b84fd009a1b5c007801118e6007c3be828d0032050430185f3012201a408f80230ca615fc34387110e060474028814b0ede043c1bb814d02da012404080be80471b5c14683c308720ecc465818d095224647f185dd004e2c7c3ec4017809a1b5c008800300ea0a340a0801700620a2411e804d001e31cc00f801500d2052c048861d0216086408f80230d8602bc06180790d7e1c6c04b4031809a003c0088c73002a480405c802381220d4c08f845b1f7100660188d6a802f013436b8075002231cc00f800f01220d4c10c811f002e0b14080828f018a122405c845b111e440200bc011009a1b5c03a828d1a3e012c639801f0ede00640118085031a353400b87110075021602686d700ea0a340088d1f009600643b780230006050408f814b012218740078069002a08f412886c30076217c388881f0602183c2a6854300d5012e0ea81cf0ede033c12780b28023013402582090021012e0a580910c3a03040268003028231cc2e1800f023a047c2ca80b88023052c048861d000613d405d80cd009a31cc36b811f0432021438787090e0618840fa800f08ba136c1ec87270096194c343866510ae217400880b88097109c0258238810b13d436b86511c960ecc22e84da80eb08240264051803e01346398015043201440b7811316cd014608f83531ec63f1c2c88fb8809b1a9c0928015023e08647e4404780ea023c05f404182b6024200ac0030082021400a806a8033033c3be8357104202ca00ac0030082005408c80a2802b1df42dc8fd103a6007c0c780470c2603b40b4801924fe005405384f7000500663be81d30b723f4400c831d0efa16e40e980470c263f4400f8c2f093e07e40cb87bd031e000c0f8810d00a201345ff8032809b013404681331c7618bc719408d9c0618bc707404d827e04d40ba862f1fb1011e0e985b9031e011c05d81b90bbd011e0e985b9031e007c7e8808d021a065c6a3804719d2245c19d82fd08d9011e7e8808d02fa011c831801f0efa234c06b805b014d011e0e985b9031e011c0428fd1011a05f4001810d032e351c6c485f706c2007c0758c2f11ee146c0dc85c3029a033c09d876f056a024407482e503fa01343dd80a70a7200cc01e804500ee02ac218823a815711343438d8b01562132074c7070e2203a2075d35309a219c413283270d7a0242046c1d31fa2065c3368085003e074c3be8379058e16e40c781b903ce1e1c61786c7055a0aa47e88047021a23dc1ef858501d61c1c831818f06f20aec0a6808d05ca07f40488045007a01dc1eb834502f209c2075c18f03720de40f3848f0f0e36f42e1906301d21c441728641244a083a074c54d04aa047c04880e9025e03ac120807100ea143466d40eb81c2038c3b9404783a61df407583791fa232c40e985b9031e06e43be829b0f0e30bc3d38047021a05c2075cfd1196203b43be85b903a60a6c0c781b9003e23dc09d800309ee08fc61c8015026205c200cc37b0ed203ac1418018810b000c04285b500060cac01a899911ce)))) (q (q (ReplayFast.packedGroup 5 0xddc0e69063124a000c1ba80f5019e006c1f480c7058d006e000877b06960ddc1ba80f5058e00048318925000630a406382e30e0e06cc21e88f0802f19846838e92802b05f4000401185c62d1405281511bd900366148000800b00c44534001a0c600140018001006600d4006801b002e0054008801d028e2cfc167814b03fa00948e985d1008100560018005001a1cdc00d80170002005400f8a9b00461d4c3d5898708b20fc2012c84d0d19007e1728015800a000c01a80010036003400b82cf05a224946b4871317a6005401780250136049c08589d100661c64158800f0a9a03fc0a28109003d009600a8d5f006e003a00bc005000200d40128bcd0256005a00dc005001a1cdc001800100560f44169851712c2009c00d83f0804f001400180350002051c019800d029618644b081fd024a18cc42a86ff124a00a40a1851705a600ac39b810b007200540ac8027068e088407040398ea60fc200ec039001e001409680ff0baa05bc00e80e302ae3f9a01cc00520a600f40074015802a02b2017c0050006000401a812700720394021808f0ab602da006c03b000a000c0008033006a051c00683d1025a00bc012811b001e03fc2ea8049008a039401c81ff1fe2048c025403981320d6401c404580663bbc783809d03fe048c0384043800a000c01a80e5021600040198039011e255405b8843044100e60028003006a03940238123000200cc38c808b02920514110818500c100de09680ff0baa05bc7778efb02a6038a017c00d0047001400180350002051c01d80330e32008c5e6801799960b7c01b400d800a000c01a8001028e024401d80330e3203e400b80230b7a252c5e6812b1996053c458803903fa0b7c08b83a1029a003c07f800d0171008e03f801501e2042c0aa906100ed005e007800501f21f7401c82cf012200d407f85d505c60b941b281fd186a005c015845d0172116c02280512085005e00282cf1c12005c3ee80010066024430d8035005e11bc02183b107d60e7c11e8cf9004619fc42f868702cd00f600e807680770014001803b01f6025201dc0030b6a000401a8ec70aee1c2c29f403181924992013cb37068e02b200fc14b01162cdc03d80f7069a0b2c17980e70f950056036806f1b4601ca002c06b003e028c002807f027a03c2002c06b003e00140948015009a00ec05c401f800a000c3ac806b004a01dc1a2803d003e01fc01380b9006236ac019906300ee011406880f080630014001802500ee0d1401e801f00fe0c5c0348044804f017c0074005800a009c0188074804f009c0f7806b00ce014c05180f10e36163437088d880a701dc01381ef000a) (q (ReplayFast.packedGroup 4 0x39dc61480030a96001c15c80571a4e10c400b8001002a001400d84ab000630a42bd82ab05de070c0f7854d17ea311c60e401da2b208441168231080e4304032912e8037000400280c926a2405c3bd83771cee2a9a004c0010956085c02d4005800200541a5877b09560ddc1ba81c301ea418c0048455099e0014007801b01ba0074156804f1a76007a00ec001002a12ac3bd834b06ee070c831800908aa0dd407a8005001e006c00f80dd099e0074027401f97ea099c575401d9a76134c378401b800200543bd834b06ee0dd407a8009000a003c8318e190956018c054815d00b500665fa85c915d50026000877b06960dd40048019000630a42bd8015003617043b483770a0203d4163828105cd006e000800318521dec1a58377002a006428084ab20c624941ba80f505c60b9c38382d3193a23c401f82c7087a06cc488401980021dec1a5837506ee03d400a801b019a04140e6801905c60b4c93e4019801e000400a801b00621dec0018c2920c638641a581a1003a0dd415682a7052212ac0278059003e112421e844307ba03bc010801901be00b4058802300b6085c06e402383be118c8ba401f8002007400a801b00621dec1a58375055a0a9c8318e190956018c04f805b0152077c57c401d8002000c61484310169006e000877b0696) (ReplayFast.packedGroup 3 0x40c2009c01b002e195400280130de2032c26c84d726a240dc8ab4013802e1954009401b803e006a009c0130de1007e32a82188037294400b8655044a001c0028015003e0034011915b204e18d400d809e8047001c32c86610046027c80d801b8892015409c801a8047001400a86350862456200fc0170caa089400f800d0043001c00284310866008c010915b0cb24562010c0070042196484883671a4d0086010918880473ba432c802184663a7a00fc0170caa08940038015013e34ec5f5800d0892110c02a801b0bce45a4330917e80370014818801b21120d9c683401b8cc2424c1b38056802f000400d82ab05de))) (q (ReplayFast.packedGroup 2 0x408c09c8e9a800b004400b801b044a000400380050452102400e8121185100460028010803700040018017000a1a8407e801d000d004e00180011852006c00b8655044a00542a6801314a2007c010809f089201542ea8001002e1954112809f000e0c44330901b027208bc0af83672261007e00380050042) (q (ReplayFast.packedGroup 1 0x42558001002e1f3400380050006004c00a800d0f921dec3df8f9710e20d7c0d882ef1502097405a827f087a110c218800b00220064004800e8023) (ReplayFast.packedGroup 0 0x20c74000831905ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39237 : (runProg 6 (evenMask 217) (s39237,get4 s39237 0) p39237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [57] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h56 h63 h64 h74 h76 h84 h90 h94 h96 h107 h109 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39237 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R Z7228 u28 28),(R u1 Z4 1)⟩,⟨(R u90 Z895 90),Z5010,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1822,(R (R Z5819 u109 109) u117 117),Z1822,Z1822⟩,⟨Z2493,Z6749,Z2493,Z2493⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,Z7433,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1115,(R (R Z5281 u107 107) u117 117),Z1115,Z1115⟩,⟨Z1933,Z6044,Z1933,Z1933⟩,⟨Z2663,(R Z6829 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4359 u56 56) u120 120),Z7622,(R u1 Z392 1)⟩,⟨Z1377,Z5521,Z1377,Z1377⟩,⟨Z2078,(R Z6312 u28 28),Z2078,Z2078⟩,⟨(R u121 Z2954 121),Z6937,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z666,(R (R Z4633 u109 109) u117 117),(R Z7763 u28 28),Z666⟩,⟨(R u1 Z1666 1),(R Z5709 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6580,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3318,(R (R Z7097 u28 28) u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3712,(R Z7253 u28 28),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),Z5036,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1844,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1844,Z1844⟩,⟨(R u121 Z2541 121),Z6766,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z293,(R Z3939 u107 107),Z7490,Z293⟩,⟨(R u7 Z1146 7),(R Z5308 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1968,(R Z6120 u74 74),Z1968,Z1968⟩,⟨Z2700,Z6849,Z2700,Z2700⟩⟩,⟨⟨(R u12 Z500 12),(R Z4408 u117 117),(R Z7649 u28 28),(R u12 Z500 12)⟩,⟨Z1449,(R Z5553 u107 107),Z1449,Z1449⟩,⟨Z2157,Z6384,Z2157,Z2157⟩,⟨(R u57 Z3020 57),(R Z6993 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4710 u56 56) u117 117) u120 120),Z7825,(R u7 Z716 7)⟩,⟨Z1712,Z5736,Z1712,Z1712⟩,⟨(R u62 Z2351 62),Z6648,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3378,(R Z7143 u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,Z7279,(R u1 Z43 1)⟩,⟨Z1032,Z5220,Z1032,Z1032⟩,⟨Z1860,Z5902,Z1860,Z1860⟩,⟨Z2593,Z6789,Z2593,Z2593⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4112 u56 56) u120 120),(R Z7522 u28 28),(R u71 Z326 71)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5459,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u7 Z1995 7),Z6188,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2740 u61 61),Z6871,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u12 Z559 12),Z4506,Z7713,(R u12 Z559 12)⟩,⟨(R Z1497 u94 94),(R (R Z5578 u56 56) u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2207,(R Z6456 u28 28),Z2207,Z2207⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7047 u74 74),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z754,(R (R Z4934 u56 56) u120 120),Z754,Z754⟩,⟨Z1753,(R (R (R Z5765 u56 56) u109 109) u120 120),Z1753,Z1753⟩,⟨(R Z2396 u109 109),Z6712,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3470,(R Z7168 u74 74),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3806,Z7332,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1078,Z5261,Z1078,Z1078⟩,⟨Z1893,Z5980,Z1893,Z1893⟩,⟨Z2632,Z6810,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z342 7),Z4230,Z7586,(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5483 u109 109),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2035,Z6248,Z2035,Z2035⟩,⟨(R u63 Z2839 63),Z6901,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z626,(R (R Z4580 u56 56) u120 120),(R Z7744 u28 28),Z626⟩,⟨(R u96 Z1637 96),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u12 Z2252 12),Z6516,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u126 Z3198 126),(R Z7066 u74 74),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4971 u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1787,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1787,Z1787⟩,⟨Z2454,(R Z6733 u74 74),Z2454,Z2454⟩,⟨Z3589,Z7195,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R Z7238 u28 28),(R u1 Z15 1)⟩,⟨(R u90 Z908 90),(R (R Z5018 u56 56) u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1826,(R Z5826 u109 109),Z1826,Z1826⟩,⟨Z2499,Z6753,Z2499,Z2499⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3875,(R Z7446 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5287 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1952,Z6060,Z1952,Z1952⟩,⟨Z2668,Z6835,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z404 1),Z4374,Z7628,(R u1 Z404 1)⟩,⟨Z1386,(R (R Z5529 u56 56) u120 120),Z1386,Z1386⟩,⟨(R Z2082 u120 120),Z6328,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2958 121),Z6957,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z682,(R Z4642 u109 109),(R Z7768 u28 28),Z682⟩,⟨(R u1 Z1677 1),Z5715,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2294 u76 76),Z6596,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3322,(R Z7107 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,Z7258,(R u65 Z31 65)⟩,⟨(R u20 Z971 20),(R (R Z5044 u56 56) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1848,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1848,Z1848⟩,⟨(R Z2556 u117 117),Z6771,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z297,Z4064,Z7497,Z297⟩,⟨(R u71 Z1161 71),(R Z5422 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1973,(R Z6136 u74 74),Z1973,Z1973⟩,⟨(R (R Z2715 u84 84) u120 120),Z6857,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R Z540 u76 76),Z4470,Z7680,(R Z540 u76 76)⟩,⟨Z1459,(R Z5559 u109 109),Z1459,Z1459⟩,⟨Z2162,Z6408,Z2162,Z2162⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6999 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4722 u56 56) u120 120),Z7831,(R u7 Z723 7)⟩,⟨Z1734,(R (R Z5744 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u62 Z2360 62),Z6661,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3385,(R Z7152 u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,Z7287,(R u65 Z64 65)⟩,⟨Z1046,(R Z5226 u107 107),Z1046,Z1046⟩,⟨Z1864,Z5926,Z1864,Z1864⟩,⟨Z2605,Z6794,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z330 71),Z4196,Z7559,(R u71 Z330 71)⟩,⟨Z1235,Z5467,Z1235,Z1235⟩,⟨(R u71 Z2010 71),Z6200,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2777 62),Z6876,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4528,Z7725,(R (R u12 Z570 12) u28 28)⟩,⟨(R u62 Z1520 62),(R Z5654 u107 107),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2213,Z6472,Z2213,Z2213⟩,⟨(R Z3118 u122 122),(R Z7051 u74 74),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u12 Z776 12),Z4955,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1757,(R (R Z5771 u56 56) u120 120),Z1757,Z1757⟩,⟨(R u63 Z2407 63),Z6717,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3503,(R Z7172 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3830,(R Z7357 u28 28),(R u20 Z157 20)⟩,⟨Z1086,Z5266,Z1086,Z1086⟩,⟨Z1898,Z5996,Z1898,Z1898⟩,⟨Z2642,Z6815,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z362 71),Z4248,(R Z7591 u28 28),(R u71 Z362 71)⟩,⟨Z1341,Z5488,Z1341,Z1341⟩,⟨(R Z2053 u56 56),Z6264,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6911,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z646,(R Z4594 u107 107),(R Z7749 u28 28),Z646⟩,⟨(R u96 Z1642 96),(R (R (R Z5684 u56 56) u109 109) u120 120),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2256,Z6532,Z2256,Z2256⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z7072 u28 28) u74 74),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4977,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1792,(R (R Z5798 u107 107) u117 117),Z1792,Z1792⟩,⟨Z2472,(R Z6737 u74 74),Z2472,Z2472⟩,⟨Z3595,Z7200,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,Z7244,(R u65 Z19 65)⟩,⟨Z917,(R (R Z5025 u107 107) u117 117),Z917,Z917⟩,⟨Z1830,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z1830,Z1830⟩,⟨Z2503,Z6757,Z2503,Z2503⟩⟩,⟨⟨Z268,Z3879,(R Z7451 u28 28),Z268⟩,⟨Z1129,(R Z5294 u117 117),Z1129,Z1129⟩,⟨Z1956,Z6080,Z1956,Z1956⟩,⟨(R u20 Z2675 20),(R Z6840 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u65 Z428 65),Z4382,(R Z7633 u28 28),(R u65 Z428 65)⟩,⟨Z1391,(R (R Z5539 u56 56) u120 120),Z1391,Z1391⟩,⟨(R u57 Z2091 57),Z6352,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2962 121),Z6969,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4662 u56 56) u120 120),Z7801,(R Z702 u94 94)⟩,⟨(R u65 Z1694 65),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2310,Z6616,Z2310,Z2310⟩,⟨Z3328,(R Z7126 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3735,Z7267,Z35⟩,⟨(R u20 Z977 20),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1852,(R (R Z5866 u56 56) u120 120),Z1852,Z1852⟩,⟨Z2581,Z6777,Z2581,Z2581⟩⟩,⟨⟨(R u7 Z317 7),Z4078,Z7501,(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z5426,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1977,(R Z6152 u74 74),Z1977,Z1977⟩,⟨Z2723,Z6861,Z2723,Z2723⟩⟩,⟨⟨(R Z545 u107 107),(R Z4480 u107 107),(R Z7690 u28 28),(R Z545 u107 107)⟩,⟨(R Z1470 u61 61),(R (R (R Z5563 u56 56) u109 109) u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2185 u74 74) u122 122),Z6424,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u121 Z3046 121),(R Z7037 u74 74),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4925,Z7840,(R u71 Z739 71)⟩,⟨Z1740,(R (R Z5753 u107 107) u109 109),Z1740,Z1740⟩,⟨(R u62 Z2367 62),Z6680,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3415,(R Z7156 u74 74),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3778,Z7294,(R u65 Z71 65)⟩,⟨Z1054,(R Z5231 u117 117),Z1054,Z1054⟩,⟨Z1869,Z5950,Z1869,Z1869⟩,⟨(R Z2611 u122 122),Z6801,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z334,Z4212,Z7567,Z334⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5473 u107 107) u109 109),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u71 Z2018 71),Z6216,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2790 62),Z6881,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z606,Z4548,(R Z7734 u28 28),Z606⟩,⟨(R u63 Z1569 63),Z5665,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2244,Z6488,Z2244,Z2244⟩,⟨(R Z3123 u122 122),(R Z7056 u74 74),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u96 Z798 96),Z4961,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1761,(R Z5779 u117 117),Z1761,Z1761⟩,⟨(R u63 Z2417 63),(R Z6721 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3522,Z7179,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3854,Z7367,(R Z189 u76 76)⟩,⟨Z1102,Z5272,Z1102,Z1102⟩,⟨(R (R Z1922 u109 109) u117 117),Z6012,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2648,(R Z6819 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z366 71),Z4332,(R Z7595 u28 28),(R u71 Z366 71)⟩,⟨Z1361,Z5492,Z1361,Z1361⟩,⟨Z2057,Z6281,Z2057,Z2057⟩,⟨(R (R Z2876 u120 120) u127 127),Z6919,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4608 u107 107) u117 117),(R Z7753 u28 28),(R Z651 u109 109)⟩,⟨(R u96 Z1652 96),Z5693,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u12 Z2260 12),(R Z6552 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u63 Z3231 63),(R Z7078 u74 74),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4994 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,(R Z5805 u107 107),Z1814,Z1814⟩,⟨Z2481,(R Z6741 u74 74),Z2481,Z2481⟩,⟨Z3610,Z7212,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R Z7249 u28 28),(R u65 Z23 65)⟩,⟨Z943,(R Z5031 u109 109),Z943,Z943⟩,⟨Z1835,Z5841,Z1835,Z1835⟩,⟨(R u57 Z2509 57),Z6761,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z287,Z3883,Z7472,Z287⟩,⟨(R u7 Z1139 7),(R (R Z5300 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1962,Z6100,Z1962,Z1962⟩,⟨(R u20 Z2682 20),(R Z6844 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u12 Z453 12),Z4398,(R Z7643 u28 28),(R u12 Z453 12)⟩,⟨(R u90 Z1424 90),(R (R Z5548 u56 56) u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6368,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6978,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4684 u56 56) u120 120),Z7818,(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z5729 u56 56) u109 109) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2319 u61 61),Z6632,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3341,(R (R Z7133 u28 28) u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,Z7274,(R u1 Z39 1)⟩,⟨(R u20 Z986 20),Z5211,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1856,Z5886,Z1856,Z1856⟩,⟨Z2586,(R Z6783 u28 28),Z2586,Z2586⟩⟩,⟨⟨(R u71 Z321 71),Z4102,Z7515,(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),Z5443,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1987 7),Z6172,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2731,Z6866,Z2731,Z2731⟩⟩,⟨⟨(R u12 Z551 12),Z4494,Z7698,(R u12 Z551 12)⟩,⟨Z1485,Z5570,Z1485,Z1485⟩,⟨Z2194,Z6440,Z2194,Z2194⟩,⟨Z3071,(R Z7042 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z746 71),(R Z4929 u109 109),Z7848,(R u71 Z746 71)⟩,⟨Z1746,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1746,Z1746⟩,⟨(R u126 Z2390 126),Z6696,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3439,(R Z7162 u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3789,Z7303,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5249 u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1876,Z5964,Z1876,Z1876⟩,⟨Z2620,Z6805,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z338 7),(R Z4220 u107 107),(R Z7578 u28 28),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R (R Z5477 u107 107) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2023 71),Z6236,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2818 126),(R Z6889 u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z620,Z4570,(R Z7739 u28 28),Z620⟩,⟨(R u96 Z1582 96),(R (R Z5672 u107 107) u109 109),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2248,Z6500,Z2248,Z2248⟩,⟨(R u62 Z3193 62),(R Z7061 u74 74),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z811,Z4967,Z811,Z811⟩,⟨Z1765,(R (R Z5786 u56 56) u120 120),Z1765,Z1765⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6727,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3550,Z7188,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3861,Z7409,(R (R Z193 u76 76) u84 84)⟩,⟨Z1108,(R (R Z5277 u107 107) u109 109),Z1108,Z1108⟩,⟨Z1926,Z6028,Z1926,Z1926⟩,⟨Z2658,Z6825,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z370 71),Z4350,Z7613,(R u71 Z370 71)⟩,⟨Z1372,(R Z5499 u117 117),Z1372,Z1372⟩,⟨Z2069,Z6296,Z2069,Z2069⟩,⟨(R u57 Z2940 57),Z6928,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z656,(R Z4614 u107 107),(R Z7759 u28 28),Z656⟩,⟨(R u96 (R Z1656 u94 94) 96),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2280,(R Z6564 u28 28),Z2280,Z2280⟩,⟨(R u126 Z3302 126),(R Z7084 u74 74),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z856 65),Z5002,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,(R (R Z5812 u107 107) u117 117),Z1818,Z1818⟩,⟨Z2487,(R Z6745 u74 74),Z2487,Z2487⟩,⟨Z3633,Z7222,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,Z7232,(R u1 Z5 1)⟩,⟨Z897,Z5014,Z897,Z897⟩,⟨Z1823,(R (R (R Z5820 u56 56) u109 109) u120 120),Z1823,Z1823⟩,⟨Z2495,Z6750,Z2495,Z2495⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,Z7442,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1118,Z1118⟩,⟨Z1937,Z6048,Z1937,Z1937⟩,⟨Z2664,Z6832,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4360 u56 56) u120 120),Z7623,(R u1 Z398 1)⟩,⟨Z1378,(R Z5523 u107 107),Z1378,Z1378⟩,⟨(R Z2079 u120 120),Z6316,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2955 121),Z6942,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z667,(R (R Z4636 u109 109) u117 117),(R Z7764 u28 28),Z667⟩,⟨(R u1 Z1672 1),Z5710,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6584,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3319,(R Z7100 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R Z7254 u28 28),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R Z5038 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1845,(R Z5848 u117 117),Z1845,Z1845⟩,⟨(R u121 Z2542 121),Z6767,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z294,(R (R Z3963 u56 56) u120 120),(R Z7491 u28 28),Z294⟩,⟨(R u7 Z1148 7),(R (R Z5310 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1969,(R Z6124 u74 74),Z1969,Z1969⟩,⟨Z2706,Z6852,Z2706,Z2706⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4411 u56 56) u120 120),(R Z7650 u28 28),(R u12 Z503 12)⟩,⟨Z1450,(R (R Z5555 u107 107) u117 117),Z1450,Z1450⟩,⟨Z2159,Z6392,Z2159,Z2159⟩,⟨(R u57 Z3021 57),(R Z6995 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4711 u56 56) u117 117) u120 120),Z7827,(R u7 Z719 7)⟩,⟨Z1723,(R Z5739 u117 117),Z1723,Z1723⟩,⟨(R u62 Z2354 62),Z6652,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3380,(R Z7145 u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,Z7280,(R u1 Z44 1)⟩,⟨Z1034,Z5223,Z1034,Z1034⟩,⟨Z1861,Z5906,Z1861,Z1861⟩,⟨Z2598,Z6790,Z2598,Z2598⟩⟩,⟨⟨(R u71 Z327 71),Z4114,(R Z7526 u28 28),(R u71 Z327 71)⟩,⟨(R u96 Z1210 96),(R Z5460 u117 117),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u7 Z1996 7),Z6192,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2741 u61 61),Z6872,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u12 Z561 12),Z4514,Z7714,(R u12 Z561 12)⟩,⟨(R Z1498 u94 94),(R (R (R Z5581 u56 56) u117 117) u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2209,Z6460,Z2209,Z2209⟩,⟨Z3107,(R Z7048 u74 74),Z3107,Z3107⟩⟩,⟨⟨Z758,Z4935,Z758,Z758⟩,⟨Z1754,(R Z5766 u109 109),Z1754,Z1754⟩,⟨Z2401,(R Z6713 u74 74),Z2401,Z2401⟩,⟨Z3471,(R Z7169 u74 74),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3808,(R Z7333 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,Z5262,Z1079,Z1079⟩,⟨Z1894,Z5984,Z1894,Z1894⟩,⟨Z2633,Z6811,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z343 7),(R Z4240 u117 117),(R Z7588 u28 28),(R u7 Z343 7)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R Z5484 u109 109) u117 117),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2041,Z6252,Z2041,Z2041⟩,⟨(R u63 Z2840 63),Z6905,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z628,Z4582,(R Z7745 u28 28),Z628⟩,⟨(R u96 Z1638 96),(R Z5678 u107 107),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2253,Z6520,Z2253,Z2253⟩,⟨(R u126 Z3201 126),(R Z7067 u74 74),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z827 1),Z4973,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1788,(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),Z1788,Z1788⟩,⟨Z2459,(R Z6734 u74 74),Z2459,Z2459⟩,⟨Z3591,Z7197,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,Z7240,(R u1 Z16 1)⟩,⟨Z909,Z5019,Z909,Z909⟩,⟨Z1827,(R (R Z5828 u109 109) u117 117),Z1827,Z1827⟩,⟨Z2500,(R Z6754 u28 28),Z2500,Z2500⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3876,(R Z7448 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5288 u109 109) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1953,Z6068,Z1953,Z1953⟩,⟨Z2669,Z6836,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z405 1),Z4376,Z7630,(R u1 Z405 1)⟩,⟨Z1388,(R Z5534 u109 109),Z1388,Z1388⟩,⟨Z2083,Z6332,Z2083,Z2083⟩,⟨(R u121 Z2959 121),Z6959,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z693,(R Z4644 u109 109),Z7792,Z693⟩,⟨(R u1 Z1678 1),(R Z5718 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2297,Z6600,Z2297,Z2297⟩,⟨Z3324,(R (R Z7108 u28 28) u74 74),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,Z7262,(R u65 Z32 65)⟩,⟨(R u20 Z973 20),Z5045,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1849,(R (R Z5860 u56 56) u120 120),Z1849,Z1849⟩,⟨Z2560,Z6772,Z2560,Z2560⟩⟩,⟨⟨Z298,Z4073,Z7498,Z298⟩,⟨(R u71 Z1163 71),(R Z5423 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1974,(R Z6140 u74 74),Z1974,Z1974⟩,⟨(R (R Z2717 u84 84) u120 120),Z6858,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4472,Z7683,(R (R Z541 u76 76) u107 107)⟩,⟨Z1461,(R Z5560 u109 109),Z1461,Z1461⟩,⟨Z2164,(R Z6412 u28 28),Z2164,Z2164⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7018,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4723 u56 56) u120 120),Z7832,(R u7 Z725 7)⟩,⟨Z1735,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1735,Z1735⟩,⟨(R u62 Z2362 62),Z6664,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3386,(R Z7153 u74 74),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,Z7288,(R u65 Z65 65)⟩,⟨Z1047,(R Z5227 u109 109),Z1047,Z1047⟩,⟨Z1866,Z5930,Z1866,Z1866⟩,⟨(R Z2607 u122 122),Z6795,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 Z331 71),Z4197,Z7562,(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),Z5468,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2012 71),Z6204,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2780 62),Z6878,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4540 u117 117),Z7727,(R (R u12 Z572 12) u28 28)⟩,⟨Z1553,(R Z5655 u109 109),Z1553,Z1553⟩,⟨Z2214,Z6476,Z2214,Z2214⟩,⟨(R Z3119 u122 122),(R Z7052 u74 74),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z782 u32 32),Z4956,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1758,Z5772,Z1758,Z1758⟩,⟨(R u63 Z2411 63),Z6718,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3505,Z7173,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3833,(R Z7358 u28 28),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1088,(R Z5268 u107 107),Z1088,Z1088⟩,⟨(R Z1919 u109 109),Z6000,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2645,Z6816,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z363 71),Z4316,(R Z7592 u28 28),(R u71 Z363 71)⟩,⟨Z1353,Z5489,Z1353,Z1353⟩,⟨(R Z2054 u56 56),Z6268,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6912,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z647 u109 109),(R Z4595 u107 107),(R Z7750 u28 28),(R Z647 u109 109)⟩,⟨(R u96 Z1649 96),(R Z5689 u117 117),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u12 Z2257 12),(R Z6536 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u63 Z3228 63),(R Z7073 u74 74),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u65 Z843 65),Z4991,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1794,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1794,Z1794⟩,⟨(R Z2475 u64 64),(R (R Z6738 u28 28) u74 74),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3596,(R Z7205 u28 28),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,Z7245,(R u65 Z20 65)⟩,⟨(R u20 Z921 20),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1831,(R (R Z5833 u109 109) u117 117),Z1831,Z1831⟩,⟨Z2504,Z6758,Z2504,Z2504⟩⟩,⟨⟨Z269,Z3880,(R Z7452 u28 28),Z269⟩,⟨(R u7 Z1132 7),(R (R Z5295 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1957,Z6084,Z1957,Z1957⟩,⟨(R u20 Z2676 20),(R Z6841 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4386 u107 107),Z7634,(R u65 Z430 65)⟩,⟨Z1392,Z5540,Z1392,Z1392⟩,⟨(R u57 Z2095 57),Z6356,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),Z6971,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z4663 u56 56) u120 120),Z7808,(R (R Z703 u74 74) u94 94)⟩,⟨(R u65 Z1695 65),(R Z5723 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2313,Z6617,Z2313,Z2313⟩,⟨Z3333,(R (R Z7128 u28 28) u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,Z7268,(R u1 Z36 1)⟩,⟨(R u20 Z980 20),(R Z5052 u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1853,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1853,Z1853⟩,⟨Z2582,Z6779,Z2582,Z2582⟩⟩,⟨⟨(R u71 Z318 71),Z4080,Z7508,(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5427 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1981 7),(R Z6157 u74 74),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2725,Z6863,Z2725,Z2725⟩⟩,⟨⟨(R u12 Z547 12),(R Z4482 u109 109),(R Z7693 u28 28),(R u12 Z547 12)⟩,⟨(R Z1472 u61 61),(R Z5564 u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2186 u74 74) u122 122),Z6428,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u121 Z3048 121),(R Z7038 u74 74),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z740 71),Z4926,Z7841,(R u71 Z740 71)⟩,⟨Z1741,(R Z5754 u107 107),Z1741,Z1741⟩,⟨(R u62 Z2368 62),Z6684,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3425,(R Z7159 u74 74),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z88,Z3780,Z7295,Z88⟩,⟨Z1070,(R (R Z5232 u56 56) u120 120),Z1070,Z1070⟩,⟨Z1870,Z5956,Z1870,Z1870⟩,⟨(R Z2612 u122 122),Z6802,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z4214,(R Z7568 u28 28),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5474 u107 107),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u71 Z2019 71),Z6224,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2792 62),Z6883,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z609,(R Z4554 u107 107),(R Z7735 u28 28),Z609⟩,⟨(R Z1574 u32 32),(R Z5668 u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2245,Z6489,Z2245,Z2245⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7057 u74 74),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u96 Z800 96),(R Z4962 u117 117),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1762,(R (R Z5780 u56 56) u120 120),Z1762,Z1762⟩,⟨Z2423,Z6723,Z2423,Z2423⟩,⟨Z3524,Z7180,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3858,Z7398,(R Z190 u84 84)⟩,⟨Z1103,(R Z5273 u117 117),Z1103,Z1103⟩,⟨(R (R Z1923 u109 109) u117 117),Z6016,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2649,Z6820,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z367 71),(R Z4334 u107 107),(R Z7596 u28 28),(R u71 Z367 71)⟩,⟨(R Z1363 u28 28),(R Z5495 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2058,Z6284,Z2058,Z2058⟩,⟨(R (R Z2877 u117 117) u127 127),Z6920,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z652,(R (R (R Z4609 u56 56) u107 107) u120 120),(R Z7754 u28 28),Z652⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5695 u56 56) u120 120),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u12 Z2261 12),(R Z6556 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7079 u74 74),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4995,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1815 u107 107),(R (R Z5807 u107 107) u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2482,(R Z6742 u74 74),Z2482,Z2482⟩,⟨Z3613,(R Z7217 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R Z7250 u28 28),(R u65 Z24 65)⟩,⟨Z958,(R (R Z5032 u109 109) u117 117),Z958,Z958⟩,⟨Z1836,(R Z5843 u117 117),Z1836,Z1836⟩,⟨(R u57 Z2512 57),Z6762,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z288,Z3884,Z7479,Z288⟩,⟨(R u7 Z1141 7),Z5301,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1963,(R Z6104 u74 74),Z1963,Z1963⟩,⟨(R u20 Z2686 20),(R Z6845 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R Z465 u26 26),Z4402,(R Z7645 u28 28),(R Z465 u26 26)⟩,⟨(R u96 Z1427 96),Z5549,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2136,Z6372,Z2136,Z2136⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6980,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z710 7),Z4686,Z7820,(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R Z5730 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2320 u61 61),Z6636,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3372,(R (R Z7134 u28 28) u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3753,Z7275,(R u1 Z40 1)⟩,⟨(R u20 Z989 20),Z5212,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1857,Z5890,Z1857,Z1857⟩,⟨Z2587,Z6785,Z2587,Z2587⟩⟩,⟨⟨(R u71 Z322 71),(R Z4105 u117 117),Z7516,(R u71 Z322 71)⟩,⟨Z1182,(R (R Z5451 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u7 Z1990 7),Z6176,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2732,Z6867,Z2732,Z2732⟩⟩,⟨⟨(R u12 Z553 12),(R Z4498 u117 117),Z7703,(R u12 Z553 12)⟩,⟨Z1487,(R (R Z5574 u56 56) u120 120),Z1487,Z1487⟩,⟨Z2196,Z6444,Z2196,Z2196⟩,⟨(R Z3092 u64 64),(R (R Z7043 u28 28) u74 74),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z748 71),Z4930,Z7849,(R u71 Z748 71)⟩,⟨Z1749,(R Z5759 u107 107),Z1749,Z1749⟩,⟨(R u126 Z2391 126),Z6700,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3443,(R Z7163 u74 74),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3801,Z7304,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1075 u117 117),(R Z5254 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1879,Z5968,Z1879,Z1879⟩,⟨Z2623,Z6806,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z339 7),(R Z4224 u109 109),Z7581,(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5478 u56 56) u107 107) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2024,Z6240,Z2024,Z2024⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6891 u28 28) u74 74),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z621,(R Z4576 u117 117),(R Z7740 u28 28),Z621⟩,⟨(R u96 Z1584 96),(R Z5673 u107 107),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u12 Z2249 12),Z6504,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7063 u74 74),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4968,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1770,(R (R Z5789 u107 107) u109 109),Z1770,Z1770⟩,⟨(R (R Z2451 u109 109) u127 127),Z6729,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3572,Z7191,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z194,Z3862,Z7412,Z194⟩,⟨Z1109,(R Z5278 u107 107),Z1109,Z1109⟩,⟨Z1927,(R Z6032 u74 74),Z1927,Z1927⟩,⟨Z2660,Z6826,Z2660,Z2660⟩⟩,⟨⟨Z386,(R Z4354 u117 117),Z7614,Z386⟩,⟨Z1373,(R (R Z5500 u56 56) u120 120),Z1373,Z1373⟩,⟨Z2071,Z6300,Z2071,Z2071⟩,⟨(R u57 Z2945 57),Z6929,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z657,(R Z4616 u107 107),(R Z7760 u28 28),Z657⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z5703 u117 117),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2282,(R Z6568 u28 28),Z2282,Z2282⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7088 u74 74),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z859,Z5005,Z859,Z859⟩,⟨Z1819,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1819,Z1819⟩,⟨Z2488,(R Z6746 u74 74),Z2488,Z2488⟩,⟨Z3635,Z7223,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3656,Z7234,(R u1 Z7 1)⟩,⟨(R u90 Z899 90),Z5016,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1824,(R Z5821 u109 109),Z1824,Z1824⟩,⟨Z2497,Z6751,Z2497,Z2497⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3873,(R Z7444 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,(R Z5283 u107 107),Z1121,Z1121⟩,⟨Z1945,Z6052,Z1945,Z1945⟩,⟨Z2665,Z6833,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z401 1),Z4362,Z7625,(R u1 Z401 1)⟩,⟨Z1379,(R Z5524 u109 109),Z1379,Z1379⟩,⟨(R Z2080 u120 120),Z6320,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2956 121),Z6955,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z669,(R (R (R Z4639 u56 56) u109 109) u120 120),(R Z7766 u28 28),Z669⟩,⟨(R u1 Z1674 1),(R Z5713 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6588,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3320,(R Z7102 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3715,(R Z7255 u28 28),(R u65 Z29 65)⟩,⟨(R Z968 u84 84),(R (R Z5039 u56 56) u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1846,(R (R Z5850 u56 56) u120 120),Z1846,Z1846⟩,⟨(R u121 Z2547 121),(R Z6769 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z295,Z4056,Z7494,Z295⟩,⟨(R u7 Z1149 7),Z5419,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1971,(R Z6128 u74 74),Z1971,Z1971⟩,⟨(R Z2713 u120 120),Z6854,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z519,(R (R Z4412 u56 56) u120 120),Z7654,Z519⟩,⟨Z1455,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1455,Z1455⟩,⟨Z2160,Z6400,Z2160,Z2160⟩,⟨(R u57 Z3022 57),(R Z6996 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4712 u56 56) u117 117) u120 120),Z7828,(R u7 Z720 7)⟩,⟨Z1726,(R (R Z5740 u56 56) u120 120),Z1726,Z1726⟩,⟨(R u62 Z2356 62),Z6656,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3382,(R Z7148 u74 74),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,Z7283,(R u1 Z45 1)⟩,⟨Z1038,Z5224,Z1038,Z1038⟩,⟨Z1862,Z5910,Z1862,Z1862⟩,⟨Z2599,Z6791,Z2599,Z2599⟩⟩,⟨⟨(R u71 Z328 71),Z4116,(R Z7528 u28 28),(R u71 Z328 71)⟩,⟨(R u96 Z1222 96),(R (R Z5461 u56 56) u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u7 Z1997 7),(R Z6193 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2744 u61 61),Z6874,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4518 u107 107),Z7716,(R u12 Z564 12)⟩,⟨(R u62 Z1509 62),(R Z5582 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2210,Z6464,Z2210,Z2210⟩,⟨Z3116,(R Z7049 u74 74),Z3116,Z3116⟩⟩,⟨⟨(R u12 Z771 12),Z4952,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1755,Z5768,Z1755,Z1755⟩,⟨Z2402,Z6714,Z2402,Z2402⟩,⟨Z3475,(R Z7170 u74 74),Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z141,Z3823,(R Z7343 u28 28),Z141⟩,⟨Z1080,(R Z5264 u117 117),Z1080,Z1080⟩,⟨Z1895,Z5988,Z1895,Z1895⟩,⟨Z2634,Z6813,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4243 u56 56) u120 120),(R Z7589 u28 28),(R u7 Z344 7)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R Z5485 u56 56) u109 109) u120 120),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2048,(R Z6256 u28 28),Z2048,Z2048⟩,⟨(R u63 Z2842 63),(R Z6907 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z631,(R (R Z4590 u107 107) u109 109),(R Z7746 u28 28),Z631⟩,⟨(R u96 Z1639 96),(R Z5680 u109 109),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2254,Z6524,Z2254,Z2254⟩,⟨(R u126 Z3202 126),(R Z7070 u74 74),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z828 1),(R Z4975 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1790,(R (R Z5794 u107 107) u109 109),Z1790,Z1790⟩,⟨Z2461,(R Z6735 u74 74),Z2461,Z2461⟩,⟨Z3593,Z7198,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3666,Z7241,(R u1 Z17 1)⟩,⟨(R u90 Z910 90),(R (R Z5021 u107 107) u109 109),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1828,(R (R (R Z5829 u56 56) u109 109) u120 120),Z1828,Z1828⟩,⟨Z2501,Z6755,Z2501,Z2501⟩⟩,⟨⟨Z247,Z3877,(R Z7449 u28 28),Z247⟩,⟨(R Z1127 u94 94),(R (R (R Z5289 u56 56) u109 109) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1954,Z6072,Z1954,Z1954⟩,⟨(R u20 Z2670 20),Z6837,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u65 Z424 65),Z4378,Z7631,(R u65 Z424 65)⟩,⟨Z1389,Z5537,Z1389,Z1389⟩,⟨(R u57 Z2086 57),Z6340,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2960 121),Z6960,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4654,Z7798,(R (R Z699 u74 74) u94 94)⟩,⟨(R u65 Z1689 65),(R Z5719 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2304,Z6604,Z2304,Z2304⟩,⟨Z3325,(R Z7114 u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,Z7265,(R u65 Z33 65)⟩,⟨(R u20 Z974 20),(R Z5047 u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1850,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1850,Z1850⟩,⟨Z2572,Z6774,Z2572,Z2572⟩⟩,⟨⟨(R u7 Z305 7),Z4074,Z7499,(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),Z5424,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1975,(R Z6144 u74 74),Z1975,Z1975⟩,⟨(R (R Z2718 u84 84) u120 120),Z6859,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4474,Z7685,(R (R Z543 u76 76) u107 107)⟩,⟨Z1464,(R Z5561 u109 109),Z1464,Z1464⟩,⟨Z2173,Z6416,Z2173,Z2173⟩,⟨(R u57 Z3033 57),Z7029,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4724 u56 56) u120 120),Z7834,(R u71 Z733 71)⟩,⟨Z1736,(R Z5748 u117 117),Z1736,Z1736⟩,⟨(R u62 Z2364 62),Z6668,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3388,(R Z7154 u74 74),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3775,Z7289,(R u65 Z67 65)⟩,⟨Z1049,Z5228,Z1049,Z1049⟩,⟨Z1867,Z5934,Z1867,Z1867⟩,⟨(R Z2608 u122 122),(R Z6796 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z4208,Z7564,(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5469 u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u71 Z2013 71),Z6208,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2781 62),Z6879,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z599,(R (R Z4542 u56 56) u120 120),Z7728,Z599⟩,⟨(R u63 Z1566 63),(R (R Z5660 u56 56) u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2242,Z6480,Z2242,Z2242⟩,⟨(R Z3120 u122 122),(R Z7053 u74 74),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u96 Z787 96),(R Z4958 u109 109),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1759,(R (R Z5776 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u63 Z2413 63),Z6719,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3519,Z7176,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3835,(R Z7359 u28 28),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1098,(R Z5269 u109 109),Z1098,Z1098⟩,⟨(R Z1920 u117 117),Z6004,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2646,Z6817,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z364 71),Z4322,(R Z7593 u28 28),(R u71 Z364 71)⟩,⟨Z1355,(R Z5490 u117 117),Z1355,Z1355⟩,⟨(R Z2055 u56 56),Z6272,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6913,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R Z649 u109 109),(R Z4598 u107 107),(R Z7751 u28 28),(R Z649 u109 109)⟩,⟨(R u96 Z1650 96),(R (R Z5690 u56 56) u120 120),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u12 Z2258 12),(R Z6544 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u63 Z3229 63),(R Z7074 u74 74),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u65 Z845 65),Z4992,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,(R Z5800 u107 107),Z1797,Z1797⟩,⟨(R Z2477 u64 64),(R Z6739 u74 74),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3608,Z7210,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,Z7246,(R u65 Z21 65)⟩,⟨(R u20 Z922 20),(R Z5027 u107 107),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1833,(R (R (R Z5835 u56 56) u109 109) u120 120),Z1833,Z1833⟩,⟨Z2505,Z6759,Z2505,Z2505⟩⟩,⟨⟨Z270,Z3881,Z7466,Z270⟩,⟨(R u7 Z1135 7),Z5296,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1960,Z6089,Z1960,Z1960⟩,⟨Z2680,(R Z6842 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z431 65),(R Z4390 u109 109),Z7639,(R u65 Z431 65)⟩,⟨Z1393,(R Z5543 u109 109),Z1393,Z1393⟩,⟨(R u121 Z2117 121),Z6360,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6972 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z4682 u56 56) u120 120),Z7810,(R (R Z704 u74 74) u94 94)⟩,⟨(R u65 Z1698 65),(R Z5725 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2316 u61 61),Z6620,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3337,(R (R Z7130 u28 28) u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3738,Z7270,(R u1 Z37 1)⟩,⟨(R u20 Z982 20),(R (R Z5054 u56 56) u120 120),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1854,Z5874,Z1854,Z1854⟩,⟨Z2584,Z6780,Z2584,Z2584⟩⟩,⟨⟨(R u71 Z319 71),(R Z4086 u107 107),Z7510,(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R (R Z5428 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1984 7),(R Z6160 u74 74),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2726,Z6864,Z2726,Z2726⟩⟩,⟨⟨(R u12 Z548 12),(R Z4484 u109 109),(R Z7695 u28 28),(R u12 Z548 12)⟩,⟨(R Z1473 u61 61),Z5566,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2187 u74 74) u122 122),Z6432,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u121 Z3059 121),(R Z7040 u74 74),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4927,Z7844,(R u71 Z742 71)⟩,⟨Z1743,(R Z5755 u107 107),Z1743,Z1743⟩,⟨(R u126 Z2386 126),Z6688,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3430,(R Z7160 u74 74),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3782,(R Z7297 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u117 117),Z5233,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1871,(R Z5957 u74 74),Z1871,Z1871⟩,⟨Z2613,Z6803,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z336 7),Z4216,Z7569,(R u7 Z336 7)⟩,⟨(R u121 Z1274 121),(R Z5475 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2021 71),Z6228,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2815 126),(R Z6884 u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z615,(R Z4560 u109 109),(R Z7737 u28 28),Z615⟩,⟨(R u96 Z1580 96),(R (R Z5669 u56 56) u120 120),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u12 Z2246 12),Z6492,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u62 Z3191 62),(R (R Z7058 u28 28) u74 74),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4963 u56 56) u120 120),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1763,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1763,Z1763⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6724,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3528,Z7183,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3859,Z7400,(R (R Z191 u76 76) u84 84)⟩,⟨Z1105,(R (R Z5274 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1924,Z6020,Z1924,Z1924⟩,⟨Z2651,Z6822,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z368 71),(R Z4340 u109 109),Z7603,(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),(R (R Z5496 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2061,Z6288,Z2061,Z2061⟩,⟨(R u57 Z2936 57),(R Z6922 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z653,(R (R (R Z4610 u56 56) u107 107) u120 120),(R Z7756 u28 28),Z653⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5696,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u12 Z2262 12),(R Z6557 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7080 u74 74),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4999 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1816 u107 107),(R (R (R Z5808 u56 56) u107 107) u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2484,(R Z6743 u74 74),Z2484,Z2484⟩,⟨Z3620,Z7219,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R Z7251 u28 28),(R u65 Z25 65)⟩,⟨Z961,(R (R (R Z5033 u56 56) u109 109) u120 120),Z961,Z961⟩,⟨Z1837,(R (R Z5844 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u57 Z2518 57),Z6763,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z289,Z3885,Z7484,Z289⟩,⟨(R u7 Z1143 7),(R (R Z5304 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1965,(R Z6108 u74 74),Z1965,Z1965⟩,⟨Z2694,(R Z6846 u28 28),Z2694,Z2694⟩⟩,⟨⟨Z493,(R Z4405 u117 117),(R Z7646 u28 28),Z493⟩,⟨(R u96 (R u90 Z1433 90) 96),(R (R Z5551 u107 107) u109 109),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2147,Z6376,Z2147,Z2147⟩,⟨Z3018,Z6988,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z713 7),(R Z4696 u117 117),Z7822,(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),(R Z5734 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2321 u61 61),Z6640,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3373,(R (R Z7135 u28 28) u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3754,Z7276,(R u1 Z41 1)⟩,⟨Z1023,(R Z5214 u109 109),Z1023,Z1023⟩,⟨Z1858,Z5894,Z1858,Z1858⟩,⟨Z2589,Z6786,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z324 71),(R Z4108 u117 117),Z7518,(R u71 Z324 71)⟩,⟨(R u20 Z1183 20),Z5452,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u7 Z1992 7),Z6180,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2735,Z6869,Z2735,Z2735⟩⟩,⟨⟨(R u12 Z555 12),(R Z4500 u117 117),Z7705,(R u12 Z555 12)⟩,⟨(R Z1495 u94 94),Z5575,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2198,Z6448,Z2198,Z2198⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7044 u74 74),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),Z4931,Z7851,(R u71 Z749 71)⟩,⟨Z1750,(R Z5761 u109 109),Z1750,Z1750⟩,⟨(R u126 Z2393 126),Z6704,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3446,(R Z7165 u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3803,Z7320,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R (R Z5255 u56 56) u120 120),Z1076,Z1076⟩,⟨Z1885,Z5972,Z1885,Z1885⟩,⟨Z2629,Z6807,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z340 7),Z4226,Z7584,(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),(R Z5479 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2030,Z6244,Z2030,Z2030⟩,⟨Z2825,(R Z6892 u74 74),Z2825,Z2825⟩⟩,⟨⟨Z623,(R (R Z4578 u56 56) u120 120),(R Z7742 u28 28),Z623⟩,⟨(R u96 Z1585 96),(R Z5674 u107 107),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2250,Z6508,Z2250,Z2250⟩,⟨(R u126 Z3195 126),(R Z7064 u74 74),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z817 1),Z4969,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,(R (R Z5790 u107 107) u109 109),Z1773,Z1773⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6731 u74 74),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3575,(R Z7192 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3863,(R Z7413 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1112,(R Z5279 u107 107),Z1112,Z1112⟩,⟨Z1928,Z6036,Z1928,Z1928⟩,⟨Z2661,Z6827,Z2661,Z2661⟩⟩,⟨⟨Z387,(R Z4356 u117 117),Z7615,Z387⟩,⟨Z1374,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1374,Z1374⟩,⟨Z2074,Z6304,Z2074,Z2074⟩,⟨(R u57 Z2947 57),Z6934,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z663,(R Z4624 u109 109),(R Z7761 u28 28),Z663⟩,⟨Z1659,(R (R Z5705 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2285,Z6572,Z2285,Z2285⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7095 u74 74),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z864,(R Z5008 u117 117),Z864,Z864⟩,⟨Z1820,(R Z5817 u109 109),Z1820,Z1820⟩,⟨Z2489,(R Z6747 u74 74),Z2489,Z2489⟩,⟨Z3642,Z7224,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3661,Z7237,(R u1 Z11 1)⟩,⟨(R u90 Z907 90),(R Z5017 u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1825,(R (R (R Z5825 u56 56) u109 109) u120 120),Z1825,Z1825⟩,⟨Z2498,Z6752,Z2498,Z2498⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3874,(R Z7445 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5285 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1951,Z6056,Z1951,Z1951⟩,⟨Z2666,Z6834,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z402 1),Z4364,Z7627,(R u1 Z402 1)⟩,⟨Z1384,Z5527,Z1384,Z1384⟩,⟨(R Z2081 u120 120),Z6324,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2957 121),Z6956,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z680,(R (R (R Z4640 u56 56) u109 109) u120 120),(R Z7767 u28 28),Z680⟩,⟨(R u1 Z1675 1),(R (R Z5714 u56 56) u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6592,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3321,(R Z7105 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R Z7256 u28 28),(R u65 Z30 65)⟩,⟨Z969,Z5040,Z969,Z969⟩,⟨Z1847,(R (R Z5854 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u121 Z2548 121),Z6770,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z296,Z4062,Z7496,Z296⟩,⟨(R u71 Z1158 71),Z5420,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1972,(R (R Z6132 u28 28) u74 74),Z1972,Z1972⟩,⟨(R (R Z2714 u84 84) u120 120),Z6856,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z531,Z4416,Z7669,Z531⟩,⟨Z1458,(R Z5557 u107 107),Z1458,Z1458⟩,⟨Z2161,Z6404,Z2161,Z2161⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6998 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4716 u117 117),Z7830,(R u7 Z722 7)⟩,⟨Z1729,Z5741,Z1729,Z1729⟩,⟨(R u62 Z2358 62),Z6660,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3384,(R Z7150 u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,Z7285,(R u65 Z62 65)⟩,⟨Z1044,Z5225,Z1044,Z1044⟩,⟨Z1863,Z5918,Z1863,Z1863⟩,⟨Z2602,Z6793,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z329 71),Z4195,(R Z7529 u28 28),(R u71 Z329 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5462,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2007 71),(R Z6196 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2772,Z6875,Z2772,Z2772⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4524 u109 109),Z7723,(R (R u12 Z569 12) u28 28)⟩,⟨(R u62 Z1510 62),(R (R Z5584 u56 56) u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2212,Z6468,Z2212,Z2212⟩,⟨Z3117,(R Z7050 u74 74),Z3117,Z3117⟩⟩,⟨⟨Z773,Z4954,Z773,Z773⟩,⟨Z1756,(R Z5770 u117 117),Z1756,Z1756⟩,⟨(R u63 Z2404 63),Z6716,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3501,(R Z7171 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z3824,(R Z7354 u28 28),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1082,(R (R Z5265 u56 56) u120 120),Z1082,Z1082⟩,⟨Z1897,(R Z5992 u28 28),Z1897,Z1897⟩,⟨Z2635,Z6814,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4244 u56 56) u120 120),(R Z7590 u28 28),(R u71 Z361 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5486 u109 109),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2052,Z6260,Z2052,Z2052⟩,⟨(R Z2848 u56 56),Z6909,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z637,(R (R Z4592 u107 107) u109 109),(R Z7747 u28 28),Z637⟩,⟨(R u96 Z1640 96),(R (R Z5683 u109 109) u117 117),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u12 Z2255 12),Z6528,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 Z3207 126),(R Z7071 u74 74),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4976 u56 56) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1791,(R Z5796 u107 107),Z1791,Z1791⟩,⟨Z2463,(R Z6736 u74 74),Z2463,Z2463⟩,⟨Z3594,Z7199,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,Z7243,(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R Z5022 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1829,(R Z5830 u109 109),Z1829,Z1829⟩,⟨Z2502,Z6756,Z2502,Z2502⟩⟩,⟨⟨Z267,Z3878,(R Z7450 u28 28),Z267⟩,⟨(R Z1128 u94 94),(R Z5290 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1955,Z6076,Z1955,Z1955⟩,⟨Z2674,(R Z6839 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z427 65),Z4380,Z7632,(R u65 Z427 65)⟩,⟨Z1390,(R Z5538 u117 117),Z1390,Z1390⟩,⟨(R u57 Z2089 57),Z6348,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),(R Z6961 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4660 u117 117),Z7799,(R (R Z701 u74 74) u94 94)⟩,⟨(R u65 Z1692 65),(R (R Z5721 u107 107) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2306,Z6608,Z2306,Z2306⟩,⟨Z3326,(R Z7123 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,Z7266,(R u65 Z34 65)⟩,⟨(R u20 Z976 20),(R (R Z5048 u56 56) u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1851,(R Z5864 u117 117),Z1851,Z1851⟩,⟨Z2576,Z6776,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z308 7),Z4076,Z7500,(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),Z5425,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1976,(R Z6148 u74 74),Z1976,Z1976⟩,⟨Z2722,Z6860,Z2722,Z2722⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4478 u107 107),(R Z7688 u28 28),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1469 u61 61),(R (R Z5562 u109 109) u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2183 u122 122),Z6420,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3034 57),Z7035,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4922,Z7838,(R u71 Z736 71)⟩,⟨Z1738,(R (R Z5750 u56 56) u120 120),Z1738,Z1738⟩,⟨(R u62 Z2365 62),Z6672,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3390,(R Z7155 u74 74),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,Z7290,(R u65 Z68 65)⟩,⟨Z1051,Z5229,Z1051,Z1051⟩,⟨Z1868,Z5942,Z1868,Z1868⟩,⟨(R Z2610 u122 122),Z6800,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z333 71),Z4210,Z7566,(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5470 u56 56) u120 120),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u71 Z2016 71),Z6212,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2789 62),Z6880,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z605,Z4546,(R Z7733 u28 28),Z605⟩,⟨(R u63 Z1568 63),(R Z5663 u107 107),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2243,Z6484,Z2243,Z2243⟩,⟨(R Z3121 u122 122),(R Z7055 u74 74),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u96 Z794 96),Z4960,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1760,Z5777,Z1760,Z1760⟩,⟨(R u63 Z2415 63),Z6720,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3521,(R Z7178 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3837,(R Z7360 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1101,Z5270,Z1101,Z1101⟩,⟨(R (R Z1921 u109 109) u117 117),Z6008,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2647,Z6818,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z365 71),Z4328,(R Z7594 u28 28),(R u71 Z365 71)⟩,⟨Z1358,(R (R Z5491 u56 56) u120 120),Z1358,Z1358⟩,⟨(R Z2056 u56 56),Z6276,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6914,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z650 u109 109),(R Z4602 u107 107),(R Z7752 u28 28),(R Z650 u109 109)⟩,⟨(R u96 Z1651 96),Z5691,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2259,(R Z6548 u28 28),Z2259,Z2259⟩,⟨(R u63 Z3230 63),(R Z7075 u74 74),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4993 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1813 u107 107),(R (R (R Z5804 u56 56) u107 107) u120 120),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2480 u64 64),(R Z6740 u74 74),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3609,Z7211,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R Z7248 u28 28),(R u65 Z22 65)⟩,⟨(R u20 Z926 20),(R Z5030 u109 109),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1834,(R (R Z5840 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2506,Z6760,Z2506,Z2506⟩⟩,⟨⟨Z271,Z3882,Z7470,Z271⟩,⟨(R u7 Z1137 7),(R Z5299 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1961,Z6092,Z1961,Z1961⟩,⟨(R u20 Z2681 20),(R Z6843 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4392 u109 109),Z7641,(R Z436 u74 74)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z5547 u117 117),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u121 Z2119 121),(R Z6364 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6976,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z705,(R (R Z4683 u56 56) u120 120),Z7813,Z705⟩,⟨(R u65 Z1700 65),(R (R Z5728 u109 109) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2318 u61 61),Z6628,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3339,(R (R Z7132 u28 28) u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,Z7273,(R u1 Z38 1)⟩,⟨(R u20 Z983 20),Z5208,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1855,Z5878,Z1855,Z1855⟩,⟨Z2585,Z6782,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z320 71),(R Z4092 u109 109),(R Z7512 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z5429,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1986 7),(R Z6168 u74 74),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2729,Z6865,Z2729,Z2729⟩⟩,⟨⟨(R u12 Z550 12),Z4486,(R Z7696 u28 28),(R u12 Z550 12)⟩,⟨Z1484,(R (R Z5569 u56 56) u120 120),Z1484,Z1484⟩,⟨(R (R Z2188 u74 74) u122 122),Z6437,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7041 u74 74),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4928 u107 107),Z7846,(R u71 Z745 71)⟩,⟨Z1744,(R (R Z5757 u107 107) u117 117),Z1744,Z1744⟩,⟨(R u126 Z2388 126),Z6692,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3437,(R Z7161 u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3786,Z7298,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1073 u117 117),Z5248,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1873,(R Z5960 u74 74),Z1873,Z1873⟩,⟨Z2619,Z6804,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z337 7),(R Z4218 u107 107),Z7572,(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R Z5476 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2022 71),Z6232,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2816 126),(R Z6885 u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z618,Z4564,(R Z7738 u28 28),Z618⟩,⟨(R u96 Z1581 96),Z5670,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2247,(R Z6496 u28 28),Z2247,Z2247⟩,⟨(R u62 Z3192 62),(R Z7059 u74 74),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z806 u76 76),Z4964,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1764,(R Z5784 u117 117),Z1764,Z1764⟩,⟨(R (R Z2449 u107 107) u109 109),Z6726,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3531,Z7185,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3860,(R Z7401 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1106,Z5275,Z1106,Z1106⟩,⟨Z1925,Z6024,Z1925,Z1925⟩,⟨Z2656,Z6823,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z369 71),Z4344,Z7608,(R u71 Z369 71)⟩,⟨Z1369,Z5497,Z1369,Z1369⟩,⟨Z2067,Z6292,Z2067,Z2067⟩,⟨(R u57 Z2939 57),Z6923,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z654,(R (R (R Z4611 u56 56) u107 107) u120 120),(R Z7757 u28 28),Z654⟩,⟨(R u96 (R Z1655 u94 94) 96),(R (R Z5699 u56 56) u120 120),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2279,(R Z6560 u28 28),Z2279,Z2279⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7082 u74 74),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z5000,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1817 u107 107),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2485,(R Z6744 u74 74),Z2485,Z2485⟩,⟨Z3632,Z7220,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R Z7252 u28 28),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R Z5034 u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1838,Z5845,Z1838,Z1838⟩,⟨(R u121 Z2535 121),Z6764,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z291,Z3886,Z7489,Z291⟩,⟨(R u7 Z1145 7),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1966,(R Z6112 u74 74),Z1966,Z1966⟩,⟨Z2695,(R Z6847 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u12 Z499 12),(R Z4406 u117 117),(R Z7648 u28 28),(R u12 Z499 12)⟩,⟨Z1447,(R Z5552 u107 107),Z1447,Z1447⟩,⟨Z2151,Z6380,Z2151,Z2151⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6990,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4698 u56 56) u120 120),Z7823,(R u7 Z714 7)⟩,⟨Z1706,(R (R Z5735 u56 56) u120 120),Z1706,Z1706⟩,⟨Z2348,Z6644,Z2348,Z2348⟩,⟨Z3375,(R Z7138 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,Z7278,(R u1 Z42 1)⟩,⟨Z1025,(R (R Z5219 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1859,Z5898,Z1859,Z1859⟩,⟨Z2590,Z6788,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4110 u56 56) u120 120),Z7520,(R u71 Z325 71)⟩,⟨(R u20 Z1194 20),(R Z5456 u109 109),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u7 Z1993 7),Z6184,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2738,Z6870,Z2738,Z2738⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4502 u56 56) u120 120),Z7708,(R u12 Z557 12)⟩,⟨(R Z1496 u94 94),(R Z5577 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2204,Z6452,Z2204,Z2204⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7046 u74 74),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4933 u117 117),Z7852,(R u71 Z751 71)⟩,⟨Z1752,(R (R Z5764 u109 109) u117 117),Z1752,Z1752⟩,⟨(R u126 Z2394 126),Z6708,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3469,(R Z7167 u74 74),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3805,(R Z7322 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R Z5260 u109 109),Z1077,Z1077⟩,⟨Z1888,Z5976,Z1888,Z1888⟩,⟨Z2630,(R Z6808 u28 28),Z2630,Z2630⟩⟩,⟨⟨(R u7 Z341 7),Z4228,Z7585,(R u7 Z341 7)⟩,⟨(R u90 Z1316 90),(R Z5482 u109 109),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2031,Z6245,Z2031,Z2031⟩,⟨(R u63 Z2836 63),(R Z6897 u74 74),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z625,(R (R Z4579 u56 56) u120 120),(R Z7743 u28 28),Z625⟩,⟨(R Z1605 u127 127),(R (R Z5676 u107 107) u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u12 Z2251 12),Z6512,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u126 Z3197 126),(R Z7065 u74 74),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4970 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1779,(R (R Z5791 u107 107) u109 109),Z1779,Z1779⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6732 u74 74),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3579,Z7194,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3864,Z7421,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R Z5280 u107 107),Z1114,Z1114⟩,⟨Z1931,Z6040,Z1931,Z1931⟩,⟨Z2662,Z6828,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4358 u56 56) u120 120),Z7616,(R u1 Z389 1)⟩,⟨Z1375,(R (R Z5506 u56 56) u120 120),Z1375,Z1375⟩,⟨(R Z2077 u120 120),Z6308,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6936 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z664,(R Z4628 u109 109),(R Z7762 u28 28),Z664⟩,⟨(R u1 Z1663 1),(R Z5708 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2289 u107 107),Z6576,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3317,(R Z7096 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z5009 u56 56) u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1821,(R Z5818 u109 109),Z1821,Z1821⟩,⟨Z2491,Z6748,Z2491,Z2491⟩,⟨Z3644,Z7225,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39237 ok39237)
