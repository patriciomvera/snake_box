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
private def s28204 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162479) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 9150611991234194735176) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485861384) (lf 720660604922314772) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1062977070778040516) (lf 8560289168072744091736) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 352267) (lf 1035927978913873974) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 74774642589704) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 8560036930209727168534) (lf 7449747535) (lf 7449747535)) (lf 7315742821)) (node (node (lf 14027071633) (lf 9150359765465805717532) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651826838) (lf 7969714090555602108424) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 6494001601647080685604) (lf 48934106488855) (lf 48934106488855)) (lf 1711431637323710524)) (node (node (lf 88521223397517) (lf 126455380754476) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042021443) (lf 675616911396077580) (lf 55531042021443) (lf 55531042021443)) (node (lf 14832738461) (lf 891813893100847152) (lf 14832738461) (lf 14832738461)) (lf 3244337))) (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 7046750245) (lf 123158993305676) (lf 7046750245) (lf 7046750245)) (node (lf 128106595131529) (lf 747687700647411732) (lf 128106595131529) (lf 128106595131529)) (lf 135805726957799)) (node (node (lf 95118293049477) (lf 109960223178824) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 675614712372822024) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 7305766419586253045782) (lf 16040845519) (lf 16040845519)) (lf 16040706222)) (node (node (lf 5704491029) (lf 8412634117704157593628) (lf 5704491029) (lf 5704491029)) (node (lf 105015911211163) (lf 7305658325498614562824) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882121) (lf 855785095276511268) (lf 66526426882121) (lf 66526426882121)) (lf 3285391)) (node (node (lf 6375596055) (lf 1008906378532274230) (lf 6375596055) (lf 6375596055)) (node (lf 125908377215173) (lf 1071933684510261260) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600517712) (lf 891817192172601406) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 9060401163) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 123159530176596) (lf 102815948431523) (lf 102815948431523)) (node (lf 13758980291) (lf 122058139484180) (lf 13758980291) (lf 13758980291)) (lf 9076843046387410583718)) (node (node (lf 1302673) (lf 1117009264881107028) (lf 1302673) (lf 1302673)) (node (lf 12550856883) (lf 1071931485487005704) (lf 12550856883) (lf 12550856883)) (node (lf 123709085524113) (lf 6272613645666841002010) (lf 123709085524113) (lf 123709085524113)) (lf 991349)) (node (node (lf 2214780937) (lf 125354795368476) (lf 2214780937) (lf 2214780937)) (node (lf 860289795624386718) (lf 7674638242969750470664) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 136904298930377) (lf 882806693175001126) (lf 136904298930377) (lf 136904298930377)) (lf 3260687)) (node (node (lf 10805829789) (lf 900822185827434554) (lf 10805829789) (lf 10805829789)) (node (lf 98530627489893313900199942) (lf 7010483400919983849484) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345375905) (lf 1044943977549987910) (lf 141302345375905) (lf 141302345375905)) (lf 3375437))) (node (node (node (lf 1122439) (lf 819749699509993516) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 868438) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 6051252714582900473878) (lf 121510062301381) (lf 121510062301381)) (lf 136904835915977)) (node (node (lf 3288473613) (lf 1117018060974129252) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091763) (lf 8781325793804024987656) (lf 105015777091763) (lf 105015777091763)) (node (lf 1744981) (lf 8781415878990712094752) (lf 1744981) (lf 1744981)) (lf 136356019617974)) (node (node (lf 10671595675) (lf 918828889097732140) (lf 10671595675) (lf 10671595675)) (node (lf 4765294659) (lf 7674728314962298044424) (lf 4765294659) (lf 4765294659)) (node (lf 1810525) (lf 8560262118987189125158) (lf 1810525) (lf 1810525)) (lf 3490077)) (node (node (lf 15235063971) (lf 136351925076026) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 1044936278015803404) (lf 40136939708425) (lf 40136939708425)) (node (lf 1035953273856082082) (lf 8560181070686570725444) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3342687)))) (node (node (node (node (lf 155659) (lf 3342703) (lf 155659) (lf 155659)) (node (lf 6912663591) (lf 136352864600136) (lf 6912663591) (lf 6912663591)) (node (lf 110514274869385) (lf 855768595756695572) (lf 110514274869385) (lf 110514274869385)) (lf 1062977070777794724)) (node (node (lf 1400971) (lf 12214951990) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 1071950177655177258) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 7674638250666331865110) (lf 6375989319) (lf 6375989319)) (lf 7315693613)) (node (node (lf 1543675923) (lf 7822257242551085383708) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 6272631650169745866760) (lf 16711622839) (lf 16711622839)) (node (lf 65426780905495) (lf 7969741127546529169444) (lf 65426780905495) (lf 65426780905495)) (lf 17181802716)) (node (node (lf 990879889489084556) (lf 102266795671606) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926681079912863791333380) (lf 747674506507747340) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338127) (lf 1071957878195994672) (lf 6510338127) (lf 6510338127)) (lf 3408183))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 3288637449) (lf 9150611993433217990732) (lf 3288637449) (lf 3288637449)) (node (lf 128107668906121) (lf 792724797103849492) (lf 128107668906121) (lf 128107668906121)) (lf 135805324288167)) (node (node (lf 6346382602072256233604) (lf 954875280248963148) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719405) (lf 747672307484491784) (lf 3288719405) (lf 3288719405)) (node (lf 53331750363153) (lf 7969876227838769135638) (lf 53331750363153) (lf 53331750363153)) (lf 974931)) (node (node (lf 5838725143) (lf 8265096193911231774748) (lf 5838725143) (lf 5838725143)) (node (lf 102816283967642) (lf 8560036922513145774088) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526963769429) (lf 8560226089090658467876) (lf 66526963769429) (lf 66526963769429)) (lf 3514795)) (node (node (lf 12819112095) (lf 1116992771199778870) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289221) (lf 828744804203675660) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025212113) (lf 1044939579503476798) (lf 123710025212113) (lf 123710025212113)) (lf 3211591))) (node (node (node (lf 9463472261) (lf 900805692213133319) (lf 9463472261) (lf 9463472261)) (node (lf 837764100167843978) (lf 1035944469642133588) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388921925) (lf 1044942872669356052) (lf 44535388921925) (lf 44535388921925)) (lf 66527500755045)) (node (node (lf 1433739) (lf 9329000534) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 6124994647185017716744) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322190992) (lf 6272640667264605274138) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 991351)) (node (node (lf 5972959253) (lf 6863008545114027376684) (lf 5972959253) (lf 5972959253)) (node (lf 12819243169) (lf 8781442887394336833544) (lf 12819243169) (lf 12819243169)) (node (lf 136354006204616) (lf 972878685722574886) (lf 136354006204616) (lf 136354006204616)) (lf 3227927)) (node (node (lf 15100813457) (lf 954865382698156090) (lf 15100813457) (lf 15100813457)) (node (lf 113812943986883) (lf 8560027917512914272268) (lf 113812943986883) (lf 113812943986883)) (node (lf 9445746397716005126304) (lf 972891881070067792) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244369))) (node (node (node (lf 1122313) (lf 954857688331354156) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 125359358771296) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793800333) (lf 7305631311597431685142) (lf 121509793800333) (lf 121509793800333)) (lf 128108541542600)) (node (node (lf 5435957257) (lf 1106026) (lf 5435957257) (lf 5435957257)) (node (lf 135802505339063) (lf 828747002958528520) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974708232082422267924) (lf 891813892027105312) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1693419988264583256)) (node (node (lf 12550627475) (lf 116559775957036) (lf 12550627475) (lf 12550627475)) (node (lf 6644359235) (lf 7969885227341442498568) (lf 6644359235) (lf 6644359235)) (node (lf 6241820749) (lf 828759099868315690) (lf 6241820749) (lf 6241820749)) (lf 3326241)) (node (node (lf 12013887651) (lf 8265096218100487585864) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745223) (lf 8560262104693537964044) (lf 57730333745223) (lf 57730333745223)) (node (lf 107598678076773038304280612) (lf 7969930297422576746566) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490145)))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 127005875364007) (lf 116561923440716) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906183) (lf 765699900402040852) (lf 128107668906183) (lf 128107668906183)) (lf 57731273252903)) (node (node (lf 80999653353768227677749252) (lf 954865384644313146) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 6051162634893771505672) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 882806692101259286) (lf 14027448519) (lf 14027448519)) (lf 15906480301)) (node (node (lf 5570224147) (lf 9150422815860589019164) (lf 5570224147) (lf 5570224147)) (node (lf 33539064422427) (lf 7969732104954111623176) (lf 33539064422427) (lf 33539064422427)) (node (lf 1777753) (lf 6494019616045590200356) (lf 1777753) (lf 1777753)) (lf 210014640521278)) (node (node (lf 2214846491) (lf 918834386655871030) (lf 2214846491) (lf 2214846491)) (node (lf 117111478853827) (lf 855760899175251980) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101321423) (lf 7674737344151785357360) (lf 15101321423) (lf 15101321423)) (lf 3391803))) (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 136353133035596) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 1044926379994693652) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 127008828350631)) (node (node (lf 7527046286980775231620) (lf 13690830859) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318457409680) (lf 855758700151996424) (lf 97318457409680) (lf 97318457409680)) (node (lf 12396644407632502259728) (lf 8191246163922941165590) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 13651122103079349665842)) (node (node (lf 819742003734659206) (lf 1026906483659030556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 7010528434717234380808) (lf 1564735) (lf 1564735)) (node (lf 8120901717) (lf 6494019617145101828134) (lf 8120901717) (lf 8120901717)) (lf 3195149)) (node (node (lf 14966579355) (lf 123157516910646) (lf 14966579355) (lf 14966579355)) (node (lf 7822338331541218279556) (lf 8191029985643268849676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345490641) (lf 972885284000301124) (lf 141302345490641) (lf 141302345490641)) (lf 3342663))) (node (node (node (lf 13221601413) (lf 1035913685262712860) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350187) (lf 136353669906516) (lf 33538393350187) (lf 33538393350187)) (node (lf 100344827939107644646129676) (lf 936859778536783892) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8121032807)) (node (node (lf 1695879) (lf 136348770959446) (lf 1695879) (lf 1695879)) (node (lf 1458340) (lf 7010438362724686807048) (lf 1458340) (lf 1458340)) (node (lf 5839167571) (lf 1044936278955327514) (lf 5839167571) (lf 5839167571)) (lf 974951)) (node (node (lf 1261056275651919880) (lf 7527109346167288709164) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 17248493729) (lf 936849886690279432) (lf 17248493729) (lf 17248493729)) (node (lf 14967005339) (lf 7969876236634862157862) (lf 14967005339) (lf 14967005339)) (lf 3490073)) (node (node (lf 2885984291) (lf 1116994970223034426) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 828755799320117260) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181475939) (lf 999917876880851032) (lf 7181475939) (lf 7181475939)) (lf 3424597))) (node (node (node (lf 79174032212100) (lf 1026915282100977708) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739076749) (lf 15033253984) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 828752501456273430) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 59930565173323)) (node (node (lf 9731940489) (lf 16644104312) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841239) (lf 8191047997842755108872) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510599237829) (lf 1044936279357980704) (lf 121510599237829) (lf 121510599237829)) (lf 141303956054201)) (node (node (lf 18143888236557) (lf 11543429164) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 7969930263337716285448) (lf 15235326147) (lf 15235326147)) (node (lf 1810645) (lf 855785095679164458) (lf 1810645) (lf 1810645)) (lf 3260711)) (node (node (lf 6778298403) (lf 1008916274136924232) (lf 6778298403) (lf 6778298403)) (node (lf 57729796874309) (lf 765694402843820052) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307766132963) (lf 8191327255104513048646) (lf 130307766132963) (lf 130307766132963)) (lf 3391845)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652230) (lf 1117004865827684428) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035269) (lf 882793492458504212) (lf 128107132035269) (lf 128107132035269)) (lf 108203214782563847118798886)) (node (node (lf 86321394720901) (lf 12482723851) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040468655) (lf 828739306377019400) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 972878684648833046) (lf 14966972619) (lf 14966972619)) (lf 13503516619794991923246)) (node (node (lf 12013756563) (lf 109961632350236) (lf 12013756563) (lf 12013756563)) (node (lf 11584834534455804051482) (lf 6272640657369000624136) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973401685) (lf 7305703376888051138596) (lf 5973401685) (lf 5973401685)) (lf 2105569)) (node (node (lf 2080595991) (lf 8486457137089800208438) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182403) (lf 936825693675880460) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690018385) (lf 8191327243009885143088) (lf 53332690018385) (lf 53332690018385)) (lf 3244351))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 1117009263874195540) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175202411205714526218) (lf 104465953177620) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 135805189808295)) (node (node (lf 647215) (lf 1035944471588290644) (lf 647215) (lf 647215)) (node (lf 1499315) (lf 936823494652624904) (lf 1499315) (lf 1499315)) (node (lf 123709085573321) (lf 8560226081394077073430) (lf 123709085573321) (lf 123709085573321)) (lf 1859795)) (node (node (lf 819742003734659206) (lf 8486511165991677591580) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819325103) (lf 8781415865796572561416) (lf 12819325103) (lf 12819325103)) (node (lf 8120901705) (lf 7305703377987562766374) (lf 8120901705) (lf 8120901705)) (lf 3326221)) (node (node (lf 1318945) (lf 9150611981338590085174) (lf 1318945) (lf 1318945)) (node (lf 8412670172896167501956) (lf 7010456379322219577356) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123709890896033) (lf 909835988728627270) (lf 123709890896033) (lf 123709890896033)) (lf 3244363))) (node (node (node (lf 73735) (lf 10469212171) (lf 73735) (lf 73735)) (node (lf 90673421238059478307651620) (lf 15301640278) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793849541) (lf 1071984262045827092) (lf 121509793849541) (lf 121509793849541)) (lf 7047258185)) (node (node (lf 7600842271574581133446) (lf 15033171979) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638307581975) (lf 7674521149379438624776) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916739) (lf 8560027928508030550048) (lf 14295916739) (lf 14295916739)) (lf 7986667575)) (node (node (lf 10404098780955983101962) (lf 102266124582956) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140750240546976) (lf 1071957875511640072) (lf 140750240546976) (lf 140750240546976)) (node (lf 122060556353690) (lf 8560181054193896308774) (lf 122060556353690) (lf 122060556353690)) (lf 3244315)) (node (node (lf 87650737709102135901454371) (lf 125356808634426) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1646665) (lf 8560081960708442816524) (lf 1646665) (lf 1646665)) (node (lf 15369789635) (lf 1071984267011932264) (lf 15369789635) (lf 15369789635)) (lf 3490135))) (node (node (node (lf 109960827576454) (lf 900819990092513334) (lf 109960827576454) (lf 109960827576454)) (node (lf 1062944631225090188) (lf 136354743648356) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1695823) (lf 7305658333195195957270) (lf 1695823) (lf 1695823)) (lf 13355938164705535475786)) (node (node (lf 10805715081) (lf 7822194192156302082076) (lf 10805715081) (lf 10805715081)) (node (lf 7010591510958326464662) (lf 828750301493461000) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120960574963908) (lf 8560181050895361425440) (lf 120960574963908) (lf 120960574963908)) (lf 1121531562716496056)) (node (node (lf 33537319477261) (lf 9150593961442522431532) (lf 33537319477261) (lf 33537319477261)) (node (lf 14161633475) (lf 8560262102494514708488) (lf 14161633475) (lf 14161633475)) (node (lf 15101305037) (lf 1044936280029069354) (lf 15101305037) (lf 15101305037)) (lf 3260715)) (node (node (lf 11611185285) (lf 123158724870216) (lf 11611185285) (lf 11611185285)) (node (lf 57730333810761) (lf 891795194289242132) (lf 57730333810761) (lf 57730333810761)) (node (lf 130307766132933) (lf 8781695123058330501190) (lf 130307766132933) (lf 130307766132933)) (lf 3457383))))) (node (node (node (node (node (lf 155653) (lf 3244399) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 126457259802696) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 747682203089190932) (lf 114912455614661) (lf 114912455614661)) (node (lf 1062977070778040484) (lf 8781695132953935151192) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 614411) (lf 100064887128118) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 76973665845260) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 8781415873493153955862) (lf 5302214727) (lf 5302214727)) (lf 7315742797)) (node (node (lf 14027202705) (lf 100066027552796) (lf 14027202705) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 8191075019440519381000) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232641470535) (lf 828753601907441700) (lf 52232641470535) (lf 52232641470535)) (lf 2105581)) (node (node (lf 121506840682637) (lf 11543593004) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042054213) (lf 693631310173995020) (lf 55531042054213) (lf 55531042054213)) (node (lf 1826911) (lf 936849889374634032) (lf 1826911) (lf 1826911)) (lf 3309873))) (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 3288653833) (lf 9150593979034708475980) (lf 3288653833) (lf 3288653833)) (node (lf 128107668971721) (lf 792723697592205332) (lf 128107668971721) (lf 128107668971721)) (lf 131407277777095)) (node (node (lf 112710479093893) (lf 1008916276754251848) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 693629111150739464) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 7305793441184017317910) (lf 1712209) (lf 1712209)) (lf 131407076245678)) (node (node (lf 10182981046450943836164) (lf 918820093004709916) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 104466155454634) (lf 7674593206973476683784) (lf 104466155454634) (lf 104466155454634)) (node (lf 5973401673) (lf 936849888569327652) (lf 5973401673) (lf 5973401673)) (lf 3318163)) (node (node (lf 6375858207) (lf 1026920777310191670) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853765) (lf 5682272791614206427148) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517664) (lf 909831590682116158) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 1105931) (lf 2483200005) (lf 2483200005)) (node (lf 102816082649251) (lf 9150593983432754987092) (lf 102816082649251) (lf 102816082649251)) (node (lf 13893198019) (lf 127555697704980) (lf 13893198019) (lf 13893198019)) (lf 9076870068535266164902)) (node (node (lf 1433745) (lf 123154362794070) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 5682272789415183171592) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229322191048) (lf 828750302701420570) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 958565)) (node (node (lf 5972959255) (lf 126454307012636) (lf 5972959255) (lf 5972959255)) (node (lf 12819308721) (lf 7969786148149640167432) (lf 12819308721) (lf 12819308721)) (node (lf 1117015867454554312) (lf 891813892429758502) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3293455)) (node (node (lf 15100813471) (lf 109963645616186) (lf 15100813471) (lf 15100813471)) (node (lf 98531217785703672605851654) (lf 7969714092754625363980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9445746397716005191888) (lf 1071965575314260038) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3457357))) (node (node (node (lf 1237127) (lf 918828891043889196) (lf 1237127) (lf 1237127)) (node (lf 130304007577771) (lf 136347495776342) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323589) (lf 6493974572352735019030) (lf 130306155323589) (lf 130306155323589)) (lf 136904835899593)) (node (node (lf 5435957261) (lf 126453166194790) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 5903651732698609958920) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972254741) (lf 8560081971703559094304) (lf 48933972254741) (lf 48933972254741)) (lf 2039929)) (node (node (lf 10537361555) (lf 112161729380396) (lf 10537361555) (lf 10537361555)) (node (lf 5033730115) (lf 7969876220142187741192) (lf 5033730115) (lf 5033730115)) (node (lf 6510321749) (lf 8560289140584953397286) (lf 6510321749) (lf 6510321749)) (lf 3178785)) (node (node (lf 11476983971) (lf 8412634141893413404744) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852103) (lf 1071957875780075532) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876069) (lf 7969930296323065118788) (lf 1876069) (lf 1876069)) (lf 3375457)))) (node (node (node (node (lf 286731) (lf 3482023) (lf 286731) (lf 286731)) (node (lf 88859811120685952352403462) (lf 8265096220299510841420) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311039013063) (lf 891797393312530452) (lf 119311039013063) (lf 119311039013063)) (lf 1892455)) (node (node (lf 1663115) (lf 1116992772206690358) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 630578715964833800) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 7969786155846221561878) (lf 7449731143) (lf 7449731143)) (lf 7315497005)) (node (node (lf 1812111379) (lf 8412553052910864777244) (lf 1812111379) (lf 1812111379)) (node (lf 2039993) (lf 6493992579054663139336) (lf 2039993) (lf 2039993)) (node (lf 103367511432038939215151126) (lf 8191102056431446442020) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7449862207)) (node (node (lf 120956816408716) (lf 9150422830154240180278) (lf 120956816408716) (lf 120956816408716)) (node (lf 97926681115941660810297348) (lf 765688905285664780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338079) (lf 7305766433879904206896) (lf 6510338079) (lf 6510338079)) (lf 3424567))) (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 7046832165) (lf 126457528238156) (lf 7046832165) (lf 7046832165)) (node (lf 8560262142083443769540) (lf 101166210138132) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 128108608413863)) (node (node (lf 7526974222789667537028) (lf 112159246434380) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1369121227842879504) (lf 765686706262409224) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 101553310987325458780586000) (lf 8560172038198548529174) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 811091)) (node (node (lf 5838921751) (lf 954848890023739420) (lf 5838921751) (lf 5838921751)) (node (lf 4094124077) (lf 8781397851398063046664) (lf 4094124077) (lf 4094124077)) (node (lf 6510288981) (lf 8560262117887677497380) (lf 6510288981) (lf 6510288981)) (lf 3547567)) (node (node (lf 14966595743) (lf 8412724203990356328502) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311429) (lf 7231799293808627335180) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025179345) (lf 1071961177267748926) (lf 123710025179345) (lf 123710025179345)) (lf 3227975))) (node (node (node (lf 11074084997) (lf 900805696441352220) (lf 11074084997) (lf 11074084997)) (node (lf 837765199679471754) (lf 126458065109076) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388921869) (lf 936857579513495572) (lf 44535388921869) (lf 44535388921869)) (lf 57731273498697)) (node (node (lf 1695883) (lf 1106006) (lf 1695883) (lf 1695883)) (node (lf 12416606373) (lf 6272568599774962565128) (lf 12416606373) (lf 12416606373)) (node (lf 1008921229322158224) (lf 828753601236353050) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 8121147495)) (node (node (lf 5972860937) (lf 7527091331768779194412) (lf 5972860937) (lf 5972860937)) (node (lf 17248542881) (lf 855785093397463048) (lf 17248542881) (lf 17248542881)) (node (lf 136354476007624) (lf 999900283486847014) (lf 136354476007624) (lf 136354476007624)) (lf 3277079)) (node (node (lf 1008894837821505680) (lf 116560715481146) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127007083520195) (lf 6494001588452941152268) (lf 127007083520195) (lf 127007083520195)) (node (lf 9445746397715736690848) (lf 999913478834339920) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3342673))) (node (node (node (lf 73733) (lf 94567060389932) (lf 73733) (lf 73733)) (node (lf 97318390243469) (lf 9150612004428334268512) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 7674566193072293806102) (lf 130305886822541) (lf 130305886822541)) (lf 136355080093896)) (node (node (lf 3288604689) (lf 868363) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 7010456377123196321800) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726246480931749908) (lf 936849888300892192) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1693419988130267224)) (node (node (lf 6862900449933387776138) (lf 9150539918246993887276) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13356277955) (lf 8191246156226359771144) (lf 13356277955) (lf 13356277955)) (node (lf 6241820701) (lf 7010555475006696325162) (lf 6241820701) (lf 6241820701)) (lf 3359011)) (node (node (lf 15235113123) (lf 954873079279550536) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 693636807732150292) (lf 48933166964745) (lf 48933166964745)) (node (lf 107598678058756990325784612) (lf 8191291226307494019142) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3375481) (lf 548899) (lf 548899)) (node (lf 819750800901554310) (lf 9150539935839179931724) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125705) (lf 792721498568917012) (lf 119310502125705) (lf 119310502125705)) (lf 56631493189671)) (node (node (lf 81000833945388945089052676) (lf 102263641784378) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 6124949611188743929864) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 891813891356016662) (lf 14966989007) (lf 14966989007)) (lf 130307430383788)) (node (node (lf 10403111059) (lf 7822320292945868685340) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 8191093033839028895752) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348821) (lf 7969759141945038684196) (lf 53332287348821) (lf 53332287348821)) (lf 1720439936224313406)) (node (node (lf 2214846487) (lf 112162400469046) (lf 2214846487) (lf 2214846487)) (node (lf 125907571876035) (lf 882782497342128140) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101321375) (lf 7969885249331675054128) (lf 15101321375) (lf 15101321375)) (lf 3440955))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 1008922871206690900) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560262142083443769480) (lf 101166478606356) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 135805726941383)) (node (node (lf 253969) (lf 1117004866834595916) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 882780298318872584) (lf 1466419) (lf 1466419)) (node (lf 12396644407632368042000) (lf 8560181045397803286550) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2023651)) (node (node (lf 86871553228934) (lf 10469687324) (lf 86871553228934) (lf 86871553228934)) (node (lf 4228341815) (lf 7305676339897124077576) (lf 4228341815) (lf 4228341815)) (node (lf 66526963769417) (lf 828755801064947750) (lf 66526963769417) (lf 66526963769417)) (lf 3244301)) (node (node (lf 12819095703) (lf 9150593966940080570422) (lf 12819095703) (lf 12819095703)) (node (lf 8412634141899923931268) (lf 6125012663782550487052) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025113761) (lf 999906881764573252) (lf 123710025113761) (lf 123710025113761)) (lf 3457353))) (node (node (node (lf 13221798021) (lf 85771235967004) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 15033172054) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 972891874627551252) (lf 114912724082885) (lf 114912724082885)) (lf 7047274569)) (node (node (lf 1433759) (lf 1035951068658057312) (lf 1433759) (lf 1433759)) (node (lf 1507492) (lf 7231799291609604079624) (lf 1507492) (lf 1507492)) (node (lf 5704933443) (lf 6125057710773940551712) (lf 5704933443) (lf 5704933443)) (lf 974935)) (node (node (lf 1261056276323008520) (lf 7822257251347178405932) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 17248428193) (lf 972878683709308936) (lf 17248428193) (lf 17248428193)) (node (lf 14966939803) (lf 7674737338654227218470) (lf 14966939803) (lf 14966939803)) (lf 3522841)) (node (node (lf 2886000675) (lf 8412724206189379584058) (lf 2886000675) (lf 2886000675)) (node (lf 1035937878814244998) (lf 7969759128750899150860) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7181492323) (lf 1044953873154637912) (lf 7181492323) (lf 7181492323)) (lf 3490133))) (node (node (node (lf 900799099506311300) (lf 94567328989228) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 792728653582860428) (lf 136354475212896) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898132620) (lf 7674584207470803320854) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 59930565173291)) (node (node (lf 10805715085) (lf 16643981323) (lf 10805715085) (lf 10805715085)) (node (lf 100617327796375) (lf 6051252706886319079432) (lf 100617327796375) (lf 100617327796375)) (node (lf 990910679573217476) (lf 1071957877122252832) (lf 990910679573217476) (lf 990910679573217476)) (lf 136904835801273)) (node (node (lf 15944730714125) (lf 1116987273641639980) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 8191291192222633558024) (lf 13624729795) (lf 13624729795)) (node (lf 1810637) (lf 909828291207708714) (lf 1810637) (lf 1810637)) (lf 3309863)) (node (node (lf 6778363941) (lf 109958277021768) (lf 6778363941) (lf 6778363941)) (node (lf 44535120437257) (lf 792716001010696212) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474425509) (lf 8560262136579375169606) (lf 128108474425509) (lf 128108474425509)) (lf 3424613)))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 8412724216084984234060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455598217) (lf 891800691847462932) (lf 114912455598217) (lf 114912455598217)) (lf 131407277777123)) (node (node (lf 95118293082253) (lf 12483387450) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 7305541231908302716936) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 999900282413105174) (lf 16040714443) (lf 16040714443)) (lf 16040902862)) (node (node (lf 14161240211) (lf 9150485866255372320796) (lf 14161240211) (lf 14161240211)) (node (lf 11584825526706189451290) (lf 6494001586253917896712) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332287348809) (lf 7969786163542802956324) (lf 53332287348809) (lf 53332287348809)) (lf 3195139)) (node (node (lf 4228112411) (lf 954863183674900534) (lf 4228112411) (lf 4228112411)) (node (lf 117111747322053) (lf 972854491231715340) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332690018337) (lf 8560262124484747264048) (lf 53332690018337) (lf 53332690018337)) (lf 3309887))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 8412724220483030745172) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 108863999754260) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 9076870068535266394310)) (node (node (lf 81605370723245044590002182) (lf 116557561544788) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1532083) (lf 972852292208459784) (lf 1532083) (lf 1532083)) (node (lf 123709085556937) (lf 8560262110191096102934) (lf 123709085556937) (lf 123709085556937)) (lf 1859763)) (node (node (lf 2214780949) (lf 1008892085552283676) (lf 2214780949) (lf 2214780949)) (node (lf 12819325087) (lf 828759097586614280) (lf 12819325087) (lf 12819325087)) (node (lf 123709622493385) (lf 7969786164642314584102) (lf 123709622493385) (lf 123709622493385)) (lf 3162383)) (node (node (lf 6509830173) (lf 126456051843126) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 7969687071156861091852) (lf 1630279) (lf 1630279)) (node (lf 141302345441489) (lf 936857586492899398) (lf 141302345441489) (lf 141302345441489)) (lf 3260747))) (node (node (node (lf 188423) (lf 10470121500) (lf 188423) (lf 188423)) (node (lf 90673421238057828838834188) (lf 1117018059967332438) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886871749) (lf 5903651740395191353366) (lf 130305886871749) (lf 130305886871749)) (lf 8121032777)) (node (node (lf 1187857) (lf 15301927012) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 7969669054559328321544) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916691) (lf 6494001599448057430048) (lf 14295916691) (lf 14295916691)) (lf 16712130791)) (node (node (lf 10404224882845061103626) (lf 9150422824656682041388) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 140750240481440) (lf 7305766411889671651336) (lf 140750240481440) (lf 140750240481440)) (node (lf 122060556288154) (lf 7969930279830390702118) (lf 122060556288154) (lf 122060556288154)) (lf 3277083)) (node (node (lf 11208532131) (lf 9150611983537613340730) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 909828289194442764) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789603) (lf 8560262132181328658494) (lf 15369789603) (lf 15369789603)) (lf 3244383))) (node (node (node (lf 109960827576452) (lf 918834388870463542) (lf 109960827576452) (lf 109960827576452)) (node (lf 1062946280693858444) (lf 15435907174) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465227) (lf 7674593214670058078230) (lf 5436465227) (lf 5436465227)) (lf 13355938164705535475754)) (node (node (lf 11879456905) (lf 8412490002516081475612) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925158) (lf 7231844327605877866504) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120960776315076) (lf 7969930276531855818784) (lf 120960776315076) (lf 120960776315076)) (lf 1153058409375531192)) (node (node (lf 51129505521677) (lf 1026915280154820652) (lf 51129505521677) (lf 51129505521677)) (node (lf 15235375299) (lf 8781623031379431981064) (lf 15235375299) (lf 15235375299)) (node (lf 15101304989) (lf 7969885246033140170794) (lf 15101304989) (lf 15101304989)) (lf 3309867)) (node (node (lf 15369347237) (lf 9150593976835685220424) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852041) (lf 936831191234035732) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307766132901) (lf 8560262138778398425162) (lf 130307766132901) (lf 130307766132901)) (lf 3359083))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 6912532515) (lf 13422641224) (lf 6912532515) (lf 6912532515)) (node (lf 119310502125765) (lf 765696601867108372) (lf 119310502125765) (lf 119310502125765)) (node (lf 1044961022799544484) (lf 8781695136252470034526) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1155211) (lf 12214919222) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 101165137043478) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 828759098526138390) (lf 6375989323) (lf 6375989323)) (lf 7315742765)) (node (node (lf 7674638256168252833928) (lf 9150404801462079504412) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1515703) (lf 8560009900915381501960) (lf 1515703) (lf 1515703)) (node (lf 47834326425623) (lf 7305658340891777351716) (lf 47834326425623) (lf 47834326425623)) (lf 2105565)) (node (node (lf 87971467575436) (lf 1116987273641803820) (lf 87971467575436) (lf 87971467575436)) (node (lf 55531042086981) (lf 720652908340871180) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338135) (lf 972878686393663536) (lf 6510338135) (lf 6510338135)) (lf 3326257))) (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 7046832167) (lf 1026932872340865100) (lf 7046832167) (lf 7046832167)) (node (lf 119311039013001) (lf 891802890870751252) (lf 119311039013001) (lf 119311039013001)) (lf 131407277777063)) (node (node (lf 112711552835717) (lf 1035937874518523976) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583343) (lf 720650709317615624) (lf 16040583343) (lf 16040583343)) (node (lf 53331750412361) (lf 7453367393773962166294) (lf 53331750412361) (lf 53331750412361)) (lf 131407076245678)) (node (node (lf 1237015) (lf 112160655638556) (lf 1237015) (lf 1237015)) (node (lf 104466155454618) (lf 7969741112153366380552) (lf 104466155454618) (lf 104466155454618)) (node (lf 8120901719) (lf 999900283352629284) (lf 8120901719) (lf 8120901719)) (lf 3350935)) (node (node (lf 10805829787) (lf 1035927976699150390) (lf 10805829787) (lf 10805829787)) (node (lf 125907571875973) (lf 5903633720499123699724) (lf 125907571875973) (lf 125907571875973)) (node (lf 12986944727638820388896) (lf 936853188446388286) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 774704907143184412) (lf 4630683653) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 125358553464916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 927853687049044106) (lf 891820483057057812) (lf 927853687049044106) (lf 927853687049044106)) (lf 9076870067985174806694)) (node (node (lf 1695889) (lf 125353386082390) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 5903633718300100444168) (lf 12282388627) (lf 12282388627)) (node (lf 8265082710607389065360) (lf 7010483408616565243930) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 958549)) (node (node (lf 5972877321) (lf 10469851164) (lf 5972877321) (lf 5972877321)) (node (lf 12819308705) (lf 8191147077034557440008) (lf 12819308705) (lf 12819308705)) (node (lf 123159866671304) (lf 909828290939273254) (lf 123159866671304) (lf 123159866671304)) (lf 3326223)) (node (node (lf 10805813393) (lf 112162668904506) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768226848774) (lf 8560009903114404757516) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8302034753247350751392) (lf 1044946176573243466) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178833))) (node (node (node (lf 1368199) (lf 918828891312324652) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 16643981398) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 828750302432985110) (lf 114912724033677) (lf 114912724033677)) (lf 1117020816129425608)) (node (node (lf 2214731785) (lf 15436144742) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091751) (lf 6125012661583527231496) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632900) (lf 855785095008075808) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 13872496543863466164312)) (node (node (lf 12550643867) (lf 9150503889449974857772) (lf 12550643867) (lf 12550643867)) (node (lf 5033746499) (lf 8560172030501967134728) (lf 5033746499) (lf 5033746499)) (node (lf 6510321741) (lf 8781650069469870669862) (lf 6510321741) (lf 6510321741)) (lf 3211553)) (node (node (lf 12013854883) (lf 112163608428616) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874311) (lf 7674737324360576057356) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731139018789) (lf 8560226106682844512324) (lf 57731139018789) (lf 57731139018789)) (lf 3408225)))) (node (node (node (node (lf 548875) (lf 3359091) (lf 548875) (lf 548875)) (node (lf 127005338427555) (lf 8486457149184428113996) (lf 127005338427555) (lf 127005338427555)) (node (lf 128107132035271) (lf 936833390257324052) (lf 128107132035271) (lf 128107132035271)) (lf 61029942616135)) (node (node (lf 1155085) (lf 900822189115768890) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 5534653800828964536328) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 8560081966206000955414) (lf 7449862223) (lf 7449862223)) (lf 15906676941)) (node (node (lf 1812127763) (lf 837755299711893532) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 828752500516749320) (lf 1531963) (lf 1531963)) (node (lf 103367511405016791359471638) (lf 8560036937906308562980) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 210014640652382)) (node (node (lf 120957017759884) (lf 109963377180726) (lf 120957017759884) (lf 120957017759884)) (node (lf 97926681115943860034904068) (lf 792710503452540940) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6376054863) (lf 7305793455477668479024) (lf 6376054863) (lf 6376054863)) (lf 3522871))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 7046733833) (lf 13691076684) (lf 7046733833) (lf 7046733833)) (node (lf 7969930299079227113608) (lf 891803990382395412) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 131407143526599)) (node (node (lf 7527046280383705464964) (lf 1008918475777507404) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 792708304429285384) (lf 11879702701) (lf 11879702701)) (node (lf 12396576851988690042896) (lf 7674737329858134196246) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 811059)) (node (node (lf 84023517546408279781031942) (lf 116558702215196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094124061) (lf 6494019600652427411464) (lf 4094124061) (lf 4094124061)) (node (lf 66526426865737) (lf 8560289139485441769508) (lf 66526426865737) (lf 66526426865737)) (lf 3383707)) (node (node (lf 10671579287) (lf 8486511180285328752694) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 7453160222693544607756) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345490649) (lf 891820490707484740) (lf 141302345490649) (lf 141302345490649)) (lf 3260743))) (node (node (node (lf 13221568645) (lf 918820094950866972) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 14227947604) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 972886377069330452) (lf 42336231399437) (lf 42336231399437)) (lf 7047274597)) (node (node (lf 1302663) (lf 704523) (lf 1302663) (lf 1302663)) (node (lf 12349489316) (lf 6493929528659879837704) (lf 12349489316) (lf 12349489316)) (node (lf 1008921229187940496) (lf 6494019610548032061466) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 8121147479)) (node (node (lf 5972959241) (lf 100067101294636) (lf 5972959241) (lf 5972959241)) (node (lf 12416589985) (lf 882806691161735176) (lf 12416589985) (lf 12416589985)) (node (lf 1117015867454554312) (lf 1044936279760633894) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3293463)) (node (node (lf 1335331) (lf 9150539925943575281722) (lf 1335331) (lf 1335331)) (node (lf 127007486189767) (lf 828753600296828940) (lf 127007486189767) (lf 127007486189767)) (node (lf 9445746396616225063072) (lf 1044949475108126800) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3375445))) (node (node (node (lf 139273) (lf 1008900883591462956) (lf 139273) (lf 139273)) (node (lf 130304007577765) (lf 1035951066711900256) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 7969714098252183502870) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 136355080077512)) (node (node (lf 5436088337) (lf 1138794) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669479) (lf 7305604282303086018568) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400518164) (lf 972878685319921696) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 136905775456473)) (node (node (lf 1286173) (lf 1026915279752052780) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 8560181037701221892104) (lf 13624713411) (lf 13624713411)) (node (lf 6241755165) (lf 7969786166841337839658) (lf 6241755165) (lf 6241755165)) (lf 3211559)) (node (node (lf 8338730055520019054755) (lf 116561655005256) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259986953) (lf 720658405899026452) (lf 57729259986953) (lf 57729259986953)) (node (lf 107598678076771388835266596) (lf 8560226107782356140102) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539297)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 112157300277324) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147913) (lf 101165807435796) (lf 128106595147913) (lf 128106595147913)) (lf 61029808136231)) (node (node (lf 81000834017446539126980612) (lf 1026922978682372154) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 6272523563778688778248) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 909828289865531414) (lf 16040730831) (lf 16040730831)) (lf 1957999)) (node (node (lf 12013723795) (lf 900805693153017884) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 8560027915313891016712) (lf 32439015923739) (lf 32439015923739)) (node (lf 48934106603593) (lf 8560054952304818077732) (lf 48934106603593) (lf 48934106603593)) (lf 17249018081)) (node (node (lf 4228128799) (lf 9150503894947532996662) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289283) (lf 891789696731086860) (lf 117111747289283) (lf 117111747289283)) (node (lf 123160269275294) (lf 8560181059691454447664) (lf 123160269275294) (lf 123160269275294)) (lf 3473723))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 58826892337187) (lf 116555346788436) (lf 58826892337187) (lf 58826892337187)) (node (lf 8560262142083443753096) (lf 936845484885409812) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 135805726941351)) (node (node (lf 385035) (lf 1117004867103031372) (lf 385035) (lf 385035)) (node (lf 3959873587) (lf 891787497707831304) (lf 3959873587) (lf 3959873587)) (node (lf 114912858317001) (lf 7674755344256643710998) (lf 114912858317001) (lf 114912858317001)) (lf 2023635)) (node (node (lf 100065692762246) (lf 1116978477548617756) (lf 100065692762246) (lf 100065692762246)) (node (lf 11732412989545260630046) (lf 7969759126551875895304) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510288969) (lf 7010528451209908797478) (lf 6510288969) (lf 6510288969)) (lf 3260685)) (node (node (lf 14966579351) (lf 1026920777712959542) (lf 14966579351) (lf 14966579351)) (node (lf 8412670170696942895236) (lf 6272586616372495335436) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709890961617) (lf 1044942878038360132) (lf 123709890961617) (lf 123709890961617)) (lf 3162443))) (node (node (node (lf 882795696314450053) (lf 10469212167) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 24741897609229) (lf 1117015860944044118) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 1044949469739221012) (lf 130306155323595) (lf 130306155323595)) (lf 66527500738633)) (node (node (lf 1695903) (lf 123154631311456) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 7305586267904576503816) (lf 1499191) (lf 1499191)) (node (lf 5704933395) (lf 6493992592248802672672) (lf 5704933395) (lf 5704933395)) (lf 974903)) (node (node (lf 1269787) (lf 8412553061706957799468) (lf 1269787) (lf 1269787)) (node (lf 104465954111648) (lf 999900281473581064) (lf 104465954111648) (lf 104465954111648)) (node (lf 14161633435) (lf 7969885243834116915238) (lf 14161633435) (lf 14161633435)) (lf 3162395)) (node (node (lf 3422871587) (lf 123157785346106) (lf 3422871587) (lf 3422871587)) (node (lf 1035941177416278150) (lf 8560054939110678544396) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7181459491) (lf 1044957171689521246) (lf 7181459491) (lf 7181459491)) (lf 3539285))) (node (node (node (lf 900799099506311300) (lf 11543085067) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693907620) (lf 126459138850916) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854107422429315212) (lf 7969732112650693017622) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 59930564976683)) (node (node (lf 11879456909) (lf 16644137080) (lf 11879456909) (lf 11879456909)) (node (lf 105015642742935) (lf 6125039683181291503624) (lf 105015642742935) (lf 105015642742935)) (node (lf 120960776315090) (lf 8560172043696106668064) (lf 120960776315090) (lf 120960776315090)) (lf 1153058410315186360)) (node (node (lf 18143888187405) (lf 8412724198492798189612) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 8560226073697495678984) (lf 14161600707) (lf 14161600707)) (node (lf 1810589) (lf 936849888971980842) (lf 1810589) (lf 1810589)) (lf 3195179)) (node (node (lf 11611185315) (lf 13422477384) (lf 11611185315) (lf 11611185315)) (node (lf 48933166948361) (lf 101165136265236) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307497681061) (lf 8560289158177139441734) (lf 130307497681061) (lf 130307497681061)) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 1335429) (lf 1335429)) (node (lf 3288653861) (lf 8486511192379956658252) (lf 3288653861) (lf 3288653861)) (node (lf 128107668906181) (lf 972865486348091412) (lf 128107668906181) (lf 128107668906181)) (lf 128108608643271)) (node (node (lf 112710479126669) (lf 1116994971229945914) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 7969624018563054534664) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 1044936278686892054) (lf 14966972615) (lf 14966972615)) (lf 16040902830)) (node (node (lf 945853788618670227) (lf 7822338307344378200092) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11584834533905444192282) (lf 828753600028393480) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526963769431) (lf 8560081973902582349860) (lf 66526963769431) (lf 66526963769431)) (lf 3219847)) (node (node (lf 6375596059) (lf 116560447045686) (lf 6375596059) (lf 6375596059)) (node (lf 125907840344261) (lf 999876089398591500) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332689952801) (lf 8781695110963702595632) (lf 53332689952801) (lf 53332689952801)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 8486511196778003169364) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12175328513094792527882) (lf 114361557975060) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 9076870068535266394278)) (node (node (lf 1187979) (lf 14228185172) (lf 1187979) (lf 1187979)) (node (lf 1466531) (lf 999873890375335944) (lf 1466531) (lf 1466531)) (node (lf 114912724066449) (lf 8560289131788860375062) (lf 114912724066449) (lf 114912724066449)) (lf 1728691)) (node (node (lf 1543675913) (lf 123155772080156) (lf 1543675913) (lf 1543675913)) (node (lf 12819292335) (lf 7305703361494888349704) (lf 12819292335) (lf 12819292335)) (node (lf 136904298930389) (lf 8560081975002093977638) (lf 136904298930389) (lf 136904298930389)) (lf 3211535)) (node (node (lf 6509830161) (lf 12214681654) (lf 6509830161) (lf 6509830161)) (node (lf 56630687899719) (lf 6272613637970259607564) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709622460577) (lf 972886383511928902) (lf 123709622460577) (lf 123709622460577)) (lf 3293515))) (node (node (node (lf 319495) (lf 1116978478555529244) (lf 319495) (lf 319495)) (node (lf 90673421238059478307602444) (lf 126450951569494) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713566560397) (lf 6272586621870053474326) (lf 112713566560397) (lf 112713566560397)) (lf 136904835916005)) (node (node (lf 1140957193) (lf 15301640203) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 8191029983444245594120) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728707) (lf 828753601639006240) (lf 1728707) (lf 1728707)) (lf 16712130743)) (node (node (lf 87421711769747) (lf 109962706092076) (lf 87421711769747) (lf 87421711769747)) (node (lf 140749837828256) (lf 7969849198544423469064) (lf 140749837828256) (lf 140749837828256)) (node (lf 120960373571738) (lf 8560226090190170095654) (lf 120960373571738) (lf 120960373571738)) (lf 3293467)) (node (node (lf 11476967587) (lf 126456320278586) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 936849886958714892) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007363) (lf 7674737355146901635140) (lf 15504007363) (lf 15504007363)) (lf 3277151))) (node (node (node (lf 106507) (lf 954863185621057590) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 136354877866086) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 7969741119849947774998) (lf 5436465223) (lf 5436465223)) (lf 13355929156955920744490)) (node (node (lf 14026940553) (lf 774704904928591900) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651925142) (lf 7305631303900850290696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775721031) (lf 8560262115688654241824) (lf 52232775721031) (lf 52232775721031)) (lf 893021)) (node (node (lf 33537050976269) (lf 125355869110316) (lf 33537050976269) (lf 33537050976269)) (node (lf 8338874188302428700867) (lf 8560289124092278980616) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832804045) (lf 8560262121186212380714) (lf 14832804045) (lf 14832804045)) (lf 3391789)) (node (node (lf 125905692565637) (lf 8486529204579442917448) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874249) (lf 972859988789870612) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474179749) (lf 8560262142076933308496) (lf 128108474179749) (lf 128108474179749)) (lf 3391851))))) (node (node (node (node (node (lf 548871) (lf 3309935) (lf 548871) (lf 548871)) (node (lf 3691372583) (lf 1117002666804592712) (lf 3691372583) (lf 3691372583)) (node (lf 128106595147973) (lf 101165404733460) (lf 128106595147973) (lf 128106595147973)) (lf 1062975421309026468)) (node (node (lf 1269899) (lf 12214255627) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 765696606900404250) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 7305703369191469744150) (lf 7449731147) (lf 7449731147)) (lf 7315693645)) (node (node (lf 1204243) (lf 7379535384781250838556) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 6125057697579801018376) (lf 16711622839) (lf 16711622839)) (node (lf 52232641372183) (lf 7674593222366639472676) (lf 52232641372183) (lf 52232641372183)) (lf 1941725)) (node (node (lf 120957017759898) (lf 136350985551916) (lf 120957017759898) (lf 120957017759898)) (node (lf 97926090784102505085681668) (lf 738667307118788620) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690001951) (lf 1044936280431722544) (lf 53332690001951) (lf 53332690001951)) (lf 3359031))) (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 7046750217) (lf 125358016593996) (lf 7046750217) (lf 7046750217)) (node (lf 128107132035209) (lf 765703198936973332) (lf 128107132035209) (lf 128107132035209)) (lf 135805324288199)) (node (node (lf 112711552966797) (lf 13422878792) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 738665108095533064) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 7674728322658879438870) (lf 53331750395977) (lf 53331750395977)) (lf 974947)) (node (node (lf 3691241495) (lf 9150503880653881835548) (lf 3691241495) (lf 3691241495)) (node (lf 104466155389082) (lf 8191102041038283653128) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332287332425) (lf 1044936279626416164) (lf 53332287332425) (lf 53332287332425)) (lf 3449251)) (node (node (lf 10805829783) (lf 12214517814) (lf 10805829783) (lf 10805829783)) (node (lf 125908377247941) (lf 6272568601973985820684) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025212121) (lf 999903583229689918) (lf 123710025212121) (lf 123710025212121)) (lf 3162439))) (node (node (node (lf 4630814725) (lf 819740903148535836) (lf 4630814725) (lf 4630814725)) (node (lf 783720904639398026) (lf 9150611997831264501844) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1679437) (lf 972885277557686292) (lf 1679437) (lf 1679437)) (lf 1908841)) (node (node (lf 1302667) (lf 126452897726550) (lf 1302667) (lf 1302667)) (node (lf 12550824099) (lf 6051207670890045292552) (lf 12550824099) (lf 12550824099)) (node (lf 941365585509941392) (lf 7969714100451206758426) (lf 941365585509941392) (lf 941365585509941392)) (lf 2023543)) (node (node (lf 2214764553) (lf 136349911810076) (lf 2214764553) (lf 2214764553)) (node (lf 17248542905) (lf 8560081958509419560968) (lf 17248542905) (lf 17248542905)) (node (lf 136354476007636) (lf 936849888703545382) (lf 136354476007636) (lf 136354476007636)) (lf 3227925)) (node (node (lf 15100813469) (lf 8412670162993851039802) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768159698950) (lf 7969732107153134878732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9445746397716005191840) (lf 1071967774337515594) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3211601))) (node (node (node (lf 1630343) (lf 954857688062918700) (lf 1630343) (lf 1630343)) (node (lf 130303739125925) (lf 1026943867457142880) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 7231844335302459260950) (lf 130306155323533) (lf 130306155323533)) (lf 136355080093924)) (node (node (lf 3288473609) (lf 15435874315) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091735) (lf 6272586614173472079880) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632852) (lf 882806692772347936) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1693419988264583272)) (node (node (lf 12550660251) (lf 954857686116761644) (lf 12550660251) (lf 12550660251)) (node (lf 5570617411) (lf 7674737322161552801800) (lf 5570617411) (lf 5570617411)) (node (lf 6510321693) (lf 8781695105466144456742) (lf 6510321693) (lf 6510321693)) (lf 3244321)) (node (node (lf 15235080355) (lf 954873077937373256) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 7969885229540465754124) (lf 44535120453641) (lf 44535120453641)) (node (lf 107598678076773038304280644) (lf 8560262135479863541828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440993)))) (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 954875278302806092) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455614601) (lf 972862187813158932) (lf 114912455614601) (lf 114912455614601)) (lf 61029942616103)) (node (node (lf 42334217805837) (lf 918836587625283642) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 5903588682303826657288) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 855785094336987158) (lf 14027448523) (lf 14027448523)) (lf 15906676909)) (node (node (lf 3422740499) (lf 102265050841116) (lf 3422740499) (lf 3422740499)) (node (lf 34638710399019) (lf 7674584199774221926408) (lf 34638710399019) (lf 34638710399019)) (node (lf 103367511432038939215052822) (lf 8781397866791225835556) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 210014640652350)) (node (node (lf 1302559) (lf 9150485880549023481910) (lf 1302559) (lf 1302559)) (node (lf 112713432342723) (lf 101164465160204) (lf 112713432342723) (lf 112713432342723)) (node (lf 12913153249393488019486) (lf 7969876242132420296752) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3359035))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 7046832137) (lf 1117004865827848268) (lf 7046832137) (lf 7046832137)) (node (lf 8560226109437932765320) (lf 936839987327189012) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 131407143526567)) (node (node (lf 7527046286980976582794) (lf 13691314252) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879686289) (lf 101164196724744) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502292496) (lf 7969885235038023893014) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 679987)) (node (node (lf 100615985488019) (lf 9150539909450900865052) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094009373) (lf 828755799051681800) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 8781695104366632828964) (lf 5973385289) (lf 5973385289)) (lf 3178765)) (node (node (lf 12819095707) (lf 1008906379203444790) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167502018) (lf 7674521151578461880332) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123710025179297) (lf 936856486981271620) (lf 123710025179297) (lf 123710025179297)) (lf 3293511))) (node (node (node (lf 11074117765) (lf 85770967367708) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 1117009263874359380) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 1044943972181000212) (lf 44535388872717) (lf 44535388872717)) (lf 66527500755017)) (node (node (lf 1433735) (lf 136348502523990) (lf 1433735) (lf 1433735)) (node (lf 1507506) (lf 828744803935240200) (lf 1507506) (lf 1507506)) (node (lf 1728595) (lf 936849887898239002) (lf 1728595) (lf 1728595)) (lf 8121147447)) (node (node (lf 1261056276323024916) (lf 9150404810258172526636) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 17248493745) (lf 891813890416492552) (lf 17248493745) (lf 17248493745)) (node (lf 14967005387) (lf 1071957877524906022) (lf 14967005387) (lf 14967005387)) (lf 3326231)) (node (node (lf 2617548835) (lf 12482953274) (lf 2617548835) (lf 2617548835)) (node (lf 927851487757353094) (lf 8560036924712169029644) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 6913040483) (lf 1071971072872398928) (lf 6913040483) (lf 6913040483)) (lf 3391829))) (node (node (node (lf 598025) (lf 1008900883859898412) (lf 598025) (lf 598025)) (node (lf 130304007577741) (lf 126458870415456) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 8560009908611962896406) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 61030211084331)) (node (node (lf 5436219409) (lf 136348770959466) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841255) (lf 7674539163777948139528) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311307530437) (lf 999900283084193824) (lf 119311307530437) (lf 119311307530437)) (lf 136905775325369)) (node (node (lf 18143888236565) (lf 1035922479141011500) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 8560199052099731406856) (lf 14161584323) (lf 14161584323)) (node (lf 1843421) (lf 8560081977201117233194) (lf 1843421) (lf 1843421)) (lf 3227943)) (node (node (lf 1351717) (lf 9150539933640156676168) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 747680004065902612) (lf 48933703852101) (lf 48933703852101)) (node (lf 107598678076773038304034852) (lf 8781587036667273412678) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3375461)))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 13690912844) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311039013061) (lf 855771894291628052) (lf 119311039013061) (lf 119311039013061)) (lf 65427854647335)) (node (node (lf 81000834017453136398098442) (lf 12482723847) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819243183) (lf 6493884492663606050824) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 936849887629803542) (lf 13893198023) (lf 13893198023)) (lf 7449960551)) (node (node (lf 14161207443) (lf 8265042150715703230492) (lf 14161207443) (lf 14161207443)) (node (lf 11584834534455804051498) (lf 8781388844198808289288) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526426882133) (lf 828759099465662500) (lf 66526426882133) (lf 66526426882133)) (lf 2105593)) (node (node (lf 6375612447) (lf 8412670160794827784246) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311491) (lf 909804095509004300) (lf 125907840311491) (lf 125907840311491)) (node (lf 1843297) (lf 7969930285327948841008) (lf 1843297) (lf 1843297)) (lf 3522875))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 14227783764) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 1044931877552914452) (lf 1663051) (lf 1663051)) (lf 131407143297191)) (node (node (lf 385031) (lf 116557292945492) (lf 385031) (lf 385031)) (node (lf 3691405347) (lf 909801896485748744) (lf 3691405347) (lf 3691405347)) (node (lf 123709085573325) (lf 7969930271034297679894) (lf 123709085573325) (lf 123709085573325)) (lf 2023603)) (node (node (lf 100066162565254) (lf 8412724189696705167388) (lf 100066162565254) (lf 100066162565254)) (node (lf 12819325111) (lf 8560054936911655288840) (lf 12819325111) (lf 12819325111)) (node (lf 8120967257) (lf 828759099599880230) (lf 8120967257) (lf 8120967257)) (lf 3293453)) (node (node (lf 14966841503) (lf 125356540198966) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172895966150788) (lf 828747003226963980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709890961569) (lf 1071964475802632260) (lf 123709890961569) (lf 123709890961569)) (lf 3195211))) (node (node (node (lf 1105927) (lf 10470088732) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 125351439925334) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 1044953867785797652) (lf 114912724082829) (lf 114912724082829)) (lf 8121032805)) (node (node (lf 1695919) (lf 15033491552) (lf 1695919) (lf 1695919)) (node (lf 30239992635415) (lf 7453160220494521352200) (lf 30239992635415) (lf 30239992635415)) (node (lf 1745107) (lf 828752502127362080) (lf 1745107) (lf 1745107)) (lf 7986798647)) (node (node (lf 85231410240267290920763402) (lf 837764095804915756) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140750240546992) (lf 1044936277747367944) (lf 140750240546992) (lf 140750240546992)) (node (lf 122060556353738) (lf 8191246172719034187814) (lf 122060556353738) (lf 122060556353738)) (lf 3195163)) (node (node (lf 6644097059) (lf 9150593969139103825978) (lf 6644097059) (lf 6644097059)) (node (lf 1035941177349128326) (lf 7969786150348663422988) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15504023779) (lf 1071978769453793374) (lf 15504023779) (lf 15504023779)) (lf 3359063))) (node (node (node (lf 109960357789828) (lf 11543863340) (lf 109960357789828) (lf 109960357789828)) (node (lf 1062946280693907596) (lf 15301689444) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898083468) (lf 828753600967917590) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 61030076604459)) (node (node (lf 14026940557) (lf 7379472334386467536924) (lf 14026940557) (lf 14026940557)) (node (lf 135801968320663) (lf 6493974564656153624584) (lf 135801968320663) (lf 135801968320663)) (node (lf 118761551708356) (lf 7969885240535582031904) (lf 118761551708356) (lf 118761551708356)) (lf 1153058410315055288)) (node (node (lf 33537319477269) (lf 123156845821996) (lf 33537319477269) (lf 33537319477269)) (node (lf 15235342531) (lf 8191327221019652587528) (lf 15235342531) (lf 15235342531)) (node (lf 15101305045) (lf 999900283755282474) (lf 15101305045) (lf 15101305045)) (lf 3244331)) (node (node (lf 15369281699) (lf 1117002666804428872) (lf 15369281699) (lf 15369281699)) (node (lf 57729259970569) (lf 855766396733407252) (lf 57729259970569) (lf 57729259970569)) (node (lf 125909316706469) (lf 8781650087062056714310) (lf 125909316706469) (lf 125909316706469)) (lf 3506533)))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (node (lf 2617548809) (lf 1008918473831350348) (lf 2617548809) (lf 2617548809)) (node (lf 119310502109321) (lf 1044923081459761172) (lf 119310502109321) (lf 119310502109321)) (lf 128108608643239)) (node (node (lf 112711552868493) (lf 954873081225707592) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 8559919828922833928200) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 1071957876451164182) (lf 16040714439) (lf 16040714439)) (lf 131407076245678)) (node (node (lf 5704425491) (lf 8265060165114212745244) (lf 5704425491) (lf 5704425491)) (node (lf 105015911276699) (lf 7231871349203642138632) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288983) (lf 8781442902787499622436) (lf 6510288983) (lf 6510288983)) (lf 3227907)) (node (node (lf 4228112407) (lf 9150539923744552026166) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342661) (lf 1044912086343385100) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332287299617) (lf 882809992917844030) (lf 53332287299617) (lf 53332287299617)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3539327) (lf 2483134469) (lf 2483134469)) (node (lf 102816082665643) (lf 1008922871877861460) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893214411) (lf 118759604551700) (lf 13893214411) (lf 13893214411)) (lf 8781695141208057757862)) (node (node (lf 1187975) (lf 14228217940) (lf 1187975) (lf 1187975)) (node (lf 1466515) (lf 1044909887320129544) (lf 1466515) (lf 1466515)) (node (lf 123709085556881) (lf 6125039693076896153626) (lf 123709085556881) (lf 123709085556881)) (lf 135255098540210)) (node (node (lf 5972877333) (lf 9150593952646429409308) (lf 5972877333) (lf 5972877333)) (node (lf 12819292319) (lf 7453277314084833198088) (lf 12819292319) (lf 12819292319)) (node (lf 136903762026697) (lf 855785095410728998) (lf 136903762026697) (lf 136903762026697)) (lf 3244303)) (node (node (lf 10625756950164884652048) (lf 136351656640566) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630687883331) (lf 828750301761896460) (lf 56630687883331) (lf 56630687883331)) (node (lf 141302345441441) (lf 999907981276201030) (lf 141302345441441) (lf 141302345441441)) (lf 3342667))) (node (node (node (lf 581639) (lf 819749693805658123) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 15435874390) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871693) (lf 828747003898052630) (lf 130305886871693) (lf 130305886871693)) (lf 128108608659657)) (node (node (lf 2214731789) (lf 15301959780) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578646) (lf 8559964864919107715080) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728659) (lf 8560036935707285307424) (lf 1728659) (lf 1728659)) (lf 16577781943)) (node (node (lf 102815008792731) (lf 8412634126500250615852) (lf 102815008792731) (lf 102815008792731)) (node (lf 1597507) (lf 7305793433487435923464) (lf 1597507) (lf 1597507)) (node (lf 122059885199514) (lf 8191327237512327004198) (lf 122059885199514) (lf 122059885199514)) (lf 3326235)) (node (node (lf 12013838499) (lf 12483117114) (lf 12013838499) (lf 12013838499)) (node (lf 57729259987013) (lf 999900281742016524) (lf 57729259987013) (lf 57729259987013)) (node (lf 15504007331) (lf 7969885260326791331908) (lf 15504007331) (lf 15504007331)) (lf 3318163))) (node (node (node (lf 221195) (lf 100064618528822) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 16643981418) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 8191102048734865047574) (lf 6376005711) (lf 6376005711)) (lf 1941613)) (node (node (lf 11879587985) (lf 94568469331996) (lf 11879587985) (lf 11879587985)) (node (lf 9076626847213796245654) (lf 7674566185375712411656) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232775720983) (lf 6272640672762163413028) (lf 52232775720983) (lf 52232775720983)) (lf 761917)) (node (node (lf 85837127663781805736280084) (lf 9150611975841031946284) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 8781695088973470040072) (lf 1613893) (lf 1613893)) (node (lf 14832803997) (lf 855785096081817648) (lf 14832803997) (lf 14832803997)) (lf 3457325)) (node (node (lf 15369281669) (lf 125357748158536) (lf 15369281669) (lf 15369281669)) (node (lf 57730333745161) (lf 1044917583901540372) (lf 57730333745161) (lf 57730333745161)) (node (lf 130307497435301) (lf 8781695128555888640080) (lf 130307497435301) (lf 130307497435301)) (lf 3457387))))))
set_option maxRecDepth 524288 in
private def p28204 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21405840ad810a02b2109c0650425111604584448437019410d421780ca085a10ac06504290866032821884970224125424581120912123c089048d0926044824887a3019c1e8413980c604e203cc06100f102ae04280aa8153021405440af810a02ba099c063026501d6030807482d7021c0b543d380ce0f4a1eac06707a9392e1b98e4a9c67012c7194e3781fa38da71dc04d1c753d161528ebe9e871a34384413580c604d23bfc80b0efd3d06100868d06a21c2270dc7191c3504c603181a702613a3603181a71d193cfe38c8e1c9e7b06ac2d781ca87af019c1eb47998e921e623cdc7df0f3532566a282d919291efe3ce87be8eab20843aa4f3b80fa038412b803f01213ce604381b11e513cde0d380d89e6b076c1004f33853e1a923a0c061009601d205dc74101753ade02480611d6d3cc60258e3e9e5f012c7314f2d882a01d2795c10309220362794c1031e4f124c06c4071804600740384f259d560252746ce8d02613c8e03181331d1b006c746407b809a01ea77dc0810f051cee05d873b10423bea790c05901063a9c77e4f1f80ca103431583d49e3b0d947794e258ada389278dc1031e2d3c663d487b790461eda78bc0890526036278ac58509613c4e07f81ca9e230bd41a04f0f80ca0a5406c4f0d87e612aa781c19b00fe3c0a785c0c51e13035c1584f0589423c12783c29906b53c1615186a09e07043416c87829e0300dc04a4efd88f601641b28efc9dff016477ec3e707853bee3e284ac9df3126c3504ef7853e1a823a2c74501753bd606080d305613bce33b843c9de316747174eef872e181a776c73b0175203e414880f0d613bae06a80d30d413ba630586a49dcf16742584ee581aa034c771c6250d493b8614b8ec68ef71f7c3bd4edf80c606d409947a590221e923d8c79d0f613aae75580ba8e7b1cf405d471d862602ec38e81569c5f02ec2588e2f0e753b76172835a8f4f076c3d34239862608e2748c0651d213b6e04082389d9b1b04766479190521e4276cc7cb0f3a1ce239bc77b0fbe1cda758c08501ea09ac75847258e4a1f2a76bc1ef05a13b5614a82129da71b9c768c701102a20a441347718ee206fa394c7290fa53a4614a8e909d9f13342d14ecd8d921b9a40bc819102d1d0e3a180ba8fb31f643f5883c8f9f20a43e74ecb838e0d6a764c6d30b0a1c42763c1af06813b1615a833306313b0e24a86a09d8312843504ebf892a0362754c0f11d513af615286a09d3f018c0d98e9e9cc3012c7304ebb83a61854105476f90221dba75cc1b305ce04de03181369d6f03c4038478380b602ec3c1812c8f1f20d43c74eb581aa0d02398c8230e61389635887011c4a2032759c71110671c0471288329d63013c0544eaf8eda1dd641187749d5b071c1ae4eab8e7620843974ea9810a01240544ea78f621c9605d87250e891cfe39f80ba9d4b0d8405d83c30e7e1eae40887aa8ee71dcc3ef87ae9d2f0d9428383c69c6f012c71b47bb8116123c06c474990221d223c1c74910221cfa391c0bb0e860aac39187828f4f0a8403282e504251d6e402875a8eaf208c3ab472190421e9a38ec75710461cf2003c1590eae1d6c38e87210e7a1eec05d800708711dc605d8e970ec51d2e3a588050ee13a8e39187729d4320dc3fec8290ff93a7e17381309d3b03d41584e9b8ee602ec39187429d33107c03b4e9790421cea74ac0c306813a4e03282a11d23076c109407780c201da747c0650542076c10a441b809a106a746c0f900e138563648e148f1b0e6c2be84f28e571cac3c64e8b83ca079c35f47298e522072744c5670376168a743c8130e5b1cb441986c90e213a1615c82ce9d071b7438b83090ded3a060ee804f040139fe36a87108f0f20d43c34e7d81ae165273dc7cf10521f92374c6c10dd139e62b987089cef04ac16f47d190321f423a8c7290ea139d6037852315b539ce0e385cc8e4f1c9c3c582de9ce31f343ebc8350fad39be36c851f0256142a736c29d048939ae14d82468fcf15f434683a708d9133640b88190fcd130e26180c5099939a6362851509a21392733c01b005e0ec2732c325065202240ee829d048d398e03080fb00e13986030842900ed397e32889dc9cbb39745b883e516d139761fc8b7507d22d9a72dc7150cd9396606280d503950fe61fc83e316d90f3e03383ce80e7018407c80729caf1eb472ac8050e95394e1e88e518c3a189c35f4e4f85760b32726c0cb01a200ca3f9c7010fe6206441541df83be078435f4e4b80ce125c1e74e498de61532723c061020210940394e4589420362721c57908e51bee38b86fa8df31b6c37c4e4181f2069c0e54e3f81f238f603080709c7703e4030841f00e538e62bc84769c6f018421380749c6b1a443844e3380c203ec03a4e3180c2108403a4e2f90421f122e0c2990d4516c62e085b90e1116a62d885a90e1138b60308491081e0f4220dc06101fa106c0394e2b83fe07dc0194e298d9e14dc3744e278b021c22712c8351049388e36086e70bd2388640a87f190521fc212cc2591c3f1c043bf880b105938763488e1b8af21c2270cc11b030d385e25c84c101b13856373870f1c27204c708c8351065383e36086cd0a4a1ba2706c6b90d6a190431d82a30425382e7058a410a2e294a705c51d0a5228da704c6c10d9e1ba2703c4d909b600ca372c6c10dc9) (q (ReplayFast.packedGroup 6 0x20e25dccbb9198941ee16f86e9103f1cac40f5079899611ca394c72909cd3f8601380c702713b467f0871e98131b047684bb9981205d45dc507782de05c45c84bc382e62f0a83ac29b03c60852839c29520dd20de3428697100220dc82e41eb8d0a08dc406878f062d07a60f481eb0d7d41c6040827f0e8541be0ed8214a0db120c1b283c71e3210f2835c5af0b293e161b58f84a0d318541e25067810612143f55065845e3532831c28d03461cfa2cdc59b0b3e2dca830c2f10271417e0d7832102d54176368870ea0b703fc82cc1a901b1415e2bc845b0e11415607f905383560362828c49f07a9413e24884c6a09b0a4c12f904b83ba09126c5c34d068a362a824c6551405411e327864913fd411671086e68bdb17442f65043889611245c95041973605145c0503f84462e2281ec22318f940ee08080f3173140e601b844b01251cde12980910e6e3b6a81bc7e9104d40d61508212a06704240868b82a063119c264502f80a600ca816c5dd20571b7c35f5029818a030c350502784fe0744127823aa04b122c30683c2a047035c0628215003a01d2810c1ad022604e21dcc4970771407e33d833104620c8a80ec26f203703d40565019866638247098710a02f1604053818ca02b0a5c1a0500fa01e0d72809c4a10b814046708870ca01f3dcc2e6500d8b9e17a2805c4d10a26139a804c5851d9220f62d187e910791f463e88838a00f1c5c38450058aee3f0a801c57709e5400626b878c9fff135c27943b986e60f421d7c3af003e0ee27fec0f701593fee028845d06da0ec27fcc6bb0c0d1c5638a87089fef15c426b84f49f931a047e44ff58f9e1fc42f386ab09c93fce26b84f89fe307ec1684fef85760b427f6c573014e05940c54feb874213ea7f4c7190b853f9e38c81c706b13f962ba81650ab13f8e2ed80329fc31f442734fdf8d921ba27eec3891fb71e8c3e34fd98ae63d0a7ebc5db0bb200ca7eac7fb10193f4e29484e506fe063423b81b9094616927e8c4d70aad1dfe3bf87949f9f19fc3844ed19da21b927e6c2bb06453f2e0ee82469f93020c0408fc49f8f205c3744fc58ba219f27e1c7190e113f0615a833306393efe14e83211d8d3ef604280f301b13eee2b9855c9f730dac20283ce9f6f01440554fb58e621ea27d9c1ab02023c9a7d8c05b0a0e206472b812c9f5f05d4048433585060cd27d6c7430f360cd27d5c57b031936367d58d9307ea36327d5c3e107d6363a7d4c04901551a7e14c84950d3d04c608981309f4f06b4089816a8b971a4423a45c58b961c142e24fa5852e0ac27d1c119057605aa7d0c0fb1c6301347184f9f8bfa0ecc1db841d0ae213d27cec201057a0b3a7b1c36b1ec53e6e0718041089e02527ccc16b0236155a7cbc2b101ae131a7cac5bb0e113e4e21280789f2306dc2ca463382060ac2316c62d0c661afa6d1c5e10d7d0dde1bb83750d7d1c7604082890e39325664a8da29f1f0dc41d84f8d86a61c227c5c49107a13c361378f0c9f130d3c3844f8785720b327c2c40707a13e0e23f87ea9f030ccc11e4f7f9d3e3df600d8e3c9ef70a641584f3780c63cda7bcc57d0e113dde19d80d89eeb1aec1674f73852e06dc7944f71836e39127b7c59f09553db61b083c09e8b06cc0318f449ed704cc01783ce9ed30dc41da4f6789423d2a722c2a51c893d9624e83d49ec712741e74f61889e024a7afc0fd1c793d7624883ce9eb717f47acc6f30cd93d5e13887089eab1e3c4064f5380620eca7a8c6f30a953d3e0ef82009e9b141c0964f4b854a1a8a7a4c36b07ad3cb615d83289e57182c1eb4f25809638f2790c6111e3b0d841e14f0d88ce02b2781c7c509553c063f985ec9dff1a347134ef38bfa0ed2776c1b3026d3b9e1b583b29d7703dc23280ac86e30dc41b786be9d2f013c138846b015939760ce87ea9ca7120425643018de619aa17cc2f90d6e0c023b9c7730785001e0418006906b01f4792483180ce394a417c4831e4108e60408238905b03a4786482b88fe3b9a414c0831de520960418f1c90470a34781482180be3aea40cc4851d2d20463238e5c9017019c796480980ce3caa403c47d1dfd201603e8f0087f30fec1fc45eb8d8617aa2f6c6c30bd9055e03f8156812b01f404a423b810208ea0acc07f02b1056e03f815a8787017c1e1409180fa024221dc08308750f0602f83c0878f017c1e343c580be0f12105c05d041504b602d812c8873020c21c409380fa024a04bc07d012d13a636284e889db1b1427644eb8d8a13aa273c6c509cd08f6040823c887b020c21e46e78d821b9a375c6c10dd5139636284e48bdf1b0c2f745e78d86179a2f4c6c30bd11e2e40c878a900320a4412477d90521df200ac81100291d1e40887468fd7208477647b5904220023cfc8210f691e5e3cf87968ea71e7c3a947e98fd61fa23e9c7eb0fa51d863f587608fff202c3ff47f990161fe23e1c80b0f851ece40587b28feb202c3fa46b1906a1ac20ecc83503b11fee41a87fa8f3b1e7440447e18f3a1f823e5c79d0f951f7e3ef88068fbb20143ee471b90461c6a3d1c8230f451c064188700904f20bc3804825904e1c02406c8250e011dae41687008e3f20ac38046b1901a1ac20ecc76b03b1005638f80148e371c6c00a4f478626066c14483349e3f124478f4ed580ca3b52735c0891cd539b60448e6c8163) (ReplayFast.packedGroup 6 0x334030859516a942b65a98143159d21ce8508872a15330548548aaf00c60184855c13b159d42a60318c1500c22be260acc150282051c5fa4c15982a04f463250a584161d2c09648519c4e2142850c0d1019a1652702c13d192d37d60a08cee90e721cc18590a89aaf01845aa4873819a03442ca90ab00c6355c18590a1214a220443988c69acb01941858d4a9aaf0344067806700ca182c3518df51ac6355c3068d649beb38146fa860f1bed381630886151c0942ae37984231b9542a674c8dcaa14f36fc30a8dd6a14b0344067806700ca1b6c3508642a147019c6df50a18dba2ed23f1c7e31cdd427e0a0814717f54276384857f0b020ec284dc06700ca0fb41138d52a1332b3409d8aaca12f2bd41128af6a12b089c1178cdaa12715d43844c37986e2ab41138c289ce3142c73884e49a0f341c1138b0ea123033405f8025002e072c2bf870905a60b3c2fd86bd1f3a13e434883b2a11f019c031806119262d3c0a08ce8a11b088c10f8d16a1171a3c0fd90899ff20b32843c06500c60ae417f508580c6018464b8b51028233aa840c21f16e941ee0338065206f175c3204fc780ce01845a78f11844636023f1c7d70fc53a6606880bf099535ce21480789ae300741094335832a0cd26b5c24b05820c9269ac1ad026534c62ba818c9a230d841ee83c098b7012462d4cff809a3a62671c7a50f71333624f83d0999318ac8374cc599c6088c66f4cc185423c42352c0c501861a9239ac10b02e60562002ce8b0425000e1898253000a055c001800f0e6d00163ae875b0ef61cd411c800501211cde13f8736997f0d141914c95850e082a62ec19f0259316e07880749867018c099802701b1309e032821500520362608c383180f17442f34c058af61722600c7031d952fc638381869177175c45d4bdb857e0b425e8c691014e09da5e0c393074a00ca5decdb716b20f846e146198d2e1862444c89b0fea3f8406480c70682032401482130196022c0448889192a0ccc6b888ed0d4219dc6d54bb98db62ed638b86f4830b061444d4baf9af22f841298d8697571a5c64f4a878fae142a45fc56b024241f245dc65f0c0121862b186c510c106160c288f50e2e1fd406480c7017a0d04158835690f721ec5d78449175521ee225844d194d21ce0958c9a90df032c05e84ca90d300a41094671a06e168a0c2c88917ee06143fa8cbf10b619c443488be90c30ad44304869846e1a1415a832b010a02242b58a8717a205cc61946719176061465f885b065615ac36786c1198a19c2432c6bd059d218619981ea908b1f4c27246738ad223222d2c58108e5133e40088150dd506163fa886117ee21a40c288450ad60cb415a86cf099e21bc38c86730b49214e60a8c0702e22e3a2d2c869065a15ac360886510f6200440a86cf0b4919ce437856b065a1b3c36085791f9e19c640088150b4b14c437444cf8d82022c04485290dd22054400887b10ca133c40788730ce219cc6b944cf8116021c2678fba830b1b3c573886f030a15d45da41858a52158c0458085010e1ba440a881d0f9e1fa40c284e5037216940c5858110ca113c2248bda8feb3f8418588f510a6226c3fa8876976b022c04384cf0ab906160428087030921ee34188728feb21ec3fa4ba7810a0224347907a90f703240148213069a0d0c4448085010e061442d8bb517720c4c43d47f5810a022413b82730cfe1c1c347888911da1b3c15a87f4974714ec27947f591be17440f786c11782195c3f787f50d62206c26786e50a2214c427a88be90a7214c44d4b31810a021c2bf818a95cf02140439080952b1b041998e1490a7032412680bd0562214a43dc085010e2e8c5dc485390a61c1465f80c9018e21ec5de48c99f8e1c7a43dc0c7017a15bc0e548539fc20064429834d1c7e21ec46480c90052084c0448087199233341118ae690f7006471f834d197e032401482130112232443d8a9516622c641148d309663087c10e8b2c952b03240148213011233fc6888223161121ee46480191c7e0d141a680c90052084c126808501123d04598885b10f62e2c54a813d174d21ee0428089010e05cc0478bf1184e0b6443d4b31811235ac69a82231661232611b88ec90a73f8418588f5197e304442988c9176a216a464c23706260c544644ae38196031c04580870b2a156a46ac6bd05a1232646a88830a6e305c09588c890a702f400c8087180a08dc71e885311aa06ec62d8c01027a2b8a602c089010e31740448087198204ec60250838ba217a2608c719049a032406380bd05622ef61a0835a976b02245da8bbd02e205cc6084bbd976a02140448b8b02de2ef2840c57b038e062265fc575197d41fe38f8e77902e3f7a65fc085010e062a5fbc08b010e15c465f4bf197e239dc1a28bf69cef2fac5c0817117d92fc65f8831317d51b6636c8e76a0fb134428c84e69eab15ac36c812b0a3204842858e7109cd32fe26b855c97671c1c0c44ba397660b645f58c5b02ea2e8a601c61b0d7d2ece0428087197e300c0ba8bb2950f0224043831b150e3d523cac7ff0f292ed60428089010e2ed4660817518092f062e88bc0a0f707ec13c4fd59faa19ea419c2df103e1b9a387c8330e1d07ae19581eaa0ef1aec1684cc591da1a1443b4bc18cae17a25dcc085010e2f045dc4c178d9e41ea5e0d077182e05cc5e047278e4e))) (q (q (ReplayFast.packedGroup 6 0xf940308abf069e1bcc1de41d798760d3c033859b1896019c0308ab507fa313c3798065185a0f640eb866c98fb1c24378854c987730ec2cdc3d90b360d3c06880bf0996311e6128f94988b16f474c4c3b80ce01845578c3b07ce30f22cdc3d9004a005c1a784f10ae60ec21a7c34f07b2009400b859b0af215dc1d88c45188d31e636686e8988b019c0308c79156a0fd46224c7987d60f74559459b8b360d3c1ec80d1017e131423088a3188f019c0308abb189a0f84623434f869e043c0318d5318f20fac63e8c870446322a643c10f19f631e263ec06500c633ec63e4c79821e019c0328063190e35546b28c78990f0d3c6a9806700c636c41118c869b63043c1a780671b6235946c94d7b84a635ea6d8c2231aa536161118d849aa7043c033806300c2354c5b48cfb15b5354e087806700c601846a98ad51acb13fc4654d5389fa232a634ccfb1541314e1ec88a28b37019c2cd8c53189a0fec6254c5387d60f9c629459b80ce01848628ab4869f0f6406880bf00ce018c030834f0b3631a45a78acf16a60f745a684cb184a16c46a94c698b360f6406880bf00ce018c2658c691b7a05146494c698b360f6403183e107d636c461285b118d1166e0338d650b360fac1f38dc88b3736f41fd8dba869f043c1a7859a99f7141c46543ff99f6377c1ff8de099f70fd41fb8df2995f0f841f683eb1bcd166e2c1834d0b8e166a461c3eb2021166e1ec8e990b3632bc451806300c22c045b88adb0b3a141c4614caf80c60f9c1f58cfb028232da2cdc3d91d32019c2cd88a3195e37a22cdc58300ce018c0308afd16d2166c56a84ff118540461f383ed1bf9309606880bf184921ae15382231a0920d641a812910d52d0610e8b409e873a1c7664e158af20ec26b2c06700c22d3c5a983e316a1354e0a18af896330194030828104fe2c62584c25304ae2c22612c463098d2ac6347866c9503009400b83b50d1a0ec2470c4c70d1a19b22f5c025002e0ed47a183b08a130f642a545058dca404440943bd87b219b21b3c06700ca355485a8d5285b70b6c1fd83fd1be50b6e6f483ff1bd9043e087806700c201bc55a41d78bfa087c612410f80de043a0eac5fd154d043e0308abd07b2043c43988a30a962aea087c06100ca2aa40318aa1155e015c8638aa50326050c55d85ab1572234c6b2847d07ca0f6c07686f3021e0ef4282850903ae0b5c0ea808300fe2adc2a98aa285af01840328aa9051a0a045588343155907560c987431d4607520ebc06115762abc379806515522a040e781d702222a9c3f788130bfa17ac37288e083ab04ac105411183ae0754358410f80c20194554806315422a0402b8841119e0b5c16d828d05b21cfc3c187ab0022043c08883c70c2e184c86442db80c22a0470a42d78c2a0a3c39f87ab078e00441b483670f060b6c16b90c98dca1ac440950c78b5e16cc862cabb07c62ae2861c3d91d3143061ef8b60a17f174434085e8a177175c30150af8cda19ac2eb8606a143033c05f866d0d1e0ac2779c7b70ed9190e2658c548c7f190c359863e9cd30fac6e04df1992205046734c69993205046764c1b804a005c77944a989520fec1ec887301a203342a585951be122be384868d115d23a62fc87089087019c0318c69027a306a254c53500ce12a40308b6907b242ba2d1c691014e11da254c4a5095221cc1f183e507ce0f6c47886eb102a204c40e87cf1c221fa447488bd0ac639a427684e50b461aa4269813b10860194031806100ae2b24388870d032a0a3430a8ea7078d23a6474887307c6129c45783db07ce0f6403090af21422d8a857c8730a9542861d3866c91d321cc47883e507c61bac40e87e9102a1fc425388af07b60f9c0308d5716ca2afc85083a711b604ec2d186fd0bce174447450a180c20f941f183e716f20f6485050a989de150a851c57f09f14286439854ca12315c43844e71825637561048c769b7f019c0308b4f07ca2d5a6b2c06700c22afc1f28ab49aaf019c031806115be0f9456a4d3980ce018458283e515f9194e03380610ca60ef45b64ca387e6328a439d0b710e532c60308b4c91a7019c46983e707e63112469c06700c22ad41ed8ab29103018c03090a890e7234c85788810a7e21cc3798717196132f60dd8c649963018c8488c1491a721cc4658885025642bc379806300c22b3a440c873110242bc2a286611a71220685788730de601940308b1d215e21cc03286f300c631dc0328879827a30aa439c717215e21cc251806700c2229443c853f085e0dfc18590af0a221bd436386db2142428c6b288810c223752440c8811172234c463856309a204ac73848a58dba0c245da4879914a21e263fc3e707ca2df2452c87300ce0c2c8508d5707ce36fa43cc71700ce0194031887921760c2c37a86db2142229463f8cb10c2232f285ec68f0e1142ee09588a09be3019c0308b7707ce37c2657c06700c60f9c657814119ed42e626884e4a15f0c2c85750b78dba0c1c8434d39910a08244724d0580ce01940308b211a0a08a469c50b580ce019403083e307f62c82859c21d043e2d0a5f7c06500c601848598ac902962fba859c06500c2051409f8aa89147228c46185351141228e28f8523114521ce1858873215d42c6463820910fd42be06880cd00c642bc85881450b2a326a858c0d1019a16546e850af81a2) (ReplayFast.packedGroup 6 0x396c82b4459811a0f9c1ec806500c2009400b83b1150221ac22c88ad15321bcc60d88e115ea2bcc457821d15ed2a661ec83e715020094046886b002e0ec422c88ad1a7223862df9056915b0f6463e486b87b22a0401280170762128c06680bf10d6390c2c0854d03961bcc69c486b804a005c1d88a8108e512a60eb886b115a22ac28384a890d7129c46b486790821cf22f5c17502de2eea181c10f027a0c0a200cb0f069a2d02181c10f027e01842dc81d7021e0f6409d8b0106062d8c1ed83df16e22de474c84010b610c0e030810f02762c040328b250b720f6406680bf004a005c2f581cb06a20d145ae82d9213a0f6403280630e0e2a0427a88850d6a1af418145eb87b2043c2dc806102762c041e383510bd516e608780610b72219c09e813f16a5219e2dc81d700c6018456783eb193116e6087888100c2075c1ec80630b722b3c1f38c451c0916e6087813d0b72018444081d707b232c41ed8c4516a1210e00b88e9076516e6030810f027a0f644408c4516a20b4c00b83d9004a043c09e8dbf0bfa0ecc60d84f1004616e434882008b730194030810f027a2c7444080630e120d2c17c8b4b05b22212252c453098d0d9e2dd85b50e11075e0eb810f00c6019c1b3813d19250d9e25281d707b2019c1a685b910ce0d9c6c983fb108636421b3c8670b7212940eb83d91086088c1b34843984a210a433c3d90b72075c252834d188a219c7ad886a90e3033405f8017039602ac2db846b1f85219e1a6806700ca219c6ac82231b29219e1fe909a8b7312940eb810f0b7204f40338063194632b22dcc34d00ce0f6406880cf017e008c6228d8d218616e427d88e117f6131c3468691048e232c54c887110ce0e0c28a8dde9533019c45e85151af62f9a200c30b080123861ec884291a7234c1f983f71bd9234e6ee83fd1bc1210e06880bf0b62132a252c1d7094a210a451c597114521ae43580671a0a087c68c44a583ae051c08741d780ce01840878063169e2b540eb84a511a5228e2ce84a88ca705d432948418102074c38d465381be024a252c06700c2194c5b4806315aa04241ec88a3094a3a645b344a580c2019c0318ad5068a2d6c0cf806516420d3459e828105b2210407784a50f06208c03e8aed03022a6a252c4a511ad228e030806700c62b54084865316d2071c420c06500ce0184590806315aa033405f8f3d03962dac1a683450b7a068459e8b5b16ce0a0407782d908fe21043c1465380c2019c031813f15a9075e087806100ce018c56a81d7027e2da22f5c7091fee2a021e3c025002e15dc70a41d780c2019c4518b6703ae043c0318ad5169e0f640128017025604ec0948afd0b6e16fc2d78b6b0bd61c2432986910d1e0ecc33683c68ca711fc032806700c22c84470865305020a346c546539566019403380611642033c02b80230e7e1dbc3298a989567033c03380610046020454cc24716652386033806101de0d3459e465383a60a1c1ec820b0c1619ac32945eb8b7e16dc1ec86f30a7a17ac1e348a383ae0184033806315aa043c45188d382762bf2451c06100ce018c56a85b30b7a2dac27f8b688c87180435c84f883af01840338b4f00c2019c1ec88a316d20c2c2a5410f87b2034405f810f0996075a0dec1bd0e7d075e03781d711a50f1e0338061069e2d7c5b383f116d90d3e55b8b6507b62dd2087c06f03ae0d3c087806700c20f1c3218ab500c22acc03088d30b7a0f7c58286f30b762c7c1ec87090b062382321c3c700de075c1a7806700c22d3c5a68af907b616f45a843c78c8601bc0eb834f021e0f640338061032e30845a78b4d09120f6c1b08b510b6a0f1c61a8c2d153130d639c80d1017e018402b802100fa037c0208745051a0a1c2638b4b165e111c049816d02e2417c57443c780c2019c5a78063159e141c24480d1019e1ec41e3860b0c2a1a8c5ac4c2180de019c0308c21156930b62dd8bfb0e1130861a781d700de043c67d859a97f7034405f8467098d1ece14087b2963f16d44694ac180c6018456983db15b12ade1f290c091a701844698ab891c31c0c38384010b911ece1438b2c8b370f64031806115a60f6c1ef8ad90b362b7a321c06f03ae0d3c1ec806700ca01845908b1d163e0f6c1ef8b231652166e2da85bb0de61c24200c0d1017e238216bc2570129075e1ec82d7021e075c06880bf00c610041f384c719f62fea200c06103ae043c0318c6885af043c0eb83d9069e0b5c2cd85790c8610043d983ed188e31523d9c1a109120344067806500c2015c55c8aa9185a2afc22984650b7a184455b8a8b154a206406f87ab0e7e0a3c3508ac08803043c0eb834f18760b5c2cd86430a0e0dfc28886470de6308420087b310361bac4674c21869e30ec610859a985f2e24611c223171930861ec85790de622bc1ec866d0bfa308c032822304523082611c0651852087c61148afa1423e22321c57907b2018c6238bfa8b370b5c0eb8c3b07b20d3c2cd83ed0c860f6474c86f3115e30d48508f8909e23922457c065044630ba321c0d1017e190a2cdc06101a202fc2658ab885af043c0eb848918760d3c1ec806107ce0f9455f859b074e0b5c2cb8e4885af018461683a705ae018c55081a1088e0f6402b872501c603b45458aa508d239242df88ae8e4b1c942574c2d80fa020c545845d156d166e0eb83e71876)) (q (ReplayFast.packedGroup 6 0x44c69a4aff8ac6402a57ec0f71e192b0607d8f7e900b03ec40540dd81ba201254dc6c11c5109a622f8269153602b400e801f048e035c222455b82ca156a559c1650ab21af41944a9b81860314123803108892a6624e8fb8952314ec2e14a8f838e3012540c1db0425280629d84d7200527f614a821891d30b8c10b48e183b6085a462c2bb0649230e07b80ae9173126c79948af83a63252456cdc51bb219dc6bc45ed870a17b2451c8a314ee1a1c51648a38d061a04513450d8a2e134428645eb8bd62f0c66348718aee13d2436c3e711a5204636f85d70c750b6e16d881090d70ca412f8e6487f30b6c5ba83f916f10b6e46182da90cf280482389fc90c701840788e4490a303c47d4484384be17f441ac1dd04011f9e2b787b389ae156238ac5df0065141636485048de30dac7ae46ef86c6112421c469d8c46333234dc1e31cd5179e07c8d728b77044c74f42f38116018c17b82f31d161afc1bd80328b7318fc31d82f7027116d634d80d70d3916c614a82148b530a0c0778e2e8b370fbc227804101c611f41b0859b1a221ea43d587a30f920e1c29584aa8b370fbc227804101c6146428f83871fb612aa2a6c5190a3e149452144c580fe017c27e819d1d4e3442230cfc30395100607d8d72878f01e403b80c5077b007c1e743038d0e179a0ebc6871c45043e06880bf00c60f640eb8303077a0f1c1f583e7196e132c1de830303ae043c03183c707d6100422ec14718d910061ec83c707d6018c1f38cb707c232a461285b0878f018c03083d915b60f8c1ee8ad915a6309462983c70b522b7427e84010e2a233a200c06300c214e456d43bd80c6018418185b903ae0f64032845d080211845648ac5188a0ef456c834d1aae2b347ad859a88c3018c1ec80d1017e009400b83e707da118426283bd18d632e41d883b306a213c4474446187b20f841f3854d019a02fc031858108c2072c635446180c631142308c668a9b0f6406880bf09960f641f683e700c601941de8c7b19723d6c37988af18e60874644440188ba018c18185b903ae0f64032854d07ce0fb420085731d3231ec65c86f3115e088c644440187b20fb41f3806301a202fc0328025002e13141de8c7b19720ecc2fe84008b370874563454d80c20c0c031845d21862b6445188d688bb0c0c0eb810f07b211742a683e10b6a16ec2de80630e1230940a38c668a9b117418185b903ae0d9c1ec8c250b3511760318061060616e40eb83d9077a117456c8d570de612a40eb8303077a0f641e38fc28a130ae4168445d87b2075c18183bd078e018c2dc83e707da32e4379830303ae0fb403183e719720f642dc845d115e322222ec30300c6075c1f38065044631ea200c21f18e50ef60318ac107c20f9c653434f8afa13e2181c10f027a075c1de8303021e16e409d8401069e0f642a485771fe51006284834f87b20184379834f094631143f383df15f50ef622e8303021e0ef4377810f027a0f642dc854d06063d6c62283bd00ca01842008b228ddf0f6406880bf00c204f457f8c2506ce132a2a6c3bd060616e40eb810f08ba04f41ec854d0f66018437886ef184a2bfc2a585af19f62dca378c0d1017e0184421835109962bfa377c13d07b2153427887088a9b01840128017076a0ec4540854d106a41ec37785488a9b1bc42a688438b7616fc57f483580ca01843f388350c222c8c6228af4906b22e409088508f671bbc1ec853d10e6141c3d988c50cb21f9e0308b75188a2c123d9c0d1017e019403083a720f613144638b750c222c8a22ec13b021d11663868e130dd10ef6087813b03ae0f941f383d9060616e41de845908ba3d4469c445d819a02fc0308025002e072c1a8845d07620ecc27887090bf21a3c0568a9e88bb0d340328061002e008c2c0870908d61a445498a971e8208745484459877a075c1f283e707b20c0c2dc8061078e11642df87b308ba2a7a3d9c6f30e1212a62fc866c88bb071c438445987b20f1c1f3806500c2009400b8af51a721bcc4578af708b20ecc2fe821d15e5116603083e7151e11741ec8d390de6128c33687e70a910ef60eb83e709460f64181810f021216e401e845909e212a41de853d0f6634e441a87e70cd920d6030806515ea0f640128017076617e42fe8af3043a3e2457b47b389e20f6401280170b7e16bc3d983b311d20f941f3806116de31fc225850711551ece2d780e3011a01f41f2847d07ce128c1ec80cf00ca018402b8023088e390c34882470f662ca45b78b3718fe0d94143884103421cf23d9c07d00ca018402b8f5b069a20d458d8b45167e2cb43d981a106ca219a41ac06100ae2c645848834877b13c41ec8025002e008c1de8351069a1c2442183b30d223d047ac83e507ce019403085ac90870f941f3806500c217e42ff85ad96522d1c10e8b14877b13c41f383d9004a005c69c86f3077a0ecc2fc8862877b128c3f383bc89530c0c0eb85b908b213c442184a9074e1c243788351077b0f9c1de8d38895316b42544863802e0f6401283b3011a018469c85fd115e2bcc13d8af704ae21b4253886290870344012845b088916b60eb830307ce034401285ad1a72238422245ad8606075c2dc845909e20f642d685bf11c2009442145ad8606075c2dc8459004a13c41f383d900c2005c43583b30bf21c242d68cfb160521ae22c83d9074e) (ReplayFast.packedGroup 6 0x432e33b823aa18f146c2ae415d82ba061c0d3811c899f1b0426750c586563b12861c44108d943061ef8b68a05715d426f8163205642d6717855ca05715d48158559088a058c72650a1a0fe0b3a84ec6df1d761afa846c36b20fd2cee59d8b0d211a340a2edc5370bb5426e17f905f822e1afa6e5d05f1b9542561f283fd169d420e83b8602a0ff0af415f8032a0bb0e648314ebb858641fa700c0511d752cee82e8b3a9bb7380c6ed870b1c0141fe1628032a0f72b7c2838b6ca0f30a8c10a44598d921162835c6a909c941a62c1902aa0c72f6c16882bd0065417e6e7870b1b494176114821d1639416e5ab8d8704463532827c1fb04f5169605385a493cf14ac4f34b3b9a6e423459d50478aea05842ae46dd8dba411a7cac6c91f29412608d86bea08f0b1417d5045a02234dc1138b3aa06316042e5502b8aea155a80fc09b0311406626f8558a02308941178b1c8ce71b0428b86729eef0ce47bb500b8af63f0a503ca0714c53f8e3648c9493e7127421945398a7214c44f649eba0163f8a297c9eb0a5e14644f949eb946a148c4f5500b8a5e14644fa4fe39472148c4f74fdb9f963f327e9c1650ab93f16336863a9f630dac1e946798ba219e2325c64b14f93ebe6b08d9b04462de27d4c12b1931366636f863c9acb1c646b244af9db212ba6afcd991abe088c5bb4f9f8e3215ec6b247d982561c3636987d90e193e5636986d513513dfe18583589ec31edc3e34f558ba619ea5ddc6c117751c562ee87149ab335640194f5186623c360b283249cef0e5427c4cb780a60ecc01882008fb31f642854c958ba21a0465b4c218d9230822f4cc950bd120e67648e7710712a1e5438812996f195c65b4ed79db212aa629c7f11dae420a2f6cc530bd93b6e05d87dd0b1d35963498708907b1ee421c4711907a1c42164c2c91aa925f66b286850d0225f2753c5d10cf51fb63a987ec98e712d46394ea18c9640324afc371076524a6494895e9d3f0ddc1eb4e9d854600124f3c5350a3e279a4f8c52f0a3227c25f8c2bb02ca399472788c50aea05941a3834517e21c223f1c7e30b413a6619882311f990c1e1838e849d0f2f043004e6b85ca0c8a72dc3a50c0939262b48a209c8b076c3204e438e060d72717c49908891dde0e880150eee3b6a714c5d70c09290e0c3818b01e602b2296c01d00620ec2293c5d72055146e24c85948a2b021404580bd019641e21fcc5150a4e0fe428d4521858e0c8a28ac5210a5a1452290ca33148614844f44e21879e18fa28ac9fb0a2a29526c2cd491b0a2d4a28dca390a3627ba70fc13305f1232636088c89c2b0aec18582ce9c27018403380bf01a213242174e058352061a6f9c2931d393786192832701120b1a6e4c08701120c9a2edc5250a7227c2163c2c7059200ca0f6c5db03d9268636686cf134135ee1b6844492c735ec341868512c5129e2538a049b7f174c34b901f20b936f653f8685130d36c66d886830d0a25926d8c9850d1628ba6cac6851299364e0e2835a9b23190431e8d8d893e0f3a622c68d188914162c2851d0a09362e2c28e889af728b434589829acb29dc34489829ab31b7c2ef86be9aaf01bc0a94d5586520c9414e82469aa73b3c3744d3986fe13e269ac6c120fd286e50d89270aca24fa50dc56d0ace288a490ca1b0aca159c4904a1b943615b449b4d198ae2135c02984f89a0b1a5c5058ea120b933ee3409045180d331e5058ea11981211634488008fef21143fb4cc58d6e084c3224cc18d2e1b443864cb9870a3fd265bc1f31c4532c607980a8995f08745c445e18bc21fda656c6090c060eac7f14ca98faa1d4c0a94ab382561f543a9814e94cf013c0584a258aea2aca494c6811251282e2e986970cf125ee1608337064925862ce8a6692bf257c344868712c1257e4bd868b144924a6342868312bd247e70f825a923b247c505891d0aca24a2505c5670ada282a48fc5690ac615ac48f4ca7925e15b45094ca3891e170a64ace210dd517863e984ec86f70dec2f04c89891e1112338c5850ce1321e1b9849708891fce3f985e8940f148c5034c7f8db6191263ec57d075213e263dc8d70b0a232a5ddc6cd177531ce25e80d898d71a047e24c6982be062262ac581102a20743e787e91fa5314e3e987f698970dec1b68600988f14a4296c52d13f131161ce88ba987704042654c358d2e280a616c69714dd14ce34b8a4a87f3147429989e685b70b6c1fc4c2581de1cea266c4cd0dd5308674386e898370e7430341fd875607f43034c11900220547664bfb902a1b925f3c1e30536092a293c5270a52144c4fb4bc385b2353a5ddc51d1191000e141800297471b5480c4b7380a63e7a38ec19b0e39131624484c496df03e403c473781c21cda5b5d09519892d6e02e9062968b06847d8482f81d220ba2f6c6810bd91436366850c90db128c4364863810a218a16bc03f05ad210602e8840956f0fb455b43ff995e0ffa5a0c19d02b52cfe3408c10967b03dc8184b37891641a2324c64920912cce0718f60965b040c8274b29852e416a590c4d11ea92c7e0d5906a963300f47d74239851208e2415c0ed105520a62438828904b120c41248218516208240cc05f10312c562bb8ba28ab715d42ad48e983ca23a2421c05310851bbe23d86ee8ca700f432945a38b02168a587c1a702652c260d98cc09607)))) (q (q (q (ReplayFast.packedGroup 6 0x2b5c2a987351585075629d803f01be44c40bd808d21a600f42cb813b02ae06e403e87190aee172437881d515ba2b5460a819700be12240df87650ec61d5c39887eb01260244223910515862fe41198acb0a1e2b44148828315c22fcc24a913e8a1f06bc1908f9884670a241298ad106862fca0eac03f01be05ec2cb81d5032206fc3b287572209075606f9131160600fc0ab803d02f6165c2708af115d2065c0df87670e8e048c08383050269055e0a3803f837244c40bd87190aee1f9c2e6853b0a7a143c0378577226205ec0dc87e70e32173429d853d0a1e17242cb803f0ed22a8201fcab915322ad41f28abf08fa017c06f807d1606426476f8c0d12f600b400d802f020e06440df87650ec61d5c39887eb02ae08cc04b8091088e00fc0ea83b2846709f4126823315551da62bb913102f606e43f387190b9a14ec29e850f0b92165c06f8193037e1d94398812515722a6455a83e5157e44e47ac85f90bfa3e245538f3b1559143e38c81b90b92173454c85110b06023486980df0b2e245448d850f15722ad423e88491542064c0df87690f9612c2424c0df16063b7c5518107032206fc3b2875702b1143e42480df00fa165c0a08abb037e1d8c3668c2108b23f7c14888130fd61f5c245850e9577065461047e78e3244c40bd808d21a606e460587e70aee2aec2e3853b12312aee0a085ab156205345fe47e783722aec2bb85c7157a14ec3788915156a141c5508b030fcd302e0dc87190aee302c8a59142989b141c2c74c0b87b21bc48988c0b156a1f9c2d5814d18992aee2d58ab11575302e8988c0b0fce16ac55d83eb219d2aee55d914f82862a828a6c10d02b1302e3f38ab18aee16ac0da84f509b604ca254c1e30c4a08520bdc1b90e3205c40ba84a902f60f643788ab1229a450c60783eb181545362548577229713bc2d5855708a7114c5fc4ab1895205ec1ec86f1037244c40b881750e322ad45518b031542450c29e85ab157a141c1b3846307b2285c532808f0cb625c45588abea28715dc8a1514986d60f3a736c1e91cd9451e371866ca28b0d0406184c6a287171c2a884f4a283187c35f513f8e12118c08184c69f9f100c3784beb86ca120c1e1417b8e3215dc3848fcf10e214ec2888beb0cfe05e40bd8d34a13f030406a84c69f9f06e4898817502e21c642bb84ef0b8e1544551814d181d2fae0ba8171226206e438c8577141214f474185c709ea42642a88bea97f3123c6bd44a983721c642bb85cd0a7614f47e78a09226206e438c85770b9a172454c853b0a7a3f0c0b88175181a2c0c5fc8ab515720f942548abe97f3050484f83e717f144d600d9134981b302c60683e715450c6615a83189f9f06e438c85770b9a14440bc817b1f9e34d289ecf171f992aae1228aaaa27706c40b55099836a04da5f9cbf321312fae5f58141154544e60dc8c14a26306e438c8577009a44c407e85cd0a7601da5f2c48109162f9289bca190256265289ac02f076544ce09d8b8ea26306e438c8577226136866a182d91b4144c6026841b00ea107c2e64f9381fa3e4a897c68f0c0144b60f1829b042544ae540804b018638f2894c0d30271449e0d38186a24b04dc09a80c1003601d2891c49706e60f5a7b7c3e31edd168624684810b41328e2c88ca30aad4486298856b1191447e23d84ac9073147441c511d995213b288dc33f06a944661828e84a22f0cb440051158d820cb42b68c10a227014c5eb50878a2e421c7ef51118c2a183c6e047278daa1c9c73f510f81de12b2886ce8b042d3a7e3158f8491d323a41eb8e9f00620bb410b510b89123442884c47d0a023442793c0fd00c206dc793510789060d941e05105821606440ac434b86961c227a6c1a11e99440e1b083dd09c60e1a5f9c14702822fca3d9c5710f6531d60a08c74912b1a3c44a51018de631ba87fc6d30e4e3b2287ecc8f0a0e36826facc9b1bea2d5287dcdab0c2a368216ec2b505b943e60338061085e11547094de587c2379287bc10f0b0a228287ac58510fd354e2b185291aa543ce09e90f182762c125a7cb1d0c2a2d3a877c41d09f143b6031806117fe089c55047298e521b92843c8150f9e42e2818c6df210d406618282f891770e8445d4d6b853e07a46b54fff8c6e41e27e9c0a7206119e634086789d4f15d47e94c078d023a9a547c719151d07f634881fc965b1a046034863836e218a16bc0e105ad2c662068b2c88e3037c58c446f8aea40621f4c5711ffd0e2e238870708dd010e02183e906c21794271838a908b1b0c42242af855e0ab406c50eb857e0b3a82ac29920a943a653f86831461439e61f8b53027a3262872c27b04f20ab412550e3810a022c23a50c187fe2d8c8608b78a1c31ad435b811ca1bf03c405650dd8bb20e64300400381c2000a86dc6350d7d434e0e38faaa1571b7c320505d875a41725ddc56517751c36268870ca14334fc10f8b4a94c734ac5bc821f1ac107ae0f58a629b6707fc8504d9f857240b260acc1515f242ac5574d6d8732136427c4d139b3e36cc3858db697af022c8694bd3836e0c925e3cbc71ada2f5c12a8d1a978f2f1c127825717a52f1e5e382531a2540660b19018a1b3013403b4b3380822cca86bc2bb059d43561a288c4a1a70db401950d188ba307455d90cf82822ff222ed0cd08ba2b6a866c13b027a2c0214ec29d0495) (ReplayFast.packedGroup 6 0x179e3e18b8d01f238f407c8e311726200c245801f0bce01e45cd83d9084e34445cc87ab01de1f2425684b1088e31442cc8be49007200c5c081a71e45200e07c85010a0e2e6c5ce8e3b085216bc79e85450afe3fca3efcb8d0f870d345c747b581de12c2098c195033e066c5c28b8117060bac098400d8f862e240ed80ef0f6a1f1440187ab0fbe122c02f83e709620034305907520de2e2c15090711722067c5c082170b0f0bac5c7400d87ce122c4038efd078a00345cb858704a22e72172c2e5171d3a361b28363172a2e4c204807a96e7089410e8223173e2e1c54587c31c6e2e623e1c615091603bc1558b9f04462a2c7308f3117362e147cc83e30f921eac1e183c506ca003427e8b970b5316a45ce47c1890611f45cb8b9901163c9a3c2c44708891e062dd8b8e8e7718dc3118b890cfb08945cf45a98322154c5c14251831e11f412883c30f561f2488784471c5e154c0178b83033606645c88b8105ea04e2128c35f06c238bc5c9857308b6154c5c1819b03222e441a58b84801b0d945cb8361172600341af82ab173e0a14077847d00be1d143a1873b0f961e743bd84470962094434c860b0c2a2e242d48b9d0a9e2dcc5c3902720ea2e2a2d4c0ef09621664415870b17362e145c88e3b05421146545906f06d308a45c342518aca0d941b08369001a03bc23e805f15061a0c22887c10f861fec3b5867d04a21c8a155c28501de11f402f83e5045e08941158a8b171e2e245c38f310f4e2e145c88195055640941af800d06ca16a439d8b970b3a111c5f242ab8f0208ac5c3822f15162e3c7988b85044a2e243d38b91032a03bc14282ab049a11f402f87ab0e7e020434d8b8a8f0318341f280ef08fa1e043c287ab0f9640941e2910f09620d7c1b28585088e2e5c5f2ce2f17392b060c781368ee71dcc5cf88ed84423cbc5c347738eca0f647d08b93082a109c5ca8be50c2a0d843b98fa1172603ec040828f00ba1854410848b06c20b547468b85171e2b045c8807907b2109c1e188ed1731300e3858b9c8c4318846015045880e1a727fac09b031928ee51d8b6307ce378a51dc3db07c22dc2429c5310a6e28ea39ac73510a53fae11782291a5533b66768af9028a31925f6c145029605345f64df19be22d32628cfeb18a211345cc4feb889e11245cb4fdf978e17ac47e4fbb88922a9a7ccc47d0b3e0f8c2584f59803e0f4211cc77504710ede02983b69ea7112468086771e771f1c3db843a9a4f0b544104d018892447a5e5ced909592c3683a907304f1059e0b388c4802300441e04a97952e349c6a6821f16ad2a5e54b822704422c3254bcd03045a2c72549ccdd18ee050458e41bf837e2f2c54b822515252f2e113822f179506fe5ec81bf153d30de822905a96d72dac84b8b0498633e4c2d64c298442089c58b4b1b99a6089c5794b0b845a088457a4aa9986e2aa455f822318612c1e08c816a955330a41128aa88b5b16b458d8d01160e16b458d8d0116152c6e2d6822b045a088458d4b07844a2c1a796c3e707b62d923b2c0fb00f119ce36686728ec3134428b84e682ff209c3b0817e8bd717ac3b24d878aee14ec7f54d698a7621c243bcd171b0e0c1444d80bd003238f406482b1011221dc597822f1ad1361e5d388df0cae361a614c227045e30a2745c6911c4d378635b86bb0c75363e09e8c3891a7191c1f688d29b0f23d432388a51a2d3406113822f045a340269ec68d0a2a0e748714d1791362222686cb870bca2e4a671c7ab078523b63d88868913702240438f2c90ef21dc4768237113532b63468cac99871a343004c758d0615b44004c6d98da44046324c4b805e13747dd8c1da276155a607cc0f04821482607c03302d23782606c0f50155302e197856710012cb61c28b2c97f33cbc1ae4bd3847e0c8a5e7c16512f52ede0e385c695e31c843d04aef88ca3eda576c04522052bae11b831a95d3312c2224ae5834a3c4a570c2a11d262b6610981e5059907ce0f990be85ff0bec17f81b3213604ca56bcff517f52b0e35f86451d162b0a568c24106512b360fa8692959700747a94ac385420bbc1094abd857a0b3255dc68f03f642ea55cc0f903952ad61f98d8e9563128482a481f86661b3c32882dd103e3b32556c1b117a50b7610482dc8b5b16b45568223043e3472556cd0d045234f2555c05900b6017c56a4aa786c610ec67183889547012486f4aa1809e3ff248ac333056a0c5a3b1c4a11d791cd648a87350ec5246e3468608922b05d43b14869832a03b43a24849853e092a3f3c49107a91dc63b88d271b0e08746a647718ee208ac1108d368ee3345c1128d028ed31b142b588008ecf007c03a47659736303c0b88c1c8ec72efc0b78bb68e6b05cc661450f8a1e194432b8a748a1f29e43268a7c8467196453c41d590d203620dfc223179d05ee856814d028232620abc157029a0504645415782ae2b3206fc0df029a31d20abc1431685037e5888143158d024e01583b2807f44c40dc87190aee00fc0a480930b9a171c55890d0812700fc06f913102f600f427085970276055c03e81d50b562a640498b0321323b7c0838233032206fc3b38747024508ce5768ae915de017c23e82e705d62bac5728195051a1dc2049c0df0b2e2b6456a847d01260644561855315ae112c2578652812700f406f81bf0eca1d5c39880930896)) (q (ReplayFast.packedGroup 6 0x1eac4768f5b0c2a45cc5d04f5b8786087c1138361170e2e3c5cf8f5b172545ce06a80d31dd12cde3a78b8910462e040d98b91051a063c0d68b8300fe0d9c5cc81a7170a03b402e8d7315160f9c23e873f0f5603540698b369ae735cc8b94f2787b63db26b9c367173211f44118b81035a2e0c03f818f0e9e2e2402e81a7170a03b40d98b91051a1cfc3d581b5173a035406983d91e422e6c27e8b37878a2cdc3058f2691db208c5c081b5173a06cc2628b9090470d9c5cc847d0e9e2e2402e818f11da2e6c4118b8501da35cc2838b9d036e06c45c88b83051a01fc39f87ab02822a2c8b98f2187b210a420f8b9f1e422e4a6b9c3671732208c5c280ed08fa1d3c5c4805d031e03040a08a8b22ea2e440d78b8300fe35cc8bd873f0f560f141ec8078a2f71d3c5c480d5051e0a1c5d091799dee2e2a6b9c823170a050454588ed17361d3c5c480c11ae545d61b38b9910462e1423e80ed02822a2c4768b9b0e9e2e24060828d001635ce3088d73173d208e1b38b9908fa1d3c5c49157034a06ac0d48a8b17062e745c880e90a0e208a476c367173211f43a78b890a02050c5c29157034a06a45458b83172203a441143678e9e2e241b38a8b22ea2e7c4769175173e1d3c8bbc225171145d61b38a8b084e45ce060807886cf1d3c5c49173173e45ac8b68ba11846108c84f80d50182132c7bd869106cd45ce3a78227171145c60a08b80a2df07a412540eb81d6039c819cb850bce2a2a7ffc2e517213c9631582149c63035406083bd88260ef403a474f8e9e2e0406080d31c622a2c71e801d0b0e084a718c74f1702034c8b58ba1171e38c41758a808e9f034c8b782d51e4a2a2c8b5814100de2e845c28e31034a06ac0ed906f20662e747ff860b172a3d3428384890e9e1ec41e2516f8182034c109801d03b638f4545916b1c622e82792c5e7170a0304792814300f210a45cd4f25824a2e7c01a8b8d04563c945c34ee589162e82718cb87045a3b945cf44c597360304069916d1516179c5c28e3d028600745c08b8f098a2e241758212898b2e6c8b68a8b0bce2e140a18b81035a2e0c0608e3d00962e1c14684c504422e7a262c14d151638c45c98079082a109c5ca8b9901da13128b6cb9b208205340d38b84a2d745ac0a08b8103662e440da8c02a2d72e140d48b910356300a8b4c5070789459e1178b8ca2cb097c158516385aa084a8b0cb99020608a45c6515f9c7a2a2a8acc49f07ad31360d981388fbb44b42c3803480e312645ce403581f638f45c085e7170a452c5cf801f006a012c0268d0d22b22e4c5cf8b9907e2179c5c280fb00f245442098b9508fa0d8403887a90f5a1e8c3ee8389088e31447178b9d0b3a31328acc5e7170a3e4c852510987ce03a423e805f052a2c0c5c1807f205e182c31283c317421eac88482f517220a440cd873ea213084c0168134a05f0a548398219205e2e1a79bc0ff1e6d38b623d836308753446023836101da11f402f87c90f961eac8848d1107862e0427e860b173a41d40da8b8b0102074414580150e8a041c8a581388bcf179c5cf8b8f1e622e1c11591588ecf103c3b38e2ca2bb1c2c5c848ed91da2e328adc221170d2dbe1128b8c8bcf2dbc5ca85e722af455c5c44b6f882a2dba8abd157043a1f7a8acc34d1719455e7988b86a2ab182c3ce8b9905462e848a9c0d701a61c2c5ce85950b6616ac8a8cb85214b050c5cd479d85362e2c0408295171a0a8c5d0805b04fa03bc24087450e7a1e743ab86990cee1c2c5cb8b9d0aa62e0c819800f8626056a005c19f00b60b64004873f0f061dbc007820a8013002400590a4a297064c0ca8b8105ea2e428a1c625173e031406080c3017a450c545906d17c9450e3129139845a2e7a82fc11520bd44c607f8b8501f6447e0a08a8aa20b2e5c8918b94a20705040e64ef188fe3bc2880cb9901fa1034871ca8b21bf08bc5cf50cf81f62e3420a8b9f044a08ac5c490ad971e1e9c5c350978eca2e32838c019011602f443b8b97173e01d42138b99082a38fc5ca506d80c203ec06c505b87ce0fac5cc85ab1735415604082890e7d1cee23e847b08fe12045ca8b97173a2e84045912315621cec5c64f1b85020a1c5c68f1b171540be10f9027971e0bac5c4502586e240ba038c3c3204a182c3088ba1171201c483c4f3d81de0f6c3e48d009c7f322479e8e3f17193cf679e8b9d1f42410c5c980fb01da11ec2008e3d1736006c7b787c90f56442476f8b809e7b3e8482180ed08f6167425587c90f56441c27e840117353c9e3518ba09c7f38fc0c9819117023c8e5818b829c7f12a402f808308f603b439e87b70fd61f1471f80ed1f322e6a71fccff0dde2e4a657cf650c5632ba254c27d04fe0a041428b8b171212a45d04c8987b62e4c02683d900ed07561e18611173d04c60f181db04f21a441398b8b041a083c3058031005a00a403281311732040c7948c8903aa2e745cb849502722e845c086770a0e41b2098c4a3026108e61168a8a8263078c0ed8273173211f402f824d0f862e1407682790e061c1c0c6813103cb0d0c5c741cd82722e02098c1e3171602040f281cd005a2e44191835902620a240b5873d04722e0a71dcb8717cb08ac5c64803818a03ec5c68be5082a200a5f2c03107a218ac401c22b173d1f0624487c11739179e2f38ba10546189410a801d1c7d) (ReplayFast.packedGroup 6 0x41c01684a1173a0a445a042f782262e0c08a8107005a0cc42c387590eb6300c2508b9d16820c4c17b4c038b0e02e45c48117022a009c6018621173e33360c78225044e2e348368a8a98071a8c2c34b09888a15cc2ac47598b0e18e40898b83033602e45c4805d00fe045c08a803901761d6423e847b172a2e5c31691228eb300bc08a81170b0e044c5c1819b00fe00e405c8b8900ba18e405d80270042063c23c80d90eb22e745cc8f2901fa21ae5c6877984462a2a3acc47f09122e645ca81030c5a33348808b8c8c730084013818f01b60d9c06c84951731161e0108027031e2e842c380db06ce03645cc849318050bde17b8b8a8c63122c24391048b0f2e840898b8303360cc405c8b8900ba01fc08a8039020e00b417b8b8b03a60c4c318823d0cee2e5c31c8587017518e60178021004e063c23c8481091611145cc8b9518e63d72318c1070ef2161e3ad815a85ef0c9412540b98b0e02e217ac6310c721afa148c30d049507560168214817300b41094039807209f40168213007202e45d082911ffd02e601c827d020e00b40ea8495093e128424d8b99172a2e745cb80b904360b5414482f51702141c7a68e57220d0bd6016803904fa02e410d8113022e0bdc17a8b911ad63442144c3e719122a2a05cc1d5093e2e5424d8b9706ca12845ce8495173200e405c8107005e006c01080270c1618945cf83e507861ea43ab8289061a0b1c5a080b502362e0a144c1d50c16126c5cb84a1173a127c5ca803904fa041c016818f04962e2c1448b9106822c2416a8b451701075601c827d0042009c016818f01b207541258b8b05122e4410a914321590756013827d004200e4017801b005a0b1c26f80b7842a02d631790da807309f45c4828f17421a845c48287171609f4016824b051e2e8424d8b97093e2e541b284a1173a008475f8b99050e2e2c1408b8d051a2e4405c80b7016a041c017801b004e0c34163832117062d043ac875f0f561efc3778b9310d62e1c0e7801500722a2c7d08c8903a93afe1478ba1031e125478d496183462b041738b908f0306840ce81a317022e0c3c08b908c3b016403385990a2211fc1b3818f0fd61f1475f904101160dcc24b83d712c204dc30e801b09be42724b0c0590b320d9c0c78edb09fe08e60998b8083cf12042518b9718a23afc33b83631e75078e01883d7224645641e98479093a2e5c5d08b9d1eb62e240f18b8b0cee079c2088415080e2e6c5458b93208616641b18f3b1059079e0ed8b8703ce2e7c11c8b9f173a128c2f3840908262e142e286051a1a25827adc083093a2e741ec847906ce01741478f5b173e089c54585e7170a3bc60cb8ef09eb7104420a840717362a2c5c990430b320d8c41687c7043e1edc5c3843b03ba19dc5c54f238cce143c5cf4ee98902122c2438b99172a2e5c04588089a230a245c548b989020a4439f48699722067c5c0819b1e4520ae0c781328c372e541ec861b0c16183430a8b9f171210a48398b9b170e3444415461b972a0d8423e83d907861eac3e4882a85e72e4c5ca836108fa017c04583d906ce063c24c861b17421f0c5c282f300c203ec8368f0f1e2e0a5c5c48b8b172218540ca8ce320a90bce04584990c362e843e18b85172a2e4c1ec84a3031e2a2c21788690c1618545c49073052a3c3c02a89fd042a00b4898854f05e62e02434c36108fa017c1e181410f622e3c5c0910921322c0c5c482e717060a3c5c8807f10d1186e24c8b951726128c0c7829920da10bc30d88418f862e1230dc18f09320a648368a8b108205045c080631dbe426400d802f022e186c84e484180760d8423e805f06ce22e47b38b8b172202040ca82890e7a05045c0902f1dbe2e2408388409d7f0d9c2518b9718a211ec2554805893e063c14c906d003221dc4028b9e9d4b182c3088b9f08520c0271bc427020601e2718c2991d7d35ce10e8225170e38dc5cf4caf829a2e146578b890f86349e5b98b8c995f0d8424583dd0c160f0c3d5805f0a222cdc5c680e704522e1c82087a705d62e448968ac120aa2e2a59bc14d161b0d345c240118022068c476c1e5172100461f383670916017c145808101761d1472a87b111da2c3430a8b8913fa0b548178b810a0e00447a64b0d81020a2c24588ed00be0d9c3a18ea30e8a1ec41f3818f22d22e048178b891a4e04da476c05f06ce1d0c75187450f620f9c0c7860b100e45a40098b81026e0b54105902690470f6c75247df8516432a184c60b0fbe2e2414a89fd05622c34347866706122e3a3efc60b0c2a404c5d0474f81fa01e2262ccaf1cc22e1a1dec18f04fa0a148368b8c836b08841128b871c662e320d9cea3115d06b60a18b84831f1f7c5c281ad1516063c5c881b30e9e2e020c7c1ad15161f7c5c2818f172a0354060874f17020ef40da84c517391d3e0c78b951c6242920d6c74f171206b40c78b9522d62e843118b8f22da104418047df8e9e2e248ab8a8b04461f7a1b3c0e901da40ca0d6c227173d063e1b38b990e9e2e2402e818f01aa034c23e8823170206cc0d681b5034e2e445c18b9d170a0a3403f80ed0e7e1eac6b98a8b07ce2cdc47684fd17363d6c5d08ee90786089c1b08b9f083a2e4a7adcd7322d62a2a476c74f1712208c5c081b317220a340c781ad170601fc1b38b99034e2e14076805d1ae62a2c1f3847d0e7e))) (q (q (ReplayFast.packedGroup 6 0x1b45c0819905122e34075821d170e0bdc5ca8039020e1e0c2808223044a2e6c188ca8b1cc22e7a148c289171a003c5c4806d17020b64148428986222e840368b810042009c0c782990c72161c1888ba100da2e040cc807f05ee2e5402d803908f2126c25084950e8a2e5c5ce8b990f620d94283828907810c4e3e08778852302e4075800f171200b4189873b0e960a445c5431385ee2e540108027031e11e423e80d9173203f43bc40b986222e840078b8900da2e040cc8107054a0a7c5c88b8b062602e40ad4311801e2e2417b8b951a4e0c5417b8b95001e2e240368b810332041c149829717162e4418982d910420c443b6431585ee2e540078b890c2a01b45c0831501d6044c3918b8c862b0bdc5ca800f1712349c0368b81001e2e2418a8723971e18be16c8343172116c677e8b96862b0bdc5ca848b00da2e040cc803900fe016c3a287b10e863a8c0078b890c2a082c5b98013039e2e341e18b8707b201bc7198a8a82270bdc5ca806d1702041c0108027031e036c1b380d91732124c2478b9d168a2e5a007c02d001e044c07585b11719044e0aa800f062a00b4317829b05422e2c5c881130e7518be00781d4862b0bdc5ca806d005a122c5d082a304360b14122c4df0239003e016800f05420b94109400f80da0554870802d0c5e2e7c007836701d62e645c68ed51c6e0b1417e8a8b069a03945c2400f8c162e443178b9f0c3e189400782f7172a2e84245806d02aa43845c0819900fe016c01c8107005e006c0108027005a063c3a287830f62141c2808b9d17360c541228b8d1e523b542008b99058a427417e8a8b1c0e1bcc77e8549172e1074179424580da2e043058b910c5e2e7c3128ba1001e0bdc5ca848b062a00b439d8b8b0e960c34122824d05ee2e54245806d1702066403f805b00721c8a3a5c06d170201fc0cc803900b63eb239dc06d170201fc0cc803900b61d0c3cd8f46862b06643ce91531731003e17b8b951742122c0368b81033201fc02d8039020e0b5418a8b8d01d644b439e8b8b0eae003a317c06d05ee0554323873b054618bc017801b0042009c01684df213a084a39dd0e11bc218ec35c811c8c6312445cc46138232046c17a42f780da2e0417b861317122e3c16c8b910cea18c43bc46138c622a2c30982f705aa00b43158ed522ce2e7a318c6130c160bdc16a806d170200b42f38b8503261cec5c882d9171218c4109840f0f3a2e6239dc6310c260084013818f079a10548678b9f01b20a5c1509177171918c600d80768c4301b45c08021004e063c3104613805e184c1eb46219ee6040c5c88f0f05b22e22309c2f705aa01b4017802d01ae086c5c483d31702184c3108a8a85ef01b45c0805b0072041c01782f708f2127424b8491173a2e5c5cc81a101060d9c3a287830f9613fc5cd863107a60f642028d01172518c617b849d173a01b45c08479034212445cc8367020e00e424b8b9701061e0c27f8b9b00b61d143e587431d46031400d860b079a01d45458141171e2e143188b9f0c561bcc5c4854b0a9222bc10f85b709b62e2c1118b8709f2210c5c6463187fa3c5217bc02f05ee0f3a0d6c5e7035918861138b9f0822410217bc06d170200843098a8b208205042058411170a2e645cf873b05ee459a309c5e70826454217bc06d1702016c01c802f0c260a5414b829317122e445c5819f01020bdc39f836717320f3c205840f20822a2a30bc74b115d184e0368b810042009c0c7858781b241b407f8503951610f60a08b84862b0a54016916285ef1dbc79588ae82270b5410b40b98eba1e6c16c8f4680db02e40368ba105462e2400d80c305322e3405dc22322bd01b605d80b902262e0c03f8117022a00e417b8b8d05260a545c58b89062a01b43b98a8b044e2e7c21e8e51172910f65c4805d09161cf4072884080db0c5405c82f7171a0a545c4805d02262e0c1498b8b017601fc01c86310e7a1dcc0368a8a862b044c5c180b905ee2e3414b8b9105262e2c18980bb020e0c463ab815a85ef0bdc5c48311151600b408a8117045e2e7c5c782eb042e18a48a043118172030c7be42f78172030c00d822316e608945458b9510162e7a05dc0b901ae044c5c18021004e06440cd8b851722179c59482a1185e2a2a05cc02701760bdc5c880b91712045c08a802f199a2e7c1888b9510621054712431185ee2e4405c8b89062235ac5d04311804e02e45c480bb199a2e7c08b81150c421a8a05dc2f7172202e45c4805d02262e0c03f8039020e006c0138a83018a11e46018587171620a45ca8d6b17423d14250849b17322e745cb819d05120d9405d873f0e8a1d6c3d587bf168205643ac9107087a10e418883150c26185c281482981722e246018587171611e406282f7172201740898b8300fe00e424e8497093e2e745cb8ba1033a1d143df88291d1a389654582231a2119d61a18b8c8a07140c33a8e2498070bdc5c880b917120d9c31c8b991742124472b458785ee2e442c38b8f05ce2b022c3c47905ee2e4405c8b8900ba044c5c1807f007202ec3ad85871742300c24b8e57972a35ae5b98d1183ca2e323acc479018a0f0c40387589807044c5c1807f007211e405c8b8900ba02ec3ad858717421cfc3d580c5020e006c0168b9704960c345a08b9d093a124c5ca8b990c2a0d9477e83c30eb32a2c1ec80748b0f) (ReplayFast.packedGroup 6 0x1eac10d82911d4a2e220d6c081171608745c4862520e902de1df8b8d0bce2e141888b81035a42945ca833517320a2405b41ad882a06b40418502835b10541df8b8d06222e042808b9d035a13145cd4501866a2e641b3848106222e0402d83bf171a12a42f38b85032610542ce87250a02140e7258b968a030cd45cc90d920850efe2f38b8520e214041df8ba08a030cd45cc85e7170a063c4028313172a38fc5cb43bf8eca3e845c983351732179c5c28415172a186c71f8b9d05e62e5a19ac4270e9d0c4e24d829920d90c46004882a85ef2e140cb85a8852311f41ed8f1c851310a42f38b851c7e2e5c23e840100f233fc03b821b171a03145c9801f0f560f6c3e48785221d086e23e807919fe01dc0618b93003a0f6c1b082150c160f0a102c5e7170a11f42508b9d191216743da41d5971a08540ed81cf84562e1a0d9d073170e44e40ccc1e31e4904b624e812d07ad056e1b382a105360a8c5c88b8b1742067c04088b8825b04b45cd83fb06ce00c41af836b06e62e4c5cb847b20ea41e45c58f53174104b624e8f6507ae10440158b9f22ce063c78789fd01fe2e1408ccb8f05d645c2089c0b701772384175904080db02ec07e8a8b00da2e345cf8495207e030c77140bb80da2e345cf8495031e02e45c482231ae62a2a05cc2a30c4a309a059c36b208901b65cf849502060a6401a84c7004200e65c781031f121a4415840359c6e2a2c211802797362cdc5c74021898e15e42654013832e419a007c1031c61002617b8b95001e2e0c0048489090604645ce400b973240ec07e85028013002c5d08035171200245ce8021004e004c5c285e7156221aa009c0b3017200245ce8113006a2e2417b8b9500da2e0402d80390036064c0a0873f1516050c3d58290801701b45c0801b01762e340058b850282398c545400b816600245ce80bb171a004c0368b81006a2e24089803905ee2e5430a800b062502ee17b8b95006a02de5b98b888167004c01a8b8905ee2e540368b81007202cc05b8ba10c2a002c5c882971a4d02ce06b8013006a2e240048b9d05ee2e540368b81020e02cc1b380eb17322e343108299052604b45d08b8b0e9a18540d940b7802600d45c4806d170200e408382a5053e2e445c5819f05b23bea009c035171200245ce82f7172a004c1b380eb02262e645c680d70c420a641498ba1171618544578ef3016d004e0368b81006a2e240098193033e2e145c885e71516088c1a48b8c802701b45c0803517122e3c0098b9105ee2e542808b9b0cea0874111822506222e1a009c2f7172a01b45c08501173600d45c48009173a016c01c82d90176056c5d080b909421cfc39e87ab00260efc01a8b8905ee2e540368b8100b6041c00d82050e3601ac1448a8a802701b45c0803900b61cfc3b787ab006a2e2417b8b95004e082c6668013039e2e7c1e18b8700de3984545415b817600d45c48009173a003c5c182f7172a01b45c0805b0072008430a815b0e7e1eac3b78b7304162e3400981cf1e720f0c5c38b9907ce3cbc545415b80122e740078b83010604662a98b96817704645c680c3006a2e2400d80ba823300d45c482f7172a01b45c0805b00720a641498ba1171618540408e9b115d00d60048b9d006a0a6c5c582a31742020401c8295171a03ac0368b8100b60a845c8819f0e8a1efc05bc00f17060bdc5ca8553104a2e5a01ac009173a003c5c1811b023201b45c08039020e0084013802d031e044c05b8035174202d405c84a10436036416a878303262e140e48594806b02dc0ad82f7172a01b45c08107005a00d454583e703aa182c1e287ad1caa084c16a8c5d1ffd02de0ad8009173a003c5c182f7172a01b45c08039005a04a405b8ba1006a2a2c2a98b97066a20ba05bc00f1706046c08c802d016d00d60078b8302360bdc5ca806d005e006c0108027005a084c10a909d0c3e2e7c01a82ab1719056e0048b9d00da2e040108027031e2e647d98493170a036407e911e82270084013818f01b60d9c06c84931731002601680091712056c150916300122e240ad82a100da2e040d082f7172a141c0078b830072041c089878301022e2c1908be6822700b4089415b80122e240168b9102b606640758b8d052a044e08983358c1608520cccb9105ee2e54083806d1702056c7a6874900122e240d0850700b600e43c1905517160a6c05c415b80122e2416a806d17020684016821722aa084a004c06d1702002416c8587172100260ad8b8d05ee2e540cc8ba10c2a0cd40368b810342141c01c8107022600243c1458782b6344219ac2f7172a01b45c0810705260a5c5c58b9105b2185c7a6419982b62e340368b8103420bdc5ca85070072041c14c863901721e0c0cc82d9062b2e14189c349172102e60078b83005a020405c8b8a8333056c5c682990c7201b45c081a105ee2e542838039020e1e0c317913282b701b45c081a105ee2e5402d8039003603ac1118a8b0bce2e140cc8ba102b61d140a187b105232e6c144cf2100ed056e01680811716056c424419985ee2dcc5ca415b801e2e0c17b8b9500da2e04083830d06422e4416c8f4d0f320cd205cc1690495003e1488b9105122e3405c800f17120bdc5ca831305222e441448b8d0172063c075806d1702066403f805b0072041c39e8757062a0b541a0830d02b50c5603f800f1712)) (q (ReplayFast.packedGroup 6 0x2e145c8819504162e2c82a876f10420b548814011972a02dc7848479004e01ec03a8a8b035a2e243e18b8501ca078c5cc80111742128424d81cf173a2e5c3d5808316b623b2008c07515160a3c10f8b87171e097c1a18b8b10d20044417807083c701d454587c3170a039423c80d701a2032c02c8009031e3ca42478ebf173a2e5c0cb80830e7e1eac40c8238839f01d4545806d093616c45cc41ad9e121c1c0d68131826221020d6d12d1d2209e2098c07502322a2a05bcb9501ae0ac403a8a8b031e02d41368b87043e2e245c7834d170a04644fe81311da902d67c48b8e80ab19dc251848700760fcc6288aa70bc619a2013c0b51712182c03d8b9f00aa3dec1588ba101ae0a4c30a8b8b172a3e145c980270cd20f441dc835f172e02dc5cc8b1900421a3423a40b7890e01d4545836707e63d4a013c07b173e01d45458411004d015605a8b890c1601ec5cf818f055a06b45cc80b7039e2e5403380551716020414381d5173a127406c802b07ad07562038b9308222e6c1ec807515161e0430e405580f62e7c203806700ea00240c7825f1e2e01541e481e31c99073e05a8b890c16073a05bc0b517120ab430580b7172a073e30a85b5174102de305818f016e12740e7849f1741073e5ce81e522b902de03380b701b106b63058b9f031e01b45d08615172a1244404840d016f00ac1e840b58c1601ec5cf829520e641d44fe80b517320ac413c868f0cd23c8c2118e82816b182c03d8b9f20ea2e2c0c785b517420a5461380b5172a01d4545801106122e7205ac29500ea2a2c0d9863080f701d45458227045a2e245c38b8f1d2204645864075839e182c05a807503aa2e3203ac0b500ea2e8405b8b9f10ee01840c781ad1732125403d41ad816a073c30581ad172a01d45d080b7173e21dc030818f08fa0f9414482a301b2126c1028b970f920d9467140b5839e182c0d68b9500ea2e8405b8b9f10ee018400480c301f603f45c68b9908fa0f940f38b890c6a08ac5c38b8f00962a040ed82e3006602d4812835f06f22e4c1e18b970f563cf20f3c0b7173e031406188771999073e05b8b9f10ee073c5c481e7018603146664289971202dc33e41e7835a2e5405b8b9f039e2e243088b6f03ab06b45ca8075174202dc5cf88770bce2e14030818f001e0a641898b9901b22e5c1b3847d07ca12841b28b9d078616743d587c90956410c026c04d1c79073e03a8ba1054641e4837801d170e38f405b8b9f01f62f920d6c0b7173e01d45d08805171a073c0ea80b7173e01d45d08805171a06b4061906f22ed075605b8b9f00ea2e844028b8d0c6e45da0d6c075174220145c6849f016e2e7c43b8061031e01ee06c82a322ed01d605b8b9f10ee0184004807b0c16183c3068b89172a41d45c581ad17320d9c24081d5170e012c0ed906f0066030c1af836b06e601d45c98b9707b23d4a0eac0b7173e01ec3068b950c1e2e2430581d50186200c10a41d5816e2e7c03d860b0c1a2e540d68b990c1e2e2483a8b8b10ee179c5c2818f00ea0f64204841317262e6c2cf81e7092e3c3c5f2407580ea408c7ac41ad81fa1d9a03dc0b7173e07545c4915b035a2e6403d8b95091602dc5cf841b17260f7c1b083c30f5e3a8c0ea8b89051203f45b98b8d04162e2c3b98b8f0c5e2e02144c0fd016e2e7c457822504422e2c10dcb8d170e082e149916483ab082c473807b172a122c05b8b9f035a2e6420d8b9307be0d841e187b100be179c5c2907517160a2c10d914b0e8a03ac5c6907303a9086e05b8b9f13fa238471d420b80f62e5424580b7173e06b45cc841b17260f7c1b083c30f56017c34a88770bce2e140308009031e18fc105804b03b600cc2ee863b0b721b7c5c08e91225a3a4c0c98b8d17162e44075905484171a5405b807b0c7e2e7c5c381d50fba2f920eac0b7173e06b45cc841b170e01ec5ca848b17260f7c1b083c30f521dd407e8877031e2e2c71d81d11e1e0a542478b97036b0ac412687de835b01ec5ca80b7173e0aac5c68765035a2e6c03d8b95016e2e7c1558b8d07ca0d9c2f38b85083e2e4c148861b0f562e743e482f3036906b60d688e700f62e5405b8b9f07ca0d9c245805f10ee179c5c28f990f921f2c3d583c3078a0d9427e8b97173a0bdc24c83bd0e8906b603d8b95016e2e7c1558b8d01f60f941b3848b0d2a21dc2f38b85031e18fc78781ad03aa2e4c20f8b9b1f321f243d583c3078a0d9427e807180e22e5a0eac07b172a1a5405b863f035a2e7c43b818f05562e3407d8f0f07ca0d9c2f38b850522186c3d58b9d0f9212640dacd01172d06b605b8b9f0556425a03dc0b7173e06b40628491092e2e645cb81d5171a06d41e68e3300f62e4c1c590431c5234341f889e2836b06b405b8b9f09222e642f38b85093a2e742ce8a6f0b8a104c0da9023171107560d682a7018a035c05b8b9f044a08ac5c48b8703aa0f343a041ad816e2e7c43b8061001206b45c6822504562e245c38b8f0096076c019837505960bd447441ad816e2e7c43b83bd0bce2e14030818f01f63c5c8368f0f17160a5c5c4808103a61dcc5c8805d036a2e040ca840f05b22e6410583670ede22e205bc0b7174206b45ca84150d3a007c03b41ad816e2e841df8b8d09520cd45cc83670bce2e141888b810326016c23e8143173610a489990d91cc22e4c5c381ad0e7e) (ReplayFast.packedGroup 6 0x1b634885a480ab1aec35982fa807311fc0d187ea806b0a9482c402798be05c45d44021804235bc12a8d1c8043095c1298d1480231c140c6400d81da3e0a005c8670c922822004c00900162e24140828d11da2e32005c009004e2e44141800b17190026008800900422e5400680c5018602f40c781031dd22e645d08035171233345cf86230b8100460048011171201d44354011801a01d45458011170e458401ac021172a01d4545847f09022e745d08637025900861888b81001a01d423e80208023076c00680c300ea2a2c10a8011171a08bc5cf8cc90c4a3b945ca4011801a030c0c781031dd22e645d0847d0c6e2e52004c00900222e24013c2e506222e04006807515163a4c5c38229004d00261888b81001a01d45458009004d002e03a8a8b001a0c440058b808013002403a8a8b0452088c01a8b8703b62e2201ac00d018601d4545822304262e22004cb9100222e241888b81001a01d45458009004f2e34005c0ff08790026004807f1706020c5cb8081171601d4545822f173e41d45c7861f0dbe0b8c2aa86be80130c445c0819f001a036c06180751516016439f87ab001604c40048b8d172608bc1148b9f170e33248378b950c160a42005c3111702002c0064021951640ec21e400980ea2a2c00680bf017a00240988b8d171e0b8c176836903b64092008c3111702003403a8a8b02822e1407f8c22801b00440068b8900ea1de2006c01101d601d454580590012019401080c904fa0a8c14d82a117422e2c5c88081006a2e642408055172a0f9c1558229173e2e1c0ed800d0072182c31486990e1619dc5c78b9d172e009c1288823172500e603a8a8b002200841518ba1006a2e6402a8b9504522e1c1558b9f00722e3c18080ba80ab00e401a8b9900420a6c5c582a31742035c03a8a8b00da3a7c3158b93077201545cb406d802201d4871403980ea2a2c008802104fa0a6c5c58229170e076c01a8b99010203240328009045e2e7c5c78071172a01b401c8629004d01c603a8a8b0c5607540968b9c80db2e4c03a8a8b00222e3c01082a317420f641148b87006a2e6424080d700b20eec1b0842d00da238408c82eb170a2e040ad87ab0782141c58f8b9c80db01d454580590012063c305880702661eac0ad8b80806b00841518ba1002201d4545803504522e1c1178b9f171e10342118419172a2e6c5c98caf022500d600880751516437c01a8f1f172900e60328075151600241148b87171e076c47082ed004d00d603a8a8b006a004401c88e106d100e603a8a8b006a00841518ba1002204645c28229170e2e3c08986f30b7a152a01ac02105462e8414d8b8b01020a845c8827d01ae032403280110c52083401c8b97016e2e4c1b0803480732e845c5808106ca00d6305848b01d601d454580590012063c1148b87171e009c5c983e107861eac099873f033e2e02013c2cb20490086032801101d601d45458059031e00845cc87bb172e020c0138b9509060d941178229173e01b45c38b8f174241bc3d38a8105d60b8c17682850c16187c5c88b810d7e067c39f87ab078620641ec83eb07c22e745cd8b9320b61bcc854402780422e64032818f092203640158877173e18ac2068f8a8043004403a8a8b21be004403a8a8b00422e54013860b0c4a18a430f8ba1050a08a45c38b8f0f4e2a041758b9105c62e0438586bf033e2e74417854f172d009e008807508a100863158198802301d45458b8d00f62e7c00880211732009c5c482950c5606ca013c02117322e340088067031e01c4013848108f62e845cb829901160362013c0b500e200d45c58287010201d45458b8f00422e641b38b8d0022019c0138059031e1cfc3b788af05aa00e45d0829901b21fd41a18dc880732e34013803517160a1c0108b9906ce01d45458059016a020439f876f115e0b54038801100ce00240c78039172e022c06c829701ca2e4201ccb8d004e00d45c5828700422e641b380751516016405a80810e7e1dbc45787430ef6074c01c8677052e08f41998b90816b2e3c5c6834310d101c601a8b8b03a60a1c03a8a8b171e00845cc8367171a004402c80d708f2127424b849f173a2e5c5d0803912c206845c0403981021d0c3bd81b4806b01d4545821f043500865c6818f00f62e7c0088491006a00845c44035852a18ac613402180f62e7c0088491081a02e40368ba1031e019c78b8b8b0516008458c8447004e074c1588297016a2e4422a8463172e2e4c243867706c610ec3dc87bd0ede1dec7c088ae8023009c03d8b9f172a0044038806d174200d42638021035a00e4223848b00ea2a2c1498b8b016a11542318b97172619dc1f0843b1e320f0a0d6c36506c22e5c05b8b928173131c01084cb0d223f0a05bc419094901c60088b95004e063c5cc8071172e02dc5c580891e2e3c3c5c48063170201d454580b9105e0a3447640b98326067c18a40b7972a009c03a8a8b173201c45cb8efd0f5e3a8c05c8b89050e22bc05b882f05aa2b045c040b9972a009c03a8a8b173201c45cb8efd0f521edc008807b173e063c05c8825174101c60388b9881cb0b640e640718022063c0458f0f17122e54013807117420a6406c8063170245e405bc47d00ea2a2c1b38059171e0d0c5c8886905b241543b788ae80e311f403a8a8b06ce0164004818f043e2e1c5c7834d0686))))) (q (q (q (ReplayFast.packedGroup 6 0x1bda3efcda119411f7626890c88f8715dc54845c38aee170a3e0c68118a51ef603280611abd1eee1148b248f73071480f47b18d9a1b3c43f47af86560cb448043e587ca2dd46f28dec8c831aec35b86bd0c823a746f047ad80a63e723cec32b065a23da3cdc0d706810f9643683e516d9190e34683a70afa190a3ccc57f09f51e562b581210ec11e1622580dc8f0732740a08b568f030fe46e9423384661dee32b865b13fd08ce1198a088ef3113c02083db06c20a445788388802716740094775a23244aa3b9c6c30d8a291a04ac47b089612ac76c80948edf381c27c476d8d7e1d9e26f84dd0065184e1e5861300650c4643d8311175a113c65a41d58d2207523b2c65714d112c624084b0850f11a47db423b94d2161452c41d383a60a1c11d41ad818a06b23aed07b16f91d6e6c78b4a8eb330b453847238e4624942b38a208eaf1b04769474f893611123a6c6291f6a3e6a3a5c07f1cb9004e23d80ed00263c0a18fc1af063e2c1a3a4c1031ef6125405c4743818203542654665801619946e9473f9bb244446a64471994e15ac2b48926839b0cbc4a9412589023092001cc3d024a435c0e68fa7199e042c03f8e8505a60b3c7f082bf0006360c758904d1d222f746ba8d4703a601742388ef5027111c601e82bf00c609340fc907f06be005439984710e7d000e16782bf039a3a140018c4d1b49000e16782bf05a63a1461e812521ae07347d38ccf0e921d0c5ee8173000635d4894904a8e930b3c15f82d31d0a073461e81f9027203040d38e3d0e9633aa0e6c2d30e923cc40e64743824a013c3a180a88e9330f464b813b19d5049609287491d6e34c23a5c14716a11d2615181248e87030c07a80f11b062d4474282cf0d7a1adc00282231a8d1d061c78472824b04940e642a39e620b4a092ce85024a0a8a39fc139034e33aa39ec10309951cee2ed851f13f51ca62ed89f70a6a2952345c6b70d7618f2344c68914521a2c4bf46898d121a1c4b2472586121912049c0190125085610a9075052a09ca391c5650ada24f2378cc1f21e631ba36bc6bb058a3a1a368c27320ea16b234ecc3919ca04ec64746998d6e1af48b7467d822a31320f4c6bb0d6e1af40f48be7109218f233acc1d0ab919561998ec88c9f0ccc73f44878d0e121a01ac10100690f5e36883d68c9703b47cc43e587ca3cb2324c441189518e62b78ca28c6b120488745e7805a179a001c19b000518c611190648c5f1124716443b8e3210ea314c47d1e4d18963488e7884c309846f9462184ca3a0230fc57d1ced187627e910a8c3715c47e8461981ee2bba30bc2c52135179e00d902a8a7304fc86644738ae6430a1fdc53913d50fd61b5837509f10fae72586f108e50f760798fb6853f0a7c7e54199833228ec1f583e307ba2d820ccc19907f60fd41f78b6687f737741fd8b5e833306646ef45a3873a11b21dcc7170771108621384210b4516e615082188b6315941c2852915ad133629b84cd1d1116a67458bf085bb1b5c16e45038256140a2d2cecf18f1161e0ee88488af3134436685290ac61ba46a9881510261f3c3eb87610276142a04dc09b0209146e21a8f490865144e3308bb8835b03042ca41ab835606b2281c333056a43fa280c5d7206e3c1431d44e58566203a262c2b50db112a63628ed0894b1c642bd900f1fcd125e54386e4891715ec73944878ad232e2102c6c504091156095851917f911460908728887b1b04608443b8af62eda01ac495006910b62b49086833306646f4440d89ae34647a7440794fa1a5c53f43df892a132a1ebc5d30c310f464f389f113d2148c51943c582ca35521dfc2970562030480a43bd8bf219a21dcc30b059a1adc37b43798d2e3d5202ac0550c790da628980b686cf05941a043358e2e3dfa18bc39d12350c56197832d12b50c4e033908c862321ec652430986ee0f3a180c02d006214b465683b4815f03cc05742f78ae611da17ac04f03150bce33d8795062d0bb67998f4b06450bae15c8d9f1ab10b967eb81fb02310aae0fd906285470b3c64b829b857e04d2146c1fb05131c1c82e8ff905a10a0626f84dd1c55002e00582810caa193c53a42818c9629e212fc5291811095612a825f15ee087c66d425f8452087457a425599aa2bcc1118cd284a300b400d8200849f012c03b423d847a359c697821f16fd08f66148b2b045a343a11cc239047a2c6c127859d1a0d093e6858227162508f6585822d04422c9c2ce8b22847308e466c8d2d0b3a34a211cc239047a087c66f859d1ac508f6582859d16f908e68408d5c843741dc302420d8bae197c72d420b83f23fba102c56b02423b420f3c54d039e14c429b8a3283cb022c24c9052804300845ec8bc9049e2f520f1c70306ad073e2a681cf14a9075625d8e38839f15342958a38839b325c61e813d16a106d60d28ab88367439c0d98bf502962b3a0d9c145027e2aba0d6ce590b29067e5bb8b7b0e162d720ccca3b07e62da20c7c691098d05ee24e8f9082b705ec6764131857e3fc2096c32f0d16023c2b6891e82331a3c30340bb8a223fda05ac0bb016a044c52940b58d6e1ad405a89d482270ccc15a812b0a4a305a075c237056a0ccc195831681cb145c05b40bb8dbe26c205bc4d1070a15a427240b59fca3a9c556851a80f734647f7407583f20b42038c7050e0611b423a80f70151) (q (ReplayFast.packedGroup 6 0x471540d980020362103c0011c2d00ce0008032837b0004703418f800238320adc32b1191049e2b58563122d048e3489006821f15a41c285b10d4e1aa43fb83028213121c5fd40e58d22029c13c40b18162013c7f740d184160342070c73b0e5103460008a251fca09043b340658a0e1d32031c20f1b31018682f813280030004185810f00c2018c4504061800242dc031800110fe144c463806500c242c407280cd90f22c72031c06300c206cc06680010a7a14fc06840cd819a038446b80010b0a21ca072c06500c63752070c0010a82210a066c0cd01c2043c44f84d11086220444f80010e2e071c2db884b0e12435c33f888d065a0812070c00101a321cc87b88d6819b00041858511108502fe38b806b8dee015e35b82ce807b063c15840258d1a386a011c7191d5900060878001114d005e33685ac8003005c01191190002009444588d70a3e15c42ba88c10a8e208c42e4023919e005e00b80250002033405f85750395005e01288d70a6e000441085710a8d000601288d705aa00f40ad80bf019a20240e5812301c2144408480e500c6423c000888b108e1ec465e4001817e009406682d5007a056c40481cb100a0424091908f06c2235c0708423210a11f4031806500c22a4c27083d900ae082410382910f521eac39887a3002e111c1c3800100d62b3c57c81270379005e46b80d1019a02fc00b80ab00461654030821f09a5008e46b80d1019a005c0118201049a3e6c2ca8bbf0b3a2f7a0adc03d0246018c030841d0365048e01e810900ca018400b8023186e2a5c100826d1f1a2202084c025007a0b541d080d1019a02fc03180611012072c2ca8c7b1be90386031806102b5033e2d282d081230b4435e90a280cf0b4435e84f4807b0b547f9803d05aa019c03283a1083a13d433386b50d72033c322403d88aa0b5401280cd017e01940318061002e008c1c582390b5a2aa427e8201049a13a43ed8b6b03960d440b68f57037e00f407080910e661d1c091810915be088c64044fd8c860e84709445585aa0094323838b08aa105c7f944558c8e018416a806500ce10bc1d0850f0c7e033e06880cf0d4108e61c5806700c2005c011834d1f12115421783a11082235c06880cd00ca01842ca82388717034405f806700c210c4219839b09910b5601280cd017e0e2c0e582d4843f0194031806109fa087c54944fd99ae34942ce8d2289a72be45aa859d16a1115606880cf017e108c20b8b3d21f20ac42e584c888333844327438b85aa009446b8419118214ac46b80d1019a151c2ca88cf071616141a687bc8833009446b82d5083214dc2a3806500c2059440590d50692361220cc419004a235c03280630a6e115444884d318422e8c198901910f9134e22a802511ae161445b4455804a235c20c82d5037211543648d53223243d222ac02511ae106416a81b90d9e354c0128c7a88330b540dc802511ae230444e852b0ac61064182888b0daa0ccc3888585119d1066012838b9182235c29580d1019a151c2ca88cf0b0a374216ac0250a8e0b52188c3470e110b56012806300c2079c86842558d1a168a0eac82905a1009688c802481cb40c43334025910a1c64012858303aa144429d85af0b4e1c244788e09102a1f3c06780bf18422e8c198835b0562098c3488fcd111e224444980e51129075646581d500c6018409582550a4a23c2012c2d503aa1c64033806300c2009421d8311119e04ac41284550aee171c1a6838b08322b7427e8ad48833052c5008bef083243b21c5c06300c2206456d431180c6018446585250256095656d8819069a4342012c1d511e2232c2888e09102a1f3c29d871901a2033405f8025002e008c09584d30eba108c20e8a8f0ade172438482550d223d0405482d107161af47d18b0884ab034405f8063004a005c12a80ab088a0c423aec06700ca018c0308c810eba088c646834d18de1f6c87644d38a761c6432386510cae22f447288db0f2a311442b81c7106230120eac0cf017e019403180611086213426988cf025631dc5678223043e089c6428c71193a0ac41358423083a07545d48c971922113c45944d38a7614441ec806500c6018470484d30fbe04ac63b8227159d21362d788808fbf144470488150f9e14ec1ec80cf017e0194031806109a604ac63b8acf193a088c10f8423083a32146388a8f192e3244158826b03aa2ea4227825489a720743a888150f9e165c0338063116e2134427886709a6324c16c87de90cf049c64d8197029d213e0318061024230540e3884e89a7165c2698c408fbf423c3ef83491f8d2136033806500c6018463b8d43163a352c093813d09a71224269484380c601840d9484184da0802418c57b0e1202fc032801721a62bf40568f57186120ae28c90b890531af4438482590ba222c46085191047018c095812117f9115621d885d00c61f0c460812108a9095645488ab0f2a21320abc5711fe5037e12a8157029a050c06f821d15912086031806121a120660328063207a322a3edc06300c204ec0a38ade89d3018c0308b47027a3232091c54709c2048a269c58f0fb61eac7b683c109a613a22d2c6bd09f1147628e85a4901f029c348827a8b631a1c2d8480b85763c323d8c7b10dd220743f4887f108e141c744480990ca428a402c06300c237c23efc06700ca018c3ef48038db6) (ReplayFast.packedGroup 6 0x249c47b86cf0a620c5c3b2856315360dd4464867f12fa029c62a84d113110c5e18b898886eb23dc36788a31096266218bc53111ee056c2928e0910261f5c36784d10256142c2c1831709762a3a18bc8a30ce626620c7c15b031e31141ba8e0b10ce0c5c69a4651911a09ac80d43758a4a191c43b911902b6063c106891f0237046c168418f9122239c29886cf062e063c43588c8831f239c3678531062e23242b480250ca1046e2bd8fc3038e083455d857b188a061c1ba811b031e082a1bac1c70af63eac0c380ad01ee407406180c1151e30042a98ea70681063e0188375031d19463288a2a8a4b1494341815b074221cc0fb81ff10ee06f44a99119111e23a428883171191254e2b084f8911f0e8427b46838a4a0c5c0ad86c90d0624b44898531188a227446446838d92149418b868322422242341c525062e056c622846d113a34d218bc15b0c8e254c341888f03f60c5a4a9cc451576258a292c91712a625fc292815b0d822624707881518ea210c4ccc657144d262632b8a5892ff23dc3b285371536207432b87e912cb08ec7444961826a136c438495d826e3bb40d3835892b719fc7bc88a292a7254c48b89270a6223dc36786570242256c7048719102a1d943e78aff14b1256e464867f1cf2228a4a9c9170ad6249e32b8a44923f21dc3238476841b07fc10645258cae29da23bc64107961382236c5250a6228da052c5730d2211dc23680a5013e10fc2748642922f195c4a048db91b624ac2b4892291b715ac2b68a0e913b227446d49138ca2250a473d11911cd23de88c8657136d23c6478892d0ace2902478c5630ad624f2476c6cd0d9e268a474c6cd0d9e269a473c651137523965e980d891b728442b6892c80cb33bc6758bbf19ce33a40328c648d171af435b80050d15196e365865a91af26b42948998859305a416448d3863e0b3a467c809059e232e1d1839109c120a631f8c871051231e27082ce9053155c35a882891830af416848bd9c8a063a421c53b2001056e0ad88428cb71b3436789a482b7446437186470cb6056c55d88229173364445bc3cf1167035c109477b83ee06f20adc77b02b6196c88c86e3104621dc440854b0e3242440ab85ff09a522062bf8d6d00ce13d426d820a8ef7191c0ad865b22321b8c411877b110227942b689189103196c45088810d9e229c464865b0a4a27d2450c95d065e2462440c65b11411dee2eb8880885b234c55b8b5f07e22d9a1f6d09516a20fb46dd415b8c8e1dec55d815b0cb627b20add1190cb626343bd842d03ee1b3c4ae88a7116614c40ad871912ba229c7ec89e50ad2232419589c305760f120adc95d114e311c4fc8bf10ac6056c4e148b3a23226343678919065e4482216c65b0ef6191c85d868d1c520dfc21648ab929a0cac4c448a9929a0cbc48148a7940a1a144ae48a1a232263244fc48b1c02434a44ec56b0ad2249244ac0d306763f6a427c5770a9517de2fb884e91270e5c66148918ca2292a447c65110d12236027818c9117175c81b888586d63642341c65114f61a0c515484d8d1a2132440c3a7198521fe3478fc2908f211c50e85691479219e4338a410aca2842433c5631c9110b64f689f5085a2792280ce290a02105c85d87070e0638a42e688670b91140685d87070e0638a42e685c70806140243ec68f209d21ee328898090e7191c10d486d8d1e420a435c6511496158c5374633852a18ca434ca7b0d0a2602421c65b0ca2280a302c8430c09219e54c850090bb084435043dfa0520f7a42bc11721a1213e27786be909b21dc3238609072e0e1a425c5691191211e2b1856514191c5638a855e908b00c400f820085fb07042ba8161030d04be36f82fb05fa08440978c3290871dd421742e79606231215cc2b905ce0b3a420c32b13b91cee103873b01b115e62c28578906314ec7fb420589a208122c9c56f0b9a171c2c9820690531ae431e40558dbe0a5c14c8054841f083c855424582c609121cdc39b0ed920962be839b1fe50cfe19f80d8904708cc411480596f2298c7f58ed51b35049e09388051225208e76688150fe227fc50290bf03de20867f787888a4313a429044518a62114240cc56f1f852016093856713d11fde19788448fb7029c2c081888f131f6c504472782560ad419987270db10c661998e110f1e0c6473f47278f121c9c3c883198b060c640aa87b28fbf1c6476547db931a270c08989f4894b071c57384a508751ef602981bc8d5f39bc35786d88f631fbc3fd8c068edf1af4801476d89f2033c26d84d903f207d401947678c820b3a3aec1a7026d1d1e33682331ba51c9635c86bd0e4906be0d78e048e7707242e6464d8c9a4032000c0010edd1ca6000876c8c270004309471580021d9a36bc0010dad00d60008034894b000425242ab80020aaa146c00105190a06000828085cb000417241e580020792180c00106011c4600087148513000414442eb80020baa36ac00120491aa60009112801f000400746438002303a2e5c001213916c60008fd68b4f000489e452180021482157c001055d168e0008ab08a5700045eb44fd800236ca274c0011eed1386000907e89a7000482e44878002418a22ac0011d750e2e0008c72858f00041634387800232b2181c00117810b560008b28852300047de427980023eca11cc0011ee1087e0008f388417))) (q (q (ReplayFast.packedGroup 6 0x27b4090812b17e9072688c83d1094e24cc2b5812100de072452c86590705072688c830b0e32149447e90d712e209241df89cf039208dc03c8b2e87070e0c2f08b3e894f44641e8830b0e36129c481812b193222945dc865d128201bc1c18acf19fe3242452c5b51756250a253d11907a20c2c45f81210faa1d4c6ab81b9094d0f4651b830b0e3626740958c9907a22ee40378acf1cc20b4a1e8c5b50a66327a05fc0bf06160f445048a73128e2994528806f0376048465488be8f371a4423040bf87a202fc539894714ca294447d88be817f151405f478d846e25aa3b7c0d71d691cd60db879b1f211bde3b18ac28c93127432483ce894f1c5c19a873506b903463b78a7f06161c5c28984a70a221bec74183b90dee198c38d88e10d6a03444de8e7114c103462888a5d11c6146428f8a4914da1e3458a857701a22b347e144a7894e14fc2a0911914e225144de8a61149a1614590473585a6234c75887348edf1dbc503851110970c2c05f476f841229fa273c5fb0bf21dbc16642098616139c538894503760824452871b137a29842c2812b18ca06ac64d44a786163a0c38d89bd1f522982104c64704124464185871714c225142738a710ace06ec38d89bd02562a1463689091cb230ec64b84a7145a15f4091890d1305082688c8a4d109625142738a710ace06ec502820914ee0e0c037911c8413293442589bd0616149432e821714f6082461549139cb230ea486c32f0ce1242e6e68b5107ee36ba484c95b051a19fc7bc896291fb07ec16944e78e2e0c2c273806a877b0c2c38b86f70db61ad437d857720060ef438444e78a7a44644de8a4d128a2984502884b0ad6134409584e70faa1d4c0a8c06f02a10efe1ae83bf06b123ee3e787e51b151f062ba90bc8eef40b438885ca81cb203c072829322dd1a5e37e8a0b198210dc83446798d2e26ea218c4310ac615ac49d45658aca15a42b18a1e83fb07ec34882d103fa1aec77741fd83f62e9c16884870d7607f2272c6c10dca139440a466f952a19bc48a44e58ba213943e0428b9f9219e4635828b0eed23e66b680cf075a121a47bc1fb174e422c1668393074a138236ac1f50da923a60fa8486851b0a345d381fb05ca3fc46b683ad09c1239e34682d1215e0e5c27043878bb2082c1c348cf940203440fa81d491931a34857891a91770c0c08c41d983b20b3a449c4d7216a1eca447c80916620e6427e4881993a04f4621487b849e0b4a1ebc20907ad21ae749912d1f99215616987ad10111a6634c8274909704844a24565941e159451f4823826e40848934609997604dc89281a718ae2de40a38cfc89631a1460542e597b60b9408c86bb00e90aae5d3868f21ba18241d682aa83b31af40ec4055852a0152180c6e31045043e294810e81df03bc258402980520c023bdc0ed0ef50e1e2ec838689a7134c339cb310ce51f5e59888ce89171c64245477396622202031c5df00c5019e2bf80668c9315cc32445e7805e179a2ecc5d9112519f6360877285e30bc433e45a789d2169a12fc56304bd0496142812486030074180400d832e00323bdc47d1edd0a365d3828c85cb2e9c17246439b92190a27ec4fd05a51c961978966839b1c9419681cc8e4b242419588f88e3743ac09a46e98dd20cbc195890c8dd3255c19688fc89a72cc4269461f8d6a1c922eac07512bd16360688b1486eb0dd44ce453792ee29c44d880eb13a914364d8856313390246598809111960b42285c13d197510c651f8567125510ae0f78d390bdd0f0e35e861f03b10ade4cb85631355076663e84e0831f14442e681e682b70ccc262411f825628d208dc4cf0eae14dc4d040d1874602d60de8d68808b0344022868f0c8e07ec30186bb1fe101160c7804510f60cbc195891317e2397a022d11902b60344106891f10ee191c022811b008a44640ad80d1041a247c15b80b503ee0b4205ace0b2232063c5f888ab0d9e1ba440a879101a2175c43b8729016a0dd4088832b022625c2088c579139d011688c815b01a2083448f860b031e21dc45486830856361c292877b0a623554704881510261f3c0b480331fde0d7c0f7804511fe1e544b840458fae14c4367818f0dfe056c1ec86c1065e251442c885512660764268812b2172142c022811f0b1a143408883c28857063c068815b0d064464106891f10ee191c37182b70a4a35542a38169060600cc1e584311ebe10aa15bc20d10ee0e8445d88730e0e07dc00042359e622fe2068c6e30a1e23dc068871922321b240ad8647046a15ec18b89270a621ba440987d7131204ac268850d0a160eec2c190d30c822a3c16884bb1eae2a8211ac9171312383c40a87cf0f2a20c449341d9925a41f449941118f521c6c11a85d5056e04440ec40d181a223da405c945065e260a3bdc92d065e25a23b2c937065e25d2357c6af12160cbc4aa46af86560cb447d40d18cae1d9454d88130fae262440e87e90f0e14dc43b811313b2259448b8bf11016034419885830d5d1a0e341890f065623fa341c32d065e2562292c1f711810dd6526896901d6272a0c7c6830a4a063c2bf815b10ee0dd4451839b12f90dd60ad818f06ea1a0c4c48765177620944cc468390ee14940c7815b074219ce04890a303fe1dea1bac18f0a4a056c18bc53b0afe019c5008719038e434c44f87091fea3a5a0c7c525031e) (ReplayFast.packedGroup 6 0x3f0a057c4d91fde02fc02286e307f60fb418286c90dca205c8a381cd004a1c6426c85250d8211744b18249015e17e438485610d061c7a057c9630dc61b242a490af0e0e11a40dc8345069a02bc44e86e307f6152402286e5103a1d4440a87cf102e1b04291871f00de2cd45b18b11153a2d745a1815303a20c3c023817d0e6d11a638c85cd0b8e040c84f8493228a0d6a22ec68f103107361f681cd068a02fc8a386e30cd61364234852507ca091c7e683051cb215241fd81ab07a21a84037819e839b13647f780bf0dc60fec1f680450dd60c142f8837f228e19ac26c84690a921b042768e6712c6247409a845d039913b68a386e30a560eae1d588e6839b20543e7881709da073438f45f1817e1b8c26c9147119242bc33f866b07da11a47f786e307f6011448e8683099d11a62eb80ab02310a1e872805108d20a1c6068f8f01861a62055c68f0be23e2443e827500a23fbc292824b018607f405545f18d1e14ac2928fef21ca014423482871ff6399c06081ad02d61c5226cc0bf228e17ec40c84d88a471b0438f879d039a241c3ca89c089b302fc8a381fb0bfa0fb416583050dc619ac2a484d91cb20f944898fcb197e148c1e844d9817e451c0ff85fd07da0b2c18286e30cd6175c292854907f613642f88619118a196681090d08c331b8c1fd866b0a920f440cc8627019e215c35f45f1817e451c371866b07da17f42fd84d903f607fc16583050bae14942a483fb062215842f88e650d920b340cc86272092033a2f8c5610dc615241fd86c90ede0b34291c19909c3189c18442cd808a0b3226cc305017e1b8c2a483fb0e8610b609b90d087cb030c1f243ff8ede1d0c74a84ca87db02fc3718549051b0a340d943e581a6072a1e9c4c310de0e1a1bbc89b05761ca2166c8a711423022155c0d705323882146ce850e35098e1ef863e842b08041588031018a40a471041059cb2244c1e78198819f189c1bb8e4d061100f621683e48043014c1694001817e069432c85770002144401e84fb0a220c144b08577091e033c082861907a62f6c0108233109a098a010c511020a08542d6912d04e600842918972842b1c641a6913f0393124c2e341059fd23d8c16d40cf8aee19b42fc8fc2807b00f428886590aee1c6443d81c90e120fb406790030d7a136426d82cd04163d7411983ff16ad033e43d8fcf09c208cc7348b56807b148c4684001817e069432c8577007a04141468215019e15dc2478001060a09c427c83a7055514ae182889b0fe90e9e35c86b511790aae20385b500de2dfa10ac28d0aee123c182861907a62f6c09a8215074e098e155826289e72de47f58d9a842b0c147e78577091e1c6438484630d262b2c10a83f58c820b4210ac2150da21a7c203823c87a715dc1e985ff1f850f4e0298577091e1c6438484630d262b2c049826d037a13d42de835b0f4e00fe5b5803f037d0a362bb848f060a19b405c828d17b60b9446481351186098a081c1031f2d0a362bb85fb1f85041605f81a50cb215dc01e848f060a0a34082800107ca033c138c4f907ea1ad435c83d3079e364406b8a80800321dc119887303ee07fc0004105820a392c1b583cf093a186a082c7190aee1c240828399075a17fc3a941058aee123c16d84ef0e321c241828233020a0b447f786b70c821fd488683c30d2609c4279826f0b5913ce27384070b6a37e41f38dfe84e30d342d641058aee123c38c870900a613cc3458e1d04e209b40fa9135012614ac2f885c9020a0d6c11c87a70c7d1a2e02985770e321a4c79a90570c7e17c42e487631e0e3b022f8c2db0b5f16bc30d44f3859615dc2478719060a13cc70e86e10ba913ce182805305b613bc10086e103bd139e582803f153d123e12790d9019d0a3601e866d0cb202e42bb87190e1217ec0674263928e29944c389bf146201bc047812b151902e61cc83ad0bfa1d4a01ec6590aee1c6438481c901723d742488fcf09b213cc2de835d06b2040c14b803c817321ec1f687190aee1c2427390c10b7a0d741ac8103052e0ac41468263017208cc6bc8495091e371433b8bbc89cf0fb438c85770e12186427082331ba62f842de803f19e113862ff8399075a0b347c38e4f111213821f6c7190aee1c24335866d09ce00942fd85f10b7a0b341ae83590d7a1adc3a48b191585072643d83ed03921a2c485875d07fa0fc45a6475d96ae0fcc6da468b9f620dac1e78d8d01ae0b3c742868a87db196438c85770e1219b42fd82d283930fb40e441d9872a076232cc6590a6b14d42918a548ea70c142438fef0fe919662a58753060a178432c47538a9621ec0378b528cb329cc4a38a65137e06ec095806f1cea1d7458045e1849e436416886bd09ed0ef686082db0986118c7bc41a5877a06922e2c30b21ae1c5c8148eeb03960cd41ae91192029129e2838dc287a327e44c689f50a06270a1dec53d077907265ab8dcd07ce37020d2c1c90e2e0c2c19a8357035603fc0e581a50f65072618590d722320c2c46987350f65015e02b8bb482a31aec1be40bf817e1c640a8851107f601ae185806a82a302fc0e4815114110e0e38c81371dda426406980c101aa070c1ad85c501720ac20a8c0bf039215244a38a6514a2048445f87d50ea60e0c1828150870729444a38121187d05464df812b02a1072618591190e36072448c898d13ea)) (q (ReplayFast.packedGroup 6 0x10ac182854b0e323d5c133826d070621ac1a24383807e32fc1a2c9d9136e044c52c406f80d6002c15580b90a562f6c46a806f068a3ec416d8383006621c41d484c2870701bc035800b055602e41a28fb105b623541ca887109850d16035800b055602e41828345003e0b4435b86bb117219021a2c06b001614ac5ed82ab01720c14019836b07e901be035800b060a0aac05c830b05ee08cc2a582e705a20d1400f80510706085c2d6834d00dd0e0e35d86b70c8236444598fb8868b14ac16883c3060a0c4c32082170b5a0d3480e806f80de139a17bc2f7008a000217bc2ab00d6002c1cc83ad0a561d4c2ff81bd01720c2c18282e710e203840a942e780160c2c035854b09e23f0a05cc30b017219b2166c8d5069d0aae0ab806a852732ac624813b19e9091e55f90f115bd03461f08cb3189e04ec67c400180020342005c87b00150856010808b06da231a005c00b05a500d61238b1c8017002c035803500a644640c2821500161eb401ac06b006a15dc1c1418591360612146c301141104160228a08806b00d416940ab80a60eca01ac0ab00d600d4082829300a60aac0708664820b01ac05582f701c20414029828d05570e645fb88c6851b0bdc3a340e1859a038210ac399118d069633682011e6a00c41558214820b01ac05582928017002c16940ab8a9600d60d2806a801701ac005803503f619a4802826d03c63a3c61b400b806a07e40fd806b0cd202ac08283e900163ec417382db09861a4414642e781c216d47018c3514090a362be83950a2a231a055c0570a9500d614681f903ea07ec035834505ce1c0c34881e306ba024c89a83b3037a0bac1b580ab07620ee417b866d0c7e00d41528ec10b850ee629e866d0ecd0ec6146834505ce1c0c03581f903f61a4489a81f5012606f417580ab07620bdc3368c3687630a341a282e70d221c0c03581f903f644d40fa8093037a0bac05583b306d63dd42a585c518fd0b9e035900503f207d40fd82e705ee19b488c90d7059e07a43208277010a0c4a1a2c06b068a1c1c1c1c86509f10d160359005051a07d403582e705250bde38b880285cf152c38b81cd06ae0f9472c81a9052209dc86b829c851b07d4035826d055a0a3480282e722320b3c10986b70d76221432042e780d62ee42a583e8859b176c29a429390ca13da146c06b04da07ec33687172121098e6a4814518ed093e127860f0c22370a127cd430c1a353a125c2331009091e6a183e71a8d082675c82e683a308cc0a941cd86161c5c1ae411b99fa098c5bc41199bce378c1fe8b62819f3b5481a835a817f02fc8598b110446346a05fcd3b0f763422057cab51b2d02a65928d5107e6356a03bcda719360b646a5406b815201dc297806b10f6093c1e38079060a0c2c16888c10c8203ec2a481cd042e366c695821d1ac102a60358c5b00ee14bc43d824f21b201e418582d11fde230485780c3018203e407d85490cda092c3478fa31fbd01ae03b80bf0a5e01ac1dc8509118207344028077017e01ac1dc81cd0a1214bc33681d10a56034405480af004a236c4b18fef041102be2188fef0dd2046c336867f12c60eac85740a9817e01ac1dc866d0d1e19ac2eb811900ee2304284852f05a23fbc0fe82bf21ca04d41ee90d080d701dc29780bf00d604140e68b791ba60c14057406b815201ac33685fb103101ae0548719017e01aa054c0770a5e02fc05480cf020a054c0e6c04514fd054e5bc80af815e315a082c30b0df5033e03b80bf0a5e3a0c18281cd14fd02a603b80bf02a619b4335852503fe17f450281d1059602a44898105033200bc06740a980ee054c33681fb086202fc297911901a2191c2fe85fb03fe02a48688209112a04da104c6e9099d02a64b190d1026e03043a180a905ed074605f828c82a7212c05fc0770a2208242a440ab9d223a4c1ab40778156316c05f86e307f61524127807700f23fbc460801b0186030407c80fb049605ac2f58273178e23fa093c3b109860dac16d40af827a1822055c1d10a4a02fc37183fb008a15240578b79024e142469582d3015600941688fef0d6e1aec0a986030e0e11a4114834d1b3502ae09380bf008a1b8c2a483fb015e07442928509048e0b4c0558fef04920f441ef8d7c848f38a410b8a62824f074429280bf0dc60fec0228549015e2de40fd834522320e0c36486e307f6152402282471afa0f7c09382cc848f44b412382931f5d0f7e1ef82db1c9637ec33b836b1b1a380a1efc45307be37ec33b8e02868b02fc37183fb008a15240578b7922320e0c05f81d10d9207ec37183fb008a152405786c10dca20541a28127114e228440043459bce2de486083f31bfa130c2ec8f5c83a302fc3718549008a0fec05781d116f20d141c1c383197604f462b4345860a0fb20e8c0bf0dc60fec0228549015e2de40e8850905a2315c15f81350a15098e0a08cba83a302bc05f86e30a92074415d834500a60ed47b4836b22320c0443586e104c60b6a1a2c0bf0dc60fec0228549015e2de46f383ed060a0c041f98dfd0e86244c216428787e63d746fe41d1817e1b8c05783fb0a920114143911900a607441804287817e1b8c05783fb0a9201141f683050602315c0e883b5005e0dac09a82db1976244c29c41d196f2379c86083f31bfa130c1ef83ff0c92376a0e6c0451ba5054e08c868f050e) (ReplayFast.packedGroup 6 0x2754266890e85131b3c15a8832850f197c55d427193aa0cb449e420d841a197c23b424b935222fc482410f808a26d44cd89af021e264210bc21711c22af2104c2090f85091e4b9808f143108ce348889b1f9a190c0b3823f071611ca10ac9010ace25e2104c9f30a3507ae3628153151107863618f008127024c51841db92d6284c047892e83b32fcc6098af7027a318a067c6a7019d074636586cf11ad07164e28569139506962b189d2833f27542b189ca83331c9c49a418d8b42162422c415f93b626e42628a5a803b0074123415182a2158c3ac4153949e1e344e641518a662932093c8470d2e159208cc6b50d660df2082c6bd02a1040e53c80e18d0e28c2068c9d103d625ca067c6c30fe502e64c3832f128d02be55181888153431c2ac4093870a2942037c15f00cd01ae38283530311019e19d88c480a7261c53f89e114e626fc4308a50807f0b4c0fc88c6807b1e3c862402b8eb6323a014c7af062a2442010cc971b4a0b646a3401d8de2051c0a08bfe802f0a2447c400b99ea2d940a08caa8003002c000807918b60714698400b8002002c00b830b003a16040108545038e008c7f3911921ae3b840c3402196620764404401d8002005c185801d004615ec0e382d30ca2434a00ec001002e0c2c00585451012015c27786ed042a186c2bf871706160b3c384880900422cc418986bb111e0b4c02b88550cd209b437b8356802f002c00080170a96071c573857b00461524404818d0042402c0ec901c802f00040058549002e152c0e3857f030e434c38c900b08d6119c1a785510b91005e000800b0a92152c38c857f0a56005c33988f90bfe424200bc001001615242bf854b038e434c38c83052016055c0288acb203a033c00b8f57196d002e4258001003a002c2c0803d094a00a41cb8d3d09f900a6000801d001600f401f84a501c200a402983b5005600bc1b7806705d61992033c03d015100fe59881d8807b002c00e8001007a071c38c9017113d00f601482cb0a560c14000800b0b0200f4070803f1dfe0e1c1a88e1902ba10b201fc0e103a100a601e800b00521a3484140298002019c1fd801d007a00a4284824a8017446401f8001003a002c3b98e67026a06ca01fc001003a002c3b9803d007e014c1fd85ff2016049c18280ae807f000400e800b007a21b4284803f038e15ec2458e0100dd00fe000801d00161dcc284803d0a5a0fec261806b1f620b6c01f406b8002007400587730a1214b401e82d10d6e1904445836b116d00fe50480451009002e00583af01262b2c03387bd09e900f601e801d0cda17f4169403d803a14ac33685fd07560004182866d0ee60074733813507f601ac000866d003a17e4849401da232000401e803f0f320fec00e80af820a054a00ec001003a43043f38f5d157638a401785d91542434c1e9403fa23200fc054c71b036500fe0008799007e122c1fc80a90e0a0d4432c8186815300f401f80a9015e42f4000848b17e20f42057c575000102a601e866b00021e6401f848b07f2066431580a90e1217ec16882bf026a43441a680be81531e641fc866b033218ac05486270c461c1c85781fb05962fc418480d7018a035424e82b10682067c11180ae807f00f4000803f038e15ec38c84a508760c142498025217a131c07b806f831215ec0e3816508d100fe88c80010f320fe42618581007a1a343848743026e00fc035c35121a100fe00084c30d1a16040378d3d211213f42f9806b10ca0df201ec66d00021e6401f871907f200f40008799007e1c641fc866d0e061c1403790c1094602e418282330f0102e61fc830113ee27ec4c789ef09a2158c2c287e280df130c725849108ea0274265406b8882130a01fc001007e389c035848b08ce434a035c03f00021e641fd85a90cda01ac00e878900de1422035c06b00df19b4000803f0b521e641fd85811c6a08cc42280b922321e22035c03f00021e641fd866d0b5214243c490c109221cf411984f2807f000401f843b0916124c26380f721a500fe000879907f6130c336803d803a282488c8300803b046400e83f107e62de200ecb7107ee37f2005c57f0b020eba000c06b00160c2c00085e1109e123a000c00b06160c140378001041207dc146400180d6002c0378031061608240fb81e103b619b41198001159615f400e84f50d6a36447d882db08c6386c7c480e11f5d0076035806f041207dc0008acb00160c2c0fa830509de0b9c0ef845b08d61b842a5866d03b600740d285af007d0006005830b00de08240fb82330cda00c4035800109f602e42bb80e0800301ac0058209061601bc0fb866d046607740ed81f503de0c1401681350062007429585110a9615dc7e1827109f219fc01e83a70b7a034425f84b70002148432d86e5102a0d143f890bf1d4229ea068c03d02062aa45b582930276034456f4209801601bc018801d0ea502e66f390c1050e2de2037c00b06160c1403582ab017201bc17b838304661e24180820910d6263c4fb812b17fe2b7c6408147044631bc1a68c8c870701ac155806f05ee17fc1738ff685ef002c1858305104101be035800b055602e4295830b05ee01bc02981bd070621c427a80e10e0a15f477383bc870701ac037800b0a560aac02981bd09e202e418582f704660b9c33f82cb04021a442ea86c70a22000437288150fe2)))) (q (q (q (ReplayFast.packedGroup 6 0x22b447742458cba1bd2106cec30c0907ce88d835503e60cf410641238ae6048a121c5d31fa9075e38b81d706b107861bf81e0846729cc2b18a50843b2bfc73d81ea841b027c06c41d7843a075a0f9c27704f6077410641f185f2078c1aa8be7030209da0ddc979037624020f3c3a32145075e36e8e1e831f0e3c7e9418d960602a20aec6b90d7a0bfa08fc5ed0611044e72583eb08e90426044808504ed033e14e8be705f5005632b8015031a00a40678109021f071c2bd87191eae34c2084c18d0052033c0fc81f50002005408487d7166215fc18082cb037a057409b824482131b8c0f3818d005207bc37588150fe242fc3e785e31146043c2f486ab0212047c51a8a3f0b0a0cea084c1090225033e0c680150bc63e7c067418d8dc600540c68f3f0002075c0f38f3f0002063c0ebc58116620e6a0c7c6910b0200042a3818f08421c2480b8f8d06a22f448968d84831f1a442c08dd30e120d4480b418d802a160400086e3019e1c640e382db097616a40c786c90dca20543f8818d03e60b920c6c0cf002a000425d8a8f0b061c642d48f43129a0ccc4ac40cf802a2fc476688150fe20004067809103de42fc17241678c8a104431e40cf802a2fc42f1897d1d9a20543c886c906ea14dc12f88ab0af229844b88861139d0296775800f1df201b2023c5bb030d005632b80cf0d923b3440a87f1014a42fc67d81ef06fe0b3406781d7014a3b3440a87f1217e07bc348824d02ce3fbc76688150fe242fc3648cfb008e1ff47e48681103a1fa422386c3103223c4400911704e2225c4e5852903e20e040c6801509c9059e0528ecd102a1fc485f81ef0ba2240c0b38fef121d059e49686c9056a0924499401589aa005441e828a814b075c06782e511360004348862502ce1d04052839f04660d1c86b416791360aec00084b5097a13a40b388e483af075c13382b91d9a20743f4824312ed0ae6133800103ae033c766881510861f3c4b488bf12e1099e3648c951d9a20542f1897d03ae1b0c6058a7103ae3b3440a85e312fa0cbc3b48001019e210c52641d791fe3f8c4a240cf8cae178c0eb80cf1d9a20743f48925144207ac50b41d78cae00a40f780cf0d923b340eb881d0ba21fa415e40cf8cae000441880cf005207bc45186c91c461aac2e88a0f0572248a067c657061e1b3c0008687005207bc0eb86e70d5a174440a87f10bde0dfc1c28317019e0c6441888130f0e1b3c495832d13920aec40c826706460cc408f82de86330004500872512550c5e50088da861f000401481ef061e07d40fc86870d923b340eb88150ba21fc444185ef016a0e144cd430f8d262062184c38509d50b162b88892825f0b1409742c3810e184a102c51904090ae62b58450851b03b4778428985723bb2125c2c30dad092636085170fb907567df8bb28053092432b824900520752089ca1f0af22852014cfef0002024476688150fe21424014824b165a264c4e28113142d092e4e5899d06120ccc1444029800202443648a4d005228b20eac0170492228c28481d51fde092c5ed8ecd102a1ff43608723087a135c2b882710cea10dc1728c6b051a16144999117139d0a367a1830f05190bae5568594857b29c44a281eb14c107560008fef03aa0af2172c9bd13be044c53042bd802e092e4518ecd102a1fc4360889d04960af488a89df165a272a15ec945165a24b2125c925222e2712124c509002e3fbc1a240cf819e1d5a084c569070a41ac084424383d625c20eac53b03a902560718094839307242e6421d834e0be2106c3370539071632f85008333348469f821d1afd005e00b82e5002e2e9c0cc40179fde005a093c43b08462a3a05bc2430a41005e2848017041a38a432f8000802f142400b84d30dc641dc18b846d0492005c26980450c0e1c1c16880b70d7a1bac40a88130f221ff470881270dfe0acc0e38375030e15a40aa824b038a2bac516424b92963b144a840b792c61b24372881b10261fe43c384cf115602dc195833305d502de05b89dc84931424106c185033300041d28393090d057e83a8e6a82b7258c69a40d1913a258c21e40178a123fbc0c286e3002e00046229077062d02de1eb89de805314c4084401786a6005c0cc82d1005219f43448471104e1f4c12482b30d7a00a433e868908e2209c3e987010f2e1cac7ca815b04960ccc7628eb305be057c0aa8583226e08340f380b701a1092648889cd117e2742106c56f0ab1066600b835305a20af435e80010b1a1a2401481990d8626e452d872713b5066650d880d104e1fa41068319033226a40f589b2841b24444e889d703d7147c6c5401786a6005c2388f9500520b4415e8001041a36c412484070b6a07ac4f089bf06661c3a1a9c35306e20b4400083839196055a1a9c2d106a61aec15f82bd00020c0c30387070b49056e51c815b133d0dc644e89290d0611b469a4199833224121b7d0a11a410d4e4b186c9008a2274341875685570b44155840c869f25dc2b1896886771b3424b43178d1a0c5c301429386e20a4a0e9ceaf03a508ce321838f04650c5e60d866a862b1ec485f431383be368a17ac2f514850c2651b812b13390c06598876d07460e44474803285ef0ad41958aea85d70b74262896e85cf09445ed42db862e0002155c4d3111e1dcc33982cb0bed074626781d10ead0a4e1db82d0851b) (ReplayFast.packedGroup 6 0x3fc69b80c1018603141488bcd01f22c7423f83650896004c3c2872f0f3e10e2009c0c3049a095c1298d031f9634ca006c0fd1a8e352c00f800d1a86004c5e6803919ba03e407f8b1d1a6e00dc02d8d45006a0aa404a405b81f22c7407f8d3700b603f46a3847f003e036c04184ab0f8e2cec39880dd049a094c080408381fa351c0628447089e35ec6a0403980fa017c07e8d47003e0a3402d80fd1a8e11fc0b08b1d01f634dc141827f1a7e34cc01c87c70f6e1cc40418d4506ca112c21c408381fa351c06d80c301060b5c68181dd1f9621241268321017a025a041c447089e1d3c1b68d4080b7353c0cf807d00be03f46a3847f003e036c14280ef0f8a1fac3a581a10225004e0068d4300be352c00f80fd1a8e03d40798d3719ba016c6a280830026353c142828c802735141b280f319ba03d469b80f1163a017c07e8d471a96007c34a8013013e3502009c03b053a11243e487c70026404411487a50f6e09fc1c483150c5d027e6a280f319ba065c07a8d3701e22c7407e8d47016634cc13f809f105d02ce02880f501e22cec13288350bfa30da02dc0f51a6e03f46a3847f003e016c3da409f8c161a9202dc0f301e2017c07e8d4708fe036c3e487c50f56016c07a8d3701e22c7407e8d47018a0a1413f8d4f1a66027c222803106be2124403860b05d9027e07a8d3704fe34cc1428d4f01e2027a006cd4b001a02cc6a2837301ca2f3407880f51a6e0a1413f8d4f1a661d3c04fc09f053e2cea072cd4b01fa351c23f80e50e721f2c01c819f9a6e03fc07d81a481cb352c00680b31a8a0dcc0cf8b1d01f603e469b8cdd050a353c072874e833f02cc6a281f11a6e03fc0cf41f186e60a146a7874f088e0aa406e40bd82e2332a059c0fd1a8e11fc05e87c70f6e1cc40598d3701ea03fc5e68cdd089602a2059c0fd1a8e0a146a786ef1a8202cc3188b1d02a303141b58409079d02f600f80fd1a8e036c255844b179a03d43da8d36801b03f46a38d4b08fe00345e680f101ea03cc69b8039163a016407e8d4708fe036c3e2805b8e9605445494039803e03f43da8d46801b03f46a38d4b08fe007c06d80c500fa003463b805b03421fac3a287c50fc212ac2278d410b1e13fc7dc8d48801b03f46a38d4b08fe036c06280c3017a003466e80f91e6e2c7469b805900721d2c0a8cb03199500e600f80fd1a8e036c3e284ab01de18c42278d4f0166350201acb1d006e016469b807d01fa351c23f801f01b6030c22580950956093412987c5167634cc3a580392096332c1908d3e801b01f407e8d471a9611fc01a800d00b22c7488c8276806b007c07e8d4701b603143e284ab089e112c6a08d451f72392c6a4840902a1007e07e8d47018a0f6400f8d4907de0f8c6a091491a85007e07e8d47018a00d400f8d4d07e207c200fc03507b20ae401a80c51a9e007c0f8cfb91a8101ce3858d3e803f007c6a580fd1a8e120406d83f3163a03ec07880f91a6e2f3466e844f03e21674257401f81fa351c240803507b2036c06280c11532392c6a08d45079e0fcc0418449005e007c58e807301f603c40998cdd1a6e2f3463b81f1050a016c0c98eaa806b0f6407e8d47006a350c1ed90d91a8107c616b8e611a05040614f8d3281fb03f408081a5963a067e66e8161828e30aa0a8c14d1639048e0a58c2a8227332c5818c7681cb111c054c653185502964339119015200540528353188a0002067d1190029029647880a5049a2fc40cf80a9019e29bc40f91190a19033e0a880a90ac622442828a36815308cc433830b060e033c05480010a26085c2b090070d1a1c6c05286fd0dfe08dc1a9850d0ba20ad42da8151193e2f0c17940cf91e202941268bf1033d02a6526856314e102962b08ae311e206945e78867069e029c34881fd21260c1405286b90d761acc07281df019e2f44156806b1f1a087c0b1888d0eee0dea052c56111e20d3c4338691014e06941828ae3179e02940fe81230152035c06a843f06760c3c08986df1f8902a62b088f1069e219c0d2830504f20adc571869101521f6c0f98161055d02a65e781c106963e3413381f101510ade0538555031509e62b08ae3034a23c413c86b50d7a137c2848867069e23c436a8fd284f3155c8238594834b048c0d28015046501b60f2827900d906964788867069e07f409185610dfe0dc415b80450d92214c37288150f220e040d2886711e23fb41a741a5834a271a1c0c691122a3b14118815517a23e343ed412382460d3a1bac30b0a260002091c12310cd0dc6523856314d50d4e522856314d102961a9829901490d4e407858717a10d1e105801680e3082c2208070843f1604036821f0aad0cee1c5806c866f0ad407583330f261e2c36c43239bae129c64f4319988a2ba218bc8631a610c3e1fc85430cc9091636d824485ff07ec00b42dd86660b7217ccb4b1a7e089c6d442f597520b645e642e5889234041b18fdc85bf150400041458286051458242cd850e000215ec29d1ec21bba100c04f1eae080215cc62320a10a7623d844910590a2e7ab82f484ef04d409b801b018238f206fd0d117da037c29c81491589037e5f6914f154902fe06f80be84e31adc16841d983b200745548b6b045e089409d8ac884cf069c0c642098a760822054c5750151057635a815c84bf43bc27a42499a8612246a540898112)) (q (ReplayFast.packedGroup 6 0x2d241168d1e80271c0c7218fa506b1003686b876e800f00dc00c8d471f2600646a3801f19ba001c2d98d4b1a92106c6a08013084e103c6a68d430c3a1ea43d18f311856010c68140079856352400f8cdd027e31dc7208575003e33746a4813f18ee39040038b030315001e00c8d47003e33740068183185600d401c84470146115c23384651a8a35041b18007163a316c72383d9081e35248008d4309062bb43d08721200e15341e040078032351c01c84571a8a119c2238035003e33740068181199630ac085818302da04f463b806900c20d2c7c68d4b1a7e34dc242828301ce001a01cc0350032351c261801f19ba00340c18c2b00722c7409e8c77006a00646a380611a96069c0428041001e0d240398d4e808300646a38c2b00722c740a58d49084630da01cc035001a00646a38c5b0836109421387990072352201ac01f19ba30ac00c8d470b7a35240a58050801b00646a3801f19ba003475b8b1d0082072c2de80348033006402680519d6e2c72026c051009a007c66e800d00b2072c2db803480b3007c66e81a710f231da020ceb7003e010466e405180a2013400c801f19ba00340e18059163a016c6588c2b003604f40998c7680b7003400f8cdd0032013402881c300b21c647ab846104de2cea02cc8510f363aa2028c0191d6e007c66e800d009a072c020c1a7008101360268d4308fa017c00c801f19ba05b40c081831856332c0858059163a04f40a58c771a92069c02d8051051204dc0ae81d709f2151a030c1a700c101a600f8cdd034e06746a580619dbe045c0c64051963a03a4028834b1f1a34fc38e8d33186e2cec2fe862080a30144006806080b7006400f8cdd1856016458e814b1a92060c00685bf0e12016c6a0805100c33a5c235901d1675016e00f8cdd1856016458e814b1a9216fc2cb805b057a351202dc01f19ba00640c1870900b22c740748c2b0302332c085816d009a350c23e805f08be09a41458d3316761c741a48d3e80b33adc00c404d80323adc6158b1d009a35041f980e9003e337409e8c77161e00bc02c912322b235146a784490dde3d847294059803e337458e813d18ee069c0a58d49026e01346a08b0f00b2104400c8085001a0f3409782d5186d01661f98e4b1ed627d46a2849d1a96161415e404d9856052c6a48405000101060668c768033010400c8c768083007c66e81a7223204da00cc00d0032350402680cc8073382c37d81ce8033003400c83d907e601e458e4019803200de58e8c2b003e337409e8c77034e3a1409b4019979a00dc00c801b0096340c61580591a9a17940098771089e010400f8cdd0072016c0308d430f4a104c1c684e31a91018622780e3003e337439987c9166612ac0b681730b2e06d4665405b889e010400f8cdd07760d843bc8389049e1e842d187211a9618a42838b0f18ed01660068079085210546a4859b1a8500e6240847f1a9e168c6a5401f803e00e201bc00d1c79007e5818161163a003461581491a923df467f8d41199630ac0b78edf1a96004c1ec84250826351c12480ed0b3a00dc75b8bcc802701e4006c00d0026337400f8c7701f2033200fc115161d004e00680c1002634fc00f803998ee04ec6154037889e3b5c59940138026352c38590291a9d007e08a9060802700dc00f801319ba003406080f1179a018401c8d4101fa351c0788bcd003e00340098cdd00b62ccc397875500b20bc418f8c77229a332a02cc0fb00260d5200fc0391a82004c00f80fd1a8e05b401b80fb01e234dc5e6844f16661ce43e586351a9e0c5c1aa4039802600e458e80f11a62004c66e8039163a03c45e680591a9201a420f801f123101a600680c102da01860b88fa31995016e0ca81931a7e0bc463b40598026337400686bb0d6e03040a1806118ed00e603480378026003435d86b7018201845494013801a1aec35b80c5018203e458e8061163e098a006c00d163a004c01ac1231a91003607880f9179a33740068175185500360788bcd01fa351c0068d41089e004c6a480f919ba167c00f80db16661ce43e584b2801b00340a88d42801b03c45e680f919ba004c6a4800d01fa351c01a844b1a8a154c6658171032200dc0ac8107021a3b7c63b40378ebe1f2c325403581fa351c07c8cdd01e22f340098d49006e1dea009c00d0026350c01c8bcd006a016c6a080fd1a8e113c02c405b99fe00d202cc0f919ba03f46a3847d003e036c0d68597006e12aa01ac00d018a00d458f8cdc807303c407981a4806b058458e4013801a03140098035179a03c407a8c36806b03140068a991a82007c07e8d4701b6113c01a8d3701fe00e47298d4f0b82350407e8d47089e003400f80db0c5a153c6a2847b0956165c0d6403999ba00de3e38731015100d600680c500260a9c0008413186d004e20884e11ec9003607e8d47018a352c006859d0b3233746a480f901fe2c7469b80131a8618c420882b907aa187c72840138182030c06280fd1a8e352c2ce8cdd05222f3407c8b1d01fe34dc2cc8d490026351401a8447089e35041b68631167617f420e80aa806b030406180c501fa351c2ce8cdd05222f3403e80f9163a016407f8d37003e00d4126825704a6340c699829f1a9e162c09240358182030c06280fd1a8e167466e8291179a03e458e847f003e036c5e580dc802703f46a3859d19ba) (ReplayFast.packedGroup 6 0x5ac03489210879005602f8023008e033c37186af113600044129119005201a403d8765106a3f341988839002a0cbc498405fa232011c01180cf148a011406780a911da1b9440a87cf12820114067856b01660cbc21e868500bd02ce45f896c80bf22fc52b4023808e008c00080cf1282237c0228ecd102a1f3c79f802903f207d405a8a45019e22fc52c4023808e008c06780451d9a20743f4805f128102862b385850a3a05dc3b0405f819e07ac52c4047808e002c02280cf00be276488c80cf1d9a204c70889b70476193a02fc00b019e29a415d8a591ea220e2023c047061a446402f409b866626da02fc0cf0689011e0678bf113b1008e0678a68803307fc00b400b8e321f040058eb721a5002e07787df01e206dc2bd8001038e008c0238ae7021e002c2d58207054202fa005c0f10b22000404481c701e203bc3ef800b0136122c33381b70ec63cfc57380c501b2179c150810f01660284388827102cd002e07787df01e206dc00081c70ec62b9c00580b70136006402f80bc816f03c42bd800101de071c04487df0046011c79f80b7008a0b6c064400b81de1f7c078857b038e008c023800b0b56037a005c001011203bc0e3800b01e21f7c3b1850f00be06dc573809b017b0364150810f0b59002e07787df01e206dc2bd8001038e1d8c011804715ce02dc245809b0032017c06c82a10c7e2a64005405f8fbe071c011871901ae0f3431f87a7017a017a00cc00101e203bc04480230fbe3cfc38c82090032127421783050ede1b8415d82928033071c077809b0fbe2b9c06280ef0fbe000404480f10ec63cfc0878029003102de2d580b681e315ec00080ef038e1f7c0118047024e03c415081d881e300040778ae70fbe2a3c2bd81af040d03be2bd8fc304de434a00cc4070031032643f80c880e72094000406989ae1c642b780010b1a01ec29d863900d2164c0e1807280d300c4061806881db048445f85191565039e0aa823100d62f4206ec1f51181032e3f281eb128d031e00a81bb042a19c44bc40bb967233840a08c82813f1af406e40898a82212a042c3690fa21952030c1fb20ee04c434782bb1c9e000414388bb048207b403080ba81070704634407d82420872031c2310485017e460821280ab031c06585948097074c4574005860a001201dc6c11001007e03e8744801f01f43f540058bae197c007912f0c02001443b801f00760f3402582ef059d012e38181e306b23bd407f8f0e8077084432f85d7041a204200fc65f0bae00147c388770dbe185c81b83cb0415003e1c9800510ee0e9422a82ce800b3e1c32f800f000a007c24a85d701cd007e2eb865f001e42ac3ba8dc101060014219801f085d003e32f80050c6e0f3400784130075003e007865f0812001431b83cd007730dc02a86a0801f197c37c803b000a31146438dc5001e373431b83cb079a1b7c7148db5086a112402588b508aa3af417d400f8c6e197c62285d70816103c20186f91c5244bc6da8aa117c2113461b88b51dea003a002c03b0cbe31142eb86df0c7a20440318211190e001420584030df238a4897863315421a6c5d788ad1309001632f8dcd0796175c31e8c45190e017c20284090009017e32f8dc5188a175c89786011b6a1a6c3818449115a091451740058bae197c31e86f9086a0e9404480050606045c0d9403b81de00ec2eb80170cbe020c8558dc1042202a46e9820d003f197c3ba8b57082e17fc6e6801f1b8a126c18c401f81d211f432f805f07b2182c5f583650f521eac3db8731010a0b0412581e905de021c6bc8da9003e3342042c65f0a4e03b4181808517c210e43c2808f013d03b608b88808077197c62283cd079603b46e680a907b2178c6e98405082636d45ab8445007603a41728dc481df175c00b865f188a0f642f186df1bb218f44088775079a0f2c0768b571b9a12040548dd3080a44bc6da869b088a00ec4568fbb1b8903b620580a91ba5039e36f90ab10ba18ea06dc48901b502ee47080ba81cb2a0456c40dd80ea06f201ac30b06ea00d206dc0db091a11fc6f740db9bd612046fb40c9812629e2037cae7038e1c64000806f098212e427485a706b502061d0815680ff1a141bc407d80fa032470788cc80fb01f406480cf11b901f640a80c900fa0bfc00b82bb03de07dc03f88d910ea032436088eb17e212c442c407f90ea03243608081004a22c409683c510b101f644c80c9102a01fc3be807d01020bfc28481ef10ea0cac12d868511d501fe06482ff0f22226403f80db10bd01fe03f808106560c6c15a888681b701fc0408fc08193032447980cd85be212a064c8f31c2a236444c80c9060e221a064c07f01020ad4199831d0f2e20fc76488cc818b0cf419f40c180660b1c56840b78236051405b40bd9dba0d7200ac973002a25b200cc23d13fa006205dd12d13fa09d205bcadf029a31ba059c27b03aa09ca055c5b913fa0d5a054c0bb08d9028e6338afb027a306204fc0e32071025e2b48308812b15fc18040838bbe083a03ccba7030901ce38c873a80d3032405b406185c6057a02dc247126901664e8812b131500b601682c880a3093c39f404d8a76233a021c1b706cd010611f8339064d00e65ac82231b1100de5a78b58806b085c003401f83364152002c5cb0009006600c801f16fe08a4697401f845e08ac58b40199b3a))) (q (q (ReplayFast.packedGroup 6 0x3ec05480d701de20dc74c8242806336fc054402597e2002c0b280310d22029c2d4806b02120092018c57502ca00c42ad855d00aa00f2018c043066205942ba80410f7225ec030801501c202a421b808b190e3be468284e901f6110c24c803108de1ad435c80c11ae21912021c061002a0384054857502ca0c9435e855d0ab200c421b8583198e03ea01ec6bd09ba137c03a80c0806315d4020897b0aba15646438ef91c5e126401885dd198a0baa012c581014e020c0b287db00821ee403680d9087e156a00ec45d0cce143c00980ef0b6a3162004d1190012007403780ae803b0aec00080090ade3f0c33f8f95003a02a405781c7151e0594192858303120ca4732833104d208c42ae86b5038a03ec07785d30cf61ffc41d8712803b002405782bb0ade071c0b28189065218841684009a23200240008825003a160c01d80cf1642008a00ec0090002209486b84bb004a00542b78fc30cfe004c38c85c9037243540aa801d065e028402f80ed00e10076361816d00e605fa004c16d00e615bc7e1867f0026002400d801d01fa016c07684d10a3205e4254400982da004c0588008803b00040408692803701c404780bc80270004044810b007600040448013024202ba009c719038e15ec869801306161c642bd81c700361724869800b2016119c5508eb71c02061c00081271606007401e821b002900f601e804302762bec2f28af280872b1c2f28ad2807b051c09e80a30bca318200dc1c70e32434c00d80f51b26030c2bd81870086002c0e3857b030e1c64869801b01ea364c1ae900b013a026457382e905c2154435f81630b621a4a00dc1c70af6061c00590d300b22c0c75b8c15003615447df832105d239b200dc059003644640058bf10edd006e0e3857b030e006c08590d300b203340008b031d6e30542a985ab0686002c8058ae7047206c42c1815501b2031427482a10152012416881ef009e3a5c0568255002a00640118079007a10440ec403d885e191c85f803d0fdd012635b86bb009101660e390d31d6e0cd4085800b038e1c641ad82b10af6061c0d88f0b201619fc14c829521a6006c5818ae70b4e152402c86b72232061c1ad82a702aa023416881ef0152008c00c807905ee0cac3bf825c80b3061c1ad855104c2160c88c80490d760b442fa81df04010126288816701de02a405d80f1009208dc02f807109a21f62024c0bf00b21c3200dc1c70e32006c1ad90d30916071c2bd818720162bf40248b0301bd006e869848b01ee1c642bd81c70392061c0d8800b15ce031400084bb15463ff400d813901bd004e1ae870901ea09bc009410b90620002083c3d90959018644d8060820715a408f4073820e01cc0814107816e15b40574103807615ac057410199d21bcc67b4015802a29e2065c0150195031e00a80c681fb00540ed405b802a016a02cc01500b103ee00a8a7c81f300540dd4093802a024a070c01501c103ce00a810281e300540a94053802a014a05cc015017103be00a840681af00546de40d1802a23d2067c01514c9032600a89a8817f00544e840bd802a265205bc015146102d600a8a228167005449f40af802a251a054c01514fd028600a896a813700544bc4087802a29ca03dc015136501e600a89e080e300544a74069802a244202fc01512e5011e00a8934808b0054482403b802a2942016c01521d100a63f6814e804700544df4019802a261a00bc09b13b1005600a80170102000200bc01505fe00a400b801917e2202a00cc019002f005400b8023000202a462280a502b500a60008023005a2fc400a8017188a00a40228ecd102a1f3c01d832f12d225dc0508970807724f44968579126500b688c8023014a011400c843d1d9a20543c8868512b219bc6ca4019804600644ea81111395006619580451d9a204c7089119004622ac4bb865512e1005e88c8023014a011400b8019008e21a40e888411301006600b91190046005417f80451d9a206c40987f90f0e00644c1802d05ba253200cc0450032277c40f89bc80333b3440d87f9014a1a1400c81d0805b0f5c4a4401987ae22aa00bc01505fe4464011801500762fc403c8001002e00641ce8fd9005a01c201dc0451d9a20545f880a512c600ec0228ecd10361fe440588a907ae26041978942805301140684023802a005c02388190bf617fc2fa802900461b2402f80450002006401289630eae299c0fb86e3015201a4295830505961ca4370807b1cca1a0a03dc08702ee05f45e28be91e620d342de807b037d021e0048c5702f2307c798834d0b7a2aa403dc2c3085d01a65f0817d1885017e00087191fb220c444e404785fe0052014c01505fe00a42f380150032005c000857b008a1c6480581c715ce0bf42fa85ff0bf60a041058133008e1734547805f06fa104c00e405f990e10bc2a980ae808f3ff48694023802a00a44b180170ade008c0228ecd1026384440a87fd103217d42ff85fb10b6251444e843d0d06000400c81f705020aec1bb802d1aaa36fc1a389431b3e0f2c08c886b0886154c4148ef71d7a3f32014c0250029008e0008081002b000402f8023104a00a442282c5008a02a4011805f104a011c0148251002a160c89d840d1a321b1c41a86e51f9a204c198872c802b017c30d80870046011c02f8825005221141288929002a033c022844501aa) (ReplayFast.packedGroup 6 0x10a420e8423006e006c7c88479093200746db8dcf1b8e03a422486ef0f3e1f14083401d80ba0a3c30a8c931b7636b46dc80e90dde1efc094801e80370014004860b0432014400383230c2a324c0a0822302020d246c04017800e000c00c90fa801b004c004860b0006003435180d50942127c09b90fd1b4d0036004860b0019004e00b8012801b003435140178c1616d2009c71b0012182c10c80070006005400b800b003636ac64f817b0026014200dc0070c1e185400d80511926004e21480370282004a00dc003002a05ec2088da8802f00243058219002e002c00cc00700061044209801b003236ac3078da88033001c00c860f19e20d2461b40198032376200dc7830c1e00661138b58802f00243058219000e005402890a714a6002c2148423006e004c2ce8dbb0c2a373a009c00321f6004c67483491e21004e30a8cf3069200e2004c00500120a5c0e682a3109600045708007054a00e461b84110032001400a800300120dd4000884b0a7e0a5c0e681b9014a144452f900914dd003e6d482030442089417c8d211e5e35fa004c0050006034c09b8c8f0e2e0d64151875a8007001400a83310e2e0d641ab80ff0026002400283750026448c38b8001109644644ae80ab06620d5c1ac80ff000605b484985750cfe0b3c35e82b30d6e0aec2ac8bb50302191c3318429083a108c1698aab03de09b41588f7b04fa005c03b81a3001d005e00283750002212c29f9119133a005c4dd900d0b9e1fbc01e89a6801f00141ba801322461c5c88c895d01560cc417a807701b600d401082d901c63244007872f1665000e002871706620d5c1ac80ff002a0f9415882d3000a005438b833106b20d5c06e8f1315ca019c009826d209a3ac48038573059e0afc3548005002a1c5c19883591cb20d5c1ba85c101fe13241268013224644644ae80ab006a000c6898025003601dc33c801c804b0cc46898dcb0e16006a011ca5f0b0a26b200ec0771aee429c025401b8646370c3a68be28027001438b833106ae0d6400a801303562b94432855e802715d400a801b00260b3c35e85568037001438b833106b2070488c8d1700020d5c07f80d900360f2401f82b08037001438b833106b20d5c07f82b1000a446468b8001109600fc16786b7020a10745da40198c2a3c445a74015819a0012008c2cf053600ac798869c8017212c002400980260792002d119000a00040408015104a002c37080110032006c00e800901e63fbc15d80fb03de009470887fb0061006e000800500161b84040801b0046211426b8312804b1fbc326402385a2006e00280011a2e0e0a00cc005012202543eb82cb0555004600280010102002c5ed84db057e00bc3708312801300144128081002a1b0c079800900e600643d9815500f20cb488b880d0fca1e3c762801080330024039858300f20cb488b880d0fca1064008c0c903d601ea004c0090165002e0008011004a008c0028825016202041738135002a02a42e880f30032006c014802d00be01c407c800b02562e940d58bb0805b01cc15d8005065e00b2014c025015d006e00280010032008c0408011004a2094019851101e602bc0028001104a016c0398081002a006c04787f7016a1f940f5401b800a0004412805b003604ac04080150d86026c07c80c703d605f401440339fee0012016c2d102ae07bc0f04011804600140008825010203cc00c80150d861a4c016857f01221f5c7fb82cb05561ad438481e72146097c7c4831106a23cd42028011205218fa011c0050002209404080f30032005436180dd004600b42bf8b31012202543eb8823013e0b2c0b1811c805b021c00480cf00e6032c88b807880470374002882511360aec04f80750ae2008c1c884f8804700cc0b4804080330014000801901a2013200cc0010aee02044128d6480230d6c008888d0159002e005809a8027034c73e400b8b0a017a004c045008e140c03440058076002c0578005010e01f406740058076002c00280b90012012400980b680170014000803b01a2009403c832b0032002c043802d016e010c47b8015223201e40118085019d010e002802500f20cac00c800b010e0c140218022805b000474580a7009e00b401f404f8882063a016c3510021001602a804f014a00ec0168005015e033c36288270fa622fa002c079009e0294002803b0d8a00b4380879700a6029c7459119004624540738ec480a7013c88c8052809f0014004c0a91e7e033c0278019066e002403c4049859a007201ec6c509a21b4c3584013802a004c01e80970f9a1b1406786d30152040c2e881ef0d6214247f78023056a01e201ec4d1019d001605b803b000a005401686c50ad2024c41387d31056033a002c03b0d8a00b405b8569104e1f4c3b587ff000a012400c8061000200f412c865f03de38a4067837f10550126016803b0d8a02dc2b487010e560b340fd80fb0a12008c7f782dd00f1001615380a9005a00ec36280b70ad21dac3ff87010f2e000402c8019007a0124057802500f203ac002802280c302a411b807900ab009402480ae807b006405480fb007a015202cc0a9005a1a3c16681fb01f603bc031827480ab01fc11b8078809300ec0168205019d010e28180ce805b00b402180490029013e88c802280931a04054404381521a140fe8018808315747178558807b)) (q (ReplayFast.packedGroup 2 0x6a40e683bf049a015c136826b083a108c2088065000e008c0959093192e009c2ce8938800f326c0a08b5480070044004801304320014003800303320dbc007840110950046001801080270014000800900061984072800f000d003600080051096004c004860b0432001c00a8511001a1c6c00b801900a2) (ReplayFast.packedGroup 1 0x50616001418382d3000a0dd400280090006000400680150016297c7768717046a435c76387350682))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28204 : (runProg 6 (evenMask 217) (s28204,get4 s28204 0) p28204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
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
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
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
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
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
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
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
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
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
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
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
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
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
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s28204 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3818,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z913 u84 84),Z5696,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1844,(R Z7053 u74 74),Z1844,Z1844⟩,⟨(R Z2607 u122 122),Z7849,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4350,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5957 u74 74),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),Z7225,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 Z2777 62)⟩,⟨⟨(R u71 Z369 71),Z4935,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1392,Z6789,Z1392,Z1392⟩,⟨Z2198,Z7490,Z2198,Z2198⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z680,(R (R Z5304 u56 56) u120 120),Z680,Z680⟩,⟨Z1720,(R Z6884 u74 74),Z1720,Z1720⟩,⟨(R u126 Z2394 126),(R Z7690 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z974 20),(R (R Z5735 u56 56) u120 120),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1860,(R Z7082 u74 74),Z1860,Z1860⟩,Z2644⟩,⟨⟨Z290,(R Z4478 u107 107),Z290,Z290⟩,⟨(R u71 Z1172 71),(R Z6731 u74 74),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),Z7258,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨⟨(R u12 Z453 12),Z5006,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1487,Z6811,Z1487,Z1487⟩,⟨Z2250,(R Z7522 u28 28),Z2250,Z2250⟩,Z3324⟩,⟨⟨(R u7 Z723 7),(R Z5474 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1752,(R Z6900 u74 74),Z1752,Z1752⟩,⟨(R Z2475 u64 64),(R Z7734 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3939 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,(R (R Z5771 u56 56) u120 120),Z1054,Z1054⟩,⟨(R u109 Z1902 109),(R (R Z7134 u28 28) u74 74),(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z2663⟩,⟨⟨(R u71 Z320 71),Z4582,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1274 121),(R Z6747 u74 74),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2074,Z7295,Z2074,Z2074⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u12 Z551 12),(R (R Z5044 u56 56) u120 120),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1605 u127 127),Z6834,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2285,(R Z7589 u28 28),Z2285,Z2285⟩,Z3386⟩,⟨⟨(R u96 Z787 96),(R Z5523 u107 107),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1787,Z6937,Z1787,Z1787⟩,⟨Z2500,(R Z7752 u28 28),Z2500,Z2500⟩,Z3671⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4196,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z1105,Z1105⟩,⟨Z1961,Z7188,Z1961,Z1961⟩,Z2700⟩,⟨⟨(R u7 Z337 7),Z4686,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1368,Z6763,Z1368,Z1368⟩,⟨Z2136,Z7433,Z2136,Z2136⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u109 Z629 109),(R Z5264 u117 117),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u1 Z1663 1),Z6858,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2348,Z7628,Z2348,Z2348⟩,Z3456⟩,⟨⟨(R u65 Z847 65),(R (R Z5584 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,(R Z6999 u28 28),Z1822,Z1822⟩,⟨(R Z2556 u117 117),Z7801,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3825,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z926 20),(R (R Z5705 u56 56) u120 120),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1848,(R Z7059 u74 74),Z1848,Z1848⟩,(R Z2612 u122 122)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4360 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),Z6489,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z7243,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 Z2790 62)⟩,⟨⟨(R u1 Z389 1),Z4969,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1427 96),Z6794,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2209,Z7497,Z2209,Z2209⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R Z702 u94 94),(R (R Z5428 u56 56) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1735,(R Z6888 u74 74),Z1735,Z1735⟩,⟨(R u63 Z2409 63),(R Z7696 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z982 20),Z5741,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1864,(R Z7096 u74 74),Z1864,Z1864⟩,Z2648⟩,⟨⟨Z294,Z4514,Z294,Z294⟩,⟨(R u20 Z1183 20),(R Z6735 u74 74),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2048,Z7268,Z2048,Z2048⟩,(R u57 Z2940 57)⟩,⟨⟨(R u12 Z500 12),Z5014,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6816,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2254,Z7559,Z2254,Z2254⟩,Z3337⟩,⟨⟨(R u71 Z739 71),(R Z5479 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1756,(R Z6907 u28 28),Z1756,Z1756⟩,⟨Z2482,(R Z7739 u28 28),Z2482,Z2482⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4073,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1074 u117 117),(R Z5779 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1925,(R Z7150 u74 74),Z1925,Z1925⟩,Z2668⟩,⟨⟨(R u71 Z325 71),(R (R Z4608 u107 107) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),Z6751,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2080 u120 120),Z7320,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u12 Z559 12),Z5208,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u96 Z1640 96),Z6838,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7593 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3425⟩,⟨⟨(R u96 Z804 96),(R Z5547 u117 117),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1792,Z6957,Z1792,Z1792⟩,⟨Z2504,(R Z7759 u28 28),Z2504,Z2504⟩,Z3691⟩⟩,⟨⟨⟨Z141,Z4216,Z141,Z141⟩,⟨Z1112,(R (R Z5840 u56 56) u120 120),Z1112,Z1112⟩,⟨Z1968,Z7195,Z1968,Z1968⟩,(R (R Z2715 u84 84) u120 120)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1374,(R Z6769 u28 28),Z1374,Z1374⟩,⟨Z2160,(R Z7446 u28 28),Z2160,Z2160⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u109 Z644 109),(R (R Z5274 u56 56) u120 120),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1675 1),Z6865,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2365 62),(R Z7633 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3475⟩,⟨⟨(R u65 Z854 65),Z5665,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1826,Z7032,Z1826,Z1826⟩,⟨Z2582,Z7823,Z2582,Z2582⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z961,(R (R Z5714 u56 56) u120 120),Z961,Z961⟩,⟨Z1852,(R Z7070 u74 74),Z1852,Z1852⟩,Z2623⟩,⟨⟨Z268,Z4382,Z268,Z268⟩,⟨(R u7 Z1149 7),Z6717,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),(R Z7249 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u1 Z402 1),Z4977,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1455,Z6802,Z1455,Z1455⟩,⟨Z2242,Z7501,Z2242,Z2242⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z707 7),(R Z5460 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1740,(R Z6892 u74 74),Z1740,Z1740⟩,⟨(R u109 Z2429 109),Z7713,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z5750 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1868,(R Z7105 u74 74),Z1868,Z1868⟩,Z2655⟩,⟨⟨Z298,(R (R Z4543 u56 56) u120 120),Z298,Z298⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6739 u74 74),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2055 u56 56),Z7275,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R Z540 u76 76),(R Z5023 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1553,Z6820,Z1553,Z1553⟩,⟨(R u12 Z2258 12),Z7567,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3373⟩,⟨⟨(R u71 Z746 71),(R (R Z5491 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1760,Z6914,Z1760,Z1760⟩,⟨Z2488,(R Z7744 u28 28),Z2488,Z2488⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4102,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1078,(R (R Z5786 u56 56) u120 120),Z1078,Z1078⟩,⟨Z1949,(R Z7158 u74 74),Z1949,Z1949⟩,(R u20 Z2675 20)⟩,⟨⟨(R u71 Z329 71),(R Z4616 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z6755,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u57 Z2086 57),(R Z7360 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z5224,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u96 Z1651 96),(R Z6843 u28 28),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u109 Z2334 109),Z7608,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3437⟩,⟨⟨(R u1 Z817 1),(R Z5557 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,(R Z6972 u28 28),Z1814,Z1814⟩,⟨(R u57 Z2512 57),(R Z7763 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4230,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1121,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1121,Z1121⟩,⟨Z1973,(R Z7205 u28 28),Z1973,Z1973⟩,Z2725⟩,⟨⟨(R u71 Z361 71),(R (R Z4722 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1379,Z6776,Z1379,Z1379⟩,⟨Z2173,(R Z7451 u28 28),Z2173,Z2173⟩,Z3116⟩,⟨⟨Z654,(R (R (R Z5282 u56 56) u107 107) u120 120),Z654,Z654⟩,⟨(R u65 Z1695 65),Z6874,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7643 u28 28),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3503⟩,⟨⟨(R u20 Z868 20),(R Z5673 u107 107),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1830,(R Z7041 u74 74),Z1830,Z1830⟩,⟨Z2587,Z7827,Z2587,Z2587⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z968 u84 84),(R Z5723 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1856,(R Z7074 u74 74),Z1856,Z1856⟩,Z2635⟩,⟨⟨Z284,(R (R Z4411 u56 56) u120 120),Z284,Z284⟩,⟨(R u71 Z1165 71),(R Z6721 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),(R Z7253 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z2848 u56 56)⟩,⟨⟨(R u65 Z430 65),(R (R Z4999 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u61 61),Z6806,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u12 Z2246 12),Z7515,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u7 Z716 7),Z5468,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1746,(R Z6896 u74 74),Z1746,Z1746⟩,⟨Z2459,Z7727,Z2459,Z2459⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R Z5759 u107 107),Z1044,Z1044⟩,⟨(R Z1893 u45 45),(R (R Z7128 u28 28) u74 74),(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z2659⟩,⟨⟨(R u7 Z316 7),Z4570,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6743 u74 74),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2061,Z7285,Z2061,Z2061⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z545 u107 107),Z5037,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u96 Z1581 96),Z6828,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u12 Z2262 12),Z7581,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3380⟩,⟨⟨Z758,Z5497,Z758,Z758⟩,⟨Z1764,Z6923,Z1764,Z1764⟩,⟨Z2495,(R Z7748 u28 28),Z2495,Z2495⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4111 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1098,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1098,Z1098⟩,⟨Z1955,(R Z7172 u74 74),Z1955,Z1955⟩,(R u20 Z2682 20)⟩,⟨⟨(R u71 Z333 71),(R (R Z4663 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1358,Z6759,Z1358,Z1358⟩,⟨(R u121 Z2117 121),Z7409,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z621 u45 45),(R (R Z5232 u56 56) u120 120),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z6847 u28 28),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R (R u109 Z2344 109) u125 125),Z7616,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3445⟩,⟨⟨Z833,(R (R Z5574 u56 56) u120 120),Z833,Z833⟩,⟨Z1818,Z6990,Z1818,Z1818⟩,⟨(R u121 Z2541 121),(R Z7768 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4322,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1127 u94 94),(R (R Z5860 u56 56) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1977,Z7220,Z1977,Z1977⟩,(R Z2740 u61 61)⟩,⟨⟨(R u71 Z365 71),Z4927,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1388,(R Z6783 u28 28),Z1388,Z1388⟩,⟨(R (R Z2187 u74 74) u122 122),Z7472,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,(R Z3121 u122 122)⟩,⟨⟨Z666,Z5296,Z666,Z666⟩,⟨(R u65 Z1703 65),Z6879,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2388 126),(R Z7650 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3522⟩,⟨⟨(R u90 Z907 90),(R (R Z5690 u56 56) u120 120),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1835,(R Z7046 u74 74),Z1835,Z1835⟩,⟨Z2598,Z7832,Z2598,Z2598⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3821,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R (R Z5699 u56 56) u120 120),Z917,Z917⟩,⟨Z1845,(R Z7055 u74 74),Z1845,Z1845⟩,⟨(R Z2608 u122 122),Z7851,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4356 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z6029 u74 74),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),Z7237,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 Z2780 62)⟩,⟨⟨(R u71 Z370 71),(R (R Z4963 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1393,Z6790,Z1393,Z1393⟩,⟨Z2200,(R Z7491 u28 28),Z2200,Z2200⟩,(R u126 Z3201 126)⟩,⟨⟨Z693,(R (R (R Z5307 u56 56) u117 117) u120 120),Z693,Z693⟩,⟨Z1726,(R Z6885 u74 74),Z1726,Z1726⟩,⟨Z2401,(R Z7692 u28 28),Z2401,Z2401⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z976 20),Z5736,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1861,(R Z7084 u74 74),Z1861,Z1861⟩,Z2645⟩,⟨⟨Z291,Z4486,Z291,Z291⟩,⟨(R u71 Z1174 71),(R Z6732 u74 74),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,Z7265,Z2030,Z2030⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R Z465 u26 26),(R Z5008 u117 117),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6813,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u12 Z2251 12),(R Z7526 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3326⟩,⟨⟨(R u7 Z725 7),(R Z5475 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1753,Z6901,Z1753,Z1753⟩,⟨(R Z2477 u64 64),(R Z7735 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3963 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1060,Z5772,Z1060,Z1060⟩,⟨(R u109 Z1908 109),(R (R Z7135 u28 28) u74 74),(R u109 Z1908 109),(R u109 Z1908 109)⟩,Z2664⟩,⟨⟨(R u71 Z321 71),(R Z4594 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),Z6748,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2077 u120 120),(R Z7297 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u12 Z553 12),(R (R Z5048 u56 56) u120 120),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u96 Z1637 96),Z6835,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2289 u107 107),(R Z7590 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3388⟩,⟨⟨(R u96 Z794 96),(R (R Z5529 u56 56) u120 120),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1788,Z6942,Z1788,Z1788⟩,⟨Z2501,(R Z7753 u28 28),Z2501,Z2501⟩,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4210,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1106,(R (R Z5812 u107 107) u117 117),Z1106,Z1106⟩,⟨Z1962,Z7191,Z1962,Z1962⟩,Z2706⟩,⟨⟨(R u7 Z338 7),(R Z4696 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1369,Z6764,Z1369,Z1369⟩,⟨Z2151,Z7442,Z2151,Z2151⟩,Z3071⟩,⟨⟨(R u109 Z632 109),(R (R Z5265 u56 56) u120 120),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u1 Z1666 1),Z6859,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2360 62),Z7630,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3469⟩,⟨⟨(R u65 Z849 65),Z5657,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1823,(R Z7000 u28 28),Z1823,Z1823⟩,⟨Z2560,Z7808,Z2560,Z2560⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z943,Z5710,Z943,Z943⟩,⟨Z1849,(R Z7061 u74 74),Z1849,Z1849⟩,Z2613⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4362,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z6713 u74 74),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z7244,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 Z2792 62)⟩,⟨⟨(R u1 Z392 1),Z4973,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z6795,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2212,Z7498,Z2212,Z2212⟩,(R u63 Z3231 63)⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5429,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1736,(R Z6889 u74 74),Z1736,Z1736⟩,⟨(R u63 Z2411 63),Z7698,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z983 20),(R (R Z5744 u56 56) u120 120),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1865,(R (R Z7097 u28 28) u74 74),Z1865,Z1865⟩,Z2649⟩,⟨⟨Z295,(R Z4518 u107 107),Z295,Z295⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z6736 u74 74),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2052,Z7270,Z2052,Z2052⟩,(R u57 Z2945 57)⟩,⟨⟨(R u12 Z503 12),(R Z5017 u117 117),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u62 Z1509 62),Z6817,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u12 Z2255 12),Z7562,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3339⟩,⟨⟨(R u71 Z740 71),Z5488,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1757,Z6909,Z1757,Z1757⟩,⟨Z2485,(R Z7740 u28 28),Z2485,Z2485⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4074,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1075 u117 117),(R (R Z5780 u56 56) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1928,(R Z7153 u74 74),Z1928,Z1928⟩,Z2669⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u90 Z1316 90),Z6752,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2081 u120 120),(R Z7322 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u12 Z561 12),Z5211,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u96 Z1642 96),(R Z6839 u28 28),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7594 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3427⟩,⟨⟨(R Z806 u76 76),(R (R Z5548 u56 56) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1794,Z6960,Z1794,Z1794⟩,⟨Z2505,(R Z7760 u28 28),Z2505,Z2505⟩,Z3696⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z4218 u107 107),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1114,Z5841,Z1114,Z1114⟩,⟨Z1969,Z7197,Z1969,Z1969⟩,(R (R Z2717 u84 84) u120 120)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1375,Z6770,Z1375,Z1375⟩,⟨Z2161,(R Z7448 u28 28),Z2161,Z2161⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z646,Z5275,Z646,Z646⟩,⟨(R u65 Z1689 65),Z6866,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2367 62),Z7634,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3477⟩,⟨⟨(R u65 Z856 65),(R Z5668 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,(R Z7037 u74 74),Z1827,Z1827⟩,⟨Z2584,Z7824,Z2584,Z2584⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z964 u84 84),Z5715,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1853,(R Z7071 u74 74),Z1853,Z1853⟩,Z2629⟩,⟨⟨Z269,(R Z4386 u107 107),Z269,Z269⟩,⟨(R u71 Z1158 71),Z6718,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),(R Z7250 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z2821 u117 117) u120 120)⟩,⟨⟨(R u65 Z424 65),Z4992,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,Z6803,Z1461,Z1461⟩,⟨Z2243,Z7508,Z2243,Z2243⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u7 Z710 7),(R (R Z5461 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1741,(R Z6893 u74 74),Z1741,Z1741⟩,⟨(R u109 Z2431 109),Z7714,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,(R Z5754 u107 107),Z1025,Z1025⟩,⟨Z1869,(R (R Z7108 u28 28) u74 74),Z1869,Z1869⟩,Z2656⟩,⟨⟨(R u7 Z304 7),Z4546,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,(R Z6740 u74 74),Z1235,Z1235⟩,⟨(R Z2056 u56 56),Z7276,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u121 Z2955 121)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z5026 u56 56) u107 107) u120 120),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u63 Z1566 63),Z6822,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2259,(R Z7568 u28 28),Z2259,Z2259⟩,Z3375⟩,⟨⟨(R u71 Z748 71),Z5492,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1761,Z6919,Z1761,Z1761⟩,⟨Z2489,(R Z7745 u28 28),Z2489,Z2489⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4108 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1079,Z1079⟩,⟨Z1951,(R Z7163 u74 74),Z1951,Z1951⟩,(R u20 Z2676 20)⟩,⟨⟨(R u71 Z330 71),Z4654,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z6756,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u57 Z2091 57),Z7398,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5225,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u96 Z1652 96),(R Z6844 u28 28),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u109 Z2336 109),Z7613,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3439⟩,⟨⟨(R u1 Z823 1),Z5566,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1815 u107 107),Z6978,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2518 57),(R Z7764 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3713⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4240 u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1123 u94 94),(R (R Z5850 u56 56) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1974,Z7210,Z1974,Z1974⟩,Z2726⟩,⟨⟨(R u71 Z362 71),(R (R Z4723 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1381,Z6779,Z1381,Z1381⟩,⟨(R Z2183 u122 122),(R Z7452 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3117⟩,⟨⟨Z657,(R Z5283 u107 107),Z657,Z657⟩,⟨(R u65 Z1698 65),Z6875,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z7646 u28 28),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3505⟩,⟨⟨(R u20 Z877 20),(R (R Z5676 u107 107) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1831,(R Z7042 u74 74),Z1831,Z1831⟩,⟨Z2590,Z7828,Z2590,Z2590⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,Z5732,Z969,Z969⟩,⟨Z1857,(R Z7075 u74 74),Z1857,Z1857⟩,Z2640⟩,⟨⟨Z287,(R (R Z4412 u56 56) u120 120),Z287,Z287⟩,⟨(R u71 Z1167 71),Z6724,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),(R Z7254 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨⟨(R u65 Z431 65),Z5000,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u61 61),Z6807,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2247,Z7518,Z2247,Z2247⟩,Z3319⟩,⟨⟨(R u7 Z719 7),(R Z5469 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1749,(R Z6897 u74 74),Z1749,Z1749⟩,⟨Z2461,Z7728,Z2461,Z2461⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,Z5768,Z1046,Z1046⟩,⟨Z1894,(R (R Z7130 u28 28) u74 74),Z1894,Z1894⟩,Z2660⟩,⟨⟨(R u7 Z317 7),(R Z4576 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z6744 u74 74),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2067,Z7288,Z2067,Z2067⟩,(R u121 Z2962 121)⟩,⟨⟨(R u12 Z547 12),(R Z5038 u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u96 Z1582 96),(R Z6829 u28 28),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2279,Z7584,Z2279,Z2279⟩,Z3382⟩,⟨⟨(R u12 Z771 12),(R (R Z5500 u56 56) u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1765,Z6928,Z1765,Z1765⟩,⟨Z2497,(R Z7749 u28 28),Z2497,Z2497⟩,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4112 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1101,(R Z5805 u107 107),Z1101,Z1101⟩,⟨Z1956,Z7173,Z1956,Z1956⟩,(R u20 Z2686 20)⟩,⟨⟨Z334,(R (R Z4682 u56 56) u120 120),Z334,Z334⟩,⟨Z1361,Z6760,Z1361,Z1361⟩,⟨(R u121 Z2119 121),Z7412,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z625 u45 45),Z5233,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z6849,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R (R u109 Z2345 109) u125 125),Z7623,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3446⟩,⟨⟨(R u65 Z840 65),Z5575,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,(R Z6995 u28 28),Z1819,Z1819⟩,⟨(R u121 Z2542 121),Z7792,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3753⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4328,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1128 u94 94),(R (R (R Z5863 u56 56) u117 117) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1981 7),Z7222,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2741 u61 61)⟩,⟨⟨(R u71 Z366 71),Z4931,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1389,Z6785,Z1389,Z1389⟩,⟨(R (R Z2188 u74 74) u122 122),Z7479,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,(R Z3123 u122 122)⟩,⟨⟨Z667,(R Z5299 u117 117),Z667,Z667⟩,⟨(R u65 Z1704 65),Z6880,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2390 126),Z7669,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3524⟩,⟨⟨(R u90 Z908 90),Z5691,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1836,(R Z7048 u74 74),Z1836,Z1836⟩,⟨Z2599,Z7838,Z2599,Z2599⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z921 20),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1846,(R Z7056 u74 74),Z1846,Z1846⟩,⟨(R Z2610 u122 122),Z7852,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4358 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z6193 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),(R Z7238 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 Z2781 62)⟩,⟨⟨Z386,Z4964,Z386,Z386⟩,⟨(R u96 (R u90 Z1421 90) 96),Z6791,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2204,Z7494,Z2204,Z2204⟩,(R u126 Z3202 126)⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z5308 u117 117),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1729,(R Z6886 u74 74),Z1729,Z1729⟩,⟨(R u63 Z2407 63),(R Z7693 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z977 20),(R Z5739 u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1862,(R Z7088 u74 74),Z1862,Z1862⟩,Z2646⟩,⟨⟨Z292,Z4494,Z292,Z292⟩,⟨(R u71 Z1175 71),(R Z6733 u74 74),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2035,Z7266,Z2035,Z2035⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨Z493,(R (R Z5009 u56 56) u120 120),Z493,Z493⟩,⟨(R (R Z1496 u94 94) u125 125),Z6814,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u12 Z2252 12),(R Z7528 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3328⟩,⟨⟨(R u71 Z733 71),(R Z5476 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1754,Z6902,Z1754,Z1754⟩,⟨(R Z2480 u64 64),(R Z7736 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4056,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1070,(R (R Z5776 u56 56) u120 120),Z1070,Z1070⟩,⟨(R Z1920 u117 117),(R Z7145 u74 74),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z2665⟩,⟨⟨(R u71 Z322 71),(R Z4598 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),Z6749,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2078,Z7298,Z2078,Z2078⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u12 Z555 12),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u96 Z1638 96),Z6836,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7591 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3390⟩,⟨⟨(R u96 Z798 96),(R (R Z5539 u56 56) u120 120),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1790,Z6944,Z1790,Z1790⟩,⟨Z2502,(R Z7757 u28 28),Z2502,Z2502⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4212,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1108,Z1108⟩,⟨Z1963,(R Z7192 u28 28),Z1963,Z1963⟩,(R Z2713 u120 120)⟩,⟨⟨(R u7 Z339 7),(R (R Z4698 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1372,Z6766,Z1372,Z1372⟩,⟨Z2157,(R Z7444 u28 28),Z2157,Z2157⟩,(R Z3092 u64 64)⟩,⟨⟨(R u109 Z635 109),Z5266,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u1 Z1672 1),Z6861,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2362 62),Z7631,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3470⟩,⟨⟨(R u65 Z851 65),(R (R Z5660 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1824,Z7017,Z1824,Z1824⟩,⟨Z2576,Z7810,Z2576,Z2576⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z956,Z5712,Z956,Z956⟩,⟨Z1850,(R Z7063 u74 74),Z1850,Z1850⟩,Z2619⟩,⟨⟨Z247,Z4374,Z247,Z247⟩,⟨(R u7 Z1146 7),Z6714,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z7246,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u1 Z398 1),(R Z4975 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R Z6796 u28 28),Z1447,Z1447⟩,⟨Z2213,Z7499,Z2213,Z2213⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z5451 u56 56) u120 120),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1738,(R Z6890 u74 74),Z1738,Z1738⟩,⟨(R u63 Z2418 63),Z7705,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z986 20),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1866,(R Z7100 u74 74),Z1866,Z1866⟩,Z2651⟩,⟨⟨Z296,Z4526,Z296,Z296⟩,⟨(R u96 Z1210 96),(R Z6737 u74 74),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2053 u56 56),Z7273,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z2946 57)⟩,⟨⟨Z519,(R (R Z5018 u56 56) u120 120),Z519,Z519⟩,⟨(R u62 Z1510 62),Z6818,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2256,Z7564,Z2256,Z2256⟩,Z3341⟩,⟨⟨(R u71 Z742 71),Z5489,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,Z6911,Z1758,Z1758⟩,⟨Z2486,(R Z7741 u28 28),Z2486,Z2486⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4078,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1076,Z1076⟩,⟨Z1931,(R Z7154 u74 74),Z1931,Z1931⟩,(R u20 Z2670 20)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z6753,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2082 u120 120),Z7332,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u12 Z564 12),(R (R Z5219 u56 56) u120 120),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u96 Z1649 96),(R Z6840 u28 28),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2294 u76 76),(R Z7595 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3428⟩,⟨⟨Z811,Z5549,Z811,Z811⟩,⟨Z1797,(R Z6961 u28 28),Z1797,Z1797⟩,⟨Z2506,(R Z7761 u28 28),Z2506,Z2506⟩,Z3707⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4226,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1115,(R Z5843 u117 117),Z1115,Z1115⟩,⟨Z1971,Z7198,Z1971,Z1971⟩,(R (R Z2718 u84 84) u120 120)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1376,Z6772,Z1376,Z1376⟩,⟨Z2162,(R Z7449 u28 28),Z2162,Z2162⟩,Z3105⟩,⟨⟨Z652,(R Z5279 u107 107),Z652,Z652⟩,⟨(R u65 Z1692 65),Z6867,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2368 62),Z7639,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3500⟩,⟨⟨Z859,(R (R Z5669 u56 56) u120 120),Z859,Z859⟩,⟨Z1828,(R Z7038 u74 74),Z1828,Z1828⟩,⟨Z2585,Z7825,Z2585,Z2585⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R (R Z5721 u107 107) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1854,(R (R Z7072 u28 28) u74 74),Z1854,Z1854⟩,Z2632⟩,⟨⟨Z270,Z4398,Z270,Z270⟩,⟨(R u71 Z1161 71),Z6719,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),(R Z7251 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2825⟩,⟨⟨(R u65 Z427 65),(R Z4993 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1464,Z6804,Z1464,Z1464⟩,⟨Z2244,Z7510,Z2244,Z2244⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z713 7),Z5462,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1743,(R Z6894 u74 74),Z1743,Z1743⟩,⟨(R (R Z2452 u107 107) u127 127),Z7716,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3594⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨Z1030,(R (R Z5757 u107 107) u117 117),Z1030,Z1030⟩,⟨Z1870,(R Z7123 u74 74),Z1870,Z1870⟩,Z2657⟩,⟨⟨(R u7 Z309 7),Z4548,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1248 57),(R Z6741 u74 74),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2057,Z7278,Z2057,Z2057⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5027 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1574 u32 32),Z6825,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u12 Z2260 12),Z7569,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3376⟩,⟨⟨(R u71 Z749 71),(R Z5495 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1762,Z6920,Z1762,Z1762⟩,⟨Z2491,(R Z7746 u28 28),Z2491,Z2491⟩,Z3661⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4109 u56 56) u120 120),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1082,(R Z5800 u107 107),Z1082,Z1082⟩,⟨Z1953,(R Z7165 u74 74),Z1953,Z1953⟩,Z2680⟩,⟨⟨(R u71 Z331 71),(R Z4660 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,Z6757,Z1341,Z1341⟩,⟨(R u57 Z2093 57),Z7400,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z599,Z5229,Z599,Z599⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z6845 u28 28),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u109 Z2339 109),Z7614,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3441⟩,⟨⟨(R u1 Z825 1),(R (R Z5569 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1816 u107 107),Z6980,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2525 57),(R Z7766 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3715⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4243 u56 56) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1124 u94 94),(R (R Z5854 u56 56) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1975,Z7211,Z1975,Z1975⟩,Z2729⟩,⟨⟨(R u71 Z363 71),(R (R Z4724 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1384,Z6780,Z1384,Z1384⟩,⟨(R (R Z2185 u74 74) u122 122),Z7466,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,(R Z3119 u122 122)⟩,⟨⟨Z663,Z5292,Z663,Z663⟩,⟨(R u65 Z1700 65),Z6876,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7647 u28 28),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3519⟩,⟨⟨(R u90 Z895 90),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1833,(R (R Z7043 u28 28) u74 74),Z1833,Z1833⟩,⟨Z2593,Z7830,Z2593,Z2593⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z971 20),Z5733,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1858,(R Z7078 u74 74),Z1858,Z1858⟩,Z2642⟩,⟨⟨Z288,Z4414,Z288,Z288⟩,⟨(R u71 Z1169 71),Z6727,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),(R Z7255 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨⟨(R Z436 u74 74),Z5002,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1473 u61 61),(R Z6808 u28 28),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2248,Z7520,Z2248,Z2248⟩,Z3320⟩,⟨⟨(R u7 Z720 7),(R (R Z5470 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1750,(R Z6898 u74 74),Z1750,Z1750⟩,⟨Z2463,Z7732,Z2463,Z2463⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,Z5769,Z1049,Z1049⟩,⟨(R Z1897 u45 45),(R (R Z7132 u28 28) u74 74),(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z2661⟩,⟨⟨(R u71 Z318 71),(R (R Z4578 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z6745 u74 74),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2069,Z7290,Z2069,Z2069⟩,(R u121 Z2963 121)⟩,⟨⟨(R u12 Z548 12),(R (R Z5039 u56 56) u120 120),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u96 Z1584 96),Z6832,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2280,Z7586,Z2280,Z2280⟩,Z3384⟩,⟨⟨(R u12 Z776 12),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1773,Z6934,Z1773,Z1773⟩,⟨Z2498,(R Z7750 u28 28),Z2498,Z2498⟩,Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4114,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1102,(R (R Z5807 u107 107) u117 117),Z1102,Z1102⟩,⟨Z1957,Z7176,Z1957,Z1957⟩,Z2694⟩,⟨⟨(R u7 Z335 7),(R (R Z4683 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),Z6761,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7413 u28 28),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u121 Z3048 121)⟩,⟨⟨Z626,(R (R Z5255 u56 56) u120 120),Z626,Z626⟩,⟨(R u96 (R Z1658 u94 94) 96),Z6852,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7625,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3447⟩,⟨⟨(R u65 Z843 65),(R (R Z5578 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,(R Z6996 u28 28),Z1820,Z1820⟩,⟨(R u121 Z2547 121),Z7798,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4330,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R (R Z5866 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z7223,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2744 u61 61)⟩,⟨⟨(R u71 Z367 71),(R Z4933 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1390,Z6786,Z1390,Z1390⟩,⟨Z2194,Z7484,Z2194,Z2194⟩,(R u62 Z3191 62)⟩,⟨⟨Z669,(R (R Z5300 u56 56) u120 120),Z669,Z669⟩,⟨Z1706,Z6881,Z1706,Z1706⟩,⟨(R u126 Z2391 126),Z7683,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3528⟩,⟨⟨Z909,Z5693,Z909,Z909⟩,⟨Z1837,(R Z7049 u74 74),Z1837,Z1837⟩,⟨Z2602,Z7844,Z2602,Z2602⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3824,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z922 20),(R Z5703 u117 117),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1847,(R (R Z7058 u28 28) u74 74),Z1847,Z1847⟩,(R Z2611 u122 122)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4359 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),Z6245,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z7241,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 Z2789 62)⟩,⟨⟨Z387,Z4967,Z387,Z387⟩,⟨(R u90 Z1424 90),Z6793,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2207,Z7496,Z2207,Z2207⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z5310 u56 56) u120 120),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1734,(R Z6887 u74 74),Z1734,Z1734⟩,⟨Z2408,(R Z7695 u28 28),Z2408,Z2408⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z980 20),(R (R Z5740 u56 56) u120 120),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1863,(R Z7095 u74 74),Z1863,Z1863⟩,Z2647⟩,⟨⟨Z293,(R (R Z4502 u56 56) u120 120),Z293,Z293⟩,⟨Z1182,(R Z6734 u74 74),Z1182,Z1182⟩,⟨Z2041,Z7267,Z2041,Z2041⟩,(R u57 Z2939 57)⟩,⟨⟨(R u12 Z499 12),Z5010,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6815,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2253,(R Z7529 u28 28),Z2253,Z2253⟩,Z3333⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5478 u56 56) u107 107) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1755,Z6905,Z1755,Z1755⟩,⟨Z2481,(R Z7738 u28 28),Z2481,Z2481⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4062,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1072 u117 117),Z5777,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1924,(R Z7148 u74 74),Z1924,Z1924⟩,Z2666⟩,⟨⟨(R u71 Z324 71),(R Z4602 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),Z6750,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2079 u120 120),Z7303,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3018⟩,⟨⟨(R u12 Z557 12),(R (R Z5054 u56 56) u120 120),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u96 Z1639 96),Z6837,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7592 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3415⟩,⟨⟨(R u96 Z800 96),Z5545,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1791,Z6955,Z1791,Z1791⟩,⟨Z2503,(R Z7758 u28 28),Z2503,Z2503⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4214,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1109,(R Z5839 u117 117),Z1109,Z1109⟩,⟨Z1966,Z7194,Z1966,Z1966⟩,(R (R Z2714 u84 84) u120 120)⟩,⟨⟨(R u7 Z340 7),(R (R Z4699 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1373,Z6767,Z1373,Z1373⟩,⟨Z2159,(R Z7445 u28 28),Z2159,Z2159⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u109 Z641 109),(R Z5273 u117 117),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u1 Z1674 1),Z6864,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2364 62),Z7632,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3471⟩,⟨⟨(R u65 Z853 65),(R Z5663 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,Z7018,Z1825,Z1825⟩,⟨Z2581,Z7813,Z2581,Z2581⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,(R Z5713 u117 117),Z958,Z958⟩,⟨Z1851,(R Z7064 u74 74),Z1851,Z1851⟩,Z2620⟩,⟨⟨Z267,Z4378,Z267,Z267⟩,⟨(R u7 Z1148 7),Z6716,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),(R Z7248 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u1 Z401 1),(R (R Z4976 u56 56) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1449,Z6801,Z1449,Z1449⟩,⟨Z2214,Z7500,Z2214,Z2214⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z705,Z5452,Z705,Z705⟩,⟨Z1739,(R (R Z6891 u28 28) u74 74),Z1739,Z1739⟩,⟨(R Z2423 u45 45),Z7708,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z989 20),(R Z5748 u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1867,(R Z7102 u74 74),Z1867,Z1867⟩,Z2652⟩,⟨⟨Z297,(R (R Z4542 u56 56) u120 120),Z297,Z297⟩,⟨(R u96 Z1222 96),(R (R Z6738 u28 28) u74 74),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2054 u56 56),Z7274,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u57 Z2947 57)⟩,⟨⟨Z531,Z5019,Z531,Z531⟩,⟨(R u62 Z1520 62),(R Z6819 u28 28),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u12 Z2257 12),Z7566,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3372⟩,⟨⟨(R u71 Z745 71),(R Z5490 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1759,Z6912,Z1759,Z1759⟩,⟨Z2487,(R Z7743 u28 28),Z2487,Z2487⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4086 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R Z5784 u117 117),Z1077,Z1077⟩,⟨Z1937,(R Z7156 u74 74),Z1937,Z1937⟩,Z2674⟩,⟨⟨(R u71 Z328 71),(R Z4614 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z6754 u28 28),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2083,(R Z7357 u28 28),Z2083,Z2083⟩,(R u57 Z3022 57)⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5220,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u96 Z1650 96),(R Z6841 u28 28),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u109 Z2332 109),(R Z7596 u28 28),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3430⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u107 107),Z6969,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2509 57),(R Z7762 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4228,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1118,(R (R Z5844 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1972,Z7200,Z1972,Z1972⟩,Z2723⟩,⟨⟨(R u7 Z344 7),(R Z4716 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1378,Z6774,Z1378,Z1378⟩,⟨Z2164,(R Z7450 u28 28),Z2164,Z2164⟩,Z3107⟩,⟨⟨Z653,(R Z5280 u107 107),Z653,Z653⟩,⟨(R u65 Z1694 65),Z6872,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7641,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3501⟩,⟨⟨Z864,Z5670,Z864,Z864⟩,⟨Z1829,(R Z7040 u74 74),Z1829,Z1829⟩,⟨Z2586,Z7826,Z2586,Z2586⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5722 u56 56) u107 107) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1855,(R Z7073 u74 74),Z1855,Z1855⟩,Z2633⟩,⟨⟨Z271,(R (R Z4409 u56 56) u120 120),Z271,Z271⟩,⟨(R u71 Z1163 71),Z6720,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),(R Z7252 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 Z2836 63)⟩,⟨⟨(R u65 Z428 65),Z4995,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1469 u61 61),Z6805,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2245,(R Z7512 u28 28),Z2245,Z2245⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u7 Z714 7),Z5467,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1744,(R Z6895 u74 74),Z1744,Z1744⟩,⟨Z2454,Z7723,Z2454,Z2454⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1032,Z1032⟩,⟨Z1871,(R Z7126 u74 74),Z1871,Z1871⟩,Z2658⟩,⟨⟨(R u7 Z312 7),(R Z4554 u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u57 Z1250 57),(R Z6742 u74 74),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2058,Z7283,Z2058,Z2058⟩,(R u121 Z2957 121)⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5036,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u96 Z1580 96),Z6827,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u12 Z2261 12),(R Z7578 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3378⟩,⟨⟨(R u71 Z751 71),(R (R Z5496 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1763,(R Z6922 u28 28),Z1763,Z1763⟩,⟨Z2493,(R Z7747 u28 28),Z2493,Z2493⟩,Z3663⟩⟩,⟨⟨⟨Z88,(R (R Z4110 u56 56) u120 120),Z88,Z88⟩,⟨Z1088,(R (R Z5803 u107 107) u117 117),Z1088,Z1088⟩,⟨Z1954,(R Z7168 u74 74),Z1954,Z1954⟩,(R u20 Z2681 20)⟩,⟨⟨(R u71 Z332 71),(R (R Z4662 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1355,Z6758,Z1355,Z1355⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z7401 u28 28),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u57 Z3033 57)⟩,⟨⟨Z620,(R Z5231 u117 117),Z620,Z620⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z6846 u28 28),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R (R u109 Z2342 109) u125 125),Z7615,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3443⟩,⟨⟨(R u1 Z827 1),Z5570,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1817 u107 107),Z6988,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2535 121),(R Z7767 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4244 u56 56) u120 120),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1976,(R Z7217 u28 28),Z1976,Z1976⟩,Z2735⟩,⟨⟨(R u71 Z364 71),Z4925,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1387,Z6782,Z1387,Z1387⟩,⟨(R (R Z2186 u74 74) u122 122),Z7470,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,(R Z3120 u122 122)⟩,⟨⟨Z664,(R (R Z5295 u56 56) u120 120),Z664,Z664⟩,⟨(R u65 Z1701 65),Z6878,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2386 126),(R Z7649 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3521⟩,⟨⟨(R u90 Z899 90),(R Z5678 u107 107),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1834,(R Z7044 u74 74),Z1834,Z1834⟩,⟨Z2596,Z7831,Z2596,Z2596⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z973 20),(R Z5734 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1859,(R Z7080 u74 74),Z1859,Z1859⟩,Z2643⟩,⟨⟨Z289,Z4474,Z289,Z289⟩,⟨(R u71 Z1171 71),Z6729,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),(R Z7256 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z2874 u117 117) u120 120)⟩,⟨⟨(R u12 Z444 12),Z5005,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1485,Z6810,Z1485,Z1485⟩,⟨(R u12 Z2249 12),Z7521,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3321⟩,⟨⟨(R u7 Z722 7),Z5471,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1751,(R Z6899 u74 74),Z1751,Z1751⟩,⟨Z2472,(R Z7733 u28 28),Z2472,Z2472⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1051,(R Z5770 u117 117),Z1051,Z1051⟩,⟨(R u109 Z1899 109),(R (R Z7133 u28 28) u74 74),(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2662⟩,⟨⟨(R u71 Z319 71),(R (R Z4580 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z6746 u74 74),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2071,Z7294,Z2071,Z2071⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u12 Z550 12),Z5040,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u96 Z1585 96),Z6833,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2282,(R Z7588 u28 28),Z2282,Z2282⟩,Z3385⟩,⟨⟨(R Z782 u32 32),(R (R Z5506 u56 56) u120 120),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1779,(R Z6936 u28 28),Z1779,Z1779⟩,⟨Z2499,(R Z7751 u28 28),Z2499,Z2499⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4195,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1103,Z1103⟩,⟨Z1960,(R Z7178 u28 28),Z1960,Z1960⟩,Z2695⟩,⟨⟨(R u7 Z336 7),(R (R Z4684 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1364 u28 28),Z6762,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7421,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u121 Z3059 121)⟩,⟨⟨Z628,Z5262,Z628,Z628⟩,⟨Z1659,Z6856,Z1659,Z1659⟩,⟨(R (R u109 Z2347 109) u125 125),Z7627,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3449⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1821,(R Z6998 u28 28),Z1821,Z1821⟩,⟨(R u121 Z2548 121),Z7799,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4334 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z7224,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2772⟩,⟨⟨(R u71 Z368 71),(R (R Z4934 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1391,Z6788,Z1391,Z1391⟩,⟨Z2196,Z7489,Z2196,Z2196⟩,(R u62 Z3193 62)⟩,⟨⟨Z675,Z5301,Z675,Z675⟩,⟨Z1712,Z6883,Z1712,Z1712⟩,⟨(R u126 Z2393 126),(R Z7688 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3531⟩,⟨⟨(R u90 Z910 90),(R (R Z5695 u56 56) u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1838,(R Z7051 u74 74),Z1838,Z1838⟩,⟨Z2605,Z7848,Z2605,Z2605⟩,Z3806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28204 ok28204)
