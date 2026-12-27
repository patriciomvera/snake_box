import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s29723 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 819740903148535836) (lf 286725) (lf 286725)) (node (lf 58827831861283) (lf 109963377180726) (lf 58827831861283) (lf 58827831861283)) (node (lf 1679437) (lf 972874282441244680) (lf 1679437) (lf 1679437)) (node (lf 7047274597) (lf 7305703377987562766374) (lf 7047274597) (lf 7047274597))) (node (node (lf 112711552835717) (lf 918844280247222283) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879694480) (lf 15033172032) (lf 11879694480) (lf 11879694480)) (node (lf 1008921229322190992) (lf 7969714092754625363980) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958549) (lf 8781505959779352690736) (lf 958549) (lf 958549))) (node (node (lf 84023517546408279781031942) (lf 94568469331996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362592315) (lf 8486511196778003169364) (lf 4362592315) (lf 4362592315)) (node (lf 136354006204616) (lf 7305703369191469744150) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293453) (lf 8560226106682844512324) (lf 3293453) (lf 3293453))) (node (node (lf 6509830173) (lf 6863008545114027376684) (lf 6509830173) (lf 6509830173)) (node (lf 7822338331541218279556) (lf 936831191234035720) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9445746397716005126304) (lf 891813892027105312) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244369))) (node (node (node (lf 1335443) (lf 954857688331354156) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 954865381221597242) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301381) (lf 972881979022753800) (lf 121510062301381) (lf 121510062301381)) (node (lf 136355080093896) (lf 8191210143922015158310) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433735) (lf 1026932874287022156) (lf 1433735) (lf 1433735)) (node (lf 1515685) (lf 8412670170690432434248) (lf 1515685) (lf 1515685)) (node (lf 12544308438262711230546) (lf 8191120057635816423436) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 13872496543863466164312) (lf 999903583229689918) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10404098780955983101962) (lf 102265050841116) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1441187619047702576) (lf 126450951569494) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820749) (lf 7969876227838769135638) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 8781695123058330501190) (lf 3440925) (lf 3440925))) (node (node (lf 11208532131) (lf 1035922479140831276) (lf 11208532131) (lf 11208532131)) (node (lf 1035937878814244998) (lf 765699900402040840) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731139018789) (lf 8560181050895361425440) (lf 57731139018789) (lf 57731139018789)) (lf 3440993))) (node (node (node (lf 13221798021) (lf 100064618528822) (lf 13221798021) (lf 13221798021)) (node (lf 1062944631225090188) (lf 8412724206189379584058) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449747535) (lf 972888576092618760) (lf 7449747535) (lf 7449747535)) (node (lf 15906676909) (lf 8560262118987189125158) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436219409) (lf 704523) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841255) (lf 126457259802696) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106488855) (lf 8560145011103226118156) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410315055288) (lf 1071967774337515594) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85837127663781805736280076) (lf 8412616103305648078876) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235342531) (lf 136354877866086) (lf 15235342531) (lf 15235342531)) (node (lf 6510338079) (lf 7231889373497756303386) (lf 6510338079) (lf 6510338079)) (lf 3424567)) (node (node (lf 11611185285) (lf 1008900880974135340) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 891802890870751240) (lf 44535120437257) (lf 44535120437257)) (node (lf 1062977070778040484) (lf 8560054952304818077732) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3285391))) (node (node (node (lf 1155211) (lf 12483387450) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 112157300195392) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 6272568601973985820684) (lf 16040845519) (lf 16040845519)) (node (lf 958515) (lf 7969876238833885413418) (lf 958515) (lf 958515))) (node (node (lf 10403111059) (lf 868363) (lf 10403111059) (lf 10403111059)) (node (lf 11584834534455803985946) (lf 123158993305676) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 5973401673) (lf 8191075027137100775446) (lf 5973401673) (lf 5973401673)) (node (lf 210014640521278) (lf 8560181067388035842110) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 6375596059) (lf 1026906483659030556) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342723) (lf 882782497342062600) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025179345) (lf 6494001599448057430048) (lf 123710025179345) (lf 123710025179345)) (lf 3547567)) (node (node (lf 1035927981531652230) (lf 837769592020877366) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107668906181) (lf 1044926379994693640) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407277777063) (lf 7305793448880598712356) (lf 131407277777063) (lf 131407277777063)) (lf 3375485)))) (node (node (node (node (lf 1106053) (lf 85770967367708) (lf 1106053) (lf 1106053)) (node (lf 102815948431523) (lf 8486457137089800208438) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 104465953177608) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500738633) (lf 8781442903887011250214) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7527046280383705464964) (lf 1008916276754251848) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959840787) (lf 15435874368) (lf 3959840787) (lf 3959840787)) (node (lf 5839167571) (lf 7969732107153134878732) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 8560172052492199690288) (lf 8121147479) (lf 8121147479))) (node (node (lf 100066162565254) (lf 7527091322972686172188) (lf 100066162565254) (lf 100066162565254)) (node (lf 4228341815) (lf 125358553464916) (lf 4228341815) (lf 4228341815)) (node (lf 14967005339) (lf 855785094336987158) (lf 14967005339) (lf 14967005339)) (node (lf 3244303) (lf 8781695121958818873412) (lf 3244303) (lf 3244303))) (node (node (lf 87046201075363972919820304) (lf 7527109346167288709164) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412670172896167501956) (lf 720660604922314760) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6913040483) (lf 1044936279357980704) (lf 6913040483) (lf 6913040483)) (lf 3391829))) (node (node (node (lf 1089541) (lf 1008900880973791243) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 1035930175722225722) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 909834881834975240) (lf 130306155323533) (lf 130306155323533)) (node (lf 13355938164705535475786) (lf 7674728331454972461094) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1695919) (lf 116557292945492) (lf 1695919) (lf 1695919)) (node (lf 11437260579116744491030) (lf 9150539933640156676168) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 121510599237843) (lf 7305703363693911605260) (lf 121510599237843) (lf 121510599237843)) (node (lf 141303956300009) (lf 936856486981271620) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 102814874558611) (lf 954848888547180572) (lf 102814874558611) (lf 102814874558611)) (node (lf 1597507) (lf 16643981398) (lf 1597507) (lf 1597507)) (node (lf 1843421) (lf 8191246163922941165590) (lf 1843421) (lf 1843421)) (node (lf 3178785) (lf 8781695128555888640080) (lf 3178785) (lf 3178785))) (node (node (lf 11476983971) (lf 7822320301741961707564) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 882793492458504200) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678058756990325784612) (lf 8560262115688654241824) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3375461))) (node (node (node (lf 319495) (lf 12214919222) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 125356808634426) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 999913472794427400) (lf 6375989319) (lf 6375989319)) (node (lf 7449960551) (lf 8781695105466144456742) (lf 7449960551) (lf 7449960551))) (node (node (lf 11879587985) (lf 123154631311456) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925158) (lf 954875276960628812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 7969885229540465754124) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958557) (lf 1071971072872398928) (lf 958557) (lf 958557))) (node (node (lf 10537361549) (lf 9150485866255372320796) (lf 10537361549) (lf 10537361549)) (node (lf 1613893) (lf 855780694075883568) (lf 1613893) (lf 1613893)) (node (lf 123160269275294) (lf 7969759136447480545306) (lf 123160269275294) (lf 123160269275294)) (lf 3391803)) (node (node (lf 1026915284114751620) (lf 8412724198492798189612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333810761) (lf 1044925280483049480) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892455) (lf 7305703376888051138596) (lf 1892455) (lf 1892455)) (lf 3391859))) (node (node (node (lf 1155085) (lf 116557292929088) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 1026937269984591936) (lf 12819226791) (lf 12819226791)) (node (lf 12396576851988690042896) (lf 7969669056758351577100) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811091) (lf 855785096081817648) (lf 811091) (lf 811091))) (node (node (lf 1286291) (lf 16643981323) (lf 1286291) (lf 1286291)) (node (lf 104466155454634) (lf 9150611993433217990732) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526426865737) (lf 6493992586751244533782) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195139) (lf 8191327250706466537534) (lf 3195139) (lf 3195139))) (node (node (lf 10805829787) (lf 8412724189696705167388) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311491) (lf 972854491231649800) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025113761) (lf 8191102054232423186464) (lf 123710025113761) (lf 123710025113761)) (lf 3211591)) (node (node (lf 7046750245) (lf 102266795671606) (lf 7046750245) (lf 7046750245)) (node (lf 1044949476249747652) (lf 855777391849848840) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 127008828350631) (lf 7969885242734605287460) (lf 127008828350631) (lf 127008828350631)) (lf 3473789)))) (node (node (node (node (lf 1597573) (lf 819749693805658123) (lf 1597573) (lf 1597573)) (node (lf 837765199746654346) (lf 12214517814) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 100344827939109294114897932) (lf 114361557975048) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835916005) (lf 909828290939273254) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187975) (lf 13422362631) (lf 1187975) (lf 1187975)) (node (lf 1466515) (lf 7822338331533634011208) (lf 1466515) (lf 1466515)) (node (lf 14295916739) (lf 7305658327697637818380) (lf 14295916739) (lf 14295916739)) (node (lf 974903) (lf 7969930285327948841008) (lf 974903) (lf 974903))) (node (node (lf 5972877321) (lf 837755296893321244) (lf 5972877321) (lf 5972877321)) (node (lf 860289795624386718) (lf 14227947604) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122060556353690) (lf 999900282413105174) (lf 122060556353690) (lf 122060556353690)) (node (lf 3211543) (lf 7969930297422576746566) (lf 3211543) (lf 3211543))) (node (node (lf 1008894837821505680) (lf 102266124582956) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98531217785703672605851654) (lf 792718200033984520) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913024035) (lf 7305793446681575456800) (lf 6913024035) (lf 6913024035)) (lf 3359063))) (node (node (node (lf 2483134469) (lf 11543830572) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 109963645616186) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707800064226900869260) (lf 1044942872669356040) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 7969885243834116915238) (lf 1941613) (lf 1941613))) (node (node (lf 2214731789) (lf 14228185172) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503480342) (lf 13422477384) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14295916741) (lf 882806691430170636) (lf 14295916741) (lf 14295916741)) (node (lf 136905775456441) (lf 1071964475802632260) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627475) (lf 1035913683047809052) (lf 12550627475) (lf 12550627475)) (node (lf 5033746499) (lf 15033253984) (lf 5033746499) (lf 5033746499)) (node (lf 15101305045) (lf 8191327228716233981974) (lf 15101305045) (lf 15101305045)) (lf 3195179)) (node (node (lf 15235113123) (lf 112161729380396) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852103) (lf 999887084514967560) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108474425541) (lf 828753601907441700) (lf 128108474425541) (lf 128108474425541)) (lf 3506533))) (node (node (node (lf 1630343) (lf 102263910039610) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 918844280247222336) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 1044953867785797640) (lf 14027448519) (lf 14027448519)) (node (lf 13503516619794991923246) (lf 8560081977201117233194) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1812127763) (lf 15301927012) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 1008918473160179788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 8781650055176219508748) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711431637323710524) (lf 1044957171689521246) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14832345229) (lf 9150503880653881835548) (lf 14832345229) (lf 14832345229)) (node (lf 55530505183301) (lf 675616911396012040) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332689952801) (lf 7674701303260138422298) (lf 53332689952801) (lf 53332689952801)) (lf 3309887)) (node (node (lf 88859811120685952352403462) (lf 9150611975841031946284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614661) (lf 101166210138120) (lf 114912455614661) (lf 114912455614661)) (node (lf 61029808365607) (lf 855785095276511268) (lf 61029808365607) (lf 61029808365607)) (lf 3408249))) (node (node (node (lf 81000833945388945089052676) (lf 126453166161984) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719405) (lf 123151745466432) (lf 3288719405) (lf 3288719405)) (node (lf 123709085573321) (lf 6272586616372495335436) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023635) (lf 972878686393663536) (lf 2023635) (lf 2023635))) (node (node (lf 1745053) (lf 7379472334386467536924) (lf 1745053) (lf 1745053)) (node (lf 4362575931) (lf 1117004865827848268) (lf 4362575931) (lf 4362575931)) (node (lf 8120967257) (lf 828753600967917590) (lf 8120967257) (lf 8120967257)) (node (lf 3449251) (lf 7674737355146901635140) (lf 3449251) (lf 3449251))) (node (node (lf 10671579287) (lf 9150593952646429409308) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342661) (lf 720658405899026440) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709890896033) (lf 7305703374689027883040) (lf 123709890896033) (lf 123709890896033)) (lf 3195211)) (node (node (lf 3288637449) (lf 954863182198341686) (lf 3288637449) (lf 3288637449)) (node (lf 1663051) (lf 999892582073188360) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 8781695104366632828964) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 900814488306286603) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 12214681654) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 130854232637448) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117020816129425608) (lf 1044936279760633894) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1302667) (lf 1117002667811340360) (lf 1302667) (lf 1302667)) (node (lf 12550824099) (lf 112163608428616) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 7010528436916257636364) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 882809992917844030) (lf 16712130743) (lf 16712130743))) (node (node (lf 1261056276323024904) (lf 8264979100320919928860) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 105015575691422) (lf 15033172054) (lf 105015575691422) (lf 105015575691422)) (node (lf 1810525) (lf 7969849206241004863510) (lf 1810525) (lf 1810525)) (node (lf 3195163) (lf 8191327255104513048646) (lf 3195163) (lf 3195163))) (node (node (lf 1335331) (lf 954857684640202796) (lf 1335331) (lf 1335331)) (node (lf 127007083520195) (lf 972862187813158920) (lf 127007083520195) (lf 127007083520195)) (node (lf 15504007363) (lf 8560172043696106668064) (lf 15504007363) (lf 15504007363)) (lf 3277151))) (node (node (node (lf 11074117765) (lf 837769595577647158) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 954865382698156090) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 999907975236206600) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 7969930279830390702118) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473609) (lf 126452897726550) (lf 3288473609) (lf 3288473609)) (node (lf 135802505339063) (lf 9150593976835685220424) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832804037) (lf 1071957875780075532) (lf 14832804037) (lf 14832804037)) (node (lf 141303956054201) (lf 999907981276201030) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 51129505521691) (lf 7527172387765978988572) (lf 51129505521691) (lf 51129505521691)) (node (lf 14161584323) (lf 15301689444) (lf 14161584323) (lf 14161584323)) (node (lf 14832803997) (lf 7010483408616565243930) (lf 14832803997) (lf 14832803997)) (lf 3457325)) (node (node (lf 6778363941) (lf 8412670155297269645356) (lf 6778363941) (lf 6778363941)) (node (lf 48933166964745) (lf 792723697592205320) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307766132901) (lf 8560036937906308562980) (lf 130307766132901) (lf 130307766132901)) (lf 3359083))) (node (node (node (lf 106507) (lf 1035930178205564986) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 109958276907072) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 1071984262045827080) (lf 14966972619) (lf 14966972619)) (node (lf 16040706222) (lf 7305766430581369323562) (lf 16040706222) (lf 16040706222))) (node (node (lf 1237139) (lf 15436144742) (lf 1237139) (lf 1237139)) (node (lf 34638576115739) (lf 1117004865827684428) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287348809) (lf 6125039690877872898070) (lf 53332287348809) (lf 53332287348809)) (node (lf 17181802716) (lf 7969876249829001691198) (lf 17181802716) (lf 17181802716))) (node (node (lf 4228128799) (lf 954848890023739420) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021381) (lf 765688905285599240) (lf 55531042021381) (lf 55531042021381)) (node (lf 12986944728738600452128) (lf 6493992592248802672672) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3440961)) (node (node (lf 127005875364007) (lf 136350985551916) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035271) (lf 909818389160312840) (lf 128107132035271) (lf 128107132035271)) (node (lf 108203214755541699262988326) (lf 7231979450987862016036) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3506553))) (node (node (node (lf 112710479126669) (lf 1138752) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318457409680) (lf 136347495612480) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085524113) (lf 7231817308207136849932) (lf 123709085524113) (lf 123709085524113)) (node (lf 1728691) (lf 7305766433879904206896) (lf 1728691) (lf 1728691))) (node (node (lf 5838659603) (lf 8264916049926136627228) (lf 5838659603) (lf 5838659603)) (node (lf 4362575901) (lf 1035944469373567060) (lf 4362575901) (lf 4362575901)) (node (lf 136903762026697) (lf 8560036930209727168534) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178765) (lf 7969903274725300846660) (lf 3178765) (lf 3178765))) (node (node (lf 14966579351) (lf 1035913683316555804) (lf 14966579351) (lf 14966579351)) (node (lf 125908377247941) (lf 101165136265224) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345375905) (lf 8560081971703559094304) (lf 141302345375905) (lf 141302345375905)) (lf 3490125)) (node (node (lf 1333122667527831560) (lf 1035927976698970166) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 13893214411) (lf 855780690384781320) (lf 13893214411) (lf 13893214411)) (node (lf 9076870067985174806694) (lf 8191120071929467584550) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506559))))) (node (node (node (node (node (lf 548869) (lf 900805696441352220) (lf 548869) (lf 548869)) (node (lf 90068884478223274941366282) (lf 7822338321638029361206) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 999895880608120840) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500755017) (lf 7674638259462424887334) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112711552966797) (lf 954873081225707592) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879678096) (lf 1035953265466703936) (lf 11879678096) (lf 11879678096)) (node (lf 1008921229322158224) (lf 8560009903114404757516) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023543) (lf 7305793455477668479024) (lf 2023543) (lf 2023543))) (node (node (lf 819742003734659206) (lf 9150359765465805717532) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356211759) (lf 123159530176596) (lf 35738356211759) (lf 35738356211759)) (node (lf 136354476007624) (lf 7969786155846221561878) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326221) (lf 8191327254005001420868) (lf 3326221) (lf 3326221))) (node (node (lf 53330676293661) (lf 819749694476828716) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412634141899923931268) (lf 972859988789870600) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397715736690848) (lf 936849888300892192) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3342673))) (node (node (node (lf 1597587) (lf 94567060389932) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 102260353269818) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323589) (lf 1044939574134423560) (lf 130306155323589) (lf 130306155323589)) (node (lf 136355080077512) (lf 8560145025396877279270) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1695879) (lf 13690830855) (lf 1695879) (lf 1695879)) (node (lf 12349489316) (lf 8486457146985404858440) (lf 12349489316) (lf 12349489316)) (node (lf 12544308436063486623812) (lf 8560054939110678544396) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1693419988264583272) (lf 1044939579503476798) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10404224882845061103626) (lf 9150422815860589019164) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1441187619047702560) (lf 15435874390) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6241820701) (lf 8191237156723686408214) (lf 6241820701) (lf 6241820701)) (node (lf 3473693) (lf 8191327260602071187536) (lf 3473693) (lf 3473693))) (node (node (lf 11476967587) (lf 94565114052652) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177416278150) (lf 792721498568917000) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 59930162274341) (lf 8191291205416773091360) (lf 59930162274341) (lf 59930162274341)) (lf 3490145))) (node (node (node (lf 1105927) (lf 1008906381149601846) (lf 1105927) (lf 1105927)) (node (lf 1062946280693858444) (lf 1008908578226700346) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302214727) (lf 999910174259494920) (lf 5302214727) (lf 5302214727)) (node (lf 15906480301) (lf 8781623047872106397734) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715085) (lf 136348502523990) (lf 10805715085) (lf 10805715085)) (node (lf 105015642742935) (lf 13422641224) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641470535) (lf 8781505939988143390732) (lf 52232641470535) (lf 52232641470535)) (node (lf 1121531562716496056) (lf 972891881070067792) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10478164998020038606860) (lf 8486403079600620503068) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 14161633475) (lf 16643981418) (lf 14161633475) (lf 14161633475)) (node (lf 12913153249393488019486) (lf 7305676349792728727578) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3473719)) (node (node (lf 15369347237) (lf 1026915279752052780) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745221) (lf 936838887815544840) (lf 57730333745221) (lf 57730333745221)) (node (lf 1044961022799544484) (lf 8781415881189735350308) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3342703))) (node (node (node (lf 1269899) (lf 1116994971498381370) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 13690830912) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 6493929530858903093260) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 8560172049193664806954) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 1138794) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 9150593979034708475980) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901719) (lf 8560009908611962896406) (lf 8120901719) (lf 8120901719)) (node (lf 17249018081) (lf 8781541996272953114686) (lf 17249018081) (lf 17249018081))) (node (node (lf 4228112407) (lf 85769021210652) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853827) (lf 891789696731021320) (lf 117111478853827) (lf 117111478853827)) (node (lf 141302345490649) (lf 828753601639006240) (lf 141302345490649) (lf 141302345490649)) (lf 3178821)) (node (node (lf 8486322024707295297670) (lf 8264979114614571089974) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668971721) (lf 1071947978161569800) (lf 128107668971721) (lf 128107668971721)) (node (lf 135805324288199) (lf 7674728330355460833316) (lf 135805324288199) (lf 135805324288199)) (lf 3391869)))) (node (node (node (node (lf 1138821) (lf 10470088732) (lf 1138821) (lf 1138821)) (node (lf 102816082649251) (lf 116560447045686) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388872717) (lf 107764488110088) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121032805) (lf 855785095410728998) (lf 8121032805) (lf 8121032805))) (node (node (lf 7527046286980775231620) (lf 1026930675263766600) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499315) (lf 868416) (lf 1499315) (lf 1499315)) (node (lf 5839151171) (lf 8560027917512914272268) (lf 5839151171) (lf 5839151171)) (node (lf 8121147447) (lf 7674737344151785357360) (lf 8121147447) (lf 8121147447))) (node (node (lf 819742003734659206) (lf 8264961085922410414108) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 96111964126363120197550110) (lf 9150611997831264501844) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14966939803) (lf 882806692101259286) (lf 14966939803) (lf 14966939803)) (node (lf 3260687) (lf 7969903275824812474438) (lf 3260687) (lf 3260687))) (node (node (lf 123705863954589) (lf 7822257251347178405932) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630279) (lf 738675003700232200) (lf 1630279) (lf 1630279)) (node (lf 7181475939) (lf 1071957877122252832) (lf 7181475939) (lf 7181475939)) (lf 3424597))) (node (node (node (lf 872488965) (lf 1008900883859898412) (lf 872488965) (lf 872488965)) (node (lf 130304007577771) (lf 102261695447098) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886822541) (lf 936856480001851400) (lf 130305886822541) (lf 130305886822541)) (node (lf 13355938164705535475754) (lf 7969876236634862157862) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 7600842271574581133446) (lf 1008922873824018516) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578662) (lf 1008916274136924232) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311307530437) (lf 7453277316283856453644) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303956299993) (lf 972885284000301124) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10537361555) (lf 85767678853148) (lf 10537361555) (lf 10537361555)) (node (lf 4765294659) (lf 125359358771296) (lf 4765294659) (lf 4765294659)) (node (lf 1810645) (lf 8560181045397803286550) (lf 1810645) (lf 1810645)) (node (lf 3227943) (lf 8560289168072744091736) (lf 3227943) (lf 3227943))) (node (node (lf 12013854883) (lf 109962706092076) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964805) (lf 891800691847462920) (lf 48933166964805) (lf 48933166964805)) (node (lf 107598678076771388835266596) (lf 8560289137286418513952) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391845))) (node (node (node (lf 581639) (lf 12214255627) (lf 581639) (lf 581639)) (node (lf 4228259887) (lf 126456320278586) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 1044949469739221000) (lf 7449731143) (lf 7449731143)) (node (lf 7449960527) (lf 828759099868315690) (lf 7449960527) (lf 7449960527))) (node (node (lf 14027071633) (lf 15033491552) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651925142) (lf 8486457149184428113996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 8191246158425383026700) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 893021) (lf 999917876880851032) (lf 893021) (lf 893021))) (node (node (lf 14832345243) (lf 8412634117704157593628) (lf 14832345243) (lf 14832345243)) (node (lf 55530505150531) (lf 1071953476190060592) (lf 55530505150531) (lf 55530505150531)) (node (lf 1843297) (lf 8781415875692177211418) (lf 1843297) (lf 1843297)) (lf 3473723)) (node (node (lf 1368103) (lf 123156845821996) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 1071946878649925640) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029942616135) (lf 7969786163542802956324) (lf 61029942616135) (lf 61029942616135)) (lf 3506547))) (node (node (node (lf 42333143932933) (lf 9060401216) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040452263) (lf 116555346772032) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502292496) (lf 8781325796003048243212) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 679987) (lf 882806693846089776) (lf 679987) (lf 679987))) (node (node (lf 1745043) (lf 16644137080) (lf 1745043) (lf 1745043)) (node (lf 104466155454618) (lf 1035940071595622476) (lf 104466155454618) (lf 104466155454618)) (node (lf 5973385289) (lf 7969732112650693017622) (lf 5973385289) (lf 5973385289)) (node (lf 3227907) (lf 8560262132181328658494) (lf 3227907) (lf 3227907))) (node (node (lf 10805829783) (lf 8486511165991677591580) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182403) (lf 999876089398525960) (lf 125908377182403) (lf 125908377182403)) (node (lf 141302345490593) (lf 8560036935707285307424) (lf 141302345490593) (lf 141302345490593)) (lf 3227975)) (node (node (lf 3288653833) (lf 9150422830154240180278) (lf 3288653833) (lf 3288653833)) (node (lf 1044953874296258756) (lf 882798990016725000) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 131407143297191) (lf 7969930278730879074340) (lf 131407143297191) (lf 131407143297191)) (lf 3506557)))) (node (node (node (node (lf 1138823) (lf 837764098019508268) (lf 1138823) (lf 1138823)) (node (lf 837764100167843978) (lf 123157516910646) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082885) (lf 118759604551688) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608659657) (lf 936849888703545382) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1302673) (lf 13422878792) (lf 1302673) (lf 1302673)) (node (lf 12550856883) (lf 918844280918343752) (lf 12550856883) (lf 12550856883)) (node (lf 14295916691) (lf 7453232280287582666764) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 8191327243009885143088) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972959241) (lf 7379535384781250838556) (lf 5972959241) (lf 5972959241)) (node (lf 105015844192430) (lf 1117009263874359380) (lf 105015844192430) (lf 105015844192430)) (node (lf 122060556288154) (lf 1044936278686892054) (lf 122060556288154) (lf 122060556288154)) (node (lf 3227927) (lf 8191291226307494019142) (lf 3227927) (lf 3227927))) (node (node (lf 123156108132508) (lf 9150422824656682041388) (lf 123156108132508) (lf 123156108132508)) (node (lf 98531217821735768226848774) (lf 101165404733448) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504023779) (lf 7674728328156437577760) (lf 15504023779) (lf 15504023779)) (lf 3490135))) (node (node (node (lf 4630618117) (lf 11543863340) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 918836585679126586) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 909835981346619400) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742821) (lf 8191246172719034187814) (lf 7315742821) (lf 7315742821))) (node (node (lf 3288473613) (lf 123154362794070) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 1117002666804428872) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510599237829) (lf 891813890684928012) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905775325369) (lf 909835988728627270) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6862900449933387776138) (lf 85769021030428) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5570617411) (lf 1117015860944126048) (lf 5570617411) (lf 5570617411)) (node (lf 15101305037) (lf 8560262110191096102934) (lf 15101305037) (lf 15101305037)) (lf 3309867)) (node (node (lf 8338730055520019054755) (lf 9150503889449974857772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874311) (lf 1044923081459761160) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108474425509) (lf 7305658340891777351716) (lf 128108474425509) (lf 128108474425509)) (lf 3539301))) (node (node (node (lf 73733) (lf 918836587893719098) (lf 73733) (lf 73733)) (node (lf 7449468971) (lf 954873077803057216) (lf 7449468971) (lf 7449468971)) (node (lf 14966989007) (lf 1071975465952673800) (lf 14966989007) (lf 14966989007)) (node (lf 16040902862) (lf 1044936280029069354) (lf 16040902862) (lf 16040902862))) (node (node (lf 3422740499) (lf 15301640203) (lf 3422740499) (lf 3422740499)) (node (lf 16711622839) (lf 1026932871938097228) (lf 16711622839) (lf 16711622839)) (node (lf 48934106603593) (lf 5903651740395191353366) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105581) (lf 1071978769453793374) (lf 2105581) (lf 2105581))) (node (node (lf 990879889489084556) (lf 954848888681562140) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042054213) (lf 693631310173929480) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332287299617) (lf 7674737332057157451802) (lf 53332287299617) (lf 53332287299617)) (lf 3350935)) (node (node (lf 100617059360931) (lf 126455380754476) (lf 100617059360931) (lf 100617059360931)) (node (lf 119310502125765) (lf 855775192826560520) (lf 119310502125765) (lf 119310502125765)) (node (lf 61029808136231) (lf 891813892295540772) (lf 61029808136231) (lf 61029808136231)) (lf 3424633))) (node (node (node (lf 81000834017446539126980612) (lf 9329000512) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477615) (lf 125351037157440) (lf 4362477615) (lf 4362477615)) (node (lf 123709085556937) (lf 6493947545257412608012) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023603) (lf 999900284157935664) (lf 2023603) (lf 2023603))) (node (node (lf 1745029) (lf 7527046286976412385308) (lf 1745029) (lf 1745029)) (node (lf 4094124077) (lf 136353133035596) (lf 4094124077) (lf 4094124077)) (node (lf 8120901705) (lf 7305658333195195957270) (lf 8120901705) (lf 8120901705)) (node (lf 3514795) (lf 7969885260326791331908) (lf 3514795) (lf 3514795))) (node (node (lf 12819095707) (lf 8486529180390187106332) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 738672804676943880) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345441489) (lf 7674638256163890004000) (lf 141302345441489) (lf 141302345441489)) (lf 3244363)) (node (node (lf 7046832165) (lf 100061330014262) (lf 7046832165) (lf 7046832165)) (node (lf 12175202411205714526218) (lf 1044928579017981960) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8781695141208057757862) (lf 828755801064947750) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3408255)))) (node (node (node (node (lf 1204363) (lf 900814492802809900) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 136351656640566) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 882809985133166600) (lf 130305886871749) (lf 130305886871749)) (node (lf 136355080093924) (lf 1071957877524906022) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1433739) (lf 954875280248963148) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 9150503904843137646664) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369477) (lf 7305676342096147333132) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781943) (lf 891817192172601406) (lf 16577781943) (lf 16577781943))) (node (node (lf 153937533730824) (lf 8412553052910864777244) (lf 153937533730824) (lf 153937533730824)) (node (lf 860289795624386718) (lf 1117015860944044118) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510321749) (lf 8191210135125922136086) (lf 6510321749) (lf 6510321749)) (node (lf 3277083) (lf 8560262136579375169606) (lf 3277083) (lf 3277083))) (node (node (lf 2617548835) (lf 94563771875372) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 1044919782924828680) (lf 127007486189767) (lf 127007486189767)) (node (lf 15504007331) (lf 7674737335355692335136) (lf 15504007331) (lf 15504007331)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 100064618348598) (lf 13221601413) (lf 13221601413)) (node (lf 792728653582860428) (lf 116560715481146) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 1044943972181000200) (lf 5436465227) (lf 5436465227)) (node (lf 7315693613) (lf 8560226090190170095654) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957257) (lf 126453166162006) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 8486529204579442917448) (lf 101717107859607) (lf 101717107859607)) (node (lf 990910679573217476) (lf 7231979437793722482700) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136904835801273) (lf 1044943977549987910) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 51129505521677) (lf 7822320292945868685340) (lf 51129505521677) (lf 51129505521677)) (node (lf 15235326147) (lf 1117018059967381604) (lf 15235326147) (lf 15235326147)) (node (lf 14832738461) (lf 828753601236353050) (lf 14832738461) (lf 14832738461)) (lf 3522861)) (node (node (lf 11611185315) (lf 954857686116761644) (lf 11611185315) (lf 11611185315)) (node (lf 57729259986953) (lf 101166075904008) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474179749) (lf 8781397866791225835556) (lf 128108474179749) (lf 128108474179749)) (lf 3391851))) (node (node (node (lf 221195) (lf 102263910383674) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 13422362688) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 5682272791614206427148) (lf 16040714443) (lf 16040714443)) (node (lf 131407076245678) (lf 7969849217236121141290) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1269907) (lf 15435874315) (lf 1269907) (lf 1269907)) (node (lf 34638576050203) (lf 8412724216084984234060) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769431) (lf 6493974572352735019030) (lf 66526963769431) (lf 66526963769431)) (node (lf 7449862207) (lf 8560172060188781084734) (lf 7449862207) (lf 7449862207))) (node (node (lf 6375612447) (lf 116558702215196) (lf 6375612447) (lf 6375612447)) (node (lf 97926090784102505085681668) (lf 792710503452475400) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12986944727638820388896) (lf 7010501426313609642016) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3473729)) (node (node (lf 819750800901554310) (lf 7379535399074901999670) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107668906183) (lf 936839987327189000) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608643271) (lf 7969849213937586257956) (lf 128108608643271) (lf 128108608643271)) (lf 3539321))) (node (node (node (lf 112711552868493) (lf 136348502523968) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879694508) (lf 1026943867054456896) (lf 11879694508) (lf 11879694508)) (node (lf 1008921229322191048) (lf 7453178237092054122508) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 135255098540210) (lf 7453340386469849055280) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 3691241495) (lf 8412490002516081475612) (lf 3691241495) (lf 3691241495)) (node (lf 4094009373) (lf 116555346788436) (lf 4094009373) (lf 4094009373)) (node (lf 136904298930377) (lf 6494019608349008805910) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195149) (lf 8560199085085080240196) (lf 3195149) (lf 3195149))) (node (node (lf 14966841503) (lf 126454307012636) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 855766396733407240) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397716005191888) (lf 8781442900588476366880) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3539277)) (node (node (lf 1400875) (lf 12214337590) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 882802288551657480) (lf 13758980291) (lf 13758980291)) (node (lf 1908841) (lf 8781415882289246978086) (lf 1908841) (lf 1908841)) (lf 3539327))))) (node (node (node (node (node (lf 286739) (lf 900805692213133323) (lf 286739) (lf 286739)) (node (lf 90068884532267569981440010) (lf 8265060179407863906358) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 1044931877552914440) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121032807) (lf 7969786164642314584102) (lf 8121032807) (lf 8121032807))) (node (node (lf 6346382602072256233604) (lf 954873077803057163) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 125351439925312) (lf 1466419) (lf 1466419)) (node (lf 1008921229187940496) (lf 7010501415318493364236) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 991351) (lf 7674728336952530599984) (lf 991351) (lf 991351))) (node (node (lf 86871553228934) (lf 6863008536317934354460) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356211743) (lf 9150593983432754987092) (lf 35738356211743) (lf 35738356211743)) (node (lf 1117015867454554312) (lf 8191147084731138834454) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162383) (lf 8560262135479863541828) (lf 3162383) (lf 3162383))) (node (node (lf 4362346513) (lf 100067101294636) (lf 4362346513) (lf 4362346513)) (node (lf 8412670170696942895236) (lf 999881586956746760) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746396616225063072) (lf 972878685319921696) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3342675))) (node (node (node (lf 1597603) (lf 94563771711499) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307602444) (lf 1008908577555349562) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724033677) (lf 1071961172301299720) (lf 114912724033677) (lf 114912724033677)) (node (lf 61030211084387) (lf 8781505954281794551846) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 1433759) (lf 13691314252) (lf 1433759) (lf 1433759)) (node (lf 1499191) (lf 954873079279550536) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879364) (lf 7010555458514021908492) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1693419988264583256) (lf 1071961177267748926) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 102815008792731) (lf 900805692213428252) (lf 102815008792731) (lf 102815008792731)) (node (lf 1441187619047604256) (lf 868438) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6241755165) (lf 8560172038198548529174) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 8560262142076933308496) (lf 3490077) (lf 3490077))) (node (node (lf 12013838499) (lf 11543248940) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177349128326) (lf 101165807435784) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 107598678076773038304280644) (lf 8560226086891635212320) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3514795))) (node (node (node (lf 73735) (lf 1035927978913873974) (lf 73735) (lf 73735)) (node (lf 1433647) (lf 123157785346106) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 1044946171204288520) (lf 6375989323) (lf 6375989323)) (node (lf 130307430383788) (lf 8560289140584953397286) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 11879456909) (lf 1035951068658057312) (lf 11879456909) (lf 11879456909)) (node (lf 135801968320663) (lf 1117002666804592712) (lf 135801968320663) (lf 135801968320663)) (node (lf 65427317907527) (lf 7969876222341210996748) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153058409375531192) (lf 999913478834339920) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10478164998020239958028) (lf 900805694495195164) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 15235375299) (lf 108859503460360) (lf 15235375299) (lf 15235375299)) (node (lf 15101321423) (lf 7453250302382673575962) (lf 15101321423) (lf 15101321423)) (lf 3522871)) (node (node (lf 125905692565637) (lf 11543429164) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 972867685371379720) (lf 48933166948361) (lf 48933166948361)) (node (lf 1062975421309026468) (lf 828759099465662500) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3482023))) (node (node (node (lf 1400971) (lf 109960223064128) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 116554004594752) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 7305586270103599759372) (lf 53331750395977) (lf 53331750395977)) (node (lf 974931) (lf 8560181056392919564330) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 136348770959466) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276699) (lf 1026932872340865100) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769429) (lf 6125057705276382412822) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249009888) (lf 7969903271426765963326) (lf 17249009888) (lf 17249009888))) (node (node (lf 6375596055) (lf 10469687324) (lf 6375596055) (lf 6375596055)) (node (lf 125907571876035) (lf 909804095508938760) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025179297) (lf 7674593220167616217120) (lf 123710025179297) (lf 123710025179297)) (lf 3195205)) (node (node (lf 3288653861) (lf 8412553067204515938358) (lf 3288653861) (lf 3288653861)) (node (lf 8560262142083443769540) (lf 792726996127137800) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608413863) (lf 8560172045895129923620) (lf 128108608413863) (lf 128108608413863)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 10469212171) (lf 1204357) (lf 1204357)) (node (lf 6862972516324592599178) (lf 1026920777310191670) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132458639373) (lf 108863999754248) (lf 51132458639373) (lf 51132458639373)) (node (lf 7047258185) (lf 882806693175001126) (lf 7047258185) (lf 7047258185))) (node (node (lf 81605370723245044590002182) (lf 1026930672914726923) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1532083) (lf 136347495776320) (lf 1532083) (lf 1532083)) (node (lf 12470386349580669698066) (lf 6494001588452941152268) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 974951) (lf 7969885249331675054128) (lf 974951) (lf 974951))) (node (node (lf 2214780937) (lf 8412535038512355262492) (lf 2214780937) (lf 2214780937)) (node (lf 105015911309487) (lf 1035944469642133588) (lf 105015911309487) (lf 105015911309487)) (node (lf 14161633435) (lf 891813891356016662) (lf 14161633435) (lf 14161633435)) (node (lf 3293455) (lf 8560199086184591867974) (lf 3293455) (lf 3293455))) (node (node (lf 123705863938193) (lf 837764094462738476) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687899719) (lf 747682203089190920) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181492323) (lf 7969849211738563002400) (lf 7181492323) (lf 7181492323)) (lf 3473749))) (node (node (node (lf 2483101701) (lf 94567328989228) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 12482773050) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 972885277557686280) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13355929156955920744490) (lf 7453376409769309945894) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1187857) (lf 1026937272333533268) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 1026930672914841672) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564368595) (lf 7969786150348663422988) (lf 14564368595) (lf 14564368595)) (node (lf 141303956299961) (lf 999906881764573252) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12550643867) (lf 1008892084880932892) (lf 12550643867) (lf 12550643867)) (node (lf 5033730115) (lf 1035951066711900256) (lf 5033730115) (lf 5033730115)) (node (lf 1810637) (lf 8781541974282720559126) (lf 1810637) (lf 1810637)) (node (lf 3457321) (lf 8781695132953935151192) (lf 3457321) (lf 3457321))) (node (node (lf 15235080355) (lf 8412634126500250615852) (lf 15235080355) (lf 15235080355)) (node (lf 57729259987013) (lf 936836688792256520) (lf 57729259987013) (lf 57729259987013)) (node (lf 107598678076773038304034852) (lf 8781695102167609573408) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3424613))) (node (node (node (lf 1237127) (lf 12214951990) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 12483117114) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 1071971067906097160) (lf 7449862223) (lf 7449862223)) (node (lf 7449960495) (lf 7010555475006696325162) (lf 7449960495) (lf 7449960495))) (node (node (lf 14027202705) (lf 15033171979) (lf 14027202705) (lf 14027202705)) (node (lf 9076626847213796245654) (lf 116561923440716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511405016791359471638) (lf 8781541968785162420236) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 892989) (lf 1044953873154637912) (lf 892989) (lf 892989))) (node (node (lf 10805813389) (lf 918820093004709916) (lf 10805813389) (lf 10805813389)) (node (lf 55531042021443) (lf 104465953628222) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690018385) (lf 909828290133966874) (lf 53332690018385) (lf 53332690018385)) (lf 3506491)) (node (node (lf 3691307043) (lf 1026915280154820652) (lf 3691307043) (lf 3691307043)) (node (lf 57729796874249) (lf 765703198936973320) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029942616103) (lf 8560081973902582349860) (lf 61029942616103) (lf 61029942616103)) (lf 3252619))) (node (node (node (lf 42334217805837) (lf 125353654517824) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 14227767360) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502259728) (lf 6051225687487578062860) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13651122103079349665842) (lf 891813893100847152) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1286277) (lf 6862963500321660567580) (lf 1286277) (lf 1286277)) (node (lf 104466155389082) (lf 126457528238156) (lf 104466155389082) (lf 104466155389082)) (node (lf 8120901717) (lf 8560027923010472411158) (lf 8120901717) (lf 8120901717)) (node (lf 3326211) (lf 8781623061066245931070) (lf 3326211) (lf 3326211))) (node (node (lf 12819112095) (lf 1008892085552283676) (lf 12819112095) (lf 12819112095)) (node (lf 117111747322053) (lf 1044912086343319560) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709890961617) (lf 8781397864592202580000) (lf 123709890961617) (lf 123709890961617)) (lf 3342663)) (node (node (lf 7046832167) (lf 900819985864589366) (lf 7046832167) (lf 7046832167)) (node (lf 1044953874766045382) (lf 891806189405683720) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 135805189808295) (lf 8560262117887677497380) (lf 135805189808295) (lf 135805189808295)) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 94567328645164) (lf 1204359) (lf 1204359)) (node (lf 837765199679471754) (lf 125356540198966) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510062301387) (lf 122058139484168) (lf 121510062301387) (lf 121510062301387)) (node (lf 136904835915977) (lf 972878685722574886) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1433745) (lf 13422362635) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 8265060189303468556360) (lf 12282388643) (lf 12282388643)) (node (lf 1728707) (lf 8191102043237306908684) (lf 1728707) (lf 1728707)) (node (lf 7986667575) (lf 8560262124484747264048) (lf 7986667575) (lf 7986667575))) (node (node (lf 153937533730838) (lf 7822257242551085383708) (lf 153937533730838) (lf 153937533730838)) (node (lf 105015844192414) (lf 136353669906516) (lf 105015844192414) (lf 105015844192414)) (node (lf 120960373571738) (lf 1071957876451164182) (lf 120960373571738) (lf 120960373571738)) (node (lf 3490073) (lf 8560226107782356140102) (lf 3490073) (lf 3490073))) (node (node (lf 123156108132496) (lf 900814488306450476) (lf 123156108132496) (lf 123156108132496)) (node (lf 98531217821735768159698950) (lf 855768595756695560) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789635) (lf 7969876233336327274528) (lf 15369789635) (lf 15369789635)) (lf 3178845))) (node (node (node (lf 4630814725) (lf 1116987274916986924) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 112162668904506) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 936857579513495560) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742797) (lf 8781541983078813581350) (lf 7315742797) (lf 7315742797))) (node (node (lf 5435957261) (lf 125353386082390) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 1008916274808094792) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832836821) (lf 999900281742016524) (lf 14832836821) (lf 14832836821)) (node (lf 141303956185305) (lf 936857586492899398) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1286173) (lf 10469507100) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 136354475212896) (lf 13356277955) (lf 13356277955)) (node (lf 15101304989) (lf 8560289131788860375062) (lf 15101304989) (lf 15101304989)) (lf 3326251)) (node (node (lf 1351717) (lf 954857684774584364) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 747687700647411720) (lf 44535120453641) (lf 44535120453641)) (node (lf 125909316706469) (lf 7674593222366639472676) (lf 125909316706469) (lf 125909316706469)) (lf 3408231))) (node (node (node (lf 598025) (lf 102263641784378) (lf 598025) (lf 598025)) (node (lf 4228243495) (lf 109956934729792) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 1044957166320730120) (lf 16040730831) (lf 16040730831)) (node (lf 16040902830) (lf 1071957877793341482) (lf 16040902830) (lf 16040902830))) (node (node (lf 5570224147) (lf 15301959780) (lf 5570224147) (lf 5570224147)) (node (lf 16644513974) (lf 112157300277324) (lf 16644513974) (lf 16644513974)) (node (lf 66526426882133) (lf 6272586621870053474326) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105565) (lf 1071984267011932264) (lf 2105565) (lf 2105565))) (node (node (lf 2214846491) (lf 8265096193911231774748) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 738667307118723080) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600517712) (lf 7674755346455666966554) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375425)) (node (node (lf 127005338427555) (lf 11543593004) (lf 127005338427555) (lf 127005338427555)) (node (lf 128106595147973) (lf 882796790993436680) (lf 128106595147973) (lf 128106595147973)) (node (lf 108203214782563847118798918) (lf 936849888569327652) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3449251))) (node (node (node (lf 81000834017453136196747268) (lf 1105984) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4362477613) (lf 7114244160) (lf 4362477613) (lf 4362477613)) (node (lf 114912724066449) (lf 828747003226963980) (lf 114912724066449) (lf 114912724066449)) (node (lf 1859795) (lf 1044936280431722544) (lf 1859795) (lf 1859795))) (node (node (lf 116558702723204) (lf 7822194192156302082076) (lf 116558702723204) (lf 116558702723204)) (node (lf 4094124061) (lf 1008922871206690900) (lf 4094124061) (lf 4094124061)) (node (lf 123709622493385) (lf 7969741119849947774998) (lf 123709622493385) (lf 123709622493385)) (node (lf 3547567) (lf 8191246189211708604484) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 1026906484061798428) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853765) (lf 747680004065902600) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709622460577) (lf 7969786161343779700768) (lf 123709622460577) (lf 123709622460577)) (lf 3293515)) (node (node (lf 7046733833) (lf 1008906378532094006) (lf 7046733833) (lf 7046733833)) (node (lf 99740291179273090748661770) (lf 1071950177184858120) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076843046387410583718) (lf 7010528451209908797478) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3441023)))) (node (node (node (node (lf 1335435) (lf 954857688062918700) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 900822184887844922) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 891817184522125320) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108541542600) (lf 7305766428382346068006) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1695883) (lf 112159246434380) (lf 1695883) (lf 1695883)) (node (lf 1515699) (lf 954873077937373256) (lf 1515699) (lf 1515699)) (node (lf 51132995625029) (lf 7453250294686092181516) (lf 51132995625029) (lf 51132995625029)) (node (lf 136356019617974) (lf 936853188446388286) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1269787) (lf 8486340029205837201436) (lf 1269787) (lf 1269787)) (node (lf 35738356260897) (lf 125351439925334) (lf 35738356260897) (lf 35738356260897)) (node (lf 6510321741) (lf 7305793441184017317910) (lf 6510321741) (lf 6510321741)) (node (lf 3326235) (lf 8560289158177139441734) (lf 3326235) (lf 3326235))) (node (node (lf 2885984291) (lf 1008900880973955116) (lf 2885984291) (lf 2885984291)) (node (lf 927851487757353094) (lf 738678302235164680) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1035953273856082082) (lf 7969885240535582031904) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3342687))) (node (node (node (lf 1351813) (lf 900819990092513334) (lf 1351813) (lf 1351813)) (node (lf 1062946280693907620) (lf 1008908577555529786) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465223) (lf 1071965570347876360) (lf 5436465223) (lf 5436465223)) (node (lf 7315497005) (lf 8781587019075087368230) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288604689) (lf 7114244107) (lf 3288604689) (lf 3288604689)) (node (lf 135802102669479) (lf 125357748158536) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775721031) (lf 7305766414088694906892) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153058410315186392) (lf 1071965575314260038) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10478020867438799962124) (lf 900805693153017884) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13624729795) (lf 136354743648356) (lf 13624729795) (lf 13624729795)) (node (lf 1826911) (lf 8191102050933888303130) (lf 1826911) (lf 1826911)) (lf 3359031)) (node (node (lf 125905692565667) (lf 116559775957036) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852101) (lf 855774093314916360) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307497435301) (lf 7010528450110397169700) (lf 130307497435301) (lf 130307497435301)) (lf 3441003))) (node (node (node (lf 352267) (lf 12483354682) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 1117002666804314176) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 6051207673089068548108) (lf 14966972615) (lf 14966972615)) (node (lf 131407076245678) (lf 8560145027595900534826) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1466515) (lf 15436177510) (lf 1466515) (lf 1466515)) (node (lf 11584834534455804051498) (lf 8486511192379956658252) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510288983) (lf 828750302432985110) (lf 6510288983) (lf 6510288983)) (node (lf 210014640652382) (lf 7969885257028256448574) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 2080595991) (lf 9150539909450900865052) (lf 2080595991) (lf 2080595991)) (node (lf 97926681079912863791333380) (lf 101164465094664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212121) (lf 7969732118148251156512) (lf 123710025212121) (lf 123710025212121)) (lf 3506497)) (node (node (lf 1035923583015338118) (lf 7527109351664846848054) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311039013061) (lf 972868784883023880) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108608643239) (lf 8560145024297365651492) (lf 128108608643239) (lf 128108608643239)) (lf 3187075))) (node (node (node (lf 95118293049477) (lf 136348770959424) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318457409680) (lf 1035951066443415616) (lf 97318457409680) (lf 97318457409680)) (node (lf 8265082710607389065360) (lf 7969687071156861091852) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 991349) (lf 7969849220534656024624) (lf 991349) (lf 991349))) (node (node (lf 5838725143) (lf 8486276978811053899804) (lf 5838725143) (lf 5838725143)) (node (lf 1564735) (lf 14227783764) (lf 1564735) (lf 1564735)) (node (lf 123159866671304) (lf 828759098526138390) (lf 123159866671304) (lf 123159866671304)) (node (lf 3244301) (lf 7969930296323065118788) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 10469851164) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 882787994900283400) (lf 125908377182341) (lf 125908377182341)) (node (lf 8302034753247350751392) (lf 855785095008075808) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178833)) (node (node (lf 58827831877675) (lf 1116992771199598646) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198019) (lf 891809487940616200) (lf 13893198019) (lf 13893198019)) (node (lf 66527500755045) (lf 828759099599880230) (lf 66527500755045) (lf 66527500755045)) (lf 109960223064075))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918820090991050763) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082665643) (lf 112162400469046) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132458688581) (lf 1071953475719790600) (lf 51132458688581) (lf 51132458688581)) (node (lf 7047274569) (lf 8560081975002093977638) (lf 7047274569) (lf 7047274569))) (node (node (lf 7526974222789667537028) (lf 109960223178824) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959873587) (lf 15301640256) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 7453223273088327909388) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 7969876242132420296752) (lf 8121147495) (lf 8121147495))) (node (node (lf 100065692762246) (lf 819740898383806492) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362592311) (lf 1026937270387376212) (lf 4362592311) (lf 4362592311)) (node (lf 14967005387) (lf 8560081966206000955414) (lf 14967005387) (lf 14967005387)) (node (lf 3211535) (lf 8781623064364780814404) (lf 3211535) (lf 3211535))) (node (node (lf 6510092321) (lf 837764092986343468) (lf 6510092321) (lf 6510092321)) (node (lf 8412670172895966150788) (lf 1044917583901540360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859683) (lf 999900283084193824) (lf 1859683) (lf 1859683)) (lf 3375445))) (node (node (node (lf 7158066364012550996100) (lf 94567328825388) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 1026922976333267002) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301325) (lf 891820483057057800) (lf 121510062301325) (lf 121510062301325)) (node (lf 61030076604459) (lf 7305793449980110340134) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695903) (lf 13690830859) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 116561655005256) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308438262711230532) (lf 7231916387398939181068) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1693419988130267224) (lf 891820490707484740) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10671595675) (lf 918820090991345692) (lf 10671595675) (lf 10671595675)) (node (lf 1441187618913386528) (lf 136347495776342) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12839366271999003951132) (lf 7969885235038023893014) (lf 12839366271999003951132) (lf 12839366271999003951132)) (node (lf 3522845) (lf 8560289163674697580624) (lf 3522845) (lf 3522845))) (node (node (lf 15235063971) (lf 1116987273641459756) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 855771894291628040) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280612) (lf 8191327234213792120864) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3539297))) (node (node (node (lf 188423) (lf 1035927979182309430) (lf 188423) (lf 188423)) (node (lf 3288719403) (lf 1026922976736215098) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 972891874627551240) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 8781650069469870669862) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 1035951068926492768) (lf 14026940557) (lf 14026940557)) (node (lf 7010591510958326464662) (lf 136352864600136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641372183) (lf 8560172032700990390284) (lf 52232641372183) (lf 52232641372183)) (node (lf 958573) (lf 1044949475108126800) (lf 958573) (lf 958573))) (node (node (lf 10805813403) (lf 109961632350236) (lf 10805813403) (lf 10805813403)) (node (lf 8338874188302428700867) (lf 792721503199559712) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321375) (lf 7674611231267590848538) (lf 15101321375) (lf 15101321375)) (lf 3359035)) (node (node (lf 15369281669) (lf 1116987273641639980) (lf 15369281669) (lf 15369281669)) (node (lf 57729259970569) (lf 999889283538255880) (lf 57729259970569) (lf 57729259970569)) (node (lf 1062977070777794724) (lf 7010555471708161441828) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3359091))) (node (node (node (lf 1663115) (lf 109955995140107) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 1008922871206674496) (lf 16040452267) (lf 16040452267)) (node (lf 101553310987325458780586000) (lf 7453160222693544607756) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974899) (lf 8781541985277836836906) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 16644104312) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 125358016593996) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288981) (lf 6272631657866327261206) (lf 6510288981) (lf 6510288981)) (node (lf 3162371) (lf 7969930293024530235454) (lf 3162371) (lf 3162371))) (node (node (lf 6375858207) (lf 1116978477548617756) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 936825693675814920) (lf 117111747289283) (lf 117111747289283)) (node (lf 141302345490641) (lf 7969741125347505913888) (lf 141302345490641) (lf 141302345490641)) (lf 3227973)) (node (node (lf 2617548809) (lf 8486340043499488362550) (lf 2617548809) (lf 2617548809)) (node (lf 972891882211819716) (lf 101166478606344) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 131407143526567) (lf 7674737337554715590692) (lf 131407143526567) (lf 131407143526567)) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 1116978478555529244) (lf 1335429) (lf 1335429)) (node (lf 783720904639398026) (lf 100062672371766) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 100344827939109294114947084) (lf 111063023042568) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121032777) (lf 891813892429758502) (lf 8121032777) (lf 8121032777))) (node (node (lf 1187979) (lf 1035937874518523976) (lf 1187979) (lf 1187979)) (node (lf 1466531) (lf 16643981376) (lf 1466531) (lf 1466531)) (node (lf 1745107) (lf 828753600296828940) (lf 1745107) (lf 1745107)) (node (lf 974935) (lf 8191246178216592326704) (lf 974935) (lf 974935))) (node (node (lf 5972959255) (lf 100066027552796) (lf 5972959255) (lf 5972959255)) (node (lf 105015911309471) (lf 126458065109076) (lf 105015911309471) (lf 105015911309471)) (node (lf 122060556353738) (lf 972878684648833046) (lf 122060556353738) (lf 122060556353738)) (node (lf 3326223) (lf 8781560015069509140550) (lf 3326223) (lf 3326223))) (node (node (lf 88521290514576) (lf 8412553061706957799468) (lf 88521290514576) (lf 88521290514576)) (node (lf 98530627489893313900199942) (lf 765696601867108360) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6913024067) (lf 8560145022098342395936) (lf 6913024067) (lf 6913024067)) (lf 3490133))) (node (node (node (lf 4630585349) (lf 11543085063) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 1116994970222854202) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 999906875724562440) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13355938164155175485482) (lf 7674737338654227218470) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1140957193) (lf 1035944471588290644) (lf 1140957193) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 109958277021768) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832804051) (lf 8560081960708442816524) (lf 14832804051) (lf 14832804051)) (node (lf 136905775456473) (lf 1044942878038360132) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12550660251) (lf 1026906483658850332) (lf 12550660251) (lf 12550660251)) (node (lf 5570601027) (lf 126458870415456) (lf 5570601027) (lf 5570601027)) (node (lf 1810589) (lf 8191291199919214952470) (lf 1810589) (lf 1810589)) (node (lf 3522857) (lf 8781695136252470034526) (lf 3522857) (lf 3522857))) (node (node (lf 12013887651) (lf 918828889097732140) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 972865486348091400) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307766132963) (lf 6494001601647080685604) (lf 130307766132963) (lf 130307766132963)) (lf 3457381))) (node (node (node (lf 1368199) (lf 1116992772475125814) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 136351925076026) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 999917870841004040) (lf 14027448523) (lf 14027448523)) (node (lf 7449927759) (lf 7969786166841337839658) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 15301640199) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 9150539935839179931724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 7969903243938975268876) (lf 1777753) (lf 1777753)) (node (lf 761917) (lf 1071975470918910040) (lf 761917) (lf 761917))) (node (node (lf 14832378013) (lf 112160655638556) (lf 14832378013) (lf 14832378013)) (node (lf 46734412161093) (lf 122058139672670) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018337) (lf 1044936278955327514) (lf 53332690018337) (lf 53332690018337)) (lf 3522875)) (node (node (lf 6912663591) (lf 125355869110316) (lf 6912663591) (lf 6912663591)) (node (lf 57730333745161) (lf 792724797103849480) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273252903) (lf 8781442902787499622436) (lf 57731273252903) (lf 57731273252903)) (lf 3375481))) (node (node (node (lf 80999653353768227677749252) (lf 126452897726528) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 1117009263874179136) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 6125012663782550487052) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023651) (lf 936849889374634032) (lf 2023651) (lf 2023651))) (node (node (lf 14295474309) (lf 774704902110019612) (lf 14295474309) (lf 14295474309)) (node (lf 102816283967642) (lf 13691076684) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510288969) (lf 6494001593950499291158) (lf 6510288969) (lf 6510288969)) (node (lf 3350935) (lf 8781695118660283990078) (lf 3350935) (lf 3350935))) (node (node (lf 14966595743) (lf 123155772080156) (lf 14966595743) (lf 14966595743)) (node (lf 125907840344261) (lf 693636807732150280) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890961569) (lf 828759099197227040) (lf 123709890961569) (lf 123709890961569)) (lf 3162443)) (node (node (lf 7046750217) (lf 918834384642506806) (lf 7046750217) (lf 7046750217)) (node (lf 1044953874766045380) (lf 972870983906312200) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 9076870068535266394310) (lf 8781623046772594769956) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 900814492534374444) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 126456051843126) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 127555697704968) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835899593) (lf 999900283486847014) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1695889) (lf 13422911560) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 918844282260521032) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 8560036924712169029644) (lf 1728659) (lf 1728659)) (node (lf 16712130791) (lf 8781695110963702595632) (lf 16712130791) (lf 16712130791))) (node (node (lf 153937533648904) (lf 837755298369716252) (lf 153937533648904) (lf 153937533648904)) (node (lf 105015844126878) (lf 1026943867054456918) (lf 105015844126878) (lf 105015844126878)) (node (lf 122059885199514) (lf 7305766419586253045782) (lf 122059885199514) (lf 122059885199514)) (node (lf 3162395) (lf 8781587036667273412678) (lf 3162395) (lf 3162395))) (node (node (lf 123156108116112) (lf 918828887084367916) (lf 123156108116112) (lf 123156108116112)) (node (lf 113812943986883) (lf 891797393312530440) (lf 113812943986883) (lf 113812943986883)) (node (lf 15369789603) (lf 8191237162221244547104) (lf 15369789603) (lf 15369789603)) (lf 3211615))) (node (node (node (lf 1155205) (lf 837769595309211702) (lf 1155205) (lf 1155205)) (node (lf 130304007577741) (lf 9150503897146556252218) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 972886377069330440) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742765) (lf 8781559997477323096102) (lf 7315742765) (lf 7315742765))) (node (node (lf 2214731785) (lf 125351037157387) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091735) (lf 123158724870216) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564368581) (lf 1044936278015803404) (lf 14564368581) (lf 14564368581)) (node (lf 141303956185273) (lf 972886383511928902) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143888236557) (lf 1116978477548437532) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 126459138850916) (lf 13624713411) (lf 13624713411)) (node (lf 14832804045) (lf 8781650060673777647638) (lf 14832804045) (lf 14832804045)) (lf 3391789)) (node (node (lf 6778298403) (lf 8265096202707324796972) (lf 6778298403) (lf 6778298403)) (node (lf 57730333745223) (lf 765702099425329160) (lf 57730333745223) (lf 57730333745223)) (node (lf 130307766132933) (lf 7969741127546529169444) (lf 130307766132933) (lf 130307766132933)) (lf 3457383))) (node (node (node (lf 1138699) (lf 1026922978950807610) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 1008916274136809536) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 1071978764487606280) (lf 13893198023) (lf 13893198023)) (node (lf 131407076245678) (lf 7231979454286396899370) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5570256915) (lf 126453166194790) (lf 5570256915) (lf 5570256915)) (node (lf 1531963) (lf 13690912844) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 7010456384819777716246) (lf 5973401685) (lf 5973401685)) (node (lf 1941725) (lf 7305793463174249873470) (lf 1941725) (lf 1941725))) (node (node (lf 2214846487) (lf 8412670146501176623132) (lf 2214846487) (lf 2214846487)) (node (lf 55530505150469) (lf 747674506507681800) (lf 55530505150469) (lf 55530505150469)) (node (lf 12986944728738600517664) (lf 6125057710773940551712) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3408193)) (node (node (lf 127005875298467) (lf 1116987273641803820) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311039013063) (lf 891803990382395400) (lf 119311039013063) (lf 119311039013063)) (node (lf 108203214782563847118798886) (lf 1071957877390688292) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473785))) (node (node (node (lf 95118293082253) (lf 524299) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362477585) (lf 704576) (lf 4362477585) (lf 4362477585)) (node (lf 123709085556881) (lf 7010456379322219577356) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859763) (lf 1071957878195994672) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 774704903586414620) (lf 1237015) (lf 1237015)) (node (lf 4362575917) (lf 1026937269984608340) (lf 4362575917) (lf 4362575917)) (node (lf 136904298930389) (lf 8191102048734865047574) (lf 136904298930389) (lf 136904298930389)) (node (lf 3383707) (lf 8560181070686570725444) (lf 3383707) (lf 3383707))) (node (node (lf 12819095703) (lf 125354795368476) (lf 12819095703) (lf 12819095703)) (node (lf 125907571875973) (lf 792716001010696200) (lf 125907571875973) (lf 125907571875973)) (node (lf 141302345441441) (lf 8191147090228696973344) (lf 141302345441441) (lf 141302345441441)) (lf 3342667)) (node (node (lf 7046832137) (lf 1026920777310011446) (lf 7046832137) (lf 7046832137)) (node (lf 12175328513094859710474) (lf 101166881308680) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 9076870068535266164902) (lf 7305676356389798494246) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473791)))) (node (node (node (node (lf 1597579) (lf 954857684640038923) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 918836583665762362) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 909831583300042760) (lf 130305886871693) (lf 130305886871693)) (node (lf 1117020816129425608) (lf 7969849215037097885734) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1302663) (lf 112155958018059) (lf 1302663) (lf 1302663)) (node (lf 1466533) (lf 8265096218100487585864) (lf 1466533) (lf 1466533)) (node (lf 102762974726248130400632900) (lf 7969759128750899150860) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2039929) (lf 972881985465417790) (lf 2039929) (lf 2039929))) (node (node (lf 85231410240267290920763402) (lf 837755299711893532) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 15301640278) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510321693) (lf 7674728322658879438870) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 8781650087062056714310) (lf 3391773) (lf 3391773))) (node (node (lf 3422855203) (lf 1026915279751872556) (lf 3422855203) (lf 3422855203)) (node (lf 8486430125394151096454) (lf 747685501624123400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 8191246169420499304480) (lf 1876069) (lf 1876069)) (lf 3408225))) (node (node (node (lf 1613957) (lf 954863185621057590) (lf 1613957) (lf 1613957)) (node (lf 1062946280693907596) (lf 12482953274) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6376005711) (lf 936859778536783880) (lf 6376005711) (lf 6376005711)) (node (lf 15906676941) (lf 8191327237512327004198) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436088337) (lf 1106006) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669463) (lf 9150611991234194735176) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775720983) (lf 7969849200743446724620) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153058410315186360) (lf 1044946176573243466) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10478164998020239958042) (lf 8265042150715703230492) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 14161600707) (lf 15435907174) (lf 14161600707) (lf 14161600707)) (node (lf 6510338135) (lf 828755800259641370) (lf 6510338135) (lf 6510338135)) (lf 3408183)) (node (node (lf 15369281699) (lf 9150539918246993887276) (lf 15369281699) (lf 15369281699)) (node (lf 57729796874309) (lf 882795691481792520) (lf 57729796874309) (lf 57729796874309)) (node (lf 1062977070778040516) (lf 7969759141945038684196) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3457387))) (node (node (node (lf 614411) (lf 12482723851) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 954875276826345536) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 6124994649384040972300) (lf 16040714439) (lf 16040714439)) (node (lf 958563) (lf 8781505956480817807402) (lf 958563) (lf 958563))) (node (node (lf 1728659) (lf 1106026) (lf 1728659) (lf 1728659)) (node (lf 11584834534455804051482) (lf 1008918473831350348) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526426882121) (lf 7010483406417541988374) (lf 66526426882121) (lf 66526426882121)) (node (lf 210014640652350) (lf 8191246185913173721150) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 4228112411) (lf 1008892084881113116) (lf 4228112411) (lf 4228112411)) (node (lf 97926681115941660810297348) (lf 855760899175186440) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025212113) (lf 8560027928508030550048) (lf 123710025212113) (lf 123710025212113)) (lf 3522881)) (node (node (lf 1035927981061849222) (lf 7822257256844736544822) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 999890383049900040) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407277777095) (lf 8781505953182282924068) (lf 131407277777095) (lf 131407277777095)) (lf 3219847))) (node (node (node (lf 112710479093893) (lf 918844284206678088) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318457409680) (lf 123152416636992) (lf 97318457409680) (lf 97318457409680)) (node (lf 941365585509941392) (lf 7453205258689818394636) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958565) (lf 8560145030894435418160) (lf 958565) (lf 958565))) (node (node (lf 5838921751) (lf 774704904928591900) (lf 5838921751) (lf 5838921751)) (node (lf 35738356244535) (lf 1117009263874195540) (lf 35738356244535) (lf 35738356244535)) (node (lf 136354476007636) (lf 7010555464011580047382) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260685) (lf 8191291225207982391364) (lf 3260685) (lf 3260685))) (node (node (lf 4362346525) (lf 136349911810076) (lf 4362346525) (lf 4362346525)) (node (lf 8412670172896167502018) (lf 891795194289242120) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9445746397716005191840) (lf 882806692772347936) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3211601)) (node (node (lf 58827831894059) (lf 900819986804178998) (lf 58827831894059) (lf 58827831894059)) (node (lf 927853687049044106) (lf 936845484885409800) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 57731273498697) (lf 7010555472807673069606) (lf 57731273498697) (lf 57731273498697)) (lf 136348770959367))))))
set_option maxRecDepth 524288 in
private def p29723 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e3e3d2878e8ef31e943bc47258f4a1c923dcc7c50f7d1ede3e287b68f5f1f143d746ed8fe21bb23a9c7f10f7112363a9848c8f831d4c3e1479d8ea61e723c1c7530f051e663e087988ecb1f7c3b246d18fda1b423f0c7eb0da11f2e3f186d08f8f1f8436847958fd21b423c2c7e70da119b63e5866c8ddb1f1c33645278f2a149a246c7850919001e37680068dd71bac00346e78dce001a802c04f20093f2634b8fc89f2f01947cb408b80c2022a044c0610111076e02781da87ff019c1ff41e3809e078a0efc04f03bd077602781dc83c3013c0f0421580ca0852106c0650419083e032820e842301941084f5780ca3d5a109c06504250e7e028839e82170134085408780c2021a042c0610109041602681048267018c09943a180a20e821d1c05107453de619e8f78a0bb18fc36c505b82d60422083c04d020d416637286d88e731f1439c5057809a036408350558186063a829c643047941462bb86d8874b01441d2479b819611fa3a8c79b0ea11dde3a987768e2f1f7438b504f80b202cc10f803100dd41360b580aa8e6306840e442058e6208127acc0651eb1412e133865ca09311742fc470b860227a2046c70b01193f967f28072a08f24141838910a05b09841404705811a1c143ee902ca08b011402f8ff1205d0c5633e8314a0871da43b8c7df0ee14106032825b015540fe1e08466a07b0a9c41c503b812e02a413e503788c240da81cc7f30db940de13586589fe711847f95035812e0a02819c02b00e540be21d8045066240ba818c045205f0ed41c8502d8efa11a2815cfe500dd40a622d8658a04f099c32c470f8e1e0232812c4b70a09408e0499021814a09e27b4c5511ed1407e1b485c4a03b1c1404647c98fca1f24336501b860e278280cc0a7014a1962383c093014a0a02374c007011a1c1c37447338f361cca80bc0a909054056026817902091d9e3e687668edb1d4c3b64ff384c219627f2cff30119047e16d808d1fca047a7b4c08d08da3da43825013a00e0c9a7ebc04f1fad40460b982d09f7319f47dc500f85ee09d4193500d85e20c04190500b8fe61d263f28748a0131e0c3a987028e031ccc3cd87008467031411982789feb018406282331fe9401e3e987588ddf1bbc3c1500584ba076a801c6a320031b443e887e50fc51cb63e2872c8de71bcc3c74fd784ba3f5a7dcc6850d451f4e3ea87d28e1b1c3404647938f261e943fc47898fca1e223a3c3211f721d1a7ffc68f0a7e1b827fec5fd1ea93fee143830905bd3fa60618fe89ff3115432c4ff784da19627edc09301323f6a398c08d0e0e1cc27f5c5c91fd51cae3e6872a821301340844103809a05dc15b81028e27011c046871302013d6e3f887468df71f7c37d47ef8dc21b447ad87ee9fc7169c3368fe30f513fd601c80849fe71c143ee86f89fe31db4377c08d0dde1c3a384c70901191dae3e6876a9fdf019c7f6c44f01553fae545864915111c4e38987cd0e113fa6030814d1fb51c6e3e0871a9fcf024c18b47198fbe1c627f2c7190e0f1f7c383410381b2040a7f1c7f10f8d3f760328fdc9fc31fcc3ddc7e50f753f7e062827c9fbb09941084fdb806e02127ecc04f04d23f5e0d081da9fab0b4c35f4fd3809e09a40d081dc9e8f1a1436f8f430d410c563428f4686270c5405283129fa3029c18b4fcf86da1d1629b84ba8deb1bd43a24fcd835606b433d4fcb81fe073c67a4fc989f23f1e30a86bc8de71bcc3ec4fc58a3e06042ab4fc38f9e1bde37b87ef1f831a143704fa19f421d1a7dfc26f06413eb60bd8fad062d3ef634c82d30d813eee7bd80269f731bdc3aa4fb78eaa1bdc3f78fb29f6b068c01c81c89f671a443704fb186460ab47d7c7550e7b1fc439e4fad815215227d5c17b06313ea63c487e50f3d1a9633e86a49f4f14b436c4fa581fe0ab2390c7210f171f543c547158de61c527d1c03d03913e863f887ce8de31bc43a082ac9f3f1e1c3c8c7f10f213e7617582ed0532083a7cdc0210046167203cc53b00f206340a94f998d2a137407f84ca9f2f098c1074f9589ee1b8c35e47a18aaa12163e987d50f4111ee23d809709093e4e2df86d709753e46348830705553e3e0068023070106960d281a305dd3e3617582ef00ca068c132820e9f133e2462383b3186d3e2e37186c49f133e1462583b718693e1e04b80a703213e161e483b118750e76028839c9f07176c2f1867a9f030a341514f7f813a028c0134f7d8da21eb43ea87e69ef706940d3867a9ef3014422b839c9eef14cc2194f758d2e1b0a7b9c0d901e9065e29984368327065c04981929ee313ec3624f6f8c861b627b6c6230c3a1a5c33d4f6b81920a027b4c7dd0ef915c62bc85710db13d9e2b3855f0db13d96228805107a20cd41cf4f638da20c843f187e50ead3d860e381bf004d3d7e34584f10d493d7629d86d89eb71fc43f04f5984ce08427abc1a904193d5633e86a30b4e3d4e3e887ab8fca1eaa7a8c6d10e721f143f44f4f8c863d3629986d89e9711c423c80aa9e9319f434285f50bf217ec3238f478d463d1636f8f438f9e3d063f887ee9e7f19f434484e30d493cf633a86710bea17bc13581da9e7719f434586a49e733ce417882f912413ce649a82f514593cde53682f713793cd617c82fb13493cce49a82f712013cc62488493004d0b7614382ff05e20b72350c67d0d41) (ReplayFast.packedGroup 6 0x184c2df51b18b8219dc15151af837216b28d6c06700c614bc28951ab81fe34428d4c09d011e120a8d3c09b234b00740ed51a3813a026403380630ce2152428b513da27a155a18dc09b01320c6a8d0c67703920a8a8cfc78f093d467629090c08cdb1e3c336519b8a7610ca8ccc7a5232f1f4435351958f1212828c9c06100ca45e63209178a32313d425d50c1a1821e12652c21d043232928c7c09d0132019c031918d8a92144a642cc850436371a8c5c58b0b4d437628d90dca3131e148c3c7d321c5437633e84e50fc21e143c790dca303019c031852b23013e9634a8fa4a30b122426b84a0a307006c00580f4a303123c28a517f8dae054a07bc0f7055945f611f917b8136023c1405179838609028bbc8e30c6e20ca8bac8d50c66238a8b9c68b22e51bc637887f4a2e70ab435286f50fb545c62418432a2df1bcc250516d8036026408550e5a1ca1e12881d103093d433633e90cca2d7098c0d481dca2d300ec04441af835e06c433d51678cf606c41775165834207728b1c549012612028b0c5650a91457e0668480a2bb032413c43938ba60e4a8adc05f088a1dba8acc1f71c31455e0b982e70265455634686dea2a714cc20d86d8a2a303248a7c16f0155453622f83a2a297096c113820d834608328a4c6091581451e30185fd157945167a986a2a2870bdc19151418b1616aa800c04120cd228689d80ab00c60bba43fd00110fe0d4c450500186aa0d3c4454d2d8cfa3cec17b90009a571e2c3de46678eee001a158cd2b1a5a173467942a98552199c158513f805610140384c658ba631921fbc6f90ec20fda89ec7a30fc144ee0328265015544e613481daa26f10a488451358082009a899c59922631a6c33d512f8b8a18fc320808aa25b112c2e58390a25705c4070810a8713115c1c451298c560bf4172c1fb05d10a0e18b82e520e108de11b80c5011109ee141809504f5449e1848f3b1e861b82892cf410db9448e0e78e0aa243245417c8a20a23f16242d3511d89121344250511b8912446a7f1c5891fc51fe63d187f8a23713447ff84a10f161fd288cc6e30a621b6288bc5310975445606d8132a22712ec33a85bea223123c7e7510f84ca0c62886c48f097543ee17890faa217031c2404389867a0e7a1bfc37f00220e22884c0c70111441e35e866f0b81441633b85c4a2071e3c3f051018dc61b62863c633218d43fe0969030a1fb1e243d585a50cd2127a87dc30105c143e629f84db0aad43de3ca87b90c5943d629e8fc0a1e70de42e250f185fa0baa877c52f21d543b639287e0a1d704b42884f9386e63e4a874c597004d439e3c787d90d4943963c584a0a1c71a1435250e184ca0c5a86fc35d0eca1dfa86ec7d30942199435250db830e156a86cc5970b2a009a861c51f2185435e3a987c6a1ab139425050d3891e143a868d0070645433e0c6818b0155433680086a0a1970a3417450c98346083a863c05f00ba42fa862c7d30f79430e02d805905f2060c0a050c18fa61a9285fc58b0c5942f603080c3015542ee2968514a1730cd41e9839ca16f00ec04350b58df61da2859c24b063e1c343a8830aa16302cc20480330fbd42be7438e8d078a3a0a743c3af07723a1a856c4550cad42ae0b880e1026542a632184348b07025c04a86588afb160c36a857ca14f036c0b481470265429605a8033081601ca073c13301ce143a851c0a908fd42862b986d8a13f05b40ca509d81b2426e0bb8104a13305ec2a4509787c61f8a84ac0cd04f9424e2298548a1230364082501581b2405213fc25f04fd0d061a0833f0cf5047e02e8251023d081602e825105b60812847c5710325423612f9086a1171fa41c0508985160a8a843c0cd0501421622e83a4a10710fc3b75081818a0a0283fc569032941f67d78320a09b0134826507b806e021283cc0a5031d41de12f8f6aa0eb032423f50738a6e1b62838c317063241be14982eea0db097c140506b81ea0374151506986560e3a833c7e90709419622e83a2833b08740ce5063881601c2830c3850c7e3dda82fc45107393f9e04a8fe6847308e436c4427818e05442138086a0ab0cd41c05045804a0e0a81fcf7b03911ca6136865a83131ca40c45033866a0e92818c28d05dd407619583909fcb11441d24f898ebe1b427c2c16d031d3cd619a83d507093cce3be84668fe316ec1c247ed82ee0422380c0c7084a02220cec031033a01bc38082028fd71b443af83228fd30cec19c867a8fcf05843b747e584da0c623f1c6bb0c410b3e0a69054858f0b1c33982ce8fbf01647f247dd888641123eac0bb207d1f362fd8f888f9710f481847c580b240ca3e1c3cb1f0916a633f85a88b5719fc2d5407380b201ca03ac05900e9080e02e82028243016c090412380b6048a1c8c04b072101be02c806e87eb017c1fa438f80960e3a1cac04b07290e4e025839283a301240e84101808e04021f9c05f07e50fde02f83f680e3016403844a38d02128a253c681094d129634084a489431a0425046a38cfa1a8a353c67d0d4d127e340849e8f7f3cd479945ad8cfe16b22d2c67f0b49169e33f85a68e831f543a047ad8faa1eb23d2c7e50f951cde3f287368e3f1f9438f46eb8f9a1baa3b7c7dd20391b9e3ee86e68ec31f743b7475f8ec21d7a3a7c7610e9d1cee3b0873a8e5f1d8439747278ec21c9a3d1c7a50f45)) (q (ReplayFast.packedGroup 6 0x4346bf4ce189063b0a66cc3af1d75231675a88b3875e3aa23f8c01900121fc2422c84507960e9c07d80a3013e140c2a48f1e90df04346c8486b8d0a1b72422c4ef00a2211461b83a710d521963218083086d211607d83b107660ea447386a70fa21e2442288b10a36129a422c84501f60ec423288a507520ed41d3886b10ca30b2435c0fb0a0521961bc8622908b03ec1d983b107520ed41d38c51204a30c2421c3011f8120fe19883f28ffb14ac36c4695809e2f7c5e381e5180503ee04f8091108a336434a86bb01f61ff40ca883f076a0ea425b8c0a907f1aec90347fd81420244028804f0ffa383c14091fa8ffb0e9c0508091009e006400483b507522f4460583850b760a049024393a44e303207dd22519b21a5435d80fb0c2a2124027804d072621ac43780ff039e33c21c9c09f01220654027804d0726485c0c380ff118a33c21c9c04f009a358c66e80ff1e5d03ee04f8091032a336434a86bb108a0144027804d00861ff4432883d1b02358c5d28cdd087a0a9c05d80fb01fe35f43f28d8b04ae3fc41c9478780a230341d98c168d2b336478e86950f0e03fc41f84f9245120fe34a878701fe361c0868cd9099e2114231805109fa0fa41a488431166489441f48b38912128c434c7890f3e20ea421d225108520ee28d85568f0f361c34a810d1e3a3364267884508c6014444388b309f20fa445483490a36155c7d484a68d2b3c7404f8091032a3364267884508c6014441d8ce110ca13e41f488690692485c34a84890f0e128a670c0a3013e0134670483b813e02440ca80a3009a20ec670c54919c1361e6c3804d013e028c2a48b849b0f48ac07f886b1166361c909522b813e02440ca80a3107615245d8483ba44a20ea78ec09f108a028c2a48f1ca35f18ec8d75229a44a20f2913c3b507823a9a85ad0b500e13c7602892271e3a0f3461c5227876a0ecc62a4d318c821b6266ccd87013e02440ca922719b20134698810d1b4d489e66c8d87189d3c7e0288c4f076a3c62723c489093d336666c8e4703d6044c0888f1ea44b1a6416992029e3f027c0488195014201341408cda9c8f33644228463013e0244028804d1c8e0b4c0ca8f1f16fe2dc41d8855310ca231430a83ec9e3f027c048819519b2028478f810f05422e740f282811745336604f8091009e01340ca8cd916ea043c5cf4cd9809e0134088811319b133962608ce49b6736cc0f88e009c07014402783b107962f5a6dac04f17b636d40f88e02a44307940f38c00908b361c4224d5d99d62f140868d5ca417013c0268bdd1d2733d40868d6699ef013c0268bb502223392422c84519ee3c8c905921d009e38fc05081eb1a0b421c7494cf7908a482c02692211a5e4874026804f19ee02840f590871a09231642181cf11894886422920b02224872747d0871d1d4876028804d189e2e142608c38a41722cc905886b2427027c0488187032a2ec2905c8b310d6482c04f8091009a061c0ca8ce0a417211443588b3013e02440ca81870222369a8d5ce3f098233da797c8b9039e210278fc0a3013e01347238f1f022215246884f1f8146027c2a48eca9c8f028c04f854918293916609810f16f121164228d878146027c2a44d35821a361a422c845244a211405180910d76391469a8483189134d669a810d241534d6028804d1a6a34a467083bb10c9391604f80910329211604f80a30a92489c0268e451c8e48749108845235622e2723c09f014615249138e47009a3c7c5c281ef1a693c7e04f80a30a92489c78f8c55013e028c2a48e470142024414092129e3f027c048810d032a482a723c09f0122013c0268bdf19ee04340ca8d689c8b028c0508051009e172432d8f1f1c8a38cc2e58e469e3f3cbc78e85cd1e3d3cbe2e785d31e5d489e35d83e31d8948968fb8ec4a4473ae42e98ed2a443028c0508051009e1a5c90fc6590bed4876050809f009e01341638699059a0a4c18b521b860e3ecc90cc32111131d7c3fd483b9086061c41d48659112061c43252179166061c435521588421b62909c1e903da0a845dc5211973e07b45d1520f81420244140520d83de07dc6b0520b809e35a45d881ef1b5548261138278915707c45d948699156061c434520780a201346868c0d021a3602902cbbb03ca2fda6e2c1eb03ce3712882c641038644141515203809e013414582cca403079c62551ff8b2617d28fec051181a079c6e951fb80a230348fcc1eb1cd947de051809109053e7e7cf8f989f6305740af8fb0a3eb3ebc19151f385260baa0b8c171020947c621d840307e60d6c3b9c7670ee547be22f839ea3db35e40f58d6aa3d7029c04b8194a3d3025c04a865ca3cf3f340ed51e5868a19ea8f1c091011e0cdc01f8026a3c3052488a473584061cd43e08650a3bf061c8eed0d10d4d476e3c58758a3b3433c8e651d7896e10da8eac10505a1474e02781dd003a02aa8e8c7d10f5616928e5c63923953f961f58fe507dd473e2c585a4a39b14d42c051cb86a218242d251c986a643f288dc51b2235471e36b8153006e02228d9c593236547163218083047d470e1b28377004d470631d82f7037209d411251bf860e450a8deceb118320ebc75e51bb97a238341d78e0ea37333f46fe82a71cd146de7298cb7043639d23c3c7870f22132a830c06700c2007c0059061085d46d62919184a367) (ReplayFast.packedGroup 6 0xb66708051108a0e9c050804d008600640048eb71a4e3c441e080bb1de61bac15085851bd200b436c85b71ed60e0c746840122a6190c21582491e16332421d88c48abb03f43ef44c98ba2001402884c9009e38c475b81e70ccd0746051809103a113262e883c50bee0014264855f10f60e9c05180a10122014423f855d168a42bc5b5cf6f04f92d16028804f03d6389a0cdc02b0335157604883a7014611fc2fb80050ba213242af887b08461b62264c87b074e028c04880511e320f141e58ef51e261574264487b8142014443d8b4516d6159c7474b6b80a2483c74583cb1d192d1605083b507722d142b3920f1d212d166828f2290f7013c43d83b5077207ac71f85671c7121ee028804f03d638cc2b38ce08ccf0a846f445d1800a01442e8866710f633841508bc1241e203a462c21f118a1f7a43dc66710f60a8444dc89b1789231607e88229137013c5ee920f03ca300243dc667009e0ec45ed82a11786483c0f28bfe90df3f0c7dc472b8032002469146eb8032002425c85330701199e0288c0d18260ec460845d18bee00142e8804d0ad2199c5bc8c13021e2e92333c3a701460244333847e8d2b30ec1d58c308ccf17dc00285d10dd60a8420085690ace157c1d380a1012201440268043002e1cac61b8b83175e2f146168157006a1b6469486430852310413e820f16d2110c60086950162199c3ef472b8542159c2af872b1ece01445e0804f17ae0284048864304fa203e0f28bfc8e570284048804f07562f545df86d90c8609f40f28bfa8dd7108c2fb80051ece174234ac04f0492091c5e646678436087c5db45d1a43a22fa2aec0190012108425c838089931b640e8c42308fd00162fb83a700a20064004886f000a15842ba856d0ae6305461c8bb103a231541d68d2f185d074635d81d11806364436c41d1809a2e140ab80bd0146024423f80d3185e1b64200804f17be09240288c390142010c00b8d290c8610a4621820f16d6110c5f880330337086c3ef40d3896e0742002c86f000a3054150920f0d2900162fb886f000a034c1d385650aba158c0cd83a9003200242e884c91a5e302a2e8c04f003200246978bd483a307446f544c989921b64048800903a230c435d86230c7e19042dc8089177e00c45b044c9809a1b640e88c3116fa2ea40ab80bf0d76102621e804308122fac02e824f0ede1be431180a301220064004863f0c8216e404483ff177e2d84614821d080a01ca204c0a1002e083c320862283a312dc6c9419b8bee158c2ae86d9000a21bc2fb8c1101a6312c35d83a71a3a001443785f71822034c62581d1096e30ac0268b81009e2f6c05180910032002407882a1010e2f0c5b38035033610241ff8c3e8813016419580430886102444e83f301f2199a245c12d23e5074635d83a70a01035643f889b06a222b2069c3a7003200241d983ad1856312425b83811b26158c6f5400590de17dc1d380510032002461a8c390ac600141df8d2f184d00164378051181a30ec35d85f7187215945d580bf009a2dfc0ab804f17ae2d1402188c50916230c3428fb90fa21f3c7a086e10dba095415384410e261c2400280d301aa1cac3e485d103a1122e4378051181a17dc61c8565175630ec35d83a70a02122c43d817f01e2203a245c86f00a2133c60685f7187215945d58c3b0d760e9c28084b7184e1a2435087cf1e821e44264848b00a2013c5eb86eb04ae1b72375c051009a2dfc07c80511872231405f86dd08821baa462c05100be016c619850b172d1bae028804d16fe055c0278bd7181a010c38482a1178200d40cd86ea90df17dc462886e9a53028c048841708fd23161d783c10692014402688c50ac215d4694810d1b3d2316028804f118a38bc6d1c2a103ce379a6cbc3a700a2013c1da83cd1d76383c3f891fc90df21bc2fb4d93803200241c2863f070134be25b8d23870a0e0431f8dea9a3f11fc68ec63f0c4521be1d38051009a006400a800910de12dc1c2838101ea18fc7ae85770ae6158c68e810d1a520ed46974d1d9b460ed46cf486f80a2013468f83b51dea34742b2886e9a3f348c77f8d1f0aca04346c94d238ac215d4691810d1b2d40961d38502989f15246274f2f8d4244943e745f78bee232a701c2a11bc53386028804f1c62380c7174845908a0f2c1e68f1a908b3c441e78f148bef152c2fb8845074e028c048805119c2120c61a4f1d875a30aa670cf1d108a17dc67083a70146024424182a117853c7e2c586330b4d3c760518091074e17dc4228483182133862fb83a7014602442418ce09c53164c2e04deb802a00247ae80f499c3211467084ef188d31362e9865b1899338642281b5074e03ec8128c2b075a312c6708bff1b22378e31186210b2617126c8c0a10122188c320827c99c3013c0f28bda8bef21141d385f719c236441d780fb204a028c048804f0906079c7144d9181460244028804f0906079c7174ce1874e33844228d91075e0a84051809100a2120c6f34d918bee0e9c07d9025108a36441508ce09b23028c04884831bc5361e2c485a48bef17dc1dc8ce1108a0e9c0518091009e120c71c82a103ce37aa2fbc4ef108a0e9c051809100a2120c78845f38bee19bc2f94ce1908a361c42283a7014602446708051108a0e9c05180910772120c75a4d87874e03ec0288505096e47dc4624d0b9a16))) (q (q (ReplayFast.packedGroup 6 0x3ee2747c25b05013a1e3e886a0900700144014e61800a220a701c67f1c0538fe0c1813e9c7306a413182149c67060c5474e038c66162c87b4deb89e2477a3b6c691224d047e0af811e840b057c10245fd8bfa1db26f3c32d23e1329690691ec990b32946424bb188a6458a3eec0bb0fb922d62318bb08e5700c439544c9877622d20cdc19b0991375629990609b6717f48a44da3816a418a6cfc16f22c1365e29891909a0b14bc6824c39835630e25a2c43b1689219629d88649b2705ac08241718c664502070c0e102e136461838fb28fcb05ec3f24d2f8a3644723e2c0af0f8934a63718f709a4f19f47af4427806e109a691c2631ead348620f82311a3b338468e80889a3f0ffc012834321d6084a68ec00f0022083c05483fe9a0b04b42894d01825a33ce288867905dd338604a8097041e00941ff4cc588ba42e2379c6f31e7d31560d081da911b13ec27b888d06aa2212626c4f70d81310e27a8c4298930d241f44c43891e445a61fc25d03c130e615981de985f06840ef4c29a18a1a92601c67905992fc614682ea97d7448417882f512512f9e75f8ed50c4e394a5edcbdb167218e45774bdb8c6a18cc5734bbf8d360e825d8c3b504911f3634d85930bdd00b601687cc908b0bbc1138f8c8f8700b462587c318a100b6016884495772afc8a38aba9753068c0e44b93891e14425c2c17522292e062cd802696fb1a147974b6b866a417a5a2c32d08060fca582c5df23dd23160d48f9681a736cc0f580d2913b1b4c7b5827b04b6090232ac1770631194e32980a90ca91fc626b84dd09c62c123c3c6390b491db6343858923a21a8a377c0a30142195a2fbc1e516e517460f28bbe8abf1b747a186a488d72f8460281e51791102631f8f5c872b104c23f424f8ae615b436c424984920f041e38f1484933bc41e68ef681a7079c6e44005874e028c04880050906015406980510492303460583a91821092606980550492001437785d0849301441248c27186a0efc61d4249916a30c41d48c4a800b015406985d1000a028404f8051009a010c2a588c5049e157c1ca8c2717562dfc2ba8165186a0b3c21f8b6300b202d42058f6b17fa092423543958bee0e9c04f804d072a2df45d48165098e15d482888b518560b3c44e8c3116c202d42048031177e16e43114395872a15d41d68bb30d7615cc2fb83a70db214f43c3439586560ea422480a30142027c0218b45175a059426382cf16ce3dac5ff87f10eda0e542e48c4c8fe3016412480b30e1d157e127805501a617440288c0d18162e941d485751821093e462805501a6174400283a700a2056c2af8c0d181611241d4832b182215b43f8824f16d62d72127c70301460244021801500b202c4019870f04aa093c23f8c0917ce10040388135026e455c5c947f180a230340268b79098e112405180a10eda0e542e485d30cb630622afc8c500aa034c2e88005074e01442fb855f184e2e0461d8051184e2e145b180330162056c0be853d176215cc3f84bb180a22d8c6138581186a1b4c205843711492e1635d817d0a7a2dac2c086d31c052dae2b98b6a970301441d383bf186a15cc5c08b6316d72dac36c4b8180a20efc61a857302b60e9c05880330fe31b6405180a101220144021801708fe10043218417041e30cc5f68445049e1f7c10d827d17f9157e2e880d300aa00142af87f096d7028c048842908fd2d160268b7d07522e0245ac3b31e3903561d380d48f0f1b4c36b87870b01227600a80090d761b8c27b8c31115203d41a9834f0a6a22d482e889c8fe30e9c0268b7d07520eb45c087f1170d231602a80d30ba20e9c028804f17ae2f445ea83a9075a2f6c5f087f18ada15cc35d86d90f0f028c0488d1e8e57087c03946ef8d7640920e8c5930b7d034e2e883a70032002406984b70701034e0e885d1074e12dc069446b8dde11aa069c0d30d721402282c1fd05b912ce37986a683a314141d384b30ba2028c048848303a24282282c5d1096e0e9c027872b0a0a304470983bb1d8e1fc40f38dd48a0b001439583a70966174429e83b50f0e231428285810d6a1402282cd930a0a1b62395c0510e563ad2462c01900120e0406985770a0b1ad4282472b80a2365c60644b3874e174425986d50e5522fe45f8c0d078a3a9a45fc3b90756302a2fbc015001214d429880f48ba3483c002804d0ba217dc1dc88bf118a07ac68148c5800a157c2fb48bf809e01342af8cf48bef0014028804f009a22fc71885f719e522fe90785d100a2013445f81eb1a0122fe002920f00a222fc2fb8e8c917f07ac2e8487b83d639c22e8c00500a201342e88c370abe2e0a375cc0103da31422e8c5d10009199e1db83c3184d1746028804d0ba22dfc2fbc4bf117d174625e88be8abf131c45f44c989923bcc1e78ef689930f141e38f1a83370ebc1dd83b91e0900b61dc83b507763c92002c3a7014217dc00285d110f600b41da83af077213240cd855f1ed616122afc3a7076a0ebc1dc84c910f6028c050809116d611fa264c6eb1e06157c77e419b8ba200b42fb800510f613241dc83af074e028c0508091009e013402180170db207447818d211c563a1c2b48d29017209246ca847f1df2055c20086430852110c1078cc503363982264c3b9076a013c71c81eb1d2100b62fb80050ba221ec02884c919c200b41e58da31d69) (ReplayFast.packedGroup 6 0x459c0fd84871a5734ac315525fa4be18dc31989ce8fef1fdc315c58b0c5549a68138f1895472a8c9515167a2ce4962551c12d25b619e417582fd05de23140fd8f8d252e125424786750ce2121c971852f1e3a13f47c082d3221e4b6404980a724d23d74241839d0a261adc2fa83f1005a2a8c550911b15592a8e96f8aa30a36139c250878d0f7242fc9684aa3954a3f8455152e3a5ba4a8e970867925454b86297812d21de145494f929ca54704b41778f8d25463e0494f82d3221d48ce57b868f24654b7e319925ea5bb04b496e82931f1a0b4c7c052dda5ba14bc096828d17e24a5c92c82ef1f1a443c01288c504ca06c47c080a724d205b432c86ad0d721adc28981531e3210747f252dd8a5e4b6436c52db825a42ec87783f9253e152296cc52f025a0a345f89297221e49a40b68513083e054a88ec7570e6e08824d7c4a5223a473a4d6c9ad135d4ac61a083a4a33f0d548cf528b84d6479a54ec4ef09ba2a7278ec12d051a3e347c08f1d0812496400b928b0d6e1b92555c4eb09ae2aaa78ec0f1051a04b4177852f1e3a1b9436c92a3253e4ac4957d2af03294a8e29785131a3e347467080a725013c765f8828d05de09947c68f8105a63c7418c8617012605b48e392a2a5af446c4e352d5a23629e27a2cf450d494b4e3c787d921c54b2e13a86d11ec61cec17e92cb04414b4658889d515161a0491752cf81960654966c0a709014b2e0fd90caa5931d5c80752c78b2a13fc7f2522f85ee061c91786d0a58b06d40fc52c3a2de1a9a945c28d0c7e4a8c09480ed252e4a2c2df85c106d23d82960c7d10f9e1eec7a09128a577052c36c4f1d851a2fc47c68f1d1f020b4c95d52bf918a4af615a82e8a577443c049816d238d443e177910f05d54ae61bb85c2a56f148457052b584ea486a959c6531ced4ac694f91c7255f025c2a450398f4a40e27cec3191f394ab622c83fe9e3b0bbc17582651e3949fe0d1927e8dcf1b9c3b1835ca557164c2e147a18f421a9278ecf1d041e4aa6007802507014a8e9518f8d0b814a9e2c99130a517165c2ca928aa54b2c4431b89bc896712cc25152a38cee165c92c52a184ea0c8294fc09924d14a7622c8548a2e30184033808f013a45c294dc06300264a3a795cf251b5215447955299a50e0ba294bc063003a496243dce1510f6304a94ac105058d430633e90c0a5270bdc6f552918da616fa7efc25b1fbd4a3e17582ed00ca4a1a946c06300ca0bb2945d287004e04a492c528989c613cc555528785320a6c01352858b2e06ca941c68b0d1227ca940c19502a549fe12d820ea4fb0cdc1ff527b8532165c33d5263a4c618d431b89b0a4f3119456151298b1a19248949154a4ef2d0c31b89d8a4eb49d431a8637136549d64eb863d15e149ce30886c2a433486436f52718c6e272a937c1d724db17d42f8926b88be0e72934c0a502f63e72875c63f21d5499e890830724312df629f84db16f9475634c829305d20bac462812502524752434c4d110d1499629f8fc4a4c72bbc31e89d4a4c3147c28e894ca4bf2ce431d89d49c7f147c71f525d860e3ffa92dc69b0b3619ea92ac6750ce2495292cc2ef05d6099410752579c2607ac608525583ae17e2929c11d05dd49467a986a0a49f00fc1c1524d8a3a25aa8c4c67d23113ede104824095c70a4c18682e892e32b8c4a8851d12e12b8e292851f15c52b6e7db832292972b6c28e851f12952b6e56d852512d143c608e90f0a4970c1c7b14fe18c9227347f09154a4930a4c34c867a9e3b3c7410752478f421a9a8a2c633228a473a922c9cd1fc248f2921c63b0f49467e8e787b1a33e1ec28a3c2f7228d3c762cb8f1ca48318e491fc355220548f6324868d0db948ee1aa90fca47306e47aa523783f642fa8fdd1fb0f6148d629f86dca1d314843ca4ffd8b121a1c7fe505185d61a9417e90510f9d3d7e2c686491ebd0dee2e385c106f643a27dfc2fd1f7d48ce29f87eea4631a6c166522f8ebe403a78dc53f1e35440e3409102985330a485f522d84ce0ba2680c52f1a0147961a191e4a45713542728b16935b18cc4d649cd8b1a192431449af939a18ec31c89ae939b273431e8ae4935b18dc31a89aca453121c250495d92ba1494567521d83061faa90bc3070645484e137823ca41b031c04352058f0e47f67a986a6a3f71e3c25351f7892e04c428851f1889e0ffa434c53f10d234ba8f7c293226547b619e845707fd477e3249154a3a33df42d351b38a6e104c88651918d2e17e28b1c181125d155e0538318890b155c24286a0a2c305fc8a3514985fe3be244cc0051131451e1838ef8a283096c10a512782fa0c8a809d0130d4942fe31990bea24b118c43251218d220c1c36f50d58fa21e2486a511d8f1e1ec287bc345066e16fa77acef50fe943ae1b791b2a1cf032c2414d2b9a561282850c6110b26418a0e8c61103a1418e34b85ee9cdf39bc6b785511ce541863248ac0a0bb192459747c38c922c3a016c02d0f8541467a08ffe8e0b03043825025a1ce129a7cbc0a503293dc624286a69ecf3f0c3524f5f871a17527abc58d0c9218ba797c301147d3c8e29f85569e3b068c2e24f1b9ffe1fe441d4f198bf217c430a839c9e2702840134f0b88e613ec2bd4f0386de171277fc371086d1fde3dc87f70dbd3be68688f3a9def07142e24ef58fa63ee2748c7a50fa2)) (q (ReplayFast.packedGroup 6 0x3f9c13f4da38066368a995c337004d4ca61328214a64f0b3484d82c8a5430bdc950532584d20772991d29d0a294c8633e91989ff70bc418083229d170bc47fd4e8587f610b25ffcbff1d0a0ebc745531f875a30da975c52f092e04ac975931da55a1452975c52f25d614441ff812b1efd4c6e0748f6093fb1a6c982867a93d727ac4fe49db8602276a98cc63d04494be60c3900e9b8b4be45dd8dc51b614a262789288a62f39f46ed82191cb54c5616680e581ca19ea989c3b3079a3032988c5c10b2a165c987c0e9004d4c361478291004d4c1614a930ca5c3013c05092e08e0300ec38052f9a60a4be2986c297004d3d163428f448abf1a142af49fd945e0c244fe530b9d3a154c6be53098a7a4baa983c2f12435402e18082f10dc2402c170530583e207945e8530385fe0bc477c4a6fa5ae29ba980cc1725ff39d40f58e18a5fb070c121519b8106466a97dc6790591406e180901a953b139c54e52f99bfa37145fb52f7807e4bdc1c049f194420c244f849eb860e0c044f552f785161fa23fac7410fe94bd629a910081bb037406f867aa5e705bc2a452f194f237f40f78bf6a5df14ec85452ed9582181456352eb8a5e143a974c3011cd14b9e1438f91839e3e42970c04d013e0c5c163519d80ee054a77ac4970a2129e60f681f717a1299633e84d5233921ae77a886a94a7294c27592e094a729942708a5294df29e453752d789da4b5a970c4d714a94b7e8778d05092a0ffa96ec68522893c7607881b125ba49a478e52dd83623c7494b92a38d0a48e278ecf1d254606c296cc45d07d949a62769268a5af138c53252a3899e088495192d5962a135c5944a7989ae29e2951c6e31f7926a627684f313514a7e27984ed154d4a5e27684e3136949a62718afaa47f48fc27484d5155d48fe55284df15f548ce52984df14c948ae20b86d89e3b06c40788f1d2455475691991d4a45748ac919c4eb09ae2ac2915caa709c22bf28eacaff09c22aa278ec1b1099e0884239828d04423c742be9051239704b48874f1d851a3c7411049bf937e135c4e3519f8b16472a86ec005102d3f060fd8fc09f8f04b428a4fc187e218b2695c09501260c6268fc335074130a62c58628836303c40d845ff8bfe2d0254dc0ff1a1d06c614681b0951b1a6c2f849c3836a3e224dcc68524d106c60d889b913863f04614852115dd270e7e08b10937304b47c682a305d60bbc132869f151a0c3c16a41b1851a06c23fbc355138506c654d89ad1f8e2c540d889d7164e2bc42448521137106c609682ef1a3e443c58a82ef118a07ec92c81b105d60bf47c682a30572459c24390dd1a561fdc290868f15b14376323864916822bcc2f885210bf6467a68fc2210a6a029c2a38d1f1a093f1e11085350c8a440254dca9b1f8d4146092929e9f8f04b47c682eb05de0994546830f1f130b541514f1d8316051c8874b3b8ee21dfa57bc6970dc613ec7e34a9b844214d488092d923aa0c341878a8da52e0884096925900f2005c05583f90a8a34124e1c353153526e65898a8d15e20bdc91f479388ee11bc05542218f26088478e8b2a84431e4c1108f1d13722cec27889c30a364b7a4e1c0f11e3a08843c989b916762c1c1468c2893730a347c489b92546146c3c98f1d21ba2bdc096868520a126e60788f1d0f263e2486e89c30c6e26e286ed22b09b62bda4e1cf890f263c7409682eb05fa43744e192d509b626e661489b8a1bb19f486e9232a5ab1e4c78e89c305ee136c6148a68938729cc17b89c29f1303c47c44793851a1e4a5c0c599170126ee92d80268f2703c44dd8793166126de09682ea8f271e4c34289bb25aa48e427689b6a5ab1e4c7e0c685025a14bc17582ef05fa07ec7e052d1804a07223c9c22113762cd2265c68f01fe36443c984caa4d318cc0dc9268a473162c31992389ecf1a147b351fda3fa169a8c3cfff230e1fd27e0c6a50fa21f3c3dd8f41217e3f041f8853d0a254a8e24792e0937703c47c492a313754ad617b92b4a31718cc8c552a38a361394614c685025a0bac17e86a50fa21f3c3c48f4109424a8c7e049bb9f12088409682eb05fa30a430589ba985304b417781fb05d60bf43428c290a7a182c4374c298a5e04b428984f107e230a291cc60b24713e267c482211e3a2cf27c4c2211f122cd288ed11d06413e269688f89044204b45f882fd25ad3e2611092dd0cfe146c110812d17e20bf47c492d4a5bb18ec31989d69f13061c7c452d184422c52951c53d090e43ba949c1b51f3934ae14682ef03f634aa7a9cf530d4d49a6305918b8d423d4e7a9918a9f130bdc7c491429f3b0b547c049bb962629ac94989ba95470d541a98a9884432a8c78e822116553c1e3ab8307064108865518221166119b633684a48f3302343cc85428b430b4c30a8f74844303c409692e10cf2496400782ef118a3e3495184950cea19c47ce863315463c7496e84fd070a3e04169910f04424b640538aab1eba409c93486b720ba3cb46f785a11e0d08864db8a6725a20a343ab82ef0e6e07ec0dc8220a5a326dc5338bf105fa4a827cec12d0c662a8c367828d17e24a5c17792591f1a0994462802503623e0407882d325ce4b8495192dd1f3a19c455580a724d2417496852e7936e0bdc53352e58a7a1fba971c29b24b14b7e0788b06844309d411052db85ee3e248df52d185de) (ReplayFast.packedGroup 6 0x1c6c035812091af08fc5e688dd0136027432e801d03c6235c9ef4bcd813a026c32c90a0972f01940318bed18662e5a46bc5cf11ad21b603080652655215e03380630ce2468c29485148623238c18b423f847e2374471823f0622173c300809b0132007442b831710da0c040ee8bd291af026c04e865b11ad214616d885110730c1c41c48d7813600740f1806717b201945e68be30b96235a5e6cbcd0c4e2f8a818c09d0136487a5dbc4b7070908fe47585fb047e1a5c04e809b234e487a11fc697013a026c04780610016019400e85fb05a61afc36986590502418c11f91a096ff1b4c11f48e380ca018c818486180c2019411d883311c607f443048d596b22edc10f8be4862323541888b7f11c930ce16d8c1c96ff01945f680671866189c9ee8c3c8623018c033809d013217ec34b83110d7e1b54371918c86230b4c34b809b003a17ec0ed85f50cee026c00e81db17ae018c5cb806517da026400d82ef02160c445bf8c1d05b640f246ac8dd0c0223529efcc3d0b9a2f5a9eec09d013619621bdc63f06f54f6e33982a2a7b318fc2df53d78c6a14943d25251a4a2473a94cd3d304124a629eac48f06ce445c2b98e84a7a7009c098928ea7a30fe42a2850e9def19041be8ef6a79f0904062808688331064063844f08fd12363b1835e800f12340034425884a42da868c68b21a14f362788b00a7971a6c16850f7a1ee0ffa9e4ce191a260a9c7514fbf847a3efc865521385e20bfc16e832103f6484a9e3c2f11ec506ae0ed81ab05454f160dc8f1ea78706d47c04b85a1762e1428753c1a1fa3a1a160c67b0bf23f34160515184120bba822c00f20890b0613482c103b5022e01b808a9c6b0a3c1514e2f8c82070c7144e078c8217026dcc53706f212ea656c46122a132460ba8cac88d711ac64881eb03ce3732648cdb903e2381a000ce2f1c6a38040008c90a77b01149de53bf817202f40608baca77b011c0258b7e96e305740aa8b708ee70cb41fa877306b9111e01c9108840b0b6c2238627040a061451553bb845609ea9dcc03f09754ede31f85c6a5f7106401b91089deb036c77a4a298ce24bea4fcca29061227e29dac26704294ece22883a28e8f0b7417f87469e5f15ec065857e9e1f1a0429187a49c6f3cbc53b4e2d9e1e38b42e58e369e1f173c2e68f0ea7634ec4302860b166d4ec659e860116814ebe3068b3ca34b469405553ad83d6325a722ce450226043468753aba756044c0868d02a7574eb45bb5373a756044c9b953ad821e30029d5cbc5021e2dca9d4c1e103ba0af47e64031805600c45e453a7866a0e7266bc15919ad4e96066847e96d70f445b553a38662110c1c853a18126029c23f539f889e49f29cec3f10a1d4e56006939485bf0a1c16f539b82ea04ca9ccc17902114e5e02e805b18e14e560118382a72719042df539192d6061c498538f8dc616129c6c5930c221702131c1a904c6076a9c5c457067a0e929c4c187030224aa3f1c3e10fc54df69be85150a22170c9c3c33725590abe0238049055d4e1613581e0a70713b429190c0a70310ec234513d8a3e44f28c3c4db230d4b4e96984a6a587122426a92c2a6ff1a1c32486dca6fb19d42888515068a4ab290bc2f9242d26fe94b89be8f2f150c09087190f2d466633e852505f24662885c41922154dee37184fb0d794bfe97892fea6f3174c2e68eba8de31a443788fb29fdb05a403180cb1fd91dd60b481328e670cc4221804b00be0574387877707e50fde321827a8407030423440018c4e0934223840507ee086c001800107ea080c399877487ef101410d86270182111c1fb8072a6ef3f340ef4c3998720e949588025057a077a9bac44306620e3a6bbcd771ae2131c66d4b938a562e4a9b9c10d19d54dc634786f11ffd4dbe4448ffa9a6b14743d24d119a2234d460a536d9d4a174c74d536b875e3c029b4c53f10813df67be8786a6cf013c02686770cde0b329b2cbd10ba630328b7d16f0d414d8e14382ff05554d86256867aa68f1a6c90152ef86e642ca71fc2f91c7d3c2e2998f0aa487020c9774c298c6630a27e3c52f1f8d18ae319862aa39f18cc8e750f38c7e43ca395c0b30e5504ae297812aa21b19049a350b38a5644326c9c0d91b250a6614c82e89f6305547d8443182b242ca217c4310dae10ba3fcc67f248515562aa87f90dc14d7e33f87a49f1f00fc7c780f4a6bb16641ce535b807e0e029acc1b50b59434686886a2a2a309848a85357968618d45794fc39f861a9a940c06300c24a029aac06100ce10d298fc19b185a4c7c628529b857219ea838c06300ca026404d907125354d4e2ca836b0b7d4d462e385c10b2a0e028dfc75f237d3c4e04d8f12a69f19dc33782caa69b14f42bf534b8d3617d29a4d0e102da05cc0a953478b2e06f42e04f97812a3e5a9a2ce0b03ce3022094c02702524a3a9a1cded18a2079c7205341828e4cfe5f8816d221d4ce60a980e926714cf61459132a46707f487d44e9a46613542748a54a67707ec08e82e0a673018c013533782da3f9c0ca532b990a393464c821f1b794a060478099250136fe033932a995b05ec1754c899912393c656821d1b95327e17f82de9913322410c821f193d3226644821b1b7d2606183830113014cd68498512a667023c04d8278a66303240ca412b82563bd2997c25b04214cb615c82ea84ff)))) (q (q (q (ReplayFast.packedGroup 6 0x1ca6825872905d126ee145933d1375407686c81c31c6d3fc601b920c9ab3030c043c037010d2aee1a083a093e7125c24a8f608c134c3433d4603a03627ca2ffcabb0bfe18243018b368bff17fc59e4d57804a084a5cfc4e521992e765ce8b9f1746079c6b04b9f83e207945cf4b9d9ab22e740f58d5691af235c2258ff09c93008400681c89b7743642e1485990b239246f881e718b1216642c8be303ea36ea71dd2011c753f5617f817f21a13ede1aa87869f43164c30992b88f6705fc191875f0a4a1b42397c17f23b9045635381150e2a1f620fcc60b037218ec13a85a723fa1ecc3af872f201e044c0fc4e539d46394c16d8d4e9b83015460b4aff8a4643923f8c7f115fe13b42788af4995f13b49e64ca380ce11648a742199b8232bc645821919452bfe3f88aff1635065e239819695ff1fc42738afe9ed33e1c2a44e67814a077261bca65078230da728c0e10595393e321847e9a7b013c69e4e4588ba42624f1ce4513c537de1498df69c6f19042e24e2d8cde19c47c94e21855a12fc7d94e0186120a1c07f84e322e537e618392a09bef43bc7e38c91253937b67b0836b0c7e0fec21a4dcd83763eda042c0c701093236321919a8e3b19dc33782c882cf10fc0b3876e80e302f46464003887e02d420281210e3a1c6c3bb86ff07e6000c0384dc19b82394410e8dcc9b83087c10d8dc09b6702fc8414daf8a5a10da55dcabb1b662b1a20ec41d22d134f60d08b949a173f340ee4ca584b64822646c24d0e11318e21e83a920392d7e19a8b5e98bb056c8ad4c3387fe14b42884c1f85d608522f6c5e90bda19ea5dac15b17692fb61ec905e97d30a5492a925a97cb0ea4834474785e21d1a5ecc1af04292f36064904c87eb10ec19683f481cb038c0724bb5887e3da25cbc15904961dba5cac7e922691cd6060846c84a7094c39a4b7f88264e7a5afc3d5160929965328c2d076a3bf2532c3a9075e311a512c1a1211127e615189f7807a03d24faca7b09ca29a24f3c1f703e237b24f2c9e513ee0c2451349e5860e0c044f2498393f20c1c18089e6930326044c18309130d278e6c289db974a044466e495393ea0c2451248f191e2087410c8c6291e3317410d8ce891bb342c605477388061dca46bc32b225923562019380918f402423448bb85de05cc174487190e222ec5ad81ed16ad22ee0f781f7191921c665793ad16d921b6978930090c332949088bb290b307a40f78bca909f213c6ab81ef1739213e0fa81e9173d2136180830713c511ae8c780aa847f11ac427823f109a11ac427823f1771215e42b895309d624f242bc4e109ae24ea428c30713b5213e23581f303ea07a45e7484d83da2ed2423c2f905e2244a09dc13b238120ae17b82f911e1209e1da83a91861208600780250709205639c822289ab1a2453240138912135425040018002004a188c63f062104fe3f08725027d0b7679d8fa105b90c4629b837926a907fe368875f1ff5000600d800b230203d400f800b000241c48d6853d230205f440a81ff10f221341888d911ece1fec8df929683ff2054297809b013207fc00f800b20e20c5c8d6856500c6019c28a86790ce2006c082918105960a847b5886100020194410882703ee2fba413c09b01320c5c94b886d09c638da410c099003604140328e4f19f604445f2481580c6019c29785150136026400f800b20e20c5c33c86710036041404e806100ca196440a82cb05423dac11d4815a32619d433880010d3e026c00e85fb03b617c49d841ff8a5e463a009d1810026018400f801b0016007407a852f267100064758001013a007c0ff83a484f31b5494041ff813a007c000839d0d2e211c04d808f00c2019400e85fb104213e441386d70daa1afc16981db0542090413c8815047e07fa413c8471042018404c801b011e065427c8013003e002c00e933901e9208634b809d0132019c03185fb0d7a152436a8512902b205441588271042061c43448478002027400f88eb073a2bdc1d248398a521b6232ec6431eb9195e33986770bdd10460368410863735f40868d0886230c0441c42498bf60eec1244001800217ec475831b06221a6404d808f00c20194169828116fe1afa188c31b013a026c047800b003a17ec13c828b05a60a8c18881c903ba19643e6431b91c6026c04c81f70026027404791a50bf60c6c29e88570cae40c44238871260e216232bc5fb0c0e215c04e80990a924dec44b431b83ee07bc0098099013a023c04d91a500ce007403185fb0636145c2898f3d0a52197432b917b1c12172c7004657917614fc463431b8136026418c806500c637e471088511a790c462fd92fe847f07bc0fb81f51b5d01ae04d80990621000618d917b00d608fc2fd88eb0d3200043718fd4800317ec34c809d0136195c000884f0daa3f52427c63f109d000600e809b03ba0274047848111ba00043ff8be2909f45c41b793548003019442780671c5a01842e685cb0001213e42785cd0b9637da427ce670b9e37ea3ffc5cf18791cce032806320dd0c6e035823f0bf64f743e6406b80d64ccc8c9823e80d701ac471831a83ff0184032808d91aa02345aa821916b5023610d821d177101ae033806100ae019403188d70ffe213c472887d251a45b44318b9705fe2e545f48b5f183e2fe45bd81ff040202cc221833102ba0344399808d0dd2) (ReplayFast.packedGroup 6 0x1344f1888311bb12dc2804883809a237243fc26f000a375c13a81c3102d03ee91280fa8b2316446e940fb81f6504206ac87f01aa220a07dc87501f61854050809f0632013c42488d9060e448a07dc8750142027c048804f009a0c64a088d29119603ec9b48195030e463418d82a719b9504600288929baf013c6e245918ba6375a2c7c58f0b214dae027804d05aa0a2c9e5528b83ca3c560f88bdc98773b7c68c49038d121a2c42048b585e60bd44814827904e312c9b58f14890b14fc24246578cee19cc33c85f52516195a413c8b5104e30ea889c61706e613e435e86d30daa444aa07c6bd0cde170aa06c66f0ce213e47c9540b8a46004aa04c0dd09622ceaa03c4050f893c9e79393af8c16183c55e4f27a75e2b1a6d5cdab0aa63c9a858c385070218fc7144c7b80b2017c63d4c5d8aa231720abc1572161501631383f4a01309d44ec407388761014233900900e54ae602e805900be3272774c309145939e673e84c11cf13b7e76f84c7097e3b7276fcedf09823ba2915d2b91ce1105620a922a891b1dbc2465403897a3432a00c67b27ff125c24a8026a7fb0d0c99e53fb8c86065a9fcc60b16554ae673684c119f9410e543860b151d11b6220846c9a7336b46d085d31ad5335e84380a92085334e2c2816f0af52e262798a3096e32cac29f8b1e96df025c95c416396e22e240ab8b6e82ab05540ae815702c634e20aaccd302aa057c66f4cd399ae334a9f3d05d16613f766918fdd05912b869f3894f0a3e2b82801c67d20053cce22d83fe8fcf016c3f34c5d887602fc62e8f32a243024c05384829e873cec7a191209cc73c2473186271df54fde9fb93f91b4933e6023804919f14fe62a68f2aa7ef153c79553798a4a148449d46198bfe1864766495d9daa4de470c495192ba148c2908950a6eb123c24b80f48e0b1104382529ba60a4a6a8fdc5290a8a144a876c3611d09410e066848295734a2426e8ab89937017402c8c9a8887110c82193749c7f38fc28f90ec9a2f14841aa91fb1f6d04fe17c813e95674a2455984ef1635274625e84bf1a2d26ce4d98ae90c7a27424d9c63b0c7226ca9fac63b0c7226c29f9d06f0bf14fc66dc867521e53ebe7d7832285c307ec17053ef85fe41f497350078602401a9f6cb110c6a2b329f5c5931c6d4fa6030823aa00f0c8c8038fb8a08f07748b5825d04753cd602085bb1e692b6e1838ada920f411c1808309120d1f7e202843b0fbd3cbe797818f0afd4d360be934ca43b147c90e53e78a3a14944b753e5850208ea9f1c2ff05bd4f8611d916b047d3c4678890e2a7bf28543198a1884ab2a1c3198a8a84a309541288df2a73f4e7c53f817f12d94f766048dd103e2079c7348c3f1c1538ce59a8e3312fd094e2268252a7a30c047b34cfb99f61452906c639241944b60c3912ca46b1a3c91a48278766209a83fc16f20fd080e2208202a4b7008492d4f1d8b3e3c720d8c59f0361456627a9110907f07ac8ac4443888620fa1fac40307e92f9621e8be49fbf190c7d3422984523f7a7dac22d1f694e5e29493d0a217113c885531588b6409a785c6e31e15434e29590d29ab305346ac442580b24e5a063c0c708494bae14b93149e331a5c78c4431817a10c292dc00d25d53a162968e84a3ab4a7c8ea4fbb852a496a779c54d1d393bc606190b6967700f47dd4445888a100c2a88b4516761f521cac44f072930de13390c8980719c46014a65986e29941dc83b1075630aa61bcc371de20f141de8c349de33bc41e58c26986f30dc779439387263ad29e6c5330c7e11cc9e0c36f08594eb613481e0a73f06040c38932a70314741aa84e527813dc62788f711f8944b67fd900722594ce617f92548dcf197411045918b1216443734b0587b62c12995c697214247fc714826b18a94c2e34484e50a361a943e8878900254c1e1f7903307d94bfe27c9110a573024c2a44f6982de3da281bc59323fe40dc2f7483b830e139c41d529d83ae06ca92ac2871f49439634090e4a4771eac2c385a4a43f13d4977521182fe3fea906c52124752bfe3408afe9d2319f474840f981fa03e43744a9b89c62a6a904d1db1ff51bce29186f3002548060bf8f3f1e23401c7fd4c37986e3c428dfc48f207f00f481f51a79e5e11fc2bd4e558f561e242d386cb230932e672a8cb9043639da8d1cb410c922d0a18dc31b18113d466c58d15021a3062673c52d0c7e0fec1b4843495eb056c0ac8fc295570bec03685251ea20892550c67f0d022a8254eca9d15562a7c2708af4976f00fc5db48f199ce23c463051a1a6163a7a8cdc12d24b1342e16582cd04d2342a8c6cd6319e204345e8517184c6432c177826902e60c628b6c3131cd145a61699088a2b716dc30e514f81fe342289ac2a30ce61b02257c4af0db13e2e27b8f8a9f5f3ebc1554f1b850e1f22268c4d11e3504660238045023144b627890e291af012c46b50b58e3a17c25d0c3011ffd2a8e5518aa706a22b32057c0b1015e2e825b4c10d021e2da2841c5e1270924461b793b691db244447782f111d9244617b82f3122141e617d82f9133941c617d82f5132533ee09981750a1d339e03488f119ce087c67d502f816a00ac85a902ea0df0d041ce5069801e008407a5067812a41e2826c021004a4aa41bd8384a09703b40748b80a07b00fc8335031806e054a4d7c355135d)) (q (ReplayFast.packedGroup 6 0x26ee00289ba982b00146f64c03800a3fba5cac00517292f7e002929893fb00144fe4bcf800a4f4a5e3c00521b111ae002846a978700148d24bb9800a3fb25c8c005195904a60028128971b00149884b8b800a36fa5abc00526352ae6002930c8f2700143c94ab3800a4c12554c005250d2a36002928e86f700141bd49db800a470a4cac005208124e6002913a9143001445048e7800a42f246fc005219d23660028f608157001405548d1800a3d2a013c005004d22e60028f309163001479e48af85f222960bf83268f670be43d9489b8c662b0a415c82b124a0bec4ca48998c7626aa449cf6f1e39221e1aa893890eb0bc417a892490bb148c29089388e2f06d478f45278a46146c49f40e781ce144a090c28727c60bfc8b98fb10646034409c81210e2e149a3d8d1030cca43023c3c28b20dd03ee290835501f6198c33287b10f0d21569068e868ab70d24892855a8fef13b43fb4841850a0a8a418c58b1585202e32180830481200e34590028fef48348cb474595521fdc55f471981da1c42389cab915650d0e104853b01061c4c19c834321511c4e00280df004d1c460028d0121de08249ff46ef82d2051c0c745f786ce1d122b4c00501da4c3a1c0c0c91d1d0d6e0eb8a8c81cb0394082419598ca317a080c32b06b5028e0e186412361028675b8e150ba63b3a04fc623047d02462448f1a80a31eac9ac404f87fe434a026cba5182a15446084043898e313a00cc63f2781005e3439002802b18046c3400989ae391a002c015110e010c35d88e7002a221c02186bb002e4dac17e84cf0bf6001443a86a70fa21f6c3af92a10012477417c88311126221c0218017099e17ec1f183e10c2623444058865114a483407888b0801321d400a888700861aec00b936b05fa17ec26786a70fb61d7c950883110ea05fc4058019110e010c43a817f00120f8c1f088650146005c00a804d07fe19d435d936b0142027c7e38316809b010c00b8887002a1aec9b582fd05aa1a6c028804f1e91002605080910502005c00a888700861aec00c80090c46200c2c981c301e2208c1c08e36802f2364443801500861aec30d87e3002a221c02186bb05aa0a2c26785fb009e013447386a70f9e3d0415088df002e38dc33782d105fa477a00bc8870bf621d400a80430d76239c26786a70fb61d7c05080171062083c13a92a105fa432c806885c808700541508043113604040f5920f115d040602180a1009e482c6db8f6b10823812021c0a113b622647b58043115e07ac0f88cf6808702844ed88991ed6013c026804316ee17dc5ba40438142276c04f88991ed602440c7814d028e04d40ca887500a2013c0218101179e2f5c5c68b5719ee09dc139805b02ba413c37c876f087a21542b48db4820302844ed809f1ed602440c78147026a5044443801500a21bbc0f28bfd1722130408082a5039e0b5430a88b8820303440ae81010e221c6409046ef8142276c04f88991ed60054048818f028e0654a08888710ea01445e08bb91716130413b827300b6057406886ef05aa0a943898449087a2f1c2b48bc28ddf01445e0861511b21bbc2e98bca93b70054150920f009e0134481cb9d2756044c0879373119707945ba419590ea027c048804f119606540c38899241e2e72461cba319b604446ba48af809e22bc0888dcb03ce3812457c04f009a33a4456c1e719dd22a60468c89022223c244cc2a10029223e427888b9abe2ecc0f38d6a910f005402780a10122220e14082a1047d21fe70481e7180d2156028804f17be11245eb48499dde38942e78ee29083013c945483d9dbe346a41bc3492165208e041881d8c86090a404c64125e9200618384d081f718e49c040d58c7216247be401581aa013440480fb002a200400480f513c6133c43a8f67009e013417e82c727a20c1c41b8817851a26da404c04d01aa028c050809f10120c6418d86590db63d42404c53d002a200400480f5009a013c60190ef25c103ee07d88e681ab03ec47380d5054a027c048818f028e05f4400887501420c645f8880901fe22a442a84ed1e21035604f8091031e051c0a681950a6a05f440080d510ea013c0268849058e300c901934721120bf4341881709da138c454481780321a943e887db0f121d7c19191430d9a1b3c40b84a700260d2441185150a224fec9564817836a22bc40e8ffd038622b2404c04d060e3422400c09f01222004078818e9003035407d88750146027c02689e3240e13d407888cb030e337440088c3098e15246884801809a232c0c38cdd13c6133c903804f231a028c40b8801058e480c17e86830d4a42643ed8d110ebe131c19182f91011200648186a50fb21e8c4208801098e3f1240bc0ff054e202417c8ef881ab03ec43a804f009a001444c80d510fe03c440182f902fe463466e89db102e20f41538ef890ff013428089e281ab21fc07d889910ea027c0488195031e03c40be80051cc213b440b883d01aa451c86e40d58692441406a86430ae2219240bc005009e0134163936705fa220c36682f7102e4d1c84481c3111e06d47fe888a91070014028804f064647743ac85fb0fa64d2c3528687111d21fe43f80fb1106226404f8091003200240c780f11cc20e1427685011d5521fe07d8883013e02440c780f110ea03ec441804d000a0284028887f110e14047b5922a9107) (ReplayFast.packedGroup 6 0x3d1434f80010bf61a6c71686d30dae4a9c3c380e503ae27cc2c980011f4234023c3c5fb0d3614043c392250af6117481b4e2d8d363d142fd8e29037e0a2c0008593250d331617e92a081cb164c34d91ff0be20e6c0724aaba5562aac1ee8e290dae1b4c9558585198a1602555ce290dae1b4c95585850afe0f4481b449f8c824bf214bc29723863d142fd849f099e433c1b98e2d07de0fac228828b2561127e14b91c31e8a127c1b98d0b05423d1424f829723860dcc68581c30bf62b2c93180f1036a19f4823860514f225ec4e98aab15d9411e7a2828b093e0a5c8e183731a1606fc07580f122d6077499282e9014a02a409985491725342e00085fb0b862c062ca914695974f64427c66f0cee19d468580d9020a02940bb91d8893f0a5c7a2849f0386181459789d30d0a2a2413a82f72151127e24f82970bf62b2c302823f165e2a2412f8f6b030e213a565cf45052e470c5658377093e17ec512828b0bf619048868e0715ba19bc06c82d095973d1424f85fb0b8e1904512c27b047d127e14b8acb03420774054849f23861a7c2fd8a2495970a5c8b58acb23863d1400085fb1222422415a8b0106ee432c8718641221a411c5c681dd012a42da871c5fb2386244493191890c0a292c1788a88a1b7077412e823c96030a5c2fd91c3093e1a7c9454a2589fe4c1a24fca250542127a565c605161e146c597449f852e118c8b591c31e8a17ec488922f1596482c1a4837707ba07749d4910d090e442484a8c8921c61f443ec87890f46127c58090db1331289614b91c31e8a4a641b7920b144a077284ac25d21294a6614b91c31e8a1a7c2fd922f0342077404a80a909024b1c9ec528f967e18dc4e9522f9222170c2cb81dd241702540548480a387183c3028ac0852f3d148e1922f251e17ec2c983730b861a6c1f4839b07324a642f880e50cf20a5c9055299a45e3d149478373238617ec1f483990b26170c00081d7038e413a947c69f1e8a470c91784ff00024a3c1bb83651566164c34d85fb07da0e6c94c85f101cb1a6c80c8ff701ca4f2a94cc69b1e8a164c917928f06ee00041b281d701ba009a947d1c3245e1a7c2fd928b89fe0fba662ccc5206d48be7a28001051648bc93781bf038e22e4953522f85163d142c9869b000217ec91781bf250f071c680526f8b261a6c00085fb25560df41b5926f209d48be2c9869b0b824aac31f92f6a417000459d47878d361e1c905522b8b260df4827520b8f9a483c8ff51c38bf63d1491285930002482c87584810b061f341cc83d10b86470c46c522588a211543e6520f83b21962905c5930d3600042fd847b0c7e4f647148369240f037446c520381b60baa8fac5fb26a600042df86750cde2cea8eec5c7007e4d4256ec0010bf6276c5e385be95972b743028aca95bb2c04290860515b947662cb81dd0e392c063028b00a387164c34d80dca34b4e2c217519782fe4e428b9c0010bf6171c1b4837aa28f165c7be514384ba4ea289ec10505953e6e7cd80dca2770bdc17c88faa24b14848604af989da138c57c5123933e0bcc5134acb8a36147456550f58c7218cc57550dd83020bec89e4fef85fa43d269ac6391a6923b64768fef05ea0bec4c341c9804a00440e450d99726116485e50cf8c0a32ba85ec48f0a5633ee67d80db0a2942d6247867aa153061c80950a3806e0902827c8b913f9413617c93d6a0970c34825430f852604bc18782eaa0970c3c0554775892a125c1ff87750a2541060708bf082eb15240ba85149ca30a4c72882eaa03b17cc2f8845d26b93fbe17c88ec9fdb47ac1ff4fc788a241ba7a2c60b0d3e3d149d84fb18c7a2aaa7a2cf45163e00044bb86f31612123c99e8f999f763df607980eb004d3d9e13a900c95ff122457f4f618d36097c13090b49e8b1a7c9d88b1f150e3cfc3ed875f09c600047a2848b05fa3d9c950853d0e32273a7a2ca870d3600042fd8a4906023d14323828b01da313c1ad8d009ea70a4c17580e105a13d460eb934a9e970bf42454f4986023d1279eccf713753cc606c82cc94a34d2c1cd86588abf14fc26d855e924b24942928a509e230be47874a91935648e4561476d81b603d2293c5270eda24ea42ec85d26f22a4254bca970a4a2512771c263047d27b652d8f27140227b47dc87db0ebe251c76fc17f242d27b655e89ed11c603c454f91d503612a7e096828d102e1c643f7c17b221d1e663f5934d0fdd1db6293851f153d19362998584830b13b4700876d1e863c440ad844d0c9a06143cc4e8f810614ec0a949ed93da2b1a16fc0ff050e0c2416f8fa49d0f03fc9b842df8e7e1bc43a4853d05be04745c94a1d8dca3d724f6ca0114623804558489991322af2428c85113da21441848a1c9cc33464610810d1b19391e0d782129c4b18ec91748f188ba41ba046c8f102220232704cf990cd63e92315c7a90ea618aa6f6d3c31ea5375e13d8d6e90eb02548514847908e21d450e4dd3812e029c0c74abfa2121612556cabf09c62ab2549c4e3152536fe9d58d749b770bfc0c391f524a936d60fe87469b0f08f484082409ad703941684d1b8cea19e49f94005800a5022680c005280133de00293fe9677001459d4cdd800a4a6a66dc0051b7527ce00289f2995b001480e4ca3800a328a632c0052099317e00291d8970300145c04c4f800a412a304c0050c11))) (q (q (ReplayFast.packedGroup 6 0x28844d18a22812319f4484899b0122261a4c6c8ed13c203c435087cf0e7a1f4493786cf05ee0bc4484898d134712248ca48f785ee0be427188f6924f266417d892891e723cc49382fb132d23ce17b82f911e523fe47f89a305f624ca47fc2f705f223fa4f0c6890d164a0c17889e0a38729841788a32945728e41788a6a923f247c51582f51265452651d82f114d9448e3388d1a923f0be4178891ea1b3004c4a6885512b13bd61b081968fdf03d401180db1dea1fbc5ef4ac9868e19c42fa4a0386a60d4450180ff159143567708c23075e3b6a823d0bd07fe029c88a90d88fe31fc47665043a76a17ca1c3c7e9007e0e1a81bc45508fd409633d87e909624d6a7e2ca0d1b2d048628f85250241127633e858b228a12743764f3f860e1cba704c9fb13d20c043974e019426146c5054d2794da4e0c49a49b5950e2c247888976921326644c5933913691eb6009834906da1eb4484894b0d16451456fd2612386149456f4a0d86c63df23d6c67d0f0a400c3d686630d121a2c2d28a0c827345cc9f182ff229204e492a88f699d70e2c25d4a6f8a6e0db47e79355071712447be4013802603942fd869f05aa028c1c587bf01ca1a7c516828d1f3a04b47c6495b8d9e40923c8c95b05f229b2352c2f714dd183e4ca82e880271e44342838b0d9e183c35280f100251a96072930f25c24dac79f87d10fb21e2438a940b26d213d482b8a27261e03fc27182a1022e07d46754013a6d213b435287d10f12004c9b54a9b92b646144b24a2789ea246e82b8a9a8f231e4498749119222246c17c8a268f23182c9fc8d270f9e1e449b587d90f461cf427880011c0229247e292e10442205c38c82fd0a7a3822809d2290cf53f961108a2c9f2729cc0098a68989308848914ad392d20be453d491185e20bd449747b192c21494569438b8f6203c41c54605953629da26ac8e1218e234a266c911094d0e2e3029369261e0e2c9fc851b1a4e4354244936a87174dac276930f0c1e3cec3e787910fa21e2434585fb091203fc266838b09aa11cc62484a289ab2f6c26a93708c0b0394342860f0c0a43ac2fd8fe51c5e4c4c35290c10fb61d7c7c98521141629b46fc89bc9f27281c4d88df914c52446251852109122b5a302d04725ee1a2c27687b10c1e00042fd8fe521821484302836f27b224442ca8b569a17009419f88b08c0b181457647b1a02640dc30783731a1606fc0e380011172365c3d880e50bf63e4c97e84cf1fca43023d8cae10c7e1ec27c9cf930b2a3df281bd0131fca183c342903712b64c4427690eb244a430281bc68520263f9481b9383208d40de8098fe50c1e43ac989922523113f9630785fb20863f9481b81c31221410e8758e2f24c5404e970901320864d4430785fb0cfa4dac79f87d127ae4dc4239934ca6e3182c573536b8c162c7a821d30f27f213c469387d90c161e8c7e2cb711f89404e342869f20864b849b484ed0d4a1f640bf8715023607dc80953698c162c229b3c90f12fa240449a850512413e860e38fa0a6a3182c59c534d89ea0db41f75347841206ca98dc013163d4c4e27184ed15f94b863058976a44b489497053118c0a25ea97bc0e525ed4c3e072860b14294c362718a10a617255c0098960a60b4c144ad851f16054c1628d852312dd4bf6344868b14214bde3028a168243284c540812114894b8e684811118114b86566852512b54b4e86588bb063147660978514a247476489152c794f6146c534513ba3da2dfc1f54f07a2763c1c49749a1a7160fa2498c9a111fa0bdc49849a185f20bec4d052b782624b8a926c28d225147d615180ed157128169858a229213242428f8525140927de985892a92170a8c72489f68b5719a42d549099212147448551c3a4c225b2307c60f238520ae292924c8f6303ac8fa460f81ca1a7c2fd860f0f6238bc4f647b1905603c43d8482b8bf61ec430780e50d3e27b456e882b186b2a6429289469057183c4158c350d1648bc860860f2457138c5584c358c1e48aa613c64320e52b762c98adc89930dac1478f7c849309242648c27077e30d294dd31318220eec75a52999d6e0eec609528b81b6443a783c2fb133d1ec62fd93af1c5e1ec43078aa68f634ebc2c9860f1e0e1ec42768a5b245e03949458a0113562a642908d2ca51700042fd90db16ad1ec630793af01ca17ec9558e290c7e4aa41a4922f09da1ec2783c60f245e03944158a5b140226ac4a38f0f04ea3c1a3d8c7b125a6148457789b1140e298c8b98a35250f04b414692588f631efc91287b0945b28b417882f7132128b64d282f3145949be4c282f313d148be5618637135548ae0728a00a44b148c290894ea3b30bc417b898ea2e707f416e5147970217c2871cdd30af9436e1b493d8a19f090411e80c5010d42de8b590daa153037407a50478c0a2c3a81bc605251d3f963028b3f0c6a2bb27a2c63f22e52be61b5922a95bb0de49ec4787852644a214bc2971606147456642978a364ada072cf450bf60a5c3c380e523860dcc27a8d9709223f92072cf450f0e164c00085fb05164a9c24880f30926413c46c81d701ca49ba3c3cf450f0e2b74318863f0c8218145878b2313a62bb426a82f715112b763c391c31e8a00042fd86850c0a2c3c5918af90d4a1f443c4940b12f603b45c681bf01d22b72716c9cd0a7a4e723c3c28b052e) (ReplayFast.packedGroup 6 0xcba08cc11709aa04e400380130d161a843ed875f0d3e0b540d293030c0a312434586a10fb61d7c0d287d10e3e14143df8ef906060c1419387d90e2a046434f82d5032636246c2848d0a0518168078990891b12642cf83a706e60f8c1ed8d7f1b064efc5d28d81005e10f4195848c8a0b2334861880c822f04e426a87bf00261a2c35087d90e2a24d44da90d91502349c34f82d50a0a296c02a8a7701fe045a282c4f520ae181226ac139000e1a7c16a8185830a0abe0e1898d220906960bf8f60830b464c0e1910509920a8a09cc01301e204e40c2827b000e1a7c16a82af034a184c2808e7112360cbe13a89c4855f415c73a8d1304ea03fc4e241a582720614009868b0d421f443a4827b000e1f3c7a087bb0d3e0b54157863704ea34b40d28504855f20cc4e289d3133603fc0e780250046077c0838cf0834b03fc0c4d05719f9061609c80f1000e004c34586a10fb61d7c3e887890e921a7c16a86412326070c882899b1f02484c1a48369099a28ea09cc0f1000e04e413d869f05aa004c43c899b004a008c34f82d514ee041c07f860519fa344c280861316f2077c0f58cf082731a7c00380f100261a2c35087d10f120b545368879220a266c1a48369099904860df8f8880a7208c1c0880a806b2e140c44007806a001c029812100261a2c35087d10f1224bc53485231f25014e003803500a6004c3b281219f8225da003c121002600d434f82d502721a2c35087d10f563c7c0da8f810c663ce44018841000d04e609080130d161a843e887ab1e3e06d431980350d3e0b5453689351f02148c79c8e908243014c009868b0d421f443d591cf1e3e06d431980350fb61d7c3e7873d0e921a7c16a81211f023ce44018185037204e432192131e7e248209cc13913210616298834900261a7c2478d9719f6224c3118c1723da3362090c69f05aa0abc53b403581e200d409080530a96004c34586a10fa21eec3c4869f09aa2c24467832f034a061452441a585aa3e7414680e901da04b458f90571f1a069407f8d131a1e2e2c1f18622865f2b9c290931a806b004c090868b0d421f443d58f1f036a1a7c16a80f11f3a0a8c14286330d161a843e887bb000e4304516902f10a9001e34586a10fa21eac8e7867d0b161f241978f1f006a1eec86387cf0e7a127451d9339000d04860908a868ecb1a7c16a8a73055f289c100c8930c463702090c0130d161a843e887ab1e3e03c40dc86a10fa21eac8e783491e3e06d42c586330f7637ac4cc89a48123121c6cb40538d3e004c16a809103260abc09089691b123614311861b07c60f6c1f083a70b922e946c18d811afe014c631832b0ed21d941ae835f0802126410041218d3e0b5434586a10fa21eac3198f1f036a3e040908f39260a200a090c69f05aa1a2c35087d10f563c7c0da8f810c66126434586a10fb61d7c3e887491e72200c484812112410abe543869f00260b54048868b0d421f443d586331e3e06d47c082ae907709048a08242855f2a0479c90d91269024634f801301e20abc34586a10fa21eac41d8221131e3c7c0da8f89050a024241dc01301e20abc34586a121b61f643d18b091656061c41d93030a7a139452450db8d3e004c34586a10fa21eec3d586331e3e40bc0da8f9d052e4c8442ac2f12292215451a42af80261a2c07890db24be43cc96382aea1e71a2c91c89a4a1b72a1c078868b0d421f443dd902f1bd729b442a8a62989341a41468f8124b2071c3b6472f85f21cba520cfd904c6432a4c7c0130d161a843ed875f044231246f5898f25f2290279dc1eb1cd12e2e4328b8b1919242679d87db0ebe1f3c39e868b05fe4d8c0f2832081233cec3e7873d0d16462c3198091100612740dc8908a1b3147c990507f8602477a7cdc0131e7e25f278dd0d912e9291e7cd80f48ab7156c5234e8b953e28e24dac63713490abe0098c492005080679d87d117b626d2003cf3b0f9e1cf43e887490d1619f41438e8b05ba080478d82af01ae001a6f5d17305fe37ac4e4506b875e305a817c633205d14163658b23249a141251fd1930c8228fa4add1050692256a5c6c2fd171903e607c8116a05f462c2c59251036a0d244cc4b8d902e28ea580c2f905ee23d251fc0ed1719241617c82f1120914164e28505147d0c46879831116013f568bb9263160243ca7e0c2f922c13d8649a818712dd36ee07580f313c129ee8c9864126a644347be496992d205fc8b18a7a93db09747b048938d3e27b238cc2f11b751c468d6871089cb46b438c40fb89ca03ea236c53b11250306060846c972f00745cb4a438a52290a1bdccad06f50d6e2cd835a9ee3185ca064e21819641fa6d9c02324b532b62ca90da98f7016c63d40f9808e03e2632c68f1c4130568c08c14935f18e44d74b9f85e23f524fcc51b173d1e5e14589f88e0b0934382416182c21e5a5efc61126552f3e202902e972f003c6324b85817a2e5a5abc15b1b65000e0b0800294871b4c9ea4a2ba51a2f3a510c52d170927868c98cac93474a345ef499b96ae47d24ccc80b1f82490a4b4c92f030e25a24c6c03f20d5262e4c5899905e628824c5c2f705e2262a47bc8f709c624ae4cd82fb1255156e17886cf0d9a004c5218a2b01f643f40c3855b1465261e53f893314ea14fc7b8409193c21a843e7873d0fa249bc47686cf0b1603c44c6809105e6)) (q (ReplayFast.packedGroup 6 0x19c41a348bf9c2a04446784605917e1812533cbd707562f5252fca5f0b9a173c75e4a5f9c1e172c70d4a559d8e3abc2058cb68fff1ffc5eb85cb17c5290670783b51c25040e0819040931b36a44c68c50947b3c1477e83cd1859289e5139221178a07ac6e54a279c0a3c546db4a0f807e42a24fcc03f07091ffe2e687fe92374ecc48d8bec938716ec4e1495792ae2f724f3ce6d1cd60ebc5fb44d3a47e2c9c58984d31589270e968838493833c14628931f07824ecc792498f8046004407a498d821a34ca4b0c28d24b200fc3b6495b853a404a4abce2b075e38c248bc47b23520622419c9171cc60ebc4194955844e49fa0c8d021032124fe1a08f7f20dd246e2f1834092332d845b383a916c5209e5fd83a917f909261248826922f31145f9862718b11a560cd8694922b133c1e283b9215e07c46f0490f98a2279c74a4909a3462162482c6451dc608ea459c3b51e5120ce7908f0d0c4e3992246c48d10660f341df8c0a9067305c1e08eae8f5b4a6c419439387261eb44598c1089df13bc2708b1a90f30de423d48558c7e41ca420c4c71d7920ce60b8ec7076a3aea401d3610fdf16642cd8f7c8c0b181475547ada44e0ea4605476581961202396c2a3007a3dca345caaf154a446c55a460598260ebc75b455b875e354a26ac6d90b721872246cec718220f1c7544377891e024419b8514864b44cc5c089fc860b1b2c4e6923d07e24c22181c68909b6433216ed38b08590ab6032806122f90a9e3d587890b4a19a4252428580ca01841204253812a307a100c1c323264414151836506ee2ae20e0d38b07cd062665688d906f5046e31f8de3276d04564ed8e368123123c98e8b92800f001c048811509c6283a08ac00709da138c048868b002629d457d86a30fb61d7c0788edf12c50246003930d0312001c27184f31562001c04884cf25dd024600384f309c62c7c449869f022a1a2c0098090822b001c07884f109c6045400384cf13824a2447b86370f5a42ca08ac11b0386080400384ed03821a2c009869f0d461f4412981151f3a1a2c35187db0ebe3b7c48a4253800e1a7c33e892909d2094c9eb8a5f06de0b5488242538386094a08dc013000e0a1408a868b0d461f6c3af820109da070476f80130d3e255c08d8914850b080496b800684a73e745f542018d3e08040e191931b7613247c442018d16004c10086a30fb61d7c76f8252812318cc2c580911eaa0a144e142538d16004c1008007022a138c0e080130d3e258448b811b8c66046a100c00709e6138c10081cd14a9080600384f31126080400384e30d16004c539863301220a1c009869f1446046c5394201800e13c427681c10402299c27684f112aa0be40bf8013060e4342100c00709e213cc27181c10d16133c009867d0402045435187d104a6070c18881cd152a413449f42538d161a8c3ed875f04a63b7c49f42538d16094c35187db0ebe1f4433e8a3d12be2c5c9eb86330b163d5456881b50c8629bc1048fbe84a71a7c36682f915a6046c48c4201800e13c42718a70839b0dcc6dd41c181e20626989800682731a7c7ce411b8b164a4c7aa41158d161a8c3e7873d05e20a1c17f82ad021e4342048c6a30fa219f42c591450f920d240484007800e28640038189022a23fc7cd8138822b06240038139022a004c5268b9f12f9045609c81890d16001c34f82d50026238c1468f810386070408a80f501b62fc417e872f039a3c6a08ac69f05aa001c0c481391f0207040dd81c31482238c00988b9022a3f1434f8200822b004c34586a10fb61d7c3ec8715273e064c08a811b1ac607ac1538324839b14b43f7418980261a2c35087db0ebe001c09c8189060e4a844ea41898272004c34586a10fb61d7c3e887890e92001c34f82d5031219048c980f1038644144cd8f8124260d241b48a39146614842534189800e1a7c16a8139031203c41818b1104a645d410b8a9f0399094e59c80130d1627e410b86a10fa21eac5988305039b004c34586a10f9e1cf47a08a4d26c60b749738d911e86073412943058106190c4718f81036a06ec2b485ad1dea0d4c449430380262f6c1818ae5160e1484401430380261a2c35087d1162248345774189800e04e4009868b0d4203c41818b390d3e0b540038b110106190c29d82f10d9e1b343ec87a30fa21eac00990fd23920d24449819726aa156c7c081b50312169a181c00701e22ce436786cd000e004c34586a10fa21eac34f82d5060648348e18f81036a169c334916e8607001c58841898fa21e24003866909423a2a0c2c63f06d23a1209cca8b000f04e4003869f05aa004c18186a70fb61d7c13d898504ea403c5fb810d031104e634f82d50272061400983030272001c34f82d527be0c144878a150b1647f49e18e08860b1b3417c89051bda2432181c00713f504e6003869f05aa004c35387d10f1204e40789193220a266c1a4836906061b2c25393ec86071a145058a0712b6449209cc013000e4f7c0788a150d4e1f443dd87ab0b1647f48e781b506922664503920d1415046655c82a2822f06044ce40078272001c009868b0d421f6c3af87d10e921a7c16a84d5022e0464624801326ce05fc5cf86048233046408b813909aa1efc13d80130d161a843eb872d0fa21d2434f82d5060645844a3890126ce015413a92c51f010c0e27a8e71144e) (ReplayFast.packedGroup 6 0x37d62d88f0d178d32be65789db01323c143f18a26995f406c1f0823e921f23b4078890e91db23b42c98df50d3632bc79f8df504f61a7c657828b1dfa3e047cdc50123aa4afc5134efd995e4a7c6fa8caf11da40844b0c69b1df923b66578df505161a7c00988ed20d2258492c876d006e404c7df8fc10c7e3e6a7e0c8f71fa93efe4768caf1bea3e04834828b12c249643b68e63202609ec11f869f006e3f040098a2707c63efc31f8dae9f7f1a9c3e78f410fa21eec7df8fd49cc745ac95e48ed995e4c4c65780131fb61a9c4768e911cc629b429189349fb7004c657902f2026408434f8edf0cea4a3c95290410a7a14b47e085111fb64782820c6a70f9e3d0491e8b250de625f2817ccaf2626404c657836f204323b491292632311406e513932f0365404e657890f80261a7c13d8621121d3f5691292631d21243e28091d5121d3f0631892631f3714b40cb90589e8713b49524caf9bea0a2c657869b0b2642d2657c7bf00260c447cd8caf1faa3a442478d9715c132be7cd80f301d61a7c7a18caf1ee53efe4988fa1a25223fa7cdcdf50d3e0dcc1b5837d1e92238c7c08aa50962165c93d89fd057a3dce13d8f558c4208fa7a4c31106d6411a7a1c6210b85258683489609beb04e434f8df49e7f3e848544e4d8a5214426fdc4dd24c937d6003831305aa09ec77289eb1cd1370e9a28dd097eb37ec6e181e717e936f67268dbd03ca37d2794c2751c9938160f78e049e4b024c9664f1ba10e32362868c8c802f0a5c00b4f159396146c4de4017802e4c82786c0991e0b023c04d809d23a608fa657c1ad178e026c0ee42538c8241a412990cf148f4ca412d8c1e84a741a424f8a47010e4ca41294017802e32ba77ec63f0b26283c2e24a47847a08ec3208037148d3be60328061011e026c9f24edf8c7e3b7c2e04bd7a416421a407c0d3101e2f5a778c2f924393b968048a8e9dc70bdc88e4edf9e061882315c62b1e3d0806468857c82430a3c09040a3840218840514edd95da18e459b4ed7839a188453d4e35930a18f45034d258c2638ba676d181141a42ca615c1b91a490abe16a82ae938f077c6178e3489e313c44e34bc991a2161256cc639159903561aa80d4945f0a8c0dd8f7c938f138c4af4937938e01b456c49239abe33b40868bc885eb248c49b82f5145d2ffe0c780c91de208ea5eacc2b1655209e5ff8bd5104d3af65a18633167910d68f284349d573aec8358eae993f4b649834745948a2a0464f8a12869f0d3c3a24cb999722bca754d3b303353a4e8c98bc69d1735647f8858492470be417889229d130a748124e83a34e029c7974e65806e03d255acab505d51fc627f87f0955b1a7c2798aac9c57061c71546638cc63492731c7cf1e82398a2ebc5890bad398e72e852312fa248483f897a9cbb1f0c7a48a3a838307042164e57946a148451d4e31948a146c51d4e2b82fe23e24a9c9a50c762a1a426c84d12a50e261c4906521a522ee052820f11753876180830713d138262908ae69bdb14849204deb9c72410a6f2c08306c24fea66fd0c925a52dee66f8113021e2dea66fcba70222337a6f0d31325a9376625b8dca83c702a40f14c1da0be066a60dc24f0ac2105c2874afb95f6357410f8dbe92830e2c2fb8f7c9277306c86a48879276221c4a04c1b983a306c1dd8ed6983b0f1c1d68c1c9b97263c4fc4c2b8c76272a599ccd3031e161250fc0f31aa5277650f89dd1665287e76b8c1b07723b624f7cc2b0afd27761e283ab18390c264ee8309060e287a4eec9dd060227ba6bfc63b1201349e8d68cf70a2132ee5d28d271afd087672b8dd9043a32ea6e0c0a91fee48b22abc0a90aad1f0e3e18b10961717342e58e1c94d3166453485ee95d32a3c1788a4e95932b3c59e4a238b322b220a8c24102a21b62301c6030612406c51145a98b1216a2567c63915e527c69e7823c869f2b3c1a78b0a93bf27c4180830713bd0d3e1a7835315d12b3e1a88353159d36de41a81fd10c536a636a86c0960314a48fb49279602249a6c2ceeb1cfa07b470f4d83a5c63a7a6a9c8b91f89330672e8e7f04363302696c6e30d81189e7728e5b0c4e3bb2693c3af1b01349633f91d09a1f44ac3f682ea966730841d78edc964f2ccc29f8b2699f7276417d897e99b719fc3408b0899b34c8c2884cb986aa2c52640d1a3197131a660b8d89021a344a631cbd9047531268fa81bb0ad10a46148810a916b22d48388922988f16ec30f48b39e4222cc62c4c458b0a15fc0668c2b88a611fa5f9c60716812fae54a8be38ca621625e2c4b71f1d1a5612e91e68ccf0bec0369318879335740f38e92878700b482a83bf978a0efc1e783c3079230aa0cdd31f0336199c34a4bd587820ed47414bc5877e2f141e283bd18952f1661883cb1e01156e1e0855a973f30c46f281f11d112da6011838496cf078411f4b63a08a2b425b0cd99186204346924b1b8a0e10ba58bc0f109f92c4e0788500960f47545134afb98d22da4640484f8b26213a572c5c3147b165c2ca8568877f28f457283bf07823142572cc47078e3c9229cc5390a760dfa569c23b0c892b460ef823e958b03cc66d4ab581c20b1a520ca4117a11c4e0098ac6870701041c144ef89de1c4a557c6230e6221b2552c36b1ef92a568308ac294e7188c4364a7184c621b2277d28909dd29be3b682ee94d3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f7c19284f514a106de0038ad701ca489474840f99c8e001c145863901ca03e472691810d0a3ee424787d10f762b7c8a280eb01e6101c19289cd105503e60038e47051638fc07c88e301d603cc0728fb90fa21eec2928639091e3704192834906a2101c6cb8a97139a250a07cc28b01ca3ee43ed875f0fb21c543e887bb0f56149431c87df091e370426784f512260d5c1a8834b080e2514492893d100a40346148f1f036e093413b81f10c9603e2723ce47000d393671f80069c8f489471fc6391beb03947484dc18bfa039496e80e512f23ee434d87d1247642d2489c34906a2365c4894d278a4a198a60acc150621346e2978d2686ef14ac1bb40918a56024214ac59b052928fe0e18a3e8bef12442fb4cdd9ee2444a565c37915952bfe17c8e3e953f238c54f48d789ae2bfa1d6c3ad11ad305629b8c14976b02fc5da434380ca0d0a657c53d27ed26be29089ae991b05a45c94b8da2860b425c4cc910a912b5e00b8bda8cc7198c8014aaba302123c4fe4a93812e160c68d44a3894642da039c0b500e5294656b8aef15323d7c5764215806e0852523c52b135304c41bb49618c924e7a487c0a91fa123b6069880f1781234624790a719b11f7e85e90b3066e411a0acc259008a02ec0ac87de809f15240274295852a4a7244ec69b118a08447ac8e470152346a0bcc17917251f8e27984e312791a9e2798a928afb184c55544e9a4f22cc2266c3730c264aaa259c4f32455094e3018851071a260a100cdd11c16079473440178d3e0804051800704a6005c0789312894745ac0e98d8684a70a2c0769089232628f471b80e9147e03c412986130d3626ec84583431015094e71b86211cc64d1c4ed40178402001c14580a301da464c51e8e370d3e28fc0788253002e184c34d908a802f1a7c10080a3000e094c0099193147a1a9c3e887891c6e0d2407884a30dca34c428c84a727da452400b44a38d3e028c1009193147a38dc51f800721121f8c31083df002603c412983490c8214d436c84a30a7a15f40a6889d093d128e35387d10f1221ac26687c284a703b48c98a3d01d214ec04188231dbe202c029815304b6421c64689ba842b27c404380950429028e100825301460abe34f81398dca3f7a051c2010146094c34f91931c6e19dc6dd82af027219042e38de30cea4fec01b807b13c2480c9cb904a84a70804051910500261a7c6dd8e370b26165c2ca8677055e04e432085c71bc642dc3378675094612cc3b680db006e09048ab825289671a7c17582fd10de14f428b84ff23da47c41f344a38402028c88280131b7638dc2c981390b2e19dc32090b70cde19d412982fd10de14f4726876d01b6455c851425382060b4209cc201014638dc2cb86770d3e164c3378dbb0c8242dc157813904a6128c16880d901ea00dc24f8a47048104e685590112229028e34f83490402004c01f80a3051a3e0409c84e901ea1db425982eb0b260bf4468836f23aa1a9c3e887891f860c5429e87c3094e14648fb48d18b261a7c9128de10d4e1f443c484a70f860c52274d1931dae2a942588fba896700fc3b6932d141d028e34f8201007e190405186770cde164c74985971dae036406d8007216e094c16884a39fce4ca4836905281471a7c1008e070146184c7a482af12c23e3a051c2011c0e1a7c01f86411dbe188476b80a313e20f84834876d053a45ac9898a47144d080647680f10d3e004c25988e3051a3e0451e82010b86171431f84a30c263e2494f82d70d4e1f443ed87890ebe2344274852114c626c47a592a091a31a9c3ed875f14da26f45c692a08947004c47680f10966238c51e82010b86171431886d30dae18fc4688f8109da128a468cf81051a1a7c7c486a70fa21f3c3c487bb1e82128c27485210dbb2bbc8948aec89d3256c15c848a894708843e1886b062a14f417e8bf1028e160484b857e840323b425988e3147a0a340788201094604e434d87e90ad24a7c30984e8894712cc476820111c628f4074828d0946184c4ed813909d30d6c0eb8dc114a1128e34f88ed09660804471828d01e23e2413d869b0fd215a40eb8501144d080634f88ed0966238c51e80e91f020a340788013094604e473182211ee6276c0d9820b09da133c47187c310d60c5429e82fd17e204940a3820089470d2447684b301d23e044718a3d01da0a3400984e91cc61a9c3e88789121e0d944ed81b304161b74251848719ba122a36ec8ed044214d400986a70f9e3d044718a3d01e21f0c34286dd1e8e14f417e8bf1024a051c46885810afa1b4c1f085c089d304e4259c8ed01e21a7c0098caf0b26001c844869b09664aac2e286130c6218fc8ea86a70fa21f6c3c4875f1bea3c144ad44b3896613b400988ed01e212cc7dc87db0ebe39741b784e913523d9c5c44e5d91da004c07884b31f721f6c3af8f4313163a4494b8a6d1ece395a259c34911da001c1458caf01e2004c72e84b3090e4a9a72ec6a70fb61d7c5368a3b937a3d9c51d4df58d4e1f6c3af898b264229b472b8f67137932be34f8caf11da03c40098e5d262637d272ec53b0c7e3b7c9aa8a3c9beb1a9c3ed875f1cba37d4782c52114c6395c77ecf67136137d69318a2d264132be47680f126260d2447680070516004c84486a70fa21e240788e5d0946121c48780ed01d209ec6fa867b057a32ba72ece5d14d9) (ReplayFast.packedGroup 6 0x19042e090690eda03d40ef80df025e441c37186ad10b22a540168a75018e44848438c630632307c969412f807e04ba2e0ca7b09721adc698404f89d60a8416a827b009e170437186b7122e008456845c18b823e3c31f92148b8309ec1bc84b908f61b64741915b08a6278423f404f84f60a8427582d5009e1b4c35b86ad0b8219d45fa404f807e0a8416a804f1f1e18fc883812f8d6216c4854404f84f60dac1bc84b109721b648ad904716664df4097804f01522d9a599cb3313c302545b345c7877e29943588aba8b5f3a046ef81f1184913ae16a829d054232cc2d780f1081203a457280ed147a1ac435d89e10b8a2aec13d86d70b864e8488485c723960c4c4ee89811306277c301838d09d633246f4821f1d19171e9d0827b0ca62a544d591cb062621447408ddf043e330a2e1c65314ca2a544d585c304422a7418988511dd9170e54a827b0ca64e3c6698147221e0c4c4288eed1d0209d452945af85420b542d786bb0d66171c2e186410cea09ec5fad377047d16be16a82a1196616bc5fa847b0c7e3e9a659c6d30d6e171a5fac5af05420a7416a940f0d622aec3298a65152a2fd46dd8597153a077c6298def03ce390a5fad0b320d22a740ef8cb28b5f415c150829d05aa1b8ca0786b117ea34d42d78ff10c82127c120825b210d16be371940f1a6a4e848599069157609ec0458cd90a5220e474185af08a619ec23f8509012a34ac887820f1b6d37061898db793ba22a44c04cd98dc634d43298a9519b226aa69ac63f1e993366834808b274214a441c8e830b5e114c33d847f0a120254695910f041e33625fac2d50dc642cc4c783a114ca2fd4320883897eb0b543718d2d05420a745fa4d2d9fd219340454bf5935609ec54a865320d2077c3718529271e2ccc8338d2b041e2fd49698851190933664288c851cbd32ce13d8a2691972e7402a810f26e6232c9d54b5195f62e74089810f26e64eac10f8b509963203c6e44a57830205fc52b4c8d8d3234b25aeccb316ba0ebc6584c65808a012c60648e5889a112c75c487d88c24122224ce0f0892385a431c0e5062920d6999806510fa218c41a88e506023ca2472cdb711c931460328be711c9187e30f85ff043131360728ee483a3164c34d828b0c2249cc61589cd21121b4c47b8b9503a130ae30886be97ff09d44e74bc99ff20fa256bc1c321112a5e34c828b11fe06fc8444a8585161a6448980eb127a4222541c209052929d604a80a9090600b252cd16b264a0ba2528d10d004e07141bd45978c82165c0de85c493e319d477b88b88ecb1d941f3482b9ef620aa4e6c6990dc61afa4b5c69912d526868758473279a0dbc4d0498787f6261a4dac9b51515257e0bf895e92eb4ec430d8ee504f625d24c3c4951d0a14b4849850e92eb194c4ba47978d361e5a4bad1a31d2d25ce33f8d3492db2cd428d8b1492d71b8c62647918d321e42489c28b122623fc0dd908892b3202c411834904b6421c432494fa23629da4a2cd2f1f5237ea4a1ca810a3629b2489c28b124a244a49ed3271fa6459416580a502092496145908901da03a43989326922741a447fc8ff264a2446798932691ff0b2c1648e67212123de010800d0046413c27e48059ed232320bcc0e102f2201206ac67f0a420352042c039010920162958804905706bc4f84805891e33623fbc67f1fc51e5e91880d9264d08d6321823501f11e46145801b013201ac89e42c18d360a2c3cb872d01be48c416585e10bca1774160437181020dc49fd471d80d6177438e473d81d22e2a005c00b003e0e149aa46dd80ca4fa203fc53b00fe3bfa2d4c5f907b617c21efc3df07c612ea26dc63b1855121677085d31c450d5e1f8923686a346d44e2434b869216a207cc01701f22b9c187c30f002e03e456b86cf12220a344718685000e004c35187d10f9e1e243dd8f4106a20be44ba930b225203ac079834b12e50d4600986850d461f3c7a087d10f761e2400388e3051a2a147c9912901d603cc541834ba6ea26ea187c01701f20d2c1878006869714944bb430f81ca2b5c74842e59e821cf463240f985ca03e453182f9129d0b9600380f9061e0d2c075828b01e6136c471849905f21b3c36680e50d0a3ee43e887cf0f763d041a883a70dba12148a2912906ae2594172880512d51216278868512c625b49cf84848dbb0a2c27a88371b810d4600380f901ca3ee418782f90fa21eac4be919f128d0d2e07c86dd061f001c07280f9061e261c145834b0932136c1a883a711c603cc07586cf0d9a1a147dc91450fa21f3c1ab87bb1e8244a453b82e5100a29f2187c35109b6238c07c8007069603cc07284f50a62287c01287910412268c18790b313e22ffc18686d317911e4647f88f70b1620dc9024351800e0d2c07280170d3e188c3c8858b14b60d4427992048f2329d452c835109be015461884b718a1136e79c80f8869703e400380e509b60d2a36ec2f9000e039436e84db89b61e4236ec7f712b1085610a883a89b70d544d7866522890d2e3fb8a6a85cb1f3c7a087d10f76136c29f8fff248e379c17e82e5217d06de1aa84a481f303e456b800701ca2b8474840f9836e0d2c07980eb11c62b5c003828b01f203947dc88050f9e3d043e887bb0db9201634d8715970242d21a5c1b7000e03e40728fb90fae1edc075828b01e61a140729181091e)) (q (ReplayFast.packedGroup 6 0x289c07680e901e21a5c49f829913563be411d8c4f276a464204ec08701e20b540278697053a184481e86b704f6085432e906f013a4e94532409d810e013c150917b189e0b5435b827b0cba0854078829d013a098c802908303aa4b4c0a880251ed6214418986d707fe311454e86270d15027634b867b042a41bc8c88a932059021e82b82a105aa021c00e808f0132026c0c781db013a1aec0aad17b047d027600e809b03b6023c77c8281144e232c0308b511035021e82b82a1053a0b540278697013a1aec35c815510063764834898f09fa021c10e822920be15842b688b118361a5c834898f20be22c429c850e8453263c8348249073a02a40ed823e843b08541ce8249015e093a0aac2a113c24aaa043c4fd131e41a4043905f0ada093c4588c1b015e3fc448240af84f6421c066893a810f376427e898f20d208a4043879b13562894131913903b609ac8658095014a02a4122906710a241ec88a839d190a0874660842502aa326472c8e5f015e0eb2043d069097208fc13181db012a021c56944b9907213f2114c4fd20d21a5c8028c1f10721b5c2c08ff32039027614e82d5009e1a5c04e85270542013c16a86970d7a1b4c71486e30daa0a74834898f207a08a421bcc1d077d08a654e819320ae12e42e1898d1aba08a40f98dbe8453335c21b8037045229ba04ec2d5009e0a7434b809d0a4f03ac0798714827f245465883ab17f5027616a86b7009e184482b82a1053a1a5c834898f207a027409f8a9d0f26149c66b8a2704c644e48654793953a064c02782d50c221a5c14e903d054241a435b90570b863f7c13d89ab1b7e09d452d45c3953a064c6ae85c3079207c48028dbe8b8730b45d78a57110d04fe16a804f053a0a8482b86b7013a04fc04e86110d2e40f483488470a661e6c13d88bb0b8649643c98f2f20ce142433d85dd144e09ec4654847a07a263c42393a1221e14a47418e210a12311433d85dd1196289a423ca650a5217942ed839d10fa3a0a09fc2a120d20b5435b804f20ae0a7434b813f108e14cc3cd847704f626ac45d907b031e496479785090cf617745a84847a742443c2948e831c421424622867b0bba289c5ce8a5302fe215a09fc2d520d21adc14e8529271e419c969813f1ede083a09fc29d009e0b543088529271e4cfc08e82a120d2419c0ed817d0d6e1b643188aa110ba211c5138a53027e215a423c2d50d6e14a462280e7a0ce3daa04ec6110d2e40f44c7809d03262a74073852720be168c18989dd120e0604426452794ca17941ce8a27042b02a481a40e7953a064c42888471542149c1898d8d1bb6296c76c8c2112d207c4073409d8c221a5c81e898f20d2027410a85331ede1b6413d82130b86417c2e3c4291b81170e5328d2d1ef210ba10ad03d131e41a418985291d0615141ce8a6513ba388423f860313ca277c622809509c20d4c0ed8dbf12ae07ac616409da0d22144189809d0a663dbc36c827b1356084c98b82150852023210ac64d1a5a419c64281db1b7902764238a5b15422144834885d013a1b6431887e10f1e2a6c3d98a98813b217455086d717b608547b182751355013e16a804f054245ec78686bb009e0b542e382a1053a03c404d801f074200740ef809d011e1adc1408ef90c3a289c5688409153a11fc29a85c2938345ec78645c7809e46048c145a39b2a36741d78bae8a7347948f844b596f60f24610429994a609d495a8cff1cf227fa073c5a31ec5013e15080e7009e0a6429c861d05aa0a74078903d06fe2e5c35686d903be2fd214cc0e7009e0a8414c42b1a66202947b5429985aa187407884b51966270497a829d20ae0a642e3879b0d662aec12485750ca60ac40f08095127702a472742b18c3a09246598c63062624ec4c1860313ca2d841c68a030561270654e84fd13810a6625a8cb301e2187416a829d20ae171c35984fd157609242ba8c2504c64eb40ef82991276277c4f2835316c112d614e861d0ca62a5442c8263187e4eb41748851096a3bba25cca9d09fa2f1225acddf03e63a02073c2a1009e12d425c80e68f371b8c7a744eb801a2da225ccd1f0c3a0b546e58dd9097200b4063879b15f613ac53a847b210e108c12144eb8c3a1b8c61384ea95f7347c30e8dd91b9612e413d8afb14ea2d9a57dc27b1a3e1874016910108462d8a3cdc1931ba615c4211879a896b039c0278dcb0542013c073861d05aa37642588afb096a1ab461390450ca62a540ef885895f7039c2589057009e187413d89ab166608fc13193a9012a41ec0468afa966718748338b66896b4ddc59940e78542039a12fc2e904be4b4a073cbeb096a013c0734cb38c0e183459b40e789fa0b5435986b90c3a0a744c790691576077c59982490ac215b41278c251e9e4e848f880e718c708fc9dd908704be0ba2612c61d1449307e8338f6b047d12d615082d517d613dc35986b9009e187414e84ad096a2aec9bb86d91666092423d8bf587ee08fa2e3cea90b8d2fae02782a1216618744c783a1033641a40ef8b32978b0c4c4288eeb1bb607d46104b338c3a2faa275cc4527c104be8f590e6809f013c07884eb05aa0a845688a3f025d2b4601f829d0d621adc204908a809f13ac16a804f0d722782097c27b025d278625b8bc51a6a13f22e0ca9d144d04be5cb8ad0809f194c2758d1f05aa0a74150803f009e) (ReplayFast.packedGroup 6 0x19fc0b88aa71546148424487c705ca440a0b8c2df1461002607881d1157a2a645538aa30a422a9c55881d1157a0024561878d0f5e05c40da85d9a2d2013c7c045c78b8e28041838a5a8b8f0bf42e38a3105a61a6472845c78602296a100c697185507462c08a5b03a22804100828d1f0245c40e189ab04f609d44368dfd0c22073c560420183a2280452d8a3106260bc4100826f04f64fbc0e18641271a2b02100ca5b03a2280418385811cd209d44d581c30c824e344e3820083a3296c2c0889715ae26ac13d827503a228c42d78ab7030e35bc99b92e883a30a2c34c8f81037e074447f42ab8d220aac3fa8fb28b870c8c44491548b834dbc5d045af8b8216bc55345c194b60bc455885c1128e46d40bf92088b830b4c55884890dc63ef426786990d7e0a2c844803d01d224f499392f50c221cc43218abd1bda2a622d7c2d312d516760e180168b030b4c027456d8526398c7a945398d362be4149908a8a4f34ac836450997fe2a1a0e2c1c5037a009a25cc66f0cee2e349a744b59812382c0f78ea288f311e40fb81ef1bfd11e65fc81ed17a511c620188d5065a437a021c2d3008506069c89197030229f20d2cf6103020694540443b8da609ec3838995048110de3088e06886727240c1899e881b0184033843287ab0394331410f821e04445d943c98d0243a2112c67f0c7a1eac39b87a5235e103411243ad947a18fc78143438a5a04b48778cf31a0a054c818834325f50a6630085890bb1072e2ef914c833b10ec20187d481a7072c069819d03ca203c2608b74833b2f042608b7281a7034c0f881eb19c902364de827514d9010e021905705420a7435d86b70d62013c30b8615053202340ce9341075902360468193075b45c41df408d84f608549588fdf01190a66021829d0d761adc14c8535268215fc64891ca85330a7402186bb0d6e1ac402786170c2a0a64027905707590a6629483f720d2263c14c43ad853a45c415086bb08f208dc1df827b211a0a0410390ca846f1bbc99f41cb9962130467488ad16ed010e11b905705420a7435d86b70d62010c027419d84f6085432e92b1011b0e1c5eb83e680870c4c30b86150bf60eb4046819d040a260c4f2860313be21342c4869309ae34bc1df8d5d1b7e1e340e581e103e21edc05280a91706010c2ec420596f639820cec14d23d64ac4102865d25e60672102c3870ec902362fd86150c2e0eb429a808d0afe16141ec93bd077e4ddc283865306260efc25a826303be4ddc0cc8509079235746df81f1175e30846298b99188208145f743c986262dec26b8602811b14d409a814d079202341ec8e21033b0c4c0ce8a2704c632244c08c3b13890676189819d09ae277c4e8883c833b0c4c0aa860319fe04445fc408d874e0fdc1c383d50802454c329808d144e0c4c13181e1191209144c08ee70c4e396c6108ddb197e02ec0ce408d886e023425a826309ae11c225ac65306261f0c4ef85ae88e30c4c0aa86031cf6110c6584437938a135c4de43c98a6a19741c383f70a720f221fbc3e70af6117495843ad862630fc13d82150cba4ac41c383e722be14d429c83c9075a12d21e4c1471c42144a1dfc903144d08de82b82a1053a1aec358804f0c2e1854834898f046e0a662ce8a0e846f08dc189906903be0a640c989070c06277c426818109ae0f245d74299832612d211bc98f0bf608dc84283a517da438a11bc31320d2077c1f384730a5208dc33d8299075b260c4f2860313be162426b8d1706110a661f3847308e212d47108774846f41a44c7859c845308a46ee8e7f03e2308a114c23717f207d46e3421d885216120eac3bf1f8e066a0aac32f14ed054613a8ee2813b403c4d54087907608f4062906c809f0b54027829d0542021c04e86bb0d7203b4078869702a2075433d8d0b216213f4955869702a207540aa8fc720c609ac7fc41558d2e03b497a815122e20554078903d03aa0a64831822904d640a432c821d085d0a667bc906f08ba47ec85391cc84531a5c0ea826325ea418c13582290c8908de0f981f7177908a611d90290cb208760a491fa83ab19d4627809b23cd05568bd83f70d2a097411b8281012e0634066822918bd05460a88155189d054633d8d0b24d9027604380f105420a7416a804f0d2e027435e86d30daa1b8c7149281153a40f4627867b1a1649b48b884371789027616a804f010e03c482b82a1053a1a5c30886b7207a02740a881d504c61794532821d08f619747ae86e70b8d087634b80f1207a299413192f505321974214826322e237020eac15101e218442e080f10d2e40f497a8535075a3f1c10e846f085219740ea919b0426370210ec69701e240f429a821d075b2994478857a82a31844078815104c617741d68a9d22e221441898e7d1bb607c461043ad8d2e19ec078903d25ea0a6432e89ab075a10a445443ad8a6a19342bd814d16350a6614c86450a6a08ec0a6807713dd0a6629a938f029a2b4a0a8c0f10b8203c434b903d25ea054432e829908de10a41d681d5804a166c0ea81b2875b26ac8cd821310a20c4c6428dbc853314d40788dd50c9a15ec627814d163619ea0a8c69702a208767e392f5043a1912114c50922fd087634b8ef9189e19ec2fc8a93206d054629a8697271e15ec0a3814d0a7a4cfc0a880250b3606cc43e81d5a04e3c620a8c31310a2))) (q (q (ReplayFast.packedGroup 6 0x3146fe82471be609343898e1a865b385c28d832d1c220cf42a18c8f018a37f412682471c3637cc799871380f630dc6e245439c2e1a2c709843f0e261c0c3c185430e291c4e70b851b17a20cb470887130e2b37f4064862e8e270cf41268e1b1e66100413887c4865b1a2c709843f01261c4c3c0877f0ece1dc41968dfd0192189a196c24d048e09bc5e8886d1c360ec43458e130bf62d7c706802f08060cb41fa835d03e218aa389c3b10d16384c0568467080a323c06287351bf9146e3458e131c2e10fc28d8c8f018a030c6fe854317a201143458e13087e02b43be86f18fce1c4c8c6454387621a2c39a8e128a371a2c7098e17087e0ec4056809700b2146c678804702ca1dbc387877d0f3a119c2058e0d0a8612fc85c8e148a371a2c7098e17087e02b404b8095011e146c6b18bcd17a237f402286f10fce1c4e0708d3a8de30ec43458e13015a1df423380c1107e102c70d8b5f1c1908365e8802b008a37f402c868b1c2610fc1d880ad012a10140398467042e086c3be8dc51be61f9c0b3820d1a760b9c705451b80b21a2c7098e17087e146c5ab804517a11b8610b821f043636c48648df28a370ec43458e13015a025c3be84670816383485c851b1c290ec63458e13012e0e9c3708e15077a0ec470693a71c1d1b8637080970de242e470646f18d16384c376c3c117a11b863458a408d9330dc6f94695a02a4632345c0cb0c5f024c313d0912319146e0898bd0891734ec0708cf0852f3f6499e8fd282c32a7c24584e505fa14f40b040d7928618bc06b851b03fa0a5c13a8746852f380431789430a36035c13a9305052e085c110827b03fa1a2c372840912da4a8c313468b8d320a2c1698fdd1c9519463af8f668c5f4c1406b8217044238c228dcb110a362cc22fac3fb0ad1035e14b80d71e2a190c50e930485c33ee480383010fa21f6c0be87490ebe3a3c190826f023a0b848e242ff8c8628720b0c0e510dd035e78a9305052e0484313868b260a0a5c28c918f0ca22a7c4a18e3101ae146c38c8afc81af1a2c4a19305052e14648c78651153e38c417f828701d204d436586c90d9e2c0c3488b310b16035c3d487550c5e40342fd860104de2cbc8e28823007a1a5c5c08e390be9035e7a08f5b0dda1b7c370874501ae122432581608d174c1414b8519231e3804328c0e90d3245a414582d303762e5462483fb248518be2d385a5036a25622fac5f10bea117c81346279612146c59540a391b2028a2f0c5190d9638b49bf437b8d320b4c48943698d2e1402090c65d0c4e0da474780db00c6020c2f0882304b60da47478121025a3c6c5ec412186d23a3c06d80630c5e0dec35481208c5f0da474780db00c6020c2f0462786d23a3c06d80630106202c2f0cce703890da60e180528243020c32081c301d228fc24f880b147a1714076836f06d218840138215024206a4813912313f9177e1048f1c8b8f070c8ee45af96924f1a0a8c30102a10e562098395208a4e548f145799da6210468a4567800e27aa268d0eb21ed0d0e7508e9b097a3a7a16fc5bb06fd09de14692d284bf0a3412f426b8bc209ac8b240d381a6289a139c4fb1e1611cc64f4267978e4f62107c137196d03be07788b883a305ec49c409d8d2e49ca004c009158e004c04e8a5a82e307ec317409d80122b1c7dc87cf1e821f443dd809d02e2074400b41298c7e2f1c80f812883a30024563859d05fa0c04518830714020a4c17481a31586083c91788c5225202a41338ac122464a9a0b8c09d00122b1c7dc87db0ebe002456392a10b3a26aa04ec09d00122b1c7dc87db0ebe1f3c7a087d10f5622544488abd1126188c0b88a31201a401c421830104de09cc13b815b10c6113438787c103a2194478f81b503e2422411f82b5184507462e48a9482e300245638abd0d0a2a440048ac703a2251c449828b02e20bf44db417180122b1c0e8894710de14f4272409d813a00245638fb90fa207444a386cd0d9e05c417b8a311356167455e82df154e4a7c87e8349154621947a785790ace0d0a16fc1d101e2251a04ec009158e07444a38ab70dca02740b882f7146226ac373859d15322af407d80f1154d02760048ac71f721f4416f8ab70fb61d7c0048ac70b3a061c04e42df80121b9455b8ac703a2251c55e8973153211b48968a3083a300245638a5b05f2134455b851f03a20b7c74844d180122b1c00984d100122b1c52d82f9026a3ee474887db0a32148c61a875f154e2ac4259920102fe1cbc518809d05fa3dbc0798a43134513460e882df85be226c55e42df80122b1c52d8fb90fb61d7c2ce817f01390746389800985be251c52d8009156e171c0e88abd0cfe226c77842df81e22a9c0048ab70b8e296c0c384d11561002652d8009128e074455e82f905be13dc5538ab11136235a16fc6e305be3ef450042df8012251c17c86e30b8e0a940bf8adb0a7a0b7c298857f1e5e2ac4027905702da453a16fc009128e0be42e3817f06461d5c0e88abd154e3c4431c88990f362a62004c6e30b8e074455e8535001211b451885af14020a1c0b88ab114b60b7c172c0ff1f4a1bc43a0853d0eb2449c2bf42df83a22af4371800908da28c42d78a0115620a1c34885c70cfe13dc5538fa509121cfc41887c882e30bc452d40099562002451885af14020a1c52d82f103a22af454c86390b8e) (ReplayFast.packedGroup 6 0x19c433c8493127909c64a4817f14b9083e6a7820f1b1107f664581e7992e079c5b6415183fa0542130c5950b89096e79d8c0884a3264c18089a68497008495b424794be2572122c189070908ce0f38590843f42ec33c915119ed046634784890cd902ce0798a1f004a06ec08c40b1816202cc6bc421b80264512106c4630309080e0e780028397164c2df90b917bd067681d902313290646035883482ef329412f416f983207ac73b416ba6ca30620b4c9c70005059e180886282cb0bdc13a83072431057e9388b30826f3e0446c811f81b64962083c107023e31640f88df0823f07dc0f98bca820f3a5c60381f51b9d040600b91a317c5038e6578dab1e5503460e1827a818738f42e78f16818327ac6be40738dd62f72023c2e7265100ee210847d0a620dfa01ac0f5007a3e02001c0351ac62f4406180351ac6000c7098575025e000c70983e3006a358c2ba8bd1107e37f401a82b11ac5000e01d8047006a358c039818f006a358c0b5800317a222fc2bb8d591e9e3fa2039c0351ac6064c023c003006a05346b14045879a0022001c0451c1a038c00180a717a222fc85c8c8f006a358c00181691a7605bc70b8e0f08c629040718cf1098e040470880451c1a2f4445f84b7007e03440b68e0b0182026403980a7008e02d40838135023e0e046f9410781ea263c06f8c3282031014221400381c6000c45f8bd08007011470680c101c633c40238c8f016a00d46b1803b007e41dc705818f26621bbc09a814f0aca15dc69d86d91c2e034421f8003023e38446f9833704b608ac5468210818300d46b18bd10182030a071c0351b26358a060c0c1026a0114706886d096e038c79a8dc481c70f845e88c8f1c1e038c5db861d066e17245e78e1081c716ec6e240c1808a38345e880351ac64bc470c80c107c2030e6c988be818300ec5e880351ac6030c06088be81874bc470c80451c1a37142dd8dd8818305ac0c740458dda323c205834908c600d46b180c1008a41dc0614045806a358c0398bd10816011410b90a50e061e0c3ea854b0561011601a8d6320ee382c0398bd1008a02d402c803b01c604d46d186f90ec20402071c0351ac641dc705807317a2011420580b500b200ec071877f0efa1dc4080c27d048a096c130876f02ce37cc70d815f1c2e501469d850b1c21038e3ea854b0321030e705806300ca019c9468d3b1be610bc16d885281832f446478dfd01861d9c5e88dfd191e0304061c40b0dfa1e043e2872b0406085c10d8db10d92386a060cdfd17a20114205803300b200d46b1876b107e07dc6e281f1007a03040618e0f1b26011467888bf07b6038c38281cb1c35038e07e8ab0818700d46b1832b087a0e440808be506ba1a4c24c858901ea364c72a814719e21ed469d815d0e0a175a060c0450046033c06c80db19e222fc69d815d0e0a386c5828e0f065610f41c8810117ca0d74349858f0bae39543da4073888210fc70d8b911c2d00d65e8817d0226463470a80d90d2a385c0398035020e04143cb80a720664e2c1d18e0d1c220f5c2228e12806b01cc0be81131c2a1a5470b918d1c1e112406080c3006a1cb424c84b71c1a46ec01781771c1634ec02d815b01b202dc0228bf1054606d40718ff52046452c647821704a2042e09b902a81c70cac017805b02b602dc0228dfd04962e1438487630ed64bc4080835f071e0e4431c84c3098a041c3fb82a505b210c201ac177014a112470b815b01b202dc02282a301e200d408384ff0d320b2201ac1351c1634ec02d817d0a9614d40a982331bfa0c7c01a40c382fa189a060c17d01c24632039c17d231a0a2c82b403b812600ec039803b053e03246e24073a31a038c145810a80772f4401d8093212222fa01dc03b012e01cc6cf8d6280e705f434a403b8d16384c04b8e17007615442a68d631c2a03245e88dfd00e6383c41f83db03960e8c8918f8280e7024c04a80970d16384c70b85511ac6239c6478bd1019237f42a68e1500e6384406084010816383419b883f1b8a16ec1f083828183024c04a80970d16384c2a88d6311ce323c02c8bd1008a03246fe83b10182085c10f821b1b6237cc61b8e1b0a821c12060c093012a025c3458e130aa2358c4738c8f17a210fc1d880ad118e1f12039c68b1c2615446b180c91bfa024c04a809711ce323c5e8843f0662101403994070df21d841f94073812a1b8201dc68b1c26385c1d8832d1c1e00ec64780c31ac603245e88dfd00560304708820d04e201ca060cbd1019237f4060868b1c2610fc1d880ad02ca119c3bf8dc50df61f1410b821b0d9105963458e13012e1004205927d1c19030e0be862e8183386c38a805900961a2c709843f076202b412680c10efa1dbc3f38165091500ee1968e0f0096385c1d8868b1c2603140618dfd1ac6146c708805f0076386c1268bb48077384419880c31ac603146fe8bd100961a2c7098e170762191c0ce803b1c190676017819d08061e043bf8c5d14f207c43b38771048e0d7431583f4807738440618d6302b603146fe8bd10d16384c01d8df3048e150c3ee403b807603146e2822d175216ec436451b818a37f43458e13087e0ec428d87348a8717248f4451b8186012c3458e13087e02b43c0877d0ed61bc40628dfd17a21a2c7098097049a091c70d8df30a360ffc0128329276a1f2c2e487288a37)) (q (ReplayFast.packedGroup 6 0xf5483c82f9013e1f643d18dfb12550516200869f1e0e252c0a288fb133e10cc28484010cfa0c9c3ab89ad0f49051631e840112963c1c16d81b50cfa1f8436887a50e4a1d7c3e8847d00da3ec40a2827513ea46220a2cf0701f246fc34186a301ca10fc0a2447d925e37e404f890c889311cc326444585aa064c6c4843f800e38ca21bcb2f039e284a060c313018110c60e6861a873f009c5549150816f02dc05e8c04821f2634087839e80cb0004030806500c6394c8db8812869f12e41a7442f9d7a4d5c090927681a70784069442190b230fc083441183c202a461c4405a0b64e642bf43f587b2469211ec263187e08f21e6c095202d0e7e5c3811319c50de67db8669036d0dde2dd9000852f255c53383c50772389a0f1c3a1074600940f1421ba62612cc267837921660ddc06d803f23020a5c009836306e6009c10d80f101f206ec92f8f071d21086e26790b30692086c1bc84cf24d213cc859800906e60e7c2718b1c873f004c7dc87d10f5603c4859803f23020d8c1bb80db004e0dcc1a4801301f206ec92f935886f34c4c26784f32222002214bc2972625086e342821a852f03c4267869f052e0f3426990b3073e002426f8b1d12c60de42928ad4873f001c267869f052e0f3426990b3069200fc36580130d0a027c3e887ab0b4a16b42c381b501f217dc271839e879b0a5c26783cd0d0a086c1a490b3253d0f3614b929f099e42cc3f185250d4e0de4556429789c6133c14b83b192ca148c57e4297a302123c8599111052e00fc1a4836306e603e452380271676069c34187b1073f1b2c003821b155617f4590438b85a64dec027438981b6429c0a3803486f7070c151435d89f216021a9ca97044d0d3e71b827a822f38ac08b88ee8587417459642c18bca30ba09dc2f70c761cdc09d935e856f283467542a78c7214841aa82a6852f123c7e787de84e706ec1214271838645a20a8c63702a1090637184f70481092e33882418b021b0211ac617041d089e1698a84843f061c2e041658d220592107caf704e507f605a913e836f14840db410b8a4a042a0aec59b1ea104be2c98436825314ac468412395ba2b2a085c63d0821033e1598e62819301044e140c39d0e19ac26540b98d7e0b4c57b804e813f03947dc407b8d320b4c492404785820dea01bc1eb000500ae2ba812e805300a4146802b01e226dc01b8f811f120ad403d4037805604b414689b701da03c447182a11f1a06ec54f8c4919ee011c14b80c2805700a4015800d01e600fc01e8037013e058c24f80f9069e188c7938b9e813f00ac00680f3006a0b5401e8029051a3e6a03dc501160d00ae014828d26ea00ac125807b0542027c6878cdf000e419c7728d6f17ee043467e409fa6ea00ac125807b054200a414688e31376188404f802514b221b204fc02b0496238c9ba807b054200a446c8aae80f70a34471809f064a3e72015d37500563e0416a809f23de01ea04fcf8102520b5203dc02b1f020b549ba8029051a268c15a810b254e027a037c21f00f60fe4825402b842e4dd4014828d11c60b5c15081c30376188c7938c171cea02e40fe8fb5045e081c65b802b01923df401389f90eda1cb40678d4f1a260574091871b0dfe1f140378a5506ba083a064c6230052238c01180c91e7a077443641fd85420a3447190cb05de036c013829710d9058e32188231cca090a0acc353001104a6014828d0c42398c11f410b80523d52064c28d22e200a453940c380520a34918862123aa140473886191d9a2b5c6264047808e0a3484e8ab4808f0b0c1628e5080530a3413d80291f02089c0e182ef04be188c79383911f0200f447181bb01b604b479e80350ca60e2476a87ad152900a6150827b11c60a34383821505aa0ec4062802922f2188c17482b505720bbc04a824101b6196402380f101e608d48a38908808f0854471828d0e0e0b541d8809504f6031432c80290482190c17780db22f23c9c31182e9056e0ad415c80c907220dfc02380f901da0e2c8a3824904e20e7a023c37f069e2d82014c2d504f60a34471822b044e082402382eb01b600a43118de30c422be401f8539025203d2014c27b0456089c146804705d6036c061821511c61c1c16a83b1012a196410480c501920e4410b810b02c607f41bf83cd0ad2009c1ff80f900520d3c7808edb1b32331c6188f0902b23bea1e6c28d008e0bac16a81fd136e263a1e1c34114d10e2e42c8a950d36451a138c0110a020f0a0fec27b042a0e44471828d0e0e0ec4062822b044e082406d810b02c6030c04a8659019203c41c58f7d01f247bc1c48b41234645ac69c88b304e1058e47181630a6e475c4a0416382c600445c5898e82c727e46d7410b94f6171c6568a50818717ec7938f4514f6171a023c21511c60a3438382d50762025413d8659044e082411580c5019202b41c882b9056a0adc02383f502163c9c0728a7b1c52171c6568b4123464bb41cf87ff079a030a085c27b042e0854445810b0be24d742f9410b99f22f8c54a81fd00b200c402a8c4b17c2058c5cd844104ae042a1fac28d0c46378c2d88621152619ea1d8d04b0c1d0e4610a8707019a421c4ca8ae2870708549d2435d8ae21b94873847b1eba3e1a196c6111c5d0cae34c828b20790c7e1808a8e861f24dc4b342e78a42439216dc401061d0b6607880f884fb) (ReplayFast.packedGroup 6 0x1f4c04f405780b2001c02e88db00ae234c00b809f0fa21d24097829313e64a9a02ec05f00ba3d5a03bc2b3257d01be34d80dd27fa009a02dc09f218a431a02cc87700fa01bc03b82f900b601640bf81411022485c3ab871f0279050603b806f00fa05fc17c88e900b601641698183105225ac646881f099e2094291848909421c840a0418380de01f403b90c30e4e1e9c6fd882480fb01dc17c805b00b2017413a818300fa088c36581410e4a1d74807418382fe01da03ec7390eb6403a03bc077101901be470806f00fa04be02d805d10be43ec43b407d80be01743a587b9218e3d5c46d88e9065a234a037c87700de238403e88a711d204bc03b805f00ba203446682f90a4a14a47018d3111a504be37188cc80fb01dc17d807d101a017c02e82f921861c8c39387b9033901f631a88a680df21dc474852d0c8644040378497092a01f2037c1c5030623a402b805b00b200840068023053604c45158c91221e01bc0974183838a14f4474852d0c8644040c180d700fa14b41fd836723b2261a0c1c07700be017440688cd11c2141403e82f903061c9c70187a711a608342ac41c591d214b4321910123ee143c1fd807d91d201dc02b805f00ba203446688e10a0a0be428f87231c061ee44698f57038a01f2093d0ff01da082467b8df680ef23a40938076832b1a642b6407780ee08840ca419d8c5a197c368419580b601740ca887710be402c34788c0832b233429f88c0825f0b4c63a407780ee14bc097812d02a647ac02b812d18f6016c02e805918e208242fa92df0a5e4bcc0a9412f8a5e01dc02d805900ba21dc1078c71269231dc180885e80fb04bc46d40778292020c4668877114e01f4004846500ee0bf41838301109647cc42f407d919a21dc02d805d03ca0524041852f114e01f402b805f0e2236cc470853d073e18d4922849511b6145430a819480ef020c297821d00ee01f402d805f00ba35546a38d5104ca0674388845902f611aa10ed10b1e4a4cd2107c8cd00b60174096887703cb217c87d830107a9067628e805b00be016402e887711c2217c31a90fb081e1de43a64195a3da442c19b83e8824f016c02f805d033a4bd40938231032a05246a241958dc619748f692f50462202402d805d1b660654283850b270e151c0828cd51a86017402d8d4103ca2bdc27d8d9711b6194c6a48d4b09821f0c2e588b7113e22f424d89ae83cb016c02e84191a8e0ea45c78881022222346a44195832a062c16741958a6a1b8c2bf91cd09f61062093c6e30cba016402e8127084a4ae48f68c9b0a1632840708c61098e2302093c05900be049c97a822f190e08ac655805900be07c45b24127a5ea08bc115853500b601640938c7302a631b40ca8e3903ca31ba0cac18d03164bd411785350dc6081c6518c030af613ec2ec4127825a1b8c32e8e39024e142c98a90e101c2429c8e6844f23da01641ff83452322236c10788c1043a0654635421d80b2131c66686db1979083e64a8cd10ba6332a0ced2f50dc6067410784fb087e0874224841b028e31ea107c19d01e203b497a86e300be016402e820f06fe0e1420d842b11a632742368d56841f1b8c2db85bd0b024f6c35f419d81e24bd4318820f07ea06740a4841f08fa09ec219447d88fa015402f805900ba24645b28b59089e338423f447d80be016402e91ed193a2d9446281eb192510ce02f8059194e32ac5ad83af23da32a220fc05900ba219c40c888511020bdc13a88150791067629a805b00b2017420f815318e22d4c0c688c5033a31bc0f58c72883f083c97a858100b6017420f8d211a7d107e02d805f1a990fd610792f50dc6016c02f83f50b0210cc23e841f1a9911f629a805b00b2054c63d8c7916a615d47bc855b001110ce0a3814901c210cc20a850b239910ce02f805918fe2d940868c6687eb14d410e83f5028e161420b8432843b14d40a6821c87eb016c02c8c7d18f22d4c1e2c3c50011083e29a86e315ee13ec21f84730892083c66983e7059e0fd221fc6e309f63ef429a80ed08fa10fc0a3857f0a1610ca23ecd59157d10fe02d805902a631f45a9905b0222316a219c05f00b2333c63f811316c90f563a787fb1ffe230217dc51f0a3a201a16dc01b004628bc7244225844a2d041138225168245a434c82d3051606fc52c8910844b08944e98a89013e1f6c3af8cc5102e027c4bd822515120b6c13a89d285b71f6c3af82251262229454442258b3a058411286430d3e3f7c372861b04362cdc59f809f0fa21eac54480e50d3e18cc78f81b512f6128c9a18f11005213d45874225966e0394544809f05b606d43e887ab0436089216dc16101f1089687a8f1f0b5a2bac1aa9199161a03c44bc4145851a45c209dc13b028a001c04f87db0ebe13c411292f912dd08964dc8932828b03c409d8217028a0bdc17982db044a2914502898a85b724b44fb8928844b085c1104145800e039406b863b1d2104ee0dc800701ca0bec31d86630a3e3ee43e887db0f561d7c78f8a7f0276403a07dc2db036a0514003863901ca10cc07d82fb1a4d03ee21982db036a051400380e501f624b417b8275013e08943e840fb85b606d431c8ffd000e039428e80fb07aa249c498869b237d10ce16d81b5028a001c07286391ffa10cc47c88fd0d0a147407d869b200646fc4934433800e18e416d81b50a4a)))) (q (q (q (ReplayFast.packedGroup 6 0x18141c9824f1c9e11fc00d80050c0a0e4c2b9840900f6007e3118f271d55006e00d80050516007c34d802d0b2600ec16982bb23fe16ec95387e9002e00a481284b1141e04840c88569113a0a5201dc5930d360a2c953828b0fd22b5c2588a0f2112266c2dd88e300d64ccc032402d803e1a6c00d828b005a00ec01f80d9207a12c433d871d064900ee01682d30c4500b600f803b000a057434d801b05163c9c3f4809d057617cc063802d1ff2026c08b40c7803e0a2c34d87e9176d00ee34d828b05a60cac7ba879109561fbc33d401f803e089c00f861d1966006c002828b00760b1415d87e9013b3aec60b8bb7031100ee00f861d1966001401d8ebb182e0ee446e86188077006c00f861d000a0a2c15f82a10fd240f45db924f01e200b42119073018e1b942378477087608fa00fc01b003e00ec04e82bb0542040204ec005003e006c01d800d1d76305c1dc88dd1d9900ee00282d3139a1eb406c8916803f18842dd91688037007c169801b0c42006c01d801f000a0a2c34d809d031e4f2c0eb85dd034d045e3f48116834f00fc1458ef91a01063e169869b056a00a4311890f0b263fdc2fc41179efa40f204ec005003e00ec00d809d051603c434d82d30fd240f400b8029032215a45f48f590529027601f869b013a372c07a859301b9027601f869b051603ac258809d05a201ac192409d8d360a2c2ee867a80fb38cc010c117027625a200dc03b000a0a2c00d869b02ba00843f4803f216203c425b8f7d011e02640c7810e8043006c34d803b003e0b4c7938e290b2618fc744401b803612dc00d81ab003d006e01d801f05a60014145802d00360ae415a81d3216a03c4035803f01d62f1c19d809c80370014016803b003e0b4c145807d05a219bc0d9801d004200940d381ad01e20254054801b013906ce01681b303a747540e985ff2685074e00b8b410ca6468c3038f2c836703c44e08aa5128217fc0878dd320ea08fa0d6c01d004a069c0d980f1013a44340148210813b17fc9278423211e043a03ec01f05160af403e81dd003a00940d690b5034d01f600f80cf057a00fc002802d0516026c05281d30fd215a47be8027222a422c03e80df2175010678981dc80770a8400fc28b003e1a6c91882cb03ae01ac1518d3d008200ec27583770b6a02744e688f68083075c34d8005051634f401d837723aa140494c8ecc80770a2c57c82da803f0014145803b05960b1c34c93db0082311c8b281a10f5a026c04a80a9003e1cc400d80230ad2419c46e89e2833b086c766403b80761884145819c80770a2c01d819d8d320b347e9916880770a2c01d82a283130ee4766403b80520a2c7e980051fce243c00f827f10d9007e3d6837b1c9e17fc01d86d91d76305c1dc8ecd0ae6140a00dc18908fd00360728bf2800b007c0ce81d5000a0cd45df828b007e24fa002c335000a2efc145801b001a4e9c68f890f05a217a468041d5803e03640ea419d803e00840ce81d5a74e029c08241ab85a614020ced3a7000a0cd45df828b121e0b440eb83a0823f4eac4614005866a0a2c0d58005023e0672002c005274e117c19a835b0741069e010800f048a4aa2002c33511c62efc0149169034e001479a41c583762a0a0d5c3350052238c14582d304e231245178dca833b238c01f8026803f06ac01280230516007c19f8011038a0c941d180a903ba029c94a8097110606ac145819d068107160d5833f0022008c00f828b038a0d0419293b3033a12320e2c28b05720d020d5c1ab014e0e720d5c1ab038a0b4c1ce80a900520c5a0e2cbbf05160e741d080a7038a07542f285db1ad507161ce80a7212206ac169850107422efc14582d1095a17b20d5d05f074212345df828b1f06176c2f292eb1452426c918419d8d32178c3104183985e08f20a0cc55035504f62ab9098825f0c4c6958176816f3e044aa90ca816b1b8c27b824b222d02c68d983fe8117022c0f581f71c81022e7028e9480fb104c9ad405f845e2ea202ece07022a188202dd181091e0dcc6cb80f1039a016c1508e3303263b946eb405b86e6365c02f852b0a7a143c03e8b27039a0fec93a80f100b60fc407584cd1682468c2c686290ea603c40e68cfb00ba1f1a03ec52b00be14f428783f106e6365c07580f1039a236418884cd24ea2c9c02d8b41234616343148cfb00ba435a02fc0eb01e62f1c1b98d9701e207340bc805f11b22ae4266867b0546194c8d1869d05720d3c71981931dca35ea02fc3731b2e03ac0bc90b301e62f1c07881cd00fa0c4456284cd225e49d402d83db0ca6468c1a383fd00be315c6688d37021a0c3c0c98ee504f635da02fcb410d1a0dcc6cb80f1039a142c84c8bf1116a017c81c407d86e6365c0bc852b01e207342cf82a1053e01f45b7907b182a2ec40458347072e05d2045c3731b2e03c47b4802502f207341fe833d0a1642642a483e91f1a0c6c81190190c26084c640825080fb0ca485984cf0a56365c1d384991726143c5a78ead07f60cf493a808b1d7232d4019835f0ece1bf43c0807d1d8a276421e80b50816368c86e846680fb482c5dc8d1080bf07340c880eb00bb03c40e6805d004a12447e28e3303263b9413d8b4680bb073446c84cd0ca63b9413d91a31695016e4a88c4312e1016605b80b11905015e02b8059000e016c470405791c2016400380570f7a) (ReplayFast.packedGroup 6 0x27e20bcc28d07124cfa09fca6507ce0022094c297144e23b409f891507561742060c01901ad028e57b8b2280fb006400640598cfe3892019d23d1239006697f80f1003243ac88884f50066028c0948059000e0b5403e80c0825300cc003801921d603c40518129007a2ea488884f500660b5403e819304be3b946b7412980663e72091c79f1bf625fa051d11109ea070202cc8050251006602c911107c600641fd91810c3603c407580a300b5006629b80190c35016688884f506da460401980f101e603ac13393b1088900ce1b68401030a11d423981d304f6048c8c09111091e4bfc1eb83e3051603c407980eb02f20c940c9907b00fa4ef49d889750ca6368464180591af236646718dad006614240aa824d089604ec2ae4123830a048c150836d27e20f8c9db4123a1d606141b6853702460f8c25d827d27e1074e0c28473038207360e684f90236089a0e0c6e5184d06160c2864306da14dc0ea81c103a60fa427c843083ab0614321853706da4d5424790ed1f3106160c2915925fe123c8c0828b062203c407980eb04f6064c03e83250c364ec46af88ab1af106161b6915925fe123c8c0803d051603c415080eb02f20c940c281c90c364ec41f48c691f0e0e920c2c18511b1074e1b6853707ae0b720dbc275136106ce34c86be835b3aec0f78c0c83570e4c00440b98d2e1b8c05c407395ee01ca0d3c6cf063a3c8a0cec2f105c100160e18a3d01d219041468f81000a349408a8209250a033c0c14005801200147c4419b8c2e1a649bd419186aa16ac0db404f801a013a0c7c6330f0d062630d87f081f703ec479415780b6003208dc5a10019045e1de8008820f192459c410185e207fa070c009001a01544f58313181103760bf91b523b6485a063c8e3051a3e043f78c4f007a017c53740af860e0b9204ec21b0361022e0068006801714cc0058473081902163f4843480f721245858484805700ac18540738dc616041004071811601ca035c36b04c101864f88057837a2a0a023c017001a0a8400f402b8ea200aa01fc05700e100be02b86e8805b015c387402b80ae1c3200fd0890b2600ac00f80010d3600b40178399240d00ee0748026805f07643098bc90f9900b63098593003e4224000869b25d647fc1cc88d880571a6c8448365003e00042c99206803f4224309802b003e00b422a859300c900b6309802b1d76057400f83ed005e0fa2015c613003e17ac1cd886d13da196200fc01f0c2643ac2c9869b0be21f341ad91ed00560f5c1e88f7525564e4c84a8447118a46dc5f389d68057184c76385930be243ac8f6802d07a600aa016c6131d7e43ac2c993930b7e3abc46286d308062f9c1008af08057164c3098f7507de3144016401f8056007c2c980170c2605749a58ebb03b2086c7668bc9005f184c60b83dd0b7a3b1c0178ebf08b61342017c43d074e17249d183310ed21dc437d86130b261a6c06e89db00c232dc1f9940700da07f2016c0dd13b5007e30990eb07360e6400f8ec704360e9c2cf8ecd07a63abc60b83ff005e02ec2388ebe8057164c30990eb074e167c34d8ed50be21f341cd8399003e305c763844104363b341e993931d5e23141ff802f17ce1dcc75f401f87ae067200dc0e9127900360048005800a006c00f82d3005a00ec150803f049e15cc023800d005602bc0358b1301f101ae32986212346041a015c0af0852105c69a8f4f005600a40358d23047d01ae329861f10662752023c01f007600b401f824f015e15cc15082d300360014023846f0852105c69a8f4f005600a444e8f2702ba0864032859900d620cc4168f7d0a0101ae2f3823e80cb1a6c9a5920f0bdd011e34d801f007600b401f824f05420b4c002828b0052011c9b08500808f02bc2cd85990b26191431186dd1bd615a47f8823a807f007c15082d30036001412486231bc6005c3208ee504f6209a01dc01f00360b4c0028a65033600ec02382a11bc61b4c36b80af007e2fea023c01b000a066c532801f05a60a846f186d30dae02bc857803f8c46005c6988ee48077006c002801f05a600ec0cd8a65054200ac6f186230706190400b8ee5215e2ff201dc01b000a066c532801f05a60ebc1d582a10056378c31183830c82005c7728c00805b007c169803b005a064c27781a5007d00b601d801b000a007c0168a6505a611ec0cd86230b72287201fc01b000a168a016c03b00360014532801f05a600ec00d8005005a066a01dc01f05a6140a016c47b0057046c311401f803600141c98605003e00ac65d401fa11200f400d80050c0a0e4c0168b5d084e00ec00f8b170109007e844801b000a0e4c302802d16ba00fc01e84270076020c1e6801e807f00f4213847b007715cc1278239226d00b601680470076006c00283930c0a4224023824f015e279c01f806902fa14d40a980630ac203a4078803d18ca0a2c07085010d32273403d8227264e085c0dd8c4f00de09ac8de824d11ca01546058b7902ae303a023c03f01e2006c00284fd0c0900fe016801f834a007c01dc01b000a0e4c7fc803a803f001400d801f0d32273412080468077006c00283930c0a422412785b91d5627343e6800c805b006c002860507260254054802d079a093c727847f0036001430283930ae60a2c69a890b12d6007a016c0a9012a006c0028393090602a404a801b000a)) (q (ReplayFast.packedGroup 6 0x4a8401782fd102d0046003800b00261a7c018864301060ab404580ed150e0674017803b00460042018cbdb0016004c0788161005e2a1c00582f11d223824584402f80162922010c1c7002d002e010848f000e00bc31c80210016167c34f80e5013e1f443d5808b051603c407c81b50b4e447c2d685870692365c01891310326060430d8d8880630084078800b054203e2017c00b15de004c7dc87d10f5600840058f1f036a0b62010c0070042002c072859f17b6027c3e887ab006200bc03f85a7036a03e40288ef900c228d203fc0510016167c5ed809f0fa200842c58a3314c23c440b0894c805f00c404f87d30016167c33e8bdb00a22bbc017878505e2298a017c0e5013e1f443d591cf069a0d6478f86850f9e002c24e819f0512298c04f87db0ebe1f3c7a088431ff640340b3844d017a056c12688a3005d014604f87d10f121eac07283788063002c566802100620144399806080a34524018802101da002c56c809f0fa21eec3d580e50cfa1e946d98b11239e3c7c20381b5217e30a477c81fb0f860a5479e4031801603e4072809f0fa21eac0da8f1f1621002e010800701ca022c00c800b0d3e167c008898f00470d8400c8de524860a849fe81888023004401180250032190c0b1898f0e7a020c1c8883a8017001c005808b0032008404f87d10f761eac07286430d3e00c4319858b239e3c7c1a481b5133241a403f883b0102009c06f8a210516036432186330b16266400c90691076167c1f890bf03f6414c043908104ba4f2c30d805080ff1a7c00380e5013e1f443d58f1f036a008404587bb239e0d2409c80758c8614cc239842d06ae06f2018c0070016022c00c8021013e1f3c7a080e50d3e00c4834807500fe0abc010407f8a5a0dc401389a31fde47da03ac69f0042001c072809f0fa2022c005803100321f6c3af867d123e01fc365897d1e1e01d203fc91f0fb61d7c3e9859f0f0a09544be9211149901d651c921114d500c61d386430802085c2cf81350a76020c62480ed05fe152c2398f7700763f7c07483f9004e0a84139880b00a610ec3838e3902a602b428681051f76186c4918e3b03ce00c403a87030f06119c2208be28077373401d400b81160064010809f0fa21eac07286430b3e1ccc142800b036a3c7c42d88c9225a21ca028c0192716014437284ff082a0f92028c47307d10086003809f0fa21eac010860b00a2027409393c5149901460108007013e1f443d5860b278a2a2a010c09d00a2167c33e808b0042152c003809f0fa21f6c4b9875f00fe02fc00c80d724be1e9203fc0210a96182c04580510b3e254c09d80c11d2100864d28021139604a402881710602182c7dc87db0ebe0c840458019137a167c18a824d200e02f4437844d02b614f43e787d10f5605f434280fb08e6473474886d300fe002c876812b004e06644ea91cf093a0d341ac8289105e00ba0b8c09d132104ee02880070276267404f899712e61f42094c021000e03c404f87db0ebe1f44305812914da0a9c53141298c16027409482a7147504a677e8a34817f262418080be81f7167c92f40218042001c04580fb003213d407c81b527ea027c3e887ab01ca20dc2d64127813e19443ed4021800e039404e80510b3e04ec4ce8a450042401a04ec00701ca167c028809d24be3a4204ec09d0442035c0948007013e1f443d580e501f21c5c56f409d813a03ec09381298032022a093c48f000e167c07c81b5207e1a6c04f87d10f56039404582250696365a07dc0fb000e027c3ed875f024e04a42918900825329b40b888f4824f001c04f87db0ebe0144094812714da05c604688ae8253001c0728d7f1d21049e04f87d10f120d4207dc007013e1f4402887f9000e027c3e887890f5603941d893c512fa46d45884051945a001c14580510b3e03ec4858129024e24c2094c6cd000e027c3e8828b0f9e3d043dd8fa0824f001c072809f0fa21b3c028892709da1e2434d895b2586161c53b81f9138903ee028869f03621a944df40518b3e022c00c805101e203ea028c6850116006436684f50c161a8c85980f10fa20d2402880f8817f06dc190407d803200a2035d07d1f490186297812d21fe205c54f84e5040e049c2a288df233a412a015c07d00c22c24006873305260b5c00c8bdb15ce01ac34d81cd167a004c10d802b0a6213d424790b521664ee44d48b8080572c7c595851d06062cac04f87d90f462c7c34488cf054a2dc48c3855f21f21e8412c81a70c9602fc57a802a80d700641138b3717b60a4c59e92c1013d018603e829300c200341d3806b16063494587858d04e22c54009809f0d0e1f443eb87cf0f861eec3db8f41062a2df489485d505fa18d4221817105d101ae030819b162a011c0308b0f05262c54009809f0fa21f3c3e187bb1e820c5489482fd27da0ba49e681fb07e23d5a030c1c30e6601840ca89f1052629640358ed705261a6466e924900122aec6e2823f0b621aec094406b8c8201ac3998061032a27c410a81d303820ffc3fe86d50dc605d486941bd95c6361a0cac6410526065203ecb3900fa2c420cac1bd0412128c942407d80fa018432081d319ba446459f8b2500120e34149869915762bbc3498b3108f613a428e853f09b23ad42aa82fd0329074e0308ed6838336e442a92490d72213a030c7330526018495341858962) (ReplayFast.packedGroup 6 0x392036c221000b04b400288e30a6a0a345f880ed01d20bbc1cf8207092a145428883fd02f6237c8ce88a0800b01b4297812d0dca1b645f88005000e02b4297812d05fa020c11882e302a64cfc0b680b3255e3412059c03b07e23f84072869b23ca3fb2041c2fd007614bc09682ef0cf219cc33b82930a2a14441f891ed00a61f947f082690bf20392036c6e50dcd014e17782ed02f60a0a019c643143a00bc07c809f00fe01b47ad80530376020c321803280a7014c405933b1d1d01b63aa80830c86017403f802f201a3fec1378187103a09cc01c80338ad20a8477a80e0806300c4036803280f701ec6cd8da503322eb203dc07b034e00245d9407b975601146d040018bf601ec05986971f2a072406180b300f60f4400c85fb0d2e3e5490580011ff21fbc83140c38bf602cc03d86971f2a448424783952126033a059c0b306ea065a059c0b306e600340b885fb05aa030a059c17100f600042fd8f2707a2042c50680b302ba0b52085c01900a2001c23183490e0200440dc810b01e2011a085c5fb021601b43bd873b0cce09bc0fb88710e622d520b8c1c91e4e03c4247801902e20dd41b18f25032a000488a8aa916fe2e24067419597622e4a0b8c44f08a612c4067c52b0a1d030e25b817080f701ec0e08373276102be26e853f060e030a03dc0af039201ec0ca8191166d01ee05781c9019e0a947b285fb00323c9490590ad0632074c59b8a87060e078403d41d3854a3c949058319054a421c0f0860108f20c1c54441c986e621e2067c0cf015e065400c83dd06e6180479292cf163e2cac54384dd030e424c5b88da6819f285c05785fb1646033c27c800c819f1a643618b2f1512061c26e85c11496033c1c88070815f07241ee837303a64ec405781d50c022a220eac0af03aa0be4078860112f5075605783070cfe17ec9bd86830dc6006429886011dba2bb407887990a4a25ea057c6e3003214c45738b1f150e03c4183910112ee18c417c87b30cc202ba0e9c1c906e607362fd93b126f61a640e5ca170c0228520e4c5fb038216047c541c1832a03920cbc37d1e4d05c60e08171182606645b58eb682e307040b8819716d630320e0c1c1182e12dc766819f16d63aea0e0cec7182e05d40d38ecd1d76070468f41c7834e3b1a0e0c4b70a021b8c28083690d7d06fe1d38468837b0e9c1c74009876600220dbc3af0011069e1da8008833f0ee4004419d878200220ccc3bb0011065e1db800880ab015400441958c0e00220c8c60d001106261e38008830b0eac0044175879600220b8c3cf0011059e270800882c70e3400441618c72064202bc057032900164718004818f164c063415787ae246a058c44f016104ee19c818480b7337402d41398d76072a09bc56d1ca104d6006856682533c443ab88ae80fb04dc03e813500320034094407d80fa04d209bc0510a4a011a09ac02b0a46011a099d1ab098e12f467a412b9af235dc6b085cf164504a616a80e0824f021c959412382fe1faa003c00716790476003815681c3001c0704105800e048a02dc00700b503ee003842e81f3001c18f40e5800e2d0206cc0072011030600382f4817f001c67d40bd800e32e2056c007159d027e0038ae8813b001c5644091800e3b92045c0071365021e00391a28103001c75e407f800e23aa030c007165101760038a8e80a3001c5794047800e25fa01dc007168500e60038b348067001c51b4031800e264a017c007149d00ae0038b148047001c9ab4021800e0d241aa8b3d038634942cb8a3d00b9005e0038f1d08122cf2009c0071435004600389d8801709d44fd40078022002c00386310c7e00840098e9101ae03c45704007802e002c29685190b3a001c9318df50043002c008859d1fca002c2ce87be802f004434f90588023002c00b852900460084005802f0b7216ec0458613037e00ac3df803100224d544f987bf00263ee43ed875f0f9e3d043e887bb00723a4478780330bc22c3a01cc9b5254a1bcc19788ae80672c443798b248063004c7ea402f80460084005808b243e1a1400989a1244a498c3df9002805713d467640238b3a002a010c00b0b3a04d40058013002e06fc078802113aa2c44008926315de148474882f3250e2932010c00b01e2005c0df802100263ee43e78f410fa21eec3a486850022498c003828b008e466c51690031cae008c29e91ad1a3627cc08e8305151248cc4e94023a47a210c5444011800e002c04593cd00ce0fec31f836f032e008c01c8ab321d6004c7dc87db0ebe2364008886b0a7a2c040958901126a3d9c4904011801606fc15080131f721f6c3af87cf1e82002c09b899b120225f400889351ece1b6c0194023802e002a008c93500263ee43ed875f25422402005c08b0056008c008801901f2072404880130436008c0158019002203e4724800b0a7a4e6c8df803d0d062ea435090cb0f9e0bf437b400b80460044015801901f2072472489ad043600bc005867d000e027c3e991bf007a434c5d4873107fe029c09990cb20760ae43c2887b09ea252a017c0230022002c783402b804600440058f0724be086c0099321001600ac2918b088057002c4bb40238022008c0058977000e00ac3798b1e80470044009800b005e086c01183010e5e25da011c00b150d004600580110a12001c04f87db0ebe002c54389cf201a))) (q (q (ReplayFast.packedGroup 6 0x302c0648f4f05bd002e002802f0062002402a8029038601cc13d8981185e260c5fb8203001500be0028031005e1fb41898d2b001213ec01989e28073001400484fb0dc614a42c24033851a08da017c005006200a4371802f1fae00cc01c84f7053e001425a86af18120ddc74c81b7033a3a6c0ab8e9c80730014360869718123a7c0cf83c51d36347c74c4033800a00c401784fb0e0e04246c14031800a1b8c7de84fb001900be00280290dc600bc0398c2f20ae360c18d856f0db216e4436402f800a00bc3718f4f000a00a414f825b000605a462a869701722bdc43a8241070e0b040d5402f80523e8c0d0825b000500a600286e3005213ec89a4029800a3e04371800d005e1a5c10086c109ee00a44ef89e500aa05645dd8c0b03720dfc7a789808053001400686e3005e1a5c36084f7017208047c083131b8600a42f2825d200a421c41081aa805f00347c0802f04a6015460681e3074608546e2402f801a3e0418993dc805330246e881f11cd1008e51f82208013001400680310b021a5c0b4802f0052008c0a281ad10da00240668176806300bc0028029004600340a282a10d7e1b8c00181ad10da335c004402f809e3e02014c04f005100ae0a381928053001414682a3007a008c006814511c600a434b83a3012e05dc436402986822aec837926b014e4a2c8a34023800a0a3401486bb054600f4357802311c600340158031005e19ec7c187ef018e06ac3b6824f2242443a018c0050056184401486bb051a0a8c35786b5001a051447180f1189e19ec01886d9011209dc86580a904da448a015c00500521aec14682a30d6a00ac07884d5006314d427e402b805200ac30e402f8cea12b4854402b800a0a3435d82a3007a1abc35a85b90b661b6433d84a9215100a6146800d1a1e013c014802b000a04ec14682a311c618747b686970fde0dda015c005005200ac146800d028a000c43d802f03d6302c08b8185181a495c228861d0d2e41ba014c28d054616ec01489e2805f2fdc1e28e6a80570a34151800d025e02da014c005001a05e407880b50325008e25b8376804300146b782d30aae34ac189814510c218540028d6f090621845d18d730d7605d46ba40138542090a008c193111e10844b08180800b004c00280112326016c6dd84c9009e0dea008c013000a016c08e809104f600a416a813522d9001e0318066800b004c0788011004201740028047005e030404e80070cfe01f4368875f24210046010801100ba022c05f807d000e011c33f8030804301f400380130032008405f80110076162c0c884da8043008400980191e4d008601080130032188a010c0050026006400685670626013c7514017a30a14fc7cf40138046004c03e802b00ba011c3408017000a018401740178046004c015804700ba036409440138056017403f80130046003400b802f004201440198011007206d40dc83ad000d00e60a8803a8043005c01780f9013e0174340807f0a424f1c080826f01b2061c01c80750d0214843f0878f07921ebc074802102c201a203ac26f0d0214843f0878f07921ebc0f980e900420de4034c069000e052424f4013802601e4017401380ba004c03a807700a214840154077850e0bc416b83130ace008c16a8b4d0f4a1fac39f817d0d2203dc18d407585ae0c4c2b3802300ea01dc048827b0b5d01de16b803280eb0b5c189856701ae01d43218121055a0b546248de50c463c9c7514075812200446da803a80d3129424386650a524b94288406182fe0402018c6d10e761e943ab81b91ece470496580308047008c040803b0c6e1b2c363802b00c2004407d8047000a00bc07c868f00d21b7c312808721d6070c00693eb00260d24143811880d31fcc3c491b4801301a40cc8009182101a60e38c1680af14549568510800b015c040803b000e19fc002807d008e017417c87950f8e1e943c286d10f723d043c587270126063c072807f0076001400681c500d203cc6a98061020a00e2034c00d0526001402382f90cfe01f403b8039012a0d2405e93fb00ea01a41169253028502560158de1094d024e02b8081000a01f4003867f00ba011c17c8013060e048a02bc28d06f60b544718005001a3494072808700ae0bf4023805d05f205fc2e1405783860034692805717e2036c08a866f026d020e1488d0e80f3005c0144077851a3bc48788afe80db042418d4053850a20ac0134017800a014c00b806d0442024c01d8631051a238c07680ad012209ec04a8077025a2fc40748f8d05fa0c3415c8bc700f202ac2a28d0507e247b481485f9010501e60c685830afa021c03c40ad851a01b4002805304f63e240a285b905aa21b204ac01f024d019e03385148127024c0c58125238d01b6029801700d9022601e805e80db00143228052802f1b4c002801680a704b4471800500a619d433b866f22cd014e03680ad0a5e1b6400280531a0a14542b5867902a60bac1778f8d03a2031400288c50a5e1b642b58563213a0efa03cc87f1b9d014e03680ad0a5e1b6400280b30a2241442b58153206201e41778053155202541fd808880f3347403c83fb12722a32059c06d015a14bc0028679092a0bbc7c6925907fe082c2ef807911be001c0a9841d0b8902b62978005014e15142888d050cf20fc422b845b05d6443c01d80fb24b20bf45f480839fc2) (ReplayFast.packedGroup 6 0x35c0be8b030d02024c50989cb0092017c02a815f25b5024e024805f00aa2a02048c2751321022e001813f00760fa2044ca772712257a043c509142a486c54340858a7a14a402a857e81072a041838a12810334ac84f405d80ba000a03fc52b074a40cc24884ba800b066c002407d8172001203cc35d000901de1c5800480eb08d4002407382720012037c79b0009010e021800480db4e34002406995ee0012033d0a100090196883800480c73f24002406189f6001202fc6bd0009017635b800480ab1b8c00240518d660012027c6b100090136356800480931a5c002404789f20012020c615000900f630b800480771aec00240378d72001201ac4f7000900ce7e680408063028c002402f80360512016c2a1000500a600d83131a5600ca005c0a7012e02a4229800a804f001427c8021809e000a00fc0050dc613e42958cdd0032238c36c8a1f0c8a06ec1048e8b04be08ea00dc00505a6000a006c7f92591002e60190d28007002c8448002801700140018353000a000c006828b0d32006c30a800b05963a8c604909103ee1c1c734400b800a000c006861503661b4c01481a1003e3e8c156803d03b20a2c34c800b170234f4013806f07322f24534400b800a000c006861503661b5400580db01d2037c0108fad0a2100860028003001600340c98615051621140d28d89004207dc5d24029800a000c14586991221000e01880031f020c4a001c005006200bc0148c5500061854097886c800700d40148c55000600c4017802d0016155c18c8fab025e196c0b6886d02de0f8c1618e6f03d6013201ac0290062195418c816d13c500c601a801b0062415c6844031800a00c40168b23005e006c26e80ff1d3e13e488d8a08806b00c4016800b165d00c6002802f0052006c30a8141096900be0148141006a006c6048029000600bc74c825b210e085474e93a7006100be01780350036302401481b7033a062474d8e9d1d46421c2f280371cd100be00d8035181200ec0178e9a807700a40f08003006a006c60481a71d3a421c12d402f9a3e4ecc0178e98805b00b401a80290b920784001801b00763a942e68ea30c3a370c068825a8077172401d845f0cb500ee00d8c090b923a6c0d390ad1d3900b62e480290036011c016803b0cb6155c230845f068500ee01680470036002c01d8049027a11749798e9f1afa044c6044049800a1724023802d00764e2c024912b0a2e144c3388da88093011c016803b0b92006c0248e9f1a1212fc750404980524e2c2ab8319074a05cc19f8516807700a42e481e10006006c005936d0caa04f401d402d808e00a42e481e10006002c028905700ba015412383e107c605ac02f9099087211640168eb11d923b0405d8403168a1d843be81be805b012412b85d31a1a3ad47538eb301762d143bb80fd0059017e01485c903c2000c2bc85d303d608cc0978e6c80bb000c00d805526d9011e02380518b92194a023d057005217240f080030036002c023805d00be3a9468a8e4500a1017e00185cd0ba6017c686805182d60434028405f8036002c72283db1d45017601485c903c2000c00d800b027a2c64752936d0b9a117475192f307b24682023c0290b920784001800b008e015458c805d00be17340308ecb1da2154c1ec8ec480c3153c2a88ecd07b23b0a02fcecf0a9e3b4a02ec0290036017c752805d1b15017e01485c903c2000c00d85cd00be0f640308ea11de63a7a030c0291a560c64140816d1cde07ac5d2405f8052006c7518d8900bb05b418c40558006006c1ed805500ba3a942e68ea280bb000c02e85cd1b1241dc436405d80ba3b5202ac0550b9a01760f78c1880ab05f46344047805217240f080030036002c123922316324db402383e302d601442a88eb50ba63b22028c01b26da01446c0907723f101462e98d8b20ee05ba023c0030142153c18c816d1b02174c6c5403b8006028491184bf280500a60028029006a02940058f9706263e04146910f010604c401e812d01ea13e44f1403580120c4a018c1a71d3500a600580a5005100be0ce8e9c80533e5c036801b800a0bf400580290d320a2c00682c90596006c08d81d70c2a13e40d991690e5a00f484880e904f215a45c080a70732019200dc00500520a2c17e8699059600141138005001a0a2c34c801f0c2e33740d986d32362006c39640298052180c01783071dd100be014800b109a27ec10f89e88053001417e800b17e2432c7c0828d11c6002406d8263034600f401380291a1e13e401a814b006202dc02f86d90d561ad41a08b9523ca288c01781cb260100be01793c8806300140048617004500a60028f81007a0bf486581a317e2036c00488e30052276c30b8bc725221b12014c28d1a1e001417e90cb04c6000c7c0803d00be3ed44718bf101b6068c01380290daa0a3401886a9010a2e541a080090c2a194c05b800b027e21ec5d8803b02de07ac36d8e7280772de4606816b09822c8a018c2fd219602dc538402f800607b48dc402985fa432c7c081a3007a017c4718bf101b6009c36c852b0296263a005c005005200bc17e800b1a52185c0188bf12196238c06d81a3007a354c013805f25ea263a018c005001600c40148af7185e00bc4c18003039e1c2c4fd400b800a00bc01880290dc60024301816700aa304c27b89df001627940c88159182e)) (q (ReplayFast.packedGroup 6 0x9d44e2801b130a037426b81b11201002613d800f00360044004801300c20052009c27b001e00b4008801b002635e411081a48023006c0084013801a3e5c5b3400f800200140078013150e2cac584818710d22c7a009c005001e006c13d8011051a00bc6878013003200f44fd40198002035c00c8001030e01644de88691389006600080d719b6272c5098bd505ee492a007c01b04f60014010807d00c2073400c800f14ed006607f801909ae415c6814019800229b403481cd00c209ec00d9057023e00a41838cfe802b3a5482b8d0702223012009ccef1a0e00b40f48ce8800b006c0028011005e09ec011819300950046189800b04f6000a005ce1d0065001600d8001000a001c0058a0b130a2844010848909ae0bdc03a8a071c6a0b9a005c00500420004003806100d209ec0178049001e03fc00584d71e6e0234587801124cd003e4e2803100220592005cd331a0607b467a4007800229b453b801b004201f4017804909ae27ec0308fcb15110016000802100c201a40028313000e29b44fd8a7715123fac77481cf09ae3bb49c28e1e800f00840028e1d0042001413d8313000700b4114400180060004031802080030084078800700260002003c0070016434c9c58021008e0fac1b180b107d9002e0788027000e003c22e800b08c2005403d80890302058c0088f211e2e011461e4015800e011c64f400f80020a345c44007802a12c4015852b000e000401d8021005a003c1b1801b005e01247be81af04be0efa00ac02b2165003e010800300c600ac295803b003e12ec33c8491001e022c1fb91eb0749003e015852b0042007c25d84910926006402d80010006032c3778015001e00741cf8645095d0056015852b003e032c37784bb0cf2000400a8f8505d5005600088e301dd000600d80010a9601b400080030042016c0318047003214ac24784bb069200d402089e513060c2431c8011246a1fcc3d58014806b008482b83130c06011c10240018042013c4268053006e00d4001805100be19c482b8d970002043a028c04f109a14c40298051006d014e027884d006a14c43018003001a416c010801f097619c433c849100be03c401683f720ce039c5f680d280a3123c1ef404f8082009e013801f21650106189802720ae081201bc0030a6200d42c240339dd227ea001c02100ba009400183eb004a015402e80210032000c027803706ea0d8c019807101d612c4020867a809f2ec41f640418b362e047bf808f09020fb2019c01b009e03ac0108375006e12c40788363003e415c13d800300aa00cc86981a516fe0102027c04f00420d8c1ba80f1003200dc369802d01d612c4029404f8006008402e802507d5010602e8055004a0104027843703da038a027c65300aa00946b68d671aca35a42a693e6808304ac6b8400380ba0094020807f00360854001803e8083008400d805d00aa00341cd8041011e026404d80f122f62f0c025c1a510c1010601b87ef00820a3c85a404180421b5401282b680230044324801b143100460088fea807b03fc53b401180220bdc183864904ea0c840e787590e82012a008c6490022073c01082f105f217244be8a4d164a03fc078802f009202bc58893e709ae018467a40118c92275400886010cfe00f418386490b920104318864315de1ecc06a897d01e21f0a020c1cf060e0a942e481831c46149c01fc02d047d004601e8107054a19242e48647007e01040268011139602bc4e24011808201340e1910d147e077c008403f93aa070c320910d147e01940ef8055002100f601f803d004100fe08381cf060e192401f804b855203fc592403f8cfe162401f804b050e073c183868d0e861bd43a087b70ff61d6414c83230c921724027848f0085013e0be8d910a7a00ec01582a5164a49740428a4526ee0124099404b8d1a1f2439f8f90807f0c1c327868d0cd6073c7c882ab1f5e1d0c3a0815b0f6e1d6414c832100960ccc261803f0ed606f401040038822000a026c0770005010e02180028093040c001404180a2000a01dc04f000500de0268002805700ec0014025806e000a00fc02106c612c400c852b00ae051c853802b0027006c00f400d801a0104010400d80fa064c297801b0006004c006807d1f2e064c01b84cf009201e49408067005e076c62a800f004a166c30486d90c62121c06b80811f2e457411489df145a4392033c07d23d6064c7cb92810cb2012462785f08027000c00680790006003403e819323d63e5c00980370092006c32e806700e20e1c0a686590786000c03e8193009247ac0768f97056219640a782a101d24a042b4823b0352451a038c29d0005019e02483ff067a195c8f24013801a004c03e8f9723d60084001801b0b26012403986d70cb24a042d4806718aa0f4c57240138006012403b8192801b000c006804900be0154369819305620534009400d801a012402f805500db03c40c9400d801a29b4024805f00aa01b40498f9722ba006c04089a513f62a1c27381b900e23ba46c28c551bb50036024805f00aa01b406b817d010e26f417b800d1611021e024805f00aa024c00d80d702fa021c7cb915d0102139c17b82f100e202444c08e7c80e3051403840878092017c02a806d010e261440089c4810f09d419387570ff22dc4043406d80061b4c150806c8127012402f80550036) (q (ReplayFast.packedGroup 3 0x1c00d803f12aa0e04843888f0072061c04140098006006c1468d0f005e00fc10a87070a4e097c9dd89950702443c066800f040a00e401292bb0349000e00d83130016000c383821504de008400380050012003499880e7009a01840378535260e19c4710913b0a1d002600d800b0626003c004806102120812007cba71b1e00b40fa8d5a8013006c005818714262914178828700d62c62003c001003627ec536802114ee03fc26b800900aa001c03085290626002c2028d1880130004536848901ae005c5404005800200240468011051a00140038a8102aa253c4a282fd136e24d2002c001001200440028509011a) (ReplayFast.packedGroup 0 0xc000804280070014001828d00120bf41748207005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29723 : (runProg 6 (evenMask 217) (s29723,get4 s29723 0) p29723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h56 h63 h64 h68 h74 h76 h84 h90 h94 h96 h107 h109 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s29723 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4062,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1041,(R (R Z5451 u56 56) u120 120),Z1041,Z1041⟩,⟨Z1924,(R Z6835 u68 68),Z1924,Z1924⟩,⟨(R u20 Z2670 20),Z7581,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z292,Z4471,Z292,Z292⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z5635 u56 56) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R Z2080 u120 120),Z6942,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7704,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z519,(R (R Z4934 u56 56) u120 120),Z519,Z519⟩,⟨(R u63 Z1557 63),Z5769,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2292 u76 76) u107 107),Z7241,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3378,Z7810,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z771 12),Z5208,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1760,(R Z6759 u68 68),Z1760,Z1760⟩,⟨Z2504,(R Z7446 u28 28),Z2504,Z2504⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4216,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1098,(R Z5511 u96 96),Z1098,Z1098⟩,⟨Z1961,(R Z6852 u68 68),Z1961,Z1961⟩,⟨(R (R Z2717 u84 84) u120 120),Z7602,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4530,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5666,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R Z2159 u10 10),Z6979,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3092 u64 64),(R Z7738 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4976 u56 56) u120 120),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5807 u107 107) u117 117),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2365 62),Z7268,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3454,Z7832,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z840 65),(R Z5242 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1815 u107 107),(R Z6781 u68 68),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2576,Z7472,Z2576,Z2576⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4334 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1127 u94 94),Z5566,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1987 7),(R Z6870 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2816 126),Z7628,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1378,(R (R Z5699 u56 56) u120 120),Z1378,Z1378⟩,⟨Z2198,Z7007,Z2198,Z2198⟩,⟨(R Z3120 u122 122),(R Z7758 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z676,Z4996,Z676,Z676⟩,⟨(R u65 Z1701 65),(R (R Z5866 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2411 63),Z7335,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3575⟩,⟨⟨(R u90 Z907 90),(R Z5278 u107 107),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1831,(R Z6799 u68 68),Z1831,Z1831⟩,⟨(R Z2608 u122 122),Z7510,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4412 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5604 u96 96) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),Z6905,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2937 57),Z7663,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1471 u61 61),(R (R Z5735 u56 56) u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u12 Z2251 12),Z7199,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7780,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z5023 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1739,(R Z6723 u68 68),Z1739,Z1739⟩,⟨Z2485,Z7412,Z2485,Z2485⟩,Z3620⟩,⟨⟨(R Z968 u84 84),(R Z5422 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1858,(R Z6816 u68 68),Z1858,Z1858⟩,⟨Z2646,Z7539,Z2646,Z2646⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4086 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1054,Z5468,Z1054,Z1054⟩,⟨Z1931,(R (R Z6839 u28 28) u68 68),Z1931,Z1931⟩,⟨Z2680,Z7587,Z2680,Z2680⟩⟩,⟨⟨Z296,Z4486,Z296,Z296⟩,⟨(R u57 Z1254 57),(R (R (R Z5644 u56 56) u96 96) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2086 57),Z6955,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),Z7710,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4955,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u63 Z1566 63),(R (R Z5776 u56 56) u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u109 Z2334 109),(R Z7248 u28 28),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3385,Z7817,Z3385,Z3385⟩⟩,⟨⟨Z782,Z5224,Z782,Z782⟩,⟨Z1764,(R Z6764 u68 68),Z1764,Z1764⟩,⟨(R u57 Z2509 57),(R Z7451 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩⟩,⟨⟨⟨Z35,Z4227,Z35,Z35⟩,⟨Z1105,(R Z5516 u96 96),Z1105,Z1105⟩,⟨Z1966,(R Z6857 u68 68),Z1966,Z1966⟩,⟨(R Z2740 u61 61),Z7607,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4554 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1362 u28 28),Z5670,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2163,Z6985,Z2163,Z2163⟩,⟨Z3102,(R Z7743 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z631,(R Z4981 u96 96),Z631,Z631⟩,⟨Z1659,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1659,Z1659⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7275,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3469,Z7848,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z849 65),Z5248,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,(R Z6785 u68 68),Z1819,Z1819⟩,⟨Z2584,Z7484,Z2584,Z2584⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4358 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5574 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),(R Z6875 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2836 63),Z7632,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4660 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1389,(R Z5708 u107 107),Z1389,Z1389⟩,⟨Z2210,Z7018,Z2210,Z2210⟩,⟨(R u62 Z3189 62),(R Z7762 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u74 Z683 74),Z5000,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1712,Z6497,Z1712,Z1712⟩,⟨(R (R Z2452 u107 107) u127 127),Z7339,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3591⟩,⟨⟨(R Z913 u84 84),Z5292,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1835,(R Z6804 u68 68),Z1835,Z1835⟩,⟨Z2613,Z7515,Z2613,Z2613⟩,Z3835⟩⟩,⟨⟨⟨Z247,(R Z4430 u96 96),Z247,Z247⟩,⟨(R u71 Z1172 71),(R Z5611 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2053 u56 56),Z6913,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2945 57),(R Z7688 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z4723 u56 56) u120 120),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5741,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2256,Z7204,Z2256,Z2256⟩,⟨Z3319,Z7791,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z733 71),Z5036,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1744,(R Z6727 u68 68),Z1744,Z1744⟩,⟨Z2489,Z7420,Z2489,Z2489⟩,Z3644⟩,⟨⟨(R u20 Z974 20),(R (R Z5428 u56 56) u120 120),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1867 u68 68),(R Z6820 u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2655,Z7548,Z2655,Z2655⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4195,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1073 u117 117),(R (R (R Z5478 u56 56) u107 107) u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1950,(R (R Z6843 u28 28) u68 68),Z1950,Z1950⟩,⟨Z2694,(R Z7591 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4501 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5653,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2117 121),Z6964,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7723,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4966 u96 96),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1600 u96 96),(R (R (R Z5783 u56 56) u117 117) u120 120),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7254 u28 28),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3424,Z7823,Z3424,Z3424⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5232 u56 56) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1788,(R Z6768 u68 68),Z1788,Z1788⟩,⟨(R u57 Z2522 57),Z7461,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4242 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,(R (R Z5529 u56 56) u120 120),Z1112,Z1112⟩,⟨Z1973,(R Z6861 u68 68),Z1973,Z1973⟩,⟨Z2772,Z7614,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4578 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1366 u28 28),(R (R (R Z5677 u56 56) u107 107) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u74 Z2171 74),(R Z6993 u28 28),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3106,(R Z7747 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u109 Z644 109),(R Z4986 u96 96),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1672 1),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2386 126),Z7287,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3519⟩,⟨⟨(R u65 Z856 65),(R (R Z5265 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1823,(R Z6790 u68 68),Z1823,Z1823⟩,⟨Z2589,(R Z7491 u28 28),Z2589,Z2589⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4372 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5587 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),(R Z6879 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2848 u56 56),Z7641,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4682 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R Z5718 u107 107),Z1393,Z1393⟩,⟨Z2243,Z7035,Z2243,Z2243⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7766 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u74 Z696 74),Z5010,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1724,(R Z6714 u68 68),Z1724,Z1724⟩,⟨Z2463,Z7365,Z2463,Z2463⟩,Z3611⟩,⟨⟨Z943,Z5301,Z943,Z943⟩,⟨Z1845,(R (R Z6808 u28 28) u68 68),Z1845,Z1845⟩,⟨Z2626,(R Z7522 u28 28),Z2626,Z2626⟩,Z3859⟩⟩,⟨⟨⟨Z269,(R Z4452 u96 96),Z269,Z269⟩,⟨(R u20 Z1183 20),(R (R Z5618 u96 96) u107 107),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2061,Z6920,Z2061,Z2061⟩,⟨(R u121 Z2956 121),(R Z7693 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4925,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R u62 Z1504 62),(R Z5748 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u12 Z2261 12),(R Z7217 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3333,Z7798,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z742 71),Z5040,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1751,(R Z6749 u68 68),Z1751,Z1751⟩,⟨Z2495,Z7437,Z2495,Z2495⟩,Z3663⟩,⟨⟨(R u20 Z982 20),(R Z5433 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1871,(R Z6826 u68 68),Z1871,Z1871⟩,⟨Z2661,Z7566,Z2661,Z2661⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4207,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1077,Z1077⟩,⟨Z1954,(R (R Z6847 u28 28) u68 68),Z1954,Z1954⟩,⟨(R Z2713 u120 120),(R Z7595 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4506,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),(R (R Z5660 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,Z6973,Z2136,Z2136⟩,⟨(R u121 Z3048 121),(R Z7733 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4972,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R (R Z5799 u56 56) u107 107) u120 120),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2348,Z7261,Z2348,Z2348⟩,⟨Z3443,Z7827,Z3443,Z3443⟩⟩,⟨⟨Z811,(R Z5237 u96 96),Z811,Z811⟩,⟨Z1794,(R Z6775 u68 68),Z1794,Z1794⟩,⟨(R u121 Z2547 121),Z7466,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4316,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,(R Z5547 u117 117),Z1121,Z1121⟩,⟨Z1977,(R Z6866 u68 68),Z1977,Z1977⟩,⟨(R u62 Z2789 62),Z7623,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4602 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1374,Z5691,Z1374,Z1374⟩,⟨(R u74 Z2180 74),(R Z7000 u28 28),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3116,(R Z7751 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z656,Z4991,Z656,Z656⟩,⟨(R u65 Z1694 65),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2393 126),Z7298,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3531⟩,⟨⟨(R u20 Z877 20),Z5271,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1827,(R Z6795 u68 68),Z1827,Z1827⟩,⟨Z2599,Z7499,Z2599,Z2599⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4404,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5594 u96 96) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),(R Z6883 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7653,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4698 u56 56) u120 120),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1459,(R Z5723 u107 107),Z1459,Z1459⟩,⟨Z2247,Z7189,Z2247,Z2247⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7772,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z5017 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1732,(R Z6719 u68 68),Z1732,Z1732⟩,⟨(R Z2478 u64 64),Z7400,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3616⟩,⟨⟨Z961,(R (R Z5310 u56 56) u120 120),Z961,Z961⟩,⟨Z1850,(R Z6812 u68 68),Z1850,Z1850⟩,⟨Z2637,Z7531,Z2637,Z2637⟩,Z3863⟩⟩,⟨⟨⟨Z288,(R (R (R Z4460 u56 56) u96 96) u120 120),Z288,Z288⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5623 u96 96) u107 107),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2074,Z6924,Z2074,Z2074⟩,⟨(R u121 Z2963 121),Z7698,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z497 12),Z4930,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u62 Z1516 62),(R Z5756 u107 107),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2282,Z7225,Z2282,Z2282⟩,⟨Z3372,Z7804,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z749 71),(R Z5047 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1755,(R (R Z6754 u28 28) u68 68),Z1755,Z1755⟩,⟨Z2500,Z7442,Z2500,Z2500⟩,Z3677⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R Z5438 u96 96),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u109 Z1899 109),(R Z6830 u68 68),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2665,Z7575,Z2665,Z2665⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4074,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1046,Z5454,Z1046,Z1046⟩,⟨Z1925,(R Z6836 u68 68),Z1925,Z1925⟩,⟨Z2674,Z7583,Z2674,Z2674⟩⟩,⟨⟨Z293,Z4474,Z293,Z293⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5638 u96 96),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R Z2081 u120 120),Z6944,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3018,Z7705,Z3018,Z3018⟩⟩,⟨⟨(R Z540 u76 76),Z4935,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1558,(R (R Z5771 u56 56) u120 120),Z1558,Z1558⟩,⟨(R (R Z2293 u76 76) u107 107),Z7244,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3380,Z7812,Z3380,Z3380⟩⟩,⟨⟨Z774,(R Z5209 u96 96),Z774,Z774⟩,⟨Z1761,(R Z6760 u68 68),Z1761,Z1761⟩,⟨Z2505,(R Z7448 u28 28),Z2505,Z2505⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4218 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1100,(R (R Z5512 u96 96) u107 107),Z1100,Z1100⟩,⟨Z1962,(R Z6854 u68 68),Z1962,Z1962⟩,⟨(R (R Z2718 u84 84) u120 120),Z7603,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4541 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5667,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2160 u10 10),Z6980,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7739 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z625 u45 45),Z4977,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R (R Z5808 u56 56) u107 107) u120 120),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2367 62),Z7269,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3455,Z7843,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5243 u96 96) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1816 u107 107),(R Z6782 u68 68),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2579,Z7480,Z2579,Z2579⟩,Z3762⟩⟩,⟨⟨⟨Z88,Z4342,Z88,Z88⟩,⟨(R Z1128 u94 94),(R Z5568 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1990 7),(R Z6871 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2818 126),Z7629,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4614 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1384,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1384,Z1384⟩,⟨Z2200,Z7008,Z2200,Z2200⟩,⟨(R Z3121 u122 122),(R Z7759 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z677 u10 10),Z4997,(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R u65 Z1703 65),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2423 u45 45),Z7336,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3577⟩,⟨⟨(R u90 Z908 90),(R Z5279 u107 107),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1832,(R Z6801 u68 68),Z1832,Z1832⟩,⟨(R Z2610 u122 122),Z7511,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4416,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5605 u56 56) u96 96) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,Z6906,Z2030,Z2030⟩,⟨(R u57 Z2939 57),Z7665,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1484,Z5736,Z1484,Z1484⟩,⟨(R u12 Z2252 12),Z7200,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u126 Z3302 126),Z7781,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5025 u107 107) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1740,(R Z6724 u68 68),Z1740,Z1740⟩,⟨Z2486,(R Z7413 u28 28),Z2486,Z2486⟩,Z3632⟩,⟨⟨Z969,Z5424,Z969,Z969⟩,⟨Z1861,(R Z6817 u68 68),Z1861,Z1861⟩,⟨Z2647,Z7541,Z2647,Z2647⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4110 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1060,(R (R Z5470 u56 56) u120 120),Z1060,Z1060⟩,⟨Z1937,(R (R Z6840 u28 28) u68 68),Z1937,Z1937⟩,⟨(R u20 Z2681 20),(R Z7588 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z298,Z4490,Z298,Z298⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R (R Z5647 u56 56) u96 96) u117 117) u120 120),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 Z2097 57),Z6957,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3022 57),Z7713,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4959,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1574,Z5777,Z1574,Z1574⟩,⟨(R u109 Z2336 109),(R Z7249 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3386,Z7819,Z3386,Z3386⟩⟩,⟨⟨Z788,Z5225,Z788,Z788⟩,⟨Z1765,(R Z6765 u68 68),Z1765,Z1765⟩,⟨(R u57 Z2512 57),(R Z7452 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4228,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1106,(R (R Z5517 u96 96) u117 117),Z1106,Z1106⟩,⟨Z1969,(R Z6858 u68 68),Z1969,Z1969⟩,⟨(R Z2741 u61 61),Z7608,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z333 71),Z4562,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1363 u28 28),(R Z5673 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2164,Z6986,Z2164,Z2164⟩,⟨Z3103,(R Z7744 u28 28),Z3103,Z3103⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z4982 u96 96) u107 107),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u1 Z1663 1),(R (R Z5840 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7276,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3501,Z7849,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5255 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1820,(R Z6786 u68 68),Z1820,Z1820⟩,⟨Z2585,Z7486,Z2585,Z2585⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4359 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5578 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),(R Z6876 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z2839 63),(R Z7633 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4662 u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1390,Z5712,Z1390,Z1390⟩,⟨Z2212,Z7019,Z2212,Z2212⟩,⟨(R u62 Z3191 62),(R Z7763 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u74 Z685 74),Z5006,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1718,Z6529,Z1718,Z1718⟩,⟨Z2454,Z7342,Z2454,Z2454⟩,Z3594⟩,⟨⟨Z917,(R (R Z5295 u56 56) u120 120),Z917,Z917⟩,⟨Z1836,(R Z6805 u68 68),Z1836,Z1836⟩,⟨Z2619,Z7518,Z2619,Z2619⟩,Z3840⟩⟩,⟨⟨⟨Z265,(R (R Z4434 u96 96) u107 107),Z265,Z265⟩,⟨(R u71 Z1174 71),(R (R Z5613 u96 96) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2054 u56 56),Z6916,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2947 57),(R Z7689 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R Z4724 u56 56) u120 120),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5743 u117 117),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u12 Z2257 12),Z7211,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3321,Z7792,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z736 71),Z5037,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1746,(R Z6728 u68 68),Z1746,Z1746⟩,⟨Z2490,Z7421,Z2490,Z2490⟩,Z3645⟩,⟨⟨(R u20 Z976 20),Z5429,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1868 u68 68),(R Z6821 u68 68),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2658,Z7557,Z2658,Z2658⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4200,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1074 u117 117),(R (R Z5491 u56 56) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1951,(R (R Z6844 u28 28) u68 68),Z1951,Z1951⟩,⟨Z2695,(R Z7592 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4502 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1274 121),(R Z5654 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),Z6965,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),Z7727,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z564 12),Z4967,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5784 u117 117),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7255 u28 28),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3425,Z7824,Z3425,Z3425⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5233,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1790,(R (R Z6769 u28 28) u68 68),Z1790,Z1790⟩,⟨(R u121 Z2535 121),Z7463,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4244 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R Z5538 u117 117),Z1114,Z1114⟩,⟨Z1974,(R Z6863 u68 68),Z1974,Z1974⟩,⟨(R u62 Z2777 62),Z7615,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4594 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1369,(R Z5678 u107 107),Z1369,Z1369⟩,⟨Z2173,(R Z6994 u28 28),Z2173,Z2173⟩,⟨Z3107,(R Z7748 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z646,(R (R Z4987 u96 96) u117 117),Z646,Z646⟩,⟨(R u1 Z1674 1),(R Z5848 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2388 126),Z7288,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3524⟩,⟨⟨Z859,Z5266,Z859,Z859⟩,⟨Z1824,(R Z6791 u68 68),Z1824,Z1824⟩,⟨Z2590,Z7494,Z2590,Z2590⟩,Z3783⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4380,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u7 Z1145 7),(R Z5588 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2012 71),(R Z6880 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7650 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4683 u56 56) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u90 Z1424 90),(R Z5719 u107 107),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2244,Z7173,Z2244,Z2244⟩,⟨(R u126 Z3201 126),(R Z7767 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z702 u94 94),(R Z5012 u107 107),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1726,(R Z6715 u68 68),Z1726,Z1726⟩,⟨Z2472,Z7378,Z2472,Z2472⟩,Z3613⟩,⟨⟨Z954,(R (R Z5304 u56 56) u120 120),Z954,Z954⟩,⟨Z1846,(R Z6809 u68 68),Z1846,Z1846⟩,⟨Z2632,(R Z7524 u28 28),Z2632,Z2632⟩,Z3860⟩⟩,⟨⟨⟨Z270,(R (R Z4456 u96 96) u117 117),Z270,Z270⟩,⟨(R u20 Z1187 20),(R (R Z5619 u96 96) u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2067,Z6921,Z2067,Z2067⟩,⟨(R u121 Z2957 121),(R Z7694 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4926,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R u62 Z1509 62),(R (R Z5750 u56 56) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u12 Z2262 12),Z7220,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3337,Z7799,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z745 71),Z5042,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1752,(R Z6750 u68 68),Z1752,Z1752⟩,⟨Z2497,Z7439,Z2497,Z2497⟩,Z3665⟩,⟨⟨(R u20 Z983 20),(R (R Z5434 u96 96) u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1893 u45 45),(R Z6827 u68 68),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2662,(R Z7568 u28 28),Z2662,Z2662⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4208,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,(R (R Z5506 u56 56) u120 120),Z1079,Z1079⟩,⟨Z1956,(R Z6848 u68 68),Z1956,Z1956⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7596 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4514,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),Z5661,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2138,Z6975,Z2138,Z2138⟩,⟨(R u121 Z3059 121),(R Z7734 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u12 (R Z572 u10 10) 12) u28 28),Z4973,(R (R u12 (R Z572 u10 10) 12) u28 28),(R (R u12 (R Z572 u10 10) 12) u28 28)⟩,⟨(R Z1605 u127 127),(R Z5800 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2360 62),Z7262,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3446,Z7828,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5238 u96 96) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,(R Z6777 u68 68),Z1797,Z1797⟩,⟨(R u121 Z2548 121),Z7469,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4318 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1123 u94 94),(R (R Z5548 u56 56) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1981 7),(R Z6867 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2790 62),Z7625,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4604 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1375,Z5693,Z1375,Z1375⟩,⟨(R Z2183 u122 122),Z7001,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3117,(R Z7752 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z667,Z4992,Z667,Z667⟩,⟨(R u65 Z1695 65),(R Z5858 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2394 126),(R Z7322 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3534⟩,⟨⟨(R u90 Z895 90),(R Z5273 u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1828,(R (R Z6796 u28 28) u68 68),Z1828,Z1828⟩,⟨Z2602,Z7500,Z2602,Z2602⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4408 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5595 u56 56) u96 96) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z6901,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7656,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4699 u56 56) u120 120),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1461,Z5732,Z1461,Z1461⟩,⟨Z2248,Z7191,Z2248,Z2248⟩,⟨(R u63 Z3231 63),Z7774,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5018 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1734,(R Z6720 u68 68),Z1734,Z1734⟩,⟨(R Z2480 u64 64),Z7402,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3617⟩,⟨⟨(R Z964 u84 84),Z5419,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1852,(R Z6813 u68 68),Z1852,Z1852⟩,⟨Z2642,Z7535,Z2642,Z2642⟩,Z3864⟩⟩,⟨⟨⟨Z289,(R Z4462 u96 96),Z289,Z289⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5632 u96 96),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R Z2077 u120 120),Z6926,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7699,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z499 12),Z4931,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u62 Z1520 62),(R (R Z5757 u107 107) u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2285,Z7227,Z2285,Z2285⟩,⟨Z3373,Z7806,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5048 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,(R Z6755 u68 68),Z1757,Z1757⟩,⟨Z2501,Z7443,Z2501,Z2501⟩,Z3679⟩,⟨⟨Z1023,(R (R (R Z5440 u56 56) u96 96) u120 120),Z1023,Z1023⟩,⟨(R u109 Z1902 109),(R Z6831 u68 68),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2666,Z7577,Z2666,Z2666⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4075,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1049,Z5457,Z1049,Z1049⟩,⟨Z1928,(R Z6837 u68 68),Z1928,Z1928⟩,⟨(R u20 Z2675 20),Z7584,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z294,Z4475,Z294,Z294⟩,⟨Z1235,(R (R Z5639 u96 96) u117 117),Z1235,Z1235⟩,⟨(R Z2082 u120 120),Z6950,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7707,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4952,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1559,Z5772,Z1559,Z1559⟩,⟨(R Z2294 u76 76),Z7245,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3382,Z7813,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z5219 u56 56) u120 120),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1762,(R Z6761 u68 68),Z1762,Z1762⟩,⟨Z2506,(R Z7449 u28 28),Z2506,Z2506⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4219 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1102,(R Z5514 u96 96),Z1102,Z1102⟩,⟨Z1963,(R Z6855 u68 68),Z1963,Z1963⟩,⟨Z2720,Z7604,Z2720,Z2720⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4542 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1341,(R Z5668 u117 117),Z1341,Z1341⟩,⟨(R Z2161 u10 10),Z6983,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7740 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z628,(R Z4979 u96 96),Z628,Z628⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 Z2368 62),Z7270,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3456,Z7844,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5244 u56 56) u96 96) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1817 u107 107),(R (R Z6783 u28 28) u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2581,Z7481,Z2581,Z2581⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4350,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,(R (R Z5569 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u7 Z1992 7),(R Z6872 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2821 u117 117) u120 120),Z7630,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4654,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1387,(R Z5703 u117 117),Z1387,Z1387⟩,⟨Z2206,Z7012,Z2206,Z2206⟩,⟨(R Z3123 u122 122),(R Z7760 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R Z678 u10 10),(R Z4998 u117 117),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R u65 Z1704 65),(R Z6001 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u109 Z2429 109),Z7337,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3579⟩,⟨⟨Z909,(R (R (R Z5282 u56 56) u107 107) u120 120),Z909,Z909⟩,⟨Z1833,(R Z6802 u68 68),Z1833,Z1833⟩,⟨(R Z2611 u122 122),(R Z7512 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4422 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5608 u96 96) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,Z6910,Z2041,Z2041⟩,⟨(R u57 Z2940 57),Z7671,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4716 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1485,(R Z5739 u117 117),Z1485,Z1485⟩,⟨Z2254,Z7202,Z2254,Z2254⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7783,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1741,(R Z6725 u68 68),Z1741,Z1741⟩,⟨Z2487,Z7418,Z2487,Z2487⟩,Z3633⟩,⟨⟨(R u20 Z971 20),Z5425,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1865,(R Z6818 u68 68),Z1865,Z1865⟩,⟨Z2649,Z7544,Z2649,Z2649⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4111 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1070,(R Z5475 u107 107),Z1070,Z1070⟩,⟨Z1942,(R (R Z6841 u28 28) u68 68),Z1942,Z1942⟩,⟨(R u20 Z2682 20),(R Z7589 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z317 7),Z4491,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5648 u96 96) u117 117),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2105 u45 45),Z6960,(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7714,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u12 Z551 12),Z4960,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1590,(R Z5779 u117 117),Z1590,Z1590⟩,⟨(R u109 Z2339 109),(R Z7250 u28 28),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3388,Z7821,Z3388,Z3388⟩⟩,⟨⟨Z799,(R Z5226 u107 107),Z799,Z799⟩,⟨Z1773,(R Z6766 u68 68),Z1773,Z1773⟩,⟨(R u57 Z2518 57),Z7457,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4240 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R (R (R Z5518 u56 56) u96 96) u120 120),Z1108,Z1108⟩,⟨Z1971,(R Z6859 u68 68),Z1971,Z1971⟩,⟨(R Z2744 u61 61),Z7612,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z334,Z4566,Z334,Z334⟩,⟨(R Z1364 u28 28),(R Z5674 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u74 Z2166 74),Z6988,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3104,(R Z7745 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u109 Z635 109),(R Z4984 u96 96),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u1 Z1666 1),(R Z5843 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7277,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3512,Z7851,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z853 65),Z5262,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1821,(R Z6788 u68 68),Z1821,Z1821⟩,⟨Z2586,Z7488,Z2586,Z2586⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4360 u56 56) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),(R Z6877 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z2840 63),Z7634,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4663 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1391,(R (R Z5714 u56 56) u120 120),Z1391,Z1391⟩,⟨Z2213,Z7021,Z2213,Z2213⟩,⟨(R u62 Z3192 62),(R Z7764 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u74 Z689 74),(R Z5008 u117 117),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1720,(R Z6533 u28 28),Z1720,Z1720⟩,⟨Z2459,(R Z7356 u28 28),Z2459,Z2459⟩,Z3595⟩,⟨⟨(R u20 Z919 20),(R Z5299 u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1837,(R Z6806 u68 68),Z1837,Z1837⟩,⟨Z2620,Z7520,Z2620,Z2620⟩,Z3854⟩⟩,⟨⟨⟨Z267,(R Z4448 u96 96),Z267,Z267⟩,⟨(R u71 Z1175 71),(R (R (R Z5614 u56 56) u96 96) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2055 u56 56),Z6918,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7690 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4923,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5744 u56 56) u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u12 Z2258 12),Z7213,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3327,Z7793,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z739 71),(R Z5038 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1749,(R Z6729 u68 68),Z1749,Z1749⟩,⟨Z2491,Z7422,Z2491,Z2491⟩,Z3651⟩,⟨⟨(R u20 Z977 20),(R Z5431 u96 96),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1869 u68 68),(R Z6822 u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2659,Z7562,Z2659,Z2659⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4204 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1075 u117 117),(R (R Z5496 u56 56) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1952,(R (R Z6845 u28 28) u68 68),Z1952,Z1952⟩,⟨Z2700,(R Z7593 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4503 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),Z5656,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6968,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z3034 57),Z7728,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u28 28),Z4969,(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R u12 (R Z569 u10 10) 12) u28 28)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5786 u56 56) u120 120),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7256 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3437,Z7825,Z3437,Z3437⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5235 u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1791,(R Z6770 u68 68),Z1791,Z1791⟩,⟨(R u121 Z2541 121),Z7464,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4248,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1115,(R (R Z5539 u56 56) u120 120),Z1115,Z1115⟩,⟨Z1975,(R Z6864 u68 68),Z1975,Z1975⟩,⟨(R u62 Z2780 62),Z7617,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4598 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,(R Z5689 u117 117),Z1372,Z1372⟩,⟨(R u74 Z2175 74),(R Z6998 u28 28),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨Z3114,(R Z7749 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z652,(R (R (R Z4988 u56 56) u96 96) u120 120),Z652,Z652⟩,⟨(R u65 Z1689 65),(R (R Z5850 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2390 126),Z7290,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3525⟩,⟨⟨Z864,(R Z5268 u107 107),Z864,Z864⟩,⟨Z1825,(R Z6793 u68 68),Z1825,Z1825⟩,⟨Z2596,Z7496,Z2596,Z2596⟩,Z3786⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z4386 u107 107),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u7 Z1146 7),(R (R Z5589 u96 96) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),(R Z6881 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7651 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4684 u56 56) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5721 u107 107) u117 117),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2245,Z7176,Z2245,Z2245⟩,⟨(R u126 Z3202 126),(R Z7768 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z707 7),Z5014,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R Z6717 u68 68),Z1729,Z1729⟩,⟨(R Z2475 u64 64),Z7383,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3614⟩,⟨⟨Z956,(R (R (R Z5307 u56 56) u117 117) u120 120),Z956,Z956⟩,⟨Z1847,(R Z6810 u68 68),Z1847,Z1847⟩,⟨Z2634,(R Z7526 u28 28),Z2634,Z2634⟩,Z3861⟩⟩,⟨⟨⟨Z272,(R (R (R Z4458 u56 56) u96 96) u120 120),Z272,Z272⟩,⟨(R u20 Z1193 20),(R (R (R Z5621 u96 96) u107 107) u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2069,(R Z6922 u28 28),Z2069,Z2069⟩,⟨(R u121 Z2961 121),(R Z7695 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4927,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u62 Z1510 62),(R Z5754 u107 107),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2279,Z7223,Z2279,Z2279⟩,⟨Z3339,Z7800,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z746 71),(R Z5043 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1753,(R Z6751 u68 68),Z1753,Z1753⟩,⟨Z2498,Z7440,Z2498,Z2498⟩,Z3668⟩,⟨⟨(R u20 Z986 20),(R Z5436 u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1894,(R Z6828 u68 68),Z1894,Z1894⟩,⟨Z2663,Z7569,Z2663,Z2663⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4214,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R Z5509 u96 96),Z1082,Z1082⟩,⟨Z1957,(R Z6849 u68 68),Z1957,Z1957⟩,⟨(R (R Z2715 u84 84) u120 120),Z7598,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4518 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z5663 u107 107),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2141,Z6976,Z2141,Z2141⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7736 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z599,Z4974,Z599,Z599⟩,⟨Z1609,(R (R Z5803 u107 107) u117 117),Z1609,Z1609⟩,⟨(R u62 Z2362 62),Z7265,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3449,Z7830,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z817 1),(R Z5240 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1813 u107 107),(R Z6779 u68 68),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2556 u117 117),Z7470,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3757⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4322,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1124 u94 94),(R Z5552 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1984 7),(R Z6868 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2792 62),Z7626,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4607 u107 107) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1376,(R (R Z5695 u56 56) u120 120),Z1376,Z1376⟩,⟨Z2194,Z7002,Z2194,Z2194⟩,⟨(R Z3118 u122 122),(R Z7753 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R Z673 u10 10),(R Z4993 u107 107),(R Z673 u10 10),(R Z673 u10 10)⟩,⟨(R u65 Z1698 65),(R (R Z5860 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2401,Z7329,Z2401,Z2401⟩,Z3572⟩,⟨⟨Z897,(R (R Z5274 u56 56) u120 120),Z897,Z897⟩,⟨Z1829,(R Z6797 u68 68),Z1829,Z1829⟩,⟨Z2605,Z7503,Z2605,Z2605⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4410 u56 56) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5596 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),Z6903,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7658,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4700 u56 56) u120 120),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R Z1469 u61 61),Z5733,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u12 Z2249 12),(R Z7192 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7778,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z5019,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1735,(R (R Z6721 u28 28) u68 68),Z1735,Z1735⟩,⟨Z2481,Z7407,Z2481,Z2481⟩,Z3618⟩,⟨⟨(R Z966 u84 84),Z5420,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1855,(R Z6814 u68 68),Z1855,Z1855⟩,⟨Z2643,Z7537,Z2643,Z2643⟩,Z3866⟩⟩,⟨⟨⟨Z290,(R Z4464 u96 96),Z290,Z290⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5633 u96 96),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2078,Z6928,Z2078,Z2078⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7701,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 Z500 12),Z4932,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1553,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1553,Z1553⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7238 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3375,Z7808,Z3375,Z3375⟩⟩,⟨⟨Z758,(R (R (R Z5051 u56 56) u117 117) u120 120),Z758,Z758⟩,⟨Z1758,(R Z6756 u68 68),Z1758,Z1758⟩,⟨Z2502,(R Z7444 u28 28),Z2502,Z2502⟩,Z3689⟩,⟨⟨Z1032,(R Z5441 u96 96),Z1032,Z1032⟩,⟨(R u109 Z1908 109),(R Z6832 u68 68),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2668,(R Z7578 u28 28),Z2668,Z2668⟩,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4079,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1051,(R (R Z5461 u56 56) u120 120),Z1051,Z1051⟩,⟨Z1929,(R Z6838 u68 68),Z1929,Z1929⟩,⟨(R u20 Z2676 20),Z7586,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z295,(R Z4478 u107 107),Z295,Z295⟩,⟨(R u57 Z1248 57),(R (R (R Z5640 u56 56) u96 96) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z6953,Z2083,Z2083⟩,⟨(R u57 Z3020 57),Z7708,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4953 u96 96),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u63 Z1560 63),(R Z5775 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u109 Z2332 109),Z7246,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3384,Z7814,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z777 12),(R Z5222 u96 96),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1763,(R Z6762 u68 68),Z1763,Z1763⟩,⟨Z2507,(R Z7450 u28 28),Z2507,Z2507⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4220 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1103,(R Z5515 u96 96),Z1103,Z1103⟩,⟨Z1965,(R Z6856 u68 68),Z1965,Z1965⟩,⟨Z2735,Z7605,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4543 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1358,(R (R Z5669 u56 56) u120 120),Z1358,Z1358⟩,⟨(R Z2162 u10 10),Z6984,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7741 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4980 u96 96),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5812 u107 107) u117 117),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2370 u45 45),Z7274,(R Z2370 u45 45),(R Z2370 u45 45)⟩,⟨Z3458,Z7846,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z847 65),(R Z5245 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,(R Z6784 u68 68),Z1818,Z1818⟩,⟨Z2582,Z7483,Z2582,Z2582⟩,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4352,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5573 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),(R Z6874 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,Z7631,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z364 71),Z4656,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1388,(R (R Z5705 u56 56) u120 120),Z1388,Z1388⟩,⟨Z2207,Z7014,Z2207,Z2207⟩,⟨(R u62 Z3188 62),(R Z7761 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u74 Z679 74),(R (R Z4999 u56 56) u120 120),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1706,Z6305,Z1706,Z1706⟩,⟨(R u109 Z2431 109),Z7338,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3589⟩,⟨⟨(R u90 Z910 90),(R Z5283 u107 107),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1834,(R Z6803 u68 68),Z1834,Z1834⟩,⟨(R Z2612 u122 122),Z7513,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4423 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5610 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2052,Z6911,Z2052,Z2052⟩,⟨(R u57 Z2941 57),Z7672,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4722 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,(R (R Z5740 u56 56) u120 120),Z1487,Z1487⟩,⟨(R u12 Z2255 12),Z7203,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3317,Z7787,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z725 7),(R Z5027 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,(R Z6726 u68 68),Z1743,Z1743⟩,⟨Z2488,Z7419,Z2488,Z2488⟩,Z3635⟩,⟨⟨(R u20 Z973 20),Z5426,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1866 u68 68),(R (R Z6819 u28 28) u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2652,Z7547,Z2652,Z2652⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4114,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1072 u117 117),(R (R Z5477 u107 107) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1948,(R (R Z6842 u28 28) u68 68),Z1948,Z1948⟩,⟨(R u20 Z2686 20),(R Z7590 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z318 71),Z4494,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5650 u56 56) u96 96) u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6961 u28 28),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7715,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4963 u56 56) u120 120),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1591,(R (R Z5780 u56 56) u120 120),Z1591,Z1591⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z7253 u28 28),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3390,Z7822,Z3390,Z3390⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5229,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1787,(R Z6767 u68 68),Z1787,Z1787⟩,⟨(R u57 Z2521 57),Z7459,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4241 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1109,(R Z5519 u96 96),Z1109,Z1109⟩,⟨Z1972,(R Z6860 u68 68),Z1972,Z1972⟩,⟨(R Z2745 u61 61),Z7613,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4570,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),(R (R Z5676 u107 107) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u74 Z2169 74),Z6990,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3105,(R Z7746 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u109 Z641 109),(R Z4985 u96 96),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u1 Z1668 1),(R (R Z5844 u56 56) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7284,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3515,Z7852,Z3515,Z3515⟩⟩,⟨⟨(R u65 Z854 65),(R Z5264 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,(R Z6789 u68 68),Z1822,Z1822⟩,⟨Z2587,Z7490,Z2587,Z2587⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4364,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5584 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),(R Z6878 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2842 63),Z7639,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z387,(R (R Z4681 u56 56) u120 120),Z387,Z387⟩,⟨Z1392,Z5715,Z1392,Z1392⟩,⟨Z2242,Z7023,Z2242,Z2242⟩,⟨(R u62 Z3193 62),(R Z7765 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u74 Z691 74),(R (R Z5009 u56 56) u120 120),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1723,(R Z6557 u28 28),Z1723,Z1723⟩,⟨Z2461,(R Z7360 u28 28),Z2461,Z2461⟩,Z3596⟩,⟨⟨(R u20 Z926 20),(R (R Z5300 u56 56) u120 120),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1838,(R Z6807 u68 68),Z1838,Z1838⟩,⟨Z2623,Z7521,Z2623,Z2623⟩,Z3858⟩⟩,⟨⟨⟨Z268,(R Z4450 u96 96),Z268,Z268⟩,⟨Z1182,(R Z5615 u96 96),Z1182,Z1182⟩,⟨Z2058,Z6919,Z2058,Z2058⟩,⟨(R u121 Z2955 121),(R Z7692 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u74 Z484 74),(R Z4924 u96 96),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5747 u56 56) u117 117) u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u12 Z2260 12),Z7216,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3328,Z7796,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5039 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1750,(R Z6748 u68 68),Z1750,Z1750⟩,⟨Z2493,(R Z7434 u28 28),Z2493,Z2493⟩,Z3661⟩,⟨⟨(R u20 Z980 20),(R Z5432 u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1870 u68 68),(R Z6825 u68 68),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2660,Z7563,Z2660,Z2660⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4206,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,(R (R Z5500 u56 56) u120 120),Z1076,Z1076⟩,⟨Z1953,(R (R Z6846 u28 28) u68 68),Z1953,Z1953⟩,⟨Z2706,(R Z7594 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4504 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R Z5659 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6969,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z3046 121),Z7732,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R u12 (R Z570 u10 10) 12) u28 28),(R Z4970 u107 107),(R (R u12 (R Z570 u10 10) 12) u28 28),(R (R u12 (R Z570 u10 10) 12) u28 28)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5796 u107 107),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7258,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3441,Z7826,Z3441,Z3441⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5236 u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1792,(R Z6772 u68 68),Z1792,Z1792⟩,⟨(R u121 Z2542 121),Z7465,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3752⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4314,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1118,Z5540,Z1118,Z1118⟩,⟨Z1976,(R Z6865 u68 68),Z1976,Z1976⟩,⟨(R u62 Z2781 62),Z7622,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4599 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1373,(R (R Z5690 u56 56) u120 120),Z1373,Z1373⟩,⟨(R u74 Z2177 74),(R Z6999 u28 28),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3115,(R Z7750 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z654,(R Z4989 u96 96),Z654,Z654⟩,⟨(R u65 Z1692 65),(R (R Z5854 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2391 126),Z7291,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3528⟩,⟨⟨(R u20 Z868 20),Z5270,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1826,(R Z6794 u68 68),Z1826,Z1826⟩,⟨Z2598,Z7497,Z2598,Z2598⟩,Z3789⟩⟩,⟨⟨⟨Z194,Z4400,Z194,Z194⟩,⟨(R u7 Z1148 7),(R Z5591 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),(R Z6882 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7652,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4696 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1447,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1447,Z1447⟩,⟨(R u12 Z2246 12),Z7179,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u126 Z3207 126),Z7769,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z710 7),Z5015,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1731,(R Z6718 u68 68),Z1731,Z1731⟩,⟨(R Z2477 u64 64),Z7398,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3615⟩,⟨⟨Z958,(R Z5308 u117 117),Z958,Z958⟩,⟨Z1849,(R Z6811 u68 68),Z1849,Z1849⟩,⟨Z2635,(R Z7530 u28 28),Z2635,Z2635⟩,Z3862⟩⟩,⟨⟨⟨Z287,(R (R (R Z4459 u56 56) u96 96) u120 120),Z287,Z287⟩,⟨(R u20 Z1199 20),(R (R (R (R Z5622 u56 56) u96 96) u107 107) u120 120),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2071,Z6923,Z2071,Z2071⟩,⟨(R u121 Z2962 121),(R Z7696 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z493,(R Z4928 u107 107),Z493,Z493⟩,⟨(R u62 Z1515 62),(R Z5755 u107 107),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2280,Z7224,Z2280,Z2280⟩,⟨Z3341,Z7801,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5044 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1754,(R Z6753 u68 68),Z1754,Z1754⟩,⟨Z2499,Z7441,Z2499,Z2499⟩,Z3670⟩,⟨⟨(R u20 Z989 20),(R Z5437 u96 96),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1895 u45 45),(R (R Z6829 u28 28) u68 68),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2664,Z7571,Z2664,Z2664⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4215,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R Z5510 u96 96),Z1088,Z1088⟩,⟨Z1960,(R Z6850 u68 68),Z1960,Z1960⟩,⟨(R Z2716 u84 84),Z7601,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4519 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5665,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2157,Z6978,Z2157,Z2157⟩,⟨Z3071,(R Z7737 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z620,(R Z4975 u117 117),Z620,Z620⟩,⟨Z1614,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1614,Z1614⟩,⟨(R u62 Z2364 62),Z7267,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3452,Z7831,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z819 1),(R Z5241 u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1814,(R Z6780 u68 68),Z1814,Z1814⟩,⟨Z2560,Z7471,Z2560,Z2560⟩,Z3759⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4330,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1126 u94 94),(R (R (R Z5556 u56 56) u107 107) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1986 7),(R Z6869 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2815 126),Z7627,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1377,Z5696,Z1377,Z1377⟩,⟨Z2196,Z7005,Z2196,Z2196⟩,⟨(R Z3119 u122 122),(R Z7757 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z675 u10 10),Z4995,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R u65 Z1700 65),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2407 63),(R Z7333 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3574⟩,⟨⟨(R u90 Z899 90),Z5275,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1830,(R Z6798 u68 68),Z1830,Z1830⟩,⟨(R Z2607 u122 122),Z7508,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4411 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5598 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),Z6904,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2935 57),Z7659,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1470 u61 61),(R Z5734 u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2250,Z7193,Z2250,Z2250⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7779,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z5022 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1736,(R Z6722 u68 68),Z1736,Z1736⟩,⟨Z2482,Z7409,Z2482,Z2482⟩,Z3619⟩,⟨⟨(R Z967 u84 84),Z5421,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1856,(R Z6815 u68 68),Z1856,Z1856⟩,⟨Z2645,Z7538,Z2645,Z2645⟩,Z3868⟩⟩,⟨⟨⟨Z291,Z4470,Z291,Z291⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5634 u96 96) u117 117),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2079 u120 120),Z6940,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7703,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4933 u117 117),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1554,(R Z5759 u107 107),Z1554,Z1554⟩,⟨(R (R Z2291 u76 76) u107 107),Z7239,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3376,Z7809,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5054 u56 56) u120 120),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1759,(R Z6757 u68 68),Z1759,Z1759⟩,⟨Z2503,(R Z7445 u28 28),Z2503,Z2503⟩,Z3690⟩,⟨⟨Z1038,(R Z5445 u107 107),Z1038,Z1038⟩,⟨(R Z1920 u117 117),(R Z6834 u68 68),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2669,Z7579,Z2669,Z2669⟩,Z3966⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29723 ok29723)
