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
private def s39306 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211601) (lf 8781397866791225835556) (lf 155653)) (node (lf 2617548809) (lf 1035913683047989276) (lf 2617548809) (lf 2617548809)) (node (lf 128107132035271) (lf 125358553464916) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307766132901) (lf 792721498568917000) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 112711552868493) (lf 3408255) (lf 855785095679164458) (lf 112711552868493)) (node (lf 11879702695) (lf 94564040491052) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 137999044263944) (lf 7449731143) (lf 7449731143)) (node (lf 59930564976683) (lf 891820483057057800) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 116558702723204) (lf 954865384644313146) (lf 8560181067388035842110) (lf 116558702723204)) (node (lf 105015911276715) (lf 123157516910646) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232641372183) (lf 1130493677161185312) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 5903651740395191353366) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375596055) (lf 15301959780) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 1008916274136957000) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690034719) (lf 1130517868430622782) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244303) (lf 8191327228716233981974) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597575) (lf 3473755) (lf 7305793448880598712356) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 125354795368476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979639883) (lf 125351439925334) (lf 58829979639883) (lf 58829979639883)) (node (lf 108203214782563847118798886) (lf 909817289648668680) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695889) (lf 1026906486007955484) (lf 999900284157935664) (lf 1695889)) (node (lf 1466419) (lf 9150593961442522431532) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 1130485979237498892) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906676909) (lf 972891874627551240) (lf 15906676909) (lf 15906676909))) (node (node (lf 153937533730838) (lf 109960491778120) (lf 8781695121958818873412) (lf 153937533730838)) (node (lf 12819325111) (lf 918836584336949306) (lf 12819325111) (lf 12819325111)) (node (lf 53332287332425) (lf 138001058660388) (lf 53332287332425) (lf 53332287332425)) (node (lf 1121531562716496056) (lf 6493992586751244533782) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10805829789) (lf 8264916049926136627228) (lf 10805829789) (lf 10805829789)) (node (lf 7822338331541218279556) (lf 8265096220299510841420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332287299617) (lf 1130517869235929162) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277089) (lf 882806692369694746) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074117765) (lf 3457383) (lf 7305703377987562766374) (lf 11074117765)) (node (lf 24741897609229) (lf 9150404810258172526636) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 15435874394) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143297191) (lf 792726996127137800) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731785) (lf 954857688331354156) (lf 909831590682116158) (lf 2214731785)) (node (lf 1499191) (lf 7822320307239519846454) (lf 1499191) (lf 1499191)) (node (lf 1008921229322190992) (lf 1130491477466808342) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958547) (lf 7674521151578461880332) (lf 958547) (lf 958547))) (node (node (lf 102815008776339) (lf 1035944471588290644) (lf 8560289160376162697290) (lf 102815008776339)) (node (lf 104465954111648) (lf 1116994970223034426) (lf 104465954111648) (lf 104465954111648)) (node (lf 136354006204616) (lf 1130534359494672422) (lf 136354006204616) (lf 136354006204616)) (node (lf 7986733119) (lf 7969759134248457289750) (lf 7986733119) (lf 7986733119))) (node (node (lf 12013838499) (lf 7379535384781250838556) (lf 12013838499) (lf 12013838499)) (node (lf 127007486173379) (lf 13690945612) (lf 127007486173379) (lf 127007486173379)) (node (lf 141302345441441) (lf 792710503452475400) (lf 141302345441441) (lf 141302345441441)) (node (lf 3424567) (lf 8560036935707285307424) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1138699) (lf 3424633) (lf 7969876236634862157862) (lf 1138699)) (node (lf 1062946280693907620) (lf 918828887755554860) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886822541) (lf 16643981418) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121032805) (lf 1071953475719790600) (lf 8121032805) (lf 8121032805))) (node (node (lf 5570256915) (lf 100061329932299) (lf 1071965575314260038) (lf 5570256915)) (node (lf 9076653868811560468630) (lf 116560447045686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308438262711230546) (lf 1130491477735243802) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1728691) (lf 8560027917512914272268) (lf 1728691) (lf 1728691))) (node (node (lf 88521223397517) (lf 136348502523990) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235326147) (lf 918844280918343752) (lf 15235326147) (lf 15235326147)) (node (lf 6510321741) (lf 1130514568956166192) (lf 6510321741) (lf 6510321741)) (node (lf 3293443) (lf 7305766419586253045782) (lf 3293443) (lf 3293443))) (node (node (lf 11611185285) (lf 918820091930968092) (lf 11611185285) (lf 11611185285)) (node (lf 57729259986953) (lf 1008922871206690900) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369789635) (lf 891795194289242120) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 8191246169420499304480) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286739) (lf 3391829) (lf 828759099465662500) (lf 286739)) (node (lf 7046750217) (lf 1008892084881145884) (lf 7046750217) (lf 7046750217)) (node (lf 128107668906181) (lf 14227947604) (lf 128107668906181) (lf 128107668906181)) (node (lf 1062977070778040484) (lf 909815090625380360) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 7526974222789667537028) (lf 3539327) (lf 972878685991010346) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 94565114232876) (lf 12819226795) (lf 12819226795)) (node (lf 14966989007) (lf 138000118136840) (lf 14966989007) (lf 14966989007)) (node (lf 58830516477995) (lf 999906875724562440) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 5838725143) (lf 1026922978682372154) (lf 7674737355146901635140) (lf 5838725143)) (node (lf 1126004372998013082) (lf 9150611981338590085174) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 103367511432038939215052822) (lf 138001058627616) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2039929) (lf 7969687076654419230742) (lf 2039929) (lf 2039929))) (node (node (lf 12819112095) (lf 868363) (lf 12819112095) (lf 12819112095)) (node (lf 125907571876035) (lf 1008916274808094792) (lf 125907571876035) (lf 125907571876035)) (node (lf 6376087639) (lf 1130534361105285182) (lf 6376087639) (lf 6376087639)) (node (lf 3227927) (lf 7010483408616565243930) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3375457) (lf 7969885242734605287460) (lf 1335443)) (node (lf 102815948431523) (lf 10469851164) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291233317385855918090) (lf 15435874390) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 128108608643239) (lf 1044925280483049480) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1302663) (lf 85771235967004) (lf 7305793455477668479024) (lf 1302663)) (node (lf 1466531) (lf 9150611975841031946284) (lf 1466531) (lf 1466531)) (node (lf 12396644407632502292496) (lf 1130494775330652172) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7449960551) (lf 999917870841004040) (lf 7449960551) (lf 7449960551))) (node (node (lf 1269787) (lf 112159246434380) (lf 8560199086184591867974) (lf 1269787)) (node (lf 12819292319) (lf 9150503897146556252218) (lf 12819292319) (lf 12819292319)) (node (lf 5973385289) (lf 1130517866685792292) (lf 5973385289) (lf 5973385289)) (node (lf 892989) (lf 8191093041535610290198) (lf 892989) (lf 892989))) (node (node (lf 123705863938193) (lf 94568469331996) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172896167501956) (lf 116561923440716) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123710025212121) (lf 1130525566220091472) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260711) (lf 1044936278955327514) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3457387) (lf 882806693175001126) (lf 13221798021)) (node (lf 90673421238057828838834188) (lf 8412553061706957799468) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947140) (lf 125359358771296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8781695141208057757862) (lf 972870983906312200) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5436088337) (lf 94567328858156) (lf 1071961177267748926) (lf 5436088337)) (node (lf 11437512780695877238806) (lf 7822338321638029361206) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5839167571) (lf 1130500273559961622) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 6051225687487578062860) (lf 811091) (lf 811091))) (node (node (lf 837755303000948874) (lf 14228185172) (lf 8781695132953935151192) (lf 837755303000948874)) (node (lf 140749837828256) (lf 102261695660090) (lf 140749837828256) (lf 140749837828256)) (node (lf 52232909840411) (lf 1130511270018580522) (lf 52232909840411) (lf 52232909840411)) (node (lf 210014640521278) (lf 7969786155846221561878) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 15235080355) (lf 8486340029205837201436) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177416278150) (lf 1008918473831350348) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9445746397716005191840) (lf 936825693675814920) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3440955) (lf 936849888300892192) (lf 3440955) (lf 3440955)))) (node (node (node (lf 614411) (lf 3539321) (lf 8191246172719034187814) (lf 614411)) (node (lf 1433647) (lf 8486421102795223040044) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 137999716098084) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 128108608659657) (lf 111063023042568) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1728659) (lf 1008906381418037302) (lf 1044946176573243466) (lf 1728659)) (node (lf 2039993) (lf 1026920777310191670) (lf 2039993) (lf 2039993)) (node (lf 14564368595) (lf 1130496975293464602) (lf 14564368595) (lf 14564368595)) (node (lf 958549) (lf 8560054939110678544396) (lf 958549) (lf 958549))) (node (node (lf 14832378013) (lf 9329000538) (lf 14832378013) (lf 14832378013)) (node (lf 14161633475) (lf 112163608428616) (lf 14161633475) (lf 14161633475)) (node (lf 6241755165) (lf 1130534360165761072) (lf 6241755165) (lf 6241755165)) (node (lf 3449251) (lf 7453367393773962166294) (lf 3449251) (lf 3449251))) (node (node (lf 1026915284114751620) (lf 112160655638556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 14227783764) (lf 48933166948361) (lf 48933166948361)) (node (lf 1035953273856082082) (lf 999881586956746760) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211591) (lf 8191327234213792120864) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 7969786163542802956324) (lf 1106053)) (node (lf 7046832137) (lf 10469720092) (lf 7046832137) (lf 7046832137)) (node (lf 1044949476249747652) (lf 126450683035734) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1892455) (lf 1044923081459761160) (lf 1892455) (lf 1892455))) (node (node (lf 385041) (lf 819740903416971292) (lf 8781505956480817807402) (lf 385041)) (node (lf 16040583343) (lf 1035922479141044268) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 138001863180296) (lf 16040714443) (lf 16040714443)) (node (lf 1941613) (lf 936857579513495560) (lf 1941613) (lf 1941613))) (node (node (lf 86871553228934) (lf 12482723851) (lf 7969903274725300846660) (lf 86871553228934)) (node (lf 4094009373) (lf 1116992771199942710) (lf 4094009373) (lf 4094009373)) (node (lf 66526426882133) (lf 1130514567882424352) (lf 66526426882133) (lf 66526426882133)) (node (lf 1693419988130267224) (lf 828750302432985110) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14966579355) (lf 16643981323) (lf 14966579355) (lf 14966579355)) (node (lf 117111747322053) (lf 125357748158536) (lf 117111747322053) (lf 117111747322053)) (node (lf 15034212510) (lf 1130525565414785092) (lf 15034212510) (lf 15034212510)) (node (lf 3522841) (lf 828753601236353050) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1089541) (lf 3514795) (lf 8191327236412815376420) (lf 1089541)) (node (lf 837765199746654346) (lf 7379517379178834346028) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 927853687049044106) (lf 1026943867054456922) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 135805324288199) (lf 882796790993436680) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695903) (lf 1116978478823964700) (lf 7969885249331675054128) (lf 1695903)) (node (lf 12282388627) (lf 136350985551916) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573321) (lf 1130507969470382092) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449927727) (lf 1071984262045827080) (lf 7449927727) (lf 7449927727))) (node (node (lf 50031738740763) (lf 13691314252) (lf 8560226107782356140102) (lf 50031738740763)) (node (lf 17248542905) (lf 954865382698156090) (lf 17248542905) (lf 17248542905)) (node (lf 8120967257) (lf 1130500274633703462) (lf 8120967257) (lf 8120967257)) (node (lf 2056429) (lf 7231871356900223533078) (lf 2056429) (lf 2056429))) (node (node (lf 1335331) (lf 7822239228152575868956) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 1026932871938097228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345490649) (lf 1130531064717836382) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195179) (lf 828752502127362080) (lf 3195179) (lf 3195179)))) (node (node (node (lf 319495) (lf 3342703) (lf 972878685722574886) (lf 319495)) (node (lf 130304007577771) (lf 9150422824656682041388) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871749) (lf 15033253984) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908841) (lf 855780690384781320) (lf 1908841) (lf 1908841))) (node (node (lf 14026940557) (lf 11543863340) (lf 972885284000301124) (lf 14026940557)) (node (lf 101717107859607) (lf 918834386655871030) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107619411) (lf 1130511268676403222) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 828747003226963980) (lf 2023651) (lf 2023651))) (node (node (lf 51129505521691) (lf 9328869462) (lf 51129505521691) (lf 51129505521691)) (node (lf 5570601027) (lf 9150593969139103825978) (lf 5570601027) (lf 5570601027)) (node (lf 12765570287955624935450) (lf 1130525563669954602) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3162371) (lf 882806692101259286) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 7527172387765978988572) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 1026932872340865100) (lf 48933166964805) (lf 48933166964805)) (node (lf 1859683) (lf 693636807732150280) (lf 1859683) (lf 1859683)) (node (lf 3244349) (lf 1071957877122252832) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1663115) (lf 3391869) (lf 8191327237512327004198) (lf 1663115)) (node (lf 7449485359) (lf 954857684774584364) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 138001460928574) (lf 5436465227) (lf 5436465227)) (node (lf 136355080093924) (lf 127555697704968) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14161240211) (lf 100064887128118) (lf 1071971072872398928) (lf 14161240211)) (node (lf 33539064422427) (lf 1116992771199778870) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564368581) (lf 1130511268944838682) (lf 14564368581) (lf 14564368581)) (node (lf 8121147479) (lf 882806691430170636) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214846491) (lf 136348502523994) (lf 2214846491) (lf 2214846491)) (node (lf 55530505150531) (lf 954873079279550536) (lf 55530505150531) (lf 55530505150531)) (node (lf 14832804045) (lf 138002669437008) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 8560172038198548529174) (lf 3178765) (lf 3178765))) (node (node (lf 127005875298467) (lf 8265096193911231774748) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874249) (lf 116555346821204) (lf 57729796874249) (lf 57729796874249)) (node (lf 107598678076773038304280644) (lf 792718200033984520) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457353) (lf 828753601907441700) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 936849888569327652) (lf 1597573)) (node (lf 58827831877675) (lf 1008892085552283676) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 1026943867054456918) (lf 1663051) (lf 1663051)) (node (lf 56631493189671) (lf 101166075904008) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187979) (lf 918820095219302428) (lf 8560262121186212380714) (lf 1187979)) (node (lf 1369121227842879504) (lf 8412724198492798189612) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8781650092566125297862) (lf 138003205521416) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315693645) (lf 1071965570347876360) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214780937) (lf 109960223178824) (lf 8560226106682844512324) (lf 2214780937)) (node (lf 4228341807) (lf 900822186095870010) (lf 4228341807) (lf 4228341807)) (node (lf 6510288983) (lf 1130534359092019232) (lf 6510288983) (lf 6510288983)) (node (lf 136904835801273) (lf 8191075027137100775446) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8191210140627843104918) (lf 7527046286976412385308) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377247941) (lf 1117002666804592712) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843297) (lf 1130522267014070342) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 828755800259641370) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483134469) (lf 3424613) (lf 8781695104366632828964) (lf 2483134469)) (node (lf 26941055131685) (lf 8264961094718503436332) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 1117015860944044122) (lf 1679437) (lf 1679437)) (node (lf 131407143526567) (lf 972868784883023880) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1140957193) (lf 918828887084204039) (lf 8560262124484747264048) (lf 1140957193)) (node (lf 1515699) (lf 837769593363054646) (lf 1515699) (lf 1515699)) (node (lf 123709085524113) (lf 1130517865075179532) (lf 123709085524113) (lf 123709085524113)) (node (lf 131407076245678) (lf 6493929530858903093260) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 85232590957989897477251082) (lf 116557292945492) (lf 8781650087062056714310) (lf 85232590957989897477251082)) (node (lf 12416589985) (lf 1008908577555529786) (lf 12416589985) (lf 12416589985)) (node (lf 136903762026697) (lf 1130512369261789222) (lf 136903762026697) (lf 136903762026697)) (node (lf 1941725) (lf 8191102048734865047574) (lf 1941725) (lf 1941725))) (node (node (lf 3422904355) (lf 8412535038512355262492) (lf 3422904355) (lf 3422904355)) (node (lf 98531217821735768159698950) (lf 1008918473160212556) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709890961569) (lf 675616911396012040) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391789) (lf 6494001599448057430048) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1630343) (lf 3424627) (lf 7231979452087373643814) (lf 1630343)) (node (lf 130304007577765) (lf 900814490588217388) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 15301689444) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500755017) (lf 936845484885409800) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 936845490254913676) (lf 954863185621057590) (lf 936857586492899398) (lf 936845490254913676)) (node (lf 9076653869361651925158) (lf 8265096208204882935862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916691) (lf 1130517865746268182) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 6125057699778824273932) (lf 2056403) (lf 2056403))) (node (node (lf 10478164998020239958042) (lf 9329000534) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 6644392003) (lf 126456320278586) (lf 6644392003) (lf 6644392003)) (node (lf 6241869909) (lf 138001058758704) (lf 6241869909) (lf 6241869909)) (node (lf 3227907) (lf 972878684648833046) (lf 3227907) (lf 3227907))) (node (node (lf 10773348923200854310916) (lf 109961632350236) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874311) (lf 13691076684) (lf 57729796874311) (lf 57729796874311)) (node (lf 7181492323) (lf 792716001010696200) (lf 7181492323) (lf 7181492323)) (node (lf 3277119) (lf 8191237162221244547104) (lf 3277119) (lf 3277119)))) (node (node (node (lf 81000833945388945089052676) (lf 3506557) (lf 8781695105466144456742) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 8486457131592242069548) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 138003608412254) (lf 5302214727) (lf 5302214727)) (node (lf 61030211084363) (lf 936853181466918920) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1286277) (lf 1116992772206690358) (lf 1044957171689521246) (lf 1286277)) (node (lf 11584834534455804051498) (lf 12214550582) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 52232775720983) (lf 999883787524096026) (lf 52232775720983) (lf 52232775720983)) (node (lf 974903) (lf 1044936278015803404) (lf 974903) (lf 974903))) (node (node (lf 2080595991) (lf 15033491552) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 1008916274136924232) (lf 55531042054213) (lf 55531042054213)) (node (lf 1826911) (lf 138004682702958) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 7674755344256643710998) (lf 3293453) (lf 3293453))) (node (node (lf 1035927981061849222) (lf 116558702215196) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614661) (lf 8486511196778003169364) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108474425541) (lf 972862187813158920) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260747) (lf 7674593222366639472676) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 7010528450110397169700) (lf 286725)) (node (lf 7046750245) (lf 85769021210652) (lf 7046750245) (lf 7046750245)) (node (lf 128107668906183) (lf 9150611997831264501844) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108474179749) (lf 101165807435784) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112711552835717) (lf 3441023) (lf 891813892698193962) (lf 112711552835717)) (node (lf 12819243183) (lf 1008900880974135340) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 137999446966280) (lf 7449862223) (lf 7449862223)) (node (lf 61030076801099) (lf 909834881834975240) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1237015) (lf 102263641784378) (lf 8560199081786545356862) (lf 1237015)) (node (lf 105015911211163) (lf 9150593966940080570422) (lf 105015911211163) (lf 105015911211163)) (node (lf 103367511432038939215151174) (lf 1130494776672829472) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130743) (lf 6051225692985136201750) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375858207) (lf 126453166194790) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115941660810297348) (lf 109958277054536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338135) (lf 1130522266477199422) (lf 6510338135) (lf 6510338135)) (node (lf 3260687) (lf 8560262110191096102934) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204363) (lf 3490139) (lf 7674728330355460833316) (lf 1204363)) (node (lf 90068884532267570048622602) (lf 9150611967044938924060) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979607107) (lf 15301640278) (lf 58829979607107) (lf 58829979607107)) (node (lf 108203214755541699262988326) (lf 936838887815544840) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1302667) (lf 1026906483658555403) (lf 1044936280431722544) (lf 1302667)) (node (lf 3959873587) (lf 8486529189186280128556) (lf 3959873587) (lf 3959873587)) (node (lf 53331750363153) (lf 1130488178260787212) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906480301) (lf 999913472794427400) (lf 15906480301) (lf 15906480301))) (node (node (lf 153937533648904) (lf 13422878792) (lf 7674755370644922777670) (lf 153937533648904)) (node (lf 12819325103) (lf 8486421110491804434490) (lf 12819325103) (lf 12819325103)) (node (lf 66526963769429) (lf 1130507971080994852) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058409375531192) (lf 828752501456273430) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 123705863954589) (lf 8412490002516081475612) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412634141899923931268) (lf 8412670172889455689804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517712) (lf 1130525565817438282) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309861) (lf 936849887898239002) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3359083) (lf 7969786164642314584102) (lf 13221601413)) (node (lf 59926403964941) (lf 7527109346167288709164) (lf 59926403964941) (lf 59926403964941)) (node (lf 42336231399437) (lf 868442) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805189808295) (lf 101166478606344) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288473609) (lf 94567060389932) (lf 972881985465417790) (lf 3288473609)) (node (lf 34638307581975) (lf 900819986804178998) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008921229322158224) (lf 1130493676490096662) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974947) (lf 7969669056758351577100) (lf 974947) (lf 974947))) (node (node (lf 6862900449933387776138) (lf 116555346771975) (lf 8781650089261079969866) (lf 6862900449933387776138)) (node (lf 140750240546992) (lf 1008908577555562554) (lf 140750240546992) (lf 140750240546992)) (node (lf 136354476007624) (lf 1130500274902138922) (lf 136354476007624) (lf 136354476007624)) (node (lf 7449862207) (lf 828759098526138390) (lf 7449862207) (lf 7449862207))) (node (node (lf 15235063971) (lf 7822257242551085383708) (lf 15235063971) (lf 15235063971)) (node (lf 927851487757353094) (lf 1117004865827717196) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 141302345375905) (lf 101164465094664) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522871) (lf 7969786161343779700768) (lf 3522871) (lf 3522871)))) (node (node (node (lf 106507) (lf 3449251) (lf 8560172046994641551398) (lf 106507)) (node (lf 1062946280693907596) (lf 918828888023990316) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898132676) (lf 16845283336) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7047258185) (lf 104465953177608) (lf 7047258185) (lf 7047258185))) (node (node (lf 1237139) (lf 100064618561590) (lf 936859785516154954) (lf 1237139)) (node (lf 1515703) (lf 9150539923744552026166) (lf 1515703) (lf 1515703)) (node (lf 12544308436063486623812) (lf 1130493676758532122) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1126035161941164210) (lf 828753600296828940) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10537361549) (lf 136348770959446) (lf 10537361549) (lf 10537361549)) (node (lf 13624729795) (lf 918844281186779208) (lf 13624729795) (lf 13624729795)) (node (lf 6510321693) (lf 1130517867491098672) (lf 6510321693) (lf 6510321693)) (node (lf 3318163) (lf 7969849206241004863510) (lf 3318163) (lf 3318163))) (node (node (lf 15369347237) (lf 8265060165114212745244) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852101) (lf 1026937269984608340) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369789603) (lf 909809593067159560) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 7969903254934091546656) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3424597) (lf 7010555471708161441828) (lf 548883)) (node (lf 3288637449) (lf 1026906483659063324) (lf 3288637449) (lf 3288637449)) (node (lf 128107668971721) (lf 1117009263874359380) (lf 128107668971721) (lf 128107668971721)) (node (lf 1044961022799544484) (lf 936836688792256520) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 7527046280383705464964) (lf 774704906874748956) (lf 999900283755282474) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 11543429164) (lf 16040452267) (lf 16040452267)) (node (lf 16040730831) (lf 138000520839176) (lf 16040730831) (lf 16040730831)) (node (lf 13355938164705535475786) (lf 1044942872669356040) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 5838921751) (lf 1035930177937129530) (lf 7969885260326791331908) (lf 5838921751)) (node (lf 1126002723126591642) (lf 1035927976967716918) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1777753) (lf 1130507970812559392) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 8191048005539336503318) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14966595743) (lf 1138794) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289283) (lf 123158724870216) (lf 117111747289283) (lf 117111747289283)) (node (lf 105784551419033653416149022) (lf 1130512371275055172) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326231) (lf 8191075029336124031002) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3408225) (lf 7969903257133114802212) (lf 1597587)) (node (lf 102816082649251) (lf 1116978477548781596) (lf 102816082649251) (lf 102816082649251)) (node (lf 99740291233317385788735498) (lf 868438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805726957799) (lf 1071946878649925640) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433735) (lf 10470088732) (lf 7674728336952530599984) (lf 1433735)) (node (lf 1466515) (lf 126455380754476) (lf 1466515) (lf 1466515)) (node (lf 12396644407632502259728) (lf 1130496974353940492) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7449960527) (lf 1044953867785797640) (lf 7449960527) (lf 7449960527))) (node (node (lf 32437539397651) (lf 112159514902604) (lf 8781560015069509140550) (lf 32437539397651)) (node (lf 860289795624386718) (lf 954865381355978810) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8120901717) (lf 1130525563267301412) (lf 8120901717) (lf 8120901717)) (node (lf 761917) (lf 8560027923010472411158) (lf 761917) (lf 761917))) (node (node (lf 15100813469) (lf 9150359765465805717532) (lf 15100813469) (lf 15100813469)) (node (lf 1630279) (lf 9150539935839179931724) (lf 1630279) (lf 1630279)) (node (lf 123710025212113) (lf 1130534362313244752) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309863) (lf 8191210137324945391642) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3506539) (lf 891813892429758502) (lf 1105927)) (node (lf 90673421238059478307602444) (lf 8486340038001930223660) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724082885) (lf 9150612004428334268512) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076843046387410583718) (lf 999892582073188360) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5436219409) (lf 1008900883859898412) (lf 891820490707484740) (lf 5436219409)) (node (lf 101717107957927) (lf 918834385313693750) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107603027) (lf 101165137043478) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 6125012663782550487052) (lf 679987) (lf 679987))) (node (node (lf 837756402512576650) (lf 14227767307) (lf 8781695136252470034526) (lf 837756402512576650)) (node (lf 1597507) (lf 12482986042) (lf 1597507) (lf 1597507)) (node (lf 50033349713947) (lf 1130512369530224682) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018081) (lf 8191147084731138834454) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013887651) (lf 837755299711893532) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177349128326) (lf 123158993305676) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9445746397716005126304) (lf 972854491231649800) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3506491) (lf 972878685319921696) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1155211) (lf 3187075) (lf 8781559997477323096102) (lf 1155211)) (node (lf 3288719403) (lf 918828889097732140) (lf 3288719403) (lf 3288719403)) (node (lf 8707854107422429315212) (lf 137999850315814) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136904835915977) (lf 114361557975048) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403111059) (lf 1026920779659116598) (lf 972891881070067792) (lf 10403111059)) (node (lf 1531963) (lf 1035927976699150390) (lf 1531963) (lf 1531963)) (node (lf 14295916741) (lf 1130500273828397082) (lf 14295916741) (lf 14295916741)) (node (lf 2023543) (lf 7969786150348663422988) (lf 2023543) (lf 2023543))) (node (node (lf 14832345229) (lf 737287) (lf 14832345229) (lf 14832345229)) (node (lf 15235375299) (lf 9150503904843137646664) (lf 15235375299) (lf 15235375299)) (node (lf 15101305045) (lf 138001461477438) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 7674728322658879438870) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 9150503880653881835548) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 1117009263874195540) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 1044917583901540360) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 8560262115688654241824) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 8560081973902582349860) (lf 1138821)) (node (lf 1333122667527847944) (lf 1116978477548650524) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 1044953874296258756) (lf 7114276950) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 61029942616135) (lf 747687700647411720) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385055) (lf 900805696441352220) (lf 7969876238833885413418) (lf 385055)) (node (lf 1450033) (lf 94565114265644) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 138001997414408) (lf 14966972615) (lf 14966972615)) (node (lf 7315742821) (lf 972886377069330440) (lf 7315742821) (lf 7315742821))) (node (node (lf 100065692762246) (lf 12483387450) (lf 8560199085085080240196) (lf 100065692762246)) (node (lf 1423171021246398492) (lf 136351656640566) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 5973401685) (lf 1130517866417356832) (lf 5973401685) (lf 5973401685)) (node (lf 136905775456473) (lf 7010483406417541988374) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12819095703) (lf 16644137080) (lf 12819095703) (lf 12819095703)) (node (lf 125907840344261) (lf 9150611991234194735176) (lf 125907840344261) (lf 125907840344261)) (node (lf 123160269275294) (lf 1130534361507938372) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195163) (lf 7231871359099246788634) (lf 3195163) (lf 3195163)))) (node (node (node (lf 872488965) (lf 3539297) (lf 8560262117887677497380) (lf 872488965)) (node (lf 837764100167843978) (lf 7527091331768779194412) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 113263389532298) (lf 1035951066443415642) (lf 113263389532298) (lf 113263389532298)) (node (lf 135805324288167) (lf 891803990382395400) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1695919) (lf 819749693805658123) (lf 7969903263730184568880) (lf 1695919)) (node (lf 12550824099) (lf 837769592020877366) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556937) (lf 1130511268005314572) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503516619794991923246) (lf 5682272791614206427148) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 50031738707987) (lf 13691347020) (lf 8191327255104513048646) (lf 50031738707987)) (node (lf 12819243169) (lf 116560715481146) (lf 12819243169) (lf 12819243169)) (node (lf 8120901705) (lf 138001058676774) (lf 8120901705) (lf 8120901705)) (node (lf 2056413) (lf 7305658333195195957270) (lf 2056413) (lf 2056413))) (node (node (lf 2617548835) (lf 819740899860201500) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 112157300277324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025179297) (lf 1071978764957499486) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244331) (lf 7969732118148251156512) (lf 3244331) (lf 3244331)))) (node (node (node (lf 581639) (lf 3482023) (lf 999900283486847014) (lf 581639)) (node (lf 95119232770189) (lf 7822320301741961707564) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 1117015860944126048) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500755045) (lf 882802288551657480) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879587985) (lf 1116987274916986924) (lf 999906881764573252) (lf 11879587985)) (node (lf 105015642841255) (lf 112162400469046) (lf 105015642841255) (lf 105015642841255)) (node (lf 5839151171) (lf 1130512368188047382) (lf 5839151171) (lf 5839151171)) (node (lf 2023635) (lf 7010456379322219577356) (lf 2023635) (lf 2023635))) (node (node (lf 51129237069837) (lf 123154362794070) (lf 51129237069837) (lf 51129237069837)) (node (lf 5033746499) (lf 125356808634426) (lf 5033746499) (lf 5033746499)) (node (lf 12765561280206010400794) (lf 1130531061228175402) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3187075) (lf 891813891356016662) (lf 3187075) (lf 3187075))) (node (node (lf 6778298403) (lf 7822320292945868685340) (lf 6778298403) (lf 6778298403)) (node (lf 57729259987013) (lf 125358016593996) (lf 57729259987013) (lf 57729259987013)) (node (lf 6913040483) (lf 738672804676943880) (lf 6913040483) (lf 6913040483)) (node (lf 3309885) (lf 7305793446681575456800) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1155085) (lf 3416479) (lf 8560262118987189125158) (lf 1155085)) (node (lf 3154468903) (lf 954857685043019820) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 138001997799494) (lf 5436465223) (lf 5436465223)) (node (lf 128108541542600) (lf 130854232637448) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1286291) (lf 12214919222) (lf 999917876880851032) (lf 1286291)) (node (lf 34638576115739) (lf 1026920777310224438) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832804037) (lf 1130512368456482842) (lf 14832804037) (lf 14832804037)) (node (lf 8121147447) (lf 909828289194442764) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214846487) (lf 136348770959450) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021443) (lf 116561655005256) (lf 55531042021443) (lf 55531042021443)) (node (lf 14832803997) (lf 138003206307928) (lf 14832803997) (lf 14832803997)) (node (lf 3195149) (lf 7674737329858134196246) (lf 3195149) (lf 3195149))) (node (node (lf 127005875364007) (lf 8412670146501176623132) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 14227816532) (lf 57730333745161) (lf 57730333745161)) (node (lf 107598678076773038304280612) (lf 101165404733448) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162443) (lf 7010510435711887654948) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 999900283352629284) (lf 1138823)) (node (lf 32438747488291) (lf 123155772080156) (lf 32438747488291) (lf 32438747488291)) (node (lf 50033081294923) (lf 123152416637014) (lf 50033081294923) (lf 50033081294923)) (node (lf 65428391780423) (lf 855774093314916360) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1187975) (lf 85770967367708) (lf 8560289142783976652842) (lf 1187975)) (node (lf 11879702701) (lf 8486511174787770613804) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 138003608223752) (lf 1712209) (lf 1712209)) (node (lf 7315693613) (lf 972888576092618760) (lf 7315693613) (lf 7315693613))) (node (node (lf 5972959255) (lf 109960491647048) (lf 8191327254005001420868) (lf 5972959255)) (node (lf 4228309039) (lf 8486403096093294919738) (lf 4228309039) (lf 4228309039)) (node (lf 66526426882121) (lf 1130494776941264932) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315186392) (lf 8560009908611962896406) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1318945) (lf 7822194192156302082076) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 136352864600136) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690018385) (lf 1130525565549002822) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490077) (lf 828759098794573850) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 828755801064947750) (lf 4630618117)) (node (lf 33538393350187) (lf 8412535047308448284716) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535388921925) (lf 15301640282) (lf 44535388921925) (lf 44535388921925)) (node (lf 127008828350631) (lf 999890383049900040) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731789) (lf 918828887084204043) (lf 8781695110963702595632) (lf 2214731789)) (node (lf 1466533) (lf 102266795671606) (lf 1466533) (lf 1466533)) (node (lf 1008921229322191048) (lf 1130525561656688652) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16040706222) (lf 828744804203675660) (lf 16040706222) (lf 16040706222))) (node (node (lf 85232590957989897410068490) (lf 116557561413716) (lf 8781695123058330501190) (lf 85232590957989897410068490)) (node (lf 17248493745) (lf 1026922976333447226) (lf 17248493745) (lf 17248493745)) (node (lf 136904298930377) (lf 1130514568285077542) (lf 136904298930377) (lf 136904298930377)) (node (lf 140754267504860) (lf 8560036930209727168534) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 6644129827) (lf 819740901202378780) (lf 6644129827) (lf 6644129827)) (node (lf 113812943986883) (lf 1026932871938129996) (lf 113812943986883) (lf 113812943986883)) (node (lf 123709890896033) (lf 720652908340805640) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457325) (lf 828753601639006240) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4899020805) (lf 3252619) (lf 8560145025396877279270) (lf 4899020805)) (node (lf 130304007577741) (lf 109962706092076) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301325) (lf 136354743648356) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121032807) (lf 972874282441244680) (lf 8121032807) (lf 8121032807))) (node (node (lf 1204243) (lf 954863182198259723) (lf 972886383511928902) (lf 1204243)) (node (lf 9076653869361651925142) (lf 8412670160794827784246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 116562394103954) (lf 1130522263792844822) (lf 116562394103954) (lf 116562394103954)) (node (lf 2056371) (lf 828752500785184780) (lf 2056371) (lf 2056371))) (node (node (lf 10478164998020038606860) (lf 704519) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 13356277955) (lf 12483117114) (lf 13356277955) (lf 13356277955)) (node (lf 6241869901) (lf 1130507971886301232) (lf 6241869901) (lf 6241869901)) (node (lf 3252619) (lf 999900282413105174) (lf 3252619) (lf 3252619))) (node (node (lf 11611185315) (lf 9150485866255372320796) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453641) (lf 1117004865827848268) (lf 44535120453641) (lf 44535120453641)) (node (lf 6913024067) (lf 101165136265224) (lf 6913024067) (lf 6913024067)) (node (lf 3309887) (lf 8560172043696106668064) (lf 3309887) (lf 3309887)))) (node (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 828759099868315690) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 954857686116761644) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 138004682154094) (lf 6375989323) (lf 6375989323)) (node (lf 61030211084331) (lf 972881979022753800) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 14295474309) (lf 900822189384204346) (lf 1071978769453793374) (lf 14295474309)) (node (lf 11584834534455804051482) (lf 1116992771199811638) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 48934106488855) (lf 1130525562596212762) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 7969876222341210996748) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228112411) (lf 15033171979) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 109958277021768) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690034775) (lf 1130511271360757822) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326221) (lf 7969903249436533407766) (lf 3326221) (lf 3326221))) (node (node (lf 1035927981531652230) (lf 9150539909450900865052) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125765) (lf 1008922871877861460) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108474425509) (lf 1044919782924828680) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342667) (lf 7969741127546529169444) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 548869) (lf 3342673) (lf 7969759141945038684196) (lf 548869)) (node (lf 3288653833) (lf 10469687324) (lf 3288653833) (lf 3288653833)) (node (lf 119311039013061) (lf 1035944469642133588) (lf 119311039013061) (lf 119311039013061)) (node (lf 130307497435301) (lf 882793492458504200) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112711552966797) (lf 3473791) (lf 909828291207708714) (lf 112711552966797)) (node (lf 16040468655) (lf 1026915279752052780) (lf 16040468655) (lf 16040468655)) (node (lf 14027448523) (lf 137999715434504) (lf 14027448523) (lf 14027448523)) (node (lf 61030076801067) (lf 936856480001851400) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 3691175955) (lf 102263641817146) (lf 8560262132181328658494) (lf 3691175955)) (node (lf 1126004372998078634) (lf 1026920777712959542) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 103367511432038939215151126) (lf 1130496975696117792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 828747003898052630) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805829787) (lf 15436144742) (lf 10805829787) (lf 10805829787)) (node (lf 97926681115943859833552900) (lf 13422510152) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6510338127) (lf 1130525565012131902) (lf 6510338127) (lf 6510338127)) (node (lf 3293455) (lf 8560289131788860375062) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335435) (lf 3244383) (lf 8560172045895129923620) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 1035913683316555804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99739700883462732043010058) (lf 1117018059967332438) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407277777123) (lf 972867685371379720) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433739) (lf 1035913685262712860) (lf 1071957878195994672) (lf 1433739)) (node (lf 1499315) (lf 1026915280154820652) (lf 1499315) (lf 1499315)) (node (lf 101553310987325458780586000) (lf 1130491476795719692) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 130307430383788) (lf 1044949469739221000) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1261056276323024904) (lf 954875280248963148) (lf 7969903275824812474438) (lf 1261056276323024904)) (node (lf 12819325087) (lf 918836585679126586) (lf 12819325087) (lf 12819325087)) (node (lf 6510288981) (lf 1130512369127571492) (lf 6510288981) (lf 6510288981)) (node (lf 2056379) (lf 7674584207470803320854) (lf 2056379) (lf 2056379))) (node (node (lf 15100813471) (lf 8486276978811053899804) (lf 15100813471) (lf 15100813471)) (node (lf 8412670170696942895236) (lf 8486457149184428113996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600517664) (lf 1130534361910591562) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211559) (lf 972878684917268506) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1351813) (lf 3391851) (lf 8560081975002093977638) (lf 1351813)) (node (lf 26941055082509) (lf 7822257251347178405932) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162629) (lf 136347495776346) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266394310) (lf 882798990016725000) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5435957257) (lf 94567328825388) (lf 999903583229689918) (lf 5435957257)) (node (lf 11437512784544503578662) (lf 109963377180726) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008921229187940496) (lf 1130494776001740822) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974931) (lf 8191029985643268849676) (lf 974931) (lf 974931))) (node (node (lf 711654513434574986) (lf 116555346771979) (lf 8560262142076933308496) (lf 711654513434574986)) (node (lf 140750240546976) (lf 1026922976333479994) (lf 140750240546976) (lf 140750240546976)) (node (lf 1117015867454554312) (lf 138001058709546) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 210014640652382) (lf 7231916392896497319958) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 11476983971) (lf 837755298638151708) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 8412724216084984234060) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9445746397716005191888) (lf 882782497342062600) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3359035) (lf 882806692772347936) (lf 3359035) (lf 3359035)))) (node (node (node (lf 221195) (lf 3473785) (lf 7674737338654227218470) (lf 221195)) (node (lf 1062944631225090188) (lf 8265060173910305767468) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117504253868195217548) (lf 137998105485324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121032777) (lf 107764488110088) (lf 8121032777) (lf 8121032777))) (node (node (lf 1269907) (lf 100064886997046) (lf 972888582535184458) (lf 1269907)) (node (lf 16711622839) (lf 100061598629942) (lf 16711622839) (lf 16711622839)) (node (lf 12544308438262509879364) (lf 1130494776270176282) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 991349) (lf 7453250294686092181516) (lf 991349) (lf 991349))) (node (node (lf 14832345243) (lf 123154631229530) (lf 14832345243) (lf 14832345243)) (node (lf 14161600707) (lf 8265060189303468556360) (lf 14161600707) (lf 14161600707)) (node (lf 6241820749) (lf 1130525564072607792) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 8191210135125922136086) (lf 3326211) (lf 3326211))) (node (node (lf 125905692565637) (lf 8412634117704157593628) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874309) (lf 1035944469373567060) (lf 57729796874309) (lf 57729796874309)) (node (lf 15504007363) (lf 936831191234035720) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 7969930276531855818784) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548899) (lf 3473749) (lf 7305703376888051138596) (lf 548899)) (node (lf 7046832165) (lf 1035913683048022044) (lf 7046832165) (lf 7046832165)) (node (lf 8560262142083443769540) (lf 136353669906516) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1062975421309026468) (lf 972865486348091400) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 7527046286980976582794) (lf 774704907143184412) (lf 1044936280029069354) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 1116987273641639980) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 16845832200) (lf 13893198023) (lf 13893198023)) (node (lf 13355938164705535475754) (lf 1071964470836232200) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 84023517546408279781031942) (lf 102263641948218) (lf 8191246189211708604484) (lf 84023517546408279781031942)) (node (lf 4094124077) (lf 126456051843126) (lf 4094124077) (lf 4094124077)) (node (lf 53332287348821) (lf 1130511269347491872) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693419988264583272) (lf 6051252714582900473878) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10671579287) (lf 136348770959466) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311491) (lf 9150593976835685220424) (lf 125907840311491) (lf 125907840311491)) (node (lf 15034212558) (lf 1130517868833275972) (lf 15034212558) (lf 15034212558)) (node (lf 3424537) (lf 6272631660065350516762) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597603) (lf 3440993) (lf 7969930278730879074340) (lf 1597603)) (node (lf 6862972516324592599178) (lf 136349911810076) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113813212455107) (lf 136347495776342) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407277777095) (lf 792724797103849480) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695879) (lf 10470121500) (lf 7969876242132420296752) (lf 1695879)) (node (lf 12550856883) (lf 11543593004) (lf 12550856883) (lf 12550856883)) (node (lf 114912858317001) (lf 1130500272888872972) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449960495) (lf 1071975465952673800) (lf 7449960495) (lf 7449960495))) (node (node (lf 50029725442067) (lf 1008918476045942860) (lf 7969930297422576746566) (lf 50029725442067)) (node (lf 12819308721) (lf 8265096210403906191418) (lf 12819308721) (lf 12819308721)) (node (lf 66526963769417) (lf 1130534359360454692) (lf 66526963769417) (lf 66526963769417)) (node (lf 1711431637323710524) (lf 6494001593950499291158) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 15100813457) (lf 6863008536317934354460) (lf 15100813457) (lf 15100813457)) (node (lf 56630687899719) (lf 112156226535500) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025212065) (lf 1130525566756962392) (lf 123710025212065) (lf 123710025212065)) (node (lf 3457321) (lf 6125057710773940551712) (lf 3457321) (lf 3457321)))) (node (node (node (lf 73735) (lf 3285391) (lf 909828290939273254) (lf 73735)) (node (lf 97318390292645) (lf 837764095804915756) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323595) (lf 1035951066711900256) (lf 130306155323595) (lf 130306155323595)) (node (lf 9076870068535266164902) (lf 1044928579017981960) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10805715085) (lf 94567328989228) (lf 909834889216999492) (lf 10805715085)) (node (lf 105015777091751) (lf 8265060179407863906358) (lf 105015777091751) (lf 105015777091751)) (node (lf 5704933443) (lf 138001058545686) (lf 5704933443) (lf 5704933443)) (node (lf 13651122103079349665842) (lf 6272586616372495335436) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1286173) (lf 1117009264881107028) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 1116994970223067194) (lf 4765294659) (lf 4765294659)) (node (lf 12765570287955625001034) (lf 1130514568553513002) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2105593) (lf 8560081966206000955414) (lf 2105593) (lf 2105593))) (node (node (lf 15235113123) (lf 102265050841116) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 9150593979034708475980) (lf 1646665) (lf 1646665)) (node (lf 9445746397715736690848) (lf 999876089398525960) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3522875) (lf 999900283084193824) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1269899) (lf 3219847) (lf 7969930279830390702118) (lf 1269899)) (node (lf 3288719399) (lf 112161729380396) (lf 3288719399) (lf 3288719399)) (node (lf 8707854109071898083468) (lf 138000118751274) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136904835899593) (lf 118759604551688) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013723795) (lf 1035927978913873974) (lf 999913478834339920) (lf 12013723795)) (node (lf 34638710399027) (lf 100062672371766) (lf 34638710399027) (lf 34638710399027)) (node (lf 121510599237829) (lf 138001058578458) (lf 121510599237829) (lf 121510599237829)) (node (lf 991351) (lf 8560081960708442816524) (lf 991351) (lf 991351))) (node (node (lf 990879889489084556) (lf 737291) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8338874188302428700867) (lf 954873077937373256) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305037) (lf 138001998348358) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 7969876227838769135638) (lf 3547567) (lf 3547567))) (node (node (lf 6912663591) (lf 954848888681562140) (lf 6912663591) (lf 6912663591)) (node (lf 57730333810761) (lf 1008922871206723668) (lf 57730333810761) (lf 57730333810761)) (node (lf 59930430971973) (lf 738675003700232200) (lf 59930430971973) (lf 59930430971973)) (node (lf 3293511) (lf 6272640672762163413028) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 8781442902787499622436) (lf 1204357)) (node (lf 1333122667527831560) (lf 8412724189696705167388) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1044953874766045382) (lf 737366) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 61029942616103) (lf 765702099425329160) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647215) (lf 900805696709787676) (lf 8560172049193664806954) (lf 647215)) (node (lf 3288719405) (lf 11543461932) (lf 3288719405) (lf 3288719405)) (node (lf 16040714439) (lf 138002265882632) (lf 16040714439) (lf 16040714439)) (node (lf 7315742797) (lf 999907975236206600) (lf 7315742797) (lf 7315742797))) (node (node (lf 100066162565254) (lf 1116994971498381370) (lf 7969930296323065118788) (lf 100066162565254)) (node (lf 1564735) (lf 7527172404258653405242) (lf 1564735) (lf 1564735)) (node (lf 53332287348809) (lf 1130522264463933472) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303956185305) (lf 7674566193072293806102) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14966579351) (lf 6715389547731715719196) (lf 14966579351) (lf 14966579351)) (node (lf 125908377215173) (lf 126457259802696) (lf 125908377215173) (lf 125908377215173)) (node (lf 123160269275294) (lf 1130514570432561222) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277083) (lf 7453232287984164061210) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483101701) (lf 3375461) (lf 8781623046772594769956) (lf 2483101701)) (node (lf 837765199679471754) (lf 7822239236948668891180) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 112163810721930) (lf 123152416637018) (lf 112163810721930) (lf 112163810721930)) (node (lf 128108608413863) (lf 909818389160312840) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7600842271574581133446) (lf 819749699509993516) (lf 7969930285327948841008) (lf 7600842271574581133446)) (node (lf 12550824083) (lf 837769592289312822) (lf 12550824083) (lf 12550824083)) (node (lf 114912724066449) (lf 1130512367516958732) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040902862) (lf 6051207673089068548108) (lf 16040902862) (lf 16040902862))) (node (node (lf 85231410240267290920763402) (lf 1117004866834595916) (lf 8560262136579375169606) (lf 85231410240267290920763402)) (node (lf 17248542897) (lf 9150539925943575281722) (lf 17248542897) (lf 17248542897)) (node (lf 123709622493385) (lf 1130507971215212582) (lf 123709622493385) (lf 123709622493385)) (node (lf 2105581) (lf 7674593214670058078230) (lf 2105581) (lf 2105581))) (node (node (lf 2885984291) (lf 819740900128636956) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821732469624815622) (lf 13690912844) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025113761) (lf 1130534363252768862) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260715) (lf 8191093047033168429088) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1237127) (lf 3359091) (lf 1044936279760633894) (lf 1237127)) (node (lf 130303739125925) (lf 900814489246040108) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510062301381) (lf 136354475212896) (lf 121510062301381) (lf 121510062301381)) (node (lf 57731273498697) (lf 891809487940616200) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14027071633) (lf 900819990092513334) (lf 1044942878038360132) (lf 14027071633)) (node (lf 105015642742935) (lf 9150503894947532996662) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107586627) (lf 909809595953266710) (lf 6107586627) (lf 6107586627)) (node (lf 2023603) (lf 828750301761896460) (lf 2023603) (lf 2023603))) (node (node (lf 33537319477261) (lf 125353386082390) (lf 33537319477261) (lf 33537319477261)) (node (lf 5570617411) (lf 9150611983537613340730) (lf 5570617411) (lf 5570617411)) (node (lf 1810525) (lf 1071950177655177258) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 909828289865531414) (lf 3195139) (lf 3195139))) (node (node (lf 6778363941) (lf 900805693421453340) (lf 6778363941) (lf 6778363941)) (node (lf 40136939708425) (lf 9150611993433217990732) (lf 40136939708425) (lf 40136939708425)) (node (lf 7181475939) (lf 747680004065902600) (lf 7181475939) (lf 7181475939)) (node (lf 3211583) (lf 7674728328156437577760) (lf 3211583) (lf 3211583)))) (node (node (node (lf 42334217805837) (lf 3441021) (lf 8560289140584953397286) (lf 42334217805837)) (node (lf 4228243499) (lf 8265096202707324796972) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 138002266234954) (lf 6376005711) (lf 6376005711)) (node (lf 136355080093896) (lf 882809985133166600) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 14295474323) (lf 12214255627) (lf 1044953873154637912) (lf 14295474323)) (node (lf 34638576050203) (lf 1035927976699183158) (lf 34638576050203) (lf 34638576050203)) (node (lf 990910679573217476) (lf 1130514567479771162) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 974951) (lf 936849886958714892) (lf 974951) (lf 974951))) (node (node (lf 4228128799) (lf 1026943869671735392) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 9150539933640156676168) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 138003608961118) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 7969885235038023893014) (lf 3244301) (lf 3244301))) (node (node (lf 819750800901554310) (lf 8486457122796149047324) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99135754527527676485877768) (lf 1117009263874228308) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 107598678076773038304034852) (lf 855768595756695560) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195211) (lf 7231871364596804927524) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1044936279626416164) (lf 1204359)) (node (lf 58827831894059) (lf 9150593952646429409308) (lf 58827831894059) (lf 58827831894059)) (node (lf 50032947060803) (lf 15033172054) (lf 50032947060803) (lf 50032947060803)) (node (lf 61029808136231) (lf 882795691481792520) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302673) (lf 85771235835932) (lf 891813893100847152) (lf 1302673)) (node (lf 11879686289) (lf 1008900881645305900) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412361) (lf 138004279394312) (lf 53331750412361) (lf 53331750412361)) (node (lf 7315497005) (lf 999910174259494920) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972877321) (lf 1008916276754251848) (lf 8560262135479863541828) (lf 5972877321)) (node (lf 4228309023) (lf 900822187169611834) (lf 4228309023) (lf 4228309023)) (node (lf 5973401673) (lf 1130496975964553252) (lf 5973401673) (lf 5973401673)) (node (lf 1153058410315186360) (lf 6125057705276382412822) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6509830173) (lf 774704903586414620) (lf 6509830173) (lf 6509830173)) (node (lf 125908377182341) (lf 954875276960628812) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690018337) (lf 1130531063107223622) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522845) (lf 7969786158045244817434) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3506533) (lf 828759099599880230) (lf 4630814725)) (node (lf 26941055131661) (lf 819749697295401004) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132727140427) (lf 1117018059967332442) (lf 51132727140427) (lf 51132727140427)) (node (lf 135805726941383) (lf 1044926379994693640) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473613) (lf 918828891312324652) (lf 882809992917844030) (lf 3288473613)) (node (lf 1515685) (lf 9150422830154240180278) (lf 1515685) (lf 1515685)) (node (lf 8265082710607389065360) (lf 1130534357749841932) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 131407076245678) (lf 7231799293808627335180) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 102815008792731) (lf 1008922874092453972) (lf 8191291228506517274698) (lf 102815008792731)) (node (lf 17248493729) (lf 102261695627322) (lf 17248493729) (lf 17248493729)) (node (lf 123159866671304) (lf 1130517866820010022) (lf 123159866671304) (lf 123159866671304)) (node (lf 7986864223) (lf 6494019608349008805910) (lf 7986864223) (lf 7986864223))) (node (node (lf 11208532131) (lf 100066027552796) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 1035940071327088716) (lf 127007083520195) (lf 127007083520195)) (node (lf 141302345441489) (lf 738667307118723080) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309873) (lf 7969741125347505913888) (lf 3309873) (lf 3309873)))) (node (node (node (lf 139273) (lf 3375481) (lf 7305793449980110340134) (lf 139273)) (node (lf 130303739076749) (lf 9150485875051465343020) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 15435907174) (lf 130306155323533) (lf 130306155323533)) (node (lf 7047274569) (lf 999895880608120840) (lf 7047274569) (lf 7047274569))) (node (node (lf 1812127763) (lf 954863185889493046) (lf 999907981276201030) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 8486457137089800208438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 1130525562327777302) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 7969732107153134878732) (lf 1859795) (lf 1859795))) (node (node (lf 10478164998020239958028) (lf 1106006) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 13624713411) (lf 136351925076026) (lf 13624713411) (lf 13624713411)) (node (lf 6241869853) (lf 1130511270421233712) (lf 6241869853) (lf 6241869853)) (node (lf 3260675) (lf 1044936278686892054) (lf 3260675) (lf 3260675))) (node (node (lf 125905692565667) (lf 7822338307344378200092) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745223) (lf 136353133035596) (lf 57730333745223) (lf 57730333745223)) (node (lf 6913024035) (lf 855766396733407240) (lf 6913024035) (lf 6913024035)) (node (lf 3350935) (lf 7674737335355692335136) (lf 3350935) (lf 3350935)))) (node (node (node (lf 95118293082253) (lf 3359103) (lf 7969786166841337839658) (lf 95118293082253)) (node (lf 7449600047) (lf 116559775957036) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 137998104625160) (lf 7449731147) (lf 7449731147)) (node (lf 59930565173323) (lf 1044939574134423560) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1745053) (lf 918836587625283642) (lf 1071984267011932264) (lf 1745053)) (node (lf 11584825526706189451290) (lf 8486511180285328752694) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 52232641470535) (lf 1130531060154433562) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986798647) (lf 7969885229540465754124) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375596059) (lf 15301927012) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021381) (lf 13422477384) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332690034767) (lf 1130512370872401982) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162383) (lf 7969930271034297679894) (lf 3162383) (lf 3162383))) (node (node (lf 8486322024707295297670) (lf 1008892084881113116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147973) (lf 123159530176596) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307497681061) (lf 738678302235164680) (lf 130307497681061) (lf 130307497681061)) (node (lf 3457357) (lf 8191102056431446442020) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548871) (lf 3375445) (lf 8560054952304818077732) (lf 548871)) (node (lf 7046832167) (lf 1116978477548617756) (lf 7046832167) (lf 7046832167)) (node (lf 128107132035269) (lf 126458065109076) (lf 128107132035269) (lf 128107132035269)) (node (lf 1062977070778040516) (lf 891800691847462920) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 6346382602072256233604) (lf 3506559) (lf 936849888971980842) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 1035922479141011500) (lf 11745452199) (lf 11745452199)) (node (lf 14027448519) (lf 137999849668616) (lf 14027448519) (lf 14027448519)) (node (lf 61030076604459) (lf 972885277557686280) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3691241495) (lf 102263910252602) (lf 8781695118660283990078) (lf 3691241495)) (node (lf 1126004372998078618) (lf 125356540198966) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 103367511405016791359471638) (lf 1130500274231050272) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136356019617974) (lf 7010456384819777716246) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10805829783) (lf 15435874315) (lf 10805829783) (lf 10805829783)) (node (lf 117111478853827) (lf 1117002666804461640) (lf 117111478853827) (lf 117111478853827)) (node (lf 6510338079) (lf 1130531062570352702) (lf 6510338079) (lf 6510338079)) (node (lf 3326223) (lf 828750302701420570) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597579) (lf 3318163) (lf 7674737337554715590692) (lf 1597579)) (node (lf 102816082665643) (lf 126454307012636) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291179273090748661770) (lf 126450951569494) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608643271) (lf 999889283538255880) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695883) (lf 85770967531548) (lf 7231979457584931782704) (lf 1695883)) (node (lf 1532083) (lf 125355869110316) (lf 1532083) (lf 1532083)) (node (lf 12396576851988690042896) (lf 1130493675819008012) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1957999) (lf 1071971067906097160) (lf 1957999) (lf 1957999))) (node (node (lf 153937533730824) (lf 954875280517398604) (lf 8191264204709729747014) (lf 153937533730824)) (node (lf 12819292335) (lf 112162668904506) (lf 12819292335) (lf 12819292335)) (node (lf 66526426865737) (lf 1130514568150859812) (lf 66526426865737) (lf 66526426865737)) (node (lf 893021) (lf 7969732112650693017622) (lf 893021) (lf 893021))) (node (node (lf 10805813393) (lf 774704904928591900) (lf 10805813393) (lf 10805813393)) (node (lf 8412670172895966150788) (lf 954875278302806092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944727638820388896) (lf 1130522267685158992) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227943) (lf 999900282681540634) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1613957) (lf 3441003) (lf 855785095410728998) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 837764094731173932) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 16643981402) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266394278) (lf 891806189405683720) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288604689) (lf 94564040146951) (lf 1044939579503476798) (lf 3288604689)) (node (lf 11437512784544503578646) (lf 9150485880549023481910) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728595) (lf 1130496975025029142) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 8559964867118130970636) (lf 974899) (lf 974899))) (node (node (lf 837756402579759242) (lf 116557561544788) (lf 8560289168072744091736) (lf 837756402579759242)) (node (lf 140750240481440) (lf 1035930175722438714) (lf 140750240481440) (lf 140750240481440)) (node (lf 51133398212635) (lf 1130507971483648042) (lf 51133398212635) (lf 51133398212635)) (node (lf 210014640652350) (lf 7305703369191469744150) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12013854883) (lf 8412553052910864777244) (lf 12013854883) (lf 12013854883)) (node (lf 1035937878814244998) (lf 8486511192379956658252) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8302034753247350751392) (lf 891789696731021320) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3391803) (lf 891813892027105312) (lf 3391803) (lf 3391803)))) (node (node (node (lf 352267) (lf 3506553) (lf 7969885243834116915238) (lf 352267)) (node (lf 1062946280693858444) (lf 8412634126500250615852) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707800064226900869260) (lf 137998776573974) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835916005) (lf 108863999754248) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1466515) (lf 1008906378532012043) (lf 999910180299456586) (lf 1466515)) (node (lf 16711622839) (lf 1008906378532274230) (lf 16711622839) (lf 16711622839)) (node (lf 12544308438262711230532) (lf 765696606900404250) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 958565) (lf 7969759128750899150860) (lf 958565) (lf 958565))) (node (node (lf 10805813389) (lf 125353654517850) (lf 10805813389) (lf 10805813389)) (node (lf 15235342531) (lf 918844282260521032) (lf 15235342531) (lf 15235342531)) (node (lf 6241820701) (lf 1130531061630828592) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 7305793441184017317910) (lf 3350935) (lf 3350935))) (node (node (lf 15369281669) (lf 918820093004709916) (lf 15369281669) (lf 15369281669)) (node (lf 44535120437257) (lf 116555346788436) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504007331) (lf 972859988789870600) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 8191291205416773091360) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 7453277329477995986980) (lf 77978150488493595035746308)) (node (lf 7046733833) (lf 85769021243420) (lf 7046733833) (lf 7046733833)) (node (lf 972891882211819716) (lf 125351037190230) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1062977070777794724) (lf 999887084514967560) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 7527046286980775231620) (lf 819740903148535836) (lf 8560145027595900534826) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 1008900880974168108) (lf 16040452263) (lf 16040452263)) (node (lf 14966972619) (lf 138001460477960) (lf 14966972619) (lf 14966972619)) (node (lf 13355929156955920744490) (lf 909835981346619400) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 819742003734659206) (lf 102263910383674) (lf 8560181070686570725444) (lf 819742003734659206)) (node (lf 4094124061) (lf 12214681654) (lf 4094124061) (lf 4094124061)) (node (lf 48934106603593) (lf 1130512368859136032) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988264583256) (lf 6493974572352735019030) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12819095707) (lf 16644104312) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 8486529204579442917448) (lf 125908377182403) (lf 125908377182403)) (node (lf 123160269275294) (lf 1130522266879852612) (lf 123160269275294) (lf 123160269275294)) (node (lf 3490073) (lf 6493992588950267789338) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 8560226089090658467876) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 6863008545114027376684) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 927853687049044106) (lf 16643981398) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407277777063) (lf 101166210138120) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433759) (lf 1116978478555529244) (lf 7674737344151785357360) (lf 1433759)) (node (lf 12282388643) (lf 1116987273641803820) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573325) (lf 138001058463756) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449927759) (lf 1044957166320730120) (lf 7449927759) (lf 7449927759))) (node (node (lf 50031738724379) (lf 112159515033676) (lf 8191291226307494019142) (lf 50031738724379)) (node (lf 12819308705) (lf 8486457139288823463994) (lf 12819308705) (lf 12819308705)) (node (lf 6510288969) (lf 1130496976098770982) (lf 6510288969) (lf 6510288969)) (node (lf 2105595) (lf 828753600967917590) (lf 2105595) (lf 2105595))) (node (node (lf 1008894837821505680) (lf 7527091322972686172188) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 56630687883331) (lf 1008918473160179788) (lf 56630687883331) (lf 56630687883331)) (node (lf 123710025179345) (lf 1130534362850115672) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162411) (lf 6493992592248802672672) (lf 3162411) (lf 3162411)))) (node (node (node (lf 188423) (lf 3309935) (lf 936849888703545382) (lf 188423)) (node (lf 97318390292621) (lf 102266124582956) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 126458870415456) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870067985174806694) (lf 101166881308680) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456909) (lf 11543085067) (lf 936856486981271620) (lf 11879456909)) (node (lf 105015777091735) (lf 8412634131997808754742) (lf 105015777091735) (lf 105015777091735)) (node (lf 5704933395) (lf 1130507970141470742) (lf 5704933395) (lf 5704933395)) (node (lf 2056439) (lf 6493947545257412608012) (lf 2056439) (lf 2056439))) (node (node (lf 18143888236557) (lf 9060434006) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 123157785346106) (lf 5033730115) (lf 5033730115)) (node (lf 12765570287955625000986) (lf 1130517867088445482) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2105569) (lf 855785094336987158) (lf 2105569) (lf 2105569))) (node (node (lf 8338730055520019054755) (lf 9150422815860589019164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 8486529206778466173004) (lf 44535120453701) (lf 44535120453701)) (node (lf 9445746396616225063072) (lf 1044912086343319560) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3178813) (lf 1044936279357980704) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1400971) (lf 3375485) (lf 8560226090190170095654) (lf 1400971)) (node (lf 4228259887) (lf 9150503889449974857772) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 138000521404464) (lf 1695823) (lf 1695823)) (node (lf 1117020816129425608) (lf 122058139484168) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14161207443) (lf 100064618692662) (lf 1044949475108126800) (lf 14161207443)) (node (lf 34638710399003) (lf 12214517814) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832836821) (lf 1130507970409906202) (lf 14832836821) (lf 14832836821)) (node (lf 8121147495) (lf 855785093665898508) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302559) (lf 1138778) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 8265096218100487585864) (lf 1613893) (lf 1613893)) (node (lf 15101304989) (lf 138002266783818) (lf 15101304989) (lf 15101304989)) (node (lf 3383707) (lf 8191237156723686408214) (lf 3383707) (lf 3383707))) (node (node (lf 88859811120685952352403462) (lf 954848888949997596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852041) (lf 1026937269984641108) (lf 48933703852041) (lf 48933703852041)) (node (lf 59930162274341) (lf 747682203089190920) (lf 59930162274341) (lf 59930162274341)) (node (lf 3342663) (lf 6494001601647080685604) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 891813892295540772) (lf 1335429)) (node (lf 1400875) (lf 8486511165991677591580) (lf 1400875) (lf 1400875)) (node (lf 1044953874766045380) (lf 136347495645270) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 57731273252903) (lf 792723697592205320) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370723245044590002182) (lf 918820094950866972) (lf 8560181056392919564330) (lf 81605370723245044590002182)) (node (lf 3288702993) (lf 1116987273641672748) (lf 3288702993) (lf 3288702993)) (node (lf 16040845519) (lf 138002668584968) (lf 16040845519) (lf 16040845519)) (node (lf 7315742765) (lf 1044943972181000200) (lf 7315742765) (lf 7315742765))) (node (node (lf 819742003734659206) (lf 918844284475113544) (lf 8191291225207982391364) (lf 819742003734659206)) (node (lf 4228341815) (lf 900822185827434554) (lf 4228341815) (lf 4228341815)) (node (lf 66526963769431) (lf 1130525562998865952) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956054201) (lf 7969714098252183502870) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14966841503) (lf 7379472334386467536924) (lf 14966841503) (lf 14966841503)) (node (lf 125907571875973) (lf 13422641224) (lf 125907571875973) (lf 125907571875973)) (node (lf 14966964382) (lf 1130517868967493702) (lf 14966964382) (lf 14966964382)) (node (lf 3375389) (lf 6494019610548032061466) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3391845) (lf 8560289139485441769508) (lf 4630585349)) (node (lf 1417261) (lf 819749696221659180) (lf 1417261) (lf 1417261)) (node (lf 113263322349706) (lf 15033172058) (lf 113263322349706) (lf 113263322349706)) (node (lf 131407143526599) (lf 936839987327189000) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187857) (lf 900814492802809900) (lf 8191327243009885143088) (lf 1187857)) (node (lf 12416606373) (lf 8486340043499488362550) (lf 12416606373) (lf 12416606373)) (node (lf 123709085556881) (lf 1130514566540247052) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040902830) (lf 6272568601973985820684) (lf 16040902830) (lf 16040902830))) (node (node (lf 85232590831888008332066826) (lf 1117004867103031372) (lf 8560289158177139441734) (lf 85232590831888008332066826)) (node (lf 17248542881) (lf 102260621885498) (lf 17248542881) (lf 17248542881)) (node (lf 136904298930389) (lf 1130511269750145062) (lf 136904298930389) (lf 136904298930389)) (node (lf 2105565) (lf 7969741119849947774998) (lf 2105565) (lf 2105565))) (node (node (lf 2886000675) (lf 8264961085922410414108) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 1117004865827684428) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709890961617) (lf 1130534363923857512) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309867) (lf 8560027928508030550048) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1368199) (lf 3391859) (lf 1071957877524906022) (lf 1368199)) (node (lf 97318390243469) (lf 8265042159511796252716) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 126459138850916) (lf 130306155323589) (lf 130306155323589)) (node (lf 7047274597) (lf 909823886718533640) (lf 7047274597) (lf 7047274597))) (node (node (lf 14027202705) (lf 918834388870463542) (lf 1071964475802632260) (lf 14027202705)) (node (lf 7010591510958326464662) (lf 954863182332723254) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295916739) (lf 1130514567211335702) (lf 14295916739) (lf 14295916739)) (node (lf 2056419) (lf 7969714092754625363980) (lf 2056419) (lf 2056419))) (node (node (lf 51129505521677) (lf 126452897726550) (lf 51129505521677) (lf 51129505521677)) (node (lf 5570650179) (lf 1035930175990972474) (lf 5570650179) (lf 5570650179)) (node (lf 6510321755) (lf 1130534359763107882) (lf 6510321755) (lf 6510321755)) (node (lf 3219847) (lf 936849887629803542) (lf 3219847) (lf 3219847))) (node (node (lf 6778298373) (lf 900805694495195164) (lf 6778298373) (lf 6778298373)) (node (lf 48933703852103) (lf 126457528238156) (lf 48933703852103) (lf 48933703852103)) (node (lf 6778806339) (lf 765694402843820040) (lf 6778806339) (lf 6778806339)) (node (lf 3244351) (lf 7969876233336327274528) (lf 3244351) (lf 3244351)))) (node (node (node (lf 80999653353768227677749252) (lf 3473789) (lf 8781650069469870669862) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 8412670155297269645356) (lf 7449468971) (lf 7449468971)) (node (lf 7449747535) (lf 138002668888144) (lf 7449747535) (lf 7449747535)) (node (lf 136355080077512) (lf 891817184522125320) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1745043) (lf 12214951990) (lf 1071975470918910040) (lf 1745043)) (node (lf 32439015923739) (lf 100062672404534) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232775721031) (lf 1130517866014703642) (lf 52232775721031) (lf 52232775721031)) (node (lf 974935) (lf 972878683977744396) (lf 974935) (lf 974935))) (node (node (lf 6375612447) (lf 1035951068658057312) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 109957203279944) (lf 55530505183301) (lf 55530505183301)) (node (lf 1008927826794610844) (lf 138004280049768) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3260685) (lf 8191246163922941165590) (lf 3260685) (lf 3260685))) (node (node (lf 1035923583015338118) (lf 954848890023739420) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99135754527527676485861384) (lf 8412724220483030745172) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 130307766132963) (lf 882790193923571720) (lf 130307766132963) (lf 130307766132963)) (node (lf 3244363) (lf 7305658340891777351716) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 8560145024297365651492) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 8486529180390187106332) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979623499) (lf 1117015860944044118) (lf 58829979623499) (lf 58829979623499)) (node (lf 108203214782563847118798918) (lf 891802890870751240) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1433745) (lf 1026906483658555399) (lf 972878686393663536) (lf 1433745)) (node (lf 97318457409680) (lf 123156845821996) (lf 97318457409680) (lf 97318457409680)) (node (lf 53331750395977) (lf 138004682096648) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906676941) (lf 1044946171204288520) (lf 15906676941) (lf 15906676941))) (node (node (lf 5972959241) (lf 1035937874518523976) (lf 8560289157077627813956) (lf 5972959241)) (node (lf 11732412989545260630046) (lf 109963645616186) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8120901719) (lf 1130500274499485732) (lf 8120901719) (lf 8120901719)) (node (lf 1153058410315055288) (lf 6272631657866327261206) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10625756950164884652048) (lf 774704903854850076) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412670172896167502018) (lf 954875277229064268) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332689952801) (lf 1130534361642156102) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211553) (lf 855785094605422618) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155205) (lf 3408231) (lf 7231916401692590342182) (lf 1155205)) (node (lf 59926672416811) (lf 100067101294636) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162635) (lf 126450951569498) (lf 59928820162635) (lf 59928820162635)) (node (lf 135805726941351) (lf 1071947978161569800) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5435957261) (lf 954857684640038923) (lf 891817192172601406) (lf 5435957261)) (node (lf 12349489316) (lf 7527172402059630149686) (lf 12349489316) (lf 12349489316)) (node (lf 941365585509941392) (lf 1130488178931875862) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 131407076245678) (lf 7453160222693544607756) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 102814874558611) (lf 1026937272601968724) (lf 8560262138778398425162) (lf 102814874558611)) (node (lf 17248428193) (lf 12482953274) (lf 17248428193) (lf 17248428193)) (node (lf 136354476007636) (lf 1130525563401519142) (lf 136354476007636) (lf 136354476007636)) (node (lf 7986864191) (lf 828755799991205910) (lf 7986864191) (lf 7986864191))) (node (node (lf 11476967587) (lf 9150404801462079504412) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 112157300310092) (lf 127007486189767) (lf 127007486189767)) (node (lf 123709622460577) (lf 765688905285599240) (lf 123709622460577) (lf 123709622460577)) (node (lf 3359031) (lf 8191102054232423186464) (lf 3359031) (lf 3359031)))) (node (node (node (lf 598025) (lf 3408249) (lf 7674728331454972461094) (lf 598025)) (node (lf 792728653582860428) (lf 7822338316140471222316) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793800333) (lf 136354877866086) (lf 121509793800333) (lf 121509793800333)) (node (lf 66527500738633) (lf 1044931877552914440) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3422773267) (lf 100064618528822) (lf 1044943977549987910) (lf 3422773267)) (node (lf 9076653869361651826838) (lf 954863183674900534) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632900) (lf 1130534358420930582) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859763) (lf 8191093036038052151308) (lf 1859763) (lf 1859763))) (node (node (lf 10805813403) (lf 704523) (lf 10805813403) (lf 10805813403)) (node (lf 14161584323) (lf 7822338331533634011208) (lf 14161584323) (lf 14161584323)) (node (lf 6510321749) (lf 1130512369932877872) (lf 6510321749) (lf 6510321749)) (node (lf 3285391) (lf 1071957876451164182) (lf 3285391) (lf 3285391))) (node (node (lf 15369281699) (lf 918820091662532636) (lf 15369281699) (lf 15369281699)) (node (lf 48933166964745) (lf 116554273046612) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504023779) (lf 882787994900283400) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 7969885240535582031904) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112710479126669) (lf 3383707) (lf 8560081977201117233194) (lf 112710479126669)) (node (lf 11879702699) (lf 9150539918246993887276) (lf 11879702699) (lf 11879702699)) (node (lf 6375989319) (lf 137998775795720) (lf 6375989319) (lf 6375989319)) (node (lf 59930565173291) (lf 1071961172301299720) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1745029) (lf 918836587893719098) (lf 8560172060188781084734) (lf 1745029)) (node (lf 11584834533905444192282) (lf 1008906379203444790) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 65427317907527) (lf 1130534358689366042) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986667575) (lf 8560262104693537964044) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228112407) (lf 15301640203) (lf 4228112407) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 1117002666804428872) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338139) (lf 1130514569895690302) (lf 6510338139) (lf 6510338139)) (node (lf 3211535) (lf 8191291199919214952470) (lf 3211535) (lf 3211535))) (node (node (lf 3288653861) (lf 1026906483659030556) (lf 3288653861) (lf 3288653861)) (node (lf 119311039013063) (lf 9150593983432754987092) (lf 119311039013063) (lf 119311039013063)) (node (lf 130307766132933) (lf 747685501624123400) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178833) (lf 8560036937906308562980) (lf 3178833) (lf 3178833)))))))
set_option maxRecDepth 524288 in
private def p39306 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x333402787bca31f09c42378635199a013c8c780c30531463e027846f192632243de84850912463c64a8c9b0d0e140460947bd84e2493414cc0970f0a0a643b187bca4b733340bc8ceca4b305e40be8cdca4af1a1c66b525580ca019c674524d8196030c64b524780d6059c9064007800e0a3402b86db248e07d2925c501021948ce146805724530b340fa40078e620a3403591f104c22a0400b8029005a488c926809d016205bc0cb81890116021c21b8439029a001c0c99228800f00a491181b10e620a348f8826100ce09dc925804f000e49446758d651ac2037424185490d0e10a49198136a4a721343ca5251841608e464a924f84ee019c23e8687152608843d887570efe025c0638ce10a92345a003cd1f19c634046958d2701ba031c003524d851a1c9419582cd1a4235641058c8ca4971cc414691f104c21c94924832b059a0b5466652498052488c01680b1032e064c21b8cc9198632fc66b8cdd04721a1c2a48a92a45348a46635247859a0afa920c72f019a0d22914cd051a8633a46a88d4d018e09c403280dd000f120c2a48006a3e31c949234a818e621c94540924100d647c4908828d24520984923c1c5046949160da806708b2113c6c98da5007a0d3c00752318c220ee2908d1f11a5a35041008c9ea3e3490454082571ad247c49088d40a3e3015c14681bd23e207d20b0c1612461490e1028d68a4832a04914923ca47f21b43c9523d8e621c94131826700de0a2491dc1bf046948e621c91a908a6113c6cf8d931b560d341e787531b6a48de2478596a46b21ac3f3475388e6014c0be80970efa1e043a9875b0ffe1fac252857b07611fe63c9875f90da1dfa003c1370f261e543ab875f0efe1fe404b800708492a065408d78a4671e5442687f8a4631c940a3c06d028d483e907814f00d632f2917c6db0d9e015402b82dd240d48b61028d40a447063c8fb521581c6043a540ca81244e355c1968d6904720af46964a818e4a2a046bc82e3242a0caa540d2231501485614682831a8235a4908c205193d2a0646488c7242a489c6ab809d032e064c0c781891b6a337c67f80dd242236948d48d9f0a022a02915c87f10a948a61968d78a44f1c9490dc06f243548962278432a32f01c48cb47ab8ec61eaa911c7330e5e027405180b1032e063c0c48db519fe34642c4857f0a92483c6d28433133a2a0c0b6844f0b954886440884590e6211290fc2cf021d4876067829ea4271c94909521b851208c290ad2151a320cbc6bc52198e4a01b490bc15f028d48560b7872502e205cc67f8cdf00da484e075814aa42333fc68c920f2416019439987250a922a4c523821d133e04dc0b687930f2a00fc04587570ebe10e43bf87f9084a025c1a780c91b2611646d5520f829a053c65e920d807e021a905c47f08f648266cf91a91b49481e39280a901560caa902d1fd1a59480e392809d2403027c19551ff80ae0a348fec1bd03e947ee02b828d037a07da8fcc7330db20e5427a51f78e4a47d6036814aa3e7124c2cb515d8dda45728f8c2cd1af147be1c887c38ae213d23b6c76d0f8507260e381c90dc546fe2ba91be8e1f1384407870f0ed71dac43351ed8ac606742d251eb825e05623b7c85d0ede21f48f4c6ed0e91479638191e4a3cf1c0c3a691e585ce1c7a8f1d19d005d47862d286e9099220b440584e0a3bf06fc02081e8a3bb1be43a447bf90fe1efa8edc0b30b2947662d191d7901221cc41551d58dca1c3a8e9c10b058d216642c86cca3a31e64405c8631015206e40d887f0f2d1e3e3b5878ea39f017c28e8de6a39b01140f447cb904620c43e551cb900e472643f881aa38f06ac2e747698ed21f0416351c5900e204e43f8812a3871c941838309056608ba2f4c029005617a28e0c57500fe06a40b651bf834e01fc0b651bd8dfe14648ddc10b0a0946e636b9174a36f0a1c11751b58b4613164308863105912ee25d80a1098946ce30391b18e7213d28d7c6e90a1e132426f51ad802a00ac1d041c1838206fc18551ab860e0c2c03781bf051208ba217c363085d46a6038848d06c610da8d3c65b16b10f761ee8ea107b23a4a8d2c74b0e450f761f68ea507ba3a42185c7250615468e05080b1035d0fb61f683d71d2d0f0e02c83c28c4f189c31886e2a3430a9c15f519f814e02b401748398e5a20e44318874a33b07040e186e2a337016424683c2a33301c464d9197891e10da8cac4970169464e07484daa3231d3439147218e021c828c7d17d22f546360718100a31715b423651898a761c8a8c3c6a30e7546162da84890985460e33b86730e021c7c39786e2a30321ac3ff517f850a1af2217c071091a10ba2e1c5c30b761cea8bdcc950a92326a2d6c18b035e1d3c2d6873a8b2301c41ae917a8b1b1644058858ca2fb062c2da84890b2545ee2258485085d45e60f381df005d45de37985310e1d45d62ba873aa2e7156c20f86950a9a1cb440d917190fe21ba8b7c28b046145b6372870d0be645ae42f883790e620da123c2470f771cb43dd885310ed45a636c91678d4645962b6873aa2c7156c20f8552a2c3155c2a7515f896212e405a515d8e1a1d1c8adc85d22b321fc43e51578dca1bc428f870e81e303c40a25155a2aa2ff42888c1ca2ab145c2918be8a2a71b94379870ea2a3135c26c802ea29f155c2bd914d89a21532385c6e50e15) (ReplayFast.packedGroup 6 0x1c34486c72d10be21cc43847ad90a61eb23abc757121a4b7418a8725167a01b490992c101ca05248fb815f015e06445768a3d0232345c18b8af70e8615fc9728d18947b1cbc18a83470e6231f497382c3190e481c8f88c85191209941208a3ca5cf326c18a8af70e8615fc64f92e5a5ca2bfa576ccdd25ce0c5c57652e7862e162457b4d159a2a330408f8c7e9a2b047408d8c8299b7336c68a811919314b7618b88ee967b2cf465f8c81023233b4670833919d6082c90ac2bd19c52cf63ab805501c6043c05780b1032a33ec3a186bb19fd243690a92dd197e2cf467d81950e4a243408a4b3d8e4a2cf45a452e58e661cbc1a385cb25c70a1495d52dda42648543ab80e523ee02bc96cc0b1032233743a1928b8d76337a59ec589167948563928ab902162cf2387c6e5099614ac2ac870e8ed71dac4075207850247f267ec6ed0e191d5e96c82bd0db60afc96e832f255e481c19692152516338c67581ff041a1d5c6728cfd052218bc0fd52dd8db60afc677806d01ca47dc05492dca5c3220440ec87310394b7696e8cef065e4854670811919014b7639280e5255e052496e815f1a16046464752d9a5b235aa96fc0e50295218643188608f0b1e1404b52dd99de484c66752db866648f290ad215255e32fa404c87310114b669578ceca5af10dc6bf52d5846a351a51ec725147a2932969ccff25a31d0c67d52cf865a33b251ec31714794b360d58346a5971bdc2c18748a59335fc23e8d88a58f063c19552c58ca645b2961d2470691484e0c69212a58301b439280e502c6052295fc2a3062e0bea923c0cd248d4af614892bb89161aea95bcce90d0e33d268dc293256e001c68d92baa56f346c95b92bb9a660814646517ba2f6320295bc72505224adc1958d1b05aa1adc3208ccd257235d46b6850115154ae624b86baa56f346c149872f03120d2295ac48b01694a1e135826d1a5d492e24b85929ab3013c6a88d4b1ab206049254d1ba50e4ad41668c8704160af468d52b5a50e0a4c94a82910e4a4ab6956832aa52311fc23d9290859f1c940c982cf06554ace1058d1aa5630a4435d52af81ca488a906c09d0146483290fc0550326487a954c46f0d754a1e943829125524ab605886baa5534a1c148872525514a1e939816f0e4a4a1c5498a4d040a04c4640929b81ca47da943d27302de2a049138725065e4a8494d929f00da4a1c05992a985c60caa94fd28b197e05c4660529ba4e60cbc0b79213253e05c494d52a182de34140b8817319d2484c66352878d0e08140b78c7f192a05e421b8c81005647da357c0510f061ea404b86af03dd49ce1498756a31f088404b875f0f611ebe43587ae909f4a849438caa8ec7065c2cb475795024a54102875708fa120494c475795024a5494b92a9040a31fc063805104e2001c9568c8900ce025c3bf87850eae1d8c3d8884f255e081c64e8271231e49cc64a86870d6618440f6861d19262c3c173811b0cea100c64c52738dae1b3c20c91a92532193c30e9272a31f06dc03386d70d9e08843438c952352193c8c752af836e019c0288271046e48f41108687192a48943de52ad8e4a01bc1448231247a094c95152ab9a9a46a46a552a9a52a0cbc94d52a788664a3421c803300f14a960db861d03dd4a8e0ff820519094a86122823d1a394a7e1028c80a53b015408a529b840a320a94ccc952352324a94ad295252f015490ac193059e485294ac007198a4a541978d02a52b0464643529388fa1204948cd3b235234e292dc04f012e496c08647c590fe1f12947c0b106554a3603891a9086632d42278d96a51705cc0bc8ce0a51313e460952878472329a942c7250db61b3c0c4832f05ba0caa941cd3b0c3a3652940c86d0ee549fe6728cf50c3a46a467951718d9a1cb48b88854a4fb21f43a4527b8dca47a443ec72d22e221f293ccd9723e636a2915c5f30d9a48ac41a52778082021a93ac1ab069149ce392925d18b949c60b8814f012e01e4937c77d10d61dc2936c72518822d640978a26a44b1214912526b88fa12046ca52698fde1d9e04b87670f0d1d6e3ad92678f02025a932c09707661e04931c85b0fd5498602880531a71497e0d88234a44b01ac912525d84322d62928c3530a020ee2927c61d076549360148234a49311f424092299ac246a46af52198d0e0d4c2a4842aa42701b4909518f95561aa45564cafa352366a003c007247a489c540918f195e35126acc0db01ba488c6744caf9502001c8c7872f069235645408007231e48f4146872503120cac16a8caf199a015c90c817924511ef63de8477192d48a602780bd047a09dc0339229249202d42378298a49302840d685931aea2a542bf8a9ea45301c446686871add486690c8cec9ab32a040038d59231f48f4913828d00ae1ccc39282cd065e0cac0fa80a3016205bc0cb818f005a06c40de816d086e463c9148d0719d632b468f8d431aca35840a785490482267a914c04f245249249278239047a329a924c04f24a2349a914c73302da32ac68e8ce91a0a35346a88245029e15244cf518f8326028c9139249198d001e1468057000e06f4914918f03260624926525b8f12216c3c0524d999a323408c8d08a31f0a349208007037a01ac8f8805715021cbc392832b016a0d2416a8161248e08dc92a81f724b633b46ac846f0dae1b3c8c78645090e)) (q (ReplayFast.packedGroup 6 0xd749388d93197a0f5491287531b55016e63386af03264c3459e805b1a7e361467d92a71aa20bd4982847d090232be6578da2a60b4a9c6a881b7167a33ec032816f0162028c02680970efe1e04436885b0f621fac11286871b4646a421b8d9b06960d7430e92d5a6363642953c0af01461c9411a924f837e0804695405b8d5e064c927805b267602bc102928b8402347a02dd24f167a016c93fcce5040a33aa927c48318ce2cf40b780b101460134927921519ca4a2c92a8ce9256e025c34391a9086e1e0493f8cf306960d7442d8cf10fd64c6a945cb3d19c74bbc1008ce2a49f1abc0c38193249e1d0c685524f8906319c0b7804d00ca025c02d877d10d61dc435781930e86019405780a30e4a351c11892f9046e4cbc65841518e86351a02dc48318ce05bc0268065012e1e0442d87eb0efe21b43fa87b10f261df443587710d5e061c0c980b1014605448d48433086e10e41a5924f06ba126c912928b25aa016c65a814f254d4b560328d37195200dc0a7807880b70194026861d0766016c1ea927119654a2e0268d031a1e3434942c61d2635493e05180b10d5e064c0c3848302de013403280970efe21b43c987b10fea054421b834b23521e0442d87eb250a340c6898d0f07b6493a942c6af030e028c0588193090605bc0268065012e1dfc43687930f621fd40a88433087246a43be886b0ffe1d0c6c08d7d0b3e0f6c252415180ca120c0b787250fce1d0c69a92d518e235fc2a4868716920884214842b05e20bdc39e81508fcf1c943f38d0a99c31a1c5a44c678d5e061c0c9930d167a02bc39280c1018602e40628ce11a16345c68c8d07194a344c97c92251a0a1f9e68882f50d0e15245a446af8d5e02bc0518725198a1f9c6638235037e080466147e78d5e02c4057928b0d5e3314139930d19ba4c149858b3d197e0194633816f015e013439287e719ae15243438b490e7a1d0c17882f7199e4a1466080c1012e1dfc43687930f621fd411084290856054634e800b06ae0d648b88151026d1f9e59e8cbf00ca05bc05880a3009a46a4219843719a610e4015801906960d7430e8cd1006e0f541d987e70fd621ac42d87e10f020dfc04b84dd018202e46608ca102ce0402986c6af167a1b6c3678725032e06541708ccf197e331410282011992330c9778cc705ea4cd466f930d03da1aa455c530d8d5e0654662820519924cd459e8cbf032e333c1008cc325de331c17a930b00ca09e40c58cc1018205bc026930d19be1b5c3678725044a2d5c3d8864f10da46a43bf8cd708fa025a986c1950d5e33141028cc9266a2cf465f8197199e080466192ef198e0bd43928b590dae1b3c66f864f0d0e46a466b530b815e028c39281b1036e08d466346af8db61b3c0818119263e4d1c18a82e10d5d1f5e23e848126151abe59e82050d5e3384676833919d51abe1008205058609e40b780b1015e0134032933d1a0e4c3498781b705ea0c7c3eb87d910b621343d386af03de4cc468c533d84020814161818b267a35d419c8d64a67b02bc99e82f51a3e0ce4690cd4525de348299ec725267a2ad29a3d31f02324d1c68582051ad60ce46ad53498d0e351a9a3c0af0206046498f9285040a34241968d06a68b062c0cb8d0a90af21cc42b86cca68706dc17a9341846e087a99fccfb0316338299ec7250b122aca98fc0af01624c7c08c8d03031634fc0578103250a4cee3a18d34a67308dc906533785ea0c7a99ac0b1015e1aea96ac0af01461c940d881b725a94cce2cc858ca65f00cc99753318c221afa997c14f00ed4cb66ab92ef1a594cae35f8d68a65309d41358d5aa64f046468b5325816202bc23c847d1b3636d4991c6410d7d4c863438da2a63f1aec6a0523184fa355a0fec0b1015e02a40518d7f235210dc6be802d0696140491881fca63b046468851fd815e02a48fe5205858202bc05492049b3b19049848d25041e367298dc3d507654c6630881f6a62f167c2555309816202bc31786be967b4c2459e53158906482a985cd112352343a984d30b26114c4e3a18d56a62321343ec530f9a0a4bbc680530d813a02bc06080b91a02329412b829ea61706140c880b1015e046468b87430d763462984c185031e4c1e08c8d0a967b484c0c78ccf015e2cf2982c47b08fe335c8d48cd2a6070a0c963475f801e025c3af8754a4771b6c3678119199a038c02a81110226064c16c4d1f8e4a347c6a1806f24754bfe97f8cfea5df06fc977530180aa065408852ff85ea355a97ec4371ac11f9642d87e4a5f71f743f752f980d61c941278230a5ef0a1435d526fa4de025a97ac77f012d1fe617a80970ff204d28c0c097095646043be52f39a860bd46ad52f180de47c2977c72500de09341195233859a0d1a68ac1bd2465336e68a8cdaa5db0bd409a52eb8aae13442bd854ea5d3015c90352e580ce087a67ec6e519f9485e0368725030a485a8f8c72523e148563ab82e324291f1e43987c6a42b485490987570db61b3c95782daa59f0af4132521599024b3c675820b24294b3e96787570db61b3c97292e785c60b6a972c7570db61b3c97282e305b14b963ab82d119d94b7640292d98fba1dea3dbc7b7104e1de290ad21519d949de03580cf04ae49da3b3c767100947c60e2828704691d863db800f104e1d8259ed21325b12bde66e874319bd2bb614081f4947b) (q (ReplayFast.packedGroup 6 0x4d6c21b935106ba33c2001c00125e24cd4001920ba68e355a001c003167a00049789255269605bc02693352462025c3bf886d0f621e4c11f809d015e0bd409a8009043e08dc14f4d1d89e21512659c4390865000e001814d25aa2cf400092f124aa4d2c0b7804d266a48c404b8783109a1f643bf886d0f621e4c04e80a31a3a0bd49ab813b26ca002c0048cb3043e08dc043936b07b632e268ec14d25aa2cf400092f124aa4d2c0b7804d266a48c404b877d10d61ffc04e80a31a9e34141ed814f195600fc0448439033a1292001c14d167a00049789255269605bc02693352462025c3c1884d0fb21dfc43687b1025e4d5c9b2920b000600d468e8ca72672087a905d2d50e5e1ccc90585cb032a00049788b3d24aa4cd4918934b02de013404b877f10da1ec40978783109a1f649ab9365029a4dca905c58d24154dce59e800125e249549ba8119194a34149b98d00a6eb331c6508cc326e748349a0c1b526814d960a78d051a0206d4120821ea4174cd49a58b3d00024bc492a816f009a48c404b8783109a1f6496a812f26ae04b40a6877f10da1ec43aa8315016202a405187330e621b640cc9365029e038c659920b26e6463427a838b086e00bc23481b1241a003c11b8353043e3532905d2d5000202c405780a901461ccc36d873101c632cc08082bf09e24dcc168920b08c54dce058809d014610cc0448cb70a9232ea659c00125e24cd4918934b167a49540b780af0152011c01f936d19654d9600092f1266a48c418a934b167a49540b780b1015e02a40518d191a0a345c9b687e71a1a0d7421b535780024bc4918816f015e02a40de9364a5ab0004978933525aa355c9aa9356a5ab4cd496a935b167a00049789255269605bc0269231012e1dfc43687b105ea4dd410f823726e54dd699a92d526b60bd459e800125e249549a5816f009a48c404b8783109a1f6405780a903624bc49189365a6ca07d29b9c23f26e302749b7c0af053d4dae59e800125e249549a5816f009a4cd491880970f0621343ec878110b61fac05780a926d54db602680970f0621343ec878110b61fac1ea834d26d70ecc9b4c61126cf07ec9b2c2c1063d4d8e00b81f6a6c306ec0dc935f8d3a45c29aec50119ad4d6e00092f1167a4d6690a92b719fd10ae343842aa67b0004978933ca6af00049789347a68e3412918c27524614b569a59335167a0004978925502de02c405780a90146013420c8433086e112c912843925aa355c6a4827d26a2025a96ac34b003200ac016934b266a2cf400092f124aa05bc05780a9009a09d404b92d526a21d0c6c953518f02216c3f5834b005a01341ea931907654b5659e800125e249549a5816f009a09d404b878110b61fac05780a926a2062c98c92d4a6a32cf400092f124aa4d2c0b7804d04ea025c3be886b0fc21ccc0b693511a1a00dc1ea837f09ba04029a8c27526962cf400092f124aa01349ab819519f636449a88cbaa6af09d49a58b3d00024bc492a804d023233446508cbf26a300dc938534ba66a120423f8db50316065468c811919bd4cfe02683b306a6163496a532b886e35328c0c59f23014c269a28d850312345a902c32d1ae931be1968ccc847f08fc6378d5b0312064c99f8d0698df08fc05880af18de492435d8d6898df0004978823f1a8609d459e8ceb05ea31bc92a816f016202bc0268725012e1dfc43687930f621fd49028d5f2352358421193231ad21a1c5a482250446109c39f85470a9600240dd81b90d3a04d497ec31122e1108e13a82f50016003409d84230449481659e800125e2495411f8d4304ea05bc02680970f02216c3f580b1014648146b383e126120ecc1a5835325f94c2605880af0c22184c9955205847e00049848d69240a341c3a18d65032a4cfe08c8cc8a41710dc01681f4a40b062c8fec7431ac908fe05880af0d764d2c59e800125e249540b7804d000e4c2c8fe93451a1633bc6388d891a8e36140c387d7199e025c06e877f03fa21b434385490f261ec43fa813b026e10a421582f705e215a439e800d06b20d5c11f8220a3fb0004978800726164d2c39792050fae47f41a347d788fa1f5a8fec18b2696000400392f12616481459e925502de013404b8783109a1f643a1933f1aa20bd418f82c123fa082c6955205967a0004978925502de013468c92ff031636d490580970f0621343ec831f0416481296ac0b1014601346d191a9086e366c1a5835d25a91f5e3eb848326a14d560c593538e8635429a8c481031632ba9a7d1a91b4508fe11f917083fb05bc63380970f02216c3f58d7f03fa46a41608d7d269b140492d52d780024bc46a38b3d24aa02c4051804d006a06d4007822106961a1c96b534b8e5e066c00080b1015e1aec0038346a68f1d0c6a8933d832a4cee08c8cc6a65f0464667526ba4d6367c23c8da4a63f36140ca8ccea6371df404b530da44a35fa985d32904de351a000c0b1015e1aec00053059ace18b46af52a785ea2d0a633c47b08fe35fc357d1a91af9000635781930002016e02d827b04fa34d202dcd4104f23622000cc670d5e061c0c9930d015e028c392805b1a8234646c48db50002355c11a81bf040234b2000cb3d19fe01940b7804d2416025c3bf886d0f621e4c058809d01460bd40db821f046e483c09a8139001600042a48da5235210cc21b8d9f0872) (ReplayFast.packedGroup 6 0x334c6a58d7d0f67037417a813a847f02540018b3d00024bc492a816f016202bc026872525da065c0ca8421266a08fc3eb91a90f66482c3c9886d0efe367404b520b826e04e406e82f5199d08fe99a92ed032a065c04a800301621c94905823f260e46a46cecd9d25920bd45a486ab02323462983cd9f1a1e49ac23b814f251908fe9059335015e02c4000800325da065c2108195012a08fc59e92f124aa05bc04e804d012e1dfc43687930f621fd4907932123524c9406e813b05ea4c1a992cccf19ae108c21553219afa0bd4993520ba66a4bb40cb920aa5db000497892ed266a02bc058800308422a0413b823f263f0cb46a252eda66a000411f80032612025459e92f124aa05bc026809725da0cb40c98da6a5db1dfc43687f50f621e4c92a816f25da04e409b800b24ae0bd46be8d89235210ac6bf52ed82de0274051814d24ae483c9768d7d1a1646a40a78d7f19621a1c01f842908720222976c72505ea4c9c5a491a925af1d0c990520f9a32362490782f5046e04ec004821ea4af4d5c6a347878f0e025a04ac003167a0004978925502de02c4057804d012a061c0c4818b19a21084637930905ea025c3bf886d0f261ec43fa9335083646a490c923124ae037409a525798f249163a18da298f3157417a86870a92152c2118223044a109c63c873f06224d82918ccdd0a92335a90ccdb50a92482220dcd9f0e86366a04ac003000202c40579219032e065421080950fae46a49918d9d0232106a6ceccdf08fa335a3ebc195263d1086210827504ee35f49918d8888434bc46a38d4b264648c204ac095243206540cb8003167a0004978925502de02c4057804d012e1dfc43687930f6210848d493230f661f5c09a800901ba089492b8cde8faf48643d981970af20bd496b8d0a8f670004978933d1a0910866698d4b1afa03749764095a43206546ce9335012a106e3eb8d18812b00049788003265e08fc59e925501620274026814f012a11dc23e928d264902560a78095025a04bc3929209241e32f42388421083608dc12b8dab164a088c69692450f66216c3ac532fa55611f46ab4d9da432065c00092f11b3a4cbc99cd231268d4cbe90c81971b3a04bc0a68003047e2cf400092f124aa05bc04e80a3009a025c3bf886d0f261ec43fa920b264e46a49978d19268a34442118687084e088c21c8075046e0234652532f825e05340ca823f167a00049789255029e0464650927726e94c9e0a68d0f029e32d493b920d26823492905c00125e2482c6a34d9d829a000c11f8001016202bc35f93231a1e053c65a92771b39486690c932f264e3372997d2190a924c7c8d48d11264b046466b531f80064b56687811919a54866000800326124bc46378b3d24aa05bc026819319a20bd413a809725aa1dfc43687930f624cd409a8009044a48646cd8db523524c8290cc00324314c2605880af0d764c546cd9325269d4b560a6800125e2000c637819319a209d417a8b3d24aa05bc02680970efe21b43d8933525aa366c6da8d172352053c6d18cbb0d0e483411b8222a5ab334490cc5490e864822668cd7d1b0a46a42a48d7e98df4aac2a48d5080072cf400092f124aa05bc02693352696000c67f8ce9267209dc04b412b8d0e35fa001cc6f02561c945a59219000633440cb932f26893346637921926964cd459e800125e249540b7804d19a24cfc04b4d8d81ba331a668ccd118df4864001933500024bc40cd81892612351c6c48d8d199e14046bf86870a92304a095c12b2432000c9a59335167a0004978925502de013498f8c6f012e4d440cc92d5150131be90c8003047e2cf400092f124aa05bc3bf886d0f2604dc06e8c6f199d4c7e90c800326964cd459e800125e249540b7804d263e025c99f9351832e4d1e6a382771b114cfe00092f1167a0664540827726774cec682531f800633442bc8197268a4b5e08c931e99a3486411f8b3d03320cb4684811924324d2c00080b1015e02a40518cdd0a92335c21b935106ba334290cc00326964cd459e800125e249540b7804d0206064c98f8d471b1209dc04b877f10da1fd46c692191afd363659e800125e249549a5816f009a000c99a8d891a8e09dc04b80b1015e02a405181fd886e4d441ae8d7a8257000c99a8b3d00024bc492a804d025e04ac6c6819b030e06249848ccf1a8e3624280827718261a1c0fe52d584ee331c6a885010d5a304a6c6cd8d032608fc1968da79a1204646664d8d829a000c9a59335047e2cf400092f124aa05bc0268d471b12342c13b814f012e32c43bf9277241a21b469182370eaa1ec496b4003a6964cd411f8b3d00024bc492a816f0152013418a9231012e1dfc43687930f624ce4001818703162bdc6c68da7026a4d5c00480dd043e08dc9a39247198609046504da780024bc459e92ff05ea4d5257bd2551b4e04ec06e8af69b4f4bfc17a93529b1b2cf400092f124aa4d2c0b7804d266a48c404b9339025e000499a8b3d25e249549a5816f009a48c404b93390006069405480af00024cd459e92f124aa4d2c0b7923126da4b5499f83cd07be0f6c6d38d8d09e214f299fcb3d00024bc492a934b02de013499a9231012e1e0c42687d90f02216c3f580af01524d9c30883b70b124cfa9abd3531aad4d1e36d86cf240f481c15e82daa6734d2c99a8001167a02c405780a90146)))) (q (q (ReplayFast.packedGroup 6 0x4c248d48433244a112c21b834b195a1ad43088b3d1abb013423f875b1a6d32b606180b9195934de02687eb07660f5469b82051ab94c666a1930d840a34ba984c28f050a086a976c23b22e13436048828f050a09a405980a50a92086c8d48433086e10e41a58d0ca5131ffc2534d0d9a1a486669e8d9d840a358a686c7e7167b34e411fc2051abd086e6b082051a75024695d86bb043608fc048854902fa019400087330e5e1c942378495092236546bf8d0d1b420cac91880c505820374280857f24b62ce413585cb06663582048c5490d761c9405384910122353211fd2bb047d1d4e392806f046a007c6ce423fa41608fc13a92190a9205f410d8065009a48c46d080dd018a11d404b877d0efe1e04435886d10b61ffc3c987b10fd604d435d8da108ea031405380ad014212546ca83db18ce2cf410f423f8a9208fc3a980710922008421b5219a57648626cec7310e4a01bc1188235016a06fc6ce521980aa086c3a9827524161aec03285491b4203140be804d08ea025c3c0885b0fd61dfc43687b10f261df443587ff00aa000405380a1092a36541ed8c67043e2cf409a80db0221319e02681b1001a06dc1d993191a752cf60a687330e6208dc59e8087011a010c2314b3d9b4211d465b80750afe12923a9c549047e363459e92aa847f1c946a6806f012347c4048421b843608fc66e92191b0a046468b832f1ae908fe097813100ca013411f875309364a24134828505220a2c6508d4718ce356c05c8033047a4a369378076a49f008405a4753847e01943998731249e01c42488433086e10e41a5835d08da01cc9448269052232843a98cd0a513482c927c23f0a92086c9188d7f023234441978d6e847f152439282f5047e007c00d8021015602b411a932a8437086c90c8d85052249061678d74a4331c9417a8d5100de47c41458dad846a493c69f421b80aa08fc10d8cd10522486210dc055047e1524099812f02620194026847f1b5a490424d848b257a32846bf80b9006601c4219843708720d2c03c87750ee6216c43687590efe003c10d8096a483152402a823f0e661cc46868071092210cc21b843906960d742368073243209a414887e7194148662a48d0d2417124435d4d0d9afe0a446864dad9b5a122c68092b11a8d36b602a80010e661cc46d68071092210cc6c684371a8e0d7414882cf08da02d4903c0cf248136b66a68d7f051234361678d6e847f152439282f5047e31bc03791f1051608d40df8d8d1a19367606882669b1b1c946c1c06f051608d40168491086d34360018d3a847f0bd42a4812f02620194000804d08fe343411f849b01aa122c6808d4d0fae01c421980b9006602d421c807904d249ba11fc54900021ccc398812b00e212442198437087200b41a5835d08da08fc06687e7016a0a2c6a74d0d88fe1524032804d167a126c2458d011a9a34143eb807108660304019843924e209a435d4d018916328e14586ba967b152400087330e621c940958071092210cc21b8439005a0d2c1ae846d00e608fc3f387d7051608d23f3c0650ea703141ed8752847f1c94134826f016a08d40678d4282571c946a6806f23e20a2c048c2351a7606fc001c2011a4d000605780b1167a000c05c80c50002328c67b92250d764d6a000c003018a02e405880af0e4a08fc0c4818b01224a343f386bb000204ac6c28da31b6a0bd4670412b80021f9c00180b9018a02c4048928d047e06243928d01169234343a1812a9a1b1f9c3928d01015e02c400180c50d7608fc0c38cdf1b562cdc27c85831b5e16fc5a14d01800202bc0588003018a024435d87e701724a3411f8189030e0bd46678d891afe1a1c68092891b05340611f81890162000c062809100020bd46c08d011af9000605780b100021aec11f818b03124bc492b47e7800602e406280b101224a3411f818b031202bc66886bb24324914048823f0316000c05c80c5030e1f9c2a48d9b1a1a04746d64d0d800603140c58da90162340604e83ff0b7e130a048c23f031606240c38003018a02e400092f10e4a4cd404892571a1a0bd45a48b371b1a1a1c68080949b1b36d42808cde9a1b36146678d891b0232c428092250256304a048d335047e062c0c48003018a02e40618ca11a0202542a480911ac93406660874319a732ec9128da8998332f49128daa812b49146d2409180024bc400180b9018a08fc0c587d70312328417a81870fce037499a8091167a49541a985491b6a32ec34380951a56068493b4ca19b0a3604658854926191f9e9188ca1244a33623ebcd511956353c2a492251a991d862808b36847f000c06180c11a0e08fc1968d08847f000c06080b9194a031468992251a2200049788d05266a346434387251a1608fc17a834f1692343420e8459164908fe00180c1017232940628d13244a344400092f11a0a4cd468c86870186341c0488b3d24aa02a436d86cf1a161f9c17a8d17032a330406e8095240e340204ac04d006a06d43b082248007000459e80b1015e000c04a8cf323524c8c9ad409580062cf400092f124aa05bc05880af009a025411f81870312062c2109309012e1dfc43687930f621fd43eb932319a604dc9058d8c99a71f5c8d492570f664c9406e813b061e0bd417b8c711b0a35fc343842b085200341ab83590ad21cf49af82208f67337c3d98d888faf) (q (ReplayFast.packedGroup 6 0x34046d047d784de09e469842cf892e4bda048c091059e1f5c63781151b0a31e663c8cac822b334c032817b05ea0452669c0b9018a334a08acdb504ee35748d48d9b0902013404b878110b61e9c08a92051aca34ac6c8c7250d522d6a695c04d012e1e0442d87eb0efe21b43d883b30422082c006834d1b6234ac10f8d91037a180c024823703d148168d48d5d1b6a366c2408277009a025c3be886b0f02216c3f587a7022a015c3bf886d0f621ffc00082810fce36a490293210c2207dc0d886a904494816038834b1a2f10d4485c439094d04566da82771b36000402686d70d9e1c9469f864f036e18740f7890b05820b0c08a8cdc98df0b3c3eb8d5100e247c469f8d1718dd35768d48d9b07aa0f6c6c885911b51345e038827f1a191f5e04882cf1b6a368c3eb80c1018602e468b8d6519760ccc6c28ca11aa21a1c17a872516b535263278cd18c3a2d5a650c27f25f11f5e04882cf1b461f5c6c28ca1195b34fc902800699430b3c63cd20518dd1f5e04882cf1b6a11f4032804d02f609f404b877f10da1e4c3d887f50fae4bc46a8868705ea31e4112800902691f5e04882cf1b6a11f4032817b009a09f404b877f10da1ec469f87d71aa21a1c17a81b704491f5e1678d3f012236d423e806502f6013413e80970fae31be1028d648faf01bc3bf886d0eaa1df44358771059e0194026872504fe4be41188235197608dc0d88033083b4c7403b841d025b04b400742cf8122000491882cf18de32b43eb80c101720314650828d1a92001a3ebc2cf012248c46378cad0eb609dc038931502fa019402680970efa1e04435885b0ee21ffc3f59239000e356c66887d71b0235746504d2d847a34b291cc091262a01940be82cf246231bc656875b04ee013404b878110b61fac3be886b0ffe000414087e7247235c66c0832d1ae132b60be8065195a0a049a08cad050249b2656d24f04ea32b4936c743262a09d402680970f02216c3f5877d10d61ffc3b891a91b3e35a43eb8071198236ac6aec23d090a34b6659931c995b1d0c00087e7262a013404b878110b61fac3be886b0ffe46a46cf87d71b5531be918809118de34b46ae80c301720314650828319593576048923118de34b43ad8071016610dc1ae834b04d246a498a817d00ca013404b878110b61fac9368283167a357430e8d36a4db02443ad804d19a234d49428d7a9a5b01c4059843706ba0d2c13491a9262a05f4032804d1a5a025c927c0b9018a1d0c6604d2d8e861e0442d87eb262a01346cf8d9307aa16241d84c6fa46200046378d2d0182030c05c80c5194232b46a4c7e70666344a696c2cf012231bc3ad8277246246a498a817d00ca013404b877d0f0221ac42d87ff1a9234b459e4d37a52a34ca696c7a70fd601c4000857f0fae34b42c88485086610dc010834b016a34dc25b86a918a13526048931500ca05f41678c6f0eb609dc02680970f02216c3d387eb0efa21ac3ff9231235200043f38d49247346a43eb8d899afa0cb46b64d499a5a365a3f3c0710fcd34b613b8001009a1c9469e8d81036e187419582c103dd31be0489231059e05f4032874318de02e40628cc098df09d498a804d012e1df43c0886b10b61ffc3f5933d2352367c038931500021f5c6d587e7890a035c92784368faf01341ed80710b1215fc1d884a5069610e421a42cf8122000439287d7059e4bc46a3828d0656001c16a833326750b3e3eb82cf0fce0a2413f884f9a6a08146ad47e7859e02443eb875b24624cbc3f3805b04e209ec698832d1a651f9e0388725046a00b421a8439086e12140df8231046e1b3c8d486d70c9e4c540be8065009a025c3be886b0ee21ffc98e9239010a15fc93684a91a7a18746cb475b95023622167c7d7246246a4048931502fa01940268d571a5e351c13d87e7265e1d6c16747e78fae351c1419318859f1e24000872506560b046ac8cc7059e35123ebd23100e2024498a817d00ca01343988d2d016609a42198437087200b400c834b06ba4c4c978828118de35246a187e7006e0f5406187d7012e01cc3be826310d61dc43f0807b0702213c2f581e8a62734b4989827f267d4d0606180c5195b32b49128d62a67f02443a1933da4863502989c091262534b69188091265e34b49789312a65f01c40008725016e030c05c80c50fae08d400f80b5090a358c97c8cb89a5b024418a805b24624c540be8065009a025c3be886b0ee21d0c696531d806601ea91ccca90402329a696c07100ca00043928d57046208d411b802d037e10d46968439247200d403d8cbca4631524918931d1afe0a34141821aa63b15240489240a46302442a480010e4a49046bf832b265634ec00382d506664c74918532b840a35bc1968d60a4831d0c6d2409181224904995920aa483024499592bb01224904995c285051e4c9e6b29325840a34fa920d2410d754c26238804d06a64c22990c04d26130f6c1d952418122368c6d480a7092a366c9908d851a1a3544984924124b14c26392800106560f6c0488da306a611c402693091b4611c40628065009a1fac42d8781012e09ac1398d651a7e0ccc16a8d17023248c2990c091092a366c1ed8353014e11c40628065009a05ec6868d5104ea025c3c0885b0fd64c261d98dad8c221ada686c72523e236b2048cd0d01220a3c1428269016602942a4817d00ca) (ReplayFast.packedGroup 6 0x1fac09683b09a0f124405984730efe1e04436885b0f261fac0968dad2641086e05681b981c60442096c17b01220194005835302760bd40954091800202440dc812d016e030406180b9018a3524683932305060ccc0358d13065a122410d4d6fa5621d6a096c091000204b42cb4d499b0245f46854d278d760a444274d0f82521c940b8929f1a16330616a832a995745f41998d80994b01c421b421ba45e02d2096c1b90122124c24b812d1afa086c6af80071637081469c421b837202442498d89025b06e40488497091204b46c0821b1ac6001c30dc2051a79086e0dc8091091235c4096c1b90122125c3ad848f08de15e4032804d0e4a0f6c09682771636086c0038d7f18e2151c3438b5b02620bc404b877d0f0221ac42d87ff0fd6129c984843f0c3649f210dc091092e2c6c0dc875b025a09dc247846f00ca0134392821b0d0e2c9404b813116b52c6e0dc8091091e2c6c65281b90122125c3ad812d0e4a363a652c46f00ca06e404884970eb604b413b804d0262025c592c77d10d61ffc6934b1b9afe0cb46b7412d8122125c0dc812d16364bc40038d469637024424b812d03721d6c247849308de1b5c367864f263210740988d910e4a2d6220ec41d0ee709c413d8d30825b06e409692f1195504b60dc8091092e1d6c2478493091211bc032804d0dae1b3c3278773164a2c6c0968ca11a8e34bc199827b24624a84934412d837232c4096833302e2329258dc7330e6201cc220846916352c9639292f896371c9459286a916451dce0dc809108de0194098812f16361dcc0968ca119574c7c6a3412d8372024424b875b091e11bc655812d19512c6e0dc8091092e1d6c247846f1a9a34ec096c27b02591dce019844100f21dcc43688011b6106e60488001037203040628b1b198245f48f98d0e95730b0c3438ab8998315e493c4c698912124c6cb4b1b812206e406080b9018a4c8c03580c31a0e4c1417a80b700021b5c3678725075648642c9932f25ee3524660864f244a10cc6898d3d08a616cc30e8c69081e2c6a997c057050202d290cc091091e4862991ccb922fa32926a4c3ab0dae1b3c39292f70c9e35248be8d111a32340c3438cd09a9336846d586871a91341e683917d1ac54c1694a917d1a0a32846525295997232846a752198372031405c80c301221c9424492851b42358c65c8ca11a9e45ce17a8d8f8d0e2d6a6a4c3ab0dae1b3c3928d491a7931d623b8d2b241131ae038848f086e0d74000859308660bd439292f7243216bc2598b1f18d30f7c1ea8d8e837302440009237037108fe1f384a4847701c421b835d004210cc39882810fce02d4067918a8373024400081b908de165a111c28f264506e611f827502f602440328001009a025c3bf886d0f261ec43fa8223047606e48f98d948477088c11d4c6785021aea11dc091000208ec2cb4c658d6a081410493048477124c24b8d9e844702440008597047e09d4032817b009a025c3bf886d0f261ec43fa9295037231d463580570f02216c3f5877d10d61ffc17a80910af202cc2448da107b6319c112821f046e06ec6b08d9104760ecc253835522e506ee05080b3053d06e617a827502f60194392854b0a8e108c3438427044a243c11184390d3a00240da81bb037208dc39f8135029a0c4403a917118ca31a4020808e98d74a5435383ab047e09d4032817b009a025c3bf886d0fea1ec43c982f50dae1b3c392864f18d64be69418b5898d71a9c36783ab0dae193c17a827502f60194392854b0a8e108c3438427044a2d5c111869d001206dc0dd81b90c3604d463592fca52b024497c92951b4a4c4e24b8d2aa52b02440008ca725294be698992f904354cb64408744a62702449898281252a4ae46d2529580ae08fc13a806502f6013404b878110b61fac3bf886d0f621df443587ff05ea02440008725252a4c246d886110872107c2209363121e088c2cb82370142125c0458cbca627024497c82cf1b494be611f827500ca05ec02680970efe21b43d8877d10d61ffc17a8091252a00046d8841f044a165c0db84971a814a560008597250b122424b8daa9b630f6c99984a4847f02446d8823ea473106418a872f255612042398d571a9e482c8be8285068d36c60009236847f02440008cd3047e47cc935423f9b6209f40bd809100ca000402680970efa21ac3ff823f25e248e4927d24f24db00042cb524fa5e212246a78d2787b616342cc84aa847f36c413e817b0122490c0968d27012208fc6cec00123e634e211fc00123e608fa693c27d02f6107610d8065000210746988755194f02cc2cb475580de1c9411a81bf2565107602680970f02216c3f580010c3a4c242cb84891b3904b60378065009a025c04880010e4a09fc9778ca1046208d411b81b1025a47cc6ca877f10da1d543be886b0ee201940268d25196a00d420e412d80ca013404b877f10da1d543be886b0ee2329c01a82011a7632a41a9812c994f1dfc43687550efa21ac3b88065009a349c6538353006604b60968076a48709f4032817b009a025c3c0885b0fd600046a68d2f246248e68f98d4aa463000430e93091a9e481624485969b6302446698d5700de47c46a092431abb355c03791f11a8208049964cd3892e334c695c28f0d75334e24b82cf19464c62656cc6f1b2a352c2388d011b2d31be23c84731a9a))) (q (ReplayFast.packedGroup 6 0x482406b82f5036e108c21289070272087c21c8075029a08dc0468cbc82a7016c00180910dae1b3c327841b02a6186630e8c4082a71dfc43687b10f2605ec04880650e4a36d463d8dab1aba035c17a81b7169204e409d821f168e1d0490780e101be08dc18886970c3245c40a9924719790016001800500b632a420d84871b521d0c6d54ca98dae1b3c1d5864f1a0e05ec032804d012e1e0442d87a70166029c0488725195218745a382f5062e1d0c6a8925f03dd32a60bd8065009a025c3bf886d0fea1ec43c980910e4a36d463d8dab1aba121492082f5036e108c5a481390276087c0dcc4250d021a243a0856901c2037c97e4005816605ec001806500020134248848b092a36846d48d3d1b2e09e404b878110b61fac6d6925104363362001c1b9000634d400280010b2e02440328493092e123c6be875b1afe18741a993091a422bde3f487b390da1fd2001c003037311bc239847708e24bdc9044003800a00040018596825701bc13f80b4812b01c4219400382f600140488065009a124c24b848f00b6025c3be877f10d621b43ff87f5000634e469d8d4106a632a46d8400380ca05ec02680970efe21b43fa87b10f261b3c24b86d70926193c24780ad0122000c6ca81b902561092001c06502f6013404b877f10da1e4c04880010e4a000c17a813b168e036c06e861d0222337a001c06502f6013404b878110b61fac6ae92430c3a4bbc9848002800b126c0488065009a0254002890b0f66361469a8d7d02fa46a46bf92f700b61d6c04b877f10da1e4c3fa8af71a41242e23a8471195d1ece002809525ee016c20d8d07235201940bd804d012e1dfc43687f50122242c6868cbb1a3205ec03280910efe21b43c982f50276036c02c800102221eca686c3cd00b201940bd804d012e1e0442d87a70efe21b43c980910696002c00683c51a1a04ea485d1a90efe21b43fa809100ca242c6918d1919860ce46bc4d23a35232ee3bf886d0fea02440328cbb1ab9242e3bf886d0f261df443587ff02f6242a1d7c0d3035d001604a809100ca013405380b308de0ebc6c28c711afa05f48d484951afe016c3ad80970efa1dfc435886d0ee21e4c3d887f51a420014005800d06ae0d6409d8137061e348c6a382f70d0e0884214873d0d3a10f48b84d238e4a32841188cb1046e110403d4d21885610946a38441194232c257bd1a91afe024403287330e620d2c005834f026e35ec1048201029a361c69183fd0c06012493b846907450ebe237809501220194026817b075e016c04b877f10da1fd420d91a91a062bdc65d8d198856491265dc7431b4635442128ca1088232ea57bc095009a02441d7846f00ca05ec02d809708361dfc43687931a0e2bdc1e6878110b61e9c056834b0016003409d83c71a1b184418b81ee9a071dfc43687b10f2605ec03292091aba108c6814d079a7e32d63a18d4095ef46a43bf886d0fea2bdc65a8d038efe21b43fa879302f611bc05080a7012201949048d5d084a0bd421c843b088204e46c98cbd029a010c0444cb588de02cc053809100ca1d0c6868da30856354257bc77f10da1e4c3be886b0ffe05ec237890b81220194005813b026e080417a8d2106724c3c0ce84aa875f05ec23780b3014e01943928491092a365469c8279012e1df43bf886b10da1dc43c987b10fea06e421280050846352c6508231196a08dc03d41b984f202840538065087210ec2208d8b196a32840218d4b2686022a095c17b00ca108c6a5820125de349204ac065009a11cc1ed812b25ee016c04a8d8502fa025c3be878110d6216c3ff87eb0956160c0dc409582564bdc02d83db08e602440328129000201340bd80970efe1e04436885b0f261fac0dc83af01a602540388437004200ac05a827f02222bda04ac78110b61fac3bf886d0fea0eac239809100ca0254990890b250618742128ca9885611046978ca11951242e3c0885b0fd611cc048809526421dfc43687f507b601943928db51b4a35046ae84f7084a185c17a8daf087636dc58c84091b2502561a98094875f013423983db07564bdc3c0885b0fd606e43bf886d0f261df443587ff02f61b3c36b864f19860ebc038890b08650ebe24d872f0e66172c1ed8473075e4c8430e8d3f262e340a661c49b0e5e1ccc2e580910e4a36d468c8d5d0b3e4a9a1d7c09100ca002c1a983af026e34440ce8c3283730eac1d883b706960d4c65292831b4904ae1ed847300ca01340958d851a6a05f40dc875b00b6187404b877d0f0221ac42d87ff0fd612ac2c183b6837302cc239809100ca01342488d7f06a606e43f7cdad261106e63f487eb10da216c3fa8781084a025c2208273196232846a3412b88e60eac24d8065009a05ec095805b0932025c3f78cc3015a00040dc4cc380ca05ec02680970efe21b43c980b3014e02440948af71a1a4bbc2808cc3040233123f7c78110b61fac3bf886d0f261df443587ff02f6028405383db08e602440328001009a0ec41db834b001610d409d813708720bd40a684a51aba16640ce861d035e340a095c17b016602b4053847300ca000402687250256341c04b827504f234fc6978501046a33140148110825712440bd80b3014e0f6c2398065009a1c946b8809704ea09e40958d2f06a6328411883b1195208dc3f7844125b24c726b8c04d0efe1e04436885b0f26) (q (ReplayFast.packedGroup 6 0xc640a8833306560b5463c86bb15024cec63480d70fce02d4035896902da1a1c44e8d11029e32da63ccc69090e4b52634cd13023233620a8c31903fa000c14092f100ae024400086ad0d7631e46618c6902a131e66c0875b01ae1f9c66780b498d31c9463d415182a2355a356cc6906b21ab463c8743084131e66c084871af91ab61ac8dab090e367a1acc48b092a365a18cc00305020244000872506320cac160835925ee2a0465e86ad0b2e31e21acc31900060004140872506560b54160833303fa4bc40488065009a0d645408cbd0d5a31e4244848f1a9e368413b8ca898ef31dc04b4cbd8632000c00082810e4a0cac16a81fd25e20244032804d19b2331c3f3827719ae32a604b873d18ef1ecc3bf46ad80ca03742808c130d5a496a1acc0650e661cbc24b848b0fb2172c6a78cd906b203742808c13043a496a18cc1fd00060a04978809100ca000402683190d764ce404b877f10da1fd463b8cdf00060a040fe83190d76015c04880010e4a341463dc2f5120e1d0c05a80d71b550c660fe800325e2019402683190fb24ce404b8c7b1b0212246c24c7b8efe21b43fa81fd0fb2000c978809100ca342408a8489091e4a1439e8da08fb3125c2458da8863307f4001828125e202440328001009a0c6499c80970efe21b43fa87d918ef351c6c0875b0fce1cf46bf47d980ca013404b877f10da1fd43d8879303fa000c140805701221c9468282f516924db409d81390e861d046c9800b0012038406f8c7b1b56164410f924106221a5c3448ca908490c6603287250922122c6d08d8118ee353c1a9827505ea025c5a4877f0d021a243a0886d0f261ec43fa813b197a04e20fec0030502000418c81fd02f6343c19983578b2e32ea0fec1fd0006000414087250fb107f618c8003000207f41ab8d2b198636148f98d7c999f18646bf4cc3a5e202440008c678b2e10863928d9b1aa236d48d482f519c2368a1abc065009a0c64001828103fa108404b877f10da1fd497880910e4a333c6618c711a8e1d6c6be91a906ae35fa0fec31900064bc40488065000201340fe8c672672025c3bf886d0fea337c6a3875b1b0a1cf42c9823b1afd337e3bf886d0fea000c97880010b2e045604880651b6a354408a873d1b4507f618c800305024bc402b809100ca01346679339012e1dfc43687f51986351c3ad873d1afe01c40fe4cc38632000c14092f100ae024409480010e4a330c06980b5120e1d0c97f4cc38af21d0c6614ccf8632319e63380028633000c14080010e4a0c643ecc33306560cb416a8da68f0712546b6473d86a610aa086c3b100160d4c0868cd686b31c945a18583166d0c663c1831902f632ec2498d7c86331e0c00192f106324ce40488065009a1c9404b877f10da1fd43ec8c711a8e35f43ad91a9092635fc6c283578d0e34845a4842906ae0d6417b82f10e7a10f421f91708fb3000c97883192672019402680970f0602443928d030e861f6458cc2f516951f666a884931a951e0e00180010f0605ec0bc8cdf199d1e0e00192f106324ce40488065009a025c58c877f10da1fd43c18d850eb6123c6bf83531a411e0e00192f106324ce4032804d012e1e0c42687d90f02216c3f5877f10da1e4c58c828100ae024468482f50276002c9b493209a134bc46a8877d10d61ffc9274b1987b60c64001809100ca000402680970f02216c3f58b190eb6342466fccdf1ad53426667850118261aa41db4b1980ca013404b877f10da1e4c24d83ab0af212641ed80a700060a0402b80910e4a341417a936d163204e409d87431b26053406d835d086a011c1c881009a0b1d0c6ae4cdf80ae0b445768029022d0c6600192f1012201940268725092e124424a8cbb063235f46398d4b1b36365417a82751692025c34086890e821dfc43687930f621fd409c813b084632f621285690012038406f92fd043d32ee0bd817d1b090c66032804d1976025c18c8cbd04ea35aa65ec00325e20c646a24cbb892232ea18cc491092e000c9788065009a0c6465d80970672342c13a8d048633126c00192f10122019402687330e5e066c2e58cbb012e0c642cf8d8504ea354218cc725168630d410e83191a8d32ee00182810d5f36b4096c78110b61fac3bf886d0f264c24990812d1afd106e372915c82a730d43548c328007000c002c32d066648ec684400381220014001846f25ee4b240a986ae8007000c0028d810002106c9028d848837000c0028d8101ae31c469a809100ca0004026872502fa106c97b805b0eb6025c3bf886d0f261ec43fa81531afa01648d48d7f0c3202d413f8d47036e1a1c2158b49044210a4005835706b20bdc178873d0d3a04dc654c56922e11866037934912d1054e3ad8d350dae1b3c1d581528837000c0028d811a6a024436b86cf090e122c6be864f0c321d6a002c001000a11bc2cb841a886711bc0008593012204a4399926b1b2e01c421992250b2245f42d784b302da362c9838d9907d2275220dcca9262a36d4240847d269e106a654c46f25ed0016002800324da024436b86cf0912124c24b928518d234f40a9c64f0c31001600292f71a0e05ec032804d0006001497b805b012e02443928153075646a46548cbb05ea4b5c5a44cbb80b200043a18da91aa2035c0954ca982f6019402680970efe21b43fa87b10f2602443928dab1aba) (ReplayFast.packedGroup 6 0x54497880910002355c6a381150d5a0d5a08ac11502a208ec00092f10b2e495a08ac15125e2037c6a78d470476355c1788065009a0434001930b012e1dfc43687f509121d0c08a423b81be0bc4032804d021a000c0a892f12616025c3bf886d0f621e4c147823b0632360424586bf0c5e08446c34319851e037c04880650e4a0bd4483813b027200240a6821f046e08f411c92bb197234a469580450142021a11dc28f25e2353c24586bf0c5e08446a94151821a08ec18c815105ee35046ce84208633054408683ab06aa0c6436786d70c9e000c048872516922d1c354933c86ab043411d8151021a0bdc6a08d2f06aa49b4210435581661d5217bc2050219054606f815105e305ec0b88d49197505461aa810d02a234049864151821a037c30d410d81be000c04880011ac604340a88d69000e34c41788d5f2452121c17b8d430d0e08246b3840100be2e0a17bc2890ea50bc60038d311ad21b5c36787310e4a0eac30e864f187e2d1c10082f1042e1a1c10c8d611522489413142f19a860a2468f4151821a0c5406f80031ac61a9c2458d6e821b000c08680df1ac61074244926c821b000c6ad817b01be358c68081511a85037e001800101be11bc2398471121631d491491f308e62c6a070c2f505862ad206fc00301be0384003810d025b081469b410d821a000c06f80e1000e484459e812d1a6108768f98d64825b04b46a18289251504b68d48d6101220bc2070c0df021a0244000812d01c24bc417b821d06af1d0c633421d81be03849788091021a0bdc094821c81c3038411d80e1021a0d5c3a182051b3a34fa1abc0df245a0382096c0df021a024409692f106ae0bde3ad8d7d1a8e46a417b4357a5e2037c0868091025210f42498356887b1c9458c8d4a825b038411d8091021a037c0968493040a341a210c7431a7d0d5e2108743043b4bfc10e412d8dae1b3c1ab8d9e81c3000c06f810d1ab6357c6b480e124da47f2070c003092647f206fc10d00021c9406f82910656038469582cd0f05038600180e10d0a4ac2070cd5f092a4ac206fc10d00060244032804d0e4a04b435792f11a564c2c24b8491092a32ec6398d951b3635f46a5809705ea1dfc5a4886d0d021a243a087930f621fd4211813b084a002407080df087a4bb410f46af821a04b434280030d5e319469a46af8f12043409686850d760a2c9864685892a2c6a096c0031abe12541118c651a61043600180910dae1b3c1d5812d021a001c90883578c9e1aba086c10d00020d5c096868525e24ce4048810d07b6019402680970efa1dfc435886d0ffe1fd43b9875b1a8e1cf44b784a7196635fa3b9c12d0d0a4bc499c8065009a025c3be886b0ffe04341ed80010ee61e2617a821c8ee7355c25587430b32164c6a84685800604b4086809107561b3c36b864f0002165c20e86af245910766ad91fd1ad104b608692b100060434695812d02f6349a096c12d06ab054410e831985ea08ee1028d3482a3019402680032652025c3bf886d0f26085c04880010e4a4bcc482813b01b603740888cc8825b000c0a8812d0fae09b469a412d82a20434032804d012e4c346c6828b266204b20a8c0031ab6350c6c6828b04750436001809106324bc4086800702a205ec65d875b1a8e123c17bcd7f05e31a1c62141518122000c18c92f1021a001c99c83db00ca013404b877d0f0221ac42d87ff0fd6054410e82f505ee0bc43ad8c71188612ac25386850cf61aa42b09321076e1bdc1aa9170843b02440fec725169505466a38d5718861d0c3548d512612123c6a6410d863202cc0008725092e043465d8cc124b10436248849706324bc405983db00060244000804d0e4a054419582c1059a0b540fe810d04d61074609821d166d04361ed8065009a025c3c0885b0fd61e240868d750fde4d7220ecd650a0233220fec3ab1aa2353466383531ab214043c592fb0761054624880b30006019402681fd09220c6497880b3000601940268d471a8609bc0a843198756024436b86cf0632193c20e817b0eb61abe62186a91881107600183190d5e02cc0328001009a1c9404b841d0f02216c3d387730656484416092a51a6d1dce00183190d5e107410b8065009a025c0488773109e08145928d3e909f0eac36786d70c9e1c9469892f31ad218745a3477380061dcc1028cb51a691dce6ad87431ad11abe02d87732421107600180b3014e1c9424d8319263208d401683ab00ca013404b877d10d61ffc357884f09321074916484f87b6345a18cc003092e0c640be93268633000c427821706324a1c1398d30863302cc18c84910fde4cac69d47ef80ca013404b878110b61fac3f7484f8e4a02cc053800300ca4c6411a81bf109e31a413692b298d302cc00186ae909f02cc248804d012e1e0442d87eb109e1adc3088205261234ea427c0b30d5f4a2c6984319892202cc001884f0477000c032804d0fae05420fed32902a31abc04b400381220004001805725e20a040a8846f03fa0c6435d931518d21d6c23e823b01ae02d4355896898d34c54048800108421f9e8f98432863307f42378281075611e423f823b0fce4bdc935423b9b52368411d859283fb11bc239847708e2242c9048593044608ec6ca415180060a0400081fd02a205ec6878333195632ea0a8c1fd00060a049788057012204a400087330e4a))))) (q (q (q (ReplayFast.packedGroup 6 0x322c02880cb08e20bd40db80970efe21b43d8821f046e08f463e924705ea0bbc24b8596801b043402e8001192a0bdc02d800d0e661b6c36781fd05c20b3c0c5812d25de32840b680650002321c63f8c9f1906321463e8051058611f401c814f017626ec938841f136904b60fe82f70db61b3c170812c85ef4cd400642ef8e5e1ccc2e580010e4a45ec64d8c971906167c5a142cf801a02c497b8160825b00040968c88844b000464f41fd801a02c497b819502c10036006810d80023202006c00d00bb0004647400d80ca0174392800d00de09fc11a801f046208dc65092ef02f607f410d8001021a325210dc0d7090e02d2086c001193e11f46438051021907f6392800d00de09fc11a801f25de3284118823700ba01940bd926b24c2000464a810d02c206e606b8489016905860008c9f02731d0c64d405d800232040068139092a000402e8c8e82a314045d6413984fe1aea02ec06500ba4b8c006806f04fe1c94118823719424bbc10b9261195a000464a810d8002321c64b8c8518fa09e401c8441017e0386937807a80bb038467782cf00b903861678cba801b000400680e126b204340a88c8f027236943a191f31b4504e636d86cf027105460008c8f0d9e038436b864f021a4d6436d800d05c21c9417a81511a76335c6d2928305862ada0a8c10d01c24d6436d86cf001a04e6170812d85ea00043928c8718fe2ae464f410d81c24d6436d86cf001a0b846a38d4d1a5e331c6ab82c3021a47cc9a9410d9aae31b436b86cf0e4a352c32781fd156e2bd458582f305de152c2a3873f0d0619e48b840e1800232040068005059e024636d86cf05c200043928c8718fe323c8bd80e0801b0014006935900021b5c3678725190e323c64a8c9f05ea1a1c5a4917b23e6193c6688c9280071fd43d887930a9200046438c8f18c606dc17a8423044a000c09d81b90271003610d92f68013000464180c9192d00160008c888007087c00481b7027634ec2a48d3e80030034957800d000a0004392828d06560b340018cec800b058417b8005001b000c0008725025a02440018001001a0c6402b92f1021a0d5c0a8923700b905468d480710832000c000872502a24824679814b005610dc247835482a301c4000872506b24b7c0018001009a33ac65f925519fe030c24080970f02216c3f58151194a0d2c1ae8cf107aa0ec4280859719f50d66000921302a23294015811086af124469543198122003403880010e4a0bdc0a5802b063210da0a8c48f02a1003600683570122058417b4357a5e205841ab400d82c20034695809105ef000c93f400d8122000439280a725be0032086d3292616350a006c003092e0174245810d092a11bc0598ceb19ea33dc679826f0019024600180010e4a024409641618e4a01b417b409182c200042cb809100024a6c0a8435780064d621aac743195d0586053809100021c9496f816086331c9405382f780024b7a11dc0970efa21ac94441fd9aae187469741618006485467f816125e207f20b0c00319fe4854672816103fb4adc24792d082c3000c671415180064b4a048c00300021c94048812d81be33ba048c28525c6043404886ba821b000c00080c1017203146898cb902c233da048c003092e017424a849108de029c048827525c60a140008725021a04b496f8cf6825b000c0008725001a4b7c67a410d8006000439292df19e50246971800300021c9404892f119d2037e03692de81234bdc0a882850006029c2488497092a043404880df00ba09e409641518172031494a412d80d211bc1428003009a025c3c0885b0fd6003467b87d91b5a484c9288cd88123000c000872519e602446a5410d800600043928ce5012234ba06fc00300021c9467a8d4d012349340a5405d82fe060c66e921319f500366d6800b809a01a49349308800701740014007a47e1fa2001c003001600340488a81000e0434102929281230034005846f25610036005800301221cbc392800d02a24c5409680df05ea2d24355823b1b69037e0058151262a037c964875b1b0a46a4240843282a3002c0a8828f255105460fe80030e5e054411dd17d068d054611d932502a108ee0058151040a4a4210ec23d148d07f6006800b01be00046c081fd1b2e46a46d0847b24f107f6005846f1a56037c23c847f1b4231ac6d44151801611bc69580031ab60034005800102a2357c914847b0439054600580df000611e423f8d6118d63592006c00b01be000c000800d262a04340a8848108fa1f9c65741519aae01bc8f8922c825b002c98a80df1b5636a4240847d086646a46d0410da49235a2006c00b001a351c08692ab08f6334c6a8410d88fe31bc91c8d50801b11bc651400b80060434005800d000e04b208ad1a90c9d0036005829101be0004392832b021a003413582f725760b040328d3d05aa34ac66c83590fb203740bc934c801b043406f800b257a353c03791f10c35002e08680df00060244032804d05e20544978930b012e1dfc43687930f621fd411d8115063207f46c0875b1afa46a46bf86190d0e10ac214800b001a10e409b8221029a08dc11e8cb101a2023218cc1150476037c1788065009a0434001815125e24c2c04b877f10da1fd43be886b0ee2024418c8d810eb61cf46bf8071244a12146968cb086331e2408a41fd85ea07f208ac23b01be) (ReplayFast.packedGroup 6 0xd9c1b286e290f7491c01f825b10f51fe603382750ff121ee22d8876843f087c86048798ff60e8243bc33f0e7521d61ff83c88fc71f8c40f854c90e70cec39d487189961532437c2a5057d21b623a87dc832b065408b486b850a0a7a20ec0550839218e01f808690b715c439d413585ea05ec09a4859864a02d20dcc283032e06e2427c197109d215608080e7057d214e1a683b090a31fec1d2484f85224652426c4930791212624983c29087111c03c4221818e053c11e82209083121c1e1425d84ba1cea22dc0d102d6116c044483b8f8a1e02418c02d074520be14886bc904f0d6c18c4823854e0c2a40cc34d0765205e2438318901f1ffc252480587261a7c8dc86068ffb180c1d247b783264a72110c0770f6e08823fdc36106be1b8a3fac17d0fb910de38c867485bf00fc0b3843685af0b5c36a82de81c3018c070400b88f2002a11fc0c5047d1fce23d925087bb19441ee47f18e4a46aa10dc05904351fbe23993208fd7018c98e47e7800245ea1f6c3ef07d904d6032813480f7018c03d422180ce088209bc065026d04ee032813a876b014c1da43b380a60eca03bc06300ed109e03484268763014c1d843b980a60ee21dbc053076d07be02881ee884b01a4212407980c601e2271c6e909c5139e37484e689cb1ba427244e18dd21382386c6e50e191c46372871089bf1ba426f45f58dce17d22f8c6e70be117ce37385f28fc7218c42c47df90c6205a3e0c8630f811e36431878c8f0721cc3c147b990e61ee23acc85b0eb11f76435931a8ea321ac3a847db90d61fca3e6c7df0f991e763ef879c8f231f7c3c847d9906220ba3ebc83110451f5641888188fa720c4407479b90621e6a3e8c85310911f3e42988408f7b214c3fe47b590a61fc23d8c85310751b3643f86cc8f4f21fc42147a38fba21423d0c7dd10091dce41387728f2b209c3d14793909a1e823c5c86d0fc51cb643d872c8f1321e4396478390e21cb23c0c86f0e591dfe43b872c8efb21d439646cd90aa1b32189c7cf06251dce3e983128ecb1f44189400f8eca003a3aec75d001d1d663ac800e8ea31d44007476180ae2bb23adc06f236d1d5606a9184811f01ac047408b80d6022a0fac05703e910c60388430886b01c421a41f980ae07e20fbc05703ed07ee02b81fa846b01bc11a422d80de08b2117c06f045d08c60378230846701bc11943078e4a0c1a1e2c0590789045e02a8116811301ac044408780d6021a046c06b0119044602a811086131c9418443058e4a0c12078c06d01e105160368144828701b40a1414980da05221e3c059078d0f2602c83c88ea711cc485474180024a6239fc36323351cf60008c9a8d5f000464c46ad8002325a344c00119251a160008c908d07000464346818002321233cc00118fd186e0008c7c8c33000464e454b8d3e1cea2a3c1872539044e02a8112887b01540718112886f03340358089010e10a40d744338e9e4592215c6a304c110a63a7916688471a8c23143cb8b821cea1abc18b0b6606ba18cc05907950bbe41387da84471cdc1a1421fa09a0b0c7aa41fd8fba1fea0a5c13900bb0cb4001400d80c602f4122803900ed000e0019217043e003402b8003242601b436d86cf0e4a01740c2814b00522bb419c82da80bb0174001921302521b6c367822305b607f2111c00302520b8c0fec757001a4bc40018001192a32240fe8687193d087601583a683fb0004641817500d20a04978805700da1c9411192e306ae0bbc30886bf03ee02c4014814a801b000c90b800c82730004646400d80ba000c90986db0d9e0b840064097809e0144662400d82521d5c909806d00021c946438c95190631fc13c81750586003464f8687191209fc11a802923ee064409c400d80d201440008725050a4b8c64b800908e2025c3c0885b0f4e00340f781b1036e08d4644400d850a36b2001c10d00ba10a417a8423001a000c978831900061cbc1a1821d002e07f218cc001192a0c6464f41fda5e207f4066806b0002322c02b87310e4a0a3c10e81bd190a098411c8087148e06848ca917a843b00041118c93051e015c39281f505a24ae463f917b0ec2326a0fec0011916325439987310e4a098c63e821d047a45f45268a4708d207f2214c00325e20012211c359001910860698281053d10760c380b486b3000419c8c8c86af0a0431786b6801b1cbc006834686ab06f40f44297813a05860508596801b0174006800302c2000464f800125e20a5a0b0c16100060a0495c42ef800232240048c971926327413a847100a60d4c1ec926482c30004647816100064bc497182ee8447125411142ef8002322417a82ee859f01bc8b74003821a000c02e410f85161afa001c003001b000464a4003801a000c167810f22fa05ec032822506aa0bdc03780010e4a321c02887bd046e08cc0df92a286ab089418cc001052f1c948b98c88843f1cbc1a3412d8002320a087c1610007003400182f70e4a0a2c0378235037e024600092a3190d000e99a8001192a003409682cf000a0bdc8be800d0fae05ec0328001190e02448bd8c9b00a206dc23d800310da1dfc3ea809700aa0bd40bd8065266e0b0408780db02761e5442687b5052e087a10ec0010e4a45ec10e8c7c85ef000464542cf8e5e00341a3412d801a04b20fec41f148504b63eb817b00ca00046438c971912)) (q (ReplayFast.packedGroup 6 0x232c3a7867f11820c3c2b386e5117a353c643467f9196159c18786f30dca15b4642878310be14ac8ea467d8dca01c4037852323aa217c3c18d7f10ae233433e867f21093606379893f119635fc291855f1959232640484e0918b22d44968d65119201b407e888d025e3c1408588c4926706bc0ce8f86925b35941748993125a244c49988d09aff132c4644d7d8e5a1f3495f4d4f8d2a2332499c9331b6d25be035806f0d4235f2499c0a5004a07d4035806f11ee24cc35092ce926701ac0378981057a09943308339065a01c4035806d0d221ce4351825902da24cc4c588ad0baa0c3c2b48dbb0f6217c41b7896f025e361c6a78d811afd36ee372877e9b6f01ac0378db5857a097a6d8c53509e924b64968912927f01ac036893e9b5f14444ba4dad8dca0c5c8ae4d879d663b2c1618ed292eb31e43be492d9aca0ba44c9892d12ea22b4097896e92eb36bc4ba8dad057a361a6d7c0a5046e0264035806f00da3b3415e8f8d048a0a7c7cb4dad80d601b412082391d9d36ae2ea85f29b530a7c1a34da7814a028c04c829f06560d1a6cdc0a5014601c4195800292eb08dc6b1492d80d601b4496893f8ade06ac0b6492d814a00940fa830d014e028c00d807100da24b4493857518d20af419c832f067a03f4001873b0d221a7c49f8c8f11d2366c4ba493f814a00940fa88dd127e366e0ea8d9a991f157c6474da58efa368e4308c929b431bcc387492d925a1a7418686e501fa367c64788e9190f14ac643877c991f1b9429187890efa1f4c6474d9f8dca237449e890d921a45da496c5650ac203f449e4927861a1b9446b892d22ee2184497877d0abe03f4493492f8d2e24ba6cdc06f1b35367620f868a9b37361c6cd82f51fe6386c102900a9b37400c78f82c31fd9366620f854c9b2f14946cac4cb09c1364e37f91d29b23132428984e09b1f159c37f810b0a26362e28291c509c13626011801302011a3e20f868e9b0f01ac037806d1d923e3411e8f8e9b0b1ce40b64d81858637441008f029aff0cb419c8f071f1204646fa4ce78c4a1b8a41dc06f00da0bf4673883a9afb078c1324c8b99161a3243ec87d0e8d073618681cc9af7262c34b88d09af32604349898a9ae31bcc6b847698ed2220a6bac259053d35c616391d510d31db44344d6f8d2e23c26b6c4c308d135ae2bf854e9ad301bc0368fa521120bd48614d678ed613826b2c0230146045a6b1c0a501320a7a64acc950ef9320e3728c829ac30a1c0e281f69abf0a046ab4d5d8086022a6adc6970d521e0c4408d46839b1a5c10c87810f8a0be20e5c1cb039a1b8a6acc81d105616926abc1bd03ed088601d82209aa716cc2ca4d5180d211ec3ee4d4f9f2a110c7c94d4d842241526a5c0bd018e36ea6a4c59d0b423a8a0a1c18f0606050a6a3c6f50e8d35160c480b488a315b4228873a9a87034c6a0c18b016934fe86883e721d534f624a83c89a7709fc14f4d39890e12fa69bc27f049a08b60df822c9a6b00ac6899151020134c632f8b949a5f19643298b909a5b45ac3864d2ba5c2153a007c1fd001d34a61028f369a4f00cc22080789a4b15242124d238fb21e22690c06f051202d268fc28d03e9346622e84c09a2f06d412092e49a271794688c7050dc5343e14e86a30102098a686c60d0d3e1a840474d0b8902184c1d94d09831a03ac08b4d078d1a0c5410b83049a0b096c681c0cf011533de1a281690e7533c619082ad060933be18b915319db456c3a44ceb85060caa671cceb069131ee395858319a6338c18a8c7a99d706e42e74ce38e5614348f04ce18336169266fc5d30be53376264850d09c1334e2648cd299b3174c9154cd78b064b2c2d287d9110d334e28692cb09c233464058882999f1d3439d4cc98ad631ca663c56b09e93316376870e82b747440ad4cc389ea330636e8606875332e4273439f873e00641d44cbf81a2022a65ec04308a60d741d04cbb8dbe183265cc7d30f1132de3a5873a98fb1a4c63e4cb5901220dc2f886c909bd32ce3a785c4996315e48f44caf87321832656cc9b09c132ae3a781ab068932a618a830699471e6c3c44ca1872a46ca64fc5e3005d32762bf855099371f4c64cc86723a9325e265881f192b202c2704c938dda4752648c3810f162002647c86109c21b148ea4c8d8bc617840174c8b8f4e1e02644c49b0b4531be29184e08353156463741a38352068c05a4c8790c2454a642c6910e75320e486870a99030a9c1824c7f837e08ba63ec06900ce31d263dc19b068931e643091d498eb17543474c738e9e1cea638c2a3062e0bfa637c4cb0aa531b61448303258d31ae03580cd016931a62ba91bf016a01ac0b64c6786b60fec1e14c6580860222631cc6502f2318a632cc651e0e06047d54c6582fe05ec0c18f0a98c705f40bd8f648fd34a043f4478598c6394413e8e6085df09bc3c282ef063d318e138826f1cfd30fe5d690b107d242a25d6c3d507be42b25a1c28509161ae259ec6a308d51736050809f0d75171e2e687370b8d2cde072818502be050a424c35b10912c9605f803b088e01ea58dc29f016612fa58cc5bd0e752bd60c9811095db065c2ca4437881610da55cc0d7053d242e485847508fe448a485d13d08e6449a31bc6370c7a1b8a483c0e3022121fe19c80d3248e059c01f825b04ae022442a857110ed0d9e071930086cb) (q (ReplayFast.packedGroup 6 0x25dc1e680ad01360f7c26190d8a1830f7c86f5089879a224c02c854509e236ec7cb50859eb204647e55041898643aa7cbd0d91f2b0f5486747fd804200443fe497792ee0fbc1e68893015a02a42a1859521093e3608c8fd29eab1bb43a249778a5e01644bb8e93079a3d52785c6a3010a11b24bbc89307ae0f641e7898f0e22217c40489771292157c273497792ee224c1eb849f12620f3c1ed83cd1eaa3c2c7434f559126150a785c3990ced25de44983d907ae0f3c1ed83cd1d563474745491f86a6109248ec9411ccd23b608581ed1e5d235602c8e6707b239c2466c69b1199224e8348f9511da1c64785891f12ee224c1ed83e700b213c486548939f2a247c29c88ed0e32235448c810b01fa2474054809b00aa06bc449819d1e213c1607e81ae92ef23b44ae88f302163e5438c80551bb5255e0858dda923f23b448f8f950a7a19ac8204105820e04143af494187b60f9c865491f9f1a3e5a476c74d1f2a3c2c24d80591f0a247c29c841106de0ba47ca850b0e3a1bac3808f8d1eaa3e5c476861721f123b6476894112ee255c2af84c902163c127c2c70305ce249a48fc91f1e1601641748f8d1cde0f6c86e491f8e9a016402b805511aa4224174871d0e023e3448f8f391eee185c7c250a98d421cea844c10b12313fe610082051ff20ce48084fe99f0204647f4508580b23aa41ed9132a103016402a83db1eea04647ef50778992137a7cac2e91f2941a638182e51d91410647981ed1309405e02c80571c663fde7fb820b2081402e02c805707ae0fbc7195009a01214342908918a01324742878952a00707fc1008e5a9ff301547d9cf271c4a04647d94ff380ae015471c8fbd9e6e04647de4fed9fda254c29789189fdb146428e891c9e170ba47854f9b80b201547548de909f63a52785cf0b1f293e664ab81ed11bd3e5605680a900aa3e547cc811d0b2a3d6a7ccc0ad015216548794f95815a02a42ca8e6e9f1f39b408d8dda9e173c2c7c6c0ad015216527b2c1191f993c2e78582e91f193c2e05480ad0b2a3e3c02a8f9505d23c2c7b288ed1076255a7cbc05705d2414a7cac0ad0156016402b86110d7a3e4e7c9907520d2184c83b4f939f2644dc30a91389f27185c30e914a9f1f1c6420590ec9f1b36ec8764f87a1ba187487d4f65815a02ac02c80570e021aec3264f5580b24372785c703124d37d66fa91bc9e0b14148e284de9e073fe41048e229da741bc100902e9da3016402a8f531cce04647e34ecf840a08048044ecb8d42078c65dccbb057d3b2602b8055054a0b72760c2011d493af62ef864a9cff01647338201202d394602c8e671c37081484e4df5902620a26ddc0ad0136130a6dbc6dd0dc2073a6d3c18d02211fde3f287f6878b12541e24d9f84a20a7a35fc0a1013e1afa6cdc1c903e904ee2a4813a9b130cbc1824d8786d61b8a06fc0df02d9068e0d18cd29b031f444104d7f80aa044401180b49af7217c41b85f09adf1c9439d4d698dde1c2a40bc413102e105a6b2c53923dd353e1bc8d238baa17c2669c56f0b95321e0c48d2095032a0414886b6990b157c6694c6982da00fc04548dd8bbe23724b2c5570afe15324a8c6a3010a098a4a3c389072e00ba10ec015043924f686b8e7307aa438249dce2f20920f5482549338d52188247bd03b209a1a1c82b421f922624b46b280a501460cac052802503ea029c038806f11ee087c18b908113161aec34390c8925f1c04493c74d0e39006e00d8912921b423477c823d214523a6409850491cb159c6c848dd8cd2181a0e6c55f0dd20732465c6090dbe0afa00dc01b1196264a466c1d50be9232e3a6892d014a028c04c832b053e0d0a460c8c11d8210ec75e48c18882110c7b548ad862e431241dc10b1eb519f62c1858912c9164e05380990985090e69185a4803723dc6b28d9b125a19f400d8593118222b441d824319922592121c6e5014a01ac037802500da157409782a3061a3e647688f0504861cb43e682fb058607d47c8483b8cfa006c6b2892d0b2622b4151830d0dca01ac03686910e6a232c2ae812f0e5a20ec7688f050f9a08f417d8f9b062a0b0c1a284211f21232e6b2892d00362304053802712ca232c46685350b7e254448d83c302163d4c6ed83db1ead23364668d690a3e2542466c0a501460caa465c7351b4d231614f8348839b0a8c0e648c18036164c6c4489da2b21d1a0e6c3170399164e07e859291231f4c26f4593927e24f447486f30b2519fe2b289748b271c3c4b2401b8cfa164c448801b061a1b9407e889d0aae45dc42f87830d2e22a200dc891115a006c2af85571275006e2cc830d00362304291867e9183367c34b89468cff066c18686e500e201ac33f87d90b4e126c8a9885f0f061a4434e892f116b15d4234401b8b320c3405380a50146006c0368c69124e1a746478d9e91230c343728d6f112203f446e855f0f121f4c2af8d9711c9164e496859311ca04bc0a685990146026403689328b2724b433e88b50dca158c18685930d3624322c9c563061a1b94486807100d61a4434e8697125e164c4a38571073211aa2c9c599014e028c03689670b2604bc2bf8fa6916b19f42918563061a1b9445a88f6917b1e0c42f8710916b454c42f8d7b0f0519fe18686e510ce1e248a98d6e8cfb24b46cd88b5118a23046c0888d0ace0c3c15186f30cfa) (ReplayFast.packedGroup 6 0xd42d883cd09da04e425e857907b623542e088c30b961c542a048c382723f54461873a8b6301642d890d88b83008400883a11fc21704461c7150a8916c602c8e7f1ccd13b61e684bd027213b439b8f8c89f30f5486844bd89f2007400885b1097916ae00e8011020112f627c87330e720f342d580ad013612f439b91228b5713e401a8059175a352472588c30b5645bc80548c39a92392c1e688c320120f7c1eb84f707a224e42798e849187015c46183db2059392e054809b02d206ba6a4c01d002216c62b7856b020113e62d8803500aa352427c83df1c963a541028f489d2b00d44a984f89c97015c02a89531e6d13e601a805900ae0154725906709f23cca725c5b11a92016402a8e4b040a3d1a725c0350b62016472584f92161392e1028d489b77081484f4d49806a016402a8d491d26254c6f34d49806a016402a8d491bc213e627c895c9a9313dc4ae45b1a04e0f34056809b00b201542d88bad1a92399c6ed8e6d07a239942618dcd0b863dda6a4cbad204e0f34056809b00b201542618d4921b604747a94d49975a0f3402a83d507be43446e685c321092eb602c8f9b175a0f7c1ed90ea975b436c1f790d88b6300d419d85b092a714044ae43f392a6442c1f9910e92a70fa41f591348c9b0f541f083df223916c62bc83390b9216c2228c3df08a116c61e68dbb0b6219347f688c380aa38347508de70b3e14044a9464d80aa0f6c1ef8fe502323df22d8c3cd1b7601642d58fed210244b22d5c57900b201547038e931a92378427c895288a30f6c1f09144806b0f3432685b11d3a1d3c01a83db07aa0f7c2d58451118643ac19c85ce91870f341ed83d507be16ac3a78001015a02ac04d9195097d16ae7ec911b0b564452228ce9d006a19342d8874f08a20f7c1ea8001079a02b4055809b00ae0154025801f0e76373488d8f6d20c22eb42da8f97018609b47eb84bf222205cc21c86a308ba11e41178efb2046424a228c3df07b6015c8368205216900d632685b11d3a1d3c02c8e4b201600d41f78fe721b100d680580591a3a00041e680550096008400890db1eea44b41f380c522163f6415e85cf205200d439d85ff06720e8c858843908a21a8c230826d224a3bf423888c29c973a742d880591c96015c83390db040246126e6c0ad01363732725ce9d07d219342d88e4b0b561d3c00083cd015a02ac04d8059097e3a548978c3f232b461c14f512f80b2015c102905ca04700cc8114e9581360f3405684bf0c9a16c474e8e4b0b561d3c22b8e94a21b0a4c10290169d2b000439d4e4b8e9e00041e680ad0136016489983e907de44348978e951c95461615e9028918709140708109118545f60ff8e5aa0831dbc67e4f8d804200447c64fd980420044279856d07413e6e02c8e671cda0f5c7354f778236380a751ce9707a23a2a74ec5b11eee3e6c4ae4e958042004422a84f30741392e39d8dcd88ae12fa2d8c64d079a016401080110b623a8c2d785bf0b6e16f439e8e6f1d2a383c6e68eaf07a63f647444dcd8e7a1c646e68e5d20821cea6e6c0551bd205cc06380ad013612fc39e8fe11d121cec21c80571c7609b402c8e950156012c00f8f970d46117474e822f1b9a11e4725803b204708f40704fe189e245f2751c5b10c9a0f3401080111fc23ddc39e8ea3079e3a2427883a1222e1d3c811517da22e408a8bdc473009645ec722806704e61f743b88677015a026c01080110d3e1a84300808b086238746e28e830482110403d517b8156007c11786a10ced445e2788fd4a04f02b40108ca502953f862d880591eee3a526cac5591b293dde05680a90b2d16c63268f770b613e5e056809b089a12fa7bbc3d507ce0dbc02c80551f2e16bc2df8f7702323f827cbc05900ae3e5c8328fe7857a08048134e7f879a016402b83db07e2437c82587fd1cfd16c62d8864c9fab008400883a50d3e0e827e9cfd307b63f527ecc4f11f1b0e941d0869f20453dbe25f869f0ced16c600083cd00b20154010801d00223dbc27883a50742040434f91750b8216f42d88f8d02323ddc1ed8f7e9f1b3f9c1ed8fe09edf016402a8f6f07b644347b385b31f193dbe7b791171ed616cc08c8fd49edf16bc2df8f6f02323f628b9c3cd0a8519363268978a2e30af4865516f857a08048b7500b80b2015c833900b20c945be81483ef204d347668e83ef07e244d268ed12d07e644c24bbc70b0d9a2172326c5990c9a25dc1e680ad0136016468e84c31d2145761e98e849a3b45744bb864d1a3a0f34056809b09860af471151658baa1a4c2f9515d815a026c1e6864d12ee130c7354d1d8c9a0f34056809b0986347289ec5df0c11448e2b89023803a00448ba81009a3b25dc68e852f1d413a9e30e86bd1d4d34764bb81d1079a224c68e8e8507a63a948118e592082432e33b86750bbe1832820c0ab013619dc350829ea047015c0ff8e368c9b25dc1e6864d204641041ea88931a3a02b404d80570986080482f5041815a026c02c8057098608048325023879a41044bb902307aa0af4056809b00b2130c81350238c9a0f344498d1d12ee408c15e9040a04702b404d84c3204542262e985f08c9b19341ef904112ee0f34056809b00ae130c816d06d057a0804816464d8a5e25dc1e680ad01360164261912c8c9319343688648a08325dc8448977079a02b404d904100b2)))) (q (q (ReplayFast.packedGroup 6 0x13162d284c50e1546fe2c18c0ea37325e42c1895ca36f1f2c17e4c758d2631d28d5c36b194931be42f880918dd466e26180d502d9466627291958fa620f28c4c36b06ba181a816d02d110546162938b8aa2f70e4c46e517785b606360c680eb028945ce06a84c2a2df0dbc2724c978a42325c88d4cb9997213928aec6a91729456e2c48d8ea26b1aa4627512f8216473a892c6a9180d2f7e2bf858317bd448e28b852d16d9446e265896487db137c28183cf0b450f761ee83eca22f032c11d4d3f9a7e39b2414d1c9105144462c4883aa21f326c273510d8a46139a849c4c50e21422e3b791d4a10b219c388410382061412840c3930c19419e1cd81e583ca1832816c86119f940a63c1885f19f9409e376916ca02f217c3854f0b88163c2a799c1c5050e08d2785c3ff0c913a7629085230a1a2dfa06fc56f01bd0886135822099df1be467747f982f61fe26bdc6531af50b7e39882de801703140054d1d89363472461c30f1e651c5601c87148c9b0f8446143f38c9a0fca6cbc5591b2d04ee0be813a9a9f1a4c6a74d1981a23462698c6531a61210e05f88429a73035c69c4d8f8992363a6a9c18b1aa532762ab8c9c8fe7014c3f94db18ad636c26d3c4711d3936360c881449a9715d47854cff830e044267ac0eb1b4d33ce0618d4a99bb157c66e47eb81721faa000c001233133a63a5918899cb01940348cf5235233cc0338ce925e233946c68cff0dae1b3c80b50238e4a05240158147016232940c780028ffb02a402c8689015a1ff42cb873ca0331b948bb500f832203c222dc03f08b5395e24b828b0169388672b8e21040a403a72bc1ff0402395a80bc61d0c9e261a806c49318cd402e29a85c499a706ac6695009837a07d27fbc7390e6a13d4369871e9fdb0dbc2084fe78cae075434d8cde9fc30a040fd4fd9837a07e27eac6df0c953e6e1538306811b034404649e18ab227827cbd0e921fa1a1c8464d2f9a5e316434c8bd89a5f1a543498bd293c3159c2b289e09a3b0f6c27644518e0a177c32243dd88a20f721f6c4511d4a0fb4755445188a234725c7cb931a5e2e3a7c6c99913460dec4cd4f77837e07a27bac191028d3dbe05f847701c13cce2ae91ea9dfb1b8c3fd8efb8bce00ba753c35b10813a761a7843b08491d6e185832a878b18b41e246b7838a1d6a1e5cff7040a0f2a35ac6b501661ada74ac043010d39fe03280dd02f21d7a72fc5130a32147c5ff4e4b869a11cc223803b164a03843ba810924c60ec2714cc73035d381e34c85f09af71bbc2e98d7b0e19370e34c916c9933130420746b9815a02ac35c4b1983fe374a4aac20104163cb24a9c0ad01561aea4a7c5590996137a498c74522b647523b5ce3d1cbe07fc714476789b61b8a2e0c69f22e916f629b86768b6f43ec87386872115152e2de85b70e7513b627683e707d644c2276d10907e2443a25ec6f10a061f5464c44a9a21a016480b83cb8402403201ac3cd015a026c01a84c300be13b402c83cb1cce39941e78e6a879713b402f804b006a170425e43b99c0a382c1e78e06809701640258e811d220f9474b404b91863a2c1e78ea4806b017c27684bd006a02a402c8055009616643b5876712620ee43448e811c0e37842df81811d220b7c23a8dc700c602fc22383391caa09b425443b99a920f3405480550ffa0ee46ef8e05030214042df83cb11863a1416f854b1d16371405f917b0072387438bc6010ced0ee61dc85bf07a6384438c85bd0ffa35241e6873b0af21c5a1dcc34d079e1ff423f80ad015602a4025894f1c16060428082df1b920ce472c895325f60ee43088ea692a7018c13680bd0f0d24c63b3805f09da12f402c8e671cca380c1e785bf1cd51d9e3b5805f09da12f401a83cd00b205dc3b381391cce399423f83cf069a39ac2db893112a625546e149538ef602b404d804b003a018c05d803b0f0e09e413984bf1cc6390c21c8079029a053c0a18df29263016473380551bb6140423f80ad01564bec1dc86110c3a1af473947678ed6017c27684bd006a0f3402c8d490ece3a0458c8e9700b23a047258dc7007602ec3448177033615e449885bd12a524c602c8dc71d02172c7488735088e11b44984e4b8e320164344819b0af225542e58bad8e6a45c24aac5bd12a92c6602c8689079a0f9474885bd1632371c4aac9550e752c6602c83e51d2216f43448177079a02ec01d89538e7602b4055809b00b2012c00f84bf08721a8c226822f1d1e391c23d827301c208f414f8e548ecf12f4276805f006a254c3b34955815a026c22e84be929f01546ef88d5879e3792461c3d922b91ff62bc80ad01520154010801d0cf232948fb85010fce253a38bc7350e721c5c2e5454b803a004438c874b0a6e3a2c30c893902020de41ba856f12aa152c4944767879a015433c8ddf079e0f4c6f28deb0b6e16f438c87668ed7017c27684bd079a016402b8e331c5e38c41e783d31c6e38f42db85bd0e32015c34187678e761c5e056809b1edd1c56122807a8b831c648b944ed897a0f34010801109da13c41d044ed89da12f41e68021002213c488b83a5057a170430487190a81170627886d70b8112a63b384a88b833f8438b85408b631dac38844ed8b620f342768139097a02b404d84c31b9a2c622d8c4bd09e20f3402b85b10b8239ac82783e121de1ff410090188b83) (q (ReplayFast.packedGroup 6 0x14842968c550e9a4afa296c52118aa03f45fe84cb054e012c33680fd17421d34174871d057e464437587010fe2057c2859135068a138418a889d100d148602580fd0a424afc3a68c0d257e1d3496b869f22f615d429648298bc214fc40b452d8afe155c62f92550a4a221c91087d91911148607e8521181a14845ee841f2236149e40f880b1b2d148602580fd0cda49143a682a705d21c7415f91910dd61fc40af850b02520d1418a85570afe1d244408883103a23243ef8c9d083e2b2209fc48f0129012e09f8c43009604fc07e83ed171214845fd43eda6523022025c13f265a03f46058b99188a314c2af804b0afe476209fc13f0a4e30dc07e8b850cca2fcc2af852d0e22219c1f68c148a4f04fc9968c468893160c60b4375890a025209fd32d01fa11241ba813f17fa2e2c290c5590996149c332849f9ace1c4209fc69f0aea0a9c2ab857f26522dcc2968949027e199499b87110832217443391590fb247a42d1831509363e6c0b1846886eb03f424f8bfd1716149c5e58375129e1f4c3329084893f0a9c07e9329093e14b45d4841f0cca4cca24fc0fd26522dca224d32d0892315407e8b9b181a012e2ab92bf0d3e15d415385210096127c20c882906de180c4a791a1100e0cc48e48f9b025235aa414c57f0aae432c23187f1093604a42d188291ad5127e2ab8c9688934cb407e8ba118aa0a9c07e844917562dd420f93371d3a04a424f4449a5aa2e6c2248bdc827f0a9c34f92f7027e03e498a91c30c0e18241c69178a65315fc2af86ed0a4631e440f88831ad647a409483151f35488692a922111021064404932908c5012e290857f0abe0a9c07c931525ee04a46b5881f103a202c415894f0b460dbc1f3849b0c0e012c8e153378ca2303429693338e22218493f51d9a3b22f6a984c7f1057d232626588c8893f15fc20f849f0a2a4c22996d32d0e9a1c9415382e9057e1fc430081650e754cc68e4854e87531ba41d4532d81fa1d34174853d0e4547661ba849f0a4247644a74b9d903e202c4a74ac9973a2b24995c4d10af646f2994c36f129d3a7674e928b0fe2005c01683a10c154c9e4a38606a64b0b341825323872e182a990c78326594c7e2478430a35f0dd48d7531d837e4b8a929c7510fc20e026d7c5df0c152ee63788dae97432ee45d047bd84fe0d1a224c4cb083e14841ba849f09be11243de880c8ebb494c3ae51b5a36a475298dc4cb22c14c662659162a61f005c01683a097432e842b08557173d2e865d0855b17d94bde74e87f10c1134462ef8d10a5db2d7c2b08b6e95272a4c34a869714c535ae2658d6aa387178c2f092f6a247302434b8a7c8b6316c42714e9d8dbe178c9454d6d8146470a28dc06b00e202640538d6c8a2b146c74e91230a2946165f992eb17d144362af910c97ff4bb4182451b8a364614987451b97c22ffc28d8b6ea62f0f0c324531580da0094945530f971a143c60f4dbba0a236ec7365307a60e11b228acbeb0a2a2dd2986cbd1064204f4985c11105ad25d63728974a613155c2d188290aa14c1e21684c2a60b016404d80ad09821042980c27f24394bfe183830900de4bb297ec51915194be6036806f06114bde976802f25e704fc94552ef8a3e14cc5bc52ed85660ad401752e58bc6073a8e2d1c508d54b8e13f822ea5c31bc43798ae6a5bf0d7421852b3a5661a5434b8a6c9a8f127c5cb4d078bb21aa46838d46a5b3310c34b8a94a5af318434b8ab0a5ab4b5434a869714dd4b56557869d17b54b4e34b8a3e834f069c1a34a9395261a745df52d18d2e2a7a967c4c709e94b260f892c78c96191c24ac4950785470e057819723854b1634f917aa57f1a7c92b51e189a2478295ec55f0aae2fc295bc58323d94ace5ec869d15594aae40f87df23794aa61ae8434a54f1f7c40f52a598b21a6c55652a38ac6155c50752a198f249fa8dfc57f237d4a7e38285e70dc54a660678086a52b16242bf8c1ea5274a4c61c855d14394a4e2ab856314254a4602f8126a5170c2c1838289045d4a268b5870a9b4b1b946d2528784520992942d28513d6158450e52858ad2158c5e65283a50615842b189e4a5072f142b48a14a4ff15fc40f8883193a32a68f48129195149f65fb8fe714e949e693c85570aba27c293ccbed0ac627ba696c6931a5a348a910d22f24424952938c69b0f0549b64488d22a4d70de46a78891912220f2934c4cb24bf132460b4a098ace282292dc5590aca2eea504c5590abe282292bc72522e9495635486f50e8949461bd8cb4a49f07548b64bb98ab215942af8bb8a49b085c1325249819a021a907d20f107949161568cf106421c0c17386b705b1490e2af89b6a483174c37792c4993f183c304839b193d0fb63ec87d50fa61bdc264858307d948ee38282dca47320443c881269b0f0da46c352318a22148c60c522d8d2648b2917c5d90d521a2a5e8c2ad06420c1a552caa50d361a645354aa5954a1a745e8522d8d2e1a54533522b898e1382914d229245627742b089f0a457158c2b48ba0a45315942af856713c548660208088a42f27ec2b48baaa42b03440445211a2d61c42907c7d309cd48262428430a40b160c1214839907217ca8fec51d173147de24284c2a3e71c0432751f1814232928f5c0f5005d20ee60a8af90b0620ea8f0c5890a99474e37b858924f94716652848508d9) (ReplayFast.packedGroup 6 0x18329a5c2890469488e016802923ea488c0588ca500052bd616e8af505b148be14681f6a15f1a5c91748bd8dca22f272cce5921560f54857534987a63a4a92fcefb24be2fd29a3c0f322f14d1638293390dc54cce1ad933a9d9f4ccc70c8ecf1fe14bbe29892eea6870b74077c0ef0dc54d061ec83f11ccd4cfe30485e10bc64cf6079802ea6770aa4155802e99db1bb4388831519d94ce6157933aa6674ce49995105a29244143a19146a6770ac401750e59bd6140474b49318dda24c2850c6c509bd2fb68298e6f040a42825efcbdf17d93e9687590e520a2430c86d8e6d21ee3e9413d861d02f6002a99cc20b03fe38ba851ce712146081482a533783c6099a45ac08511692fb65f0858917d92b262928ac8a66740f47678e4ea6631c1c371532d808e0e8415287fa996f15bc65b531b81ce03a43714b998dda2e6298ad02d207a0824727530d8aea2cf28e9c55b23a540b610382111c5d19fe37285110cfd3d568168f5490b30c8c42c53098ade31ca6b6c161009615bc285874f035617246b685cf095e165a8fed1fd18594bde37687a2a557124c20a51978a56465a953cc0d0a2630ba950c5330a562dca538c52b0a3e29c28cbc51f17cd2dee95091968a534a9c294851316f54a9e5f3851d16e14a86294851316f9465e5f5851d16e93dae63f8c809ecf3dac6ef83db1ecd40d637f84d1083e156c2c49163254e1532815c56f072212cc8f784d720561cd4236846302ce465c2e3502b8ade173c2e28167232e1192656d00520561a1c81a489d86b60f1a0b0c0fd02c1195632a8c5e82c3365c44e81610dda4a846218559099632b2950c6ed15be2fc48a9885d10262f9c8b1c589254136862659162913b365c0b0889d25562a546d08a3e913b29f46cb8ae10de62272979c10b1eb14b3e3828646a57b2fcc2ad8ba8a37715e426491baa5571bb444e52a189a246ea927d0b720e20814754416182c2493a6b6c13d1ad9493e623924f185d49569988780a49f16246cb8c0d1626362e2ac84c90dfe042c6c54b998dee1be45784161973204f40b0523185d20d120b0c161009548463d98800a3971624615516ba396153a0b0c1ab0e960ba41a2834906462ae414f816119a5458e2648c14a117422c2ac855b1755422e5fa856517853bee26584d117d5306625b84af0169149e28f8c18863736048b1404b8636149c0258c4890771764346452781fa365c2c6804b0636149c845883b1df614fc92a91bf1f0245ac8ee888310c240628b5c3150586320435b9070a11748c428b8be29df72b6c9948af28a4f03f42934c979612325c612431b854e0c6a6d5c5e51df523a694f802e863703f418d8c5111d21bb418d8dab0f4629d62958a749b5723a418d8dab0dda475442f8809113a365453a4dab91d21bb418d8daaa10b16244634dab913a2a3a6d1c36f259d32a637987a2928b01241d18943805a07a2474c83b06363152463c85f10ba20748ac8ca90a9d227634981d525e51e8e2ea8693249d1d96376908a8eb348442f946b3a596368c441431d91d2217218dc0fd0a4e0c6c994831d188513562689084863b157c29193290dda053417586930cc222748b5870b10be4bdc4228cb5099a133c63e837d03aa231c3b281d30eb10c6e29392ab1b2e36ac5f88943128a4af456f857f0a62406442f885d10ce218440e91590fb249fc8f48f550b4a168c18a831b063a11dc0648f9b25ea1e1c09487b30f46153c26a8427087635ec3594daba556149c33085311b5629f2927c661249d149e41d8c550a4e365e15392a12619149e41d9309262a157c6cb81290a4e35aa6cbcf9b062a15fc6cb880722b2477458953159076311a986ccf105c61adc98653099076303297bc5230abe127a6d5c1d51b561c42979c66122d54aae34d869314f545ae3858daba2d636aa842c6ff021615ec84241a7834e02d2922c37b06f22da2842d0850a9d444629e8be116de44bc56c4d2b85ca19ac390483b8b1a49143a6883b05d22e6492a812901fa057c1a283151a5630dc2ac8be122222b62695cc37183a1bdc26885891a561d22952c41f23c14a8601492f2a30b30dc2ac8bfc9077491417492550b1a461441d52559a12044c01482b52515461692282e9173204a407e815f0e9a0d1418a857f24aa220440e931b2309495696591dd15dd35662ab85191ab2453a916c04506a948860e882bea3b34a9434b8693154d470e2bf8583182946562ea868ca2f7157c2ab8bf2a2df1e44419513583da1882842d2a70a093a762488d87194937d66c0868a9ad31fec1d14aa5a45a2a92662cadb02162f8a64bc4d10af64aac9754c5386ca0c62622d1950be92e6615382e926112e261478d9a959314bc28c8b6c929314a42898b78913b1ba42af88bc902b1564265916f0c1914b66fa85a28a430c5410b8c8087db4a9c8a7404b809630dc02580fd17fa3314290404b8a5a012c29080fd07da22745f9855f1029227634f917b0afe4ca48928f551106218460385310cb635a2296c52101fa14b41f6c3ed188514b607e8ba10a4214b440acbf30a461bb48ea885f1012364460a452d81fa148415393290dda2ea420f8531254114862908c510a42318462180fd0afe4af460484cb0a4a23249228815161e46f461545218a4230dc2908c4701fa2fcc153874d05d20afc3f8815f068a0c546428c148a43))) (q (ReplayFast.packedGroup 6 0x44f29bac6a10c1141161f390ac9a8715c41cc84f4892f125c6a14869862e1bcc32d8fff10d233f2773c1911dcd3ffe0f693888ed71dac7ff82050402404a7ffcfff0416411290fc04d243d49ee06180c70196382a90fc04f00a637827c7c56f02891fde1a784270fee0e027b1c443048229aa65fc041197d3d0602384f49d4f0c5c15182f89bbb13446cc4dd7892e4ac268bc69f0c1d336e037828b26e922360ba80c90f0d1ebe14582348f2b121c1e447798d96141a3bbc5c501aa172232bc6e90ace1e0a0dcc1b905ab196c3308c568373316c32b8c5e82ab198c62d41438f2a1de2049c0fd09e20b543cf81550b3206e411b927b017600e403b87710eee1ebc3c9819f02de024c0ba817102e63744072814705d6345c0a1811f1e820c0c7b141439bba050c6eb41b989e20b543cf81b924f51e7e7c7811f02323d620dcc79f05aa15ac3a7819b09e217242e78cdb080e16640aa84f103361d3c2b585cf0b920b543cf80390372090406b888d0232046c69d8e48911b223469d8dd6911b047c1078f82837302ec445888d00ee06e43bb8793033e05d40b98ddd023e3d8a3cfcea705aa066c3a7856b09e2173c0aa8e5b0f3e487c6e98245132e082c10684071bd5487e0cd874f1e8f0af41a4479f817613c416a81550b3205cc08c811b033e1e7c7364ea7833613c416a874f0ad6173c2e48155079a487c7538f468f3f1e7c15e9281001a374a93dc2bd1ba5396e72d811f02323d2272dce5b1bb1487e1e68cdb8336336c24481949e8f3d1c3a7819b017616641a482bd1ba6003412287770f26067c0b991cf1339374e6e9811f27293d1e7a381191cb7046c72d4dd39c4a046c6e94f479e9237641ef8f469b9b009c1d1413781ba04da16ac56b09e21d3c0cd83670b9105566e6814d029e367c0aa83cd05aa066c3a7856b09e217242448195069249ec0728d8ca0470d6c1e14f078e1219da6fcc32b013e12fa6e6c19b0e9e15ac6e684f10b9137360a6874f033615ac16a8155079a053c6cf8489032a0d1a6dac1751e0d367e811810c832b1cec22b93bc82ab0b540a7814d03361d3c2b584f10b9212246fc80f702aa0d141a382e301ae367c0ca8dd09b3f06440a3812b190202ac6cf415581ee0b546fc84570d2215ac3a7819b09e21724244815502ae053c90f8dcd277a0d241748db524f54ef606b84bea4f74a5c6e84db5862a15e40a6807300da050c0dc83491b6a4ef290fc56b0e9e066c27885c901ee0b546fc8457029a101c6c6819b0e9e17240a7927b1ba2065c3a78055243e045c674834926fa06e412c893700ea234a93dc74f0336172418a86910af205540ab927aa77b49ec9de53c184f21f727bac3f91d4d37e62b5874f033613c42e4814f029a35bc7ba810d0e7537466e88df89e130d4c23c83b29ba3047c08d8dd09bf337e408c8f0895871bcc3788ac2a77f027405884bea77b297403a8b6aa77300549dc53bb85460bea16ac19b0e9e15ac27885ce825704ac64042d185aa0b441a053b980560e8a85fd04b058642fa9dbc6a10c0d0a1e0e2828703e91236246836306314c7e1ae931e8b47120c23b85a28ca7194c311428f851e07ea9dac859190204ac1a153b38a56159c4ba53b188e2129a121c56304851ace28b86b2a75f1324288849e8e8b1bbc3548744a75b48e427353ab94fe14945504a758a6229d29d4c57108d94e9e3e78884a74b0c3c3c153a38dca0c3c2b49028a6fb0b8c43747cb8f96153a8eec51126fa324a3b4c61d0c2a437a37cc6f90ed247729d0c22700954e7e06584a6a73b058c0a2539b88f20d4c1d8539981d636329cbc3370e754e5608c8f2692131a8448453938e323c6a7a5c2051e954e4637b876925951eae3d581ee9ecb3d6c7b28e6ea71f432430e90bea71b0c543b2538b825e4baa9c4c2a305894c1602c8411089a4c1288cc3d522314e1e01a85831231237e2c188dea70b015c02a93838dbe1b4416e4e679c5e187473353818992359e6b3870aa6ff13a4371537d90be202483b4ec98e0a3b229afc7050c9d4c361ca88dca4f3021498651958d264652669c74f19a528265049278a0cf1a8c8334d238d26348a657c69f195d1c5605e87149a73100469c52238d424d7a67fc0e319fd392e39292229a6b00b469a4467809e392a082c04f02090bbe0ba82ee88cb119c39c8464a4e31b9c938537b853a0a6c05a5379808e46b408053778a6a17228d7c565235d3f9621d8fe4a6eb035495a51d18aba132c27091d11185350e1428d42a6e706b41a3536d98c21a545ee476f8ede1c429b5c26704ca0a6c11a53698afe47729b3c06b00e211aa9a4c3f31d0e4d247555133a28e44cc1f08ea8a6cb17841c78606a6c71b7c36882da8c7f18fc37152eda5da157c2b28b64a6c31c14325535f8bc607743044c39856247d2224d295089230e29aec6d70c0d446e04a8002a0e740cc755820120e52e765ce911aa69f0a9468952fda5fa2a8268dc2f71a36186a85ec39908d941f685e90d30e86435a802c071269d3b9e0cb83069dbb3b7483e8eeb0482404276ecedd047209147734edd9dba08f4802535b8e7e19229acc27f04614a6e39d929b02d9489e15e90f49a37489c68d823d0009210e01d8842a6af06fc1195355865e3e6a9a9c18f23e94d463fe816d00da488c07292af008e000c9a7c35d005d4d3621a85e106ba) (q (ReplayFast.packedGroup 6 0x44b60858eba9d273a4c89647778eee12fc2e2518f906e20242f987271b213ae662f86a918c12f867e88f5f023239ca5b7c48b098524ce98581168f771764499424b862201d42b487bb04952b2634e93e692932b244a48b6f0a3a2f8275bc067231d01ce0398eb91d6d0b260f6810b05914a1e16d82dd051a0722925c283053e027467552459f763cbc08c8e2ea46317fc339521585d241e615f86d50e3d1a2e29b91a48637107c18d868a824b013c0268124992714c4649483b8d5220ea83ac16b0c8d41be2869286a0c70804107906292a749145b983771751213e4a985cd109d40de20584baa05f046408d8dca909f065c427893f249540063a69230851f18bc1474ffd8726345a7b4c311061e294279ec05926653c7e4608f6880e701cc75c8f1f048a3cf27e0c033007200ec70e4fb986ca0f0a7d7c017005204027d6c029005a4c3c64f83a49a4b3294232475d8e9e35ba09ac065036a1d7409a482f88f63492087c10f105e0c12474c2a5269e23a2781cc8d03c65082651c30f1946230a760c0e5028938fe01f92149c0303940c28144971f033432fc03f011119661b283c68cab2e3c32a865f0cb2315a32ac65518b537fe2918c829bfb37f46ff8e0104023ee26ffc20b03fe37fa6fecfaf1bfa08147d64e2d805200540f44e27861e25d270bcc8d0c151dae3b5907920720804758476b9c5a38fc107900084073b041018e170ed6167c781476b9ffa082471342038ed6083c1018fb79c76167c71b4ec19d823edc81b859f205d3b06760906f04023f042cf9074a0df38442cf8eae9d833b0483746ff8dfe19842889380a87f0dec70353238bbe19a499154398e6e11b29edc04526f93bb638881210f1e219a774d0c7211a0bd47d44421854a0b8c1a1834508420b62770c5671929397e72f94390a5614c45f04d418a564f6a247c071091e35026acc57b1ab134c66988eed1dc208e4774543d8e6a0d0aa1cce5f2872307aa1dc4b3231550e672f852517d530466088583186550de8e18c36a86b15fc6275433832247d261cc2ad187150c68d18594a85f1b4c37082daa10708641d69082a85b02bc0fb542b9d523ab43a18e7a9d2750141f38e92a8531c0ca13ccf505b5509635184bea847124c5764fcb8f3e3f2aa10c6a10c19507e36886d3194142162689084919315644644d71862e0a8c085851f1ae10be610c82a3062e0c3417c539d8a224a1e264837b0aca137a83fc1db250d404e0688086916b1a8c45a416b8dbe1b4416c40e7857e039c01f816b011215c4080418388ea060c3ee4d4585223512229c4532551401e072939c82a315240a84d319a6241fc12090129a63091411e900690db03244364b8f971e34c45cd43b78c220edaa0dc4bf2836130c3518c72839307240fb540f84fe503a40cc473079e2062a03c35b280d507606b88730d460a7aa0dc4bf0ada130a685c3e11a1535460bb8d50a56b035c95a463f860e08d231dc63b0c861b8a31cc6390c7d46060bb9180a8331004420541788ee09f49335415890218741d952b5850a4ad2a09c3cf10a550460e58234a81f093414f441d81a61072a06c471069e109a077c0ed01dd460623a918082eb05d413787dca817019c13a9266a79b032c2554ce7891e4f32315c62b19cd502633486a12195501e1fe83c4a80b501474383db222950161e783d51d41500e0de886ea8030afc9d5c045020140ce295853117ed3c66108820b20653c5678a859b1e313f2e7e58e03023a3c42329c5d30ca53ae69d5824104723ae29d5ceb5047a3c8253aca7527554ffe2ba84628fef10ec3fb53b188764ec2253d2dd094d08ee13a823aa03b4ff480e9055040239c29fed3fd0412080c70c53fd9fe2083c71750a38616063c1824e41a62a428a716c203041238aa70bcfad041237f23b5c20f040637fa103c76b1c5a3904103876b1c5a390470b4e2d8ed6083410782031c59081e1038e12a7f70f6c1e78e8aa0f70fe4303467f8de219fa772c4c90a2213826dfc69f1b7d3b3610c8df580e201ac037806d00ea3b94766841f025e243a6dfc57107324d9a468c9131b7e0b8c09d8099014a0a7c03788d11c86084483d4dbf92de26043308dbe8a9b107c34a8df50a994fe635191749fdf1b5436f86449fab14d48f744ed8ca20f842764e41841208441078fee9c2b13442a74dc18d3e146c1c993669b7f244c3288f851325244e09d821e904736fc4118dbd04723702411c23d0482385a3f9c6d51fa904ee037806d1045001e3f9800702752346468898b0432244a6dfcdbf1c2a09147204c9f8d3e327a9fbc6d5057d4fd634f8606a7a3177c9e853f38d2a15a43c153939e2e4e4c78853f18cbe1bc4944d2891a454fbe2b1855f13e54fb619b8f9a83cb1a841ce81e4a7d709949f4c0cf01114a8e9518a190aba30d29f3c3110ac61e0a9f2c37b1a450a6613885870531069e9bd81a6a7c7113c0688485097d4f860d585c8a7bf48d43f053dd88b231929edc53117f14f6638282e0a26b1bf489a5189a31210c29ebd0551eba0b0c86353d5830a0eba9e9c28d23fe071e0fa81c7057d4f46143864ea79f07548b24d9b851a366a9e6c36919494f2e16c82dd03264d0c08853c9996a405a9e2c6e30c9e07249e253c783b61a92418c01710614f1614682d303e94f0e01f808ea77b1d84974939585520afa9c4c6a103c6) (ReplayFast.packedGroup 6 0x26c02b80550b6a14d441e810712c2042c7978ddb040a08041048f431e463d7414f8257081610248b08ebb1eae3d442238934820f14d428583cd00ae01548a98107099a042c79782091bb520f63a787fd0156026c02c8057003a00442d985a9020232ac1a4873b053e096435082bf203a375c37086d50dbe4f1433844cd8a16454c42f88090a6a0f34055809b00ae0154083810b1e5e376c7ae82050402102c2048f431e46334c7ab8f51053e095c8b08ebb088e2492083c8670f1e217c404859900b2015449c883d020e13347a982c31ca1041e0838f5b02ee0482266c59900aa007400884cd1bb23d92728ced11ec20ccc728483d80b2015c02a8f2f2096414c08384cd88fe13322dac95d09f71ff40088055003a3f2c0d5874f020215ac39d805900ae007c08592171e5e376c2da8201040a103c79184fb072a1e6e12c81e882bb20f403a879b02b937660d581009bab14e4a27840705d21c8a494c51320ed249649289292166225a58ccdd916323752790cdfd1cb6047c08d8dd303fe3752694c05700aa34a47a4485380ae015479082011e59209615e82068b1703f429f44cd9b2a162c412926310a60ec426684e2a207015c8815257810a1a8c133524f8d32495a90bc05900aa3d4c7ac84f71eb53d8602c805700aa3d82477c7010e3d23ae4758d2311dd42fe3fe801d002232dc0804f61a17e3d824bbc4c912ed402e2b5900aa26315ac2e251198a76224a883c057249d17762ae93a48bb7176c2ee510383fe3a961058e389d2f0c3418789aa87b30f64752911922612e2636f86d50db61b843258b891fdd265e186830f132d347614493fa998702cc19543d99a3a0f6474b49ad945e0c444d6471b8cda0e5429c871b0e6a1cdc66150b78da21b4c29c8ca0a167159c772508fa20e440c343908ea13f11043f54f9d8a2a43d20aac1551ef319843328b9082ab05545cd415182a23d2240cc44700760f3c1a6881927be0e0261ccc39060a47d2407c59f101d3c7e14b85c682a342c485690b7216642d47ce843b02a13c5e2c494369e2b31646118c3b1bba2f4a601c6e70dd2300a03dc4710882129496e807a89f713ec84f4ebf80a61204932459d8af23afc2ce8f149d7f3df42cf8f1686d30da49a748c191823c7c7bc8ebea37f1aec3224f79888e3de28b0c6a328752ee63308c4893bb27744f589df13c22ee227dd09d09f63d0a890c47308ee11c489544ab88ee12aa88bc5cf03161712889c4eb23253e2622f8c649e2746fc6244f01a1ca3aba6dacdb502f205cc0bf8f889b6b36d40b8817b1e2536d66da8f00a12b504c4f48563179528f63728a3c9caf124421847e9a6021fa45924d5180de395a3fac0650fe9203e23880c91aa2203a763c0d710d6122ca0d4e95813a02c42614ca3a2424254343911293a715a42b289d297ab195433790f48ed343f43b4905495ef485c2b3856513d52b5e4d88d71138529161888a44955301d4763491f923e144c2958af0923f2b5c28f8ae2918711dc88b483381ae130a3e2d2ef0a322e323cec91f15ee4e6a3ccc56506f6483ca1f4797a5de2dfc2978c1e8f1b1b5436f86468d8f11a474a84628b0316045ea869d1551160634d869914dd15f637b8748887f3ee432742fb9a861b74657423b8f8e207417d86cb22c104960ce85310dca04bc4618ca30f321e5c3ce88610f1a47243e2883323aa1c44092812723da169c36286c707e203142c0857d0aa60bec17e8069087e08eaa29c5231b2937360098dcca8a319a489e53bb98121a545d4507b8bb244d2200c40120f51f2e3e593baa82715842b48a1aa64f1b7c1589326a81b097c6b08206817b02f407054058c1a0ff4304427584f209d481d53fb8daa1b6c370941083971b7c36a86db0dc2072c79987af0c8d140e26885890a054f8618b92caa4a31a649284d4581aa35123ddc6f50f750f661ec93fa9bbb156c6ee46538dde194a9cfc477273d4d463929350a05714d48154d4d840a353248fc479123d4f7621d940ca6a71d3c9f0530188e6504a91ec24f2601477e12991de9a3748f468d4b8f82ce2e3a700c15f1c014d0e06893dc9a6b009c69a4d8b8a26362a5dcc6e91771119e1e78466a5430ac49a1526d8d2649b273fc04f1cfd0bbe06382eea2c71bdc8b14b7ba5422dea6b5c5591ad54a7e157929e97032ddc2c18b80a43b033463251e3808a478a908c6030ce647cc33b517d84ae48726d3c47b0876167c6d39211047d442e71c917d1c49442607293529d270644072816502893a1619a873a85170a2c63f43ef87de0f46a0283df07ae0f4474243ef9d260fbc1f483e31d210fbe88483ef1d013a4e749910a923b247486c544f8ad614dc3a585c48cb31b4436f86d70cb151362b6869f0966512e1c98462a42b1d3490a53c9851a07ea92bc56106f6148c9e450938a62424c8f6525380961a8c92b45dd8ba617749294fff82163bb237ec6fd1ffd0f1620183c4a723042c9c840d98de2148c2af91d510be2024772407d80fa0362a24c417104e1052a23c66b125d50c60c59430a7230c5c1519390a627177c75e93130c8951161518d92992b1ba464a4ce38e9e15bc6718caa863b0c7438552558aba04bc92a51c78ade471aa21c67707b949462b292509dc31ba477050298dca40a29f0c56f27c151063518d6e9a8b122c6a253818a3e4bca999c56523b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24060088f02891f004424748fd80223eb247cc0111b5523a600888e891e7004495a41a78022069a475c0112689238e0088c8c8257004409548df8022336a46cc01117fd232e008937a918300449da44978022125a457c011267d22ae0089004914f00449a3485980222162452c01123d52286008933a9137004460c489780224ce2449c01125fd22460088c9e911f004477e488b8022251a412c011190d1ff60088d348fd3004469047c5802231aa3cdc01122f102d600880b48f2f00448af402f802200ba3b2c01122a103be691916506de074407746c58d262e5a35cc6f10a2231e22d0d4411ad916762b3856513a1068e00880b1277e068a2c5c6a3199d13ee1528fb882b715941bd924f0d861b144488e068267494480b41318ab2056c6ca41078d46021413240ef9a9649e492b80d723ed02a609881330ebd026e3e2879680b31a7c8c54057859a0a1a02ac38b0f8500d628087e88043004407c933c803f07c4967401d81de0442008c0110152008400e801f05d241a490a91a10a6e21540838ceb1955007e01091b91125007601082e9006a007c00e8918803f0084834801d0042167400f853b2372446200fc021288e015c7cc9050803b00843a687fd0152026c02a8011003e0074834858b0e3e46447e586d30dd6194407e81af0ad6331c39d836f0c0601646ea857903d209641a183150e92220441b84fb11d50166010874d003a026c05480550b163f2c07e81af23221c7c3698cc70e021b4402c80570d7248422c5c01d004214dc29c85a0803b00744bc80210b06224a00ec01d002237642c545ab87aa417a2d0c893270e25e22cec59d0a1616844bc80a9013601547e585250a3206bc07e89388b430ba4010459d80420ba428580210e9a007400891a50e3e1b4c36a86d10b1606ac0808cc70c06460c4ae80210a16479c27d88f28b1700843a688af0e7215ac85f437f869a0dfa2b9c51f1ffd13de2648c94899b078c35088ca8953509414f41658d3e10ca083c01d00220404056c74f24e9008601a8021124502262bc93528043059425480890042041c4bc80ad0152015447c8519021625c42c7857b1f0213bc29f44a982ca2582101c6951b39059604480210aaa041c4bc820309ee14c4649876510be219c18a88090fb216940cd89790a6205942b984ef099a22820b2c01d002204040b28f9b0952514c46c8cef120112a64718cef1209080e01081070aaa25e405680a900aa16542988c9310ce1f648dc8ce11ec902ae0d78fca8113041c4bc805700aa0b8c16b83150112258429891b90ec902260548107015a0b8c02a80570b2a0b5c18a802112f2026c05580890b0615cc0d78f6481570154171805705ae0c5408386b312f102264a68c8512c1008608380210b1602b4054809b00aa03f40d7859523723d92010c58b020e02b404d8059057a00841ca808905f63262044c58b057a008415c810701fa080c33482e3081613a404d80a9035e25e43fe80ad00ae165438386e30bee21cc6fe819d111622940f6888e8043162c10182bd020e02a404d859d0812102c78282e3015602a4056859512f2026c02a8021002246e421885ab033a03f444d888f112e022408588c0815725e417187fd00ae03f405586a310e637f40ce88aa815702ac04d8057053e12a40ce8dfc8b3b026c08380a90b160af407e81af12f21ff405680ab00ae01542ca859d098250748dc8dfd220e046c6f48f4b1e71167617180550b42237c2ce810b099a14c44b045a180ae16ac2d090311d52080483845ab80ae3ed470782011f7d168602a85a102363dfa101c58b020e015c41285ab0ffa0164008801f067221cc4538411072a1e6c4bc80ad0152015c2ca82028b5702b404d8059082610541c884c08b17162c2d548af8ffa02ac04d873b1aea0d22453c0ad0156026c20584051a324c1414f8b3d098122860ce888e8b6b06bc1a34125861e04922c5c58b020e02b40548e5f0a7e16548dc9107067243ca27bc1072371133626684f68b17162c083853f0b69222e02b888b02323eda445c05700aa3ce42cf8f3490a71d0c162483d86621cea2dac10712f202b40548e5f0b2a16d415e84f71fe613347fc88df1d5116d602a8fca8b17041c02a82e30b163f2a2d4c69f289512a6457888b1142223c65488a6820f041c17181070e9e1ff402b84a91a921cec35085b5107a3902254c74f0ffa02ac04d80570022007c14f8ecf095207a42d4873a907b3b2433845b5a70a02b4055805900ae096435d901d26be19c2083c10711e516a63a7805900ae39041a486030b7216ec20744a980ae004400f8ecf1c8218040f441078e9e1ff42548579020e142c29a85b30b521cec4c7915310be2024055809b0eca33bc18a8347053e09443518c8111fa2404481939d1211041e083895c89ef015c02a82bd1bfa396c8818dd2899b015419c832d1fe60af47fc8de7058639ea083c10700ae015408585b50a3e263a254c1070e9e016402a84cd26a620f44b0810b0b5615ac2e48339124a12a46f484f71bc112a602b8055057a12a442984f7040a3ce2492c0551a52379a41ec05700aa257428f810b0b6b379c79b82bd1ff11336083898f12ba14d400e8011021613342da840b19a604022dac05900ae015479d8f0104020af479544cd8156026c02b86510cb619844c2897d27120a7c41241078156) (ReplayFast.packedGroup 6 0x2cb470785c509264c4a26fc125110619442ef8607258a0a941b793890dda137c5d48be914fa2fcc34e851f0b12455c268855b12ea0c344638b3289bf1bb46d0852b1936253c26f88978aca2f02441c1250ca2177c303836f0cca2dcc5c28b7d0ab2477235ccb7316fa4ccc5b4401d8bbe1c1475e8647077e0072125c6a1266d054632d8aaa8207054415881250ca2040c2858d9d072a507c8fc84170826121c1528c5283ef182c30786dd2361040e0a882b1024a040c1ca84c1057a0494081815105620e5426081e30ca207dc95980fd03a21b9435c865b205a289c555824b17ad1ae6092810302a20ac41ca84c103be079c07b8e051abe48bca1e44c191a2194430584018bc2379a0fbd3f502d71b4436f86d70dba4a1c0718111015e064c0b5410382a213040fb865b189e301c17186ed0cb630a426486b90b0613844418749100e0c54409810305ad07de0a8937d037a07dc059840105621c2432888969c2f027c63248978a7e5122200c2e30801130632d8c070abe313a200c1510562049426083930802500c0fb482985022ae2260c151056204943848651112e06f40fb809f0166130441493f4972b317434b8aaa912f3ff430585e303ee100604f80b309810ac6332865b17290546092840102a2225c98687310ca2177c1ca860b0e0a10441df83bd1ca2191c00e86e10562385a728c151024a225c1ca84010ca210441de85df0c164c3439888d103e2079c6a848978e12049420081510a7e45544688e51072e0e2444b85df0e0a19443578415077e39ec323801d8e0a4cd4958801d27b139ee38281250bbe0544728839711a20e240f887090a7e4554357931b005d394620081510e12194429f8416859b10d41664369a01a4c4a0a8c651024a4e24092870911a2150c97782a502a2396c0ef81e70d5e1d946884151854a4bbc3848543024a1c143578d1102a21fec8894151824a177c32887091ca20a9497785430d5e344420093f5165a02cc0508c7f053e0af43578705016200742c6931b232633c41e0836923ea05441088e6c9cb7177c38288d10ca218246d78731073a0e3c9648d509ca3177c38286091b5e1cc434f932c9c2f234432886070e62248a596c70509f62cb268dc5df073a3542596c45116563af22a2cd1b0005100632881251c1e177c38488d10a8a4b14200873109821734228801f077a0ffc1fc860b0f36079c6a88b2c9c1f121c2458450880315142ef87050ca210042288ebd09162cae0f986ba8a8b177c38288d10ca212ec34f93f5227a0e641c6879b0a8a14545954b6f8b9a2dba705c8770b953826328936511a2181c36e86d70da2248a703c6512711381646886511116238c303416b8bc607dc0b54b2d9cbe177c3828b2b8d5e4c6a28bcb2b0a2e2cb26fed21904c533061cc8cc11a8537a646886510c1e0e344484de78bc634626f2c5e92635378e28f852b17c52f96295851f17c92e962af856117493766016801903d137562b48ba29ba715945fb4dab99fe0b5a6cec65b1a8135f615292e69aeb48b46b3c90705b927be2ad89ee9aa31d9447547fd80321ff2166c003059a04e26a4c56b0dba17947a083a3198d35161569427060d34d61868b58824b19840924d298a62147c60e4125984604945108c3b0aba13442c4915710be20742a78129025e2f445a94d21a53e346607f80f7005d338e2648ee099c30c841a24cdb8ace15645054ca98e0a0a0c1429074824b1c240dc812503561d3c38282a505c64df41a2834901e60c84194811105ba48b412b80de85c30ab41708306824b049462442e199ea0b82092c125184603f406c8c0085ab15842af8ba2824b049416a82e3193f1c14156832122ee2f42092cc4914422d4c2b181251875326607182dc96bf0ca405a49d58b06145c49849d3a7de159c50a40ef82aa03bc5c886ed14b61e8c5cb497181ca04024a9ceab20e63c643b090b88c5f25c431789d48b3b16744e98b5e81df2e5c07789d9170e1c944a986a308662e2c849858316f9254e5628b6916fa147c81a8b848d8b0a1c10340ef99fa217c41b8b910dda1b945c38c9912a62e2c3628b970f0603bc2b08b6892a71c943a78b9701fa34b49fc8952993303f467e885f17222dcc2958b730e561ca44228837196a0dbc4a992790d46021420c8b9722ca31d40e8924c9927216446c4c8d8a56359a11dc30f062e4da42bf812f04762202643c189240206ba63cc31124e12e06186927096f32e042bf858916f131ae042857502d92e1e5c38b9a8df3042c2c486f8983304bc2ae8d7c97ff1d3c9664b87958a2c7c6b88b7c920b06ac49f890526a502260449040931f08644c74b7780ea44b24c7c41f09a204bc8db8552930b3b043f848358a3e2c5a26ac12f09a91e9e41a87a7232925f63708cc692f31ce413349718aba15a45b1462f8ab62742312c62f0c4a4f2a120cebb1e46090479f479d8a921e724aec95d12c3258408e811b1c12381421d8e0a92c3258408c8e871d4210ec74d49619fae3f947f1495d929a25746ef8de50876378a4aec11f1e1e082c786494d9efa3db421d8f7a8887110c4a3c947088210ec7784947a19a111c77944439dea438c22190ce92732e1c28f8b76926b396c7e149258cee055487a443f8dba1b8421f401180223542491c01123c524660089326921300446a249058022338a481c0111c2d)) (q (ReplayFast.packedGroup 6 0x12c72d86f323aa2174409885f10121cac7bf8f4317e53de600e82b1173e141c7078f99165a3de42958f809f33141c5cf82b1003a383c7b691551ef23e068a9885f10121cac7bfcda109c13db679e92c50bbe234432883950982077c3b28d19077a31bc1b64f4397fa4cac5f44f0d835615bc072816c97731cac8874b9f97721bb4283872b05622e7c07e8f80973f00747868b9f1eda455c42f886710121e3c8598f430a6a10f47bf8f0d0216147c15e8123041e3c9a7c0cf430a56475442f88091dca3db27bfc535087a4e025dccbb91e193df6514831115593dee4f4831114d93de64fc831114f93dae50a83111531271e7b589c7062229227b5c30d061e268a79cca77062227ca5dcc6611772406442e88131eda4cac61d4efda4561b8a6fecd95181d328665089cd061a26a2650c30f0622293a637c3750821149e2988526965b23441ca8db1098225fe07b88dd89ae1e6a44bc559112d17b66048a7d05f22cca283c5ed01fa141a33fc98918fa25fa283c8dd1e863c342838bb90abe406463784c91ed9141e7b6852b1e1a0ac48a9885d1026217c40486f30ca213240858507075619fc2598fed09c519fe697867f1ef1237615888dd258a32848aa8ba1165a25d400e8efc9a07095c6814ca19e6a17b43a7865111a20ac446e8b2d0dda4b141b48daf06de47544ba885f10124af4271856509922ed246ecc531de61bcc29585ed056223443288b2d12ea159432d839327ea3ff42f088a686d315bc6508c7311ba1b3c5dd83690d5d32860ef93890c0a06ac15e8f47004232ac141829f077a035c2084bbb99a610149a9465b8cb62f5a2f6c5ed17760ac41ca84c103be079c46887651b6237f400e865119423bf42858b2d12e937f684a869f1bf9328665085e11a312fe632d8c5c977717b459682b10dda2eec4fc8f2d0a564b1476a897497771bb42f68b2d17764ecc6294bbb8bda2cb415892c51e6a3b546d24b2d856219445dd8b2d17f2078c7fe4bbba58a4e2495945ed973e17b47b58f39056219443728f6d22ae217c9f98f7909662eea7bcc66117a53db63308c229ed73c345dc85312032219c33087d91e2647b27b0c9cd1ae228127a8d29d0f6e061c1a24f4b89a2162492a4f498d22216c69745ed9e923d0c2958f0d0de6454c387885f1012139c4ba85ed18753d265cf85671e8719846004f4191a219445c44f3d83ce4c8a79cc66118b12e265c483bd11412eee29a8391082d253e5dd8569129d3cde7728c229e6b147c2958be899832c042918ae0973f198451049e18d3e33024eec9e113ba15a42ae8b9e93df27bc4fb856513cd27be2b38569174d277639589e113de277276ac9e11da93cb632d8a269de700747794f0f861e3062786c01d0cc22c1a782c9f31dca27fa781c19d0b4d2ba637886f315d13bf637886f315dd3bce32d8b0c9dab2ea42b489f89bab3f347e48ed51f8a3f1c01a8f1091b33e6c640813d274202d2003c0dd000d0506015801511b2224c11381410169374e0a088929b33496c5d1855b17dd30467798dd495d71bbc5754aa3a86a3042265c4cb1b310b5616a8dd31789287e50f8311154537566ea89f29497123420849c9939226941878a4a93930c4418689c89deb2bf42918adc930b468415389849aa30afc07c88a095b3354456c856313613bce2b3856513c93bc604f81ae9c13382415f49f18a5627c2770c51f167116d604f83230b69274e057822f13a5382671693aa93a70c9464045c5a7de274c5fb42b18b8a0ac21cdc39b115d2bae37886f315d537f607b8e089867156c2b08c328ccb37f413045c5803a1c2432886650b8a4e240774de981660f0a35cc39d071e00ba2e2c5c501fa1ae22e2c6510d72199400e870901de171431786651d9237a43798e0512ea1994768c51f16f93b2652d831113b137a63328de89d771a8c42d4e91978227a42ad8a10978315a42ae8bc09d032b4c2b489bc9cf70a5c2e545c58bbe1712326c38f05523462276c4ed0c9a3a041f28e9087c34d0473583e121b12eee505855b13c9253e2ae8bba8d7319447bc93890d7219945b946b9803a19945628f790d72077c37985df0ca214ac52d8b971c0a475442f8809103a253c5b4856512ea0c3458f82a7251604a498c8b84929f4fd41b7894f17091ae63328f790ca244f434f8daf06de1ae272dca3f061a2aea728cf3d1711383e51f8311137938165cb869714b537a600e8ac4931f0a8c4c74de7815e0c947b54d518ace490a68dc38d27e933861328261019e197a64dd31b0201314e32d8c0697f3196c5ca4ba591964dca596c65b18ba1a545eb48838d3e37a22e2c39927e9137e3b284f4859b178426b91b2824b1a846394103974a2f1c2b28bf8803b0494328810309be007415883950a6a36c426b8816803b049426f85df11a219441668731054a344426b80ff09b235443cd81f1003a396a166c1250bbe1c144688651261a4d9430392c7073207c41668d1a89bf040c09284df0b8a1a4439a869f0d42196c6038c2915562f5c33f830d06222d6451382e3035633822e2c4df0562049446886510dda196c6038c2917ca475442f88092166289c07c88af03be03cc70244df854a040c09287090ca21c1426f87310e6a1ce468885c5003a220c3028b2d077a464a596c1f308a2104425886ba910719446d787fb2325171632887050a82) (q (ReplayFast.packedGroup 6 0x8544a489bc842b43fc61982e9087a159c472880d10221eb43c89291033640041a482831f5e07d492282150ca224bc35a8be10c2a017c4ab8b0c842b0ba41a4829321fe132421e926b00be376c10a810b03a22c1c8d09031220130ce5f482e9087a2b844a4c10b00be376a27cc4f905d225245cd8c55145a30bc606805f033a48e447244f9929213e462a8a2d185e303461988e489f3252429e874d0e3e41e48c887010d6a13e48ae90f6a27b307c0ce8a068cdf195433790fca26f086453f511f8ace156450950d787d20f7c86b889d21c13c5e78b8c1ca1b7193c9e292e90dc20afa4a0c941079e3992661c0b3251d2bb60cb8cc315d93c465f48b3327162fca665cdd7278923b64768f10992b0afc022918c930b46841538ec1223e2612476c8ed18c1309e1ca8669057a36ba4c1c5831fa250c487d48ed85d21d34a238c950a1646448f392150e3e19b421e8fd90da61b3c4c18b0f11da30aa4c1c50b184e260c2898519180a31348f78db10ad60e1c9e38c72992b332c29c853b21fe31445148b0f185630242c18d8e98f7132463d8c949e233c4486d91fca23f095418550db8a160ba43a6919123ce485438f8529087a1b3c3808e6d0ce61c7c07f87010da6180c0f18d430976023c7abcfcb23460f2404a83ef16cf110c5b34f11931631826a3c43d1bd525f630085ff12fa0afa666d1070ced262e17490db18a228a40ce8ccb13163e1421e8b0f1856160c0858f1128623d6a665c2e923ce10f458792f31855262e328898b0e9a0ba489b8ccb26fa4f6c15284e901ee13bc09c8d130e7618043394ccb85d21d346158a2921b631442b1819d087a2c3c0858ccb199a4e4c7a491a322e63d5c6a38bd90ae2162c88f8aaca26f43fc6048a2921b631442b1819d172e44dc62c837900be4eb289bcb0f172e0ba47d7866703f2317402f81ed1c5d44b68d191729ef3180c6a18f78a23f0c4490251199fb23902867d0ef1cd60fac8674f499e92441c42d5113a34645cc735510f854e46843f88de701ee051242dc69110b64aca883c4f11d95436e3a682e9220e464490a8d730e3e1c0473684f9172d39b6174874d0e3e1c0436991910ad6331c918873a89f30114080802b078e436c3398e6d0c0613e2883c53721fe2c3c6048a2918562e5c2b384c90216138440887912207017c09151018692492c1a250ff85d20a9438188fd1f0a3ebc07480e3027235f416e86e30c5248ba619c80910564ada3ccc5d30f312f1e5f9855d13f1225e44b92bc977b30cc5de8557178d298e53185690ab6267a531c9990aba298a66dccdb17de15744f950bf944204bc61d4d139a2623e44754a7b8d522c32535c48d08c529665358a7b151246bc52c4e079c0e157c2b38a189fe73fcc2b2855f17913a9e037806b04c919ee6d6867b1d4d277639389dc942b30c42ae8a14a16f027c31f4da383c625bc76582bf07120e5c45048578baa20dc42b916505424882366c48d081d17c62ea85f11b461b3283bc2b320eb08a4838c30b21463b0268dcd1b0f36224268bc69f2196345a834c88b284125fe6df82fb12fe350a82fc3950b4140d645082bea063078c5228ecaa033017c73650179a9622d40ed88aa8f7707b43dd50059f5e0a9c8d0928b03ce25c2164c2a3059103d607d80f511c53ffe6a588ab11693ff62b188bc9ff300fc4b84ff3974e15845fd4fed9bca0402457c96f0d4222ba7f2c113253a34243db80ed005202bc31f4ca9887a3e0a457c0f9115d240634b93e6834702bc0d14401995e36fc20045a181ee03fc480414192de1a849b292231a31008e011814085030a0465440ef8e1203ba0adc52302b512ae2ba85a08197032c25545038dee140a0bac02502e9224668d88909fc71d3c8e3401f8bce007a7ebc66d216d3f361af91129a3b1ccc9a84d1b8bc2346a601c6e518050c061808d1c825721640954fc985ce50a26ffc55f1bfd23f61529400918709c446148c182762302233c0bf08cd0c6e34a831a82eb005c47e40c7818e05d2436c17710d915362ad854c920325bc48048a7914e35427e2c31114f5291602388549387270c1878a449387270c186899a949b2934188830d13953f0e1878994949b293418789a69f7f06742b94fb793ee3b94501443f8da610fa7dacbe7210a2fc27d6c9bb1406458c5074f9986da1b4c3254eafa23e44dc1ea8eae9f03440473e83d521fd3de625d8d3e9edb2e3c1a44f439cbe43d2796c7fb074f011c1d34d6981fe35a24d9c3871b610dde4d989bb135e0ddc9f845ed8bda2b82779ca9f18a22c0417c8b4e9c0f2fec2b189f698a7155c2b18a0a97f3142c2e78e5e97730c5ca22477982161de46c94b9f82162f9a402c805141e156c4f348058aba15a45df465b917a28f429892e0870f0e1c68c450782a240a21b4c4f50563135c68c41518562141c5cf815106d21a8432881e30c1e0dbc1ca8ef318a61bcc2958bb886d32e7c7038151973e141c39482b1003a19441b4815106220c347968ef317f21bcc8d382a700961d3c2b780fd035620146b78c530cb614ac8ea885f10ba207442291591a0e3d0c3f8830b1b0a0a1c91e82069e8704a498c8c4086d300741588b9f258a141c46886511ef23d0c3a780fd0dda3cd41b48daf06de2ee45708c0917522fa481a8bf29e873de41588b9f1eda3d0a7bfc0d9167d3d0e00e91550a0e) (ReplayFast.packedGroup 6 0x3dc28e8155110633aa28ec50b051218640ca8207050e097c69884a98a3a2a320cac74f0672065424485c8851332cc42483dc84830b8c2b5874f0cee0e642ff8c731ade4aa4001832f2406330c25f85ce8127024c285849d0ad61d3c12081390e7623141448cc70dc2135c26c82bf0f3621040aa839d87e639c2144cf75073a05548608e70812714744b1408d842a090c24e874f09520b8c2a3808d0126130430c892d057a0ae44c19167277e38fc48e8289090e3ee44658643040d0a2607b892d0ad61d3c30c91671c7e0b8c089873b269216fc2d78eaf05120cb4465825111e612146408ac1194605241ea8a6e8513097c1a3805705124aec324491d963650342458fe11239260e049808d125a03dc2b580ff12060ae4171874f0982186439d86a5096e12bc2268b1b130621047dc84d70c7a190c27a876b0b5e081c1968d3b211e1d0c5c54983a69216bc757811313052c6e3a783c9269216fc69c8fe1163534e610393c9068d24b6171813b1259024e04682e3268603dc0898093073233ae0a0893c98673aac3aacf192171024e2b5874f02aa186439d84570d4a13c477f80931fd60cbc0d68755284a122c8824b1b9686247675c876a811b0b8c33b891d057a03dc2d08d170226023449e48df8e9e237c24585970b912506546912f148118de06b8b1a8a8f0854121849d0ad612a4171874f1282151c260861907b21cec15e80ff057219646d783d90e7e18642b5874f05be173c27486370c761dac1038b7304a2328c5c88e9f0d0e39325c8c3e71da52dce352929908c90b7e0d2833905be1194362c6a50d8a097a32cc2e30e9e213432c91310e0e4dfa260c155057a13022a3c74f0a8e2dca5c5d14b21361a1c8a04b7389e20f72560d13b22521a1c84b4a6f9d3e3c046fd8549182d260e617805f21c9250625486750cee177c24e874f123a250439f863112fa1cc4001814b21960cbc7a3497d8ad60ae49bf8fb912b7124c659494192821ab434283cf0d112506171856b0e9e059485480f7022603fc047893d945a30bc5588b1317ba017c03a810b1b7124762b585ff18e613c435744a9893a15ac3a781390e76090448e8841090e3dd426b84f50b7e0d241a280d7050612a248ec139118a1d3c2b5873b123a4d242df8349068a035c141829f220e0944a0d8155211a122c24290e90d0e24f248ec139118a1d3c2b5873b26860e740aa90f51df216fc0498fce873b18141c7839d057e21bc8d0821f114123163a7856b0e7619d433b897d02ca18042fb85bf057e0d241a286e10daa3b1c69c93c4848312743a78241075a151c3a3d0cf0e8e0fc41f28e648e8f39c41f390d48a8f0d6c1e1849309e244c2120c49d0e9e15ac09c873b0cea19dc0b290a90bfe18042a382bf10de468439f862d055210f411980ff0946023c4a38bb714de090456a465d984a162461e43e1985e162462343ad87c20eb2120c10b0481151e48e89411f2a39aa24ec49d0a5f14bc28e8c1e894743c48718687210d12762a184a305c61272251c5432031127662a8a2d185e2c4c0ce810b00be473c2a38e0c84870ba43a682430a16485438f91910da61b3c3808e6d0d6a197433981e30c06350c25d83ef07920a6605984a284871d34174849d0532090c38f87010e8d0b7617487010cfa24bc333874d0b9a4cd40d7900106922b0416e8cea8487127417488c5125e199c3a681391e921c0433e8b8b13b22df45c88b1f033a160c373830f0485231617487478d6a19765c589d916fa06748ae89828c4b1404870459597162b145be9391163d128e05091a31189127617485371ae639b214cc74d05d20a6490a871f23221b4c36a86d11ef2460a16ed37d27b60a9419487fd120e0b740ed84e901ee18948cf83c30c524f121d6ce7121de0f6c86f429985d216541d68c1d12be256c502819d00be1974380892f0cce2b047018237234650c41999113256239bc72784a3093a0a64739465d862a198c6148aef0bb21bd4354865d226a4e9c3a345958e9a0ba48008343234650c40698833035e4cd45c28e6f21da0f6c1f390dd18ce41f21d6c2e9075a1c0409c85950cfb04ec15384f926fd165638082e9125e199c5608b7326fa4f6c152832706521ff40ed80f70c4a467c68c82350b2a01c433e85b696e70ba4380874d15da330c9588b730146062427c834921b61cfc7dc83010b6e2e168e18f1696e733ac1958ef106912b063a682e916da443c5604b6da6fa0a941948d749583321c88043ad85d2198c1d691070ce6249c36786d5057e47fc2778ccf04b239021d6c66305d20eb415391a115771fc44abcde71d81198e174937d054a1c0c19383291aae359a1d6d21b087a330c1e483ac8a1f1b7c1b644f98bca179c68c43ad8a1e042c79f8f53075a13e2287cabb161a420c51f44f9a4ba2aaa10ac4f90e9e08542858b7b23ca0ba421e871f0e021ad4287915d1ebe0474739450f8a1e435c739450fa24a1aa42878c28842b13e410a8663173525265bf843d25e62b1a408c8fd0e0a4c6a3c8cbeb02162b8a331c4f9042a15045168c2f181a2394408879120320b8c589810b22050de6560810b16d9085687f821513b22b145be8b731b1e16245c24215a1fe1d3c6198215140a159c02f89491846198c1bc494985d23ebc8189005151608cc59f82191c850de61bc920f1a9d085687f82e9087a)))) (q (q (ReplayFast.packedGroup 6 0x2174404881314b20c447d644958d0e1d3c2e280130a521abc17491e50e3e1b4c36a86d10e02460c022810103c618043019005005644042e183c703360fbc24a4687802614a42e2868711272044913888382a23182408c2e923211a1e15e80130d0e19dc0f185c50a521abc5cb90050cea19dc2fd878d0c06079c0808c9b005618c44b183ef0b560cd41a0478d85c62042343c5c500260ba43a691e50e3e2c6c36986d50da21c048c18045020240c43019005005644048d1912d248e34947ab45c58026142c4c58540892b2e0c4eb8b7123a22c721e8c30f1e950e8697491ff0685085688e8eab26920f9c3ca914483eb0e8425d835b07b9004e0fa8faf042a1c245bd81510a82004c35783d126fa17142c883d1042a0544384854116f6004c0fa8faf26fa1714522878d110608cc2ca8495213117166d781f920e516460b29378892b16441ee873f227e1a1c1ad8495229116462c88b6f227e1a1c8a441f58b8a004c10a87090a822dec357889326fa03bc0fa839f086615b422b8288912717143a782150e1215045bd86af03ea01241cf83a522ce250a0fac2150e1215040a88b7b0026447475581f5112603ba0fac2e303e9171610a870916f605442a080131d560f449be80ef0dda171488e8893a6920f9c8a2884110d700ac00c81008b8b1c2c42f880906de4a242e2843d09ce33147c148499d5644741f391451d2a44b494e8feb0b6b04647c1459d87ce21048a243d1857a07d600982150e122dec2a0814782a243d2009c2151e0e1c242a08b7b0d5e0f440b281f5002619d47d781510dca1bb43858861028e0a9c9bc90cb28121a4494580e5020200642da81ad1b1208bc05984bf07860fbc2ce8ec90ef916d638490cb0e721d3c2e785c90c6e15e49c68346828f08540a8870916f6004c17186ed0e16218478385410d5e0f440b2874f03ea19d42ef8faf0dca16d495981470bfe1cec2aa8ca10ef9051e95987090dda150486587391092066c76a870916f6054438588670f1e217c40488612522051a424c74f0b9e172431b93bf091237e41a345b5a8421a84639936b243a4d0c78f8f8887a3004c1e8832f042a3c1c384867503ea21247d787f3045e320417191a316f6165435d85b50e1244b45bd854107de1cfc02f83d287a3085478387090cea004c0fa88491f5e0f444358883854e4a2c023897090d708543848b7b00260f44783867503ea21242dac1510e22217c404836f0b6a1c9c27391228b6b1c441b786e51412217c404886109ce16d23bcc2b91df916d64e1877c87a3085438481f51e0e345c91490cb0e6a1a4433a801310923ebc5bd854102a222f443582a72516274c0728101007e0f44117827f0b690f46171843d0e22217440987bf0dda12ec6408315065a152c7078edd07a20fbc3bc873f12ba2982435c70916f605449148ca1117921262ef94210f1b0dbc35082e3042a1c242a08b7b0d5e1e3441e887304960984021884912e23e6a424cfe50e122dec0a8871110be20744048a0909ce44447888ad713d91e363508faf0f1a011c080802b01ca46b4449845f065a092a3c6d36b08be15da0fac2bd0025051e372877d132e270c4e090b3162d004e10a8f070e1219d42ef854116f61abc58d9031102240140a382bf10aa004c37086d50032011c86587350e7207d488b85cf035a32cc441943d19860f0c66541f5857e1b5437086af03ea50f46cd8dba83eb21247e54147842a3c1c38486750bbe15045bd86af1022051c0fa874f068647fc384854116f636ea0fac78d028e08547838faf0e1219d42ef854116f61abc40887f303ea36ea3f9c09f0fe51e363c68214866b330c74a92010985051e10a8f0703ce40c480287090cea177c2a08b7b0d5e20449de85ab15821d3c0b283350666034c0d2829f10d6051c05980951f4a18c464d43358d5e0cd41a24ac190921e323f9c0af035d1e36384854116363f2a19ac811066a44022c9c4bb0b26346a2a5cec91905024e30c87070d6a0d941ec854b0d4a11340498ca307aa2b021e0c78d0fe60f0435d4b8b81660a1498b4b1b887a0a9464a4a6f8bca1924905836c8c970d943254983849a4c722e6c1e9053e00b405085cd262d258e8d1912d07860fba48ec2a5118b1c1416c8329054a1c146b34883994e0a7a424c0d310474dbc0d74013857e1b5436d86e10bbe215481880130032011c4208cbb1a2e1cd431b8349068624249e246638c620d961b2919f1f7113ee15284fb06ca467a321c51516fe2dd463d8b8c8b5719dc0f18ab90c6e02cc41981650a822dec357451d8c6e16fc1a444ed9c3e38ac6de8e131c46387430e8818895312a471b44c185224ab2254ce31079e38ca24ec74d0cc60ccc88043f387e60f9c1ed905c87e716ac83243df9b8a37241e78dc687a7392475686871d350b7e04983df07a60b7a1ecc4ed07b10f7e7228e8d0d0e3a0a16fce8f1d321a1c72341f787ce0f547b940939d3e39343438eb0811b0854121849d0e9e15ac046850b01260b8c28e84c1198e1b6426b82bd0e760f7c0fb82df10820fa61f98ea285bf1d3c2e78cb319ce0b7a1efc50b0ad60af407f8cc709ae1b7436982e30cea19dca048d171a1a151c4208637277e0f7c254882311be4f421efc50b07d20f7c61f820b2041151e66386dd0db21b4c4be83ee8a3b142c171843d0ad609041449343057a) (q (ReplayFast.packedGroup 6 0x1f0c6df87648b17177c31a863307de026c35786e30eca04ec6df85c28a5f004c07f85ad0cee0d5472040e7860216b405180131ac6039c02482dd0a37077c1e0c38f1a310b7633b81e906aa00b45c585cc81cf004c0518d6309f249dc18085ad078203fc073863705ba077c3b291b287830c0400980a30b5a49dc07f80e70c6e0b740ef82bb01ee0f041f7809b13810f0639f814b0cc50b760aa867703d20d5416e83d9005a37a42e640e78ae21f0c36986dd09ae471434f867706aa4b1a051c01301464df415f86db0552039c0fc83c10e9e15ac854867320390f0615f82a926fa468410f8d190782485433a84cd042a2e1c44e838b09760f721e0d1070a8619cc48b40e78026028c07f82bf05521b6c8d0937d01ce1d3c2b591672152146c29b8ccd03960f041a48b8f04bd0f0636f86d505361d841e092c681cf004c05180ff057e039c39c86a10d460c0428dc6e126fa485427a86771b9a3942180c54304871c24009824311d9039e15f82a90daa1b6c37091a126d6039c130830128221fcc1a040e7857e0aa407f806b1a321b7c36d937d05360a743b093e901ce0f0465782638b1619da051c01304c6028c0f186730d16195430c8cc904b250f48fd8e4089f71cfc1ec42638146076c0f180130ce613ec0388d1906ba08542a182631f0a096488c44fb8146076c0f180130ce6146c2978811042a195444e884907ba12ec35184fa9093026c35a91490ccb45745cb452f8026150c131891b1f0a50f40c48985190d085640886550429098e2a182630d9e249a28dc01303c6028c33981db04b2052c13188110caa085444e84fb09760f7404d8bd4842b0b74055821485bb026c5bc858d228d098e4e985428147004c051873f04c607840ed80711a3200ac1ae8765198e14dc3a781e3199a055430c8cc911d20964a1e83a126b60a4453742638146004c0ed80711a320d7416e927704c50b7600981db03c201c468c835d0eca0b742a1852f12361cc4a1e81890e72199216ec4f50f86025439b91a30691098e14e829b04b2076c0f080710eca13e439f81e305763464905826309760b748c186450c921c1497442dd8832150c2778ccf0e821a14356813f079e2de439e42638ae24c1a051c0a303c2076c0f1801304c6146c39887350d4650f41a48dcd27720e8c3b288e906b60e8416e84f10b5a19dc324890905224ae489842dd8146098c28d873500261cc40f081e30d464ee40ed8dcd0eca23a41d082dd0b5a19dc72042dd8146098c28d86a30e6a004c39881e103c64ee40ed8dcd0eca23a41d083a306b613e42a182dd23e5146e0ed80130a361d3c664834906864b6c035921d0716346228dc1db03c6004c29785ad0cee055422a86190b5a07840ed81e3057613ec6b483a30e0a0d6c1ee80ef0136252227dc4f30a35098e05181e103b6078c00982630e621cd439c82550d4650f41a481890cca03dc15d84fb1fee331c6a486770cfb1b4c26b876506ca467c05291be89f7004ca1e87350692062439885370b7e19dc0aa898501ee13a415d84fb0e8e2e1a27dc91d0e0a23a427d863907b23e5c490466583c2076c0d7809909f21d9415d84f50dc61c042a142638146076c00982630e9e15ac664834906861d7436c92db240e4d2c66386650b7e118a131c0a303c2076c009852f04c601ac3b284f50f861cdc7b6426383c616b433b81550c320aec07b81e103b6098c03787651a260a1c72045ad8e9a23ba297c0130a861d3448d870106861fcc8d181890f8a098c96d867d2695137e009912d0976246c2b893670a86137a051c1e103b6078c009824d04b20a6c14e927713ae24bc0aa86191992150c051845504b209340f081e309e60aec7428469190235a41d1870506b6248a22ac4bb08aa146e1c5851b1a31028e009892f0a86055430c927713da12ec051843d1f96110c19985ad1902185c42480aba5de14ba051c013054a1ff407b8d19233e028c6bf80aa93db15c423549d7802609640f186770e9a1c0438f814b13a713bc66749c18b1a250a456d051023a3cba30bcabf162a270445646138c26185430b90e08c27412c3099056938743bc86a84471df127065b1858916c1086e25f93bf0436122c324498b9dd642b440c90b092c705544a9495d8c66224a4add04b07b6413a4a1cb7921e5248e1ee8b8692370ba43a683488b6b3fac2da8eaa87e3447488a83f11d0d245e17488fba7ee249a45bcd3f170d22563b08d1f068d224e44990031c4a08148084893a0863a947fd488380be442a3c6c3c312b6468a343c6d51c1117ee82290b48b23164471c45c5808a467437189230bc207a22e1c921122e23ec45b88951d9a246a2c8d06107ce41b2294c5151a7d12a68628f5b0586414a24ac27304f609e484843f387e612a2009c0130b8a14a424a921526fa3ebc44189530026171424a921511064df429486af0cee23b42c885c302ca4acc4f785290e22217c4048a591f6e0c446d245c38a521c4443387d910be202470386770b863edc8658d170d222964188865a8b23171424a92150cee19d42ef80130a521abca1085910b8a125490a86770cea177ca10801311da220c294871110be219c40487d90b87381c1b784e71f6e2f9c95b8bfa892b004c29485c511261a1c2e280130a521abc32884950cee19d40f185fb02ca1e3447692b313de14a438888bd10be) (ReplayFast.packedGroup 6 0x3dc08980971b5e090c10d82b902aa186415880ff11f21b8c37587c30a16023438588650f6a02ec3518d1908aa126c226836d0756017c1fa424382aa03bc5638b7f02163cac6a3820b04023d343b08f3a8437025c02c82e903ee36bc0aa8619002624b415882e301ee044c0cf850b0a86090c3a7856b06721d8419688730d2203fc15c8d1911f2192c37582dd04a20a6c14e808d190229bc10d870b0756172c42e857910260c0418f82cd04e62e448319024863f3a041bb8e27156a140c55943018a161c2c42f881d1e290b766d786a4859b407c82d82011cf90b0e2b48c7884e737ac1618e3c833f004c27a8739033d090e02c8013125a0ac404b805905d207dc6d781550c32004c17182b9033e1cd439c84f50486225410342438a8636bc0aa86190b7e0f640f7c63b040d06ce18b82a30df1067e02c82e9002602ec663809b0976090a05dc05905d2004c2a184ef18e5025e00981f701ee016449682e905c6194433b8675219617ac20094090bee1cc439a873901fe0ae468c87650cc60d2c27a86e306da142c2a186eb0c66025c56280bb06720cb431b92e30b9632042bc8b9b026b33bc58f40bb89ea18441ba8b9b0a86142c05d8b9b158a142c089832f026a066c56284dd0e16219c3c78127006e0e0c3f09235079615cc1da4135826a38c473a82c31bbd04d609a819f1e8a0814798419f85863fd4105903e826b04d482c409780b20ba433a8013125a19dc0fb90cb0e720ae439885f701fe1d9437186330dd613d42a1850b01ee198c68c836d0c560d2c2009409011e1cd434886110bd61944171811309ba023438588670f1e0dd404b80bb033616cc0cf8215024d067e197805f1cea3a243a18e8c826b081485340bb868e172c18a85790edd025e04b83f30b32487c19c832d25c6172c24a8d8d1b6a04d413983df09da0ee47e081b301760b3416181ef0f4a1ea43c5879326220e140cf93a3063d0b3673b83cf1cf109ce1ea83e702323f7209ac27307be39d46fb8e4509da0ee47e080dd029e04d2139c1191fa508561ea83ca83ef0af402c40a59cf60a7a046c08d11d9028e55f8b65162a27445b084d516c5016602c937d0026028c00d82bf03ee1934052856b0db631cc1548d1907161a920fbc059042a07dc76742158146029402c937d2342004c15f86e1198e085429b86df0db615ac3a7910110fe09cc30584de84e7028c052805926fa1d3c8d09101035a0a7c14280b300260afc3708cc70b660ccc36d887f042a14dc15482330cee100404a827316ce185c4a384a284e7028c052805926fa1d3c8d0910100260afc3708cc70a6e19dc20086510db621fc285856b18e61a4421e8ca11d2222f449e42158e9e16fc88041f7814a016415f86e10db61b549be874f277a366c1a141c392b638ba0dbc78d0b9d025e7b381f704290166051801300b2025c00d851b0146025c00980a500b20124278874f074207a415d84eb0386460c34581550c32467438382dd1c81025e02c8013014a15ac07b80970c0618141c7879b18e6234430c40978026028c052805909e21d3c8f286770ad625149168155123a186444e86b518e6115c1ee827280b3004c052874f014603dc1808059198e135c04b801b0f3606da00dc13b003506de66384d70da61b743a7871f0ad61b6463980970e2e0e8496383c701fe07a40aa8f7709be1a9401284b7095e324c1ce8b86812f1d3c66386d309ae1b7436c856b057603dc07f93cb084206f4194919f0b2e1ddc0b281e880b306dc00982cd012e02942b584e90a6e028c3a7830105760e8426f81df00b21d1c27d861918e617f49984059814602943a7852f002615ac26f80590bbe181c39886e30e8e151431e858b24160a1414883428b170db468c8d631c8115169ad8b671f2e128c4a3815116d514be1178233013e02bc05988c089bf055430c8c730d4a119439f83d9074703bc5cd42cd812e004c05284e90a6e028c3a782bb036e0b341d184df0a5e0f2405980a1053e3902297c6b507b2199487e84fb82a22e6a26fd1fb1abe0d0a1d1c5df1a221cc430342cd8a6e3764916891d078e1ad41ec82738cca19ba0dbc0a3059a029204bc013014a14dc051874f0ad60c0407b82cd074610f42de81df0c020e843ae8c7326ae006c0a4910119ca043434286ad0c3619e404b8683000a34642d99259007602fc3a980dd04e606dc1a5875e874719dc2f586010cea31cc308891d0d0a1ab430d88190c6a1a22180d27725850b363a785bf06920d141418ab8814b004c05282bf0552028c9be91a10036346416684f106b619341c59215170e12eca2142cd814a0c0490a801301360afc37087c3097646849be88b68487432c0aa83f11d560f9c8a2421591aa3782073c58d07de250a055c0490745029618080130486026c35780ab014619d4052889d01ce077c4f0838f097634641ee813b0b85039e04d8bd4814b085407f82bb03be029416680e6814b05ac8d986d30eca4f2c0528d5688ab13ec5b940e792263462055c013060216b404d80a301ce02ac30281df0c060e3c1cc84551a32029c09d83c307ba170a055c5ad1249026e055809a81cf039c18080a3002603fc07b82bb0a5e077c2ef84df0c0e46cc398867c89bf0c0405180e70a5e077c00980ff0b9a023c15d80f70b5a180426f858b0a8a0fbc04d8dba8a8b1cfc2a286628b9b))) (q (ReplayFast.packedGroup 6 0x1c07e8b7b097619dc049c073173603bc00e82e321e901ce1f8807307ca0f9c75540739d420fac8a2405994aa036452b4013865a50aa003c05905d20b8c04980070026077c1d14013812e01cc003801300b20b8c049802902260aa417484f1014605540778ac716fe042c7958d471952082c08f821a814713ac0148113002e488c1cc85e30c12023c39886e30dd613ec5cb8ac50146276c5bf8b6b14ba042c55440a38dca067c386409780e6024c154805905d2004c33b867503be17fc2fc84eb09e613c40ca809b0d5e025c3714073800e024c02c8073057a016417180290226005c49682e9120605545c380ef158e2e4c5bf810b1e56075483b8a5c80e7001c009805905c6024c0148113055200b400b82e90cee19d40ef94090802178c686860d0e722e5c0db84f50c5e1b4c051809b127207aca0c93bf0c6e03c409a81c5061607bc5638b7f14ba042c03941ef906a265c5628b6914b627644c78b7c83d701641748013013619dc2f181df0c1a1ce427a84010c5e1cd433a94091c0a194417191310b9e403c9aa8ac517361bcc51e89971069028e049805905d219dc2f181df0c1a1ce400981b709ea1b4c0168401000e19d4a0480171a1a0aa40519419277e12ec31b8135038a3b7452d4135839e237c32740a3812600b4009805905d219dc0ef8401036e10d4003862f0bc6183439c84f505c619d4a048b97002e34342f58029022604d40f58339065a07bc64080a312c225320f7d35904fe3e6c14f809d01e107ae3088893038a18d41478cad07a6082c4c590b4826b016417486770bc6077c3068739002613d436987350e62005c686867528120aa4171897d2262173c88b8579201e0ce40d6935503d6071476e8b9b026a28c20f5c1cf0022193a0dbc05905d2001c33a80930cee077ca0480130802178c30687311c0a1944154850b26fe1bac5cd862f0a95067e42f8b6913b23b249f9408d862240a2003c059057a004c02c809305d2001c27984f1036e07ac046883102aa115c30c843310e6026c619408d800e07ac0db8013012613c491183990c6e02340cf8533186507ae0db801300b2024c00384f109e613ac15482e905120f7404d889d0d5e18ec0f5815520e507ae04982a9000e004c02c802d09e206dc1ee889d09d60ba4279828901361abc31d83c3014202cc911829f040d06de00980590126001c27884f309d60ba433b86750bfe065404d8126832b0ba41204127855200a400b892d0d5e223c04bc87312b9001e049802d0052005c02c892d05d2004c003890302aa025c05d809b07d215ac420874f036e0f7205dd11d269216747554097800e01641748093002e24b4014890302aa1864009802d05c60aa42a184e901761d3c04b808d024e0f1c16e85bf0b5e34e4757832d1fc22d0c0ca41278d46142c30c80170052240c0d8802d0dda1c2c43288670f5a1e3c0f7845d1082113425b84af042a07ac0e286391926052402f81271d16373c72682df1bf6088410941ef87b211540f742158bce192468081ce812f001c02c82e90126005c49680291206055430c802d0a861d3c1718097078e0b742df85af277e3abc69c832d1fc223cc0cac31f0599025e003805905d2024c00b892d0052240c0aa8619002602ec274850b0552179c9bf86eb012e07ac0e2863b07b238fc352825f011a0a4c38588650f5a017c109409781260aa4003805905d2005c49680291206055430c85e7005a02ec0e7820704a209fc14f863701420f0c1ec4007812600b400b805905d20b8c00986770cea5024200808f011a001c21a8097038a0a3c299805f1d0e39241e98e9b1b963d8c712409780b20ba486587390026001c27a8093005a19dc2008675281217dc15481cf012e21041e185470166028414f809b1125025e36983ef0c9e4efc46f84ba800f01641748677011a004c2008093002e19d4a04808f21961ce439a87310c2217dc2f58651005a0b8c0148113055206c4285854309d24dfc31586eb0c6618c438581cf10ca1ed40038339065a18dc9ac85cb1b1a3e6a003c50b012e126c2df85af24120d1c90d830305d6017c1fb83f5069a2c640ca8def1c76001c71a41959c4211e40ca8df1000e39720caccf303fe09b46de8ded1f8239fa04bc3f3012e0f2c10a820507b642aa04bc3f307be13b40ff8e591ca6206472a409380b2024c0ca82bd012d086e78d83391e99025e0098059012e24b417482e301ee044c35c8242832b016415e819483ef2d4c5838d711845065600980ff0436004c02c892d01ee024c04b82e903ee055430c82e3005e0d6c1c583dd268612ec27981950d8a31ca10dc01309e2024a0fbc01300b2024c49683c0833f05440464097925a0ba41e086768127016449682e905c6004c0fb80f70226025c1398243012e01641748013125a07dc07b827302aa1864171821b03f20ac40cf82b90f8603fc05d850b0a861a8c0468aeb0e16217c41b820725c6024c62e8aad1fce31620cfc09700b20ba4009892d03ee03dc13981550c320b8c10d81f90562067c2a182dd277e1e542d78eaf060223cc1968f81063f1d0c3b5430183f2081a16ec05900260ae4174865907b109ce07f89028437004c02c892d03ee0ac404b82e301ee044c1748daf02aa1864121821b05721f0c2a1874f04e6081c44a863b0b7e0f62139c01300b224b417182e903ee) (q (ReplayFast.packedGroup 6 0x3da44e7409b944630f45aa8f0f1611025e84a8ca11905024e0d5812d00fe1c945ff82f7098249ca03fc17102e60434909867880e703cc07c82b911c61b8a02fcfb304023ef202cc8592695012627a87390c19004e7ed8e8b02323dc2006c00700260ba4006874d009203f429e8cab015a24fc079805900be078c68d92bf0cce127202fc007001a004c02482e901fa14f407c805901e632ac0568283127e017c38183291136405c5b6405f800e0034009804905d203f429e8059195602b4141917d000e003400980490e9a0ba407e853d01f20164056843d0aea32ac14182bb01e624fc0d5816d031e4abc44d91670b96213c02f892f109a0eb43328be080bf1c4c42885c519ce119202cc2e9195602b4141893f26fa35448d0802d2696041c98191c1053d012600380130e9a0ba40068049035615bc0568cab0506017c02c81e300e5016607c937d00b1017e003801305d20124056893f001a03cc07c807f26fa0a947c28d0300be23e4339407f800e03e4009800d00920ba465580ad050615bc0d5874d00b2340c0b6818f25360964039c51d0149017e29b874d0e2632ac056856f035605b40c792af25361b8c12c8dd909b501661748cab015a06ac8d082bf0db632dc68293031b090126003800d01fa14f2009c007001a03f42a0400d800e0034174874d232248548f2871f087a1b3c00986010146333a009c00d05d216b43399190801b001c03980130aea017c482800d071a3704453400d800e01cc02f80fd120a026c357805900920e94013802b06be00344748bd4801b016403980070026017c07e8905013610f402483a506b600347e5815f00fe2e1c9f6925280ff16345c2913280bf0af402cc007002615d4006805f120a03cc02c8dc11121017e0038073001a004c49680590d3e0e6a02cc00701fa2dec039800d02ea4df44b1401380be001c039801301fa003402c804916f61abc302930903ea051a02fc2bd00b3001c02c93531fc6122404b4059800e01cc07e937d16f6003407e930f01f207d45cd815112a5004e07e839e801b01cc003800d120a004c2ba86770c060e346e08d508027003400380730cee180c02380fd235a4c3c455937d022646842ff890501361abc7e58169171e21dc12582331dba004c5cd805914a5004e04d865100bd003600380730cee03f45bd80130cea001c2ff86af261215d441e860310e6495c496838d0042012c0d882e3087a170419e85f901fa17ac0a68fb3126a003403f8cbd08b2058c93d8db5024e024c1438635051e487c05d9121041639241e9878504723ada05dc20b1d41024e36980ef1b6e0b3c327400d80720914006814303b101fe761902f1dad004e03986770bfe001c07e8b7b0d5e180c33a91ad0026024c19d807e8127001c17181130d5e4c2439d81690329004e003867701fa01cc5bd86030cea004c19d86af00ff03e415c895d10f1017e02f87111281017e42f880914b2017c449828f07a5004e003867701fa2dec35780730bfe1cec1719309261e19d430182b91f9a05a431588950b1a017c009888280e7001c07e807f16f6024c09a82e301e624142c9807302d6181c9fa873525da02ea0b5c5df02d502ee03f813526fa078c049800701fa2dec171890501e6164c0398e050176190a09ac07f0126001c07e8b7b026a2414765801b114e00ac2c98073028f051c5cd4135800e01fc049892d057a182c073c5e30bc20082049c00701fa2dec03f809326fa0b8c0f1860101e619d448e80e7026a33fc088937105a104d638282e31afa0cdc7e540e785c61abc0038cf70e760ca448380a382d23f2a049c00701fa024c7f185150146067c39a813527fe1cfc073419f800e03f40498fe30a2a1abc03f85c1026b04d400380fd01263f8c97680a3087a145432890d11eb22524875837915861c2c7e5885f171e202477b8ee5088e2d8209ac0070146024c07e8fe30a51028e5d6807f000e03f40498fe30a2a1abc05181352152001c7f1804b0b2906562c68b791fd23aa209ac73922e1028e03f86750bbe001c07e80931fc6145435783ef0c6a18c405190a90e76012c30080ef81e603e415c8fb906ca02cc11881ce814703f428a867507de18d42c886310c5a1abc39c90cb03c60adc0258fb9016602840588493053e0caca1582050bf5024e03f800701fa024c9a9848916f61abc0b28097a77e165c9a94093800e03f428a86af097615d403f869f1b823a5404993db05c603cc33a811111d250bc9cb8fca8127001c07e84bb00fe1a7c8b8800709761a7c2ba8dc11d9632ec45385ab00960cd4051834102ce11aa03fc677000e03f404b874f0a2a01fc04940bb803a43d203fc00701fa025c3a785150cee1cd439b807f2692126c05d82e302aa3e7205dc51501de2dfc5c68ac716ea13242af85830a5901fe25d873f090e11ac03f84c281473a5425d802b27c610b48fa919a812f001c07e8b7b0d5e025c2ba9175014606ac49f890526a63f8c244845d096e19dc0aa816d057a0644619932f20e5028e04b800701fa2dec9298677014601cc5c380bb26f9028e05180bb8cee001c04b925301fa2dec3578575230e05546ec80bb170e212406bc2e3245a2472051c097000e03f45bd867724a64df45c39349090e20cc0aa8c32812f001c07e8b7b012e06ac9a98fe3091212fc33b815501ae3aac7a38754812f) (ReplayFast.packedGroup 6 0x3b54959902882634df409842338cea182a098c131054e08cc1d642998e12247c8cb87bb17c908ce09891a1054e1c9400d870902a203dc07f800d11c60e54613860d0e6a1ce4383937f06f241c41158233062a0c9419783f3170a4102119c4db1f3504c600d870902a2001c200800d258a135436b8165026211646608ad91b4a4b4c58741318dda1c3443287cf0262063c1198869044108ce4e48b95191d08863dd8b5a831f1bb4386885f0f8e3bca098c21b1b5a2cca04dc52b0265012634c869b146500562bf9092800f012400a80070146300c2c08af70f121f4c09880a30b02026a098c9cf166a23945a04007802a012400382a90dc200344d98581014604c4373839c82634a143c487d90136273c5a08b51011f146495b40158092005457b8b990146001c154800d08264b541198eb90d6a08845ae8b13062e21f200ac015000d0126024808f07a9025e4348a32811f023c0038049001a1b8415489b30dda03fc7a0870d012e21748ac813108b20c3c18689a127c22672098caa50dda0b3a047c00700920aa40fc82b90ce24072024c0070746005636f82ab05520034445860d0e6a182c370804904720ae468c8403053202541b64007800e04c41d48015011e038c1638015011e038c96a800d01ca2bdc051802b059219a46d7836f086a063c1d283b487530e8c098c0f7000f04c41e183db2786044c0808007058f0b1c2c08c0315ee028c396876d07ca090427b83a907b230921f2cbeb17722b8a003d323000d0f6e1e181310202003479e83d59daa2a946508f351b490f4e3738c5a859f42541674097954a10b45a98661012d0f0e08993c307a60f54051858101360b1e55e89cf16aa2d045288b290216075403a8eb48137115404d8a23142626fc50389eb0dce0c5c8e9409b9732026c37387810f7e0b1c5788f4b15f50b1e151831718320f0c163409b81362c2461e865d0d820c5c09787ca87ab0f4c6508aa51d221bb451e866103ed0f4e098800d184e0afa1d1d2b30dda054476a823b994228f209aca07168208ec5784131826a04c4552826d0372328432d83e4826b04c438382c901fe238c00683950c1a1cc439a86e307b61d946db823126b2486c1e9413187460034275810110d6011c8c987070ce206e440b86190a161b8c2e8813503722a94376870b0262217c41b880907aa17ca275c3a30ad619c40dc861909bf1a9463943a387460b2616483e487471d3c0068b2d0a6a47e442d8ca107461bb47488a3c863b1bc418e426da50609b40ea8a6284971a847d7824b19c24d2c13f863e84973ebc12584df0cbe4d2c85b44df84c2097c350803f1fd90bee6a182fb1b7e237226ac69f09aa18221eec3dd25f9136e7608e01013a36a226ad0810ce913363d3916489830a9c14740f1a51608bc07844bf97d2042c57044b78dfa511454344af9fce29d218fc31f1179128e6d1867509990c7e18f8a3c893b14c44f84495969e424c4e6446b97ae1a6462b445d969e2c9c5a9815b166511664d6830d1f85050682f86750281115e0f68b4687b30f645f5445588aa284c2ad89ea88ab15a42ae8bc2889b19a49c4442d8a623b82210cb4f061e286a209cf3d0cd22e22206c151160a2b7c57f815b15a10fde385885f10123b946ca8c1487eb07e47ec939487df14c41f743b98772402a1f9c7970b9d0fc615f81db1a310fbe28f89fc8263271c6f18bd3180230ec5538a2116a601d409843eb891a10321f4ca8d00ea2eda1f2c0a307450f7e7fe89750ac226621cec39d187a2d540978a2287bb14c428f8a8287b73f840fd828d07a50f661bd8bb687ab050c1e781d51b2a29f21e9c7f3068d0b264ee824102a22bac385885f10ba202440e87bf05920f3c6ca8c0905bf107c5d442c995d60f3c1648d9517d10b2626882df0aa604bc4de82c9144d0f3e60a8bf3216628421e5cc53142909b6942826d250504c60978130878f31843498c5a8787042c60b43c19b0e11aa1dcd2ab2891088637482211aa90ed69348cb8820f041c5ee43ad9f5e0a3a1d2c6e917ea302c3c88bab083e33521d1cc6117ba2c4c6178ab1145a3a44623898f16b90e865c78e3f0b9d0e766258c9718790e6e8e2803f2026021c23180a123550e663fd8766871714fc7a143859dca37f21bcc0f701fe00bc3fd836886ef1b0c0cf43658ba618821afd01308c50d6e5e385670ab2284216ec2dd0ace157453943418d9a118a19bc51f15c90cd628b85110a462ce218fc6ef0de63bd2180c2b10dc50b7e2708b3285bb266c2ac899e85a345ec8c242cf9a5225d2166c5a30b0a24c215bc6990d362992147d28b045e3b02144c391275108be057822f214509ce1bd9199287d09b69208bbc848747546ce870c84833cd4953423981fe06da110cc0b226e2cd210dd1251811085636986d106d9084e370850e83df07bc62d41f58bca3e620ecc1d90d321a6c52f41ef8d322f720f5d3eb04c1076653b869d1745073e88f8bf50aba27ea0e2c8d3043224520dbc7651365067e3738838832b34243db8306831f27ec59a8a7f17562fd43c88075025e3aca0bacab1062228b20b9ceb921f505c66d5834082d73ae45404147877a1fec20941439802365461d413597ba316c62f87991819049e4fa831114f1041e1bd8c0c817704f405d40ef9ce23f3c08c8f5c81770c947cd40a59aa2076c01040a39d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x45b43648ed5101214ac270408999fa0a6400d885d102601740b08adb03ae02242858be322c62fba0ebcf39182240a20b0c05d1b320582044c089062e06ea0b0c01b19fa217c404829902c20174814830d0376142c1c241bb801a02247f19353062a122425c8b5317fe02ec095416199fa217c404805d182240a41888f04820b33f442f8809020a29f40dd8a330a56075c5308d7102c2290a0ecc6ff14c1075e4cc88e514c106ee3768a710265041602e8a7714ce15949d78a8482070dec2fa404980ba1c240dc810300921bb402e870919fa217c41b801b01fa001c1538aa5020a06ec3d18fe703aa45b4364826d154631e44638a0e837703f467e88670fb221748ac885f108a06ec54d89a5011e2a1a0ddc2a71a0e2a744d3808f15110416552928320522a9c1888a20820701242b5805d0e12025e07e801b000e1a943ae404980ba1c240dc8cfd10be20dc0dd805d0e12012481984af1a81012637681bb19fa217c41b81050092301c7f38a7c8093006c00683cd0092053467e885f00ba2a94125837d06e62e8467e885f24a2025c175880909c20c7c36484cf22da07540e988bb11721d441894097906e025c0818a6917022c8a04bcfe7012e290a082c05d19fa217c4048142809333f442f805d0e12001c9148faf054e07e40ca93c3009212748198c7914e901269148cfd10ce1f6443287cf10be20dc02e821d0092076418f824b024e174c93e8fe724820b347c68a3514be22fc0eb81d3033a44d41b885a71dda1ac42508104809348a467e88670fb221743df88650f9e217c404805d09c2494427386c90d9601248b681d514ca3e34519824314d10126914805d056e1a6c02485ef1f1a29a489a81ed1db23c740ce86b10ca6119c2d3421d843a2fdc0ec89f31e723ff210ed22919fa217c40484e1275e139c36486cb06a2087418f8f6b143e33f443387d9059a21743df88650f9e217c372832527ce228c44f89b9226a07b43588623058a0ec43a192fb098a22348da432599fa21743df88650f9e268c1218a3a843b33f443387d910ba1efc43287cf043a27945e78acf178a090e0f6913510a6424a10ec69d088a268c7818a98840f15e408584c9063906ee3a7805d0e12081c0d5856f0ce2090c0dd821d065a1a9488d8c72843b468488042078036003410e805d0e12001c7d781f910d619c4103937103760c6409584b908210a6602e8aa484872ffc9e4820684670a441a3421d8e1201743838243043a397c1b786ed009606e4552870b0532092c42f421d843a0e7c0d58bbb052e0e9c6ae823306c234740c891f5054e0e62125c24b1af6040a14cc70903722a9416a8da508ba0c34553424b906e32d484485f503aa29e2121c05d10d60e9a03dc0bf00f504c601f8130846b1a74814418d99e22f446b0818c846706ac2b78c68831b063416b422ba69a000a06fc1ab01bd063e1ca818e84430c5c9b4418f8cd236ba0a9c5331da1024e13d8f6e80bb1c2402e896f00e603f445780e72842003420484071fc6397c03980fd0e1201744b780e728424df4006844d115e10246d180f305721abc049413183d6197c04f823480e701740a880730b4250842ef937d026233f443287cf053104c602e86a100e6168476594210dae1b7c0a9822b0aaa05442ef818f044204c2115c873107a099c7fc8306831f0174039815119fa21943e7885f108a508436f815326fa1a842ef86d70ba2168463981650aaa41c410b818f04431bb41fb418f84364eec3468adf226a30120a9c05d00e650842f186df0d42177c36886d70b424dac01f8971049605948aa815100ba01cc2d086a128421b442ef86df0bc61b5c9b5803f12e2092c0b2813126fa1bb4121885f10123654a1b8f55092a33bc53d8b0e8263086c5ef8f5480e70174350896f02a20dbc006905f089a368c1cb8393071222844b8818f0e4a0c1c9aa8ed5062a0cb441e826708b601cc2858cfd2082106c098885f0af2086c40485c70a4620540a9418f80ba003482f8faf0d420e5c1c981eb26d6385c11a41318bbe1c2476a824100e71c4442f880909ce086c20d405d8262017409d80e700e6182c0c78151026203f402e813b01ce1c24039860b0c1a1cd439c823304424684295822a8443012c05d8221059f4d4c2058cd28457012c10d8f55083615e418a8f9b02be172c21b85c880e70174039805d0262012c0a8800d01762eec110c5790b2e06ec6768bfe80e7142c09880f3027603e400680bb0712222c025856f0e9e06ac7f183f3097212c41158c9280bb4df402e80731b5e063e334800c80e7017409880fd0e1205440068241258a0dbc37680730e16217c3e385ed0dda1c2c42f87c70b6215942648acb14c22ecc17c8b2080e71bb4385885f0f8e202427385ec80bb4df409880fd0e12006c07384d51e6a017409880fd02a2183439a8073031e2e840d582b92201063e95986ed0e16219442e87cf0f7e22f472d818f061a0c5c25b418f84422d62039c13100ba03f430682bf0dda0544385885f10121f1c2f687310e12225c383877880bb4df409880fd1e6a04c400d800d0712229c1c986ed06de03f40a8870b10be1f1c40485ed221a063c5dd931f00ba0544384813101fa003400d8389114e1bb4385885f0f8e17b4404836f09c6131c383807281271c1c1cc405d80ba024a164cd6126490b1e9598da48557) (q (ReplayFast.packedGroup 6 0x5467e885f0d261b9c04b82af0375025e7b089bc802b1d3c8b48db0801f048c15b805f19fa217c41b91650dda34b401e884518fa1a8c2ea8693101210e404b81430e4a0a9c21990711412455410b868d18ea1aac1a7800f17e600545fe400f89c23654267896b084a074c007414399fa217c34986e7028506ee3c193a5037610820a1c35b274a050a04bc123056e017c67e885f0d46175440489bd13f2025c4e6872508662844a298a1a812f27e437682a3012e281202fc2b719fa219c3ec8123058a0b3410e82a72546017c00a82d480bf017c61a42d5811e304a166c00d0d461bb42b6874f22ce45a43ae87571faa310c097870f16610b1615b8cfd10ba204c09189bb058a2864501932b141d0b16351856d0eba272c6b88a02856f33f442f82c5056e17ac8ec86e7152a17742ae8cfd149e0a9c8428a8a858b1bb43d182b719fa217c63c855d18850ade4d492f714510abe15785570aba286a157cc370ac628420cac1950aae15744d04195951e158c4cf41238cc217ac091819519fa219c3ec89e91796023c5da41238cc2001c0ca81d10dda33f46e188670baa1f6409141958cc2003415780070dca0adc0ed81e11a5e06540db813b11ae24ac44c8f0f11fd0656157800703a234bc376916d0d9217545d3819513cd0ade00382b70ad600340e88aa519fa217c41b85f506de36c436c84de856f0abc7bd800703a22a9476a8048855f198415b86f3001a1a6400381d10dca370c38685d510be20dc2fa837b100a012415781db03c20b140db8959027625a445483d1121d0b164fb830f16620a9c7da42af855e2932161cfc513ed0ade0068699000e07447408049056e076c0f086990dda33f46e1885f0baa20dc47885f5036e0dec56f42b788b20abe1538aba85330a9c3f8413182624daa136c37b09c9092e00e9028848714d42b5874f065e065c2e784b10b2d09062b5937680ab135c02a42359fae1c6a110c72f0e6616342e784b306ea000c25887628153019405442158cd231ba0fcc74f1c15076604c8ba483af144c67141958ace3232064c0c9230105861578918820b44240b640978dca14444bb409198da3612044c09105ed001e04486610112025c003409b979203645d9409781fa4df467e885d1026217c40488370e12025c44b824103b24f9408240978dda302404d8bd8800f01740448d2f26fa025c00381d680bf421460d4007800e0a9c044805f01fe03dc09d8725012e01746978cfd10ce1f6442e915910be211441b800d26fa048c6918d0706de04ce09988f920e241dc180815b8276085c1148c751a3210641de8214826730a45868c4f1f7e289a091cc511452023c615405f854e4df400381952342025c67e885f108a3ebc091833b06720cb43b083071902085c1288d6f1d261c248aa8133232a1a9c29f805f285504ce6288bd902b6302204bc05d1a5e4df4099816103f2003429a874f0ad633f442f881d106e217437686e51d22025c814821d0be21b2c42b833926ee15e482082ed1696377459f4161800e4df40b08cfd10ba204c42f88090dda1c2412081050e1e0f3a099c74f19fa217c42e800d26fa001c09981f90ad614d41d0825f050e085c02e8d2f108a20dc37686e51d22224c04b821d0be231d420f833705462d2a10ecb0f16b635c461541f980ba34bc67e885f106e1b9476a809703f24e8c5ad93e5166507e651493e513f104ce00381610247001c153813319fa219c3c7885f26fa1bb4091413384be3fe418541239daa0a9c0ca8287101220dc384824103b204cc60484bf22ca255409141d997523b945da41d799fa21748ac885f0dca4254814842103764e944de8221142106ee5a5857f0929050e3768b4b0e1e2cca04bc9e9274a2c9a044c15126fa022404b80fd00ba28846248f132125025e044805d05aa33f442f8809012d022602e8bd3000e0174044814301fa058451093a316a505860068157827641dc11c414380ba055c0fb893f19fa217c404805d05d606ec285814282af017467e885f1012304404bcf371801022602e8d2e80930ddc51e401b8aca0dec8508132800f4df40a880490112058400d80fd01ee044c38480072786025c37686e519fa217c0eb869b02ae4f9c1f781d913be26bc0ea8583021645b4364831c83b34f0c2b08cfd10be1b9434d93e7106e07544668a050b061acc8da8315088e3e6c6c68ede82af07645668baf13c60754085857318f2055c75a41d9906e0b0c1f789fd136e042c0ea88cd1d6a3cac7938447206e3c920ebccfd10ce1f6400d870901fa001c0ec81d70e120f7467e88670fb2217440982eb001a0f3430886990ac20f7c16681f9132a26743b9810b0b061fb4282850909a60eca0fcccfd10ce1f640478a8a83b31c241ee8cfd10ba204c51c8a8322c62a3a04bc6ed00ba1c3442f88670fb2025c0ec81f913ca023c5d841f98dca2b2451041d9a5062f147b58234812f025c54c4161811205840ec81f919fa21744099155020907e637681d50f463fcc29586ed0d3645b4364849e83b329f43848a750dda04cc5328a330abe07620ebc999011e29820b0c05d1802022402e82d519fa217c404805d1e6d025e4d1808f1509022602e8709011215ac04b408981123cd467e885d102604165708be922c62fca044c05d020a02240ea81610d021a94984416199fa217c376829903aa) (ReplayFast.packedGroup 6 0x14c829826501aa413c06780cd207a3eec040904d00d2002c82b82710191002e8268353019a3eec067903d1c5e014c06a904f20a60994353804300164122021c037074210ec4018801101e40b410587e50f6609ac1c084cd27b9002e82680cd1f7605dc067903d1c5e03548278043207609ac04c800a8087010c0678ecf04a63ddc3018e408103033c81e80d5209e11d413280812799026630886be8103033402980d5209e11d405b88030ffe498c18180cf207a38bc06a904f014209c4135905720760204218802d06961ebc3f78611021d0206067903d04d640ec138808120ad024e829809307ae41341b180991dc6033c81e827104d6415c81d8e57010302041458ece8133414c06a904f08ea0f8c3bd87a101320f9a1f1d053012638bc1eb904d07c60f9e81e80d302f90f8e1b1827120ae395c21c82950fd50f5e06a904f08ea02741eb880310021f943d983e3207a034c05e43e384e209ac1498e2f1c82415c13280d5209e1944a039049006e10ec1a793dd0702082c26643d784ca035482780b7094a110477180cf279a40f2049c0d5209e414c23a80931dc6033c066903d013238bc02680d5209e11d405b87ff06071fd41eb92448133099406a93cd209d024e06a904f20a611d413280b700c6024c797804f03021f743ff84a508721104217904c81270354827905308ea02dc050809f0132024c7dd841d1c5e40f402683030fea0f5e67a8f908607099406a904f016e1ffc25280cb1a9a111c82b9407209108b67178033009a40f403180d5209e11d413280b7013e110403d84a5046e08f43ff8ecf20761fd40c1822d1f220c0c823409380c60354827905308ea024c436804d1c5d0e3611b8245047a3fc463f903a8127099406a904f016e02843ff84a5088e4124633809320a1099606a904f01420f34132905107c60f5c82490232095099613280a1071a319c824438d81aa413c178c3e71c5d099606a81c283ff0a2c81d41dd86ce491206ac0d502fb027405ec9072489024e08f8e2e80e73e4467a8f2e80b70ba4a23800c80731e6c03940018dae00040f1937480031ccc392841308721a8411b82651e6600040ee824d0c06094c9a587af167a11b402d84192352126c3a092610d0a367c17b861b044a120401d82f10179000639282651e66104c36d86d70d9e1b6421c86a1046e0f941c68d9f0d021a0c02881ff04ce186c0a580390896360c00086ad044a05f404941ff8e4a3ccc341824f03fe0bda132c6d720ce104c35081e304ca343421584530295104e20d8412884319b4006441b80e20264053893f116a49e41c984c288271a840f180e70c1a0e4c006419f8372067a206c2291ad90fde15182f9062e1f243e08d9287e73ccc171937d037e260c9a5817086a30c8467882e326fa35844c18170856f0b94381800d288e0d4415b43eba1f618947af43e58c1a1cc437143dfa58a46221edc8e327e9063619082e303190f6626885890fc50dc6380837087ab078c02e43cf862e1bf2170c2ad05920b821e1ce63208e082486343b988764ec41a78c90876b1cd4a1c43ad83364002118c04b0461045674e8114875301ac0388468823b39a473785491be5046e08d811d1c210e9e226800c874b1a7c84043a38c5a34f21d0c471087608fa1cfcf2111250e763a59166870b14d41dc437d881611920e6c6d3039905ce35a858d089205ca1bcd04b08fe414a0e2c1c513190dde0378f9713190dce33881b90c310dc6333871c86c34aec20842d5854a1c0c15b80f705aa21ba0f2c33903ca36c21afc6b504490d4629c91e685db0bb41a2433b8cda3e1219cc6a10bc6077430641e58dba07943b24297a17e2d4a099c29702650cde96284b3289a0e4c52543258bb2153218ec5d919150c4e8f68a2c86030c840c6cc9f03190bb61d78342858b352c45a836f08322e7215bc2a5058a0adc0ed886e859b33748eb808e858b0a9416682c485b738b416acaf523f6355c16d80af02210b36152886f01f203cc1aa8af4858b3ebc15bc2b7245e326457a42b785b60b64a168906843b0ab41908fc917a1074e550819d1355073636e86e1279506ee354932081f7015407d88a4834715c41af89ec83231b9c66c4133a46e1b1a091c3eb0845026e07e800e803719840078123000e026c00d850b057a241200dc00f0246001c2f58d2f01fa0744388875910be21742ea8809102604cc00d8ad11766458c5df413395be2f9c8b18bf08137003c07e87091cbe048c00381d10e22217c41b9165101217ac697840d0eb21b2404d8b9f17ce2fec2c1831c8137006c04d41238e12003c099814301fa397c0a180fd0245050e04286a3001a1d3c8b381ab1a3a50ea091c6a30aea14fc357873b024621dc19e8951050e36ea091c6af024610f47e54133801e15d4006870902661d3c0d580fd096612ac5fc86ed0e16217c41b8143279e08720a1c133001e00342598cd30af21d3c2559041147e0c5c5274133801e03f4007804b0bd6476467e885f0f8e1bb42f68ef31bfe396c06c8c2b1516073459f41238d4615d443982bd24ad025e0c881a2801f1984007405f896615b41c8900b0a6a36c42e78ce7248e1192007c1230dda33f442f885d108a456415b86a300be1a4c696836f001a003c2b880f726ce03fc00a80970e4a0a9c6838132812f048c15b86ed00be34b41b7800d001e))) (q (ReplayFast.packedGroup 6 0x5eca05403b8076010c758820b2071010e108820d1c5500ee85d8e61041e405201acc6117ba0c946234015820201148d040119b460a7a005c0431f7638bc01d80151dc638bc05c804d00c6004482780431f76002c2df8035035e0d5c0b78189030e414c8238f2f001a0f3420583ff080a41548258379209214041a683b124c6499c1378275207a503c9fe403580863eec008904f0b7e00547718e2f006602e40058d33029a00d426184bb016611bc2438485091610e42ba904b209a415c03c83530eea1dc493187db1a16109c82a88f70462104c13140358022413c202904907fe412c1a6840b20aa0f340218fbb1c5e353481e803502be3e4201ac8d1209600547718e2f0172018c008904f00863eec19981a1208e23cc0bd90570c2609f475f401580863eec0b38011209e010c7dd800b002a06bc5c784b300190056717804d0022413c9a1904900863eec699816f030a062c0c48f9120a6411c032887b171e40f421c844f018609bc826834f08f631dc4174011802a00d400880431f76002c02381af0ada197a023c0150022010c7dd8d33031221fc11140158022010c7dd92471a66002c0218fbb002200d400a81a50e9e0974714825b1d9d005600a904b00863eec0058035035e061c797818b20a614040c28f9100ca0624823816f23461fcc23980530022126c6998e2f038603145c7887f087240f4461826f20ae499c35e9263076d00d6008804302ce3eea00ac00d0022010c7dd9247007e059c5c78e2f006a002c0238187231a00540d740478022010c7dd81671c5e22b42018e4124ee407201ac01100863eec0058d33171e059c22f84611c5202c40c38c671159004601a904900e600440588e2f115a319c77180431f7600440c28f910316414c825849b038601cc7978501008e413401a90491c5e22b427880b1034221ac652404788821e72008c073002222b4717401180863eec01a904900e2126c19984f1008e34cc00885b90b6632ac0fc810110aa181412c8e2c802301c40218fbb067e01cc797800b006a41247178333208e05fc0278ee3017e34cc0d7814d02be33dc7c880dd0022414c23a87f9207609fc1288230802302fc031800b201a412c23987f9207609fc008848f20ae413413e926f1a4d01ce0218cff1f7501c601a90491c5e010c7dd931520aa0034204803b99fe22b201ac2f11dc6111c1b7849b00863eec01d8035066601c201ac0431f7601ec717804d088e02fc0318333208e020411b8b250ef64a043d0823f0b3201cc1d7816f0316061c97a90531e5e22b413a8035049a412c80e8403001901ce0218fbb067e08dc5928771208e01ec699807304ea094467b4073a08e02fc03187dd02fe05ec039408180863eec199904700f638bc02680bf00c6002c040814d10861dc414f937104d209fc3ee817f02f63cbc7c880eb18723422040c0431f760ccc823807b1c5e013422380bf00c6002c04087ff053e09a43ee818302fe05ec8298f2f27323e42040c23f0b32208a038d04700da01bc03892f91f2240ec23282f511fd00ee7178ee3207a02043f28e2f207a3b8c01d8081888e1dd440187eb0e2a4e7c11b823d1fe207fc82b403ba07a38bc02684470076018c0218fbb24c635341088ecf041601140408093209633fc0268f2f115a100c04c88c30746415a04cc10916f9024e0218fbb069a11cc1d9837f26020e0437d84dd0ba6040467f918f02be3cbc41f8f9102f2230c1b24081809a00ac06d80e301ca3cbc4568f9102f2230c82b83c520960d3423983b306fe4c041c086fb0bb60d948c7883e80f711dc23a9057092e414a021ce2f0336047c922905101c60774829804300f6044c0888cf5118a02c47c88827091a0f24824904d07fe15246d3904e80f7010c0cd811f20a20774829924520960de403d80810126325426e84f1209224ec01b8193208e3e44032817701c603040268f9b057e074404c927726e234dc771823704ea053c9464099869a00dc03281770182013481e826f018e499c3f09263262a0dfc1c183b107661a6427e84ff0226064416082f305dd024e0c980e301fa32ac089853f0e060b62040c19b017901ee0cd8cf52489010e0cd9245054a10f2005c09d0016010c00582bb01a63b3a021d24501da0a9408b400b9c5e002c04e89071159002e00580a10086354c7dd404383360772005c0d5209e028469990530016167c2cd8fbb20a2034c717903d0086412c6a6840307460f2421f86268087027404f80a101aa413c829859f1f761f147718e2f01a640f42cd90510086413403d8439088e41241ae8d4d1d9e180c20480aa80f7027404f80a101aa413c2cf8fbb0f8a3b8c0318e2f009a034c81e826500f608dc122823d1fe240ec14590570b0e230a03dc09d013e028406a904f0b3e3eec3e28ee31c5e11d413280b7094e1faa021c0d5209e167c7dd80d3207a027404f80a10f8a3b8c717847504ca0d4c2208043213e1dd43b892630fb64e6c2bd84248087027c1c6400b81aa413c82982650126412c0058ee301023eec0698e2f207a00cc021904d045a0a5403d40439c5e034c81e804301aa413c23a8265016e026425288011d9e4a043f58237047a07fa04cc0d5209e028421c844725be4122040c19b02f9010e82b83e700c6014c06a904f08ea099405b827101961ffc3ee87f5030201ca005c0932096) (q (ReplayFast.packedGroup 6 0x1dc4237814e82c73be41ab91a321f21af406090fd07f60ffc24189c301c105667c2874d1ea203ba095c12b053a1d344978f8503f2249c36a8f5101de0ccc9eb901d281e088c59b8ee9156d04ae3a6892f1f0a07e472040d184aa3dda065d37520d219d205dd2f9043d00fe669803f16ba025e49f81ab0e9e003405d84b9096221640958346807f334c07e800d0966025c66980d126a624fc0d5874f0a8212c401f8b5d10b20d1c095813d03322f4421e403fa6a6150466984b119a6034449f81ab0e9e00fc0b1818701160d1c655829b034e0b8c21e8198812f30bc175935319a6061c655809702b20af4403937d0f7e2ee45894097835624fc0658096830f0c54617935319a6264c00680fd02b2201c3df944516260ca4193879682b330bc60685411b2212cc2b28bdc81bf0f84097830f0aba037c2c6853506ce37440ac8c2e81bf037c0978fa719f233ec01a82e3067a0cbc75d8fab062e2c245788ad50d320f4206fc12f1f4e0c3c2ae814d1f16067417180cb227a2c0c26883170f95032e3a78240806b417c07e8035027636fc46988b112e624dc0e28df4806b03dc06584c709ae13a43cd897f031e3ae462f83e10069032e1ca8db1089203dc1ca8db101fa4a4c07f88e320be163406f879b114210040c7843525aa1ad475c83e5228636cc37580cb26420c4455840df872a36c42c680fd2526417c016818718be037c37a840125aa1ad475c81731b660ae414780a32641061e1ca83bd030e0db206fc3951b620af40b94097835615bc3a7816d012e037a106cd81021d06a63dd883f0f9e21144428d0680d32324162882b1911019e7c98c5e80cb1a849ae812480c71a5c41d406180c208348ab895e80c3217c422867f10be2074430820d00c6003402e81df03ce25b4153820d00c2019403481a924fe252c0db897a80c72444106885f043a1ee4031806707aa4df40e888cf061a092434b8988843b08341ea87c7122208e410e88b284730194033830d05fa0a8c47a421d80ca019c638420d841a26440aec15d016d08364c88239043a02dc00682e900b60fd429c8987047a08fc106809911b508fe04c88e6847b0264470423992f6244411c81bd11e908e6032806705460c5c17f87cd11124b2c4af41b191d219c2049c58d154643e2024c01b003a0b0437680490d3608dc2f5823926fa003417193db054a074491681e9079a49048b688c5001606c41f78a01142e1b242eb89d50b06024c25e423981fa006c11b85eb26fa0b8c9ed81d1245a3ddc67882a5003a0b4434d86ed022e40a48b6924110be0c343648809066a13844628b2e809307540a6800f003a0c4434d82370bd6012411c8563054a0b8c9169027001e49042ea88c5189908e69be800e82b3056440d8e1484630c9c5af411fa0be19c208dc5b50236047a116c3c726da104c96b4211a4660d22107c859060d00ee3b58fe1007505f61438fe104c1047e6f5811f1e3502de17480b6829f01449e0409184ce024412f40b7842216b43a6872323ce02dc00683f50cda026458340b7846208443a687230ca21c7c36985ad23ce174c116800d12260fd490a843d03a202643cf8b01120a02dc570820f099205f456940b7937a17ac05b91ef154a28fc707814f15a508b611891e70b5a08442c1859907ea10f41068099045a2b847e580fd286243ca118c2110b5a479c0758aee845b2bbc28c8b0084470d0c1268304842b002c80d82011cdd08462d68211180e1d34006871f23ce16b44898223120a0854369822d016e35949e18b0d17ae289c5bb8aaa845b479c21e42238b5a313c2d691e7161a08548f3843d021614647ac42158b5a30a2108c5ad185213743a687230ca216b4264800d242a19b40e8820d189e315c107846b17ae0dec622818a841f1d34391800d0cda1c7c36a86cf120a0e74704420d99ba2024415855f0a1a160c642820b8b4a0c541d641f9a7923f841a141538d26308a046c1f902a21c2479a820d0416054c29380fd07aa0fbc1ee86970119054e0a98f35041e017407e83d503be0aec1478ca082a7142c79a820f03f205448148153072a331c26c83d505f64aca107c20d0a3e308a106c2030417147c61542038baa1a4c00d81510dda45b40ffc1d126f907e679a80fd0a3e28142ae8c14812709ec049415f81ca2cdc0af801483cb078c15f41dd8a3214b20ecc56b070e0da20e6c0fd05a1070e17282d4837b003419d82b6830f4b140c341938ab6132a0c8c39503c9062e2b2826c82ef1d3c0bb41798ab221c209bc179026d03c637080f0830f46a410a418585960b220bec56504e505ee09d88d882ef02740ec415d8a7600320a7c5f30ad2057208bc01d19f904462ec8202821f1a543474109872212cc29a805f076a218c9238f1e81db4f6c9be82e30eca06f40e640eb87ea026206ec3e9140d02fe05f8a4081b70fb499540d58ada5102067c28723fe0982066c0cd08f6120c89540cda24e11f489c40cb9456284c20f89ea81930c1418482b51f1d031e34b90288187178430640c18c261da205fc1d5161102f6006856b0a6a47e463940b781fe08e401681db206902ae8e2808723e2068a04cc1ed0015024ea0a861d0f561fb2040ce73040a429203dce671ce501e61fa800a80e7108448b407185ce1c0c006937d054a016c19d82da809b4b4462840479e46386408c8fb08087) (ReplayFast.packedGroup 6 0x14ec08a8ae505d2016c1fa8098822b30dc37b82d1001e02dc2858583022a1f543ef8887105a082c3a441158b062be45f98da123790056007801501d314ec05b4015801e1d3415b82e900b607e400a8ae501330264614401595f2003c3a681f90b1a042c00a80991545003e0078c470036045c42f8837003a4df40e891651885003e61d800f188e054467e885f108a1f1c0748151152a310c10c82f9001a018c57c8c4105c60582007cc4702a233f442e8813187603a4376800f022a2d2c04b8d9701fa023460a8cd315f246ec5f9411581d2003c0258b4a81d30f5462340e385c60d4419087051a8901ce8378cd127c101c60f180e701e61a8415391a1001a1134834822925ca06140be40159ea23d6a007c00f00b6005400782e9188203ac57c4015801e0adc006801503c6003c3368916801f003c6234015801e311c00680150cda08d403892c5066e4b641688bf3182a310c6208b850dd21bdc0dd4071801a08d400a8a1115262fcc0eb8c14801f01c400a800f25b2141a007c55501c6003c61d805d03ce077c34f800d07264d9c15781b706b5003e39380e300e21bb40078117001a217c03980490f4604240ca40e39d22038c00a850681c72a4c038c0e3005e038c00a824b0aaa003403883d50e1203a474884b306b614d41c8812281d3038c00a824b01d2045c42f8837003a045400381d122ca201208ac0e3002a092c2aa8071022a0d6a0cac015141e195c5f84115801a12cc35183a90e0a0a9429a81d909f247bc1c881f10db2045421140e981c60a94006807107aa1c2400a896701d2092c2aa894f19b612cc1c8853503b213d4211812309f207c436986d90229048e338812281d300bc071c3d5001e30ea038c3d500e2038c0078af3168a30c418b86b3181d038e00a802f055e092a049c671012501ce0ca8a6302120b72038c0711876003415383d502a233f442e915910be211400a92d91422310c2838d0717824b146204015802a01cc61d401581c6005462340e381c601c6007830105c6003a00ac0e30e4a01cc00680e905d2016c05b80710a7200546f287130065038e03981e5061e038c5a682b700f2016c22b8ab481c707941878073168a06bc007937d01c62d220f2c073141603a4509800f0cc2045c9be885f03a220dc8b28a0e81d301cc15b807900b626d40f68a0c80e703a40f283d503c6087c18780731425087e0398b4c83cb06bc4cf830f148d06be1868311138903960f6807880e31c2402d807101c903a60d780e9188e0a9c17481e4835f03a40d780e5142201c61888a9700e201e40f68a36835f06bc188805b152d06be02d8a1281d30a9c02e83d503be0a3a072ca9106222832071c11710be20dc0a881d122ca038c0c68b4481c70a941ea81df148e1c940788d1106a1031e0a8830d018d00be9be81e31af24df40ed93db01c600bc07282e3054a04e43fe40e5a6fa078c69782b705c61a440dc86711aee10cc2c68b8521f1038e9be81e3056e0b8c9ed8691005603a407280e301ee2f4469783f31a1e04e421983c7003a06bc4758671071506be2f4936327060ca431481af01dd0876695800c80d31494034420d841a35aa034c57f00d107ce10b831c819f0c8406741cf82f245345f441cb850a08ca0e3c7fb078107161c88464834f180487a41998bb20c6a061c38f018500062b680010249063e02e800d057a007a0c1c69f217901860308182830f0184a0b417f80c21e1a021c06125e9007e43785df0cd205fc3038731003e23443828187031e0ef4021418f83e619a41b08450830f19a42ef817f003e181c398886f11a21c149508ebd077a1e6a0bfc70510de04e41c4801f11a2177c021d31b0f35007e437866902fe007c021848b0bbe061a021c5df0cd205fc9b090df003e1054021841082ff19a400f8641077e390414086ba803f058433492c50bbe1c143238451003e10bc0bf83ff07f21c846d793b7105232fc35b890d1f2e2aba0bfc66921de177c32392c5085e063c1fd817e831f19a487492c50bbe4edc30390d50d6e1cd421d8f9706e22f6a0bfc5df0cd235dc390841706ee06620b0c18f02fe177c02e866926c2437c0f9808d21ea0d84021c6691ce2101430290ef008643a424883de80870314239866900a60f343088f0924c6069c156816103960b4c036908d218e010c7d441a7872a19a46bb85df0e0a0e646bb931a83334c6c445417f8cd24b141df83bd02fe43bc04683cd0bd643d41fd90d51ce210c401b80c5077243a20c7c5df0cd24b141e685eb0e0a43f43238451077e0ef40bf8e7121de11dc04690f507f64edc86a86b7086200dc7cb87f721d105fe1ff817e830f1c149b08b2b0c8905fe04690f482fb3f640be4163a012071a0acc6a1000208aa0a7c57f0b122b9a095d08b0286073a03cc2e900b601e205dc10718b500ce4978f85006602ec3a683491ea204ac7f0800b0412376c614810b161904ae7f0800b0c2a082435a8e7281773e14497874d03f239043a68927016e00cc47d82590d9e21dc2dc858d1f0a24bc0fc80b70b72002c5c282091cdd00ce7c2892f0e9a05640fc803300ef0ccc720403380661d344978f8503f20d0c12b901c806701843a6892f1f0a07e4005812b1ce205647a88f5d009e02dc11b8ef9006602e4720829d05360ccc86380bb04f205fc0068ce902c605340d08077034e)))) (q (q (ReplayFast.packedGroup 6 0x31a01cc03f05d600340a8804900a600e2024c93f19fa21748ac801b062a47a42bc8cd3096212e411881f6807f03f400d8049007e012c524403f82a233f443091d900361b94024804b05a200fc3be4049811a054400d8b531802038c04b8b071846081c669404380363122012c299000d00760f3805c8037015c34c801b003a045c42f88370092019c00381d122ca010c03284d70dc200940c6807d11524e8c487407d85c60fc2033c0fd00850196021809b008603f402b8699003a045c42f88370092001c0e891650be6174466f801d01c6017c51293a316ad017e15282e30e0a04e437140578092080c5ec40438036012402f811710be20dc00e805726fa07440218bd880bf0124003801d022e217c41b81d122ca3022024c01b022e217c41b801d00920034013801b022e023442f8809001e36546044057822e217c41b801d009307fc8b24025804a006c08b885f106e00740ff916515590096024801b022e21748ac85eb001a4df49ed80531c5a07a418a8329064e00943cb8cb105c61d3c669900b11f9014e3a7937d05c60d0c9168e2d05ae4dc449940438d32040a01fc30d16a500f691f80428013242c23c80cc800b00fc398800504c24bc40444005807e00141ac8056800b0a6c01f8013010a093c002835900ce1a04960812d0e7a06d40078725021a1f9c2a48095244a114c90584350e8211bc35680090d0a08941a580530b3e00f413b80a9169d015e39987310e4a4dac725816c807f0af409c4013801a004c2b781250d4203a401f945100ab01740b58158807f078c009c05f17fe00fc0cb800d035602b494b8143127e015400380130b5e1e5c146839e80ab017c15e80ac802700fc00680e90ade06ac02f8bff015a004c121874f17f219442bc81431a5e0c5462d812b24be041c6068cb524da22042be8c2c8027017c5ff803f032e00346eb801300aa019402b859680ab00fc2b7800d00be06ac0748bff015a4a5c0a1807f02a203f402a4013801a03a402f8013007e2ffc6eb81b900ae1d8a009c05f17fe00fc0cb800d0356375c0569297127e01fc7f1807d00ca015c05a828d0c924034009405797fe065c0d580ad0e9e02cc1df8fef0c92345410880570122401c3ad4065801a00fc02f80e900ca02b45ff81430e9e0e14041849308220b8c6618707054e3cb2041c05f17fe1d8c01f407f8b5e046a01fc00d01d2017c0568143057a001c01f4065815a2ffc0d5874f025a01fc17b92730396213c95d8cd280bf003407481430536017c36786d706e601940338cd3059e0ffc95d864480cf04fc0a54065835608849a9405f8ade31cc12d825900be06ac2b78cab2342041202fc56f18e6096c00681ab02da3c341288259028603a41968007190250cc01f40558ca20dbc03280ba8083009c006402f82a23d52016d0d3219a15247d04027804e14e405b4027804e00bc00d802d03ee01542c680fd004e0e446df92c50d3e0504200870703be079c68c876503460dac15d8b850e7a1b8a017c05501fa00b40078027072215c49498035089200bc09a8519026a017c34886a301460f4c020405f89a2017c20c846309360774589405f81b635640ce89be80ab015439a86a300bd01561c88db10db210ca017cb4f160606cc60f402d81fa0e4401685350212015435180aa805b003c013802d0d3e00bc00d86ed011a05441e580830e1500be01686a30d3e1a44949844918b61b9c0ba80410a1600ba020c78310560102017c02d0d3e316c373802708920e4421e92930d461a44007857109ea131c37080f120e2005c06886b7234205d43c487d70a9e04a47cd9355065a0e7a016c02f054e15c40498449252616343928027072241c414380ab005a0154260822718b6019c14481c725763c2c383406780aa142c01382870ae235bc007839123be46841988f9b0252401c99a80b108c60ffc2058f0b00cd02c615387250832361c2a88707103e20843ef87d102b630b48b18b10815703fc2b893671a3241dc0554093806a00be01386ed0036003c04681510e1600bc1e58083854e4214611402f8ae20e449b38725004e4b143838141080200bc15381e71b0e068a035c82b011e28b201cc01b03ed00be07e80f7007200d2013c02f004e12b425a839101fe03dc9be82e300d636fc1ed840b12fd01ae0f4922d004a08c4985937102e100be01384b3072215c4351936701fa03fc07b905f00d64df4171802f03a2076c09c82b106d223a4205858d037205cc04990f924823c4a035d05f0a7208740e14027804e1a8c1c8857100d60d0409184110a72047a035c0270d460a24041857107224d9c211806b2352103a035c0f7054a13a468982e3027101061898c54804f009c2b8806b030616a465280a10162010407e808681631a7c6df83910ae20e9407a839a80d7009c0be839100d646a46528411016219c448382a527b64df41718355247501ae01383910ae2118c0e287310186045403580ec822b01ac69040c387220714013817d0ce2104418c80a102c1009e0139247022a061434f80c3057a03f42c6920d170a241c7b241859bb24df2013c4d7003200ac013817d072215c4144818308ca1cc48d481b1082105f611a85390722105c33581c282c303f44314123872215c41ff8a6a822b40ac084409995be26c44808a34802b4214007c00d002a003c19d8235016e) (q (ReplayFast.packedGroup 6 0x1c140aa88d1054a029429f81468003045c0f1803b002e12e408b86a1001e029c00080130e9e3a9c01181910b7601fc01780bd00aa183c19c94210ca21b7c36880bb0262039c42c820f068a04a408181990352026202ac6a11d4e0e5c203838918ca07ac911897926d6222c02c8dd31195005e00b803b022e1a8408d8ea70322004c0008faf0261008e02a90a8802f045c350811b014e0004007807f012a1ad405e8017053a02840678091083e38848354017814e045c350811b1d4e1d7406480010026216408a8023023e07ac85180170dbe032a08fc1170d42046c75380a70eba032408a8859004600ec0c880bd01ce01fc2ec800f005e085c114868d0196211c36f880b1dce171c2858d95007103260d681a510b202d411380c8814f045c05381e3023d029e073807f0bb2029c08b803b032200042bc800f017602f42a68090823f039c03f85d9007612c4059811700021a8405e86b5023e1b7436b86d10bc20724007843509320eac37a81210c1e194430f883f108a0444048412187fa1daa08fc4b10d421834a028389086a126201dc6750075046e0f181168077045c05e86b50946078c171803a822f19c40dc80bd0d6a43f417182bd007501d600680350d49014e0298075013103b6076807e822b02d43a783230f7a0322086d0ed0a923e8a084c065229e0272046c5570ab60232083c3cd070101be37b83d880b301bc02c407d854a01f2038c13b00e104162438874814302840bb4035846a00d2081c32105c103d61008dda8083040c02080f4820702442b4808681eb00e42b3808681e33f1c38c8fde8113037c044803f2722010a076c5d5042e043a003c00718b501ae003806a81bf001c06f4035800e00d2074c007045902fe00380be81bb001c06e40e7800e317a06dc00703a503660038106819b001c0f740c7800e05d2051c0070145030e0038580817b001c75c40bb800e3bea058c00725ad02b600392948157001c45840a9800e264a04ec007185d026e0038c1e8133001c56a4093800e2eda048c00717b902360038bcc8113001c50e4087800e28b2041c007135501fe0038c6080cf001c5504065800e315202ec00716b9015e003891480a7001c520404d800e273a024c0071519010e0038a06807f001c4df4039800e3032017c007005e00041e3402f800e4db2012d16f02410086003836f06f6316c0f1844d0672039c065401f800e35b495f8c5a803b001c589401b800e2ac200ac2e3003d001e00383d5003603f400d800d004e1bb400a801d212a0544959823a803b001c02e81df0981006e00383d5002a007400d802100963df2010c0250037001c00d8015001a023496282d1058d007600680150042012c003801b258a00740a88cfd10be2024017831114fa2a7c0248a8a805f286c4fc80d914090086010801505a20544012902919fa217c3e38697149e19ec9694025802a00945a78f7f16650096186815119fa21748ac8021002a396c54f93e11515006e010801505a20544012802f00362e5418f8d35155500be0128021002a001c1ea815119fa219442e87cf0f7e00bc5568039079e28fa017c151005e2d6c4348b0e805f33f443287cf05a21a5c017831e80731eec517402f8f76396a012c00707aa0094010801502a2012c67e885f00723df402582a70e52054470781a9005e313a01cc2d10dca1e0c026802fa652003a012c021002a0b440a886e517fa33f442f88650f9e006c02580990436448c3c1812720f60b0a010c00d000e0b8c00f86b5022e217c40480150e12023429f90f7001e365410d401d82a20aaa00ac015000e01740068151017a14d404682bd034d005600786ed000e005400d802102a2003400e8025256628f402e81df19fa217c40e8ca1054e4a2c0948f7d005e0c44536931914f900be4f4931913f100963a7869f0ada0e4ca1d84b3010e49242e5809d026500860068e91004e0d6a00dc3d5000d005600383d502a233f407e801b155a302401092b317b21594814830d16b60a9c00a8c2a8043001c00d80fd001a5134962800f0832472c010401b800e03f4006815119fa217c422800f0036513496284190042162461490af151500860a88cfd10be207401781790435006e007800701fa01740ef800d02a233f442e915910be211440e8809112e1d3c0d5808d004a006c334818f112a00842bc8d9505be073a010c93f26a6334c5dd83ff06ea07d401040258e8a1aa42c481111769006e6148bd7180e16240c94007801a001c021803f0072006c0a88027154a253c8144007808600fc01c801b138e0034013800712ae0092021c03f0072006c021805723b2014a02bc18d138d014e0468151117a006c02985671801014e00d8a20808700e401f801b1802054400d808d15d21c2c42f88091442054400d856700a60c4481486970085014e4728a8480872394610403f8036316401c803f0086003400d8a2113021c940a88cfd10be2024214800703c2076c0db8c0100362394611404380720034021801b16a634bc0a8801b14424e8c5e9404382a233f442f8027103a006c0078cdb0086003c2c482971c29010e00d86e513fe2cec0a985dc807f00e4021801b02a233f443387d9007e2882024c5631dc900fe00d808f184500e601c801302a2006c67e885f101203f41688c011b22308a01cc03f0072006c62c8aa7039a) (ReplayFast.packedGroup 6 0x43149e9828317d9000e0008015062a1d3402d83450686066c069801b000610642468005001e00440a78019050a01e47c3801c8033000400a805b0e9a0c541a2819b0036000c20c834301a600140078011003a053c246801900f100766148d5915f900667c384910d79004600080150e9a0c541a2834301a6000c002800f00363d4402d81f90952039404640099852160c57e4003801e00043a683150686000c00c800d016e14e400a801f0aee1cec1a287f301a6004414f825910aa00c412d8251046e100ca1891a300b645fc205800900363d4490f8409075e05bc9ea81f900f209d408e80230886031407082011db50046000800d016e1d3418a8345002a1fcc0088539124e0074343401f8002003405b874d062a0d1400a80190fe6004400183430a7221fc7d7801f122e00748e6401f88120df200ec03300010066000874d062a0d1400680b70a72057c0078001002a0074009874d001a02dc00d8f51062a318c00c8343050a09fc134805b00f2014400f8409081604740168009004603140bf81fd0042009604681ed029d00862db93dd21cd007e0008019002a0074009874d062a0d0c142827f00363d4402d81f90182023425485b716150066000874d062a0d0c1a280d3002a0074059817b00260a1414d826900b6006c489800d016e3d441fd8403020a0c6448b802b00320d2c6ec8d1b011617ac59b800f18c601e4221811d005a008c0288037020e03143f087e500c2061c87d401d80021d3418a83450342006c489800d0686034c05a801d0776029414f401d80021d3418a83450686034c14f8001062a000c00d8913001a02dc052801d0daa084c2048926803b00043a6831506860d1415f825902d2333a008c0010e9a0c541a1834501a60044006401b837a000200bc61d1c36399a00ac15d0001001e05b8000800b004c24740018002003401a8007000a005404b80e70ba603f407180a3004e030c020937d03a2067a00ac00505c600040068035002a135c00b81b90ce21ad405e90fc802f179402f4015800a000407e80e3001a01f4007806d00ae037c0554005800a00040068035022d001600a8001001a00d40038027002e03dc089800500964f0c00780ad0b1a015400e80dd00360754794810b00dd006e04183dd003500760038ec51dbe02fc0ea810b0091006e000800d004e0374029810b00ce036c012808e800b00040068027006a033400a80070dce001200bc001001a009c01a80cd002a001c3738017000b03f40328005013a010403593a500b9005e007801b0002005c15380ff02760ac401a800700fe175401380f7070e346483888f9077a0db410b841900b200ea00dc001055203f483a8001005203f400781490112017200ac00f0002003400a8027006a033407e80070dce00740438f0f00b90056000856b01fa0034013875d00ea055c0004013815e476a002c03f00864e44026400180720014043800100ca0b3404e40018072001400a80c70e56007c00080630122001c0c5800f100e4724038809c800b0054006872b007202a4017804b00ba0c3400d801300ca01a40488085014a368c0158007004201cc9be81d11cbe139c40687b10bea1944002407380ba0074039809c810b0054006804b00ba0c3400d801300ca0b8c049801c80d301a40074015802a0b4401c86e9005e1e243e98084802b005400fc09500fe1d3c01c809d0992007c00980d50082021c007805d1b2204bc2c4916a803f027408b801f003a025e06b937c803f006c01c83f700ba007c007915b010d02560068165258a02f41af4001874e0002038d2a500fd018e264809c802b024401c8015000e00bc374856501b21e243e989290139005601c86e9005e02442b287890fa61dfc3e88015012a006c038800d00c6091c33481d11b5e02741b78928812b01fc01780390dd202442b2877f0fa20e9c07380bd0222003a00ac29300fe00bc01c86e9012215943bf87d10e5a1f3400680970036018c04a80870096017417c8015003901c6006807f043201740258095010d018e00d807f01ce01c4031409780fe00bc35083a703c6039c05e81f304c1018e031821900b9025601c802f03ae0272049d391013900be0748087005e019404e82cd007100be03f8697005e006a046c589185102166c8809c80e3039c03f80b1017a356c290831c80ab0a9c3f88055045e0512037c053007d015601482b3038206fc85181448097005c6cb801f006a005c0258097001e334c2bc8039003a362c04e401f80aa01bc00f80170d4a01c200fc735002e007a038c05500df1c9498440558096005e00980168077043c0484017801e01c4003807f002e023401d80650122107c02a801d055a0c2c10b8c7500b3212c3eb810880ab024420f8071000e175437380550d960a844b283070fae0c544439368807700ec03240558122107c037809c8077015409480170aae01fc00e805911022074975803b0125016603880070baa0a9c9b48091062a0c1410b80fd041a00e202ac071000e015402c88210fa203b4678405980aa155c094803b00fd01560368055012201c4003802719e210342a180fa80ab024401c855700d100ee20f8c9d23c2026a011c10d21c5005e09d82a70d46021407c80f320fe3ffc00684ad096a05ec00b80b50fd20a0c4a84017827a428c4128c6a800b00140098f850372))) (q (ReplayFast.packedGroup 4 0x379466781690201000e00b8003002610f47a740138002004c0088c29001a000c28c810b218614e46428adc802f004c0088015189d004e000800d000a000c3358163078500460068001016e0044002861103f600542858013087a007400b807b0b1a0004002861103f6030400583eb0c3a3d4c08c820501e20ccc84e401d8016000c00b938e80230044009c6110d69004621e80050c2207ec0058003002a004c003801d21923d7ca118010803b002c30a861d003a3d4c008c07b0232004200ec003002a508c20190c68027001430881fb0026001c00bc00b0006100c00b801d21921854863401d8016007430a80771f9d007600e90fc802f005c30a801d841239ca00bc19b01dd004e002861103f6002c00a80c11f0e3074003840b00f600442cf90d90c3a43c2008c003271e00447e383331c35004630e8fd106660202002c001000a0a0c05b800d27a6002c14880811c82100c00b8001002a000c002805b001a02dc29c82831236066c168850b1852335c62740058002000c00a8013218a02bc94e8f4f0302013c00282690166027c3a6834505da0d0c0a6817b1cc60a14864848302ce2cdc7778f9f017200f409b40058002016c002801101d6023200cc00100b607b40464005815e02cc00a858f0009004605780b3002a163c0a780058006) (q (ReplayFast.packedGroup 2 0x11a003c00100b6000400290090016000c0068011002a001c3db874d00262bb419581891236440411b803304ae102420584031baa005c0048019001d005e7ad81191cdd004e09c8003001a001c3db80052012002c00a80130666003c2c680251ec9004e0008045054e14e448d8e4102be19b4389830b01a2) (ReplayFast.packedGroup 1 0x82e9003600040018011000a005400391a106561d3402d81f900f210f40cb818918520854004810b01ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39306 : (runProg 6 (evenMask 217) (s39306,get4 s39306 0) p39306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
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
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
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
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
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
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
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
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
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
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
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
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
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
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39306 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,Z7500,(R u1 Z5 1)⟩,⟨(R u20 Z973 20),(R Z5024 u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1850,(R (R Z5776 u56 56) u120 120),Z1850,Z1850⟩,⟨Z2599,(R Z6782 u68 68),Z2599,Z2599⟩⟩,⟨⟨Z289,Z3882,(R Z7643 u28 28),Z289⟩,⟨(R u71 Z1161 71),(R (R Z5277 u107 107) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),(R Z5968 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2729,(R Z6856 u68 68),Z2729,Z2729⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4382,Z7780,(R (R u74 Z488 74) u76 76)⟩,⟨Z1484,(R (R Z5491 u56 56) u120 120),Z1484,Z1484⟩,⟨Z2207,Z6296,Z2207,Z2207⟩,⟨(R u121 Z3046 121),Z7173,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4684 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,(R Z5680 u109 109),Z1735,Z1735⟩,⟨Z2405,Z6584,Z2405,Z2405⟩,⟨Z3385,Z7287,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3738,Z7539,(R u65 Z27 65)⟩,⟨Z1046,(R (R Z5044 u56 56) u120 120),Z1046,Z1046⟩,⟨Z1885,(R (R Z5803 u107 107) u117 117),Z1885,Z1885⟩,⟨Z2635,(R Z6800 u68 68),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z322 71),Z4098,(R Z7694 u28 28),(R u71 Z322 71)⟩,⟨Z1235,Z5296,Z1235,Z1235⟩,⟨Z2045,Z6036,Z2045,Z2045⟩,⟨(R u126 Z2816 126),(R Z6874 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u28 28),(R Z4500 u117 117),Z7817,(R (R u12 (R Z569 u10 10) 12) u28 28)⟩,⟨(R u96 Z1580 96),(R Z5533 u107 107),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2253,(R Z6364 u28 28),Z2253,Z2253⟩,⟨(R Z3121 u122 122),Z7204,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u96 Z787 96),Z4930,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1760,Z5710,Z1760,Z1760⟩,⟨Z2472,Z6656,Z2472,Z2472⟩,⟨Z3472,(R Z7354 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,Z7581,(R u65 Z67 65)⟩,⟨Z1082,Z5220,Z1082,Z1082⟩,⟨Z1928,(R (R (R Z5829 u56 56) u109 109) u120 120),Z1928,Z1928⟩,⟨Z2658,(R Z6818 u68 68),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z339 7),Z4216,(R Z7735 u28 28),(R u7 Z339 7)⟩,⟨Z1341,Z5444,Z1341,Z1341⟩,⟨(R Z2080 u120 120),Z6176,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2936 57),Z6912,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z637,Z4570,Z7840,Z637⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5557 u107 107),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6448,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R u63 Z3230 63),Z7234,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u65 Z845 65),Z4967,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1803,(R (R (R Z5729 u56 56) u109 109) u120 120),Z1803,Z1803⟩,⟨Z2499,(R Z6720 u68 68),Z2499,Z2499⟩,⟨Z3575,Z7421,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z194,Z3860,Z7608,Z194⟩,⟨(R Z1124 u94 94),(R Z5259 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1969,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1969,Z1969⟩,⟨(R u20 Z2681 20),(R Z6838 u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4335 u107 107),(R Z7753 u28 28),(R u1 Z405 1)⟩,⟨Z1393,(R (R Z5470 u56 56) u120 120),Z1393,Z1393⟩,⟨(R Z2159 u10 10),Z6236,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u121 Z2963 121),Z6957,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z680,(R Z4614 u107 107),Z680,Z680⟩,⟨(R u65 Z1695 65),(R Z5654 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2362 62),Z6512,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3325,Z7258,Z3325,Z3325⟩⟩,⟨⟨(R u90 Z907 90),(R Z5004 u109 109),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1828,(R Z5754 u107 107),Z1828,Z1828⟩,⟨(R u121 Z2541 121),(R Z6757 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,Z7471,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R Z7512 u28 28),(R u1 Z15 1)⟩,⟨(R u20 Z980 20),(R Z5029 u109 109),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1858,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1858,Z1858⟩,⟨(R Z2608 u122 122),(R Z6787 u68 68),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z295,Z3886,(R Z7648 u28 28),Z295⟩,⟨(R u71 Z1169 71),(R (R Z5281 u107 107) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2012 71),(R Z5984 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2738,(R Z6860 u68 68),Z2738,Z2738⟩⟩,⟨⟨(R u12 Z500 12),Z4398,Z7798,(R u12 Z500 12)⟩,⟨(R Z1497 u94 94),Z5497,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2214,(R Z6312 u28 28),Z2214,Z2214⟩,⟨Z3071,Z7184,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1741,(R Z5689 u117 117),Z1741,Z1741⟩,⟨(R u63 Z2413 63),Z6600,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3425,Z7298,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,Z7548,(R u65 Z31 65)⟩,⟨Z1054,(R (R (R Z5051 u56 56) u117 117) u120 120),Z1054,Z1054⟩,⟨Z1895,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1895,Z1895⟩,⟨Z2643,(R Z6804 u68 68),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z327 71),(R Z4108 u117 117),Z7705,(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5301,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2054 u56 56),Z6052,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u63 Z2836 63),(R Z6878 u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z599,(R Z4518 u107 107),Z7821,Z599⟩,⟨(R u96 Z1585 96),Z5540,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u12 Z2257 12),Z6384,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u62 Z3192 62),Z7212,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z799,(R (R Z4934 u56 56) u120 120),Z799,Z799⟩,⟨Z1764,(R (R Z5714 u56 56) u120 120),Z1764,Z1764⟩,⟨Z2481,Z6680,Z2481,Z2481⟩,⟨Z3503,(R Z7360 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3806,(R Z7589 u28 28),(R u65 Z71 65)⟩,⟨Z1101,Z5229,Z1101,Z1101⟩,⟨Z1945,(R (R Z5840 u56 56) u120 120),Z1945,Z1945⟩,⟨Z2662,(R Z6825 u68 68),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z343 7),(R Z4224 u109 109),(R Z7740 u28 28),(R u7 Z343 7)⟩,⟨(R Z1365 u28 28),Z5454,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2086 57),Z6192,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2945 57),Z6918,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4578 u56 56) u120 120),Z7851,(R Z650 u109 109)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R (R Z5562 u109 109) u117 117),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2310,Z6464,Z2310,Z2310⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7244,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z853 65),Z4974,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1816 u107 107),(R Z5734 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2503,(R Z6726 u68 68),Z2503,Z2503⟩,⟨Z3593,(R Z7448 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3864,Z7615,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,Z5263,Z1129,Z1129⟩,⟨Z1974,Z5898,Z1974,Z1974⟩,⟨Z2695,(R (R Z6842 u28 28) u68 68),Z2695,Z2695⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4344,(R Z7757 u28 28),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5475 u107 107),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u74 Z2166 74),Z6248,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6980,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u74 Z691 74),(R (R Z4636 u109 109) u117 117),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R u65 Z1703 65),(R (R Z5660 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2368 62),Z6532,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3333,Z7266,Z3333,Z3333⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5009 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1833,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1833,Z1833⟩,⟨(R Z2556 u117 117),(R Z6761 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3644,Z7483,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,Z7518,(R u65 Z19 65)⟩,⟨(R u20 Z989 20),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1867 u68 68),(R (R Z5791 u107 107) u109 109),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2613,(R Z6791 u68 68),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z305 7),Z4064,Z7659,(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R Z5287 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),(R Z6000 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2772,(R Z6864 u68 68),Z2772,Z2772⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4411 u56 56) u120 120),Z7804,(R (R Z541 u76 76) u107 107)⟩,⟨(R u62 Z1520 62),(R Z5504 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2245,Z6328,Z2245,Z2245⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7192 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4723 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1749,(R (R Z5695 u56 56) u120 120),Z1749,Z1749⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6620,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3439,(R Z7322 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z7561,Z35⟩,⟨(R Z1073 u117 117),Z5210,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1920 u117 117),(R Z5817 u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2647,(R Z6810 u68 68),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z331 71),Z4116,Z7714,(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),(R (R Z5310 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2061,Z6068,Z2061,Z2061⟩,⟨(R u63 Z2843 63),(R Z6883 u68 68),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z615,(R (R Z4542 u56 56) u120 120),Z7825,Z615⟩,⟨(R u96 Z1639 96),(R Z5547 u117 117),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u12 Z2261 12),Z6408,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 Z3197 126),Z7219,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z811,Z4956,Z811,Z811⟩,⟨Z1787,(R Z5719 u107 107),Z1787,Z1787⟩,⟨Z2486,Z6704,Z2486,Z2486⟩,⟨Z3519,(R Z7401 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3825,(R Z7593 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1106,Z5233,Z1106,Z1106⟩,⟨Z1956,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1956,Z1956⟩,⟨Z2666,(R Z6830 u68 68),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4244 u56 56) u120 120),(R Z7744 u28 28),(R u71 Z364 71)⟩,⟨Z1375,(R Z5460 u117 117),Z1375,Z1375⟩,⟨(R u57 Z2095 57),Z6204,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),(R Z6922 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z656,(R (R Z4592 u107 107) u109 109),Z656,Z656⟩,⟨(R u1 Z1668 1),Z5570,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2319 u61 61),Z6484,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3317,(R Z7249 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z864,Z4991,Z864,Z864⟩,⟨Z1820,(R Z5739 u117 117),Z1820,Z1820⟩,⟨Z2507,(R Z6748 u68 68),Z2507,Z2507⟩,⟨Z3601,(R Z7452 u28 28),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3874,Z7627,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5268 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),Z5918,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6846 u28 28) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4356 u117 117),(R Z7762 u28 28),(R u65 Z431 65)⟩,⟨Z1455,(R Z5479 u107 107),Z1455,Z1455⟩,⟨(R u74 Z2177 74),Z6264,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u57 Z3021 57),(R Z6993 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4642 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1718,(R Z5668 u117 117),Z1718,Z1718⟩,⟨(R u126 Z2391 126),(R Z6552 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3372,Z7270,Z3372,Z3372⟩⟩,⟨⟨Z958,Z5014,Z958,Z958⟩,⟨Z1837,(R (R Z5764 u109 109) u117 117),Z1837,Z1837⟩,⟨Z2581,(R Z6768 u68 68),Z2581,Z2581⟩,⟨Z3656,(R Z7491 u28 28),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R Z7526 u28 28),(R u65 Z23 65)⟩,⟨Z1032,(R Z5038 u117 117),Z1032,Z1032⟩,⟨Z1871,(R Z5796 u107 107),Z1871,Z1871⟩,⟨Z2629,(R (R Z6796 u28 28) u68 68),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z318 71),Z4080,Z7683,(R u71 Z318 71)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5292,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2024,(R Z6016 u68 68),Z2024,Z2024⟩,⟨(R u62 Z2789 62),(R Z6868 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4478 u107 107),Z7810,(R u12 Z551 12)⟩,⟨(R u63 Z1568 63),(R Z5524 u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u12 Z2249 12),Z6348,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3117,Z7199,Z3117,Z3117⟩⟩,⟨⟨Z754,Z4926,Z754,Z754⟩,⟨Z1755,(R Z5703 u117 117),Z1755,Z1755⟩,⟨Z2454,Z6640,Z2454,Z2454⟩,⟨Z3454,(R Z7333 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,Z7566,(R u1 Z41 1)⟩,⟨Z1077,Z5215,Z1077,Z1077⟩,⟨Z1924,(R Z5821 u109 109),Z1924,Z1924⟩,⟨Z2652,(R Z6814 u68 68),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z335 7),Z4209,Z7728,(R u7 Z335 7)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z5427 u117 117),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2074,Z6084,Z2074,Z2074⟩,⟨(R (R Z2874 u117 117) u120 120),Z6906,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z623,(R Z4554 u107 107),Z7831,Z623⟩,⟨(R u96 Z1649 96),(R Z5552 u107 107),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2282,Z6424,Z2282,Z2282⟩,⟨(R u126 Z3207 126),Z7224,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z828 1),Z4960,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1791,(R Z5725 u109 109),Z1791,Z1791⟩,⟨Z2493,(R Z6714 u68 68),Z2493,Z2493⟩,⟨Z3528,Z7412,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,Z7597,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1115,(R Z5254 u117 117),Z1115,Z1115⟩,⟨Z1963,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1963,Z1963⟩,⟨Z2674,(R Z6834 u68 68),Z2674,Z2674⟩⟩,⟨⟨(R Z386 u68 68),Z4330,(R Z7749 u28 28),(R Z386 u68 68)⟩,⟨Z1389,Z5466,Z1389,Z1389⟩,⟨(R u121 Z2119 121),Z6216,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2959 121),Z6946,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z675 u10 10),(R (R Z4608 u107 107) u117 117),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R u1 Z1678 1),(R (R Z5578 u56 56) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2354 62),(R Z6496 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3321,(R Z7253 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z889 u26 26),(R (R Z4999 u56 56) u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1824,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1824,Z1824⟩,⟨(R u57 Z2518 57),(R Z6753 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3610,Z7465,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z269,Z3878,Z7632,Z269⟩,⟨(R u7 Z1146 7),Z5272,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),Z5942,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2722,(R Z6851 u68 68),Z2722,Z2722⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4362,(R Z7766 u28 28),(R u90 (R u74 Z483 74) 90)⟩,⟨(R Z1469 u61 61),(R (R (R Z5485 u56 56) u109 109) u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2196,Z6281,Z2196,Z2196⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6999 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4662 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,(R Z5673 u107 107),Z1726,Z1726⟩,⟨Z2401,(R Z6568 u28 28),Z2401,Z2401⟩,⟨Z3378,Z7278,Z3378,Z3378⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5018 u56 56) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1845,Z5769,Z1845,Z1845⟩,⟨Z2589,(R Z6775 u68 68),Z2589,Z2589⟩,⟨Z3666,Z7496,Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,Z7503,(R u1 Z6 1)⟩,⟨(R u20 Z974 20),(R (R Z5025 u107 107) u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1852,Z5777,Z1852,Z1852⟩,⟨Z2602,(R (R Z6783 u28 28) u68 68),Z2602,Z2602⟩⟩,⟨⟨Z292,Z3883,(R Z7645 u28 28),Z292⟩,⟨(R u71 Z1163 71),(R Z5278 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),(R Z5972 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2731,(R Z6857 u68 68),Z2731,Z2731⟩⟩,⟨⟨Z493,(R Z4386 u107 107),Z7785,Z493⟩,⟨Z1487,Z5492,Z1487,Z1487⟩,⟨Z2210,Z6300,Z2210,Z2210⟩,⟨(R u121 Z3048 121),Z7174,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4696 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1736,(R (R Z5683 u109 109) u117 117),Z1736,Z1736⟩,⟨(R u63 Z2407 63),Z6588,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3386,Z7288,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,Z7541,(R u65 Z28 65)⟩,⟨Z1047,Z5045,Z1047,Z1047⟩,⟨Z1888,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1888,Z1888⟩,⟨Z2637,(R Z6801 u68 68),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z324 71),Z4099,(R Z7695 u28 28),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),Z5298,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2048,Z6040,Z2048,Z2048⟩,⟨(R u126 Z2818 126),(R Z6875 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R u12 (R Z570 u10 10) 12) u28 28),(R (R Z4502 u56 56) u120 120),Z7818,(R (R u12 (R Z570 u10 10) 12) u28 28)⟩,⟨(R u96 Z1581 96),Z5537,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2254,Z6368,Z2254,Z2254⟩,⟨(R Z3123 u122 122),(R Z7205 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z788,Z4931,Z788,Z788⟩,⟨Z1761,Z5711,Z1761,Z1761⟩,⟨(R Z2475 u64 64),Z6664,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3495,(R Z7357 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3801,Z7584,(R u65 Z68 65)⟩,⟨Z1086,Z5224,Z1086,Z1086⟩,⟨Z1931,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z1931,Z1931⟩,⟨Z2659,(R (R Z6819 u28 28) u68 68),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z340 7),(R Z4218 u107 107),(R Z7737 u28 28),(R u7 Z340 7)⟩,⟨Z1358,(R Z5445 u107 107),Z1358,Z1358⟩,⟨(R Z2081 u120 120),Z6180,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2939 57),Z6913,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z646,(R Z4573 u117 117),Z7841,Z646⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z5559 u109 109),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6452,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u63 Z3231 63),(R Z7238 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z847 65),Z4969,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1813 u107 107),(R Z5730 u109 109),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2500,(R (R Z6721 u28 28) u68 68),Z2500,Z2500⟩,⟨Z3579,Z7440,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3861,Z7610,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5260 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1971,(R Z5874 u68 68),Z1971,Z1971⟩,⟨(R u20 Z2682 20),(R (R Z6839 u28 28) u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4338 u109 109),(R Z7754 u28 28),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5471,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R Z2160 u10 10),Z6240,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6961 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u74 Z683 74),(R Z4616 u107 107),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u65 Z1698 65),(R Z5655 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2364 62),Z6516,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3326,Z7261,Z3326,Z3326⟩⟩,⟨⟨(R u90 Z908 90),Z5005,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1829,(R Z5755 u107 107),Z1829,Z1829⟩,⟨(R u121 Z2542 121),(R Z6758 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,Z7475,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,Z7513,(R u1 Z16 1)⟩,⟨(R u20 Z982 20),(R Z5030 u109 109),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1861,(R Z5784 u117 117),Z1861,Z1861⟩,⟨(R Z2610 u122 122),(R Z6788 u68 68),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z296,Z4054,(R Z7649 u28 28),Z296⟩,⟨(R u71 Z1171 71),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2013 71),(R Z5988 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2740 u61 61),(R Z6861 u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u12 Z503 12),Z4402,Z7799,(R u12 Z503 12)⟩,⟨(R Z1498 u94 94),(R Z5499 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2242,Z6316,Z2242,Z2242⟩,⟨(R Z3092 u64 64),Z7185,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1743,(R (R Z5690 u56 56) u120 120),Z1743,Z1743⟩,⟨Z2423,Z6604,Z2423,Z2423⟩,⟨Z3430,Z7304,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,Z7553,(R u65 Z32 65)⟩,⟨Z1060,(R Z5052 u117 117),Z1060,Z1060⟩,⟨Z1897,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z1897,Z1897⟩,⟨Z2644,(R Z6805 u68 68),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4110 u56 56) u120 120),Z7707,(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5304 u56 56) u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2055 u56 56),Z6056,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u63 Z2839 63),(R Z6879 u68 68),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z605,(R Z4524 u109 109),Z7822,Z605⟩,⟨(R Z1605 u127 127),(R Z5542 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u12 Z2258 12),Z6392,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u62 Z3193 62),Z7213,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u96 Z800 96),Z4935,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1765,Z5715,Z1765,Z1765⟩,⟨Z2482,Z6688,Z2482,Z2482⟩,⟨Z3505,Z7367,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3808,(R Z7590 u28 28),Z88⟩,⟨Z1102,Z5230,Z1102,Z1102⟩,⟨Z1951,Z5841,Z1951,Z1951⟩,⟨Z2663,(R Z6826 u68 68),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z344 7),Z4228,(R Z7741 u28 28),(R u7 Z344 7)⟩,⟨Z1369,(R Z5455 u107 107),Z1369,Z1369⟩,⟨(R u57 Z2089 57),(R Z6193 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),Z6919,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4579 u56 56) u120 120),Z7852,(R Z651 u109 109)⟩,⟨Z1659,(R (R (R Z5563 u56 56) u109 109) u120 120),Z1659,Z1659⟩,⟨Z2313,Z6468,Z2313,Z2313⟩,⟨(R u126 Z3302 126),Z7245,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4975 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1817 u107 107),(R (R Z5735 u56 56) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2504,(R Z6727 u68 68),Z2504,Z2504⟩,⟨Z3595,(R Z7449 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3866,Z7622,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5264 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1975,Z5902,Z1975,Z1975⟩,⟨Z2700,(R (R Z6843 u28 28) u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z424 65),Z4346,(R Z7759 u28 28),(R u65 Z424 65)⟩,⟨Z1447,(R Z5476 u107 107),Z1447,Z1447⟩,⟨(R u74 Z2171 74),Z6252,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3018,Z6988,Z3018,Z3018⟩⟩,⟨⟨(R u74 Z696 74),(R (R (R Z4637 u56 56) u109 109) u120 120),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u65 Z1704 65),Z5661,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2386 126),(R Z6536 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3337,Z7267,Z3337,Z3337⟩⟩,⟨⟨Z917,Z5010,Z917,Z917⟩,⟨Z1834,(R Z5759 u107 107),Z1834,Z1834⟩,⟨Z2560,(R Z6762 u68 68),Z2560,Z2560⟩,⟨Z3645,Z7484,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,Z7520,(R u65 Z20 65)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z5034 u109 109),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R Z1868 u68 68),(R (R (R Z5792 u107 107) u109 109) u117 117),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2619,(R Z6793 u68 68),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z314 7),Z4074,Z7663,(R u7 Z314 7)⟩,⟨Z1182,(R (R Z5288 u109 109) u117 117),Z1182,Z1182⟩,⟨(R u71 Z2021 71),(R Z6004 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2777 62),(R Z6865 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4412 u56 56) u120 120),Z7806,(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1521 u26 26) u32 32),(R (R Z5506 u56 56) u120 120),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R u12 Z2246 12),Z6332,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3105,Z7193,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4724 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1750,Z5696,Z1750,Z1750⟩,⟨(R (R Z2451 u109 109) u127 127),Z6628,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3443,Z7324,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,Z7562,(R u1 Z36 1)⟩,⟨(R Z1074 u117 117),Z5211,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5818 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2648,(R Z6811 u68 68),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z332 71),Z4195,Z7719,(R u71 Z332 71)⟩,⟨(R u121 Z1279 121),(R Z5422 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2067,Z6072,Z2067,Z2067⟩,⟨(R Z2848 u56 56),Z6901,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z618,(R (R Z4544 u56 56) u120 120),Z7827,Z618⟩,⟨(R u96 Z1640 96),(R (R Z5548 u56 56) u120 120),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u12 Z2262 12),(R Z6412 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u126 Z3198 126),Z7220,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4957 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R (R Z5721 u107 107) u117 117),Z1788,Z1788⟩,⟨Z2487,Z6705,Z2487,Z2487⟩,⟨Z3521,Z7407,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R Z7594 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,Z5248,Z1108,Z1108⟩,⟨Z1957,(R Z5848 u117 117),Z1957,Z1957⟩,⟨Z2668,(R Z6831 u68 68),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z368 71),Z4248,(R Z7745 u28 28),(R u71 Z368 71)⟩,⟨Z1378,(R (R Z5461 u56 56) u120 120),Z1378,Z1378⟩,⟨(R u57 Z2097 57),Z6208,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2956 121),Z6923,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z661,(R Z4594 u107 107),Z661,Z661⟩,⟨(R u1 Z1672 1),(R (R Z5574 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2320 u61 61),Z6488,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3318,(R Z7250 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u20 Z868 20),Z4992,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1821,(R (R Z5740 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u57 Z2509 57),(R Z6750 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3603,Z7461,Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z247,Z3875,Z7628,Z247⟩,⟨(R u7 Z1141 7),(R Z5269 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),Z5926,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6847 u28 28) u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z4358 u56 56) u120 120),(R Z7763 u28 28),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1459,(R Z5482 u109 109),Z1459,Z1459⟩,⟨(R u74 Z2180 74),Z6268,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u57 Z3022 57),(R Z6995 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4644 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1720,(R (R Z5669 u56 56) u120 120),Z1720,Z1720⟩,⟨(R u126 Z2393 126),(R Z6556 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3373,Z7273,Z3373,Z3373⟩⟩,⟨⟨Z961,Z5015,Z961,Z961⟩,⟨Z1838,(R (R (R Z5765 u56 56) u109 109) u120 120),Z1838,Z1838⟩,⟨Z2582,(R (R Z6769 u28 28) u68 68),Z2582,Z2582⟩,⟨Z3661,Z7492,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R Z7528 u28 28),(R u65 Z24 65)⟩,⟨Z1034,(R (R Z5039 u56 56) u120 120),Z1034,Z1034⟩,⟨Z1873,(R (R Z5798 u107 107) u117 117),Z1873,Z1873⟩,⟨Z2630,(R Z6797 u68 68),Z2630,Z2630⟩⟩,⟨⟨(R u71 Z319 71),(R Z4086 u107 107),Z7685,(R u71 Z319 71)⟩,⟨(R u96 Z1210 96),Z5293,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2030,(R Z6020 u68 68),Z2030,Z2030⟩,⟨(R u62 Z2790 62),(R Z6870 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4484 u109 109),Z7812,(R u12 Z553 12)⟩,⟨(R u63 Z1571 63),Z5527,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2250,Z6352,Z2250,Z2250⟩,⟨(R Z3118 u122 122),Z7200,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z758,Z4927,Z758,Z758⟩,⟨Z1757,(R (R Z5705 u56 56) u120 120),Z1757,Z1757⟩,⟨Z2459,Z6644,Z2459,Z2459⟩,⟨Z3456,(R Z7343 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,(R Z7568 u28 28),(R u1 Z42 1)⟩,⟨Z1078,Z5216,Z1078,Z1078⟩,⟨Z1925,(R (R (R Z5825 u56 56) u109 109) u120 120),Z1925,Z1925⟩,⟨Z2655,(R Z6815 u68 68),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z336 7),Z4211,Z7732,(R u7 Z336 7)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R (R Z5428 u56 56) u120 120),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R Z2077 u120 120),Z6092,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6907 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z625,(R Z4560 u109 109),Z7832,Z625⟩,⟨(R u96 Z1650 96),(R Z5553 u107 107),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2285,Z6428,Z2285,Z2285⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7225,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u1 Z830 1),(R Z4962 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1792,(R Z5726 u109 109),Z1792,Z1792⟩,⟨Z2495,(R Z6716 u68 68),Z2495,Z2495⟩,⟨Z3531,(R Z7413 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3854,Z7603,(R u20 Z157 20)⟩,⟨Z1118,(R (R Z5255 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1965,(R (R Z5860 u56 56) u120 120),Z1965,Z1965⟩,⟨(R u20 Z2675 20),(R Z6835 u68 68),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z387,Z4331,(R Z7750 u28 28),Z387⟩,⟨Z1390,Z5467,Z1390,Z1390⟩,⟨(R (R Z2131 u107 107) u109 109),Z6220,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u121 Z2960 121),(R Z6949 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z677 u10 10),(R (R (R Z4609 u56 56) u107 107) u120 120),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R u65 Z1689 65),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2356 62),Z6500,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3322,(R Z7254 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u90 Z895 90),Z5000,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1825,(R Z5748 u117 117),Z1825,Z1825⟩,⟨(R u57 Z2521 57),(R (R Z6754 u28 28) u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3611,Z7466,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z270,Z3879,(R Z7633 u28 28),Z270⟩,⟨(R u7 Z1148 7),(R Z5273 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),Z5950,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2723,(R Z6852 u68 68),Z2723,Z2723⟩⟩,⟨⟨(R u74 Z484 74),Z4376,(R Z7767 u28 28),(R u74 Z484 74)⟩,⟨(R Z1470 u61 61),(R Z5486 u109 109),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2198,Z6284,Z2198,Z2198⟩,⟨(R u57 Z3032 57),Z7012,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4663 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,(R (R Z5676 u107 107) u117 117),Z1729,Z1729⟩,⟨Z2402,Z6572,Z2402,Z2402⟩,⟨Z3380,Z7279,Z3380,Z3380⟩⟩,⟨⟨(R Z968 u84 84),Z5019,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1846,(R Z5770 u117 117),Z1846,Z1846⟩,⟨Z2590,(R Z6777 u68 68),Z2590,Z2590⟩,⟨Z3670,Z7497,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3696,Z7508,(R u1 Z7 1)⟩,⟨(R u20 Z976 20),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1855,(R Z5779 u117 117),Z1855,Z1855⟩,⟨Z2605,(R Z6785 u68 68),Z2605,Z2605⟩⟩,⟨⟨Z293,Z3884,(R Z7646 u28 28),Z293⟩,⟨(R u71 Z1165 71),(R Z5279 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2007 71),(R Z5976 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2732,(R Z6858 u68 68),Z2732,Z2732⟩⟩,⟨⟨(R u12 Z496 12),(R Z4390 u109 109),Z7792,(R u12 Z496 12)⟩,⟨(R Z1495 u94 94),(R Z5495 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2212,Z6304,Z2212,Z2212⟩,⟨(R u121 Z3059 121),(R Z7178 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4698 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1737,(R (R (R Z5684 u56 56) u109 109) u120 120),Z1737,Z1737⟩,⟨(R u63 Z2409 63),Z6592,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3388,Z7290,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3753,Z7544,(R u65 Z29 65)⟩,⟨Z1049,(R Z5047 u117 117),Z1049,Z1049⟩,⟨Z1893,(R Z5805 u107 107),Z1893,Z1893⟩,⟨Z2640,(R Z6802 u68 68),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z325 71),Z4102,(R Z7696 u28 28),(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5299 u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2052,Z6044,Z2052,Z2052⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6876 u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4514,Z7819,(R (R u12 Z571 12) u28 28)⟩,⟨(R u96 Z1582 96),(R Z5538 u117 117),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u12 Z2255 12),Z6376,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7210,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u96 Z794 96),Z4932,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1762,Z5712,Z1762,Z1762⟩,⟨(R Z2477 u64 64),Z6672,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3500,(R Z7358 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3803,Z7586,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1088,Z5225,Z1088,Z1088⟩,⟨Z1936,(R (R Z5833 u109 109) u117 117),Z1936,Z1936⟩,⟨Z2660,(R Z6821 u68 68),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z341 7),(R Z4220 u107 107),(R Z7738 u28 28),(R u7 Z341 7)⟩,⟨(R Z1363 u28 28),(R (R Z5451 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2082 u120 120),Z6184,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2940 57),Z6914,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z647 u109 109),(R Z4575 u117 117),Z7844,(R Z647 u109 109)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z5560 u109 109),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R Z2294 u76 76),(R Z6456 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7240,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4971 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,Z5732,Z1814,Z1814⟩,⟨Z2501,(R Z6723 u68 68),Z2501,Z2501⟩,⟨Z3589,(R Z7445 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3862,Z7613,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u94 94),Z5261,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1972,Z5878,Z1972,Z1972⟩,⟨(R u20 Z2686 20),(R (R Z6840 u28 28) u68 68),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4340 u109 109),(R Z7755 u28 28),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u90 Z1424 90),(R (R Z5473 u107 107) u109 109),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2161 u10 10),Z6244,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6976,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u74 Z685 74),(R Z4624 u109 109),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u65 Z1700 65),Z5656,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2365 62),Z6524,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3327,Z7262,Z3327,Z3327⟩⟩,⟨⟨Z909,Z5006,Z909,Z909⟩,⟨Z1830,(R Z5756 u107 107),Z1830,Z1830⟩,⟨(R u121 Z2547 121),(R Z6759 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,Z7479,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,Z7515,(R u1 Z17 1)⟩,⟨(R u20 Z983 20),(R Z5031 u109 109),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1865,(R (R Z5786 u56 56) u120 120),Z1865,Z1865⟩,⟨(R Z2611 u122 122),(R Z6789 u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z297,Z4056,(R Z7650 u28 28),Z297⟩,⟨(R u71 Z1172 71),(R Z5283 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2016 71),(R (R Z5992 u28 28) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2741 u61 61),(R Z6862 u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z519,(R Z4406 u117 117),Z7800,Z519⟩,⟨(R u62 Z1509 62),(R (R Z5500 u56 56) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2243,Z6320,Z2243,Z2243⟩,⟨(R (R Z3093 u28 28) u64 64),Z7188,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4716 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1744,Z5691,Z1744,Z1744⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6612,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3434,Z7308,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,Z7557,(R u65 Z33 65)⟩,⟨Z1070,(R (R Z5054 u56 56) u120 120),Z1070,Z1070⟩,⟨Z1898,(R (R Z5812 u107 107) u117 117),Z1898,Z1898⟩,⟨Z2645,(R Z6807 u68 68),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4112 u56 56) u120 120),Z7708,(R u71 Z329 71)⟩,⟨(R u121 Z1274 121),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2057,Z6060,Z2057,Z2057⟩,⟨(R u63 Z2840 63),(R Z6880 u68 68),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z606,Z4528,Z7823,Z606⟩,⟨(R u96 Z1637 96),Z5544,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2259,Z6400,Z2259,Z2259⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7216,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4952,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1773,(R (R Z5717 u107 107) u109 109),Z1773,Z1773⟩,⟨Z2484,Z6692,Z2484,Z2484⟩,⟨Z3512,Z7398,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R Z7591 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R Z5231 u117 117),Z1103,Z1103⟩,⟨Z1953,(R Z5843 u117 117),Z1953,Z1953⟩,⟨Z2664,(R Z6827 u68 68),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z362 71),(R Z4240 u117 117),(R Z7742 u28 28),(R u71 Z362 71)⟩,⟨Z1372,Z5457,Z1372,Z1372⟩,⟨(R u57 Z2091 57),(R Z6196 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6920,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z652,Z4582,Z652,Z652⟩,⟨(R u1 Z1663 1),(R Z5564 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2316 u61 61),Z6472,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7246,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4976 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,Z5736,Z1818,Z1818⟩,⟨Z2505,(R Z6728 u68 68),Z2505,Z2505⟩,⟨Z3596,(R Z7450 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3868,Z7623,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5265 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1976,Z5906,Z1976,Z1976⟩,⟨Z2706,(R (R Z6844 u28 28) u68 68),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z427 65),Z4350,(R Z7760 u28 28),(R u65 Z427 65)⟩,⟨Z1448,(R (R Z5477 u107 107) u117 117),Z1448,Z1448⟩,⟨Z2173,(R Z6256 u28 28),Z2173,Z2173⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6990,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4639 u56 56) u109 109) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1706,(R Z5663 u107 107),Z1706,Z1706⟩,⟨(R u126 Z2388 126),(R Z6544 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3339,Z7268,Z3339,Z3339⟩⟩,⟨⟨(R u20 Z926 20),(R Z5012 u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1835,(R Z5761 u109 109),Z1835,Z1835⟩,⟨Z2572,(R Z6765 u68 68),Z2572,Z2572⟩,⟨Z3649,Z7489,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,Z7521,(R u65 Z21 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z5036,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z1869 u68 68),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2620,(R Z6794 u68 68),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z316 7),Z4076,Z7665,(R u7 Z316 7)⟩,⟨(R u20 Z1183 20),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u71 Z2022 71),(R Z6008 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2780 62),(R Z6866 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4416,Z7808,(R (R Z544 u76 76) u107 107)⟩,⟨Z1553,Z5521,Z1553,Z1553⟩,⟨Z2247,Z6336,Z2247,Z2247⟩,⟨Z3114,Z7197,Z3114,Z3114⟩⟩,⟨⟨(R u71 Z749 71),Z4922,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1752,(R (R Z5699 u56 56) u120 120),Z1752,Z1752⟩,⟨(R (R Z2452 u107 107) u127 127),Z6632,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3446,Z7326,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3775,Z7563,(R u1 Z38 1)⟩,⟨(R Z1075 u117 117),Z5212,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5819 u109 109) u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2649,(R Z6812 u68 68),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z333 71),Z4196,Z7723,(R u71 Z333 71)⟩,⟨(R u121 Z1280 121),(R Z5423 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2069,Z6076,Z2069,Z2069⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6903,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z620,Z4546,Z7828,Z620⟩,⟨(R u96 Z1641 96),Z5549,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2279,Z6416,Z2279,Z2279⟩,⟨(R u126 Z3201 126),Z7222,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4958 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1789,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1789,Z1789⟩,⟨Z2489,Z6708,Z2489,Z2489⟩,⟨Z3522,Z7408,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,(R Z7595 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1109,(R Z5249 u107 107),Z1109,Z1109⟩,⟨Z1961,(R (R Z5850 u56 56) u120 120),Z1961,Z1961⟩,⟨Z2669,(R Z6832 u68 68),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z369 71),Z4322,(R Z7746 u28 28),(R u71 Z369 71)⟩,⟨Z1384,Z5462,Z1384,Z1384⟩,⟨(R u57 Z2100 57),Z6209,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2957 121),(R Z6936 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z666,(R Z4598 u107 107),Z666,Z666⟩,⟨(R u1 Z1674 1),Z5575,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2348,Z6489,Z2348,Z2348⟩,⟨Z3319,(R Z7251 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u20 Z877 20),(R Z4994 u109 109),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1822,Z5741,Z1822,Z1822⟩,⟨(R u57 Z2512 57),(R Z6751 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3608,Z7463,Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z267,Z3876,Z7630,Z267⟩,⟨(R u7 Z1143 7),Z5270,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),Z5930,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6848 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u74 Z473 74),(R (R Z4359 u56 56) u120 120),(R Z7764 u28 28),(R u74 Z473 74)⟩,⟨Z1461,(R Z5483 u109 109),Z1461,Z1461⟩,⟨(R Z2183 u122 122),Z6272,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6996 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z713 7),Z4652,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,Z5670,Z1723,Z1723⟩,⟨(R u126 Z2394 126),(R Z6560 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3375,Z7274,Z3375,Z3375⟩⟩,⟨⟨(R Z964 u84 84),Z5016,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1843,(R Z5766 u109 109),Z1843,Z1843⟩,⟨Z2586,(R Z6770 u68 68),Z2586,Z2586⟩,⟨Z3663,Z7493,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R Z7529 u28 28),(R u65 Z25 65)⟩,⟨Z1038,Z5040,Z1038,Z1038⟩,⟨Z1876,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1876,Z1876⟩,⟨Z2632,(R Z6798 u68 68),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z320 71),(R Z4092 u109 109),(R Z7690 u28 28),(R u71 Z320 71)⟩,⟨(R u96 Z1222 96),(R Z5294 u117 117),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2035,(R Z6024 u68 68),Z2035,Z2035⟩,⟨(R u62 Z2792 62),(R Z6871 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u12 Z555 12),Z4486,Z7813,(R u12 Z555 12)⟩,⟨(R u63 Z1572 63),(R Z5528 u117 117),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u12 Z2251 12),Z6356,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3119 u122 122),Z7202,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u12 Z771 12),(R Z4928 u107 107),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1758,(R Z5708 u107 107),Z1758,Z1758⟩,⟨Z2461,Z6648,Z2461,Z2461⟩,⟨Z3458,Z7349,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3782,(R Z7578 u28 28),(R u1 Z45 1)⟩,⟨Z1079,(R Z5218 u117 117),Z1079,Z1079⟩,⟨Z1926,(R Z5826 u109 109),Z1926,Z1926⟩,⟨Z2656,(R Z6816 u68 68),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z337 7),Z4212,(R Z7733 u28 28),(R u7 Z337 7)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5429,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2078,Z6100,Z2078,Z2078⟩,⟨(R (R Z2876 u120 120) u127 127),Z6909,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z628,Z4564,Z7834,Z628⟩,⟨(R u96 Z1651 96),(R (R Z5555 u107 107) u117 117),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6432,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R u63 Z3228 63),Z7227,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4963 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,(R Z5727 u109 109),Z1794,Z1794⟩,⟨Z2497,(R Z6717 u68 68),Z2497,Z2497⟩,⟨Z3550,Z7419,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3858,Z7605,(R u20 (R u12 Z158 12) 20)⟩,⟨Z1121,Z5256,Z1121,Z1121⟩,⟨Z1966,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1966,Z1966⟩,⟨(R u20 Z2676 20),(R Z6836 u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u1 Z398 1),Z4332,(R Z7751 u28 28),(R u1 Z398 1)⟩,⟨Z1391,Z5468,Z1391,Z1391⟩,⟨Z2136,Z6224,Z2136,Z2136⟩,⟨(R u121 Z2961 121),Z6955,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z678 u10 10),(R (R (R Z4610 u56 56) u107 107) u120 120),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R u65 Z1692 65),(R (R Z5584 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2358 62),Z6504,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3323,(R Z7255 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z897,Z5002,Z897,Z897⟩,⟨Z1826,(R (R Z5750 u56 56) u120 120),Z1826,Z1826⟩,⟨(R u57 Z2522 57),(R Z6755 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3613,Z7469,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z287,Z3880,Z7639,Z287⟩,⟨(R u7 Z1149 7),(R (R Z5274 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),(R Z5956 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2725,(R Z6854 u68 68),Z2725,Z2725⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4378,(R Z7768 u28 28),(R u90 (R u74 Z485 74) 90)⟩,⟨(R Z1472 u61 61),Z5489,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2200,Z6288,Z2200,Z2200⟩,⟨(R u57 Z3033 57),Z7018,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4682 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1732,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1732,Z1732⟩,⟨Z2403,Z6576,Z2403,Z2403⟩,⟨Z3382,Z7283,Z3382,Z3382⟩⟩,⟨⟨Z969,(R Z5022 u107 107),Z969,Z969⟩,⟨Z1847,(R (R Z5771 u56 56) u120 120),Z1847,Z1847⟩,⟨Z2593,(R Z6779 u68 68),Z2593,Z2593⟩,⟨Z3675,Z7498,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3707,Z7510,(R u1 Z11 1)⟩,⟨(R u20 Z977 20),(R Z5027 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1856,(R (R Z5780 u56 56) u120 120),Z1856,Z1856⟩,⟨(R Z2607 u122 122),(R Z6786 u68 68),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z294,Z3885,(R Z7647 u28 28),Z294⟩,⟨(R u71 Z1167 71),(R Z5280 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2010 71),(R Z5980 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2735,(R Z6859 u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u12 Z499 12),(R Z4392 u109 109),Z7796,(R u12 Z499 12)⟩,⟨(R Z1496 u94 94),(R (R Z5496 u56 56) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2213,Z6308,Z2213,Z2213⟩,⟨(R (R Z3069 u107 107) u127 127),Z7179,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4699 u56 56) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1740,(R Z5685 u109 109),Z1740,Z1740⟩,⟨(R u63 Z2411 63),Z6596,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3390,(R Z7297 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,Z7547,(R u65 Z30 65)⟩,⟨Z1051,(R (R Z5048 u56 56) u120 120),Z1051,Z1051⟩,⟨Z1894,(R (R Z5807 u107 107) u117 117),Z1894,Z1894⟩,⟨Z2642,(R Z6803 u68 68),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z326 71),(R Z4106 u117 117),Z7697,(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5300 u56 56) u120 120),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2053 u56 56),Z6048,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2825,(R Z6877 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R (R u12 (R Z572 u10 10) 12) u28 28),Z4516,Z7820,(R (R u12 (R Z572 u10 10) 12) u28 28)⟩,⟨(R u96 Z1584 96),(R (R Z5539 u56 56) u120 120),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2256,Z6380,Z2256,Z2256⟩,⟨(R u62 Z3191 62),Z7211,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u96 Z798 96),(R Z4933 u117 117),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1763,(R Z5713 u117 117),Z1763,Z1763⟩,⟨(R Z2480 u64 64),Z6676,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3501,(R Z7359 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3805,(R Z7588 u28 28),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1098,(R Z5227 u109 109),Z1098,Z1098⟩,⟨Z1937,(R (R (R Z5835 u56 56) u109 109) u120 120),Z1937,Z1937⟩,⟨Z2661,(R Z6822 u68 68),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z342 7),(R Z4221 u109 109),(R Z7739 u28 28),(R u7 Z342 7)⟩,⟨(R Z1364 u28 28),Z5452,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2083,Z6188,Z2083,Z2083⟩,⟨(R u57 Z2941 57),Z6915,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z649 u109 109),(R Z4576 u117 117),Z7849,(R Z649 u109 109)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z5561 u109 109),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2304,Z6460,Z2304,Z2304⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7241,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4973,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1815 u107 107),Z5733,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2502,(R Z6724 u68 68),Z2502,Z2502⟩,⟨Z3591,(R Z7446 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3863,Z7614,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u94 94),Z5262,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1973,Z5886,Z1973,Z1973⟩,⟨Z2694,(R (R Z6841 u28 28) u68 68),Z2694,Z2694⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4343,(R Z7756 u28 28),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u96 Z1427 96),(R Z5474 u107 107),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2162 u10 10),Z6245,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6978,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u74 Z689 74),(R Z4628 u109 109),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u65 Z1701 65),(R Z5659 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2367 62),Z6528,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3328,Z7265,Z3328,Z3328⟩⟩,⟨⟨(R u90 Z910 90),(R Z5008 u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1831,(R (R Z5757 u107 107) u117 117),Z1831,Z1831⟩,⟨(R u121 Z2548 121),(R Z6760 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,Z7480,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,Z7516,(R u1 Z18 1)⟩,⟨(R u20 Z986 20),(R (R Z5032 u109 109) u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1866 u68 68),(R (R Z5790 u107 107) u109 109),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R Z2612 u122 122),(R Z6790 u68 68),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z298,Z4062,Z7658,Z298⟩,⟨(R u71 Z1174 71),(R Z5285 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2018 71),(R Z5996 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2744 u61 61),(R Z6863 u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4408 u117 117),Z7801,(R Z540 u76 76)⟩,⟨(R u62 Z1510 62),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2244,Z6324,Z2244,Z2244⟩,⟨(R (R Z3094 u28 28) u64 64),Z7191,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4722 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,Z5693,Z1746,Z1746⟩,⟨(R (R Z2449 u107 107) u109 109),Z6616,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3437,Z7309,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,Z7559,(R u65 Z34 65)⟩,⟨(R Z1072 u117 117),Z5208,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1919 u109 109),(R (R (R Z5814 u56 56) u107 107) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2646,(R (R Z6808 u28 28) u68 68),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z330 71),Z4114,Z7713,(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),(R Z5308 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2058,(R Z6064 u28 28),Z2058,Z2058⟩,⟨(R u63 Z2842 63),(R Z6881 u68 68),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z609,(R Z4540 u117 117),Z7824,Z609⟩,⟨(R u96 Z1638 96),Z5546,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u12 Z2260 12),Z6404,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u126 Z3195 126),(R Z7217 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z806 u76 76),Z4955,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1779,(R Z5718 u107 107),Z1779,Z1779⟩,⟨Z2485,Z6700,Z2485,Z2485⟩,⟨Z3517,Z7400,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,(R Z7592 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R (R Z5232 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1954,(R (R Z5844 u56 56) u120 120),Z1954,Z1954⟩,⟨Z2665,(R (R Z6829 u28 28) u68 68),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4243 u56 56) u120 120),(R Z7743 u28 28),(R u71 Z363 71)⟩,⟨Z1373,Z5458,Z1373,Z1373⟩,⟨(R u57 Z2093 57),Z6200,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2954 121),Z6921,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z654,(R (R Z4590 u107 107) u109 109),Z654,Z654⟩,⟨(R u1 Z1666 1),(R (R Z5569 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2318 u61 61),Z6476,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7248 u28 28),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z859,Z4977,Z859,Z859⟩,⟨Z1819,Z5738,Z1819,Z1819⟩,⟨Z2506,(R Z6729 u68 68),Z2506,Z2506⟩,⟨Z3598,(R Z7451 u28 28),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3873,Z7625,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),Z5266,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,Z5910,Z1977,Z1977⟩,⟨(R Z2713 u120 120),(R (R Z6845 u28 28) u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4354 u117 117),(R Z7761 u28 28),(R u65 Z428 65)⟩,⟨Z1450,(R (R (R Z5478 u56 56) u107 107) u120 120),Z1450,Z1450⟩,⟨(R u74 Z2175 74),Z6260,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u57 Z3020 57),(R Z6992 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z705,(R (R (R Z4640 u56 56) u109 109) u120 120),Z705,Z705⟩,⟨Z1712,Z5665,Z1712,Z1712⟩,⟨(R u126 Z2390 126),(R Z6548 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3341,Z7269,Z3341,Z3341⟩⟩,⟨⟨Z943,(R Z5013 u109 109),Z943,Z943⟩,⟨Z1836,(R Z5762 u109 109),Z1836,Z1836⟩,⟨Z2579,(R Z6766 u68 68),Z2579,Z2579⟩,⟨Z3651,Z7490,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R Z7524 u28 28),(R u65 Z22 65)⟩,⟨Z1023,Z5037,Z1023,Z1023⟩,⟨(R Z1870 u68 68),(R (R Z5794 u107 107) u109 109),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2623,(R Z6795 u68 68),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z317 7),Z4078,Z7671,(R u7 Z317 7)⟩,⟨(R u20 Z1194 20),(R Z5290 u109 109),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u71 Z2023 71),(R Z6012 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2781 62),(R Z6867 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z545 u107 107),Z4472,Z7809,(R Z545 u107 107)⟩,⟨(R u63 Z1566 63),(R Z5523 u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2248,Z6340,Z2248,Z2248⟩,⟨Z3116,Z7198,Z3116,Z3116⟩⟩,⟨⟨(R u71 Z751 71),Z4925,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1754,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1754,Z1754⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6636,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3451,Z7332,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,Z7564,(R u1 Z39 1)⟩,⟨Z1076,(R Z5214 u109 109),Z1076,Z1076⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R (R Z5820 u56 56) u109 109) u120 120),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2651,(R Z6813 u68 68),Z2651,Z2651⟩⟩,⟨⟨Z334,Z4208,Z7727,Z334⟩,⟨(R u90 Z1316 90),Z5426,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2071,Z6080,Z2071,Z2071⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6905,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z621,Z4548,Z7830,Z621⟩,⟨(R u96 Z1642 96),(R (R Z5551 u107 107) u109 109),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2280,Z6420,Z2280,Z2280⟩,⟨(R u126 Z3202 126),Z7223,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z823 1),Z4959,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,(R Z5723 u107 107),Z1790,Z1790⟩,⟨Z2491,Z6712,Z2491,Z2491⟩,⟨Z3524,Z7409,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R Z7596 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,Z5251,Z1114,Z1114⟩,⟨Z1962,(R (R Z5854 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u20 Z2670 20),(R Z6833 u68 68),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z370 71),Z4328,(R Z7747 u28 28),(R u71 Z370 71)⟩,⟨Z1388,(R Z5464 u107 107),Z1388,Z1388⟩,⟨(R u121 Z2117 121),Z6212,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2958 121),Z6942,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z667,(R Z4602 u107 107),Z667,Z667⟩,⟨(R u1 Z1677 1),(R Z5577 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2351 62),Z6492,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3320,(R Z7252 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u20 Z880 20),(R Z4998 u117 117),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1823,(R (R Z5744 u56 56) u120 120),Z1823,Z1823⟩,⟨(R u57 Z2515 57),(R Z6752 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3609,Z7464,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z268,Z3877,Z7631,Z268⟩,⟨(R u7 Z1145 7),Z5271,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1987 7),Z5934,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6849 u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R Z4360 u56 56) u120 120),(R Z7765 u28 28),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1464,(R (R Z5484 u109 109) u117 117),Z1464,Z1464⟩,⟨Z2194,Z6276,Z2194,Z2194⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6997 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z714 7),Z4654,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,(R (R Z5672 u107 107) u109 109),Z1724,Z1724⟩,⟨(R Z2396 u109 109),(R Z6564 u28 28),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3376,Z7275,Z3376,Z3376⟩⟩,⟨⟨(R Z966 u84 84),(R Z5017 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1844,Z5768,Z1844,Z1844⟩,⟨Z2587,(R Z6771 u68 68),Z2587,Z2587⟩,⟨Z3665,Z7494,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,Z7537,(R u65 Z26 65)⟩,⟨Z1044,Z5042,Z1044,Z1044⟩,⟨Z1879,(R Z5800 u107 107),Z1879,Z1879⟩,⟨Z2634,(R Z6799 u68 68),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z321 71),Z4097,(R Z7693 u28 28),(R u71 Z321 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5295 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2041,(R Z6028 u68 68),Z2041,Z2041⟩,⟨(R u126 Z2815 126),(R Z6872 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u12 Z564 12),Z4494,Z7815,(R u12 Z564 12)⟩,⟨(R Z1574 u32 32),(R (R Z5529 u56 56) u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u12 Z2252 12),Z6360,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z3120 u122 122),Z7203,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z782 u32 32),(R Z4929 u109 109),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1759,(R Z5709 u109 109),Z1759,Z1759⟩,⟨Z2463,Z6652,Z2463,Z2463⟩,⟨Z3470,(R Z7353 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3786,Z7580,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1080,(R (R Z5219 u56 56) u120 120),Z1080,Z1080⟩,⟨Z1927,(R (R Z5828 u109 109) u117 117),Z1927,Z1927⟩,⟨Z2657,(R Z6817 u68 68),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z338 7),Z4215,(R Z7734 u28 28),(R u7 Z338 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5443,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2079 u120 120),Z6172,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6911,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z631,Z4568,Z7838,Z631⟩,⟨(R u96 Z1652 96),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6440,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u63 Z3229 63),(R Z7228 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u65 Z843 65),Z4964,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,(R (R Z5728 u109 109) u117 117),Z1797,Z1797⟩,⟨Z2498,(R Z6719 u68 68),Z2498,Z2498⟩,⟨Z3572,Z7420,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3859,Z7607,(R u20 (R u12 Z161 12) 20)⟩,⟨(R Z1123 u94 94),Z5258,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1968,(R (R Z5866 u56 56) u120 120),Z1968,Z1968⟩,⟨Z2680,(R Z6837 u68 68),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z404 1),(R Z4334 u107 107),(R Z7752 u28 28),(R u1 Z404 1)⟩,⟨Z1392,(R Z5469 u117 117),Z1392,Z1392⟩,⟨Z2157,Z6232,Z2157,Z2157⟩,⟨(R u121 Z2962 121),Z6956,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u74 Z679 74),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u65 Z1694 65),Z5653,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2360 62),Z6508,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3324,(R Z7256 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u90 Z899 90),(R Z5003 u107 107),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1827,(R (R Z5753 u107 107) u109 109),Z1827,Z1827⟩,⟨(R u121 Z2535 121),(R Z6756 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,Z7470,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z288,Z3881,Z7641,Z288⟩,⟨(R u71 Z1158 71),Z5275,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1995 7),(R Z5964 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2726,(R Z6855 u68 68),Z2726,Z2726⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4380,Z7774,(R u90 (R u74 Z486 74) 90)⟩,⟨(R Z1473 u61 61),(R Z5490 u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2206,Z6292,Z2206,Z2206⟩,⟨(R u57 Z3034 57),Z7032,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4683 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1734,(R Z5678 u107 107),Z1734,Z1734⟩,⟨(R u63 Z2404 63),Z6580,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3384,Z7284,Z3384,Z3384⟩⟩,⟨⟨(R u20 Z971 20),(R Z5023 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1849,Z5772,Z1849,Z1849⟩,⟨Z2598,(R Z6780 u68 68),Z2598,Z2598⟩,⟨Z3689,Z7499,Z3689,Z3689⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39306 ok39306)
