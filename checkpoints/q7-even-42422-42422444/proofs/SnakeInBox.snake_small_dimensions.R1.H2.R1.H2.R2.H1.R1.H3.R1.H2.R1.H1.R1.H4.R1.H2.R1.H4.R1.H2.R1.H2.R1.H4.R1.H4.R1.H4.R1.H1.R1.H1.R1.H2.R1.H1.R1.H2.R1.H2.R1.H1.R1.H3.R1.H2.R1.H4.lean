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
private def s27324 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 10469212171) (lf 286739) (lf 286739)) (node (lf 837765199679471754) (lf 126456320278586) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510062301381) (lf 855785093665898508) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121032805) (lf 8560289157077627813956) (lf 8121032805) (lf 8121032805))) (node (node (lf 385055) (lf 704523) (lf 385055) (lf 385055)) (node (lf 12550824083) (lf 9150611997831264501844) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 7969885235038023893014) (lf 1728707) (lf 1728707)) (lf 7986798647)) (node (node (lf 100065692762246) (lf 85769021210652) (lf 100065692762246) (lf 100065692762246)) (node (lf 17248493729) (lf 747682203089190920) (lf 17248493729) (lf 17248493729)) (node (lf 122060556288154) (lf 7969786163542802956324) (lf 122060556288154) (lf 122060556288154)) (lf 3195163)) (node (node (lf 10805813393) (lf 11543593004) (lf 10805813393) (lf 10805813393)) (node (lf 127007486173379) (lf 114361557975048) (lf 127007486173379) (lf 127007486173379)) (node (lf 7181459523) (lf 891813893100847152) (lf 7181459523) (lf 7181459523)) (lf 3490135))) (node (node (node (lf 1597603) (lf 954863185889493046) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 109958277021768) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 6051252714582900473878) (lf 6376005711) (lf 6376005711)) (node (lf 13355929156955920744490) (lf 8560262142076933308496) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 7600842271574581133446) (lf 16644104312) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7010591510958326464662) (lf 16643981398) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775720983) (lf 6125057710773940551712) (lf 52232775720983) (lf 52232775720983)) (lf 1153058410315186392)) (node (node (lf 10537361555) (lf 7822239236948668891180) (lf 10537361555) (lf 10537361555)) (node (lf 13624729795) (lf 999887084514967560) (lf 13624729795) (lf 13624729795)) (node (lf 15101304989) (lf 8781695104366632828964) (lf 15101304989) (lf 15101304989)) (lf 3244331)) (node (node (lf 12013887651) (lf 954863182332723254) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 1044942872669356040) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307497681061) (lf 909831590682116158) (lf 130307497681061) (lf 130307497681061)) (lf 3424615))) (node (node (node (lf 188423) (lf 102263641784378) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 116561923440716) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 7231871356900223533078) (lf 16040714439) (lf 16040714439)) (lf 7449927727)) (node (node (lf 14027071633) (lf 7822239228152575868956) (lf 14027071633) (lf 14027071633)) (node (lf 11584825526706189451290) (lf 101165808132128) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510288983) (lf 1044936279357980704) (lf 6510288983) (lf 6510288983)) (lf 210014640521278)) (node (node (lf 10537361549) (lf 9150485875051465343020) (lf 10537361549) (lf 10537361549)) (node (lf 97926681115941660810297348) (lf 792724797103849480) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332287299617) (lf 1044936279760633894) (lf 53332287299617) (lf 53332287299617)) (lf 3277117)) (node (node (lf 6912663591) (lf 9150593966940080570422) (lf 6912663591) (lf 6912663591)) (node (lf 119311039013063) (lf 999917870841004040) (lf 119311039013063) (lf 119311039013063)) (node (lf 108203214782563847118798886) (lf 999907981276201030) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473785))) (node (node (node (lf 1155085) (lf 13690830859) (lf 1155085) (lf 1155085)) (node (lf 1369121227842879504) (lf 126457528238156) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123709085556881) (lf 891813891356016662) (lf 123709085556881) (lf 123709085556881)) (lf 1859795)) (node (node (lf 1286291) (lf 918820091662532636) (lf 1286291) (lf 1286291)) (node (lf 4228309023) (lf 1071933684510195720) (lf 4228309023) (lf 4228309023)) (node (lf 136903762026697) (lf 7010510435711887654948) (lf 136903762026697) (lf 136903762026697)) (lf 3178765)) (node (node (lf 10805829787) (lf 1008900880974135340) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172896167502018) (lf 999892582073188360) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709622460577) (lf 8781695105466144456742) (lf 123709622460577) (lf 123709622460577)) (lf 3162443)) (node (node (lf 7046832165) (lf 8265096210403906191418) (lf 7046832165) (lf 7046832165)) (node (lf 13758980291) (lf 8559964867118130970636) (lf 13758980291) (lf 13758980291)) (node (lf 131407143297191) (lf 8560172060188781084734) (lf 131407143297191) (lf 131407143297191)) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 900814488306286603) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 918844280918343752) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 972878683977744396) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108608659657) (lf 8781560015069509140550) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1302673) (lf 1035951068658057312) (lf 1302673) (lf 1302673)) (node (lf 1515685) (lf 1117009263874359380) (lf 1515685) (lf 1515685)) (node (lf 12544308438262711230546) (lf 7969930271034297679894) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 16577781943)) (node (node (lf 5972959255) (lf 8486511165991677591580) (lf 5972959255) (lf 5972959255)) (node (lf 140750240546976) (lf 891797393312530440) (lf 140750240546976) (lf 140750240546976)) (node (lf 6510321749) (lf 936849888569327652) (lf 6510321749) (lf 6510321749)) (lf 3522845)) (node (node (lf 1008894837821505680) (lf 102266795671606) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1035941177416278150) (lf 130854232637448) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15504007363) (lf 7231979457584931782704) (lf 15504007363) (lf 15504007363)) (lf 3375457))) (node (node (node (lf 4630585349) (lf 1008906381418037302) (lf 4630585349) (lf 4630585349)) (node (lf 792728653582860428) (lf 9150593976835685220424) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 7969714098252183502870) (lf 7449731147) (lf 7449731147)) (lf 7315742765)) (node (node (lf 3288473613) (lf 7379472334386467536924) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651826838) (lf 126458870415456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641372183) (lf 8560027928508030550048) (lf 52232641372183) (lf 52232641372183)) (lf 1153058409375531192)) (node (node (lf 6862900449933387776138) (lf 9150404810258172526636) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235375299) (lf 792723697592205320) (lf 15235375299) (lf 15235375299)) (node (lf 6510338135) (lf 7231916401692590342182) (lf 6510338135) (lf 6510338135)) (lf 3457325)) (node (node (lf 6778298403) (lf 954863183674900534) (lf 6778298403) (lf 6778298403)) (node (lf 48933166948361) (lf 972886377069330440) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307497435301) (lf 1044939579503476798) (lf 130307497435301) (lf 130307497435301)) (lf 3441003))) (node (node (node (lf 1368199) (lf 12483387450) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 112157300277324) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395977) (lf 8191102048734865047574) (lf 53331750395977) (lf 53331750395977)) (lf 16040706222)) (node (node (lf 1812127763) (lf 9150404801462079504412) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 720652908340805640) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287332425) (lf 7969876233336327274528) (lf 53332287332425) (lf 53332287332425)) (lf 2105569)) (node (node (lf 990879889489084556) (lf 8412634126500250615852) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907571876035) (lf 909818389160312840) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025212121) (lf 7305793449980110340134) (lf 123710025212121) (lf 123710025212121)) (lf 3350935)) (node (node (lf 819750800901554310) (lf 1035927976967716918) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107132035269) (lf 1071984262045827080) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608643239) (lf 1044946176573243466) (lf 128108608643239) (lf 128108608643239)) (lf 3219847))) (node (node (node (lf 81000834017446539126980612) (lf 116557292945492) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 1008922871206690900) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 999900282413105174) (lf 941365585509941392) (lf 941365585509941392)) (lf 991349)) (node (node (lf 1745029) (lf 112160655638556) (lf 1745029) (lf 1745029)) (node (lf 12819325087) (lf 765694402843820040) (lf 12819325087) (lf 12819325087)) (node (lf 136354476007636) (lf 7969741127546529169444) (lf 136354476007636) (lf 136354476007636)) (lf 3293453)) (node (node (lf 10671579287) (lf 11543429164) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 855780690384781320) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8302034753247350751392) (lf 855785095679164458) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3457357)) (node (node (lf 1333122667527831560) (lf 116560715481146) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 44535388921925) (lf 6125057699778824273932) (lf 44535388921925) (lf 44535388921925)) (node (lf 8781695141208057757862) (lf 8781695118660283990078) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 774704907143184412)))) (node (node (node (node (lf 1204359) (lf 94567060389932) (lf 1204359) (lf 1204359)) (node (lf 90673421238057828838834188) (lf 112163608428616) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8117504253868195217548) (lf 7969876222341210996748) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136355080093924) (lf 8781587036667273412678) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1433739) (lf 15301640203) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578662) (lf 1117015860944044118) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564368595) (lf 8560289131788860375062) (lf 14564368595) (lf 14564368595)) (lf 1693419988264583272)) (node (node (lf 153937533648904) (lf 8486529180390187106332) (lf 153937533648904) (lf 153937533648904)) (node (lf 4765294659) (lf 747685501624123400) (lf 4765294659) (lf 4765294659)) (node (lf 6241820701) (lf 8560145024297365651492) (lf 6241820701) (lf 6241820701)) (lf 3309861)) (node (node (lf 2886000675) (lf 109963377180726) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 972881979022753800) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930162274341) (lf 7674737344151785357360) (lf 59930162274341) (lf 59930162274341)) (lf 3514795))) (node (node (node (lf 1155205) (lf 100064887128118) (lf 1155205) (lf 1155205)) (node (lf 1062946280693858444) (lf 126457259802696) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448523) (lf 6493992586751244533782) (lf 14027448523) (lf 14027448523)) (lf 15906676941)) (node (node (lf 5435957257) (lf 8264916049926136627228) (lf 5435957257) (lf 5435957257)) (node (lf 16711622839) (lf 126459138850916) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038939215052822) (lf 8560036935707285307424) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1711431637323710524)) (node (node (lf 33537319477261) (lf 8486340038001930223660) (lf 33537319477261) (lf 33537319477261)) (node (lf 55531042021443) (lf 891802890870751240) (lf 55531042021443) (lf 55531042021443)) (node (lf 12913153249393488019486) (lf 8781442903887011250214) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3424567)) (node (node (lf 11611185315) (lf 1026920777310191670) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874249) (lf 936859778536783880) (lf 57729796874249) (lf 57729796874249)) (node (lf 1062975421309026468) (lf 936856486981271620) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3482023))) (node (node (node (lf 106507) (lf 1035937874518523976) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 8486511192379956658252) (lf 11745452199) (lf 11745452199)) (node (lf 12396576851988690042896) (lf 7969759134248457289750) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 974931)) (node (node (lf 1269907) (lf 8486340029205837201436) (lf 1269907) (lf 1269907)) (node (lf 102816283967642) (lf 101164465094664) (lf 102816283967642) (lf 102816283967642)) (node (lf 5973385289) (lf 8191246169420499304480) (lf 5973385289) (lf 5973385289)) (lf 3260675)) (node (node (lf 4228128799) (lf 9150503889449974857772) (lf 4228128799) (lf 4228128799)) (node (lf 117111747322053) (lf 1044926379994693640) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345490649) (lf 7969885243834116915238) (lf 141302345490649) (lf 141302345490649)) (lf 3227973)) (node (node (lf 8486322024707295297670) (lf 900822185827434554) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044949476249747652) (lf 6272568601973985820684) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 135805324288199) (lf 1044949475108126800) (lf 135805324288199) (lf 135805324288199)) (lf 3441021))) (node (node (node (lf 95118293049477) (lf 14228185172) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499315) (lf 14227783764) (lf 1499315) (lf 1499315)) (node (lf 1728595) (lf 7969849206241004863510) (lf 1728595) (lf 1728595)) (lf 991351)) (node (node (lf 5838659603) (lf 8412670146501176623132) (lf 5838659603) (lf 5838659603)) (node (lf 12819308721) (lf 882787994900283400) (lf 12819308721) (lf 12819308721)) (node (lf 14967087259) (lf 7010528450110397169700) (lf 14967087259) (lf 14967087259)) (lf 3244303)) (node (node (lf 14966579351) (lf 1008900881645305900) (lf 14966579351) (lf 14966579351)) (node (lf 98530627489893313900199942) (lf 936845484885409800) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9445746396616225063072) (lf 1044936280029069354) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3342673)) (node (node (lf 90068884478223274941366282) (lf 12482953274) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 8560027917512914272268) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 8560181070686570725444) (lf 1908841) (lf 1908841)) (lf 954848888546885639)))) (node (node (node (node (lf 1335435) (lf 900819990092513334) (lf 1335435) (lf 1335435)) (node (lf 130304007577771) (lf 954873079279550536) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898083468) (lf 828747003898052630) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61030211084331) (lf 8781650087062056714310) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1695879) (lf 15435874315) (lf 1695879) (lf 1695879)) (node (lf 105015777091735) (lf 126450951569494) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564368581) (lf 828753601236353050) (lf 14564368581) (lf 14564368581)) (lf 136905775456441)) (node (node (lf 10404098780955983101962) (lf 10469851164) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13356277955) (lf 891800691847462920) (lf 13356277955) (lf 13356277955)) (node (lf 1810637) (lf 7969930278730879074340) (lf 1810637) (lf 1810637)) (lf 3309863)) (node (node (lf 15235063971) (lf 8412634131997808754742) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 909834881834975240) (lf 57729796874311) (lf 57729796874311)) (node (lf 107598678076773038304034852) (lf 8560262124484747264048) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3424613))) (node (node (node (lf 1613957) (lf 1116992772206690358) (lf 1613957) (lf 1613957)) (node (lf 4228259887) (lf 8265096220299510841420) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 7969732112650693017622) (lf 13893198023) (lf 13893198023)) (lf 1957999)) (node (node (lf 10805715085) (lf 94568469331996) (lf 10805715085) (lf 10805715085)) (node (lf 34638576115739) (lf 136354877866086) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426882133) (lf 891813892027105312) (lf 66526426882133) (lf 66526426882133)) (lf 17181802716)) (node (node (lf 10478164998020038606860) (lf 900814489246040108) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 55531042086981) (lf 999889283538255880) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 909828290939273254) (lf 1843297) (lf 1843297)) (lf 3440955)) (node (node (lf 15369347237) (lf 8412724203990356328502) (lf 15369347237) (lf 15369347237)) (node (lf 99135754527527676485861384) (lf 972891874627551240) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 61029942616103) (lf 1071964475802632260) (lf 61029942616103) (lf 61029942616103)) (lf 3375481))) (node (node (node (lf 1155211) (lf 112159246434380) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 8486529206778466173004) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 7969786155846221561878) (lf 123709085573325) (lf 123709085573325)) (lf 13651122103079349665842)) (node (node (lf 12013723795) (lf 7822320292945868685340) (lf 12013723795) (lf 12013723795)) (node (lf 1423171021246398492) (lf 936825693675814920) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 8120967257) (lf 8560262115688654241824) (lf 8120967257) (lf 8120967257)) (lf 3449251)) (node (node (lf 6375596059) (lf 8486457131592242069548) (lf 6375596059) (lf 6375596059)) (node (lf 125907571875973) (lf 882798990016725000) (lf 125907571875973) (lf 125907571875973)) (node (lf 123709890961617) (lf 8191327237512327004198) (lf 123709890961617) (lf 123709890961617)) (lf 3293511)) (node (node (lf 3288653833) (lf 8486421110491804434490) (lf 3288653833) (lf 3288653833)) (node (lf 1663051) (lf 7453160222693544607756) (lf 1663051) (lf 1663051)) (node (lf 131407143526567) (lf 1071975470918910040) (lf 131407143526567) (lf 131407143526567)) (lf 3359103))) (node (node (node (lf 7526974222789667537028) (lf 125353386082390) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550856883) (lf 1008922871877861460) (lf 12550856883) (lf 12550856883)) (node (lf 5839151171) (lf 7674728322658879438870) (lf 5839151171) (lf 5839151171)) (lf 974951)) (node (node (lf 84023517546408279781031942) (lf 9150539909450900865052) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 17248542897) (lf 972859988789870600) (lf 17248542897) (lf 17248542897)) (node (lf 14966939803) (lf 828759099465662500) (lf 14966939803) (lf 14966939803)) (lf 3424537)) (node (node (lf 6509830173) (lf 1026915280154820652) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768159698950) (lf 1071953475719790600) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778806339) (lf 8560172049193664806954) (lf 6778806339) (lf 6778806339)) (lf 3473749)) (node (node (lf 6862972516324592599178) (lf 9150593969139103825978) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 8560054939110678544396) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500755017) (lf 8191291225207982391364) (lf 66527500755017) (lf 66527500755017)) (lf 1026906483658555403))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 10470121500) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 12483117114) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 882806691430170636) (lf 130306155323589) (lf 130306155323589)) (node (lf 7047258185) (lf 8781695121958818873412) (lf 7047258185) (lf 7047258185))) (node (node (lf 81605370723245044590002182) (lf 136348502523990) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416606373) (lf 1035944469642133588) (lf 12416606373) (lf 12416606373)) (node (lf 1728659) (lf 8191246163922941165590) (lf 1728659) (lf 1728659)) (lf 7986667575)) (node (node (lf 100066162565254) (lf 10469687324) (lf 100066162565254) (lf 100066162565254)) (node (lf 17248428193) (lf 792718200033984520) (lf 17248428193) (lf 17248428193)) (node (lf 120960373571738) (lf 8560081973902582349860) (lf 120960373571738) (lf 120960373571738)) (lf 3277083)) (node (node (lf 123705863938193) (lf 1116987273641803820) (lf 123705863938193) (lf 123705863938193)) (node (lf 927851487757353094) (lf 118759604551688) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15504023779) (lf 972878686393663536) (lf 15504023779) (lf 15504023779)) (lf 3244383))) (node (node (node (lf 7158066364012550996100) (lf 100064618528822) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 13422477384) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 6493974572352735019030) (lf 7449747535) (lf 7449747535)) (node (lf 1941613) (lf 8560289168072744091736) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 16643981323) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 125359358771296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 6493992592248802672672) (lf 48934106488855) (lf 48934106488855)) (lf 1153058410315186360)) (node (node (lf 12550643867) (lf 8264961094718503436332) (lf 12550643867) (lf 12550643867)) (node (lf 14161600707) (lf 1044923081459761160) (lf 14161600707) (lf 14161600707)) (node (lf 14832804045) (lf 828755801064947750) (lf 14832804045) (lf 14832804045)) (lf 3260715)) (node (node (lf 15235113123) (lf 8265096208204882935862) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 1071964470836232200) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307766132933) (lf 936853188446388286) (lf 130307766132933) (lf 130307766132933)) (lf 3457383))) (node (node (node (lf 319495) (lf 1026922978682372154) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 9150539935839179931724) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 7305658333195195957270) (lf 16040845519) (lf 16040845519)) (lf 16040902862)) (node (node (lf 14027202705) (lf 8264961085922410414108) (lf 14027202705) (lf 14027202705)) (node (lf 11584834533905444192282) (lf 1071950177655177258) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526426882121) (lf 1071957877122252832) (lf 66526426882121) (lf 66526426882121)) (lf 1720439936224313406)) (node (node (lf 10805813389) (lf 7822338316140471222316) (lf 10805813389) (lf 10805813389)) (node (lf 97926681115943859833552900) (lf 101166210138120) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12986944728738600517712) (lf 1071957877524906022) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309885)) (node (node (lf 88859811120685952352403462) (lf 1026920777712959542) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035271) (lf 1044953867785797640) (lf 128107132035271) (lf 128107132035271)) (node (lf 108203214755541699262988326) (lf 1044943977549987910) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3506553))) (node (node (node (lf 42334217805837) (lf 13691347020) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 13691076684) (lf 11879702701) (lf 11879702701)) (node (lf 123709085524113) (lf 909828289865531414) (lf 123709085524113) (lf 123709085524113)) (lf 1859763)) (node (node (lf 1745043) (lf 8265060165114212745244) (lf 1745043) (lf 1745043)) (node (lf 11732412989545260630046) (lf 693636807732150280) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136904298930377) (lf 7231871364596804927524) (lf 136904298930377) (lf 136904298930377)) (lf 3195149)) (node (node (lf 10805829783) (lf 1026915279752052780) (lf 10805829783) (lf 10805829783)) (node (lf 7822338331541218279556) (lf 1044928579017981960) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345441441) (lf 828759099868315690) (lf 141302345441441) (lf 141302345441441)) (lf 3195211)) (node (node (lf 7046733833) (lf 8412670162993851039802) (lf 7046733833) (lf 7046733833)) (node (lf 13893198019) (lf 6051225687487578062860) (lf 13893198019) (lf 13893198019)) (node (lf 135805189808295) (lf 8560181067388035842110) (lf 135805189808295) (lf 135805189808295)) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 918828887084204039) (lf 1335429) (lf 1335429)) (node (lf 33538124898317) (lf 8265060189303468556360) (lf 33538124898317) (lf 33538124898317)) (node (lf 121509793800333) (lf 999900281742016524) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835915977) (lf 7969930297422576746566) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1433745) (lf 15033491552) (lf 1433745) (lf 1433745)) (node (lf 12349489316) (lf 136353669906516) (lf 12349489316) (lf 12349489316)) (node (lf 12544308436063486623812) (lf 8191291199919214952470) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 136356019617974)) (node (node (lf 5972877321) (lf 1008892085552283676) (lf 5972877321) (lf 5972877321)) (node (lf 140750240481440) (lf 972862187813158920) (lf 140750240481440) (lf 140750240481440)) (node (lf 6510321741) (lf 999900283352629284) (lf 6510321741) (lf 6510321741)) (lf 3178785)) (node (node (lf 1335331) (lf 9150422830154240180278) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 882809985133166600) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15504007331) (lf 7305793455477668479024) (lf 15504007331) (lf 15504007331)) (lf 3408225))) (node (node (node (lf 2483134469) (lf 1026920779659116598) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693907620) (lf 8486529204579442917448) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989319) (lf 8560009908611962896406) (lf 6375989319) (lf 6375989319)) (lf 7315693645)) (node (node (lf 5435957261) (lf 7527046286976412385308) (lf 5435957261) (lf 5435957261)) (node (lf 9076653868811560468630) (lf 15033253984) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151174) (lf 6494001599448057430048) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 893021)) (node (node (lf 1286173) (lf 7527109346167288709164) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 101166075904008) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338127) (lf 7305703377987562766374) (lf 6510338127) (lf 6510338127)) (lf 3309873)) (node (node (lf 6778363941) (lf 116560447045686) (lf 6778363941) (lf 6778363941)) (node (lf 57729259970569) (lf 999907975236206600) (lf 57729259970569) (lf 57729259970569)) (node (lf 1062977070778040516) (lf 1071961177267748926) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3457387))) (node (node (node (lf 1630343) (lf 1116994971229945914) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 13690912844) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395921) (lf 8560036930209727168534) (lf 53331750395921) (lf 53331750395921)) (lf 131407076245678)) (node (node (lf 3422740499) (lf 7379535384781250838556) (lf 3422740499) (lf 3422740499)) (node (lf 104466155454634) (lf 738667307118723080) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526963769429) (lf 8191237162221244547104) (lf 66526963769429) (lf 66526963769429)) (lf 3162371)) (node (node (lf 1302559) (lf 8486421102795223040044) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 936839987327189000) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025212113) (lf 7674728331454972461094) (lf 123710025212113) (lf 123710025212113)) (lf 3547567)) (node (node (lf 1035923583015338118) (lf 126456051843126) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906181) (lf 5903633720499123699724) (lf 128107668906181) (lf 128107668906181)) (node (lf 135805726957799) (lf 1071967774337515594) (lf 135805726957799) (lf 135805726957799)) (lf 3375485))) (node (node (node (lf 95118293082253) (lf 1008922874092453972) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959873587) (lf 1026937269984608340) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322190992) (lf 1044936278686892054) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 958565)) (node (node (lf 116558702723204) (lf 9150503880653881835548) (lf 116558702723204) (lf 116558702723204)) (node (lf 12819292335) (lf 792716001010696200) (lf 12819292335) (lf 12819292335)) (node (lf 136354006204616) (lf 8191102056431446442020) (lf 136354006204616) (lf 136354006204616)) (lf 3326221)) (node (node (lf 12819095707) (lf 1116987273641639980) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167501956) (lf 882802288551657480) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9445746397716005191840) (lf 891813892698193962) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3178833)) (node (node (lf 1400875) (lf 9150539925943575281722) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 7453223273088327909388) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076843046387410583718) (lf 7674737355146901635140) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 819740903148535836)))) (node (node (node (node (lf 1335431) (lf 11543085067) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307602444) (lf 9150503904843137646664) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707800064226900869260) (lf 7969885229540465754124) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108541542600) (lf 8191327255104513048646) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1695883) (lf 15301959780) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578646) (lf 125351439925334) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916741) (lf 7010483408616565243930) (lf 14295916741) (lf 14295916741)) (lf 1693419988264583256)) (node (node (lf 153937533730824) (lf 125354795368476) (lf 153937533730824) (lf 153937533730824)) (node (lf 5033730115) (lf 792721498568917000) (lf 5033730115) (lf 5033730115)) (node (lf 6241755165) (lf 7674728330355460833316) (lf 6241755165) (lf 6241755165)) (lf 3211559)) (node (node (lf 11208532131) (lf 9150485880549023481910) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 1044939574134423560) (lf 57729259987013) (lf 57729259987013)) (node (lf 107598678076773038304280644) (lf 7969885249331675054128) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3539297))) (node (node (node (lf 11074117765) (lf 12214919222) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 13422641224) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 828752501456273430) (lf 14027448519) (lf 14027448519)) (lf 15906676909)) (node (node (lf 3288604689) (lf 8412490002516081475612) (lf 3288604689) (lf 3288604689)) (node (lf 2039993) (lf 15301689444) (lf 2039993) (lf 2039993)) (node (lf 1777753) (lf 8781397864592202580000) (lf 1777753) (lf 1777753)) (lf 2105581)) (node (node (lf 51129505521677) (lf 102266124582956) (lf 51129505521677) (lf 51129505521677)) (node (lf 46734412161093) (lf 909817289648668680) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321423) (lf 855785095410728998) (lf 15101321423) (lf 15101321423)) (lf 3522871)) (node (node (lf 125905692565667) (lf 1035927976699150390) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745161) (lf 972888576092618760) (lf 57730333745161) (lf 57730333745161)) (node (lf 1062977070777794724) (lf 972885284000301124) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3359091))) (node (node (node (lf 221195) (lf 13422878792) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 1008918473831350348) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502292496) (lf 828759098526138390) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 811091)) (node (node (lf 1466515) (lf 102265050841116) (lf 1466515) (lf 1466515)) (node (lf 4094124077) (lf 882782497342062600) (lf 4094124077) (lf 4094124077)) (node (lf 8120901717) (lf 7969903254934091546656) (lf 8120901717) (lf 8120901717)) (lf 3318163)) (node (node (lf 6375612447) (lf 954857684774584364) (lf 6375612447) (lf 6375612447)) (node (lf 125907840344261) (lf 1071947978161569800) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025179297) (lf 8191246172719034187814) (lf 123710025179297) (lf 123710025179297)) (lf 3162439)) (node (node (lf 3288653861) (lf 109963645616186) (lf 3288653861) (lf 3288653861)) (node (lf 1044953874296258756) (lf 6493929530858903093260) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 135805324288167) (lf 1071971072872398928) (lf 135805324288167) (lf 135805324288167)) (lf 3473789))) (node (node (node (lf 112711552835717) (lf 14228217940) (lf 112711552835717) (lf 112711552835717)) (node (lf 1532083) (lf 1117009263874195540) (lf 1532083) (lf 1532083)) (node (lf 5839167571) (lf 8191210135125922136086) (lf 5839167571) (lf 5839167571)) (lf 8121147495)) (node (node (lf 3691241495) (lf 8486457122796149047324) (lf 3691241495) (lf 3691241495)) (node (lf 12819308705) (lf 891795194289242120) (lf 12819308705) (lf 12819308705)) (node (lf 14832787659) (lf 7969759141945038684196) (lf 14832787659) (lf 14832787659)) (lf 3293455)) (node (node (lf 14966841503) (lf 123156845821996) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 972874282441244680) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859683) (lf 8560145027595900534826) (lf 1859683) (lf 1859683)) (lf 3375445)) (node (node (lf 102816082665643) (lf 1116994970223034426) (lf 102816082665643) (lf 102816082665643)) (node (lf 100344827939107644646129676) (lf 828753600296828940) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66527500755045) (lf 7969903274725300846660) (lf 66527500755045) (lf 66527500755045)) (lf 954848888546885643)))) (node (node (node (node (lf 1597579) (lf 918834388870463542) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 116561655005256) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 7010456384819777716246) (lf 1695823) (lf 1695823)) (node (lf 61030076604459) (lf 8781695123058330501190) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 868363) (lf 1433759) (lf 1433759)) (node (lf 101717107859607) (lf 15435874390) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804037) (lf 855785094605422618) (lf 14832804037) (lf 14832804037)) (lf 141303956185305)) (node (node (lf 10404224882845061103626) (lf 136349911810076) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 13624713411) (lf 909815090625380360) (lf 13624713411) (lf 13624713411)) (node (lf 1810589) (lf 8560226089090658467876) (lf 1810589) (lf 1810589)) (lf 3457321)) (node (node (lf 11476983971) (lf 918834386655871030) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 936856480001851400) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307766132963) (lf 8781695110963702595632) (lf 130307766132963) (lf 130307766132963)) (lf 3457381))) (node (node (node (lf 13221798021) (lf 918836587625283642) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 8412670172889455689804) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 8560027923010472411158) (lf 14966972619) (lf 14966972619)) (lf 7449960551)) (node (node (lf 11879456909) (lf 9150359765465805717532) (lf 11879456909) (lf 11879456909)) (node (lf 34638576050203) (lf 16643981418) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401685) (lf 936849888300892192) (lf 5973401685) (lf 5973401685)) (lf 7449862207)) (node (node (lf 10478164998020239958028) (lf 8265042159511796252716) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 55531042021381) (lf 1044925280483049480) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332690018385) (lf 936849888703545382) (lf 53332690018385) (lf 53332690018385)) (lf 3473723)) (node (node (lf 15369281669) (lf 8486511180285328752694) (lf 15369281669) (lf 15369281669)) (node (lf 114912455614661) (lf 999913472794427400) (lf 114912455614661) (lf 114912455614661)) (node (lf 57731273252903) (lf 909835988728627270) (lf 57731273252903) (lf 57731273252903)) (lf 3408249))) (node (node (node (lf 1269899) (lf 1008918476045942860) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 1026932872340865100) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573321) (lf 8560081966206000955414) (lf 123709085573321) (lf 123709085573321)) (lf 2023651)) (node (node (lf 14161207443) (lf 109961632350236) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 972854491231649800) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 6272640672762163413028) (lf 8120901705) (lf 8120901705)) (lf 3514795)) (node (node (lf 4228112407) (lf 954857686116761644) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 891806189405683720) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709890961569) (lf 8560262118987189125158) (lf 123709890961569) (lf 123709890961569)) (lf 3342663)) (node (node (lf 7046832167) (lf 112162668904506) (lf 7046832167) (lf 7046832167)) (node (lf 12175202411205714526218) (lf 7674521151578461880332) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 127008828350631) (lf 1044957171689521246) (lf 127008828350631) (lf 127008828350631)) (lf 3383707))) (node (node (node (lf 7527046280383705464964) (lf 126452897726550) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388643) (lf 123159530176596) (lf 12282388643) (lf 12282388643)) (node (lf 1745107) (lf 7969876227838769135638) (lf 1745107) (lf 1745107)) (lf 974935)) (node (node (lf 100615985488019) (lf 1008892084881113116) (lf 100615985488019) (lf 100615985488019)) (node (lf 17248542881) (lf 999881586956746760) (lf 17248542881) (lf 17248542881)) (node (lf 14161633435) (lf 7010555471708161441828) (lf 14161633435) (lf 14161633435)) (lf 3490073)) (node (node (lf 10625756950164884652048) (lf 125355869110316) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 113812943986883) (lf 104465953177608) (lf 113812943986883) (lf 113812943986883)) (node (lf 7181492323) (lf 8560181056392919564330) (lf 7181492323) (lf 7181492323)) (lf 3490133)) (node (node (lf 783720904639398026) (lf 125356808634426) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886871749) (lf 7969786150348663422988) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121032807) (lf 8560226106682844512324) (lf 8121032807) (lf 8121032807)) (lf 1035913685262712860))))) (node (node (node (node (node (lf 1106053) (lf 1116978478555529244) (lf 1106053) (lf 1106053)) (node (lf 26941055131685) (lf 136351925076026) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 909828289194442764) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121032777) (lf 7969903275824812474438) (lf 8121032777) (lf 8121032777))) (node (node (lf 1187979) (lf 136348770959446) (lf 1187979) (lf 1187979)) (node (lf 1515699) (lf 126458065109076) (lf 1515699) (lf 1515699)) (node (lf 1744981) (lf 7674755344256643710998) (lf 1744981) (lf 1744981)) (lf 16712130791)) (node (node (lf 819742003734659206) (lf 1116978477548617756) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104465954111648) (lf 101165404733448) (lf 104465954111648) (lf 104465954111648)) (node (lf 122059885199514) (lf 8781442902787499622436) (lf 122059885199514) (lf 122059885199514)) (lf 3391773)) (node (node (lf 15100813469) (lf 136350985551916) (lf 15100813469) (lf 15100813469)) (node (lf 8486430125394151096454) (lf 122058139484168) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369789635) (lf 1044936280431722544) (lf 15369789635) (lf 15369789635)) (lf 3318163))) (node (node (node (lf 872488965) (lf 100061329932299) (lf 872488965) (lf 872488965)) (node (lf 130304007577741) (lf 1117002666804428872) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 828750302432985110) (lf 5302214727) (lf 5302214727)) (node (lf 7315742821) (lf 8781695132953935151192) (lf 7315742821) (lf 7315742821))) (node (node (lf 1140957193) (lf 16644137080) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 9150612004428334268512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641470535) (lf 828752502127362080) (lf 52232641470535) (lf 52232641470535)) (lf 1153058410315055288)) (node (node (lf 12550660251) (lf 8412535047308448284716) (lf 12550660251) (lf 12550660251)) (node (lf 15235342531) (lf 747687700647411720) (lf 15235342531) (lf 15235342531)) (node (lf 14832738461) (lf 8781415882289246978086) (lf 14832738461) (lf 14832738461)) (lf 3309867)) (node (node (lf 8338730055520019054755) (lf 8412670160794827784246) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874309) (lf 909835981346619400) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307766132901) (lf 972881985465417790) (lf 130307766132901) (lf 130307766132901)) (lf 3359083))) (node (node (node (lf 581639) (lf 12482723847) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 1008918473160179788) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 7674593214670058078230) (lf 1712209) (lf 1712209)) (lf 16040902830)) (node (node (lf 936845490254913676) (lf 8412535038512355262492) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 105015911276715) (lf 122058139672670) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973401673) (lf 7305793446681575456800) (lf 5973401673) (lf 5973401673)) (lf 17249018081)) (node (node (lf 14832378013) (lf 918828887755554860) (lf 14832378013) (lf 14832378013)) (node (lf 112713432342723) (lf 882796790993436680) (lf 112713432342723) (lf 112713432342723)) (node (lf 12986944728738600517664) (lf 7231979452087373643814) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3277119)) (node (node (lf 127005875298467) (lf 125356540198966) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107668906183) (lf 1071975465952673800) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407277777123) (lf 1071965575314260038) (lf 131407277777123) (lf 131407277777123)) (lf 3539321))) (node (node (node (lf 80999653353768227677749252) (lf 1117004866834595916) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879686289) (lf 1117004865827848268) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229322191048) (lf 936849887629803542) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1728691)) (node (node (lf 1286277) (lf 8412634117704157593628) (lf 1286277) (lf 1286277)) (node (lf 12819325111) (lf 738672804676943880) (lf 12819325111) (lf 12819325111)) (node (lf 1117015867454554312) (lf 7305658340891777351716) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3244301)) (node (node (lf 12819112095) (lf 1035922479141011500) (lf 12819112095) (lf 12819112095)) (node (lf 8412634141899923931268) (lf 1071950177184858120) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345375905) (lf 7969786166841337839658) (lf 141302345375905) (lf 141302345375905)) (lf 3244363)) (node (node (lf 7046832137) (lf 8486457139288823463994) (lf 7046832137) (lf 7046832137)) (node (lf 927853687049044106) (lf 828750301761896460) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9076870068535266394310) (lf 8560199081786545356862) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 918828887084204043) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 8412634141893413404744) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 1044936278015803404) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835899593) (lf 8191291226307494019142) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1695889) (lf 15033171979) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 1026943867054456918) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879364) (lf 8191327228716233981974) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2039929)) (node (node (lf 5972959241) (lf 123155772080156) (lf 5972959241) (lf 5972959241)) (node (lf 140749837828256) (lf 1044919782924828680) (lf 140749837828256) (lf 140749837828256)) (node (lf 6510321693) (lf 1044936279626416164) (lf 6510321693) (lf 6510321693)) (lf 3211553)) (node (node (lf 2617548835) (lf 7822320307239519846454) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 891817184522125320) (lf 1646665) (lf 1646665)) (node (lf 1035953273856082082) (lf 7674728336952530599984) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3440993))) (node (node (node (lf 4630618117) (lf 1035927978913873974) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693907596) (lf 125357748158536) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731143) (lf 6125057705276382412822) (lf 7449731143) (lf 7449731143)) (lf 7315693613)) (node (node (lf 2214731785) (lf 7822194192156302082076) (lf 2214731785) (lf 2214731785)) (node (lf 1515703) (lf 1117015860944126048) (lf 1515703) (lf 1515703)) (node (lf 103367511432038939215151126) (lf 828753601639006240) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 892989)) (node (node (lf 18143888236557) (lf 7822257251347178405932) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 855774093314916360) (lf 1613893) (lf 1613893)) (node (lf 6510338079) (lf 7969786164642314584102) (lf 6510338079) (lf 6510338079)) (lf 3359031)) (node (node (lf 6778298373) (lf 9150539923744552026166) (lf 6778298373) (lf 6778298373)) (node (lf 57730333810761) (lf 1044943972181000200) (lf 57730333810761) (lf 57730333810761)) (node (lf 1062977070778040484) (lf 891820490707484740) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3506539))) (node (node (node (lf 73733) (lf 109960223178824) (lf 73733) (lf 73733)) (node (lf 12819243183) (lf 1117004865827684428) (lf 12819243183) (lf 12819243183)) (node (lf 53331750363153) (lf 6494019608349008805910) (lf 53331750363153) (lf 53331750363153)) (lf 131407076245678)) (node (node (lf 5570224147) (lf 7822257242551085383708) (lf 5570224147) (lf 5570224147)) (node (lf 104466155454618) (lf 765688905285599240) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510288981) (lf 7674737335355692335136) (lf 6510288981) (lf 6510288981)) (lf 3195139)) (node (node (lf 2214846491) (lf 918828889097732140) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 972868784883023880) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025212065) (lf 7969876236634862157862) (lf 123710025212065) (lf 123710025212065)) (lf 3178821)) (node (node (lf 1035927981061849222) (lf 12214681654) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668971721) (lf 6051207673089068548108) (lf 128107668971721) (lf 128107668971721)) (node (lf 131407277777095) (lf 972891881070067792) (lf 131407277777095) (lf 131407277777095)) (lf 3391869))) (node (node (node (lf 112710479126669) (lf 1026937272601968724) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691405347) (lf 1035944469373567060) (lf 3691405347) (lf 3691405347)) (node (lf 1008921229322158224) (lf 1071957876451164182) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 958549)) (node (node (lf 1237015) (lf 954848888681562140) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 101165136265224) (lf 12819292319) (lf 12819292319)) (node (lf 136354476007624) (lf 8560036937906308562980) (lf 136354476007624) (lf 136354476007624)) (lf 3162383)) (node (node (lf 14966579355) (lf 8412724198492798189612) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 891809487940616200) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005126304) (lf 936849888971980842) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211601)) (node (node (lf 58827831877675) (lf 1008908577555529786) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 7969732107153134878732) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266164902) (lf 7969885260326791331908) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 900805696441352220)))) (node (node (node (node (lf 1597575) (lf 11543863340) (lf 1597575) (lf 1597575)) (node (lf 97318390292645) (lf 954873077937373256) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 8560262104693537964044) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136355080093896) (lf 8560262136579375169606) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302663) (lf 126453166194790) (lf 1302663) (lf 1302663)) (node (lf 101717107957927) (lf 15301640278) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510599237829) (lf 6272631660065350516762) (lf 121510599237829) (lf 121510599237829)) (lf 1693419988130267224)) (node (node (lf 1269787) (lf 1035913683316555804) (lf 1269787) (lf 1269787)) (node (lf 5570601027) (lf 101165807435784) (lf 5570601027) (lf 5570601027)) (node (lf 1843421) (lf 7674737337554715590692) (lf 1843421) (lf 1843421)) (lf 3227943)) (node (node (lf 11476967587) (lf 918834385313693750) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 1071961172301299720) (lf 40136939708425) (lf 40136939708425)) (node (lf 107598678076773038304280612) (lf 7969930285327948841008) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375461))) (node (node (node (lf 13221601413) (lf 12214255627) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 1117002666804592712) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 7231862349700968775702) (lf 14966989007) (lf 14966989007)) (lf 15906480301)) (node (node (lf 5436088337) (lf 8486276978811053899804) (lf 5436088337) (lf 5436088337)) (node (lf 1531963) (lf 136354743648356) (lf 1531963) (lf 1531963)) (node (lf 53332287348821) (lf 7969786161343779700768) (lf 53332287348821) (lf 53332287348821)) (lf 2105565)) (node (node (lf 10478164982626875817996) (lf 9150422824656682041388) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 55530505183301) (lf 936838887815544840) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321375) (lf 882806693175001126) (lf 15101321375) (lf 15101321375)) (lf 3359035)) (node (node (lf 15369281699) (lf 12214517814) (lf 15369281699) (lf 15369281699)) (node (lf 99135754527523827993837576) (lf 999910174259494920) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1892455) (lf 999906881764573252) (lf 1892455) (lf 1892455)) (lf 3391859))) (node (node (node (lf 352267) (lf 954875280248963148) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 123158993305676) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502259728) (lf 7231916392896497319958) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 811059)) (node (node (lf 1728659) (lf 9150422815860589019164) (lf 1728659) (lf 1728659)) (node (lf 4094124061) (lf 891789696731021320) (lf 4094124061) (lf 4094124061)) (node (lf 66526963769417) (lf 7969930276531855818784) (lf 66526963769417) (lf 66526963769417)) (lf 3326211)) (node (node (lf 2080595991) (lf 8265096202707324796972) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342661) (lf 792726996127137800) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345490641) (lf 7969930279830390702118) (lf 141302345490641) (lf 141302345490641)) (lf 3211591)) (node (node (lf 2617548809) (lf 918836584336949306) (lf 2617548809) (lf 2617548809)) (node (lf 1044953874766045382) (lf 828744804203675660) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 128108608413863) (lf 999917876880851032) (lf 128108608413863) (lf 128108608413863)) (lf 3506557))) (node (node (node (lf 112711552966797) (lf 1117009264881107028) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466531) (lf 8412724220483030745172) (lf 1466531) (lf 1466531)) (node (lf 5704933443) (lf 7305793441184017317910) (lf 5704933443) (lf 5704933443)) (lf 8121147479)) (node (node (lf 5838725143) (lf 954848890023739420) (lf 5838725143) (lf 5838725143)) (node (lf 17248542905) (lf 909809593067159560) (lf 17248542905) (lf 17248542905)) (node (lf 14967005387) (lf 8560054952304818077732) (lf 14967005387) (lf 14967005387)) (lf 3326223)) (node (node (lf 1318945) (lf 9150593961442522431532) (lf 1318945) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 999895880608120840) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6913040483) (lf 8781505956480817807402) (lf 6913040483) (lf 6913040483)) (lf 3391829)) (node (node (lf 102815948431523) (lf 8412724206189379584058) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082885) (lf 8781397853597086302220) (lf 114912724082885) (lf 114912724082885)) (node (lf 57731273498697) (lf 8560199085085080240196) (lf 57731273498697) (lf 57731273498697)) (lf 1026906483658555399)))) (node (node (node (node (lf 1335443) (lf 954863185621057590) (lf 1335443) (lf 1335443)) (node (lf 130303739125925) (lf 9150539933640156676168) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465227) (lf 7969687076654419230742) (lf 5436465227) (lf 5436465227)) (node (lf 13355938164705535475786) (lf 8560262138778398425162) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1695903) (lf 1138794) (lf 1695903) (lf 1695903)) (node (lf 105015642841255) (lf 868438) (lf 105015642841255) (lf 105015642841255)) (node (lf 990910679573217476) (lf 1044936278955327514) (lf 990910679573217476) (lf 990910679573217476)) (lf 141303956054201)) (node (node (lf 102815008792731) (lf 6863008545114027376684) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161584323) (lf 936836688792256520) (lf 14161584323) (lf 14161584323)) (node (lf 15101305045) (lf 8560262117887677497380) (lf 15101305045) (lf 15101305045)) (lf 3162411)) (node (node (lf 12013854883) (lf 112162400469046) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745223) (lf 972885277557686280) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108474425541) (lf 882809992917844030) (lf 128108474425541) (lf 128108474425541)) (lf 3506533))) (node (node (node (lf 1105927) (lf 918836587893719098) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 8486457149184428113996) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 6494001593950499291158) (lf 16040714443) (lf 16040714443)) (lf 7449960527)) (node (node (lf 14026940557) (lf 6863008536317934354460) (lf 14026940557) (lf 14026940557)) (node (lf 11584834534455804051498) (lf 108859503460360) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332287348809) (lf 972878685319921696) (lf 53332287348809) (lf 53332287348809)) (lf 210014640652382)) (node (node (lf 10805813403) (lf 900814490588217388) (lf 10805813403) (lf 10805813403)) (node (lf 97926090784102505085681668) (lf 1071946878649925640) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018337) (lf 972878685722574886) (lf 53332690018337) (lf 53332690018337)) (lf 3522875)) (node (node (lf 1026915284114751620) (lf 1008906379203444790) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 1044949469739221000) (lf 119310502125765) (lf 119310502125765)) (node (lf 61029808365607) (lf 936857586492899398) (lf 61029808365607) (lf 61029808365607)) (lf 3424633))) (node (node (node (lf 1400971) (lf 112159515033676) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 125358016593996) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 855785094336987158) (lf 123709085556937) (lf 123709085556937)) (lf 2023635)) (node (node (lf 12013756563) (lf 9150485866255372320796) (lf 12013756563) (lf 12013756563)) (node (lf 4228341815) (lf 999876089398525960) (lf 4228341815) (lf 4228341815)) (node (lf 123709622493385) (lf 6494001601647080685604) (lf 123709622493385) (lf 123709622493385)) (lf 3547567)) (node (node (lf 6375596055) (lf 116559775957036) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 936842186350477320) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709890896033) (lf 8560289140584953397286) (lf 123709890896033) (lf 123709890896033)) (lf 3457353)) (node (node (lf 7046750217) (lf 9150503897146556252218) (lf 7046750217) (lf 7046750217)) (node (lf 99740291179273090748661770) (lf 7969669056758351577100) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805726941383) (lf 1071978769453793374) (lf 135805726941383) (lf 135805726941383)) (lf 3408255))) (node (node (node (lf 7527046286980976582794) (lf 704519) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282388627) (lf 9150593983432754987092) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 8191237156723686408214) (lf 14295916739) (lf 14295916739)) (lf 974903)) (node (node (lf 819742003734659206) (lf 1026906483659030556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416589985) (lf 1044917583901540360) (lf 12416589985) (lf 12416589985)) (node (lf 122060556353738) (lf 7305703376888051138596) (lf 122060556353738) (lf 122060556353738)) (lf 3522841)) (node (node (lf 10805829789) (lf 9150611975841031946284) (lf 10805829789) (lf 10805829789)) (node (lf 127007083520195) (lf 107764488110088) (lf 127007083520195) (lf 127007083520195)) (node (lf 6913024067) (lf 8560262121186212380714) (lf 6913024067) (lf 6913024067)) (lf 3539285)) (node (node (lf 837765199746654346) (lf 9150611983537613340730) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 112713566560397) (lf 8560081960708442816524) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047274569) (lf 8191327254005001420868) (lf 7047274569) (lf 7047274569)) (lf 85770967531548))))) (node (node (node (node (node (lf 1138821) (lf 819749693805658123) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 7822338331533634011208) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301325) (lf 936849886958714892) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835916005) (lf 8560199086184591867974) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187975) (lf 1026943869671735392) (lf 1187975) (lf 1187975)) (node (lf 1466533) (lf 14227947604) (lf 1466533) (lf 1466533)) (node (lf 102762974726248130400632900) (lf 7969903249436533407766) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712130743)) (node (node (lf 2214780937) (lf 8412724189696705167388) (lf 2214780937) (lf 2214780937)) (node (lf 140750240546992) (lf 882790193923571720) (lf 140750240546992) (lf 140750240546992)) (node (lf 1810525) (lf 891813892295540772) (lf 1810525) (lf 1810525)) (lf 3490077)) (node (node (lf 15100813457) (lf 8486340043499488362550) (lf 15100813457) (lf 15100813457)) (node (lf 1035937878814244998) (lf 127555697704968) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369789603) (lf 1071957878195994672) (lf 15369789603) (lf 15369789603)) (lf 3342687))) (node (node (node (lf 2483101701) (lf 1008906378532012043) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 123158724870216) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 7010483406417541988374) (lf 6375989323) (lf 6375989323)) (node (lf 7315742797) (lf 8781695136252470034526) (lf 7315742797) (lf 7315742797))) (node (node (lf 2214731789) (lf 6715389547731715719196) (lf 2214731789) (lf 2214731789)) (node (lf 9076626847213796245654) (lf 1035951066711900256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65427317907527) (lf 7969732118148251156512) (lf 65427317907527) (lf 65427317907527)) (lf 1121531562716496056)) (node (node (lf 12550627475) (lf 100067101294636) (lf 12550627475) (lf 12550627475)) (node (lf 14161633475) (lf 765702099425329160) (lf 14161633475) (lf 14161633475)) (node (lf 1826911) (lf 828759099599880230) (lf 1826911) (lf 1826911)) (lf 3391789)) (node (node (lf 1351717) (lf 8486457137089800208438) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 936857579513495560) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474179749) (lf 999903583229689918) (lf 128108474179749) (lf 128108474179749)) (lf 3391851))) (node (node (node (lf 1237127) (lf 12482723851) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 1026932871938097228) (lf 7449600047) (lf 7449600047)) (node (lf 53331750412361) (lf 7969741119849947774998) (lf 53331750412361) (lf 53331750412361)) (lf 131407076245678)) (node (node (lf 1204243) (lf 100066027552796) (lf 1204243) (lf 1204243)) (node (lf 105015911276699) (lf 675616911396012040) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901719) (lf 7674728328156437577760) (lf 8120901719) (lf 8120901719)) (lf 2105593)) (node (node (lf 14832345229) (lf 8265060173910305767468) (lf 14832345229) (lf 14832345229)) (node (lf 117111478853827) (lf 891803990382395400) (lf 117111478853827) (lf 117111478853827)) (node (lf 12986944727638820388896) (lf 8560145025396877279270) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3309887)) (node (node (lf 127005875364007) (lf 9150611981338590085174) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311039013061) (lf 1044957166320730120) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108608643271) (lf 936859785516154954) (lf 128108608643271) (lf 128108608643271)) (lf 3187075))) (node (node (node (lf 81000833945388945089052676) (lf 1117004867103031372) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318457409680) (lf 136353133035596) (lf 97318457409680) (lf 97318457409680)) (node (lf 8265082710607389065360) (lf 972878684648833046) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 135255098540210)) (node (node (lf 1745053) (lf 918820093004709916) (lf 1745053) (lf 1745053)) (node (lf 12819325103) (lf 747680004065902600) (lf 12819325103) (lf 12819325103)) (node (lf 123159866671304) (lf 7674593222366639472676) (lf 123159866671304) (lf 123159866671304)) (lf 3260685)) (node (node (lf 14966595743) (lf 94565114232876) (lf 14966595743) (lf 14966595743)) (node (lf 8412670170696942895236) (lf 101166881308680) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746397716005191888) (lf 8560081977201117233194) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3342667)) (node (node (lf 1333122667527847944) (lf 954865382698156090) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 1679437) (lf 7969714092754625363980) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394278) (lf 8560262132181328658494) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 774704906874748956)))) (node (node (node (node (lf 1138823) (lf 954857684640038923) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651620) (lf 918844282260521032) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132676) (lf 1071957875780075532) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1117020816129425608) (lf 8560226107782356140102) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1302667) (lf 15301927012) (lf 1302667) (lf 1302667)) (node (lf 34638307581975) (lf 15033172054) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308438262711230532) (lf 8560262110191096102934) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 13872496543863466164312)) (node (node (lf 153937533730838) (lf 9150593952646429409308) (lf 153937533730838) (lf 153937533730838)) (node (lf 1597507) (lf 738678302235164680) (lf 1597507) (lf 1597507)) (node (lf 6241820749) (lf 1071957877390688292) (lf 6241820749) (lf 6241820749)) (lf 3277089)) (node (node (lf 2885984291) (lf 900819986804178998) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 936853181466918920) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 7969876242132420296752) (lf 1876069) (lf 1876069)) (lf 3490145))) (node (node (node (lf 4630814725) (lf 100064618692662) (lf 4630814725) (lf 4630814725)) (node (lf 1062944631225090188) (lf 9150611991234194735176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449862223) (lf 6272631657866327261206) (lf 7449862223) (lf 7449862223)) (lf 7315497005)) (node (node (lf 3288473609) (lf 774704903586414620) (lf 3288473609) (lf 3288473609)) (node (lf 16711622839) (lf 136354475212896) (lf 16711622839) (lf 16711622839)) (node (lf 103367511405016791359471638) (lf 7969741125347505913888) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 761917)) (node (node (lf 33537051025421) (lf 8412553061706957799468) (lf 33537051025421) (lf 33537051025421)) (node (lf 55530505150531) (lf 882795691481792520) (lf 55530505150531) (lf 55530505150531)) (node (lf 6376054863) (lf 8560081975002093977638) (lf 6376054863) (lf 6376054863)) (lf 3408183)) (node (node (lf 10773348923200854310916) (lf 1008906378532274230) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852041) (lf 1071965570347876360) (lf 48933703852041) (lf 48933703852041)) (node (lf 1044961022799544484) (lf 909834889216999492) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3285391))) (node (node (node (lf 598025) (lf 1008916276754251848) (lf 598025) (lf 598025)) (node (lf 16040468655) (lf 8412724216084984234060) (lf 16040468655) (lf 16040468655)) (node (lf 101553310987325458780586000) (lf 828755799991205910) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 974947)) (node (node (lf 1237139) (lf 8412553052910864777244) (lf 1237139) (lf 1237139)) (node (lf 104466155389082) (lf 792710503452475400) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526426865737) (lf 7969885240535582031904) (lf 66526426865737) (lf 66526426865737)) (lf 3227907)) (node (node (lf 2214846487) (lf 112161729380396) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 999890383049900040) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025179345) (lf 7674737338654227218470) (lf 123710025179345) (lf 123710025179345)) (lf 3195205)) (node (node (lf 1035927981531652230) (lf 136351656640566) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 972891882211819716) (lf 6124994649384040972300) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 131407277777063) (lf 999913478834339920) (lf 131407277777063) (lf 131407277777063)) (lf 3416479))) (node (node (node (lf 112711552868493) (lf 1035944471588290644) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691405331) (lf 116555346788436) (lf 3691405331) (lf 3691405331)) (node (lf 1008921229187940496) (lf 7305766419586253045782) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2023543)) (node (node (lf 3691175955) (lf 8265096193911231774748) (lf 3691175955) (lf 3691175955)) (node (lf 860289795624386718) (lf 855766396733407240) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1117015867454554312) (lf 8781397866791225835556) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3211535)) (node (node (lf 12819095703) (lf 8486511174787770613804) (lf 12819095703) (lf 12819095703)) (node (lf 56630687899719) (lf 909823886718533640) (lf 56630687899719) (lf 56630687899719)) (node (lf 9445746397715736690848) (lf 972878685991010346) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3244369)) (node (node (lf 90067113590792198824411146) (lf 1026922976333447226) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928820162629) (lf 8191093036038052151308) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870067985174806694) (lf 8191246189211708604484) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 918820094950866972)))) (node (node (node (node (lf 1204363) (lf 1116987274916986924) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 8265096218100487585864) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 5903651740395191353366) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136355080077512) (lf 8560289158177139441734) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1433735) (lf 15436144742) (lf 1433735) (lf 1433735)) (node (lf 105015777091751) (lf 1117018059967332438) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832836821) (lf 6493992588950267789338) (lf 14832836821) (lf 14832836821)) (lf 136905775456473)) (node (node (lf 85231410240267290920763402) (lf 126454307012636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 882793492458504200) (lf 5033746499) (lf 5033746499)) (node (lf 1810645) (lf 7969885242734605287460) (lf 1810645) (lf 1810645)) (lf 3260711)) (node (node (lf 12013838499) (lf 8265060179407863906358) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 891820483057057800) (lf 48933703852103) (lf 48933703852103)) (node (lf 107598678076771388835266596) (lf 8191327243009885143088) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391845))) (node (node (node (lf 1351813) (lf 12214951990) (lf 1351813) (lf 1351813)) (node (lf 3288719399) (lf 136352864600136) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 7674584207470803320854) (lf 16040730831) (lf 16040730831)) (lf 130307430383788)) (node (node (lf 5436219409) (lf 774704904928591900) (lf 5436219409) (lf 5436219409)) (node (lf 34638710399019) (lf 15435907174) (lf 34638710399019) (lf 34638710399019)) (node (lf 48934106603593) (lf 882806692772347936) (lf 48934106603593) (lf 48934106603593)) (lf 1941725)) (node (node (lf 10478164998020239958042) (lf 7822320301741961707564) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 55531042054213) (lf 972867685371379720) (lf 55531042054213) (lf 55531042054213)) (node (lf 123160269275294) (lf 891813892429758502) (lf 123160269275294) (lf 123160269275294)) (lf 3391803)) (node (node (lf 11611185285) (lf 1116992771199778870) (lf 11611185285) (lf 11611185285)) (node (lf 99135754527527676485877768) (lf 1044946171204288520) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 61029942616135) (lf 1044942878038360132) (lf 61029942616135) (lf 61029942616135)) (lf 3252619))) (node (node (node (lf 614411) (lf 954875280517398604) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 9150593979034708475980) (lf 12819226791) (lf 12819226791)) (node (lf 114912858317001) (lf 7305703369191469744150) (lf 114912858317001) (lf 114912858317001)) (lf 679987)) (node (node (lf 10403111059) (lf 7527172387765978988572) (lf 10403111059) (lf 10403111059)) (node (lf 4094009373) (lf 909804095508938760) (lf 4094009373) (lf 4094009373)) (node (lf 6510288969) (lf 8191291205416773091360) (lf 6510288969) (lf 6510288969)) (lf 3350935)) (node (node (lf 4228112411) (lf 8412670155297269645356) (lf 4228112411) (lf 4228112411)) (node (lf 125908377215173) (lf 101166478606344) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025113761) (lf 8560226090190170095654) (lf 123710025113761) (lf 123710025113761)) (lf 3227975)) (node (node (lf 7046750245) (lf 8412634134196832010298) (lf 7046750245) (lf 7046750245)) (node (lf 1044953874766045380) (lf 7231799293808627335180) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 131407143526599) (lf 1044953873154637912) (lf 131407143526599) (lf 131407143526599)) (lf 3539325))) (node (node (node (lf 6346382602072256233604) (lf 123154362794070) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466515) (lf 8486511196778003169364) (lf 1466515) (lf 1466515)) (node (lf 5704933395) (lf 7453367393773962166294) (lf 5704933395) (lf 5704933395)) (lf 8121147447)) (node (node (lf 5838921751) (lf 116558702215196) (lf 5838921751) (lf 5838921751)) (node (lf 12819243169) (lf 936831191234035720) (lf 12819243169) (lf 12819243169)) (node (lf 14967005339) (lf 8781415881189735350308) (lf 14967005339) (lf 14967005339)) (lf 3227927)) (node (node (lf 2214846493) (lf 8486529189186280128556) (lf 2214846493) (lf 2214846493)) (node (lf 98531217821735768226848774) (lf 1044931877552914440) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7181475939) (lf 7969876238833885413418) (lf 7181475939) (lf 7181475939)) (lf 3424597)) (node (node (lf 102816082649251) (lf 123157785346106) (lf 102816082649251) (lf 102816082649251)) (node (lf 130306155323595) (lf 7969759128750899150860) (lf 130306155323595) (lf 130306155323595)) (node (lf 7047274597) (lf 7969930296323065118788) (lf 7047274597) (lf 7047274597)) (lf 1026906486007955484)))) (node (node (node (node (lf 1597587) (lf 954863182198259723) (lf 1597587) (lf 1597587)) (node (lf 130303739125901) (lf 1008916274136924232) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465223) (lf 8191048005539336503318) (lf 5436465223) (lf 5436465223)) (node (lf 13355938164705535475754) (lf 8560289160376162697290) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1695919) (lf 136348770959466) (lf 1695919) (lf 1695919)) (node (lf 105015642742935) (lf 136347495776342) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775721031) (lf 8191210137324945391642) (lf 52232775721031) (lf 52232775721031)) (lf 136904835801273)) (node (node (lf 10671595675) (lf 7527091331768779194412) (lf 10671595675) (lf 10671595675)) (node (lf 15235326147) (lf 972865486348091400) (lf 15235326147) (lf 15235326147)) (node (lf 15101305037) (lf 8560289139485441769508) (lf 15101305037) (lf 15101305037)) (lf 3195179)) (node (node (lf 15235080355) (lf 9150503894947532996662) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 999906875724562440) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108474425509) (lf 891817192172601406) (lf 128108474425509) (lf 128108474425509)) (lf 3408231))) (node (node (node (lf 73735) (lf 954865384644313146) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 954875278302806092) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 828753600967917590) (lf 14966972615) (lf 14966972615)) (lf 7449960495)) (node (node (lf 11879587985) (lf 7527091322972686172188) (lf 11879587985) (lf 11879587985)) (node (lf 11584834534455804051482) (lf 101165137043478) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526963769431) (lf 999900283084193824) (lf 66526963769431) (lf 66526963769431)) (lf 210014640652350)) (node (node (lf 88521223397517) (lf 109962706092076) (lf 88521223397517) (lf 88521223397517)) (node (lf 97926681079912863791333380) (lf 765703198936973320) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332689952801) (lf 999900283486847014) (lf 53332689952801) (lf 53332689952801)) (lf 3178813)) (node (node (lf 1368103) (lf 123157516910646) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 1071971067906097160) (lf 128106595147973) (lf 128106595147973)) (node (lf 61029808136231) (lf 972886383511928902) (lf 61029808136231) (lf 61029808136231)) (lf 3449251))) (node (node (node (lf 1663115) (lf 13691314252) (lf 1663115) (lf 1663115)) (node (lf 3288719405) (lf 9150611993433217990732) (lf 3288719405) (lf 3288719405)) (node (lf 114912724066449) (lf 882806692101259286) (lf 114912724066449) (lf 114912724066449)) (lf 2023603)) (node (node (lf 14161240211) (lf 7822338307344378200092) (lf 14161240211) (lf 14161240211)) (node (lf 4228309039) (lf 1044912086343319560) (lf 4228309039) (lf 4228309039)) (node (lf 136904298930389) (lf 828753601907441700) (lf 136904298930389) (lf 136904298930389)) (lf 3383707)) (node (node (lf 6375858207) (lf 9150539918246993887276) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 972870983906312200) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345441489) (lf 8781650069469870669862) (lf 141302345441489) (lf 141302345441489)) (lf 3490121)) (node (node (lf 3288637449) (lf 954865381355978810) (lf 3288637449) (lf 3288637449)) (node (lf 13893214411) (lf 8191029985643268849676) (lf 13893214411) (lf 13893214411)) (node (lf 135805726941351) (lf 1071984267011932264) (lf 135805726941351) (lf 135805726941351)) (lf 3441023))) (node (node (node (lf 7527046286980775231620) (lf 1106006) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550824099) (lf 125358553464916) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 7674737329858134196246) (lf 14295916691) (lf 14295916691)) (lf 7986798679)) (node (node (lf 86871553228934) (lf 1035913683047989276) (lf 86871553228934) (lf 86871553228934)) (node (lf 17248493745) (lf 738675003700232200) (lf 17248493745) (lf 17248493745)) (node (lf 122060556353690) (lf 7453277329477995986980) (lf 122060556353690) (lf 122060556353690)) (lf 3162395)) (node (node (lf 15100813471) (lf 126455380754476) (lf 15100813471) (lf 15100813471)) (node (lf 127007486189767) (lf 108863999754248) (lf 127007486189767) (lf 127007486189767)) (node (lf 6913024035) (lf 8560289142783976652842) (lf 6913024035) (lf 6913024035)) (lf 3359063)) (node (node (lf 837764100167843978) (lf 1035930175990972474) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130305886871693) (lf 8781442889593360089100) (lf 130305886871693) (lf 130305886871693)) (node (lf 66527500738633) (lf 8560262135479863541828) (lf 66527500738633) (lf 66527500738633)) (lf 10470088732))))))
set_option maxRecDepth 524288 in
private def p27324 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d2e3e387608e7b1d2c39e47098e961c2237ec74b0df91e3e3c8878e8f031e443c0477b8f221dea3afc7910ebd1c1e3c887068f471ec43d5479b8f621e8a3b4c7b10ed11d763d8875c8f0f1ec43cd46598fb619623c2c7db0f491d263a487868ee31d243b846d58f0a1b52388c7850e211d063d787408e1f1ebc387474f8f921d3a358c7d70d611f363ea86b08f971f3435847b38f961ac23a1c7d30d611cfe3e886b08cb31ecc32c42d98e7e0b623a0c74105b11b563a182d880071b5400146d18da2000a367c6cf00051b2e36580029ddb01247764e7d80ba39f272bc0c11cad01fe02c807e80f7016403d41c9809207221f2c05f07c9073602481cc839701240e541cf8092073a100c05d040107e602e81f883f701740fd41fd80ba07f20ffc05d03fd0e160258384820b011c082407980b201e203bc05900ed01f602c807c81ff011c07f412980b604a21c3c04b070d0e2602583889ccb0c8473241d1809207427a0c6310d713cfe0b181028203011c08047298f621ca279ec047019e040279dc0b900b201e403b8f399e6a062271cc6c91c713cde31a822a9e6b1b2471d4f338ac61ae2798c1670aa606221c5c04b07151d1e3c287469e5f1ad41834c639a720a3c63147678e921d9a37fc6e10f8e1bfa796c0510152083401580649e57016c0b68f0e9e53058c0504f27832606f2721c05d1c853c9612a864c9e1f030c786c43501411bb676480688107020c37687c71e193b1e01f80571d8e3c3a791c7010ea91bbe04187630ddd3c863348e349e3f1d543b1c7c90ec53c7602e824901413c6e05f81889e33012412580a09e2f0e9c2274f15888609643244f13804a01a2787c41d007e0c5c7874f11807e3c3e1cd83729e1b1dac2284f0b9d920192784c43d0c913c1e21b8f0584aa192237ac6f501053c0e24c84ee9e03022477fc09b04cd394629f8e509dfb1bb404147b58f9e1ed432c4efb813a026c32447458f5e1d1275ac24d1dbd1b3600180831d6a1b32392c7850e493be6023817101fd1d463db87508eb71d243ad4ec99d92020a77bc6ef01053b0615d80831d82045a728c08308aa39443764ead80923ab20f7c05503dd3b963348ee48e6f1f3c39b4ef5851208ba779c2ad05493bc63b887490dd53bbe39287850dd13b3e02c80bb04423b3a36bc6d70ee13bb612581c89dd71a44774c6b10f761f3c3e6471b8f621c6a36dc6db0ef53ab61258eac9dcf11bc2a24ee58ce21a423dec7bf0f791bce37980828eeb1f3c3ba4ee3830a0c2a770c67b0a521b0276fc16b05dd3b762f98e409db73acc1864ed984d60b7415f4eb381723aca76bc4370c913b5622186489d7710dc050471f84b6192238ec04702de3aea38ac1f101063ad438f46d38f8e1c7214cc7b70e29040e023810281fb011c0b7829901f903e602080830da603e239ac7db0e693b4e04e82ee8dc71f243714ed18fb21b02722c6691d421f663588e450fb13afe2ca86591d7e1e52767c03300ed3b363e4871e9d9706141864ec98dda1f1c3704ec78eb61b5e04186d70de91bc637880829d8b020c1b986f10eaf1edc3ab4ec383da2802395c31709520de237bc43101411b4e37b87b70de1098604186f304c21b4c3954eb380b2050c75947038f5e1c0a380c7c90e011d4e3e387529d831c0475ac7c90ddd1c2e0418eb50e1503f606780fc9d7f1f6c3d94eb780ba3ada38cc6d30e313af63ee87a78f9e1e9a75dc29901f93ae605d82669d6f094c0fe4eb58f8e1bb2759c03100ed3ac604582ee9d5f012412b8ead83260722755c04904ae064c0e54ea98ce21afc719868e9c6b19c471a4ea786a21cce291849c8dbb1b74399419f833a067c3334e818a4a3a0236dc6db0f853a9628681790a893a8e3dc86df8dbe1f64750c6710d813a763438e9c9d3f1a1c3638e9d85621a9274dc19700453a662a2866d08e61e343bb84889d2f19f4360472d8fb61cb274ac09f0a6d3a4e3ba87cf0f151a4e33486929d23146435c4e8f81ee0a4a3bbc7bf0eed3a36060830c8df71b6c37d4e8b809e131457c4e89830a15c236cc6d90e620a4a743c7730eff1f6c3bf4e858cce3a0e00e801f0b19060e292806d03060522740c18100da052273fc683098203dc2564e7d84a207ea73dc54308df1ef43df878c88cb1194046846e9cf316ac35b849c9cef19b425b8473090d39d6004801f06c539ce16682d100ba065412981fa9ce317ec5004e6d9cda2ee41cc8ba89cdf1b143544e6d875a2ef41ce8ba69cd7023404e8188875b0eb41cb8bac8707012c1c145c78b8e17443334e6984e60a2a733c0930132008a3ccc6b10f321efc3e84197832e06643334e65809610e41c14e6388860282730c6c70d511a9e34286a69cbf033c0754e5d8a3e106272dc4e30d51396631a86b89caf155c72ac43508d9394e30b86130d0a199a728c7c70ed5393e127864a8acb15942ae86b89c9b15542a586b88a9b059c0c486c90a9a1ae2725c1bb036a008a724c67709b21a4a723c5250d7139163ed87ca9c8709540fe4e418cd21a442ca8e3f8f761e5e3e78796841f083c71ec6b10e521ec43e94e3b8c6a38e628f86b89c6f116c23180a09c6b1a4435f8e338f7238c63ed87d89c5f19a433a84c70d2538b67168a7b09722a3a716c4bf099629c2715c6690cee1a4a714c47d08fe008a0e8c19b04a20742347c6690d1d) (q (ReplayFast.packedGroup 6 0x3dec14482fd05e60c0407386b90c4618c4410885d10522cb44434821812200640e4882110da2cb60d58b2c90bb142442e486b8e7e216e3de8fa290af215c31782d30cd2039c42d885d1052134c7c9873e90bb19a426587cd0e7e1dec7ce485b8cd220844358ee91c91215e287850b01ce21aa40dc2d30cd2206c42d8e490f7a217439f850901ce215a42ec62910b92cb602e8be319b60aec6708b2d03b233ea66dccf1185e0a3c66d504980be016c28b90489d1f1a0c747504b88e612ec2444c978a221a0c07b84bb095a3a1c2444c95802e001c0754be380b2017402d8be3192a081c64b504988f6140a823c6b7029141162e286668e771e8c39d5043837208ba7cccf990c3d410614987c50d211f663ec86bea0530b4c814503f913a18a440a503d9126189444e50398cee40e236cc6d90fbd40ee1118266a0730a4c34987c58dba1f1281bc46d082940d636d8488a067005c0478104a063024404282669f4b3e9439f4f918cd23e42817c2510336072a816c24b204d40ae314863b0f221f7480e50298c5207b43d98735057906860d081a30ccd1bce02a82350de5409e0c981ca83e300b40f850258aa614da811c0c308d5408602b84270ec12b260f28d408a8302a40598ac88a7b14f42a08bbaa03f05ac1648128a03b19e435f501b82ca02821fdc51f07f61ae280cc0bf202f059c05050159b660e9c6e6501388820e22808c24904cd403e2198468a01b092410a81f9832a07e2805c01f1fea38a407550098bfe28c2803c5f90be628b2802ce3f0d21165e2bb859680071d9c001500383b2311a800c02507d6019a7ffc78f0f993ff612b81c89ff710242354ff98076008a7fbc18f041207ba7fac5891fe71a243334ff184ca18d4037822c9fdf16c4318863300fd3fb621685b706e53fae0b480d702093fa630f8fe785b607ac1654fe5844a3f8e05d807a9fc30c240a286b89fbf0b9413c82ca9fbb0b747158e330d813f6e12682ee9fb33f641864f899c621af274cc6af0a523f4474c82db1f113f6678785709d331abc25a8e989faf15d42ca4fd588e612d42444fd188e63f4275fc5751d7d3f4e2948ee10fc715143c787e29fa312d477084891f9f1ddc3ef4fcd8d8e1ae27e5c51d1f053f2628e849c9f8f03440944fc5893a19842d54fc388f63a9a7dec47b09390dae7de848e86c30d84006836a9f8302f403d43fd806a0ff418d83629f7f198c2d84fbd8ef61f327ddc6c50d713e2e3128f8a9f731dd43cb85930ca6121a7dbc529097e15127dac6c90acd3ece2938ea09f630d6c2d84faf8d9206141844fad8a36048c27f4e7986ae39e27d5c58700453ea63bd8fa78f861a4a7d2c77709113e8e33886929f430cfc3a7876c9f3f14647a04f9d8f7a122432886929f37161c2c280229f331e143d94f97899612227cac47b09f93e4e3de8e2a9f233ba43474f8f84e60b2a7c6c19503f53e2e02b80551f093e260ba83089f0f1ef43494f858aee18827c1c6c90d713e0613582dd05853dfe12982c91dbd3df602c80b901413dee2928e81014201640a44f798a32140a64fc319077a0e0a639c03500f1307e60f815518e5307e60f8c1b02ba327a60fc15b02ae057c60f4c7382b2055c6394b958dc61d525b4cb9516d2091c5bc4f0d82ce0304786474784721bcc3a382e2972b08ec11c8b949b173ddc6c983a91b153dde1ca839f1b1d3dd612784370c8d3dce0b480d702513dc631a84168adf023404586488ad315bc35a85689edf09341334f6d81a2058409e81289e770c6479d4f6b815600b41f8806881bf04a406f84fc9ed3099c04f84689ecf157c35c4f6582de03fa7b1c1730a6d1efe1e687be9ec3030c1334f5f886a14da2ebc5d70bba199a77cc0cf01fd3b0617e80bf1d66050c0188225044201e47a485231eb50c960678ef886470c941918666880f3acc0188225080d368602a823f1d81101e2038f5a98c7318c6d04f5d863e0d8a7adc3030d713d6617f86b89eaf09c41454f5588421d827a9c04702de02827a8c17102093d3e12782669e53011c7944f4d8a461ae208bc2bb02ae045a7a5c2e901413c3e12681731e1d398e0b98e629e9303ac069828a9e8f0c441b84f45863e0d9a731c25b1cc53d0e21f83889e7710fc1c14f1787e2019a0f8c0b3025a081c0f84f1388660e0a113c2270d71101e05e8147080e01e2788c02106c93bf60cb81bc9ddf096c3254ec786320e2a736c27305a11f6e18883728faf10cc1c547d58ed6113a3e9c7990b2d1f463188e468f9f169c1b347cb82de040a3e4c0bd080a01ea0f8c0651dde07c218fc31f063a199a3e3c1590ec11efe34f8614855300c40a18f3a85430a8432f82a88ddb014437647b7884a3b1a3d8c0b11e2d1cae213872a8f5f17c473647ab883e3c423d2c0511e250eb61d783ac8b2f19ac2cb411780a6045a034c05100d107c602a81f08233014c08c411b80a6046a1bac04506e90dce022837280cb014403243dd80ae0f721b8c04506e10de6022837886ef01141bb41c38086070a1edc05707b5019e0288066891719b4245448f8cda123a246c66d0919122633684888d2319a434846958cd21a52243c66d090d166633585988b2719ac2c945958cd616523d0c7bf0f411cc63df87308df31efc37c47918f9e1f2a393c7cf0e4d1c163e787048d9f1edc36747618f8e3bf2365c7c70d95) (ReplayFast.packedGroup 6 0x17b41c68099010e11b468950c58b0616b2861c5231e0700440028e4701d51d7e3af87c29a2721c468984d717712efe2df864b177d344e43881a7071a01347818b9b07262ef46898b71213a42fe30b86150b0616c284ec097010e185c31982669a2701240e98b4a8bdb21c41c685ed1a2642741ca804d1e060264043804908da07546a5509d8132021c025804908da07546a74d13871a42744388d13072a0a2404c8087009611b468a4d138bda0e340268f0310e2344c144909c9a270264043846d1a2542d62ba85928bdb17b41cf909d10e20e3404c8087009211b468ccd550512075468c45ed89ae21c41c68099010e012c2368e0a8bd317b432d85e8a13b21c485a8871071a0264043909d009621c41c68099010e0e7c2368dbca17b0e7c6e150b5871a013402584ef0932420c84d50a398ce041c65e509d88da373284dcdbd1d0f0e546d847cf802a00143e7487190e20ebc1c6804d0132025427685372179357e0838cc49aa719c435e487189ae012c4388ba9071a357a5edc63500ea1062438c04d072e0e641c788a10d2a1eec3ba8bdb10e214242474bdb97b601341cb844910be0e3c1cd838d1abe354c5ce4d5f809a13b26a9c35b0c2d2f6e0268399072e0e3c1cd838d17863c0c5d04889862e0f6a437c5170d71213e37f8b7e905b03dc0e08c3e9033012c5bf8399170d1fb63168bda809b42dc851882d0d3e354c026886f0fda0e6c1d3804b093236b23f6d0a3009a1384416869f1032213407b80e7109e0254043804703121fb40bc8c2490f7039c0c4486f905a21fc41980f721461a7c0238aec90a303dc576404d905a013485184e70c1642d2077c0f301de1b3237fc39b074e36b2026d0a3105a1a7c0248b43214620b427383cb00921a7c6a98047187e02c404a80870092041c69a804d195a062409e8143025632645f98f170192055437f8118905b1b1c8518d53088a012c648885109c20f4419682b3214612cc351866f0d0a427484d8d5f105a16ec6ed482d905a21bc444887b0a1211cc07b8e8699231a1c158905490a321446a9804b056642745c2839b1b812146363804b0092011c40c90bf05661a8c342909d10a2312464185bb1921430631986b8a17f03dc42650ad83aa076485682fd1a0142f60258bc10736384a85dc04b008e0e6c6408107199d42e62398486a1470acc85150b78d0e0abc84750b59066070444b4d2b809601245a38ce599ca077c69550b3809601241cb83af168d42c685884b509922132858c84f096e21da857c1d303aa2dca856c047194f30e459b8107194d42ae0248047169a32be6238107195d42a6854887709ae2132854c4c1098a213a6a9c2b31aa5429e025804717822bec2518baa9aa7354c85150a590f6070441150a38132025402390a3214a042c29b8c68a14b026404a85371ba9428e04c80950a6e2e12850cb8302122bb26a9cd53213b026404a8536a133041c65f4d539aa60acc8504d53812a026429b90a3008e354c1599099213a20b47ff887a9abf01241598d3e9aa7026404b804b009216d432590a51aba354c2db8d5ea14b429470b85b91c3142962dd85bf1c4d428e34f83cd1b9d42868418dcea13f37042df8ddca13b026404b804b00921a1432485eca137012c6e050998d0e41523c4c7891cfd425e28d86b89d0f12b4743848699cf339c0ee8b34a12b355c0ea8d1aa127012c0238c6116fe041c65c4cf983b2075467c50918c6606e47dfcfbf0515423e024804704e20a9a846c1d51779422e2c185eaa113012c5bf81d51a0d421e0258b7f210b07646c047898efe1e22841c099010e11b2840c00b039141fe3308665034941f60b480fea0f70f6c19e90798ea21d921c2c441070941de10c82668c9b0234045864ca0eb067c0e44b5d8406081c0fd8b5ca0e70bcc16550718652199a837c1411f8d41b607f82aa802f011c07f8017014141ae3dd87970b251f5e1e987d707ad41a62708ea6a0cf0cdc832c5770b25418e290856c9fa314247e850618d6e417e0a4803100f5410e2c19042a0bb18d403a822ca0b70d241ac8022a0b336e45c483951b8940ce5a18d35072a34da6b4c63b0b81318e6918d390c36350a41bc849001e40cc048808f05de024400c81c90126017c02e883718c60b746b4889d0c92186c6d550578d0a415636386a2a0a735c460682071b0941463bf84aca09f03dc5eb504d8a22412a821c6090b553ba6284866d1dd12f6e0d5859897af410c5ed83e917ad410e1f583ed18f13ffe07b8c689f3b024c042846c9f273ffc2a24cfba09233ea77ac26706193ba61358ee899f733ec64a4ee985ba40a267dc51b19f538d63bd848699f7206c4144cf18a1e215a670c5250829336e28d814897c7146c02f805b0a01218e3c887bb0d29003e15988a5001e212440a886317c521ce02c805d0c66410a431c05900ba218c3198ef490c7016402e8893051208bc30082fd00b2016c31186b70c6a0524431889d100615dc16a851319b61e1c2c98339209221ca66dc6690e852f8e02c805d165b0a24114488789ba1272007c00f1091206e02c805b103521b633482dd1c691c2635887090271215e7c3873e801f40cc15988a5001e412464a48298126023c02f805b0a6e1402410c5770b29003e02c805b001e206e29081850291003e048801903920b4c049808f001e016c42b881b0a4a))) (q (q (ReplayFast.packedGroup 6 0x14fc25488768a7b011c1cd839f19aa041c64443fb871a420c02580cb215242ec70540cb8a4e012c0238b19175214f457984a110ed009e1cd83a11c4100061c685ed00021554364802707360e541cf83fb0196152c6e682fd0ae1152e1c6839b072a0e7c1fd86c90132025c0438bb108d10fee5848dfd0a9637da065c555004e17b400086c907f60e7c1ca838d0132025c0438049008e00f400986b9019a37f463d8d4d1eee155c66880af046e33242348df3029e0f9c31a8409084a07ec60880cb1aed0fee1cf839b009235540ec8d94804f17b400085550d92012c2a890b3004e0ebc68a8dbc804f42cc0258d13071a011c01e8015000a36fc6408e0b074e02c46f68b09051215c468b80270d72168c17e83651b260f9c1fd8635081a08dc7028c13083a20422a8c5550002012c2a880491aa236fc0ea8b3e819b026404380cc8aa315541d485ed000215442a586c9071a026404b8087009611a45b08bab1b162ec672c82669757012c02481d91a91032e01280ca96c3021c1c6809908d217b400085550aa2152c36484030d7116f612e81d91a551546364838d0132021c0258e1307520ebc6f78e0d0b7a154259fc2891a2d155600085ed071a012c2aa87af0f6a2cfc5d490b3174e2eb41d18b970d92012c1448b311612011c5798ba7007a005400285710d72168c17e836516da0f9c1fd840d0c6a02dc11b8ba515aa10740158811841a20443764b3f8f6a0e340248b3f169a2ee41c78b9d16120a2459b86c90ae20bf45b0481181ea20425b0c1d316e52cfe3da804b0f5e0e34023839707222bdc5de8b9b09461b2459f4b5d9d463b9259fcb09012e005400280130ae21ae42d182fd06ca2dc4206863510222d7456c4b21802a001466b4b09802a001424d851f06c51ed60258b7f17060e5c5c045558bda00043da80470aae15545768b8315bb042458a4555871a0264043855508d12af65d68391174115562f680010f6a2c2414483e70aae15542a5838d012e021c0258047007a004c5908ba915f22c7c59b8b9d029e00bc35c8cd10c6a10245d9826703f62b6c2128b7315ba029c55e86ec96430a242aa854b164239340258b3100922d1c04b80870c6a099c0e98b6c9643025c043804907222d1459786b90c6a099c0e98b6a9613100c2f680011c9a1ed256ec049046e08d459f4abd840e083459347b5a14e21fa2dec015000a100424d83628aa31ae4066c40308d100062f6838d009600540028c7d0002153c2b085590abe2e145d58b21019a2f1c1c98d5f173d033634f80cd16ea427435c40cd808e2bec0a780b30132021c2348003173e1ae41f38049169e08dc0258bab012e00f40098cd10c6a10245da81fb15ba10945b0802d0197081c376400389321ed2000cc7d0bda0e3400a80050002000c5dd838f173e12641b180cd0d923c0a001c5ed18fa0004065838d0aa615242a88003071e00540028abd0b7a357c5be4abd809200540028d5f16891ed60668f028b7b16f435c8087000a03345d0869f0c2e18c431985a500f62cbc0158ad28b7b011c35c80cd17422bc458b814f016a1a7c14cc41f007a0a645ac8055047a1d8437086170132021c00a80050c6218cc2d2807b07ca2cbc5698b9904120fac0344299812e004c0fd86330c2d033624c8cc6800717b42a885490d72000463e85ed1702032c5de869f071a322c0008c7d0bda2e040658bbd019a12645cd804715ee01245a58099010e005400280e7051201e459a8ad9005e063400183e51761000e0288311007a10941f6885907b603c400140f997620fb456c40cd8d3e0e3427540cb871a0054002839907262e6c5dd849906c6331c2a88f02800331f42f6838d009600540028ba71756154400083a51abe2e5a000cc7d00962dfc5d6869f0bda2eac2a98b19016a011c579814f00922d1c55e803d1612320c44186711dca1eec3dc8e310d821af4121828f084603e437880010196033414c87b50b7a070a641cc7d0096011c5798b7f175a1a7c07b8c831072012c1568b7e990731f402584b316fe17b45d5855316322eb434f838d09d612645cb86750d1e1ee4718877f095611e40258049168e320c12286bc9907012c0238af301e2012c5d58b09016a1af42118c829613012c02b8053174a13e45844c838096011c579814f00922d1c5bf803d0de20a24598802f031a1b3a63ec5ed190631f2668c099010e0fdc2344c83872a0e9c196804b008e42242a785611906041c66850898096012484d8d4f1a2b0a240ea8d149bf30e34025804907360ec46e18d370f9e422263ecc7d0bd9331e00a800506ce18c41b14cc5998a0e6c6634d5f8932335e1b383630c623c0a665c469191718c430b4c7d871a012c02380150022001463e849906ce0d8c07586311c8e158c2af85511996041c641839b1915332e66b839b19a131f6025804718fa0e6c6f78c750aa6357a63ecc7d1bf231e42a98107198d31f62a7856118fa041c66550cf871a13b27c4c68f1f121ee22f6c5ed1115433614490bea1970a240ea90caa167012c0248d512166353a865cd17075e3452689cd13075e0ec470a4d139c160ecc70748718d1e19643dc45ed8a7217b4438838d0132021c0258d1308da2e9a863c3931735344e86388710bda344c1c68099010e11b41448b34a19315dc3128594a18f0264043838d0bda21c42368b809a27) (ReplayFast.packedGroup 6 0x18948334d19817a3fea68bc5f3201134560558f169a27030c8074c9788e6325a684c16720491cae022872a910f14744434cd18a3633425d8c19d1761204620e881097b714945ed4cff82c603fa67ec0d720f91506057854099cb14247ea47a5814a1e9266bc6c51cb50ffe3348e4880f70ffc10f8cc700f6002c00681fb013e0f92668c1230a01332e09184ff0cca0b42663c08b011a07ec01083e496df110c12a80a096672dbc59981d919fd2dbe0e981d516dd322e21f8c9e990713742b34c81830a418a63ec6070d461a842f385e504ae0a5c21f8c9f0b5e310e0c981c898271adc359849d0cba1a925dfc4dd177d304619683d0977f11ec7e44bbb8bee06ac3168fd6976b092c0e74bb1852a07325d5c19303992dde33185ea96c319941534b5184e60b3203ec0bd00f92cfe6e48ddf0c3635c22cbc3390b2d2cee59d8ab30c56298a59dc6270c4a2972590c39b08a51ebe34485830bc9009e01387ae875b009c5de83ad1785009e0138d12945728bc8038a2a963322ac459833911592c260ca81bc960b11ec27f4add82da3f1a568c667063e21e62c5802290ef19c47c4485f86323c4a408c31307d20f6a1c2c5cd070919160cd8e7c819733940ec80ca8c87190c04f86448f9f014c06481550d991e0625d84c1098e29f23afc311083e0fc40168f6b0dda1b9407a875706e11c967c181888b2718ac2c946f38ce615d483586908db718ac720469b88d60f3a323c099012e191a2dec1d315c915960ea81df1879158e04c80970c91157e35e8e330d2515665a88b7703a62cea2aac1ef0e4a1bca2a8c4df0c2d12ae16d8b5c892b157c2ac86b888a7114c1d383ab1c1d114e6f583b11be10ed633a84ab0f023e9a14cc5bd009634ac065c1d519f9000e347875f076900061c68099010e0004236804f0006012c0658b7f16fa0e3c5c040cb8006013c14c8001092a032a1bccb17163a0e3c58c429980960a645cb8ba7074a2eb214cc69d17420e3c5de4001809e000c0658001012a012c023803d0a7215942a8856305322e5c58c8af30ac205745d382a908422b5402880ab07e20bf45b6823708a50a662f6838d012a011c1bc8af1162e057425485611e661a745cd82a90d362e8456980ab053200ac59785a50c2d0de61bc856107262c8c34f855f0bda0e3435c85270aa90de6188838f0856026404b8095007a1b6c58e815d09520aa456c82fd16e21f3c3ad83790b6a2efa3e7c051046e02a437a45638aa2013c00180cb00962dfc5be8b15071e15845c045518aca013c00180cb00020e3402581530aa22dfc5be842b071e0c445c085590ac620443e78ad090231bac04c8087007a004402880a7005a1bd4121823d08d22dec5ab83e700ce04ac096901f1609158e0258b7f008e2bb4254842b0132025c3ad83790b6a16fc3258b888aa315940278003019600041c6804b0bda15445cb8811175a012c5cb887715aa00b4053815302ea149c42f855f0ac5217e0258ad5172e15b45d386b307e2106442f48778d3e05d429387cf0ada206635990cc8f9f157c3e7481180960e341d28ba70abe204456a87cf8f9e1ae2408c04b074a2e9c2af8153071a029c01685638d72026404b8087009600f4009846907ce18d41fb81fb174a2d6c213823d0dda081c1338b6c8aa3032c001804f000215442b147cf8132021c20484688db7011c57886d7871e2bda34ec399218d155635986b70aaa15b234dc011000a1a7c36284df174221a407583370666148443c8f4110b1158e1c6804715e20e3c1c98af70ac62bf22b2c04f0006032c1c6804b00922d1c5a18b45071e0e4c5a58b510ac715642af869f0d72155604c80871995152e1068068892b1a7c867400381960e3400a8005000612641b14003892a032c1c684990005114e36b84528007000c34e84ea89df1b6c34a449589de0e3424a80cb0132021c23680cd1ecd13be0658499071a01242a584ef170234ec1d08dd10f9e075468444ef8002152c1c684950196149c1cd88190aaa13bc2b6869b09d513be66384ef0d71152e025854b1b79155600a800506c6000c2b184ef8d3613ba2a5c04b1bf22dfa24ac38d0196125435a8b2087f70e546d940cb87f6004400285650195119e008800501d5032e1fd86b7071a032c04c808708ce1ad486140cb87f6000402585550bda20442a580cb219642ca2a5c5ed10220e342a590b1073e0e5c24f839110d2126c5cd454b8092152c1cd8d18902302540438145031117b600880050acb148428e80ea87f70fec00080470aca17b41cf881110ee076462c4877800215442f648118092011c2a88c468bdb00040258049008e20446a885ed188520461fd85650096011c40881d918ad204600083fb009620442f68d92902307642b247b583b2360a2b2c0010096011c2b28ba90aa22be22b2c0010096011c2b28af30bdb128443f4565893e21fa1fdc38d0132021c025804707f615542f68b7f15da2e0c1c88b7d08da03342b28adc8bdb15541c68099010e012c023846d0bda36fc0858c608bdb15541c68047072a0e7c6d980cd0aca428a2aac04b0f6a15541cf839b1b9915566df83af1b790fee00082ff07f51546254887e876715446f683b31be115461d483ab1c2914f61ca83a1073e37fa1fdc52705fa15ac1fd4027873e009a1fdc38d21060fec29e90a90a97011c58f8bb915f2)) (q (ReplayFast.packedGroup 6 0xb9c7a5514b8a423e0a51aca35153d452633885969443134c5105147951612ec5504c7989b6134c50d495389a6131c4a94a21898e29ba50cd14718f1134650c84d10976288250cca6f098a28628a3c4d10976288a63cca73098a287263acc7915e20e6c63a51458246140a8a1c6170bc9450618c8386a27f15dc30e45f58bea2ae289ec0f718cd441634485e6904319c44104d9784e644126accd971ab207645e051058346441489ac6c90a4244d289dc67b0cfa26da89cc2b30611448e3b1876ca20b048c16682e705d244140d1812321aa060c00980a107be14cc6684e3f88c211640504a8d898e2a320d1ce3f0346448c55141a384e6068a88cc57b0c3d38fe1398e3e90f3162443c50a7a1b6008a71fc0e7034638fc5554f7b82460b3271fcf7b0ce2068c71f859712ab134c4aa4e3f9ef619c4091851b059a0b4416d81eb1c7d418633b8596a0a300ec1b29007804206f27bdd11903462aba410c625035620822cbc5770c4a165a6fcc6711bf13a06803859490b73b8442d87de9c7f1a4c3dd87b90f4e38c47bb8ea107b2149c2804cc7a0a21ee20d1c0e7034619c409182cd05a239cc86a82db04a639a4009906105d20bcc26c8f7b0d260f7c3dc8cd11c623eca2cbc601214d068e88c8aaf034638fa206c3391ffe165a0d1c273220a446489181230a362d441688e7321aa0b6c17482e70c8a39a400981a305e6331c17a81491ef63a0472383df081a10247bc8cd109d21974731843f0bde0f3c30880271fa2289271fd1191515155611a8554904318043478e3f104143a687480a0a26f0ce419b8a109e2f3c5c2cb51358c6e1ae288cc12322311d963b283da8fc71f8c360428185024352899c0371e4d437686e86290c4a25ea898c5770c3d1e4e37e8792a25f07042e04f8588ae3e12831c31f06c925e68318978a25b269407b8a6aa2570c8c1c551299e2e166288cc27305664462893c25920e9449626b84c11429448e09182731ce639a483087d105ea2d4250fc4d10976287a830c273024639cc73482d116a2331e28d812305d20bd417986b920c20234663853719a131f62c18c7ca243036c08047898f12150a88fc2db03d63e3a88ec58509d21f5a88dd0350d294466739828a86d719b41b5511789ce1aa288ac2970595444e1ac85aea223143c52a510f8d660c3273bc43b07c90cce1998e768e43063c367872103dd44360ca90f0a2171b2c3a6833e8ed3160c2d747038ed21de2368c7030da139ee73d8692a213002c0108362a207160c7f95037940e142c50b4a7d950e18a44ae44ef89de122a264c3df081d130e21d8536897b016402f8085012640da1d6c4c309920eb425e44cf84fe0b2a261c4c3099e440a261ca6914fa130c50b5107870617a2882c05b00324352881ca29096e2a423dacd3d0f6a2e0a25eca73097a2872880c0ff0541215e3348856a1ff012c043809908d60f4287ec2491d7143ee16682cf00ba09fa87cc4c112d543de02d805d059d43d626384db143d09fe13f8281004543ce2c381a4a1e309240fd49af8cea19dc4d750df86360f9280ed0df0c4e18a44a74449889228ca7f4c57b0c763fa480e50ef957618a44c250eda1da189c3148950a1db260c3178a64a1d718a449350e983020c2a836c2e504f241b2873c62912e543960e290e38bd6179c220c4410705396e3188e5a90ef14a425f8876a1c314a475250df94c618bc4c050dd956618b44c050db8d12162c33350d9817601da86bc04f0225435616882cd04a607ea773cee70d25434e71f868e90d719a443550d1a1a223ac285890ea1a3144c2868a56a19f433c285850d11c9433e5278513120d432e53a8bbb12a93af631d90671d7a4072802c625200a4192863d0671d7a1af2861c62d0f2142ee19b8d2b1c6b38d43ce50b38cbe07242f750b183d60b4235ec63b0cf21af2854c3391f71429e0d58e40a14707ac117509d83d63dda7ffcfff0f39426e29486bca11314244614edd8aea19cc76e4fab8b6616b41ae8faaa1071df437e8112a0fb03dc3be86fd021d41c6019807e9997146c665506b864e41c2831c62520c5419e2bd863b0c39296e13c82e5059925e64bc862d0c5625324bcc9790c5e296a831c6290c4e2522812c471091128e671e821091bf409451c88df0a1623ba51cc50d0a2628e2812c50f0a121444471501591f2144c521500f8862159a804c0bd00f1401e71f86949fff1dec247458d865216327fdc43107c93f762948f929fab0c8421c83e48f331e642ca4a35898a28d27d4c43108d93e9e34285ee9f2f14a47ff446f8a8a11bc3474f89911614a443f4f8588be02827bbc6251f093d9e08e81489e831eec3ba8f969e67123478bc77b0f393c0e194831b0b5537be6f787de9cfb132c267c4cf144d396e1a990429c9b03042364e498c7628c2719c63b1551385607b8e8a89ab18ec54243ad897e135450a4027804e0eb2041c0b70105384e80a8b829c0b3ea42474dfd88de1a526fccea30d2503b607684ac9be70d4c2d84df18f461f8435f4def8f7a3b926d0c1610141364e3c887bb1dc9362e3388e409aef1eec3474d5f8336094410044c98992132c25a8a249aa30a3c6a141f1846a07c2590c67d1fb91ede0ab8da08de717cc379469d81621eda2cbc6250b2d152e2228b208a7b00ac2a543b387421a720acc53d0765046e0ac811a9a57) (ReplayFast.packedGroup 6 0xe72386c70d05121b8c796855495cb0a242aa46998d3204340838c588d331a645754817871a1c7621a80cc873b0e743648175014e14e418682890aaa3cb410686e70e1e05ec0a78e8b115d15562aa810d23810e761ce81070d3304245b94555966e0424572439d98b22bac1cf8c56858f006c1b24119819204620c8c51d09321b240ba83250ad500f640b812b025a00f41c691f702ea1b2428e8039093215ac21a80cd18360ad435c82e705ca0c3420180fd0e3a034480f82c709f2217c027819102122bcc1ce8afd0b460d9418f86990c2d06460538af917522ecc5b98b5f0082053c21282070aaa062c0c881c91699391618c8382983714743648175093215ac0958add23ee00f41c6812d102e10d4066871d06192cb6346861690cf0bbc0458468902f05d4364851d102e12642b548178d9205d428e91f7007a0e3421a80cd061505de0a88c1a819b1ae42018816807b47dc096812b02ea1b2428e84990ad610d47e580e3007a0c2418582ad018603347a88ae2819b05b47e38f1d1f1e025c83b403d81c647dc7e584030c4614743648175093215ac21a8131026604b401e80cd102e0c3415981770e39205e06184688e3b03f4571417785b6149c095806100b6407c787830d165a47e201ec51d0d9205d424c856b02e60b6c07191f71f96100c31184350a4e04c4099812b0792118c1dd871d00b63f1c80f84f905ce0b947a58f53102e3914024803d02ee20e407b8882902f0acc737417782ee2be462381dd191d05de0538051021a2bf45798ae915ce2bd42dd823d062e10941b9875702ee1bc238ec1750d9215ac096920115c605cc36480470e3a041466b830d23a23c3c111886700c6205a900c6c902ea15ac16d86230a4e04c40998e44a3f339148fc51ff84861d82585c3bb10bd2b8e5718b0a983b0c5c212837295c704340848ae296172c2c0838c1c931f19dc33a898ea3fb022404e8468a3f710c486f51f99282018c50951f1801247c215fc26b057d47de0ba86c90a3a12642b84f1d9e3a3e3a8fac16d02510a7e0b8810285370a7c14d8304a3e7293407b899ea3e3007c1b24d9f9a6e0a3c6cf51ef8c6616aa8f6c19b04a2072221cc43906420e2a8f5c31b1ced150e21784230a8517ce2f985c284b309640e7500f8a66403c27e51e99e963e3c78e8306a3cf134c2888856a3cb10742284f938a1a3e4a42dc4bf10b5478e23984b922350ca633084ff0a060ca473b51e1a106123a8efc95f099a25d24aac4d912a947764fa82dd1371476e2918418a3b30bb418251d78f361f828eac2d50f21474e33482d50a26364a8e8c2ad1ead469e25c91a71f45473e2df85b91b851b6633e86d91d2d47360f981a28def058402d80c10ded472e0b08128a39302dc22851c7833e07328e2c425062e0dc28e1c2fb0d712c1628b8b04a383041c61c51bf9a7a0a3c6d248438c66210a8dec69f1855410e1ab8633208546ee33d86d91dc11c6638c81c2a373048c33282cca13331a484c8b84a36f36ac2df8d9ea36b0b6c6fc51b384d60a4287fc04b07a20fdc87f4dfb872a37ea8d8c0010a522132411c52910453b9e28484cb1dcd46be0248047235b198c32d82a696ff2d0c2df8b7ea35711cc81ad0350d1d46a62488666a34f1eec3ba90b8a11f1a248475193855a0a828a9c6890bdd45161ab9042a27f01d48a951318c4a44fa832c51b22893ec6312913099031b246404d138c4a419229ec6311f6102a6054853c87870f0c68950f98a36464a805c63321f13ef628b8fbc99ff033c67f4c7d8042402a3afc0410ebd03be02080ee8e8f05443a344138d0a31f2208c4130d6e1042861c66b2185469613282630141468e01c8e7501d5468626e856a8667143c1994cd587d233528cfc1a70b3140661279018a33b2aec3138a669d473a8c34a519b846208bc1318200a333016402f8416a30705645ce91831785465e2c2834f0b5540de331865b0549177e2ef8666941740dc284850f1415462e34485eaa1f3161c0d985ac9ab734745e181d51ab540a68148a9e9b3b09c47fa4d65a1f225d2679cd9d1b6a1aec6dc4bfb80be462a5fbc17305992fb65f68d6517f608246804bed97da08141068bf697db2fb41038cf2a32b39942f45193824245328c8c24903f9463e1448dd69a2b00b468a518d85e62d428c5c31b0045462612982009ecb0a9c7b282a2a30f095c0e551858986140a431c66910c536461f0840e96e32dc46c683951b21460e1c98ba8a2ff146c241812122fe460673b8502a2ff146c8a884ff07ca0484733517d823e13fa8bdc0e11c9545e634491610ccd388e18c916699f3388c5958cf919bd43d626c90f4a2ef0a9c06dc0db0ccd45a68b48dcea2eb0e641d88b7ea2e716b42c2858722e30384011516784ea09dc011516184f645c23e4c0350f91388e8b391609bcf38946f386bb1c4545c613e8022a2df2bf42548bac8abf19c42af516d8ca2121a8b5c52722a145a66e986bb1b45459e0ef81d3168536165c38d8503b235028b2c1b90461458e03a8ce0a24b133489251619a4e33e45b3515f8d16199a8acc03922b20d8a8aec51b22b7047c281515984e20c7a7ddc5211f75455e06980d50ccd44ee338913aa2ab37bc69381dd16cd454e2928f70a2a3146c27e514f80d605228a6c48309fd37be0ed81e5168533c633484b919e1354e6f78d529e97)))) (q (q (ReplayFast.packedGroup 6 0x28ae01880788bff0c8c1c345f98906120472545f5945617d42ff85f9156117d62fa8ab4962714d48be4b1189963e42587cb0f16222c4c0ea8caa9623077c0e98b10961f328c58781d919412ca600e800903792c8e7cd85ae8ab315646b08d2103aa2f222accb4116a6078c67741d79646075c59485590a7e339a2accceb03ba2ce20ebc55903c6075c654cb4f0a7e2d2a591cb231952347c29f8d1a9647355c59181d5196214fc6ae4b23964614fc5e34d57a11a355a341c6830c0212e48d5525d8672164a889c5830c12444a92bc03723a147e634a810f0df61f0a80bcda91ae20aec64e4cf58a223e923c0c78124ae134c26c8a6897fb134c8fc4bf980be10ec80b4bf199ea2ff45f8820517f1496e3598306a4af1e0492b8a90a4b3117472e52578f02133453952559cd614da929c65d0cca0a926b5c1ed06de35aa928c09b0395493e5e08bc50d762e425d4d233074e2ea2926c687249733f415252498c6a11a2923c43f1ec532f63868cbc94730b5c31780630a2628e2922c6330b613d5632d865d1cf1130e32f865d09862a3c7aa89f720730b7413580f7098e40e28b1c1ed04d60b7416982bca03712e42434f558d1226fa243c4730672143c24344c39f5a41945fb84c280ef1ad4359840f082e02f403b4d678c6a458a0a3c6630cb60a8a069c28b01a600c40a380790a4603aa0afc42102be1d82681c25b2035306660c812d17a933d667a8d670412340a67ac20d040e33d268bc0b51ea928ae5158d17146d0dde2da8376a48311a4920846d0c6a3e0a0cfc19f039548de1249236a48709542f447db883e0e3c3ed43bf86320efa920c4690a3e11b27f6c3a11fd940860a990209d77030c75d523f87ca146427f45df859a08022edc5db0bc6199a2ecc5d90bbd39460a98e50a47b10b42df83729d77093c75d523b871e3d1a91cc1a1040148de10a82669e5302fc79451fb883a0c4c1ee40db81b2036a728c4211ca105460a882390ec13fe618f8ff8a08b02dc22a43f587ea47ea2e5c5cb208948d63048633217d0efe1df8384a46748cc5ce839b1bed48ce1c78395177148c60c98f56a45f0a2c916c03701d5477e26984d914e934760f281df1a3932f665e8b15021630922f9c5750be52f4e8ef8209040a2f4a8efcbcd040e30c24aac95523bd45f628d917c98370fa460d51e587d24792915cef108a148a60928b509a1b36146868d4103aa2e1a6c2cd8503ba075c5954d8599be078c5a14cdda2aa36125a0c1d703ba2cf2594cca103ba2c3a2acc1e303ae2c4206ec0dd0251076e2ac8b4119ba076c2ac8b4119ba2ca25a0c55903c2078c0eb8b4083b7076c592522787360e3c5d04cf18cea33c26b1c473097212225aac63116a904de3e68707026d2d56291835b233120565678b55055a1cac042809104ce017440a8b5703ca358a5aac873112618045aa4f238c6a391a736c65f0cc61792229c5f10742114a66ec1dd03ca078c66e4b778c6212f41a9919896ab2b3c2f88c9111492b3e3958836959b2b345aa8acb040a2b3a5aac20704122ca2593c65f16ed212628a85028e57017402d8e6c82371cac791811a902b205444e81ed10912b365668b27041a2d527d5c6311f55489632f828aa44718c42d552218c4e487e2898790a37b30a48de8c24a43b007c2408f79243747d427e50d3a1a6344a90cc50d0a1223c290bd21703ea133a90bc023024e43ea90ac34b07c23dc2909c3df0a6613f2908c22f241f02ec03c520d85ae14343c8520b8672344a130c23b0a5a0982904c1f30595481e0918a5aa1d346948745205830a15aa901c7530e9948062028c72a3f3136453b42ab8d120aaa897c681225d3c0e78183e4a3ef3504635828f1b5147060b08f1aa367095c757819d83920674145514d8356432283ac25720e9428615182a702de45dc07f50799f7235da14ec6670bde067c14e507783ea0b4280fc1b10c6d3c460058f10853b095c14e81c8a03300c403f4ff784ea0a2a7a9c633037243127a8c6330b59363e1d38d8e9a5f148c1ad849c8887110c80c47c585ba19dc2fd8ced0f8a3b925fbc16d17ed33b60e091b28ab3156467681d903aa340a676cced03be34ba62bc03f18ad31c605780b3016e2c7262bc041008a2bca628c28505a1306e18983dd20f20cfa019c0331f812dce01c849c95df0b7413582bc95d3110c38f4ae58c6216ca571c0d122991fa61f0832a8e3b054405a86f48e23095410046e988660e22373c657095d1b4e33685110f210e761ce85f78bf61804558439d956a17dc55c41918c062ad2040c7110dd100f6073849903221c3401e8539073a080c57280a70056019437086e70da61c3c0bd814b010205440a6814f15c603447e382b51fee1c740868c51059231c238ecaef203e2ba21cec49903221c341ce8ae48e1b4284086810718cd0e761ce851d0d9205d424c856b0ae21c741e48539007a12640ba86c90a3a15c42b58191073a00ac386820901861fa4083810920222d7a3f4c7e920222ba23f4c10d03c6323a386c0a70fce1fa40328f0f0dce1c3c0bd8151029e2bbc0868c70873b0e740c881750d92147424c8571007a1a643868b730aaa083445481df03c20f2457e4b7382ea1b2440bc28906191c360538499032200f429c814f020e04240bd870d17050e760ba849903221b2428e85710ad600f41c6881710be) (q (ReplayFast.packedGroup 6 0x43a23ac539008e0044002847515ce4262637d09318de0bdc8434aeb809601240238c3f1a6e34fc0798475885611d22abc87f094700140238011197a061436480eb0a3a1ae40258049002603dc7b98c3f15da155c0ea81d9079e30cc25183570f3b088c0de413b8f3a018c383813a95cf0614075485989c249cc1e482b30d51215625d90b88fdf215442c8de50fdd16f657585bd15cd31665878699021a04242aa81d315cd30f6024804720063162618c049008e30c40ea8c3c9e8f0a240ed478381ce13a223ac5310f061d5c7a3837108ea122a707c0491c1d41e603a8635046141b631590789ee7012c0238c6118ce127c6344e6da37e319a687c2731ef5341e6878d0698df012c024804718dd20be34286a4905720ac689882e9b3f00440028fbb01d531be6cf8c6e9a1f16fc687487188e621c2641c51d1905356628e85668aff01246ac457d8afa15fa707c1d31bf7077c5a641698302453a06bcf7301ae3fac0b4906c977b0b4c16a88ba8a97152c5de8dfb1c1d17ae331865f0cca17ac8938e6c91530b4c16a88a89f8b094c8e54bad813e0bba2a5c54b07322eb245ec91d05ae22f2350c60d06ae138435086b30d6a3f126f4c65b0cba138473c4de58a22358a6b9cde91bca186c6b9527d87d61e926d0c05b1b41480e1d68dd683230644778c6010c0a28b20c8c191146d1f6e1f8802d071e0c443ed9203067d1f5629f87d49d8b186c87e4d838cd619b45404069883a0fac2278ef100d1128e2518d82885b01142168ec4990b199c626c4830902008a5ecc3271b392f5e5eb8c4d190a2f6293dc6490bc932161f88c84a4cb18d492c50218c022a8a251cd810946314a704c41f08461074704445588461152649c40b18e5309e0bc88d4982f2a8c2948a9482ef0234932414fa2de2f1a0a6c14d02aa053c0ad8c92829b05dc0a68157184d05de0bb8c169c6738cc5554e859d0a23a42868a549dd719a47754f4f887a0f925cad0db172a3daa5b7c05d16dd1f1e02987c68fab107405a90210fa9380e0618f4f086e49026fac089013a11b26bcce031af2186c6fa48d98a26143c46c51cf8bea183c6eb50159bbe473c6a048eba02a144428788ea925b0b5c496527980c62f824d0c9a10976134c4db49a19342131c4d6527788f6120c07540838846020a93ac34518f14716061846c9e3f43d42608a289113222478f91c4a477143c19c8fff24b948ce87a8a2509ae2a4252fc65f0cc6179a4bed23314be18bc4be52338c5a18ac4a8522799d617ba90ecd2f0cc214f2163c007058d4856543862714813a1628585131219037606e8e850251484e114902f03b508fe121823f1a45472e32f866524712b76331865f0cca06846af87110bcd15a656e91cb0ad1480690d8502a3f70b7477050a98c5642a2681c0c11a0529a633c8a6887330e6491351c98a2e48528bfc3e1243917ce33985f2a01f1454807517788464722004c01d0011365e2c78d96a24713747e14ac983b22b22444c425111143f61f491fa8d9b1b2436650db883e48ea10bc21721f93e5628a92129d73145c7ca4b3982862ce274dc0bd240131f600d8c7c8ebf0e3c3af4d9184fa45da3e7c0410f9d1d1e0598746801300248bf440d8a1e103263cc5191b21286663c8a1884f709ec86d485f9cca217c20a4ded806e3a6a6f5c5a70c263e9c30b4ba984423ae25cdc42707d214fc40891230f610be617c86b884ab09547c64b618cba2d821d7c3af072348cc1cf839707222e6a1d7cba9075e0ea41d18ba6875f37ac1d78b9697532ea46f6484f909e36f2939c51d09be1b142b345ff8cb6198c2ff527186a6103a846c6c7211949be12b81cea0f3142c19c84cb20f137f626c8dfd1d49442e79181a28aff15d42bf910a99db03dc8fc46818d0233b21c2c3c50709498e07b9262a4db065438840c58cea132c28486930f761dd46b1406b80d60312935c3d71d8e0f52934c60b20ad499e2708fc29cab395421a9265811214da614cc2924ab059c92a526385ba09ac8dd4f158b06422c78a85e4a4c309ac7474fa58cda3e927ecc6c90a423f647d74cc7998e1a3a744c5211d11481630b8026a153143c8544cf58cda33d26c9c6691b251b36290920481e303d407886cc9a0710dc681525f898e44f28d3c50f234d382e07b8bd497532ea47054efd88f600dc77e51258f2e1dd42ca86ab209538f655c863b157535a66618c6d020e2e22617c43708d92f4e880810494d315ec6b4421385ae018c2898e3d0425287e317920c942f449450f8a17098a29a238ac0550e292f466178bd317a146ae8f6917d839e095c1655139824643520cfc2a5054e095c0cf5137849a099c0448fdaa23332b461f81071685429e2d18612a11b0acc804c28b0cbe1a927d1c4df1cdd3c9626c8fa29ddf18ec88c4e63828e179a66dc4b5090d0cd689b8a1b066a29022b1c5630ade336a711c3cd08c92b6e083810915b5336e731805b19b53586363913884b3173c12c4d5d86a62b926abc2d705aa24d268fc04b1c4531de5cd83eb173131365eb8c76985f01845e98c2f041a313268dc025005600b45974ceb86460e0a673c00b003a03aa658c01d004244247d583668da303940708878822f014c0c786d1022d1cee21383da857b187c39d82bc99573c9477782ca994709c46ce90a699433e6c0dc9244968300c48044b398172) (ReplayFast.packedGroup 6 0x47d5482b80022b42411c00120b520760008c7c900b00047be47ff80023c323fec0011e1d1fee0008f2a8fdf000472540a1800202823f5c0011c6d008e00080228fcf000471440db9a26432419681a701b51f763128a328f3b19d425c8f868cfb39646cb465185a6215a323c62b0c4a283a2f6c5110a1e235a2c9c6351f9915561388cea8947143c19c906d0c9e194471a8592853342a46bb429784d20a2a0a7c63500ea08ba06dcbdb227e41e40618fa88133149c64040978c5628b204ad1b920c90136072804c810f3c7c919404d8002332c7d681f51899012e3188e5c80930a5c8f6404789522e5200ac00101ca45c2009c1c52209004606d80fe800b31dc5694001800a025400a800100220acc85b908d1cd2137c7a482991fb63eba008c015009a149c3f787e700020014846828b1cd213843328f4900223db40a284fe8023005400087e70d8e19f41864001802a0acc000801300222132009c015216e004400a879d0026138c04c80950a6e00543639269012e02540438049008e429488c81890a361ae409e85010aaa099c0a74013802a49a402490a51a79004600a86c7012a021c02380050026004485b85ed0d4a398465e865d0cde17c407381890a3a3f2435c832d0b4e012c42c8527037a088c18382db0d821f743cb84a31055012e00a86c70022021c04a80470bda32f407381891cc21a9432e8fc90d0a196c02580490c8e37aa2f6c011002a137c27087ea8023004444580150a520132008c011000a2b9c2f647f7872a352a3f7c0150fd701348d8888a8f3b1e7425987e7111602540438047197a1334260818901ce21a23f3c2b300291e7600a82b3096600543638011000a39bc352865d0cbe196c2f6818501d63f242d38e5310fe00542598e9f094620ca2f6c0150d8e17b435b851d1b3d0cf6188833c8f07131c676469b88e63e922abd24904cd12ae3188e3888cf149c25542998022001407581d78d923b2a00ac001002a214a079c5270d99005600a8011000a145c28d80ea802b03cc00a829901320254043804701ce062429b8f892131005614c80f30132021c0258289002a0d5c0eb921d0d35075e14c8289002a0a1407980e703ae182415683cd0922021c04a81891116026402485370d16199c2cd8f59161e05e42ab87fb03821faa00ac299051203cc04a808710f6026404a80150a6e119c2bfc3e51d71127e07b8bd688cf222c156804901ce119c31a8f59161e05e43ff4467812e021c0248267093e05e458741d7853203cc0248f4708ce012c002801305fa3d642bf83d106ae1e744458099012a012429b81d688cf0264043804b07a60f541a8846a85330a6423345ed812e021c2f686b88cfb02547ab8e691fb60c222f6d03b061915fe04c8097010e0f341e38d1921fe099c7b8846a8abb062418545558132005431a83e485330a64079888b0aba21d4266888b0132025427485371106155429482fd0afd1576079888b0532157426c84e90092048c687918d05ee1ed22aec55d01e6222c024804709b217b441f867d1bf22c8416d9193103919f62f680f3111614a443445ed81e6222c2ae829902ea17b43388ee71046149c0248047055a2d847b684fe8bdb03cc445855d053205d433b8ee701e63e222aec29902ea03cc445887510961334284855d055a20e433e82dd0fc614a4441455d81e6155643a888b099a026404a84e90a6e220c2948dd48533155407984e90531155e0248557020e32a22abc049008e312429f8c4488eb1aec14842f585ea1ae214cc0f31116026404a87810a6e155c144847521560a6485688231781155e0238cbc8aab03cc02382ad0f0632f22a4c63124e1127e40287e70fee1fac83087fc81e703cc15680f30d92012424f85ed0d7218cc2a4855519b9127e3648097010e0124002801304ce33e40a781bd093e1ae22aad08f0c2115268d78099012e012c02482230c9234348a9861081e703cc419449f8d92012c0248cdd061a169c2ad855d079d053e0248005002633e466e85a5037903ce364814f0a4e03cc25984dd0aa6152435c88a11c561eec3ba8097010e37e459082db0616099c10c86351f1e20ec41f88412036210a079c0f310fd11d6024804705122c3c34c8e0f0aa90a6602382fd05e242ac14490ad15f20a3c5c840f381e6012402380f708ea131c450414f81e61b240258047029e1b342ab888301ee119c28e856b05fa1fbc14c8afb093e2bca14cc049008e0a2414c8c31093e076462447ef808e30f457c45578092011c43f84c701ee11d657c8c47051242b20a7c0f3114221fc26e8011000a03dc23a814f079a3204075414f809601240238c4b029e07541448c3a88eb025c04380490be217ec3008897111e3d4c1338f4681e7025c0438049008e155c26e87ef01e6220c07b8c3f15da07640ea81dd18a630cc635826704420f341e5926517aa319462f83f110c903ce26e84b3071a01240238e2b01e611d407b8c3f03ba2bb23f7c6c9012e021c0258049002200142a9854901d63ebc18686b904ce088c319828b1a1a2ba4332865f0cc60a743084475896638ac3dd877509ba0e3404b80870092011c07980f7187e2bb463581d903aa0f341e58c53186632046328c5f04ce08849328bd507e21fba079c7c30df61eec3ba85390096011c4348aeb01e611d4630828f18dd03ce0798c6902a6))) (q (q (ReplayFast.packedGroup 6 0x20fc4f08357033e06e42f88147203a039c0d38669039617ec6f7891712fe084c53041cb865203b441f89e106ae067c0da81bb01c63464816918724b5067e40a85f10b5e064e2c28cf4828f488c32d86630cc2067c06780ff013605bc0a340ed907e38dc0c985fb15522a1415686710bf62a6c239879d0a5212243ef86c10ee60b6c3bf80ed0541064e41f91d10326072c04f846b13c21a342f88e3e9cbb022c6394e4b8396092c1154e3f89d249aa235c2ad08d538de2fd8a850a122aa2235c83f13c20ca42358353146248c40e54daf84963d82235c83f13c20ca434685f11b5e064c0e5808b013e11ac88e92229c172adc314897e9b5f35742d78587039628c6045809f08d5278630285fb146120fe19489e11c1620fc2f8858306ae16bc34483d106fe0df471b85e70022199413e8dae9c6f382c194883f06ae27842f883d106fa160c2d78815038a06ec63b483f8d1a0ca44f08e0b09d2205471b8359069220fc2c186890be20f541bf8e3f0bce00463448efb0e3e00441554e3f8d120ca42c18e0b1c6e0d6440a8349038a455c0114e3793c2382c34685f109d20f5a71acc8b1e29382e194881504e2382c70781b503761f9c8814e0b84e20ca42c18689102a17c470581b51c5306ec5c84e0f8b061a2440a85f10ed20d7c1a790e518ed382e2c186890b5a1da431891589b5f205459145558d1215543d78deb211527862f883291bf2160c40a8daf1cb611ac2b787af06fa0eec2d789e10fdd37e621984370f5d37b68118e8d08d537ae0e386489b5f160c34488150be211943189223218a0d346d0d1570fdd30be2b78c2e9b3f3d6c2b64d778be2465c40a85ab0cc2196c5914d4b8be23d4a68cc8150be2208c43d85aa828f161c0e5814693c3160c4efc68922ad12fe4ef84bf13c1340e40a85f10b660d344194cf58b0e3132676ce8322ad29b626984c714d928f6284850b147933560bc82d71f25334e5b085049997008400681bc9993144c51d4cb5960a10ec6434cb18a1e29d2654ccff0541328e0be851b023e417a650c5fb17f9026604c8df8991309c47794c8788f6145c642d20101a2140a63ed13301f73be415340178d120a8c15281c701f6005a63dc47b0ccd31de3f3887e903b003440e4c6f8a6e05b42814b738a3a19842c48b7306ca3f22629c27924960b32618c2d314010ca6300832896df1fac5b780a08bef13642638a8e86531a341ce8c310bee2054364832884f709ec626c0e901c6008a624c47319e90ca628a868904e2474492b92771142199c59480d11cb20ca2623c2e5061114d628a85710ad614d43f54c458cc2179a61ec689049a093c7314c318d1a0e742fb8815030a1b243448271055a495c18480e10da20bb407f82a7038a2e42611c53309fa3e5464083e31ff517de2fb8aa2984307148c545f78bee2a5407380c514fd301e2858509147517de60388150bee0ab473480370d1209e452d8fdf01a2065443c8b90980f2a8c4898c0721ba2cec28685f7102a474492b81b109b205e479287c30f1e14645b085451142149c5714c07922627ec286866923aa1eec7924c05819e0a9a503c2ed0141236629484bf0abd1f7690c8511120d025e0c88097145a19c449f8597146517b606880ea866b2f0c6ad8d1d1dda366206dc5ed11b2281a04bca2d0cd23b943dd80db11b61f7419a80970c6a301219acee50f761e5c5168a33219219c480280db11b6185c19a86351c72289c6fe852914450cd64c8833514463cf426380f70f062bf464781310a2e077c2768be118b608947c14c058f221b4c2868a1b180a289a04bc097243e2842602c6c91e991ab68f681da81b73b943dd8797145a19c433486ad180a289c3ee8a330f22036c2858a10980b1b2451980e7200a3c8c19a46ad81ce3b943dd8a2d1436134c50d86af0d5a1e9c3cb8fb9065a0cd489f863500ea0f6451990c91eee069c85144cf9096133a601c4d320692fee0b28eb103112c7628a8f8296370b5c8614af985a6430a57bc0750a4a052256bcad7146d1b6607b826b05ba1b6474742bf85ba38c439a82bf1d2d1cbe07b91ba8db31cbc36c8737057f149c15f811516092bd63648ee295af26444e99039144528360c2881b15f21b32079c0f316b91e560318e0a8f0b39fc32b8e8e8c8f1e543c28fb08b9f19947e445c58b9e17148504097812e191c506420997aa30cc1048c4e82132b5c57a810b02122c6c58b83e916392bd657a8107173a2ee41f48bb295eb332466a8cd295af2b5c5fd8af115ee0fa457a4bfb821a308c0ef8c2095af322463d83e9190d0fb61f680f981f20fac1f48c0281f336bc1f88c04800b001407c83e907e22b5a1f6cc071b8e0fb46d846998d3232d25fcc6170322375a5ebc6610cca489a5b7c1870ae100060008b6e978300046d04b91800232125b0c00118992c8e0008dec95f700046814af980023f62575c001164517e600085f895cf00046504ad180022fe246bc001196121e600088788da3000436848a18002328a44bc0011ff1223e0008eba9117000487448838002485a43fc00122f121ee0008f9a90eb000478e44cf8002133a434c00123491bde00086f690cb00048f444438002110a42cc00122e5214e0008bfa909b00048bd484b80023d2a421c00122cd21060008e3e907f00048b0483b80023e1213fc00104fd20e600090fa9067) (ReplayFast.packedGroup 6 0xd5c8a2819f0d6606d43f38c4d05120df419583e31bdb37b41e84e058d5e38121ffc3ff0ce212bc35785551c56039c7714e2b802238fc7318f251c5e1eec3e187750df6379477984dd1e7a38ac71f80f7098e0a2408881e318713b8e77984d30d261eec3ba8d631e4938ae26e8f3d24bd0ffe1ff8e3e9abb246416b8980929f23a416b894e99e323dc16b895c920f241c16b896c919f33c446782d7125d33c616982d511651e164ab82d711e10ffe300902107fe1ee43bf8f250f861e3c39684d9102a40e44fd8f1d1cc6068c687804d05b6149c3c24cbfa04a199a651cca311a60b4c45c4ca385aa0b5c4994a8d89b22a323f4c58906fa0d1424087e8982302246514891902a0d5c443819f0f3b038c23e87ee8c0b2a1c4ae916313d112be30280e7095d189e44d8f8b112112be3138ef31c7e12bc810850907fe3d042398f24895f3c942698e3f0aaa38ac3dc877f0f761dd433b85f108e603dc257836d0f3a1174608848a8f3b2cec6788f2a8c4f15543ce8e5b1aba38b4076862710ae004465f4ebb84423f8a6aece7f0c0a061436485f1102a00442aa879d0c4e19c472d8e910ed2084c19683491cf2197473b869310ae1eec3ba8d5d14e241944d5903913d13576245850f08e6292a3cec7d7197619dc26986050aaa20542f8862710ae143c3ce8353244635742c2884c9d2314847c181b51ea616a40c28289102e00547d7824d04ce0df406183d09cf332041e386cc8f3b17ec53046059d221e742aa8357033e06d40dd88150fce221c30280110be239e465f84b30c4e215a302ce850c62181273cce790b0a31323cece910c4e1554338879d11ee392c2698e5b188e215a3cec6711d22189c3ce91e70fad1e7674886270aaa396c73f8c4710d5189e2aa85f11d76189c3ce81b91ab93aee72d8f5320393a467318e911e3e3b8c2aa85f10cd23c9471787bb24423cac22e8eba9e57180452e4f258c022a5278fce3f204213641ff87c30c021e3c78ecc171d493c5608187cb02c60c22787c4dd1f7a3f0c23d900f190e0d1c1f24f0d8c463d3459d4e919e1a3bcc2698e3f0cee18047488e2b0d921eec810877519ca2a52748c8570c463a4459d4f0d9cc61444779c60114fd3bc640a85f11d953b9e0dd91129dc718045594ecb8bd60df44214ebb89ba0d441eb4e8d9ac62a5273fc4c709a629c273ec5190c6a1064207807300de0f7c42588829cdf26fc26589aa9cc718044894cb1996223d428788e6996314442898a3e988f311c6584e4b8bf6245a65dc011197538fe0088601138938de4788d6311f9383e0bc854694f7383c47b850d14f5383e28485111219332633a8677136132fe33a8677136932ee2fd89ca996f48240504cb19482144c47b4be5997e32ec5f28cb71972011c6124c0796a23e3c08e91cd0141046e064811a93af278c28789d69263383c49847038ce61c0a4bbcc071962293a488c91105ae25da498ccc911e1234646888b505aa24c2468c2d705a6234271ac9bb0996269a140c127050138a60b58fc694ef17a47ea8a76988b0a2c072884294ef13f432e8c44934729dc4d1850d1181383e288850f11c927864f0828a91df134c4774d77898e27b22aec08b05ce157263bc09b03f626ca4f0cb29245926ce1748f8e8fbb48643ee8a748aab15544f0435d86ba2162381c6750cee26ca302c0e31aed0fce38183f28aab004434685f10c0a15547a980968ca30d7c1a780228aab155407386508aab17c4328860500221a3404b855518ee284428988da98ef181449f8c770cee33d442b86051bf3131c511493f927e0b5c46d4c778c0a31da5d3c6351e9915562c185548d830d3c229c27518990ece22983b3172e0e945d343a1a2ea2e041d08dbc8ca317c47788f530ca2181450d4651802218144c88ef10d8206d433b893f19ea37e426986510d9224fc67a8f9f1422143c42b82d313a609cc89c4651927e33d473e8a270346142432889d29bf300444c8867711b60b5c8f346c18c0a3bc42f890c50c621da419686c09a3f249c16989889a33347c2f54d03924e0b5c4634cf5946618a449f4c7780222642623c5110a1e23a253bc511211129467e09046947b0d34911483f845e08ac05d8a2a8ffb40bc72547dfa2ae03aa3ebc5fb15091e762fd8e0a8c4f17ec55b862714c1159e3188d028aab0d6c91143298c663e0a0e2ca3d14a2143c53b40ed81da29ec2858a4081db14248884011865217c40768555002227841ab84dd110e11f43eb4011865215542c188150be209c4881847d01d211fc63b87ef038a0044707455581da0ca42aa85670c461acc31886330bf62a1454d897f14c233c416982d71402245c1568185188d159e2aa89e1065220542f886710bf62a1454d8a6d0d261eec3ba8de5122e039442c81b501c234622aac27101da0ca434688150be21a243ce86b30d6e440c2aa8011038a17e42c1881522262e422aac5f10d1213ac2aa8df90ace10fc78a479d8d120ca42f890c5036a09c440a85831c511b0650d8a23234e2842235c3090ad61ff42b840118b061a2484585e706fe0042109c76904260f1c86286b70d661da42b88e350ad9084e86286b70d661da42b8856b07763c520e5c63322c9051e2fd897e81db20fc4f083290be203b42598ca106ae3d541eb83d3086609c489540ed907e278419480ed06ae067c144832901da)) (q (ReplayFast.packedGroup 6 0x3dc64b87730efa149c39686fd021e14540ba8ae31ac203ac16d8037052e3a3a0f4cfab0d9239340f489030a22013c4288a950c060cda428c2b319ce3d547a0896903fe27c40f68b56866f0cdc7ff8d2a83d33eac1598f3d03d2285c46341e99f5639341598f3d0a2241343bc877d0e361bf486b81751ac20c341268ce7039244640f485f120ae190c6b485b9009e21444e541e985660c3412e8fab08e63cf485d804f15da07a407b81a7138a39a47aa8fac9c9b29c41598f3d1356285e07b804f15d90fee1fd82b3142e28dc557891b15422a2c0278179210641321fdca1707f62abc48d8aa115163ea482643fb942e139c36386a520123984342864307f639246ec4dbf952205e4482460f8bea183c6ef43a983da257a1cfc3a9073e36e48a08dc48dff1bfc1c78b7c9a63027c7694bad82e62eb47b14a0f905a283a612c28b006e397a54cc1df1a6120b64168aba913b0d5c30482890ed122562948cc324aa3772416c2b30d8e49a444e84b31cc23a7c84686a50c1a3cf45d5865d112a27344168a9c912b12cc54c8895097613045418aa71d4e221c28e84af203e3e0a44ec89d09c2138c7d58aab1232273454e8a870a52325a51ac4731d323e92507cc25146a12cc15986c71cc2423435284d10d0a184c2d2886e87db0fb45074c2588922aea57ecf3d15f9173e2d285a30b9e0a2a55fcfc50c2d11261598dbf155624640bc889d0892324479e89cd153a14a407b8c2524aa31a244ec2b31d3e3cf44e6913d153911262f8889d0d8e400c22491d124ae09c424880e3092e256c35c85a50c25112615986c7153a24646df8aab0a1a05e479e89cd01ee2afc8de8f0d1cd63934632844914c6148c2c98ff51301400e7d58a87123236fc555850d02f228cc8018ab3066e013c8f05003939a28cc1598ce70c0e073455b804f03822d0a7fcce6b1c993a462d38d2f1d213fd616b8fdc9e9b2eac66e4e17837a00841c383a11c2d39561fb8e551d7136c66e88b81075636c2786cf0d1f8a3d327f1ce6b1c9a2e027eccefd1cd13d363118f4d20393f1624c90909b7f1b1c1598fc51cc24234352868517060fec5194b8385661b1c35286850cba398428e8fc9214e1ae21fdc03701d6007c1c38dbf0c262e0c2d383fa9f8b137c7d589cd150e246454e8a330a2211cc07b84890efa1bf47e0c04f02213eb6186913706113eae15982710d0e235c6488ce701aa033c64482a70cce17248c34fa98eea1e2c8704f1d8a3643024dcc47b1f0a0c6c281495b9fea21e443f494da0f2053c124923888533ddc7d88313085241ea35ec6ab20ce1af41ec916a927b10e42074333929a256c4b383331279242e4dc85090a22242a390cf1d0a1e1424529461990da186457742419f1644c47bb82410e413e6e04585de9f2b06e4439909105160d241ac88429f1342747c743cf88720f3a44bc1b1112d28f651e87ef10652b9631890bf15c93e1e41192449f0b11ec8c08b048f3b2d5490e879d1a5d3df61ab8ae69ee718c41a68c789ee3210c1454f55837223348484f4b809e2e0a5edcbdb1ace06c44294a69838229a27a0cce704e639a486a81bb0bd93cae75791ed1f1d3c9628688629e3f00c42f64f1d947e142c53c4ef399da03aa137c8730c6609ba61ec2db1a1e27a242ccf3d191d09be072885884db09bc13686ca97c718a490641938a7a2d540c94ae781c603a4573467d90e618cc8cb900b1899092e1258c3c812f1a3404b404d97c60132251c4cb09451156292867c816f02dc22a415180320542419ca3d10653a263648e888027162c0094de98c1a37a2771c51922fd002600f8008947b161451e4d838cd2360a162c2c51f8903c602080f090eb212c43a42b185624932588c5091621235e138922e810708ec04148658e5621923afc0ab0ebd054600588d6816702cc0a84d1782a6345a573c87315cd220e87b8882909b21346224e179b6e370c1c78dd0925b0b5c4ad48cd80723d22456c8ad05aa24b2456c8cd05a622b2700c2d5114d378e0bc8782920323d46b1890097af19745eb4bc79c02385c1ca8bc69bc3378c5c983951bc13a462328e12996b321c1f2809d1f8e32d2738cb390619398e3c08dd686d300e41b44e4b81d2418a715c4af110d3816896850f133203dc52346058c0a26aa6a5c973155626fc8b189f6997726fc28489aa937329e428688f4935f269428489b8912312cc2b887808dcf0b7493045b381ee1b9c747455581ee29ba261c8631dd613644d744af868e31321ffc49d042f11f462641478aaa12bc1ff8147042e18cc2f881b90b660cb41ab8cbb0fae19dc2698e04842f0ffc6a58147895e00442f884c3028e0b5c1698e4b1ce209cc0d186c90a42061435c81231ce60b4482391ed042e076a261c0110aaa0ffc72d84af102a17c444884c30d92039c0c286711cfe3a44349876904261eec19683491cf2197439b8e771c0a26ac832860489872244008855507fe3b9c77884af0be2068c7158e2d1a3e19dc26181b50ed20cb4702895d05a627a2261ce2d002212bc0d18d1f0cee1a4c3dd873707fe160c40a8b910986181471f82d3207225a271fc0c513e12246008855507fe3b9c77884af194638fc4488ce721aa049c0754e3f895e0ffc2aa8ca300223b9c77888150be21a347158ce721aa13a4093882300460df41e94e2b9dce396c2c188150be2) (ReplayFast.packedGroup 6 0x16242f48f09065518ee10a910c8adf06f41338021011a15bc88345e39cd63fe41c183ae8b9f09c407dc68905460bb4138868901f5159e05f829d9dfe0622003c28b0cbe19942c18f491eaa001c00680391e263efc57286b307420c341838afb0539155e2e883238646399c675454b8c2e06e47b083a1013e12ac8e244c587421584186447f96622cf45658b25166a2cbc2df87da87872d2c5a2838f168d0ece1d983a7073635221d9c7f71a9d0e4e5698ad9071e2b521afcb5f178a186c5d942a980920d7c1c982a887330ecc2a5435f96b22e8c30d8b9885532e945d7861b16b5094e1d3839518fd01265db8b630c362f2201ec1e904c20e6401e804904a60aa20acc15915790aa62598fbc84a712cc1568f3d0a3a01f41048e9b0512038c12981910ace19f2129c4b3041203340ed91ed04522fc4262896a819b1b2417e80cd086a15aa104cfb51e76009a03ec51d0b9e185a024c04909660e6428e86c904121ae41e1807d1f92199423e847f05161fbc789819102b22e1a03ecb0b06be064485e8b8680931314442403d83d209841cc86c90aae0ab4154807d007a003c144828510fa38ec8fe8b410c7601242198ceb10d2178c0ed4049801e1b2471d8b41230615842a7804910d210c475c404984520c2c02482531dae17a231dc6ff242610dc5da863a90fb00f403e800f01c614740748aeb050a0ab436489510d7218dc230845907ee1bfc43e8f1319d611f42ee85e3093a15642a781db05e240446b986bb131921f68c1854f178e040443e46ff8d920e248c185610d7e2ed437f46bf83b649bc185400f855a1cac007403d80fa0ab474d80e3020200f41ad867d8cfa1afa50bcbc3142b34746cc403d8a3a1b240c886b9080618dc24c8c15007a336417981871cae492421b8de68dff3dd431dce3d0ab101f615686170c760a240718ae715ca040403e86be8baf25ac70a89288743030c7b442a983d209841cc851d0aae0ab436486ff074225442a586b9051203a414285ff0ed2152c732851d0d920aa42b884910bae176c2ac81db13be08646bc8a15176e186c5b14a15874e42524efc63721b21042154c17f05fa0aa420886ad8c6e1ab411445ff855a1b247a185ff1ab21a2c8d4495183220a240cf43a18d920e844a8498d9c4e35fc30d8e1e92a3126401348959c36381c30d8d7a90fb2a84027916e8dff155c30b86ff0731213e21f8fb48dff0ab428e86c909564304071810101d201fc35fc91b154226144e78a67009e018c07b8ac68c7714742e7c5a31f05155e1cc851d0d921ae410485cf1e2610cc585847d093a15841868309018609342ab45cf87861b2428e86b90b9e460c2b0830d0612030c12682671f8a086492081911ae210dc2188dc90c3641622e7c3c30d92147435c8e9b06be06446eb8c0d0ac200f4660435f8b520d3c1af828b1eae39a441b884287871b2428e86b90c2a185c2e784ab0b4a166c2b0828b061a0c24332865f1c060f0c14e420987321b2410483370742135e6d884d707620e945be44d7970e0e9c6db43a186320e0c21f84991ab108261cc86c90a3a1ae430a8617095643042d185a509ae0a2c7ab8e691cca173413a8f3d03fe03a4223807f01f229344a88209133d0cde1d08336841303dc10444d7909e1bfc7438b8087330e64226c4d7098a2a42223cdd31b8e186c6b6439989da111c1568398888f13b47a54399955e246c55089cf02f203dc0278e8b1e7e2c7a130c2b30d8e0984259908d0d4a398432e86851706190c31d86130372169c6978465075e0e2404f844c84c31b1c159844704c221f435286850d7d0a9e15986851312415c30386c70ade3bec0c48d61061a0e641538fda90fb111c159887d20ae181c3638f0d0d0a262451388db144628b44e981790a5219ac16a8f9290fb0acc35fc6430c77289c46d8a2302f2392444a45fd895237122e2ca271322288c93189d2889b02347358ef4888f137c5c142618d8e0acc130908d0d4a398432e865f0cb63a4472942a7a3a2495c13882ed103a3be415381b10922038c2e28e670706172414e4337970e37441cd8dc284c30acc4c68337151e220443e890302f2013c2fe868520ae181c1cc8b15040639ac92a82f71fc61c7c5c28b67089a111c1308b888bfb0b6c1fd8a9b136a15ec33c863b0bfa44bc8eb86be931b1b1c1598d61060e495405f81890efb05845824337866e1a143be89898e5609cc1b791a88efb1a1415990570c0e0e643be91d104e220740d88851a09231323bece29175a2c121ccc6c7056612dc7ec8398896f474413882ed18f90e665fd8fac866f0acc1fd83371f8a184c82a865f05163abc24b8fcd0446337219bc3fb05660cdc3958e6901d21244071849709323f3425b85a5147a11946d88399109e39947a184fc896f184c70b8e550c6d0fee15991d104e21a1c17582ed204e03ea19bceb71e7a34c41c48336873f198c195436f8b12162c6264337873e03dc6278c6106de0cda1cfc989139635ac49343379d8625fa0f4c3fb0d9207a42598a191d3a0acc79e86a50d0a190c19b8e4918da042c5c44337866e0e7c5c4433789aa18ec25b8a9a83d30fec0f48337146d1bf65128f3d227a264a301c9df11ad0cde1fd81e909d6246c5508a8b209a1df437e8f4b055a273c07b8fc0852f263407b8a1483d30acc7d581e911b626445118a1b209a))))) (q (q (q (ReplayFast.packedGroup 6 0x185c200882f036e06c40dc8287097a392c1b286890632009c04b80870df912f624d84bc90cf0be40db81b10372001c43386b30d6e18d492d830d02ca22540718287115a304c7e48b730c2e197423e87e70646399c048927a915b001c359830d1153154c75c4895836e06c40c4808506de1f9c143849d0cce1a142764867800e3f2c17c81b70362001c37f886700b21f9c24e87330d6a39c2433c1b9105e185c14380e3036e06c4116805d0fce256c8f68cdc905f1b1c41746ff800e13b4363861b0d0a0c1c4a88e6b02ca2014116898923110be60d8800704463b3c43390571f9613b444a8401044608540db81b909360a1c17c84151f1e392c1b2868906321bfa200c465080212f61a584bd18992256003905709da3ef2226d0f50899219e00382230372185c36386850d4a16ee24b8fcc821734f40858c3e8b6f16dc2dc85bb1b8916de69b85b71a85213e6e88db707e2303241cc19106691f7e2e985688fbb34dc1cd8d3a8dff009c56b461b85661b1c18643b19bfe37dc1d88b9c8c070acc2f1d22520a916ce7098ad68b3f3bb47fe830a8ad315a48578b3703b234022b4cd2d1bf633a22aec0390fbd13461c1884f1cd5130e6c78d94888311045a64449806e065c3338b230b0a06f2220cd4d074e35521e1c3ad1c2508f611e824516c90ece6d38c69051e34fa1b1c23d048a090c6ba41e987660f0a003c00703d213441b1908d23a2339c2248335000e07a41b1908d0892474430b8a0f0882130c255901d1962134434a87bb0eea0ccc48082d710d5130e26886950f861e3c3dd87751216185c2ae8901217e2b94311833305ae130a220c1e906c6423430b86150b06491422081e906c6423430b86150b0649140038a0f0892134434a87bb0f861dd43c7855d92160cb4247890114de438453c4363800e13440f4855d06c6167c2b486168b3f0d8c36481e905661a9432e865f0cb6394c2b4c5a516390d8e00384d103d20d8c2aec3f5231e11260a38aba87eb0acc73043638512001c1b18617037207a45198f410c2a185c2cf83f50b4e06ec07587df003e17442f183af0a96286c18243f5855a180a1b1c1e905661b1c74e86a50cba197c32d8e53006e03ac0688f551e82007c7d68e6b24aa48fc28241e9800e12cc22484ea82133ab4757830681bf0d8c2328319004d001e0848ce703d21a3450c814709d6001c2ae91d10ad211042ae81e9028e1a342758a19000e042467391d10ad2233406f85b303fe17141fa8d7c8ad31da40e68d5a888312ac8d143f587ea009c7328e1d0c360c642208e2487eb0fd46178e1d0c363892084c569000e07a434684eb0dfe474404b810906c238e428f840304111bfe2b486c9021200ec1b083671c76401a084c1e90d1a13ac0a38a19000e37fc5e181090dfe025a084c2ad021115a60f4868d1432051c2758007178615748e880970ce215a46ff86ffa3060e9c7108f13001b007c00680ea8ad31a3c3dd8775065a434c3ee8f3d091e44b46474567874e3c4c710455d8512042600381e90d1a286427580db828e375a003c1e9165a1a342758a19021212ac2b480070c2a339c0a386690ce21a3c3de855d04e6468c85f92350c46435406880eb001a159c0c3907303f6027c2348383075e036c49f873e8acf1a3485f86b70d9215c42b583a10a4e46d4185455d83d2051c3468a19000e0ab4338868f0f7a2cb408484ab0d9215a43348391203a15742d186b90a0e328c39f455da03a1a3433884eb217e1adc2058175188e1a3450c81470d1e1f0c37d87bb0eea1ef486b856688171b242b8856b074247f421a886706150e463198b1c8213001c08482f303d22cb434686150ad2102c673895103f63e3c1568e6b1432171432483910d1a3fe450c84eb075e3994027835e821307a4596868d0c2a001c2b4840b19ce04242ae85b384e6435401c85ec8abb07a43468a19000e042459686150ad2102c1c8c1470d2a1eec3ba832d07221aac2478a7c87231a54196866914f61eec3ba87bd091e0e4224ac285197d0e46456873e821307a43468569165a2b9446f90bf0d66188c30a80070816339c50c84eb028e218c37f827321aa31dc06880eb006204240fd82490ab904261568f3d0d2a1ee43bf872d0ce211947c782db05e212546818bed07220ebc2d98e650212251237fc68d1432051c46f8ca310c5102e2c1924501bf18cc20582f51eb2072c115803507fa037c2f68b5081bf339c100809b013e14dc06f8500881718cc0078ce70dfe00e4075801f01a239d441c840b05e2072a37fd19b006a102c64983fd1cea02240bb812919a515a614480068acf19a439f88a9115a232c6f289d0800f07a4596868d0c2a160c2758a190dfe3d543018f41112a0a2c7a480070cca09dc0068039217e2b9435b85670ad246047da45678516197c332856724b641d43da45678ace32f244ac1e9165a1a3430a85830c06263444a86c9060e3abc34684eb14321ed244ac895131a07a45968ce70d1a18542c184eb1432180c4a881c90f6925460458950912b22540f44a1b9a6237d4758846c931b07a459685a51eaa2c742b3889492a3026c0c448958d1a13ac37f8cbc910b11947ce8a3c90fb1cac1398b90892b24fc7c840498d16190c1918399092a18dc1fb80491af20e5444a438194be2c9c1c086488fef027c12791068dff3cf41388c248cfb) (q (ReplayFast.packedGroup 6 0xbc47ac8c4d06c608641318f8f0cfa399490043638ed218da1a1cd111a8e07545c942e38a262c6a130c007093a1adc13042c78096001c0078217022e012c15980d30ed2001c156828504c21acc35b849d058e167c0ed42c789da15841cc826d8bb6076a130c04b0566001c11e8fc9010e1194226423d80960acc00384ed092e3e0a08bc00701a6038c025800f05660ab42f886170c2a42fc2c78193246a166c35986b701d20a1462687e70aae01fc187849d0b96199c19584b309da19bc2e98117132208f417e82f1074243c42b68f8f0a4e28dc59089d2847b264424e84ed0966040462b85b5090a28dc34787b90f861cb437d81c30ac2153c21884ff061611a47bf82db014608f41308acd022203dc49c4261805209841a08bd105261d34404826c847b0b1c5a28ad3173e2e8c5cb8b17047a01440a9842c858f098461a81d5188109860838b0e838728dc27684b3031a28dc4c884b302020bcc0e181751322121434787c30df6044c01483410e9a1d4c065878306e9070e0e18b4517160a3c57841c38386098462a81d9188109861478ce303be34a20e1c1c31a89045e02582b30c2a001c007861701a642fc35b82850b3603a43f386670ba619bc24e84ed0966038c2ab8c4d0656172c1878193246a01fc35986230b6a163c2f882ad0202121401e868f0f861bec1308117031a05d42a982c7058a044a163c2f3009e2e2c5cf86bb1745070e0ec8d88831b0c2c2b682db0a4e3a8a08bc0f903d214e462b82fd05e243c42b6836309f2053408b82c7072611fc1bc8d1b031a029c1b2828f03861c4c38b874f0e1e1d141a1817b23a60b8a1b2cb8d071e2e3a163c395074e041c6664117858e0e4c5c58b0716b211fc1bc8d1b019204b408b42c7820e3312130c4b30d1e1f0c37d87c10eba11141d085610a9e13fc1858f7f05b6098416283b7159a04444b484a91d450b161ca80ca84c31a3c3e0875d009e0ee2069c289009500f601e8a0e8097012c00380d319f60a2c16286c104c214747c18275189a0d2c31b42c581a6098402591d10d9239a47d68007051619947e4855304a73db458241fb8fba2d0a0ccc4d10ae103e663a825306c9012e003804b19f6100406980f9000e0984025803b0d9204240de8287092606647298fa3032e1a2c1638cdc81f3012c00382610a3a03e42d48f8281f3001c0698261009612643648e9d0c2e147482891330b9e45043218f830806009c2a8404b800e3ef416280070ade14f4130851d0922137c06986c9097a0a1c084860f036a012c7c185a122bd012e06982610d9207ec003851d0c1e012c2c1866709ae03e42ee83ed1e12093c12d830687db0cac626903119b903e68ca83ed167e111c07c8147142507ee0fd81ff0116026c04f88648c1f3e0c31b84111cca0e642d9c097146d15be29e800704c2124426f80d30d920a1c162856f220616cc3078389013e02341338cdc8c1f190c1cc85bb1bbe17d60a38a368b673aac81683068adf137c66591330b9e0e1c32183990aa316ec30742c581a60b14130453d800e098428e85510b4a3e0a25ececf1db50b163648561061a0c241268f6084c3001c130828b04ea47447348cfb189a0b1424c83190d820d2c8468ad708ca4812162c261058a423400380870516199439984651cd247442d9444da17e06441d88bc3074e38821b2c6d715e50a9e01d836484c30b140038261054e3ef425e8087239d0dbe1b789de854f001c162882f010e0a9c22684bd836a0d3c428444d905e2fe2043c44d010d10060da8381869e3132163c617037a3c9c01087f70add0a9e00382c51f79034e00382a723a20a2c13a80d3039a0b1c364851d2182184c68642c7851609d48e88e69106e3134163908d0c2a3ef456b91410696119401342c79f8a13b4309860281a7001c15380e9051609d473491d101a61b2428e8e3b21820b1c26f8abf15ba0e041868b3904510e06331865f04c63bb41c090e281a7001c15380e90516034c35b86330c6a0b14163c66523a2423424e8617058e3462162c4ed04c31a340038261141d034e14582750cbe1994734919b01a608ac162923907eb254418240d3851609d40748059189a198c8e8826304ca3bb490780d3070214f417cc5930c2d0a9e00382f9054e06e43098fcb0446496c7558cdc86df39941cc42f9854e06c40dc80070c260dbc02f8c4d06363ef427682f91922088c7a6436f854e06c40dc80070c260dbc20083f51f7a17d48a086ff004e119431a84bc8dff021c3218e250b7739245194401800e13b430d92551d710dbe00381b9054e184c0d8822305f20fd47de9141097a11940138087239d0a9e00382a71cca0dbc0db81b100be313400f831b0fce3f2426f86c9157e3f2c450822324b604248ca825b0cf90dbe153800706de001c0d8805f189a0c6c7de84ed0dfe186c92d81650d6e22521b7c263036206dc02f87e706de39940dc82871e12394c2f285e90d123ab217cc5bb09d90a9e17c81b7036206e4003886708021acc31a925b061a0b1c8f883650fce228418c8109054e126441786170bd22bec12d8ed51ab10a9e17c886708021acc00381b7037218d48f881b1058e1f9c4508109054e20bc30b8cdc854f0be443384010c6a1acc00381b7037247c40d882c70fce2284084836506320dbc27682a71f4d10060038fcb036206e400386ff105e) (ReplayFast.packedGroup 6 0x494c8e18cbc804f11940058631219a000c23286310a4a2ddc8488fbf109a152c0d18a1b007a0c140a184168017185c00180e7004e1b241d6800b0006039c01386c9075a185c35986b50096460c222806d055a0644901406d875a025c5128a291326287423985090a521e22025c4651cca10cc20b806d08d900f61f08464804f000c0738a19004e1494723803d030a206c50686cd1d1210d420484610c2e06440a4828902da285c78c8d5a807b009c00180e71432442c30b803d000e2b5c02591d0807b00f4025c6170006009c88580e71432149472c81911996032c56b86ff00930ab489985ce807b009c00180e71432185c88591d115ae460c21991c50322285a013c00301ce286401381850d9a3a2421a84690c2e06440618bc3102e2852013c00301ce286423286170017001c51b809700220ab46eb40078762001c1d283a71785001e5dc83ab1c41001649c80c51275000e02582b3055a01240018005036a16ca002c005004e000c003804b055a012400e810104ea0acc24c800b0322025c4c98a2501ee30ec57e885903be0434163400b89260074080800b20160d6c2c3807f0cce19bc2fa8a33132200f446e8a251426250407b9278807b19a401e8690800b009c024827500960acc00386170c2a06d42d1859d0926126c24c807d010e001433340278006012402580270512012c156801d02020084005800f05662bac0c88ad7012e264c5178a2501ee30ec57e81df0356316c4a082f11105009e0038fbd00960acc0248617036a001c0c9802109da009c2a78ffb1d71009e024827500960acc30b81b50b0e185400385b12352174c0d281eb055a48d4001800b1322174433784ed0966064c51986b70d663fbc2da858f0be20074080802705fa0bc48c8856d16a213e40698a25093e284a069c6690d1e00f63dd8a1111b624fc910402789da12cc51b8027031a22a42764027896628dc34787bb0f4e28cc67a83d903861604310400380960a24003804b00920acc001849b0932034c013803d1e2206442018e391eb2021c50b403d8006009c069800700921264805835b074200f408b84db142d009e06980070096012400184990936124c13a82b30412009c04391410bb603c40c88d5a81e3012413a8003000e008424c80d3004e450424985db0706023404f900b04ce076a069c0070096012400184990936124c15986170c2a168c03e8087019901f6159807c819b09d400e800b001e20ac002cf590fbd000e0248021003a002c025800f0566001c0018aeb03220014065808702b2147478986c90332009a065cdff2306159c5e140058006012c15980490016003c00e8aeb0322001c01082ad04ea13b4248823d092e1b24002803d019a0e1c1ba85610a9e1afc5e382f1176a3dd406540cd8c6a12cc005801d15d6062c01086710d1e1f043e1871b0df6034c2048f1307ee118422c80cd037e066c2ec84cf2436013c0898ba115be2d8c1548b0d03e2079a069c39906de09b2066c58b0bd23c1c0d240058006012c15980490016003c00e8aeb0322008427686c9055a00141c383750ac2153c8fe8bc70d7e0bc45da888f01970e3c1a140058006012c15980490016003c00e8aeb0322001c11e8491096609d42c591a90cde00140df819b0bb60e645a08637045200f412e868f0f821c6c02781e6800b012413a80030b16008411e81a503b608641248267074202341c183988007001c7de804b0566185c01e8007032601240058615246a01fc85f86b70d6616d42cd858f0be20084156801d020209d40c584b309da12448d485cb0cde174c2e8868f034a1f043ae80cb05fa0bc41d09191049215b45a881e901f2099c27c80a3009e0e4c00280511a36000c1b2828f1339000e5c58b990006090c1478425062e03c44ca40cb8966032c22285610a9e3fec1858eb705920ad402783b9076e0c442de80cd16022d3c08d8b48819b2ccc21280cd1606046c5ba40cd8a82074c11b8acb15fe346c3e740cb83d2033406582c503b20e6c6c640cd83d20e4c23f81d316e22dac3ed8b6c8093012c02480cd0512034a163cc2b05fa316a069c0070096034c00782b3055a038c080865106c503360258289019909864fd89c520722a52066c00701d20b1c003804b001e038c02480d304c20ab401183190696009c74d8465093603343568f82858f001c24c804884c3001c0258049001e0e0208bc1470079034e00782b30702185a024c04b001e0acc156800701a6038c080811706da0d8c08b804b0566001c00780d301c60db40c882ad058e073410b8261050a1ccc074823d096613b431a803d0e061a3c3dd879703b643c40248ab713022eec5594261822e012c1598007001e034c071836d03220ab416381cd042e0984276837523fa1ba42a78bc706f2223c1788de1071f1aec2ac4379839a076a1bac04b000e0a1415985ff07310db60748aea858f001c025800f01a6085c08b82ad01c60404159876906c60b1c142873309da1b241b681db0b3e176c2b0839886db001c025800f055a0acc06980e30202045c3b48363058e0a140c8821701d221e4333866f0e6612cc01e868f0f821d7411e8635189a0dbc22283f706560db402783b686c7064404b8993144a03dc61d8afd03be075462d8eed18950b1e08b804b0566034c3b48007001e085c15680e304c213b4163851d1dda))) (q (q (ReplayFast.packedGroup 6 0xe0e82484af1f790e0626c8d7686f327dc16a890c86eb3b9c3048eca86df26dc82688c886db051c4e189a9137a128c4cd4367839a2eac7fb436189b20d821b2c7eb0ae10d8e14581b118990d8626388fa86bf25ac0318a4c831b43b40c6435d9e4a215c28588aa86b713642638960869b18dc437434b867229321a1c6350e563e3c441922903e620ec63c43379576189455a4335917614344ba43338a4a2d841f08f7922a2456c0a08f5f19c105b6336816d15850c8e33587d280db01b4533431f996a41ac643431d92be290c03188f886332ce45a08570834b035428a81a485f713a473140df8c9e037a174c5750b810b1e1e7840e858b12fc25c84cb13d90aa633986771c690a6e4d2850f13310a5e4ed850f13d10a0e28489f484db27dc28489e884b317dc42b423d8db2241211bc5430a56157a104c62b0c5a251a102c35123b507c619c8f3324b907a63498ca10d21079e4fe89c724c22a5a0e9c075068a49920e1cb13014106fe73f9146835f0f242b841a595c639dc642419b81d203c20ccc56114a10636545869b1541060e0b585091c6505b654483a913d505ae26a8a8682b3071435e872082a3197432d832a829f19941cf414d823a2ad208bc1170c5618b44a1411d8c56299a08dd2110455045e4ab862f1475044e4f9902912d503e689d87d881e31f9c71540df8cd61e6206dcfeb0f960b32069caad0a522a7a066c2cb21e20c12065c98505ae246a05ecee30a3220a4011409799520c12043d18509fd02061be831f07a501fe47982d712b101b619c8a8a809f047401d404b8d6a0c0c0a4403d970e33040838c6a80770ba45a84015988a06c400a402b977a355c46a402798ca368c1478d3a80373a146518f90801f0384072800b850a21ec3334007994e075465740058006001c363800b0fa2000c002800700160acc07384e701ca003c0708faf03ae093440d801b0d0e0bb44208bdb096d006e0018005000e002c15980e709ce003c7d781d7049a2ea40018005000e002c36382b301ce139c072800f03ae3cf42928faf049a0a1c070881b030a05240b588411c7615b42b1801b20ae3d0c19b85bb1ad1006e34b8f45089213d4208400f85663ebc0eb824d103647446228e69004246240a78eb50306099a005c003000e1b1c15980050016061429081d71f5e039400d800f03723aec26281490ada158c20983fb02463eb2007c0e523a2003a00dc003000e0acc00581d71036001407080e5004e47441388c911d76006c43c8612804f000c072800700160acc7d781d7049a14840c2800f1d7605240b5812305dd006e363869703ae14840c281490d72199c11184c509ee15b2007c2b31f5e075c0c28e691f763f9475a90468017000c00280e709cd001e001800501ce13aa002c003000a0acc3638e61211a3a7479e80070b4a012c7e64007800a0acc41786131cc100160018007001614940078a0d000a0d345bb884c800b000c003800f01ce2834043800500760d9c00d801f063a009c45091ce804f001400380030016003c0738f3d00760d9c18d831d197a04f47bc400f85120016001800b0a4a00140078a0d01c2009c5bb8832801f000c00380050016003c013863106b9009e00180e71432001c002815123a220e2005c02b0006001c00580e7000a009c01d8a190b52452c06f809680570a24013c003000e002c002826f23a2009c0c285211d121f2401e40278006001c07391d114320014073910901ca037c51b81470669002e0738360800b001c001800b141a001429286170b4e0d345bb8c44800b002c00180070c2e169c01c80e71cea442442991d1020239a42d18a0d010e32f40a28b391eb6072c0ff8bed004e28dc0028936804f021c2f880268017000c003861701ce286400586150006168c8a5852505ea169c7ac9079001e0d3400a81a303160ab479e87d106021674073858f0256329c34c802b009e0ff4202814118e20534066806d23da175412c8c5700fe38240ef8b5f06be2da4102871480ff077c5dc406d8cba01b483f8e430bdd00ae015820d1e5a02040d7404f97ba2b6c5f3400b8006185c07380071432169c30a800b05fe039414287df1eb9009e01386950bad009e3dd87750666013c2b4825906bd002e0018617000e168c84b40078016009c00180e7143201fc5068cfb109a007c4428007012f036c51b407f8006002c013800f051216bc03ec5870b0a0052013c0030016009c8e882ad0372169407086150b9e01f403f8cff01fe3c0414d407f8d120ab464482fb197901f615680031fc21ae41768ef90097051465e40278006009c005804b19f6213403f86b318f201f203fc00300161f4403ec07d0006039c0138e891416012c79e83ad0be236cc63386fd1b9a0a5c4c7868f197a1eec59c87751812358c1f88a0880fb000c025802701ce3a241e1404b9032002c013804b00fa43040018e890346171203ec6b72199012e00586150b06000c0138e89075e17542e8804b21821ae40d185a500db0384072828519d60c8c04f81fd0349012e07383ad0c2a0ebc2ea84410ba2173435b90bf03720a0c0d18ceb013e023404e843f04ce0bbc92781d90985009e0058003004e061429086c9141a1b3415684350956430423480bd007b052429081850246102a013c00308ca1494005863116ee37d40139257055a038430a80ff1142) (ReplayFast.packedGroup 6 0x1da20acc4db1bf1046e346800f10e6044c073826f00fa491400283cb07923a243c0800f022609bc439807d248a00147ca8387079618cc28d8f5907d9044e007814702262b9c922858323a2046c77287c10f3608f208dc00f0c66044c5739091248a198c08d816d0a32003c319811315ce42449228663023605b428381471dca1f043cd87bb0f4e1dd48e885830ae605646b18a9d136a29a454d415982d605647f38ea882db3d6417a82311e3e0b320acc16b242a187c4d4912f1505046e007811315ce18cc922865b0b0642443318587233600c42f681cb02363cdc17f8f9e8237003c0898ae7248a198c32d85830b0e18cc8cd80310bda0ee40e584ab23a219c40f487c10f361ff40a382748227003c3198873028e00147be8f9506b20d4c1a4884301d617b406a8113059a0b6c178823118e602341f28b5d0a4e1412089c00f000a3df4673863306b20d4c08d919b1cba0802007c113001e1cac03e81590b5e05b40a3811301ce003c395807d0d1a05642d785b10d661adc0ff82851cd2134c0fb4285834609cc14285271d460c7e16d8f7a850b1b341e68c8083ef068c0b58d531e42149c16d8b51027a15b43df856a82b3003c0898159034600143048e5b030a39e410991eb0cba41920acc00f02b212cc08980e10e560394002804f0692208c0d185210d920614744836508c6116c0f3c1f7099d05663468113001e1cac03e83af065a039c0a386710d1e00143dd8775034639e429391eb02b2122c238906482b305ac6a9400fa3a2003c0ac876902db18240024159801e044c073868d028e00140df8e5b065a19c40ac868f0f761cdc30286710d1e1eec39b84ef0a1e11cc4ca89451492458c4ea41598ce21a3c3dd87370eea123c302400fa3a2044c073868d19f601f41d78e7f001e044c07381470b621acc0b681e70cca1a543dd87b90f4e38c40ac8185050a3eb20f3d01d0ce21a3c3e087b90f361cb44318d1f03ce0b4c16e83a483cf079c500416d8d1a1a2c08980e70516039433881470d1e1eec3ba87370c0a304467d8b910cce1254284816d063e2bd48c88bb520fd0c7e75b82ef04ae41fa007d1d10226039c73f81470d1a044c073800519f60d2442686710d1e1eec39b86050eea0cb424584710d16003a15fd02f222909de80e886a84d3311c80e8d928227474408941ff8c2a16ba089c147022609cc73481ff000a339c86a85ed2226073477287c10f36094c13484ab04e909a608982731cd207fc6738253028e3b943e0879b000a43542f69113039a076c134859b163a09d6346823d09d215a2134c1131cd207fc002827319ce43542f69113203a051c6238d9319e23b943e0879b0f761dd4346868b047a1252129d0f105e20b2a11ec68d134228845348a6c83ff044c734827319f61a3407180e9000a21ec44e81938d1631ea089ccfb0d1a051c0018193000a396c2558113071e39bc4d1886b21d62732089c6710d221f043cd811302da07fc3e281e683ff2344705885c83cf29a4501416d8ce21a443dd87371a95044e0b5886d13d100ae2698298803718ac316891e8007006c0b681ff000600ac6c1897d11d61f343bd825304d219940158d8312fa23ac3e6877b0d621cf436e913b08020dbc16e8ed91da20a4c0f381150a4e47cc11e8781090e044a129c8d513d641344f9423d8a2a13fa0ffc16d0036000c13a8665000a38ac4be802b03fe19ac4e38a970db227f20ffd0d10f661f343c781ff057e08f44db81a5138107fe46a89f313f2069626090e082db006c0d288eb227600ac0018275000a0dd487681ff1c7a190c0b68a05139e0b743ec41a5834a000a00dc25300360d3a12cc7c5123d006e13b800304a6001433282751c5619c40748ef10d22006c3dc8e3104b20e3c16a82d3116247ec457425992f219c412c42778006094c13a81cd050a1844686425380060fec0d2c66304ee09d400288230b621acc0cd8285031b3eb407cd25504a5000e00180f9063e23ac015801f034a1e040c6431f87f603e6071800381f20c7c1c09019020203ac00183fd12fa360c475802b0d621b7420081bf0d360dac1a58a96880329cc37389ac8007444c0014381863e03e407580051dce0d3e6238979194639fc435431fa032040407c834f063e0ff44be802b069a43441c0423d847a23221c0c9cf057e1ecc3358ab4863f03e418f834f0cde25e41a6801b04b20e3c16a82d304d60b74457872f116109667428258803725e41c089fb0c02006a1a6c6c906990d3e1a7860900050d3e3b4834f19690ff64c588d513fa27cc49a89dd01ee06ac0318bcc81f31a2c18f8ce703fe0734002901d0c860fec01588eb105a38f40b687b301f21cd450283fd057607b476c892887fb349467b81d516c90fee80e8671028e311c6518eea87ef18dc7c143ed845640bc2b443d392e614244ae43cf8cea331a1e1c83b0831072e3198ce7039620fc1dcd1890492177a0e5cce703960ee451591891f350ee611582290c6600c477943af8c620ebc2d6435b86b635921dbc09d07c90ec61f883e917d50d0e441834506850ebe6f986148757191c86443a994e203dc4d543a58d0249844b243a197762552154c86305523baa1cfc4d911dd0e6e4fb8dfd11a50e6633b826b20810e56530862b15610e4e4fb89db13f6128c4f4438f917a0b4c700434b869629ca1c3c6091ea5)) (q (ReplayFast.packedGroup 6 0x2c7206fc6c9000a037c78781168267273450190391539045e08d80a796763b943dd87970cd2311c053811723a6280c90589e8822f246490588f681bf1b24002800301e6147426e831901bd03ce001827302223b943e186fb0f76474433880f2822308a478f82d081e7311c13980db23da1dd43cb868d037e03cc14c8a87075243242b2811081e729046b18a4a814f23a48ea89da8133051c8e88099014e039c08d89131546305c6fe40998236297436480030236001404c80a70a3a039c26e831901be244c8e989fa81bf00140748e690e56066c01081f511060bc411440a78006046c0538261009b09cc02684671ef5029e08d8ee50f761dd44988e8d14fd026608d8b3a80ff037c775401b8a1e0ce48b68298800747440a3801b00fe029c67d80e701c6040434680032032026433886691dca1eec079862d022e48341b0813311c222fc0d5852901ee390432983ce826740642858ee50f7619a4316920d0f2e06ac3f689030a52216c73d82db07e20ec45a884f917dd045e08b8997148a238c0d580f70f062c6c0998bcc822f1e5c171836111f6230c07b81ab0fda2f3461d8c3907e2388c61b40f39dca1f0c3c780e319f61a34073800301d221e480c82730202045c079868d06b63b943e1878f0f721dfc15a8005071a16d4315850b06ba08dc0c988a7115e1b5407b85290eb212b4258847906e5064e77287c30f1e05ee0d28968822f1a341ad8ee50f861bec49189470412258445880f70f06144c0888d9318f604c45e68be103aa174c5e740998ce2046c34887bb0f861e3c04c811702f623940d28a4682f719a450f8912822f433c52789070425026604c896c814f01fc0538117032603b477287bb022e19c40cc862d02f5066646f8b1b11ed064e33881ab0b2e1c8426986710c5a3904329911a822f257434689550ce20a644a3891f0a120712079c8ab034a2512053c11b14fe01fc08d89771dca1eec3ba811b1d19026645981a512c501fe08d834d0ce20aac08b80990356390432a80f300fe064c05389ab052e40e453840a7856a029a0c9c1171dca1eec03f8671055605ee0d58e410caa2be4053cee50f721cb44d58a71187a3a3a03fc6711dca1eec15581170356390432a865319f61a34001901900fe2c6c2898a4080ff09cc06d8ee50f721cb429c87f111821fcc03f84b311da03dc7478783179a0f3c16f82e1014e05ec297870a80ff01fc26388ec81e7046c08b8099226a3b943dd8671055606ac7208653188e03ca03fc27301b639a403f8ca681e71dd4269848881330aac67d811b032626940d680f3096629ac81c89e3163a343c09180e505b6066404c41ad8f0a24c46c94193855633ec08d8193039a143c14d8b1d09a603cc5238e05207211cc4eb83cf01ca048c2938199190103ce07982dd0359073600d8cfb1dca1eec3ba82ab0326046c6c982d3035a12cc0e691e313dd073629081851cd23e0c36884950cba048c832814900f631420d6c00501e63a2436682db086a118c4fd8af5009e21d20c9cee50f761dd408d89311b260b5c71b41179dca1eec3ba811712ba064c48f81ad128a40e46cb892a838b1a0c4a241ad915641344a241938ce2254c14c41178236255c4a4850f23c6258a077c3390b31006e08d868d073a03bc00d867102361a3467d80e7000609cc4bc8117035a06ac7208573032506b60738ee50f861e3c3dc8e310f761e9c0d6896f116a06944b241ad84e63fa44b888b7034a259a08bc979219e364c4bd82d7122503be00d851d02360fda03fc2fd20e647b42b4401b82361a341ce8ee50f761e5c1a5811b0d1a006c8ef83a117f9006e338834b1dca1eec3cb807f00362a145dd895c803733ec002838d003604ac77287bb023625e4137833b066203b477287bb215203bc15a877509120aa432984771c8206ac0d4880d10161b2c16c40ef8f2e03bc0e2894b15f22762077cbbb04b224aa03fc11b14fe046c1a589770ce233ec002838d00363b943dd87750912195c13a811b04e62ac477287b90e5a27140e0831f0521006e77287bb02361a3400188df19ce09cc0e680db2032006c1cf91df1636255200dc8df1dca1f0c3c787c10f361eec3cb811b062a006c08b82a904de01fc2ba90cb17763b7411b8b191242250c40781ad035205e4897832f0a8e47e4320844b01dd006e46f8ee50f861e3c3dc872d0f821e6c3dd877502361224854848f0ca6195c00d8e410356251c58c891f06ca252a00dc8df02360824316801b0b222c644a5912f03822fa461681790c8217cc3af8546862b0c5453a811711e21e14792431591be3b943dd87750912478c24786530cae0c541ac82a9120e244477287c30f1e08dc3dc872d0f821e6c3dd866906d648343fc87f5118a44bc0e086410b860a441b886bb0eb611bc38e8e7a86d73b943dc872d0f821e6c459836512490d6677287c30f1e1ee439687c10f360d644728a591332293c1b2c1c1225e11d46fe43598c5e0fbc4598e0f12d90d3e29380f708e60f3a1a5c11b05090aae08d8978850b18dc58e426f84de1bcc0e242758d1a0e744bc897710d60e4c169897a84df1e5c7dc90b50b3206ac4ac423d90f631ea034c0ab00d1084e3178d92840313741b241ff990e3ef418d8cb483ef14dc2bf40d781ae0aaa0f4c2e5231105c60b88b04835f0f2c0d741cb8c12084a0b6c3570c12) (ReplayFast.packedGroup 6 0x29fc2848aa2838b0e3c12781c4871f41e4936905c82271fbc08940778fde0f8403b43838a4a359c3fd84fc87030e0402f80850126206c6b3913f06a611b21c0c633037201f42d8835300090de641d8d6686eb09cc06d8cdd05ee00f215bc26b22c60b7439c87311d1d06566af82ad23a2065431d9189012d0abe1728fdf055a4744817863b012d0a461578687000a49a415b829086df37742fe8c6c86db396c781436b90f6488a1b2c3ad09ca473a16fc68505bd0d760dc811a86b30b74340435596f634cc0ee8da8869b2f541478bf286970fa48f283131f410d0e0ba8d6083fb068c0fe433b870e0012198c5cd20250cbe20e83e90f610c7e0f98f8e863331642b443158d8a38ea137c16304dd0bce28d808685c734dc2158d3e85c3017459f889e85bf181c35142d99dae0f4215bc4e11d3d0a4e14983088533183464841e9a3b20c140f482eb053106ce3198587036616c2158c5190b25080628e8200855715ec7cc42a5955e142454542939e360c1a148c27105260a440d88f568537339474981a4853301bc050429384e20a4c14bc2711eae03940708f271ec90a4e67382918522461c6028f6485230a9415192511df108b613c82e50562296a0f4c22d046206540f4413f8542496c1828d5f027e08b2142c97502f222ea13ed2550ef909d61a2913e84df33f4043417199fa05c411b42599e2e070a120ce6510be105a11bc51708f6021a109c66b1d7d07be02e8059045906a68c48d5f054504ce073802e803718040178133000606a400d802b830a1b2458e8223102d006e01780e70d1a1e040998003034e1a543dd879721921dd42c78b3b06da3a04329801b0aaa29bc53c8529079d006e00d802a835304cc017858f226a07ba099c68d005e04cc79a80e70f023cd407386350a4a13a435c81a91eb60c0482e91ed0f6906a60d48f3d197904ce0178525000a1a340f786c9030a039c22e8455112219c434787bb0f2e084c8a68132842707bc017800508ba320429386c908aa2d7449382dd126507be01780e703dd07de2f783c50bcd07be01781a30b1e437477287bb0e6e19c43028d4b1622347c0628a9d12d23ba44f841cd87be10420e2cefb111e3c246b341a98c6a14947ac828920f103ce359830a81bf028441d84c8814f43247eb89c8805f180406f867101e60714802832d02f6037c0798671038a40140538ee50f761e5c864802f034e1e9c31a832d0a4646642428005071a0f9c771842908a607ac1458f590455029e06f80f3038a19c4802832d0c6a080c053817b1dca1eec3cb90c90ce2401401787a71f1618943e1878f07ce19ac58e8a7b0f2247541bc884513d2132c0d48331046e073481a40a781be03cc0e28671200a0cb42bb88c7014e05ec46940a791ee19c413580a71205073623b86cf0eca09020e2c0f301be001409981cd06a205ee39580050c6a07140bd41cd8e56001431a8519038a49d473e835506860b6c5ae852715c603aa0e2c72b04e6001422b845f109648a465b417ba4ea39f2079c0f3038a073477287c30f1e05ec4b941cd838a001407980df1dca1eec891877512ba41344b441c58ce2165c77287bb0b1e4374079866b241a2aac0798ee50f76163c86e82d70da6001406f9123150d03ce45c91491231037e300858f01e6037c77287c30f1e23a452a81a5149503ce300800301be069c3388ee50db61f0c2bb878f01e5037e3008005000607340d88209038a000c0d38b3b0ce239043298577147e037c47341cd869a07144a78003034e25e4623807e838b18040e28677000a18ac00181a70db61a4432a85770f761e5c2cc832d0672073403f81ef036207dc104c4dd070507de3dc872d0cee23d416a89e704e62c7410e82cb05b6155414941ef800a2efc49688f4839b2efc65841c5800a000c0d38285036206dc31586711dca1b6c3dd85770f2e20c42cc80f1067226a20e1c339091906be26e851d0d920bcc0d78fbc837f14748d041ad8a2e26e20ccc5171f0904d66f486a0802f09f400b41178d92367a088c4bb1891037e2888c02816b02d472840a78cd212e443840999036148461181c2809b3dfc82340079cd209cc7c782f10221000e04c86010132000c003402b94a6031452440038006039c77287bb0f2e4744015804d241626744ed9039149501364f489ab07520b741cc402b81ce00aa001c04d000500ae3388a870056298a003c11b01322cec8e880df000e029c0718ee50f761e9c3348e851b2611ec28b837924020f640998f77022e14a448191d513e1045e5ae82b70735001e04c8003000e04d408b418f97ee14da09ace6905fe0bc47c7821910dd045e00182730132001c074872b01c6474406f8ee50f761e5c08d8b3b0f4e1ee471887c30f1e03cc7f4811710f2344c19690c91d0a364c31380db056a1c14002820308f6145c63d819304523e3c4d982d100c228ac16d8115011a028c0bb8b5d1e4207dc27e863f0c7a0c841ec8c571eee063c0f787231d9a1d0477b81530269064e39581eb03ea3ddc62683d906fa054208bca9b13962aa46f1891681e72aac48c81a51539001e13991d10006036c73480df1dca1eec3d38ce701e60bfc17e82f11dda0b347c781eb04321ae4278868d1c5a045c7d8863909d2001c92741179556298c2518a8681bf037c08b80050d923c3a06fc00301be39a41788f8f0432)))) (q (q (q (ReplayFast.packedGroup 6 0x33c0c18d3f00ae021408080ff01f602747638439071234d469c83c1173634ea042c05702ea043469e81831a7e446469b82e3010a028c05a8c25090a126469a9033005205bc6998c9900a6054c06780ad007e2d4414581a701663b3c780900d17e6080c11f812d1e1502ce188802900a6054c056803f1a4e08e405986f10e9a1d5c8aa833d06820dc41b9862b094a129c0808213051a0ae43a340b582de033c0738faf020213a434382a2814705d4090408582ea33f488c40698cc6197c24c855c80af05d488c82711e7900d6044803500ae00d414380bf19f1015e88c80d904e2041201acb43006a022477c810a806b00d404680571a1232b202bc175030500d60608d3b011a34fc01a853f0a7632b469e80bf1686349c02b8d3715920f14198838917ae171a02bc089011602340608d3b1a7e14fc656880517e62d0c05f8d270a7634f402b8d3900d20f9c1f88d3506362b2467c85a707960a9a034c089011602340608d3b0a7e32b44028bf300a22d0c01f80bf1a4e06a40348203041a081c66f8d2304aa350c296808280d30224045808d018234ec29f8cad100a2fcc5a184210352028c91587a480af030469d853f195a02fc6938089011602344028bf31686108418b83eb00ae49f4370874b07b5015e04581e8806b030469d8d3f0352021469b803517e602d465680bf1686349c01280571a7207e412f806880af2d0c05f8d2700ae030469d84210352028c05b844f0eda33e437187a50406081c0cb40b7818234ec04683e707e2437c69a40b582ea04fa02bcd4304de014402280c11a7610840d480a3047602dc3b587610f8e057404a4035810a34dc0228d3f0352030469d80bb0172349c65680ed1a72015c01a8d43047602d201acd39062e02e465680bb1a4e2d0c02280c11a7634fc0d48639043600d469a421b80520cbc1f4876f0eda1f546f781df0ea21d8c11a833f075643f201acd39017232b40a980bb1a4e2d0c0608d3b006a348c11a82410d3900d601a80bb19f2086c58485a719b903b605d8d27018234ec21081a901da4112120c5b50c9903b605c8045018234ec21080a30ede1dac3ab82410176349c5a180c11a76023411d82351a86348c07683e500420c3c38887ab0b6a32aa076c0bb1a4e08d4691823b04da350a042cd3f010a094469c832101da2fcc05d8d27047608d46a18d231e9e09b6037825519f103b669f80c11a76108413686eb0ee203b4137426d9a7e02145a182511a7209b4137cd27017e04fa136c3210476350c7a783e704be1e92128c0c11a76108404482510ede1db43a8876304da349c05f812084db08ec11a825d168633746a181a9018234ec2f883bf1a6a00a41f4831321fa0cfc0ef83aa84a306a40608d3b0146113c1f58bf3017641146934085818234ec69f8421010a2fcc05d80b91a4e03b45a1803f018234ec21080a30ed609063e38251223103b60d480c1208a34ea042c0c11a7634fc21081a9014602340288085187e01040ae87610dea1dac3a4844f07e234d429884a1193e34f2042c0c11a7634fc21080a3011a022c04280ed195a3ca45a18d27007e09043e3825199fa3262120c1a9018234ec051876b089e02dc56483f11a860efc69a41f99686009401f8d2700a2030469d84210352028c04583eb00d2113c10182070ed633e469187c702be07e464c82c91a6503b602880c11a7634fc21080ed1a2e00fc5a141e9840608341038cdf1f1a348a076c1a9018234ec051808d0ed6113c1f88d35193e03b469e41a9818234ec046838d035234f41d183971a6a391469b41a9835202340f48c9f1a6907a60608d3b038b0e9c5a141a9818207ea0cbc2551a45060e19291188183030409fc08902433be488c40ed821a2d0a04acc9919fa30fa007c0ed027e003c090868914f6025410182ad052d04fe09f800e8243048400d800f071e04fe72d8004801f003c04a81210d560e3c0d58edd1c5a208455b400f94f6025410181a304da141c53d818316ee18c40908095040604fc55485fb0f8a32ec6a9852721f2003c92b81b506661fba09fc183024214243eb887714e1048615280ed0a0e3f3431882b3052204fc090800524d20d9c2838fcd0c623cf404a86ab0d5e07b41c78cbb0aee09ac321818318da354415e413f94f6025410181a304d90486543850915550256283882914f6025490380ed07a601d431a8381212e0ab409f86610cc6196c4a6819703524174131804b0706048401b895b0b1904fe2838a7b07a603b431a8075012a0ab44149207038a0e04158813f013e02741ef837906ca09043449142827f141c53d83d301da02541568251050620a431a813f15ee07a408f8868827f481c0be91c31eb609bc09f82f2850718d484b84fb15ee470c1808cff24a509462838829012a29ec128865d0cca120c8e880ed07a629ec44b913e84a313f48ae8536812b141c41482b1012a006c152418195a21ffc6b3409594f603b41e983810562141c3578393135e051c33891df0d1e1eec3dc87371c620e6c141812315ee29ec1e9812303023cfc12885271d2e0b6c167809503e62b42141c28313c5094653d817d030203b41e986350562141c2808e4707be13a47ad91c306020284736825120b90e6e31a8aef1db207ac08a905d1eb62bda158c2b107a50e66159926900090ac615880ec87272a042848aa4871f) (ReplayFast.packedGroup 6 0x3fc4ce419781b23a7c417816f0a5214e41b38f3d02c202b40cb89ab197a039c92a8dd481b305bc4178e9f01b226d20cbc9b5098226fa0c3c307042a0b2a0c1c0011a1607545c2416f905e05bc54286c7000a1a9474f882f159e061c50681830cba065c05a90692032272c53089170f2a25fa0cbce9f1e79061e4178aa9105e3a7c4e581831d3e3cf407b84c118cd060e4178a9a82df20bc54d84850d8e1aa42f8882f08e60014846860d034e05845548ab102ce0e545308339225205520b3c6c70d52001430686a50cbe283418a89e082c333943ba878b0a1212d42948fd10a8a0b6c1a14159a4de2ed4183412d8aee189400d81470ce23904057c1a723a100e673f81590966059c7de81ad01a200e423d90490a2e0d1c1ab8023015e2a340738161000606c41448b090d9204b40c3900f099d02be2598fbd065a02bc0b384b314423ef4002835702de131c549416f828e3b943dd87971f7a00e48248347035a03440118357065a051c00181b121ba467a0b3ce7f09663f0c00240af8ce202ba051c245014500fe0688f6d027a00fa0b1c0e7001d058623d8ea703fd057e00282990521055e055900082ab143c0e141538a2a308a0a5c58b184104660aa8118827f0084199413b8d922dba096c46b0619024604881e6824346641e14117852a0afa086c50f03e1042e3958c06820b138c00240ff8b2a144c09d40ed80223b9206cc3670159032659181a1045d031e1af8904818318a46c94089813a022404d8167178248fa00ec01d050102ee2db90148173075468340b79cd239cc068803e816b03a40cd802103623dc2059c1f305ce0b3a057c147200902b60e080008153478491d81e30819028e91e85bf0e321d6204acb8903b2361a042cb7f1711020e1b3800080cf3fac14f912109fd01768738aaa80af30cc59581071949011e02380571792077c690405783ca078459e40479b362de40f18d04808b1acc8878f6f061100fe07580371cd100d67ca82668003015c6568b4300ba01145f98b43014a00fc02880011a76015c65680350ac2011c0c48f31029605940b18d3f1a6630fc002838d079a0f041e38d411a6e0b8c69a84a906220dc43ab86f1047208fc69392371b09011e02b8cad000234ec2b0804517e62d0c01280a5006a04ac023846d08ca027c20d8433086210dc1f385251a6e34e46a18067062e1b9437087570e963fb41ee8d4118c607f41c082f8808f000469d83c71a6a0f0469b8311079a35041c68057195a2d0c5648d27008e04f464c4047902a34dc0228bf31686029402880011a76015c65682f702fa34cc44781571a8616dc123842c808b015c6568143000234ec02b8cad006a01140c48b3908ba0012022cb43007e000469d8e9b1a6a015c656814b02c2059c0b28c991a7e34cc02984071672349c1f383f9015e08e469c8313084e1bbc39d4001808a02140008057195a00d402381890a3e28aa023c0450002015c65681651d823cba022c00100ae32b4759803500ae32b40008085008a05fc36482270e4a089467c4045808e34dc02b8cad006a02140c48163187e059c69f84a902c2326402981651a66052c7358951083e01140008445168607ec0588b391d820f9c69380830472350c378864b0eae0dda042c00100ae050c6564047800a000402b8cad1d66050c59c8035008e058c79c40478002015c65681431686042c1e28cdd1d9e3432000c0471a6a0254000809d1686042c64f8bf300ae32b4000816102ce34fc69b844503f6025461f84a9010a34e40238d351686042c24c8039013a05f4075800d01aa48fa042c3eb1111000604a800102162d0a000c057195a011c69a8085088a0bdc24c80390002156c2a98faf022e03ac7a485a904462ca2000c08500ae32b41818095187e00d40238d3516860bdc699815b00822fcc0558189025604f47f08c990192000469f84210f6e348c124821903f900060558051006a322c69b841f0f6e348c124800115a2350c69c82471d92400204ac05719fe32b2042c0471a6a2d0c02b8cad22aa350400283cb00bb33fc0854047838a2fcc1f8832d088a015c65680a3008e0bdc02e404780ae32b40428b43007e0fc4055805105ee34cc05482031ed61bac37187710f6214e404a8f1b0296059c0b18ef71a7e30fc085823f008e085469b8d0d078a001204ac057195a0c0c1018f6b0dc234cc0428095047e08647f040959a6602ac028876102b6055c04a40a980ae32b417b8d33010a2d0c01f80ab00a200d4054812b1a2a1b843a580ac8153015c65682f71a6602145a1803f07e202ac028803501521db43b58763015b099c1198249049e1d840af8d231a86055c69f8ec5193213e469c40a98f6214e414e405d9a66016c02e805f21ee32646918411057620f2051cb4317e6349c05487511686349c5f980a301530fc4372876f0f4a02a48bb8203040e337c0cb8d428147349c5a1803f07e200b40288057195a1d5c56481e519f2077c01b80a3015a34dc67f803f187e042c1e280b301060cc46a140b381ea288a056c057195a0c4420f8373067a436c19f867f090a15d40758cff224a04f461f879f1932055404182e8814700fc00f80c7019e034461f810b193205540418d43070a34dc188841f06e60cf486d833f0cfe15f417491250f3d021621184211a86110c69f4057968605d408691191a7a)) (q (ReplayFast.packedGroup 6 0xaaa02ec05d099629f2049c5a51bad023e04780930a6d035e3448a5b05ca3f7c903864501ad03ee28f832881a719a43c8405180a21bd2019c0511ded00a6028876080273d5c2c1802900262054344803301a60df46d040d3838e182416c87ae806718242c180131eae20543448d9121160df43f740298d123d5c1a48013102a160c6d040139eae18240148013006610dc2c180fa806718240148dc30296004c1ea810507a100a630480130bc20dfc66e824b0c91004e01486091cb6160c34485e70f5e004c7ea80d307820eec353876923de36bc019864520a62cfc4c140d38c1237442c185e71cb63f5407f83bd01a503fe3048dc91cb6160c8f785ab1b6e191435983e9167e0b7c53240d38b06182435383d705c2034a014c0ff0052160c08d86090296462c6e181c70072375c16c81058c122e1c1e385a91ba204146e4843d06d9041620f838d0b6a307418b87550ec61b8c30485830d12455c4118059181a0f6c93e806302ad034e8ab88228053182472d837f06fa034c6e88039071a163c6eb83bd1b6e2e1c1f2802901620d2c6e440ff8b06182472d838d0b1e1a246ef85e70f5e0dfc1be80d3170e374421180391bae0ef48f78db70c8a0f940148b3f18363722069c3c101a503ee344918b1bd61792032c42b00c9034e01c8dd681872eac086408998860672041c2b30732020a032c065085e108470840659c1a108c70c4025a0ae324401280650d8e0c3478a8089176a00040ee8aed153603dc4e54089976a00042dc81dd0c862e22032cc9120ae1b1c0ac8cdd0d8e02d42f182231eb6156c032886f222d01963639055016a09942f182231eb6019417b865d016a13842ad86c71fc2003401f818901121412032d0971e61009664890570d8e034c0ac802500ab0bdc66e4025804a1b1c82b8c9102b20c1c1108d0c804b014436390571922056400080c3170e034c78a8c6b008202d41018c0d004a029466e826504c60bdc6d480550486056c0028cd701f604ac0be806511161b8420d80fe81f730347988e6b1bb6192c05d8ddf077a0f04217884f0dd9034e64886c71e2a00f2061c0c304ca1b1c82b8c9102b2415432f8f15007a0bdc8fb8d0d246e061c7b69017130d030e36390571922056466e40b9843a2c22056cf511f0e185202ad0f7106d00b6640802d140a013e40d81850d920014027846308b6212c43a830a805b3204002845d15421b3464081850d9202b41858faf018600b402a82890ee6474439686e7139d00b60c286cd190200b4248815308d102b616d8aa10d9a3204452800501ce01543b9872d24c2273c17682eb0fd501565508a8b09d6412c22e850f14cd00b636481be8017412423d802d0a4e0d5c44380e71efa145c27e817100aa0f841f183212032002c14480ad228a18243598dec815b190c71e8c0f06de031a005c357110e00b428b852709fa01540698f7d07c243b419083d9033e05b455c86431c7a19e42bd861d0f521e842e0800b01722e2202ac0e301d20152016c0e301d200b402ac7ef1086002c145402d86ae221c071817101d221ec0738f7d0b1e01540b686431c7a02b4005802c815b0d5c443817101ce49540058d6880ab0d5c44381710a2e039c7be858f051200b402a832b06f631ba02ac357110e05dc073925507c63d8c02a8536805b0c3c7de84b30a2e221c1c68485160a13f45628db507c20c8487690191b82302c01683410ea21b943b780ad1b9e261420f80ab07e2345466a844e815b28c437b909880170ab4002847b2092227434580e901c6002a02acd61013605c40028305197a12cc1338f7d066e015448d8aaf02f22b047c9407f81360bb481382a080ab12cc1ec86af15762a8455a891b0cf60b54502800509ba2abc0bc8529034a1f8c3c582db0f4e3e22029c6291ddd0146028807f1c5e2202028c7bb0f4e189c3dd807f00a20d7408d8273034e06d4029888d102601fc334889b03462f8c4004053902601fc33480550956218451c913910010146423807f0f76014c393805100aa0d748e881a710260b4c10886291135014e03f835d0e6e211c02980ad100d014e029805505a60b041358834815b014c02a8f8080ff01fc45180a3820a02d203fc8a300fe08b405a800505660e641b384e11132028c07d8161015a207a07dc0ad104d028e056882480ff2234423807f02be20d203fc05300aa09ac16e82c30e7a1f947708880805f006c008828d0ce200bc31682030b1e01fc8e88005055a495c13881a7226606f41c68edd1c8203ec000818b06c223fc48486530af2236429480a3076901fe073801b0406163c8e882ad24ae069c8998b091fbe09c4008800f0c5a19c40768d931c823b743dd82d30ca61dd4162848901f62792017c1ab025600bc00882d70c5a080c2c7807f038a143413882ad2266362c0178edd0aee03ec55341c5a3a200ba0e1c2eb07e906b61758a0683533df430841a1804609fc83b4197866e46741c090ee82df1b24100416792d6006c4b140478ab22ed4023410da3da2ed411540b5856602d207fc04323fd03660e88bb122f90136118804d045102d60b7882f0d8e1aa474f80b5000a0d9c30680ad138902d606c816f0d8e1aa42f886a50cba20bc74f8575032e00145678367211a3cf40d380ad0e1a26fc50680b51356059c239810d133902d6463858f016a3a9c4bc89271a06) (ReplayFast.packedGroup 6 0x4606e800306ba039c0028003023611ec1ab8887050e046c0a38ee50f861e3c0da8289203a3a146c9890d1946240c42d8fb705b605d40664003800a00bc00d80670006332c0cc81470072006c0178067005a000c59480110a4e47d477e80370cde2c243478f8f0f720b6c36f4011805e3ae402d801b005a00bc033800319962ca44bc804d0022051c1f2809d025202448678d92809b00bc00d802d00221a34467872b000a019c08b8003012203a44838b091f1e0b6c42d816705ae23f2017c01b005a0044017805921ba013202cc8cf01ae0aba026c039028e218c008804d0a2229fa026c011122500be016801b002229fc0a380110072332434787bb0eea244c0a380110a22013416b8d930c5200ba026d04d12c500be8268a92803700b400d80050022244c44981471dca1eec3ba8f35000606dc0d880f114fe00448268a94803700b400d8011028e3b943e1878f005e244a019c50d1ac500be00881a5152900b60168009028e004477287bb0eea039c0078a7f20962a52016c02d005e0044559897b02c60302017c02d056a00140a3802f009a03e2017c81b1dca1ee4718801105b63a842938c8108b6118c0d68260805b039c008802f005a068c497402d828e3b943de90dd002219a401781a3001e00b439f402f8072051c00889fb14fe045c02789c5152a0d3c640401b80222a8a00bc1bb0235004600d847b003604cc00d80e7005e18ac00880ed0f761e5c00b8003034e43242ca85731fae004408b8033122a474c4ff403384e23fca017c017025a298a00dc01b002e00bc07687bb0f2e004403091d1034e00cc531402f802e000c00880ed0f761e5c0d390c9150d005e017801b0022001403380170d1a163c8e8800d068a019c0e9913f05122f640864017802e045c00d4017805e18d458e802f00360164035801700e2474200bc02f000a019c00d805900d6339c00b8073004600bc03780050c6a14648e882ad1d9e2b8c0e1854d23b2037a00bc02f000a019c00d805900d6339c31a919b00e2146431a9259036e008c20c80c908be0ab40d680cf15c6005c03f8f5e80e300bc0d380ed0f761e5c008832d020a1662035c2ad002901660028067005e18d402d805903de32540258e4680c303b43dd8797002202bc864402f805e006c07687bb0f2e004405790c9130100be017801b01da1ee4718858f000a474492b804d165206f416d82ed05d600643f58fb3055a1b246408c8311ad013636491d1055a0c1c8998b2905423c045e940338c5603ba016c2d313f500ae380803280131b2478e809915ea00b40b98005030a075c07e881b005600242a787eb04ae0c62004c02d0a6600140a98521030a00b404c8af503ae047c0d786c9112201ac744861102e62ba479a8b3b1036212c0d680a10012095c015804d000601840388ab510f207dc32e906f10920f640368a8b14ce143c1f9848e823f026457a802d02e600140eb881b023e1fac12b8f46823f02640c2802d15ea14cc0b9881b00d6028412b802b03b500b600281530132075c79a8289000600b204cc00504ca098c29081851f0608940a4881b023e02643f584f7190103760338004812311ec3648515000a38ac07484dd201e024429a817f02750246010808b0121025e82684bb20f9019e03384e10169019e0338e5b01ba43740738fc309ba12cc04b8157156a19ac0658161155e05ec286891a82f7430c550816d8f16069448d416182ce0a1419a8fdd12e9055e0338e5b01ba43747e184dd01ce12cc04b814700361a543e1878f02c21abc0ab891282c3051c86e8aa31e4a244a0abc1571b26069448340dd86a205ec04b80671cb6037407cc01b04c103767e184dd01ce03e404b80dd1b7e058461389f682c32abc0bc92631191056e7e3823681bb2e9c06e82ff00ce1fa48248097189a06c479b91ed161d037603387e91f86412406e803110860d8a06ec635012e08141e083cd0bd60d8a064c4570399019e0338fc3079a03241f090490c22039c07181130015032629185490c21019e7e184dd06a2148c03380c902da0f42064cfc309ba11ec291845707f231bc75c40679f86137423d83512092025c07380e901c61a2c033863502f6472406480bc80cf0d44074904901c60dac2918fc309ba05b4073809700ce0f4422f845701ba09f40c440dd89ba0e7423d868b238e412401e8f471e0208dc43a80dc812f05840ad845708be0d4407480e323a20ab404b8b5506d60f343ce4097837a44cc00c81ad22023c0404b416182b6117407380e901c647440d881170179056e0b0863506a2148c0c382c702b60f4427081a8830f058431a852306a2466423d927504f5035e13c80d682db11ec21c8eb9087e31ba0b0d1d106a2448c933847b209200dc13880e70512038c0b8895b02c2332c308839d07a200f4735838a82c33dcc3f7415b86a2148c1e0893c82af006c54a415389c602d208bc2ad055e0b943448c5281c3336c7e791fa818706e403e80e10c6609cc7348005070e3e1c0fa90f3022e030a0a5c17d1ecd03060a382d3018104168e881b9207a47440d89257020a008c0a582711039052e8e881b124ae041401181b9055e3b8c59d4105a3a206e414882ad24ae188c00f80d501a2033c0718a5b167606547f88e39066e0044082887f021b184417d41059d0640dc8d682ed0b92062401e40ff83d6))) (q (q (ReplayFast.packedGroup 6 0x5c056817910f2199c01882cb20e60bc41148079011a05dc07d83e500420724587403183ea12bc1ff819309661ea437c810f01ee0242003c00304e60a2c8e880db00de001402580dd001a001c0f580b3006202dc3c687a91eee0f64039802f02f213342a38445018602a403f40c38c6a146420a40a98aee0ce405440b7800603743bb802f099a123c196806d0c6a146409040318096003467380dd043e00c401185ed01aa2d4417a8519145602341f285050a4e02dc3bb802f099a01b424740b78f1a01cc01784cd1d4902ce0f5804b00de000c00280dd00ba1fac79a8b1d06d2087c05b80b3005d02de3d48f77002e01fc827809081671ddc04ed04b0121025e065806f013a02b4815911f0555023e068921b076e3f1a040c04b009e068a02fc47b160a140c7e4853321bd012e004812300be18d403a910b009607bc040405f8a36048c02f8cd10a06023c05b405f819e0b6c091851b016605a452d80c30006031403783d900be3f547848ebd1096032c1f1843b012e43e432e8661034242042f740cf8186000c062806f0a36048c16686650a0613fc04b83d90a4e431c06540b78902120c07281a0812f146c0598a5b0a0613fc7ea8f091cee10ec01085892166063a040c52500ea052c0918af7016605a40c080a107be334203dc00919220e743448191102a09c400a84e9010101ae1c880478c220e7405686431bbe0ab41448046809f045c035807b009e01ca03dc273000a01ac28a8f830c4644ec04b806f00e606146408123059a149c0a482d11ce60b6c03d81eb0a0619740e580cb015a15ec30f87a30fc21b0a04bc06b00e6365c001406b822e033c002806700d6149c0178091192e005a035c0cf000a019c0958273016e117425580030a2a3e0c31186c90ada05d48c6811501b20b5c0358045012e016206cc66b0256037409b40cf8256037428a8f830c46036404380fd019e031c04b8473097604c47d240d9825614547c1800504e6406407e80b719ce094c86a85ed0c6e3b9c056864301b22ffc57081d917e903f6002800b0c6d021e02c8063010d03ee28b84fc81f30e3422840c38e56030a005c135001503be2848a3481db143c12c40df83aa2bb206ec0ed01ba037a076c07f0a2601ca06fc02f0a2201ca06bccb90d3e333a001c0031569034e001816c8017000c00540cf80060c72066c003032d031e00180c68197000c55c40c980060a12036c00300d90316001811c8183000c0a640bd8006032a057c0031b7d02b60018e3c813b000c877409980060cda049c003114902460018aa0810f000c4cf407f8006299a03ec00314ad01de001890e80e7000c48d4071800622ea037c003157501ae001895e80c3000c4ba405d80062aba02dc003140901660018928809b000c46a4045800625aa01cc003120900ce00188c8805f000c545402d800600b407d8336805b000c8ce401d8f26043a00dc003065a0ce455a81b9070e06cc03e80ac802f000c4e74011930a000e001801b00220014009c2ad0025004600b80e700360abc00d80170022000c08d82ad02e201fc0ad401b80060d7400b80e70006005c08d801b0d1a007441b8c87036a0a1c626868b20d5007600d8003002e046c346801d209200dc34582730479006e0018017000a046c0a3801b228a1acc3049043003a4124144810906ea011200dc01b002e001400191450d66410c008889d0319006e073801780060d74008801b002e00b40d18d5c805b00b400bc003002e004400280391cb6003c13b401b800a004401781a30006005c72d8033003501163048f2b1f1e1fbc7c6837d248500ce0a38ee50f761dd402282d712ba25cc0198968808b243447b80c5120500be0178011001e051c0168d931dca1eec39b862912661864875402d802200b44fb8e3f13d100b616981471dca1ee4718802f0022347c4b991fb12d1005e0178011001e051c00b8045005a382c1548c3112fd011600b802f0022000c1ae81471dca1f043dc879b0e5a01144c0804d06b2249a022c147008a280c3e289cc808b3b943e0879b001e18a402282a8809b29a448e404594d2347a00bc00306ba00bc0088003008a068c67d80050236005c1a98f9f003a01da022c1471dca1eec0d1800f203a034c0a38ee50f821e6c6ae8d0314d225fc16b8916805f004434680ed0f76003c00181470cd2001408d835d055a004c32182af032a00bc0268791008a016428d8c11105213a42fc8dd91ade0bcc0b5814123c63024105896880b31a344aa82d3058901160178003055a005c00886310a4a2ddc022404d802e0d74311901d207e011609f884c805f001400182ad00260abc08d81b5002e0d7400880ed0f761dd4007866919461e4480e805d14fa12242388519017a0344067807f010d006e0a382688023000c08d802d008a2c742d2801b002219c40178147002e12ac80e8eeb20e20a24606812f0bda3272022c003023600140a38fcb09ba00e41448092805f046c0da80050d923e7c1048c46805b0d74001401b80060d74001811b000a051c8a5801b1902149c5ae82db05123eba00dc18508c60a2402240118006006c80e811b0a2a00440a38ee50f7238c43dd87a7163a16842d485a5100624646238d931946001400b81b50bf209cc43e801d21aa3fa408989171b3a0df40a88f2b07c613e453b8f050e3e3e3a00dc4ab0005) (ReplayFast.packedGroup 6 0x16d40e78001001602ec84f8a8f00120f34042800f0a7e36f42df8dd2801f001c8db800f19720bdc842400f8b7e330c17b8094801b000c006824d016a00148d9800104b6025466e83c50022000c0058007001a0e6400280b509c2093430d8175001e12cc54d8fd31551003600180070016006c6d3809b020631740ae80410466027c04586c706120a4c183812b02162dec1278dab085e050c7b68c01193602940158118800f000c00582db0d8e0c2418380bf002a001c00186c7000a02d416d830909c2003428d80170cca00fc27f40178006003436390970c46146c87c812b0732005421c8013159e001405a8f150016138400782db060e0c2405f84b3051600640d39237027a050c1338c57059e307c27f8233049e11c432e832720aa1fbc2f883cb079a007c4d584890ef21e1c0538003002602d425986c70016005a00fc0030732005421c86c700263c540ac82db069a0ecc0328083004e0a3c0558c5f00521b8468a4017a3ba03bc4d8400d80061b1c16d8307061202fc005895104ce000c36382db06120c1c0058005016a39ac1cc80150872004c78a81590406393c006828b0c063b0403483cd002e060a006c0030d8e0b6c183801504463f34279800300160b6c36383070612001405a8e6b002a4704270800d247d005e16d8cf322d21aec00b401d953614a44dd401786de37145ca8c0e802b000c36382db060e001405a84e10612002c00a895124aa470400b85050cca120c14589e1036e03aa00ac51b00061b1c16d8309000a02d4270803f0016005400d8500802b000c36382db061205f40098acf000a0c1c05f80a1003a0dec00a8266803b000c36382db06120c1c05f82670006004c5678005016a005400c865f029e0f2c82a401980061b1c16d830706120a2c11181451f99005e00186c705b60c1c18480bf006a0012009c15f000500462df908516fd002e0518002801302d4001400780362b42001c003055a0024002800b000e11f46ce839d0c22190c0568dde800f000c00480e7022e00bc002400380060024002800b008d000e00280110102001c00480672032002c07181010006030401680170032007402280590192004c07b8bcb24aa2f7a00ec0dd04e619ac16b87430f9a1ca4383813903560454858821080330204039401780120014016800701c60404008808100ce406400b84b300e600240028067018e037400580030032018c58d807d0f16069200cc009000a019c063808701ee0184064801d0349005e004800b000611ec28b80dd00de15dc03380c10cd6127419683470062045400b80c70032021c07b801f06b603240098c291919007e0d582d706450066038803300ee06ac07b84c118720a24633401781ba005c00c8033007201dc07b84c117b9006616b8708802f011402c835b01ee2f72008c009000a019c00580c1005a000c3358010800f002400280670016030401680030cd6001c008c0e700ba004404880dd01a6475402d400780320024033872b04e6085c0748517000e008400f83470b120df4195810107c60a240c78091002e3e5c02e40218046049c0184019803206c4003800901ce0084017c067196900b6004800500ce039c28e84dd005a024c0cd802108f6023c02f402d8012147400280671f0603f4004872b033606c400340138026018200dc09b1d29004e2948044802300cc01c926300990026017800900e6004402e829b012100460178009002602f4024806b00a601fa004c013000a1abc0178093005a020402d82d30022002402e803b00fe012c00a8f95003e000c00d804f23a2069c3c0848f0ef21e1c2cc85f100f5013e02d801701c20242025c0130102016c169801100120174156804b002d00ee00285250c6a3c8c03a804f00760052027c3e104e900ee17a830105fe0a2401d40138026003c017866d005a1f343bd809c8027004c024c4ab00de3cd40488047009e005c02491d0809f004415b804f00b501ae19d806a80a7000c02981550ee619b404980910cf601bc0768577034e19648e88007002e09ac02d405388e60242009c07f005e004c001802d0cda143c03687cd0ef621540484013805e19b4016807f0a1e1f343bd87430f46004c03c8011012e0014029820f0c12069c3b48091065a215203cc02d005e19b403f850f0d621b74049833b0372032c8e88017000e0d6402d401384ba01bc016802f0cda01fc28787430f461ac439e8005011a0044029807900e6020402d91630026005a04bc06f03da016c040807900e5014e008806f0196025c029408d80de00b4319833b0372032c05680ff0455014e02981ed00b501e6017802d02220242025d263012100b60668073005a0174048829b005d00b60378629005a004201dc0f30461001e00381250075001e00382e7063d00c62818e7709fd001e025827323a20a2c003863306762c740658643015a46ac02e91d100e6005c0bc81c1196633bc5a982fd1531001e139828b00060264003803100ba09cc074800501e205bc0fa90728063474489d851700de15dc002804b01ba00c403c81eb03ea3ec425787ad0f460ffc3c787e1096602342a285290121023629c909b015d01e629c91d122760014033827301d211ec037828b00960b2c16d82f1045201e40bb80fb07b237c430e40318a720014033827301d2038c28b847b051601bc8e8804b00e6)) (q (ReplayFast.packedGroup 4 0x2c0028e6905de1b1c1cc815901063cf40b981651536060c00e80f701be015a002c0030732000c0068007000a0004005800915361f2c363800f1dbe2eb417781650c363eb41018025044608841e583cd078a2f94008801d01ee425c6328c190a7e2422008cc69020e2e12007c003000a0024270800d188609cc01b800f0c760b4409185ec801f000c01b827309c2186c66e803f0c1a1a5c16880b919da3f340a280ea800f0044003800f1e7a3172007c003001e000454d8005000e130407b8da509c23f444d34011801e00040058aa8801f000c002800d000e182c04483548003001400180b5001e00342da81cf0002002c25980111e7a005c00a80bb07960f3404280191ec6106c21d801b1b72374c6e580b107d220443a5876b01f1006e02182450b7e31846de8dad1b7602c4408876701ea014200cc003001a16d40e780bb00020dbc2df8c61020e076406b82f71b01005e0008007002a46da007c00f002316d4321400f9e7a00342da81cf0002001c00580110012005c6d58c6d248e003a00bc0010b7216fc00b8c61001f0214083800e802f001c0059247078a36a2008c00d0b6a073c0088009002b000400383c5002a005c6d585b91b51005e00080170b7201546604017802e377a00ac0150b72005e0ee8b88802b05d401e4011801a) (ReplayFast.packedGroup 0 0x182b30026000c0038001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27324 : (runProg 6 (evenMask 217) (s27324,get4 s27324 0) p27324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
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
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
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
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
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
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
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
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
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
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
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
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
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
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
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
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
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
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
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
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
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
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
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
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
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
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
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
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s27324 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4111 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1075 u117 117),(R (R Z5578 u56 56) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1961,(R Z6992 u28 28),Z1961,Z1961⟩,⟨(R u20 Z2681 20),Z7815,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1280 121),Z5777,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7274,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5025 u107 107) u117 117),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u96 Z1651 96),(R Z6766 u68 68),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R u109 Z2345 109) u125 125),Z7518,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3443⟩,⟨⟨(R u96 Z798 96),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1803,(R (R Z6843 u28 28) u68 68),Z1803,Z1803⟩,⟨(R u57 Z2524 57),(R Z7690 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4332,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,(R (R Z5676 u107 107) u117 117),Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z7188,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2744 u61 61),Z7844,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4722 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1388,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1388,Z1388⟩,⟨Z2196,Z7398,Z2196,Z2196⟩,(R Z3118 u122 122)⟩,⟨⟨(R u109 Z632 109),Z5212,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u65 Z1698 65),(R Z6790 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2390 126),Z7566,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3521⟩,⟨⟨(R u65 Z854 65),(R Z5464 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,(R Z6861 u68 68),Z1828,Z1828⟩,⟨Z2593,(R Z7735 u28 28),Z2593,Z2593⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4386 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5714 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),Z7219,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u63 Z2843 63)⟩,⟨⟨(R u71 Z369 71),Z4956,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1472 u61 61),(R Z6309 u28 28),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u12 Z2249 12),(R Z7451 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u74 Z683 74),Z5256,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1736,(R Z6807 u68 68),Z1736,Z1736⟩,⟨Z2472,(R Z7595 u28 28),Z2472,Z2472⟩,Z3602⟩,⟨⟨(R u20 Z926 20),Z5492,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1849,(R Z6878 u68 68),Z1849,Z1849⟩,⟨Z2635,(R Z7751 u28 28),Z2635,Z2635⟩,Z3862⟩⟩,⟨⟨⟨Z247,(R (R Z4543 u56 56) u120 120),Z247,Z247⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5744 u56 56) u120 120),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2071,(R Z7250 u28 28),Z2071,Z2071⟩,(R u121 Z2961 121)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z5003 u107 107),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u63 Z1572 63),(R Z6730 u68 68),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2282,Z7492,Z2282,Z2282⟩,Z3372⟩,⟨⟨(R u71 Z733 71),(R Z5278 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1759,(R Z6826 u68 68),Z1759,Z1759⟩,⟨Z2498,Z7632,Z2498,Z2498⟩,Z3661⟩,⟨⟨(R u20 Z983 20),Z5544,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u109 Z1902 109),Z6915,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2658,Z7774,Z2658,Z2658⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4207,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,(R Z5654 u107 107),Z1082,Z1082⟩,⟨Z1966,(R Z6997 u28 28),Z1966,Z1966⟩,⟨Z2695,Z7822,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z320 71),Z4654,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z5784 u117 117),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R Z2159 u10 10),Z7283,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u12 Z553 12),Z5037,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z6772 u68 68),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u62 Z2360 62),(R Z7526 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3458⟩,⟨⟨(R Z806 u76 76),(R (R Z5428 u56 56) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1816 u107 107),(R (R Z6847 u28 28) u68 68),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2547 121),Z7697,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4344,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1123 u94 94),Z5691,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),Z7198,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 Z2781 62)⟩,⟨⟨(R u7 Z337 7),Z4925,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1392,(R (R Z5844 u56 56) u120 120),Z1392,Z1392⟩,⟨Z2207,Z7409,Z2207,Z2207⟩,(R Z3123 u122 122)⟩,⟨⟨Z646,Z5220,Z646,Z646⟩,⟨(R u65 Z1704 65),(R Z6795 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2407 63),Z7580,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3531⟩,⟨⟨(R u20 Z868 20),(R Z5469 u117 117),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1833,(R Z6865 u68 68),Z1833,Z1833⟩,⟨Z2605,(R Z7739 u28 28),Z2605,Z2605⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4412 u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5721 u107 107) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2041,Z7224,Z2041,Z2041⟩,(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨⟨(R u1 Z398 1),Z4964,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,(R Z6716 u68 68),Z1487,Z1487⟩,⟨Z2253,Z7464,Z2253,Z2253⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R Z702 u94 94),Z5262,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1741,(R Z6812 u68 68),Z1741,Z1741⟩,⟨Z2481,Z7605,Z2481,Z2481⟩,Z3613⟩,⟨⟨(R Z964 u84 84),(R Z5499 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1856,(R Z6883 u68 68),Z1856,Z1856⟩,⟨Z2643,(R Z7757 u28 28),Z2643,Z2643⟩,Z3868⟩⟩,⟨⟨⟨Z270,(R Z4554 u107 107),Z270,Z270⟩,⟨Z1235,(R Z5754 u107 107),Z1235,Z1235⟩,⟨(R Z2079 u120 120),(R Z7254 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z5009 u56 56) u120 120),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R u96 Z1582 96),(R Z6752 u68 68),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7497,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3378⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,(R Z6830 u68 68),Z1763,Z1763⟩,⟨Z2502,(R Z7643 u28 28),Z2502,Z2502⟩,Z3675⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R (R Z5548 u56 56) u120 120),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1925,Z6946,Z1925,Z1925⟩,⟨Z2662,Z7796,Z2662,Z2662⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4218 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1101,(R (R Z5660 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1972,Z7012,Z1972,Z1972⟩,⟨(R (R Z2714 u84 84) u120 120),Z7826,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4683 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1363 u28 28),(R Z5800 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u74 Z2166 74),Z7290,(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R (R u12 (R Z570 u10 10) 12) u28 28),Z5042,(R (R u12 (R Z570 u10 10) 12) u28 28),(R (R u12 (R Z570 u10 10) 12) u28 28)⟩,⟨(R u1 Z1663 1),(R Z6780 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2367 62),Z7537,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3495⟩,⟨⟨(R u1 Z823 1),(R (R Z5451 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,(R Z6852 u68 68),Z1820,Z1820⟩,⟨Z2579,Z7713,Z2579,Z2579⟩,Z3763⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4356 u117 117),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1128 u94 94),(R (R Z5699 u56 56) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2007 71),Z7204,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z341 7),Z4930,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 Z1427 96),(R (R Z5854 u56 56) u120 120),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2214,Z7421,Z2214,Z2214⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z666,Z5230,Z666,Z666⟩,⟨Z1720,(R Z6799 u68 68),Z1720,Z1720⟩,⟨(R Z2423 u45 45),Z7587,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3575⟩,⟨⟨(R u90 Z895 90),(R Z5475 u107 107),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1837,(R Z6869 u68 68),Z1837,Z1837⟩,⟨(R Z2611 u122 122),(R Z7743 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4494,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),Z5733,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2053 u56 56),Z7234,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4974,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z6721 u28 28) u68 68),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u12 Z2257 12),Z7471,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3323⟩,⟨⟨(R u7 Z713 7),Z5266,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1749,(R Z6816 u68 68),Z1749,Z1749⟩,⟨Z2486,Z7614,Z2486,Z2486⟩,Z3635⟩,⟨⟨Z969,(R Z5523 u107 107),Z969,Z969⟩,⟨(R Z1867 u68 68),Z6905,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2647,(R Z7761 u28 28),Z2647,Z2647⟩,Z3876⟩⟩,⟨⟨⟨Z290,(R (R Z4578 u56 56) u120 120),Z290,Z290⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2083,Z7261,Z2083,Z2083⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u12 Z497 12),Z5015,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u96 Z1637 96),(R Z6756 u68 68),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u109 Z2325 109),Z7503,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3385⟩,⟨⟨(R u71 Z749 71),(R Z5294 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1787,(R Z6834 u68 68),Z1787,Z1787⟩,⟨Z2506,(R Z7650 u28 28),Z2506,Z2506⟩,Z3696⟩,⟨⟨Z1046,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1046,Z1046⟩,⟨Z1937,Z6957,Z1937,Z1937⟩,⟨Z2666,Z7801,Z2666,Z2666⟩,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4322,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1106,(R Z5668 u117 117),Z1106,Z1106⟩,⟨Z1976,(R Z7178 u28 28),Z1976,Z1976⟩,⟨Z2723,Z7831,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4699 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1373,(R (R Z5807 u107 107) u117 117),Z1373,Z1373⟩,⟨(R u74 Z2177 74),(R Z7322 u28 28),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3106⟩,⟨⟨(R Z621 u45 45),(R (R (R Z5051 u56 56) u117 117) u120 120),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u65 Z1689 65),(R Z6786 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7557,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3505⟩,⟨⟨(R u65 Z847 65),Z5458,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1824,(R Z6857 u68 68),Z1824,Z1824⟩,⟨Z2586,Z7728,Z2586,Z2586⟩,Z3778⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4362,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u7 Z1137 7),Z5710,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),Z7211,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2825⟩,⟨⟨(R u71 Z362 71),(R (R Z4934 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1459,(R (R Z5866 u56 56) u120 120),Z1459,Z1459⟩,⟨Z2245,(R Z7446 u28 28),Z2245,Z2245⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R Z677 u10 10),(R Z5249 u107 107),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1729,(R Z6803 u68 68),Z1729,Z1729⟩,⟨Z2454,(R Z7591 u28 28),Z2454,Z2454⟩,Z3593⟩,⟨⟨(R u90 Z908 90),Z5488,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1844,(R Z6874 u68 68),Z1844,Z1844⟩,⟨Z2620,(R Z7747 u28 28),Z2620,Z2620⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4518 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),Z5738,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,Z7244,Z2058,Z2058⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u65 Z427 65),Z4992,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1521 u26 26) u32 32),(R Z6726 u68 68),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R u12 Z2261 12),Z7484,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3333⟩,⟨⟨(R u7 Z720 7),Z5272,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1754,(R Z6821 u68 68),Z1754,Z1754⟩,⟨Z2491,Z7627,Z2491,Z2491⟩,Z3649⟩,⟨⟨(R u20 Z976 20),Z5537,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1871,Z6911,Z1871,Z1871⟩,⟨Z2652,(R Z7765 u28 28),Z2652,Z2652⟩,Z3880⟩⟩,⟨⟨⟨Z295,(R Z4598 u107 107),Z295,Z295⟩,⟨(R u121 Z1274 121),(R Z5770 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2097 57),Z7267,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z519,Z5019,Z519,Z519⟩,⟨(R u96 Z1641 96),(R Z6760 u68 68),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u109 Z2336 109),(R Z7512 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3434⟩,⟨⟨(R u12 Z771 12),(R Z5299 u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1791,(R Z6838 u68 68),Z1791,Z1791⟩,⟨(R u57 Z2515 57),Z7665,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3712⟩,⟨⟨Z1070,Z5570,Z1070,Z1070⟩,⟨Z1954,Z6980,Z1954,Z1954⟩,⟨Z2674,Z7809,Z2674,Z2674⟩,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4112 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1076,Z1076⟩,⟨Z1962,(R Z6993 u28 28),Z1962,Z1962⟩,⟨(R u20 Z2682 20),Z7817,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4614 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1316 90),(R Z5779 u117 117),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7275,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z5026 u56 56) u107 107) u120 120),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u96 Z1652 96),(R Z6768 u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7520,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3446⟩,⟨⟨Z799,(R Z5308 u117 117),Z799,Z799⟩,⟨(R Z1813 u107 107),(R (R Z6844 u28 28) u68 68),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2535 121),(R Z7693 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4334 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1115,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1115,Z1115⟩,⟨(R u7 Z1987 7),Z7191,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2772,Z7849,Z2772,Z2772⟩⟩,⟨⟨Z334,(R (R Z4723 u56 56) u120 120),Z334,Z334⟩,⟨Z1389,(R (R Z5840 u56 56) u120 120),Z1389,Z1389⟩,⟨Z2198,Z7400,Z2198,Z2198⟩,(R Z3119 u122 122)⟩,⟨⟨(R u109 Z635 109),Z5215,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u65 Z1700 65),(R Z6791 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2391 126),(R Z7568 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3522⟩,⟨⟨(R u65 Z856 65),Z5466,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,(R Z6862 u68 68),Z1829,Z1829⟩,⟨Z2598,(R Z7736 u28 28),Z2598,Z2598⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4398,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),Z5715,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),Z7220,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨⟨(R u71 Z370 71),Z4959,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1473 u61 61),Z6489,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2250,(R Z7452 u28 28),Z2250,Z2250⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u74 Z689 74),Z5258,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1737,(R (R Z6808 u28 28) u68 68),Z1737,Z1737⟩,⟨(R Z2475 u64 64),(R Z7596 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3603⟩,⟨⟨Z943,(R Z5495 u117 117),Z943,Z943⟩,⟨Z1850,(R Z6879 u68 68),Z1850,Z1850⟩,⟨Z2637,(R Z7752 u28 28),Z2637,Z2637⟩,Z3863⟩⟩,⟨⟨⟨Z267,(R (R Z4544 u56 56) u120 120),Z267,Z267⟩,⟨(R u96 Z1210 96),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2074,(R Z7251 u28 28),Z2074,Z2074⟩,(R u121 Z2962 121)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z5005,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R Z1574 u32 32),(R Z6748 u68 68),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2285,Z7493,Z2285,Z2285⟩,Z3373⟩,⟨⟨(R u71 Z736 71),(R Z5279 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1760,(R Z6827 u68 68),Z1760,Z1760⟩,⟨Z2499,(R Z7633 u28 28),Z2499,Z2499⟩,Z3663⟩,⟨⟨(R u20 Z986 20),Z5545,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u109 Z1908 109),Z6918,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2659,Z7780,Z2659,Z2659⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4209,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1084,Z5656,Z1084,Z1084⟩,⟨Z1968,(R Z6998 u28 28),Z1968,Z1968⟩,⟨Z2700,Z7823,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4662 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5786 u56 56) u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2160 u10 10),Z7284,(R Z2160 u10 10),(R Z2160 u10 10)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u12 Z555 12),(R Z5038 u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z6775 u68 68),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u62 Z2362 62),(R Z7528 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3469⟩,⟨⟨Z811,Z5429,Z811,Z811⟩,⟨(R Z1817 u107 107),(R Z6848 u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2548 121),Z7705,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4346,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1124 u94 94),Z5693,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1995 7),Z7200,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 Z2789 62)⟩,⟨⟨(R u7 Z338 7),Z4926,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1393,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1393,Z1393⟩,⟨Z2210,Z7412,Z2210,Z2210⟩,(R u62 Z3191 62)⟩,⟨⟨Z652,Z5224,Z652,Z652⟩,⟨Z1706,(R (R Z6796 u28 28) u68 68),Z1706,Z1706⟩,⟨(R u63 Z2409 63),Z7581,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3550⟩,⟨⟨(R u20 Z877 20),(R (R Z5470 u56 56) u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1834,(R Z6866 u68 68),Z1834,Z1834⟩,⟨(R Z2607 u122 122),(R Z7740 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4414,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2045,Z7225,Z2045,Z2045⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u1 Z401 1),Z4967,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6717 u68 68),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2254,Z7465,Z2254,Z2254⟩,Z3317⟩,⟨⟨Z705,Z5263,Z705,Z705⟩,⟨Z1743,(R Z6813 u68 68),Z1743,Z1743⟩,⟨Z2482,Z7607,Z2482,Z2482⟩,Z3620⟩,⟨⟨(R Z966 u84 84),(R (R Z5500 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1858,Z6902,Z1858,Z1858⟩,⟨Z2644,(R Z7758 u28 28),Z2644,Z2644⟩,Z3873⟩⟩,⟨⟨⟨Z287,Z4564,Z287,Z287⟩,⟨(R u57 Z1248 57),(R Z5755 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2080 u120 120),(R Z7255 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z5010,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u96 Z1584 96),(R Z6753 u68 68),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2292 u76 76) u107 107),Z7498,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3380⟩,⟨⟨(R u71 Z745 71),(R Z5283 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1764,(R Z6831 u68 68),Z1764,Z1764⟩,⟨Z2503,(R Z7645 u28 28),Z2503,Z2503⟩,Z3689⟩,⟨⟨Z1023,Z5549,Z1023,Z1023⟩,⟨Z1928,Z6953,Z1928,Z1928⟩,⟨Z2663,Z7798,Z2663,Z2663⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4243 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1102,Z5661,Z1102,Z1102⟩,⟨Z1973,Z7018,Z1973,Z1973⟩,⟨(R (R Z2715 u84 84) u120 120),Z7827,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4684 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1364 u28 28),(R (R Z5803 u107 107) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u74 Z2171 74),Z7298,(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R (R u12 (R Z572 u10 10) 12) u28 28),(R (R Z5044 u56 56) u120 120),(R (R u12 (R Z572 u10 10) 12) u28 28),(R (R u12 (R Z572 u10 10) 12) u28 28)⟩,⟨(R u1 Z1666 1),(R Z6782 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2368 62),Z7541,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3500⟩,⟨⟨(R u65 Z840 65),Z5452,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,(R Z6854 u68 68),Z1821,Z1821⟩,⟨Z2581,Z7714,Z2581,Z2581⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4358 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R Z7205 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z342 7),Z4931,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2242,Z7422,Z2242,Z2242⟩,(R u126 Z3201 126)⟩,⟨⟨Z667,(R (R Z5232 u56 56) u120 120),Z667,Z667⟩,⟨Z1723,(R Z6800 u68 68),Z1723,Z1723⟩,⟨(R u109 Z2429 109),(R Z7588 u28 28),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3579⟩,⟨⟨Z897,(R Z5476 u107 107),Z897,Z897⟩,⟨Z1838,(R Z6870 u68 68),Z1838,Z1838⟩,⟨(R Z2612 u122 122),(R Z7744 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4502 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5734 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2054 u56 56),(R Z7238 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4976 u56 56) u120 120),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u62 Z1509 62),(R Z6723 u68 68),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u12 Z2258 12),Z7475,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3326⟩,⟨⟨(R u7 Z714 7),(R Z5268 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1750,(R Z6817 u68 68),Z1750,Z1750⟩,⟨Z2487,Z7615,Z2487,Z2487⟩,Z3642⟩,⟨⟨(R u20 Z971 20),(R (R Z5529 u56 56) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1868 u68 68),Z6906,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2648,(R Z7762 u28 28),Z2648,Z2648⟩,Z3877⟩⟩,⟨⟨⟨Z292,(R (R Z4580 u56 56) u120 120),Z292,Z292⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5759 u107 107),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u57 Z2086 57),Z7262,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u12 Z499 12),Z5016,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u96 Z1638 96),(R Z6757 u68 68),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u109 Z2326 109),Z7508,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3388⟩,⟨⟨(R u71 Z751 71),(R (R Z5295 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,(R Z6835 u68 68),Z1788,Z1788⟩,⟨Z2507,Z7658,Z2507,Z2507⟩,Z3707⟩,⟨⟨Z1051,(R Z5557 u107 107),Z1051,Z1051⟩,⟨Z1949,(R Z6961 u28 28),Z1949,Z1949⟩,⟨Z2668,Z7804,Z2668,Z2668⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4328,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,(R (R Z5669 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1977,Z7179,Z1977,Z1977⟩,⟨Z2735,Z7832,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1375,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1375,Z1375⟩,⟨(R u74 Z2180 74),(R Z7353 u28 28),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3114⟩,⟨⟨(R Z625 u45 45),(R (R Z5054 u56 56) u120 120),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u65 Z1692 65),(R Z6787 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7559,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3512⟩,⟨⟨(R u65 Z849 65),(R Z5460 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,(R Z6858 u68 68),Z1825,Z1825⟩,⟨Z2587,Z7732,Z2587,Z2587⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4378,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),Z5711,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),Z7213,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 Z2836 63)⟩,⟨⟨(R u71 Z363 71),Z4935,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1461,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1461,Z1461⟩,⟨(R u12 Z2246 12),(R Z7448 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u63 Z3231 63)⟩,⟨⟨(R Z678 u10 10),Z5251,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1732,(R Z6804 u68 68),Z1732,Z1732⟩,⟨Z2459,(R Z7592 u28 28),Z2459,Z2459⟩,Z3594⟩,⟨⟨(R u90 Z910 90),Z5489,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1845,(R Z6875 u68 68),Z1845,Z1845⟩,⟨Z2623,(R Z7748 u28 28),Z2623,Z2623⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4528,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5739 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2061,Z7246,Z2061,Z2061⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z4999 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R Z6727 u68 68),Z1553,Z1553⟩,⟨(R u12 Z2262 12),Z7489,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3337⟩,⟨⟨(R u7 Z722 7),(R Z5273 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,(R Z6822 u68 68),Z1755,Z1755⟩,⟨Z2493,Z7628,Z2493,Z2493⟩,Z3651⟩,⟨⟨(R u20 Z977 20),(R (R Z5539 u56 56) u120 120),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1893 u45 45),Z6912,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2655,(R Z7766 u28 28),Z2655,Z2655⟩,Z3881⟩⟩,⟨⟨⟨Z296,(R Z4602 u107 107),Z296,Z296⟩,⟨(R u121 Z1276 121),(R (R Z5771 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7268,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z531,(R Z5022 u107 107),Z531,Z531⟩,⟨(R u96 Z1642 96),(R Z6761 u68 68),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u109 Z2339 109),Z7513,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3437⟩,⟨⟨(R Z782 u32 32),(R (R Z5300 u56 56) u120 120),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1792,(R (R Z6839 u28 28) u68 68),Z1792,Z1792⟩,⟨(R u57 Z2518 57),Z7671,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3713⟩,⟨⟨(R Z1072 u117 117),(R (R Z5574 u56 56) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1956,Z6988,Z1956,Z1956⟩,⟨(R u20 Z2675 20),Z7810,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4114,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1077,(R (R Z5584 u56 56) u120 120),Z1077,Z1077⟩,⟨Z1963,(R Z6995 u28 28),Z1963,Z1963⟩,⟨(R u20 Z2686 20),Z7819,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4616 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R (R Z5780 u56 56) u120 120),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2136,Z7278,Z2136,Z2136⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z545 u107 107),(R Z5027 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z6769 u28 28) u68 68),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7521,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3452⟩,⟨⟨(R u96 Z800 96),(R (R Z5310 u56 56) u120 120),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1814,(R (R Z6845 u28 28) u68 68),Z1814,Z1814⟩,⟨(R u121 Z2541 121),(R Z7695 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4335 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1118,(R Z5678 u107 107),Z1118,Z1118⟩,⟨(R u7 Z1990 7),(R Z7192 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2777 62),Z7851,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4724 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1390,Z5841,Z1390,Z1390⟩,⟨Z2200,(R Z7401 u28 28),Z2200,Z2200⟩,(R Z3120 u122 122)⟩,⟨⟨(R u109 Z641 109),Z5216,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u65 Z1701 65),(R Z6793 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2394 126),Z7577,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3524⟩,⟨⟨Z859,Z5467,Z859,Z859⟩,⟨Z1830,(R Z6863 u68 68),Z1830,Z1830⟩,⟨Z2599,(R Z7737 u28 28),Z2599,Z2599⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4409 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5718 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,Z7222,Z2030,Z2030⟩,(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨⟨(R Z386 u68 68),Z4960,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1484,(R Z6557 u28 28),Z1484,Z1484⟩,⟨(R u12 Z2251 12),Z7461,(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u74 Z691 74),(R Z5259 u107 107),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1739,(R Z6810 u68 68),Z1739,Z1739⟩,⟨(R Z2477 u64 64),Z7597,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3610⟩,⟨⟨Z958,(R (R Z5496 u56 56) u120 120),Z958,Z958⟩,⟨Z1852,(R Z6880 u68 68),Z1852,Z1852⟩,⟨Z2640,(R Z7753 u28 28),Z2640,Z2640⟩,Z3864⟩⟩,⟨⟨⟨Z268,Z4546,Z268,Z268⟩,⟨(R u96 Z1222 96),(R Z5748 u117 117),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2077 u120 120),(R Z7252 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z5006,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u96 Z1580 96),(R Z6750 u68 68),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2289 u107 107),Z7494,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3375⟩,⟨⟨(R u71 Z739 71),(R Z5280 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1761,(R Z6828 u68 68),Z1761,Z1761⟩,⟨Z2500,Z7639,Z2500,Z2500⟩,Z3665⟩,⟨⟨(R u20 Z989 20),Z5546,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1920 u117 117),(R Z6936 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2660,Z7785,Z2660,Z2660⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4211,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,Z5657,Z1088,Z1088⟩,⟨Z1969,(R Z6999 u28 28),Z1969,Z1969⟩,⟨Z2706,Z7824,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4663 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,(R Z5796 u107 107),Z1341,Z1341⟩,⟨(R Z2161 u10 10),Z7287,(R Z2161 u10 10),(R Z2161 u10 10)⟩,Z3071⟩,⟨⟨(R u12 Z564 12),(R (R Z5039 u56 56) u120 120),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z6777 u68 68),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u62 Z2364 62),(R Z7529 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3470⟩,⟨⟨(R u1 Z814 1),Z5444,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R Z6849 u68 68),Z1818,Z1818⟩,⟨(R Z2556 u117 117),Z7707,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4350,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1126 u94 94),(R (R Z5695 u56 56) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1996 7),Z7202,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 Z2790 62)⟩,⟨⟨(R u7 Z339 7),Z4927,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z5848 u117 117),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2212,(R Z7413 u28 28),Z2212,Z2212⟩,(R u62 Z3192 62)⟩,⟨⟨Z654,Z5225,Z654,Z654⟩,⟨Z1712,(R Z6797 u68 68),Z1712,Z1712⟩,⟨(R u63 Z2411 63),Z7584,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3572⟩,⟨⟨(R u20 Z880 20),Z5471,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1835,(R Z6867 u68 68),Z1835,Z1835⟩,⟨(R Z2608 u122 122),(R Z7741 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3808⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z4478 u107 107),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u71 Z1163 71),(R Z5723 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2048,Z7227,Z2048,Z2048⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u1 Z402 1),Z4969,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6719 u68 68),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u12 Z2255 12),Z7469,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3319⟩,⟨⟨(R u7 Z707 7),(R Z5264 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,(R Z6814 u68 68),Z1744,Z1744⟩,⟨Z2484,Z7608,Z2484,Z2484⟩,Z3632⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5503 u56 56) u117 117) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1861,Z6903,Z1861,Z1861⟩,⟨Z2645,(R Z7759 u28 28),Z2645,Z2645⟩,Z3874⟩⟩,⟨⟨⟨Z288,Z4568,Z288,Z288⟩,⟨(R u57 Z1250 57),(R Z5756 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2081 u120 120),(R Z7256 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z493,(R Z5012 u107 107),Z493,Z493⟩,⟨(R u96 Z1585 96),(R (R Z6754 u28 28) u68 68),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7499,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3382⟩,⟨⟨(R u71 Z746 71),Z5292,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,(R Z6832 u68 68),Z1765,Z1765⟩,⟨Z2504,(R Z7647 u28 28),Z2504,Z2504⟩,Z3690⟩,⟨⟨Z1032,(R Z5552 u107 107),Z1032,Z1032⟩,⟨Z1931,Z6955,Z1931,Z1931⟩,⟨Z2664,Z7799,Z2664,Z2664⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4244 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1103,(R Z5663 u107 107),Z1103,Z1103⟩,⟨Z1974,Z7032,Z1974,Z1974⟩,⟨(R (R Z2717 u84 84) u120 120),Z7828,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4696 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1369,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1369,Z1369⟩,⟨Z2173,Z7308,Z2173,Z2173⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z599,(R Z5047 u117 117),Z599,Z599⟩,⟨(R u1 Z1668 1),(R (R Z6783 u28 28) u68 68),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7547,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3501⟩,⟨⟨(R u65 Z843 65),(R Z5455 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,(R Z6855 u68 68),Z1822,Z1822⟩,⟨Z2582,Z7723,Z2582,Z2582⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4359 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R Z5703 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),Z7207,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z343 7),Z4932,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1447,(R (R Z5860 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2243,Z7440,Z2243,Z2243⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z674 u10 10),Z5233,(R Z674 u10 10),(R Z674 u10 10)⟩,⟨Z1724,(R Z6801 u68 68),Z1724,Z1724⟩,⟨(R u109 Z2431 109),(R Z7589 u28 28),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3589⟩,⟨⟨(R u90 Z899 90),(R (R (R Z5478 u56 56) u107 107) u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1842,(R Z6871 u68 68),Z1842,Z1842⟩,⟨Z2613,(R Z7745 u28 28),Z2613,Z2613⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4514,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5735 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2055 u56 56),Z7240,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4977,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u62 Z1510 62),(R Z6724 u68 68),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2259,Z7479,Z2259,Z2259⟩,Z3327⟩,⟨⟨(R u7 Z716 7),Z5270,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1751,(R Z6818 u68 68),Z1751,Z1751⟩,⟨Z2488,Z7623,Z2488,Z2488⟩,Z3644⟩,⟨⟨(R u20 Z973 20),(R Z5533 u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1869 u68 68),(R Z6907 u28 28),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2649,(R Z7763 u28 28),Z2649,Z2649⟩,Z3878⟩⟩,⟨⟨⟨Z293,Z4582,Z293,Z293⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5768,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2091 57),Z7265,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u12 Z500 12),(R Z5017 u117 117),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u96 Z1639 96),(R Z6758 u68 68),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u109 Z2332 109),Z7510,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3390⟩,⟨⟨Z758,Z5296,Z758,Z758⟩,⟨Z1789,(R Z6836 u68 68),Z1789,Z1789⟩,⟨(R u57 Z2509 57),Z7659,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩,⟨⟨Z1054,Z5566,Z1054,Z1054⟩,⟨Z1951,Z6970,Z1951,Z1951⟩,⟨Z2669,Z7806,Z2669,Z2669⟩,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4330,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1109,Z5670,Z1109,Z1109⟩,⟨(R u7 Z1981 7),Z7184,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2740 u61 61),Z7838,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1378,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z1378,Z1378⟩,⟨(R Z2183 u122 122),(R Z7360 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3116⟩,⟨⟨Z628,Z5208,Z628,Z628⟩,⟨(R u65 Z1694 65),(R Z6788 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2386 126),Z7562,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3517⟩,⟨⟨(R u65 Z851 65),(R (R Z5461 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1826,(R Z6859 u68 68),Z1826,Z1826⟩,⟨Z2589,(R Z7733 u28 28),Z2589,Z2589⟩,Z3782⟩⟩,⟨⟨⟨Z88,Z4380,Z88,Z88⟩,⟨(R u7 Z1141 7),Z5712,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z7216,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u63 Z2839 63)⟩,⟨⟨(R u71 Z364 71),Z4952,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1469 u61 61),(R Z6001 u68 68),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2247,(R Z7449 u28 28),Z2247,Z2247⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u74 Z679 74),(R Z5254 u117 117),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1734,(R Z6805 u68 68),Z1734,Z1734⟩,⟨Z2461,(R Z7593 u28 28),Z2461,Z2461⟩,Z3596⟩,⟨⟨(R Z913 u84 84),(R Z5490 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1846,(R Z6876 u68 68),Z1846,Z1846⟩,⟨Z2626,(R Z7749 u28 28),Z2626,Z2626⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4540 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R (R Z5740 u56 56) u120 120),Z1182,Z1182⟩,⟨Z2067,(R Z7248 u28 28),Z2067,Z2067⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z430 65),Z5000,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 Z1566 63),(R Z6728 u68 68),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2279,Z7490,Z2279,Z2279⟩,Z3339⟩,⟨⟨(R u7 Z723 7),(R (R Z5274 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,(R Z6824 u68 68),Z1757,Z1757⟩,⟨Z2495,Z7630,Z2495,Z2495⟩,Z3656⟩,⟨⟨(R u20 Z980 20),Z5540,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1894,Z6913,Z1894,Z1894⟩,⟨Z2656,(R Z7767 u28 28),Z2656,Z2656⟩,Z3882⟩⟩,⟨⟨⟨Z297,(R (R (R Z4609 u56 56) u107 107) u120 120),Z297,Z297⟩,⟨(R u121 Z1277 121),Z5772,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),Z7269,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R Z540 u76 76),(R Z5023 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u96 Z1649 96),(R Z6762 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R u109 Z2342 109) u125 125),Z7515,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3439⟩,⟨⟨(R u96 Z787 96),Z5301,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1794,(R (R Z6840 u28 28) u68 68),Z1794,Z1794⟩,⟨(R u57 Z2521 57),Z7683,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3715⟩,⟨⟨(R Z1073 u117 117),Z5575,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1957,Z6990,Z1957,Z1957⟩,⟨(R u20 Z2676 20),Z7812,(R u20 Z2676 20),(R u20 Z2676 20)⟩,(R Z4106 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4195,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1079,Z5653,Z1079,Z1079⟩,⟨Z1965,(R Z6996 u28 28),Z1965,Z1965⟩,⟨Z2694,Z7821,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z319 71),Z4652,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2157,Z7279,Z2157,Z2157⟩,(R u121 Z3048 121)⟩,⟨⟨(R u12 Z551 12),Z5036,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z6771 u68 68),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2348,(R Z7524 u28 28),Z2348,Z2348⟩,Z3456⟩,⟨⟨(R u96 Z804 96),Z5426,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1815 u107 107),(R (R Z6846 u28 28) u68 68),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2542 121),(R Z7696 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4343,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1121,(R (R Z5690 u56 56) u120 120),Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z7193,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2780 62),Z7852,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4922,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1391,(R Z5843 u117 117),Z1391,Z1391⟩,⟨Z2206,Z7407,Z2206,Z2206⟩,(R Z3121 u122 122)⟩,⟨⟨(R u109 Z644 109),(R (R Z5219 u56 56) u120 120),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1703 65),(R Z6794 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2401,(R Z7578 u28 28),Z2401,Z2401⟩,Z3528⟩,⟨⟨Z864,Z5468,Z864,Z864⟩,⟨Z1831,(R Z6864 u68 68),Z1831,Z1831⟩,⟨Z2602,(R Z7738 u28 28),Z2602,Z2602⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4411 u56 56) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5719 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2035,Z7223,Z2035,Z2035⟩,(R (R Z2874 u117 117) u120 120)⟩,⟨⟨Z387,(R (R Z4963 u56 56) u120 120),Z387,Z387⟩,⟨Z1485,(R Z6714 u68 68),Z1485,Z1485⟩,⟨(R u12 Z2252 12),Z7463,(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u74 Z696 74),Z5261,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1740,(R Z6811 u68 68),Z1740,Z1740⟩,⟨(R Z2480 u64 64),Z7603,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3611⟩,⟨⟨Z961,Z5497,Z961,Z961⟩,⟨Z1855,(R Z6881 u68 68),Z1855,Z1855⟩,⟨Z2642,(R Z7754 u28 28),Z2642,Z2642⟩,Z3866⟩⟩,⟨⟨⟨Z269,Z4548,Z269,Z269⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5750 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2078,(R Z7253 u28 28),Z2078,Z2078⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z5008 u117 117),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R u96 Z1581 96),(R Z6751 u68 68),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2290 u76 76) u107 107),Z7496,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3376⟩,⟨⟨(R u71 Z740 71),(R (R Z5281 u107 107) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1762,(R (R Z6829 u28 28) u68 68),Z1762,Z1762⟩,⟨Z2501,Z7641,Z2501,Z2501⟩,Z3670⟩,⟨⟨(R (R u20 Z995 20) u28 28),(R Z5547 u117 117),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1924,Z6942,Z1924,Z1924⟩,⟨Z2661,Z7792,Z2661,Z2661⟩,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4215,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1098,(R Z5659 u117 117),Z1098,Z1098⟩,⟨Z1971,(R Z7000 u28 28),Z1971,Z1971⟩,⟨(R Z2713 u120 120),Z7825,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4682 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1358,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1358,Z1358⟩,⟨(R Z2162 u10 10),Z7288,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R Z3092 u64 64)⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u28 28),Z5040,(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R u12 (R Z569 u10 10) 12) u28 28)⟩,⟨Z1659,(R Z6779 u68 68),Z1659,Z1659⟩,⟨(R u62 Z2365 62),(R Z7530 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3472⟩,⟨⟨(R u1 Z817 1),(R Z5445 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,(R Z6851 u68 68),Z1819,Z1819⟩,⟨Z2560,Z7708,Z2560,Z2560⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4354 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1127 u94 94),Z5696,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1997 7),Z7203,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 Z2792 62)⟩,⟨⟨(R u7 Z340 7),(R Z4928 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1424 90),(R (R Z5850 u56 56) u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2213,Z7419,Z2213,Z2213⟩,(R u62 Z3193 62)⟩,⟨⟨Z660,Z5229,Z660,Z660⟩,⟨Z1718,(R Z6798 u68 68),Z1718,Z1718⟩,⟨(R u63 Z2418 63),Z7586,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3574⟩,⟨⟨(R Z889 u26 26),(R Z5474 u107 107),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1836,(R Z6868 u68 68),Z1836,Z1836⟩,⟨(R Z2610 u122 122),(R Z7742 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3823⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4486,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u71 Z1165 71),Z5732,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2052,(R Z7228 u28 28),Z2052,Z2052⟩,(R u57 Z2939 57)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4973,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6720 u68 68),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2256,Z7470,Z2256,Z2256⟩,Z3321⟩,⟨⟨(R u7 Z710 7),(R (R Z5265 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,(R Z6815 u68 68),Z1746,Z1746⟩,⟨Z2485,Z7613,Z2485,Z2485⟩,Z3633⟩,⟨⟨(R Z968 u84 84),(R (R Z5506 u56 56) u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1866 u68 68),Z6904,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2646,(R Z7760 u28 28),Z2646,Z2646⟩,Z3875⟩⟩,⟨⟨⟨Z289,Z4570,Z289,Z289⟩,⟨(R u57 Z1251 57),(R (R Z5757 u107 107) u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2082 u120 120),Z7258,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3018⟩,⟨⟨(R u12 Z496 12),Z5014,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1605 u127 127),(R Z6755 u68 68),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2294 u76 76),Z7500,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3384⟩,⟨⟨(R u71 Z748 71),Z5293,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1773,(R Z6833 u68 68),Z1773,Z1773⟩,⟨Z2505,(R Z7648 u28 28),Z2505,Z2505⟩,Z3691⟩,⟨⟨Z1044,(R Z5553 u107 107),Z1044,Z1044⟩,⟨Z1936,Z6956,Z1936,Z1936⟩,⟨Z2665,Z7800,Z2665,Z2665⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4248,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,Z5665,Z1105,Z1105⟩,⟨Z1975,Z7173,Z1975,Z1975⟩,⟨(R (R Z2718 u84 84) u120 120),Z7830,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4698 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1372,(R Z5805 u107 107),Z1372,Z1372⟩,⟨(R u74 Z2175 74),Z7309,(R u74 Z2175 74),(R u74 Z2175 74)⟩,Z3105⟩,⟨⟨Z620,(R (R Z5048 u56 56) u120 120),Z620,Z620⟩,⟨(R u1 Z1672 1),(R Z6785 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7548,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3503⟩,⟨⟨(R u65 Z845 65),Z5457,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,(R Z6856 u68 68),Z1823,Z1823⟩,⟨Z2585,Z7727,Z2585,Z2585⟩,Z3776⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4360 u56 56) u120 120),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u7 Z1135 7),(R (R Z5705 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),Z7210,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z2821 u117 117) u120 120)⟩,⟨⟨(R u7 Z344 7),(R Z4933 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1449,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1449,Z1449⟩,⟨Z2244,(R Z7445 u28 28),Z2244,Z2244⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z675 u10 10),Z5248,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1726,(R Z6802 u68 68),Z1726,Z1726⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7590 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3591⟩,⟨⟨(R u90 Z907 90),(R Z5479 u107 107),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1843,(R Z6872 u68 68),Z1843,Z1843⟩,⟨Z2619,(R Z7746 u28 28),Z2619,Z2619⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4516,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),Z5736,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2057,Z7241,Z2057,Z2057⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z424 65),Z4991,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1520 62),(R Z6725 u68 68),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u12 Z2260 12),Z7480,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3328⟩,⟨⟨(R u7 Z719 7),Z5271,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1752,(R (R Z6819 u28 28) u68 68),Z1752,Z1752⟩,⟨Z2489,Z7625,Z2489,Z2489⟩,Z3645⟩,⟨⟨(R u20 Z974 20),Z5536,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1870 u68 68),Z6909,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2651,(R Z7764 u28 28),Z2651,Z2651⟩,Z3879⟩⟩,⟨⟨⟨Z294,(R Z4594 u107 107),Z294,Z294⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5769,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2093 57),Z7266,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u12 Z503 12),(R (R Z5018 u56 56) u120 120),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u96 Z1640 96),(R Z6759 u68 68),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u109 Z2334 109),Z7511,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3425⟩,⟨⟨(R u12 Z759 12),Z5298,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1790,(R Z6837 u68 68),Z1790,Z1790⟩,⟨(R u57 Z2512 57),Z7663,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3710⟩,⟨⟨Z1060,(R (R Z5569 u56 56) u120 120),Z1060,Z1060⟩,⟨Z1953,Z6978,Z1953,Z1953⟩,⟨(R u20 Z2670 20),Z7808,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4331,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1112,(R Z5673 u107 107),Z1112,Z1112⟩,⟨(R u7 Z1984 7),Z7185,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2741 u61 61),Z7840,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4716 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1384,(R (R Z5812 u107 107) u117 117),Z1384,Z1384⟩,⟨Z2194,Z7367,Z2194,Z2194⟩,Z3117⟩,⟨⟨(R u109 Z629 109),Z5211,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u65 Z1695 65),(R Z6789 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2388 126),Z7564,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3519⟩,⟨⟨(R u65 Z853 65),Z5462,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,(R Z6860 u68 68),Z1827,Z1827⟩,⟨Z2590,(R Z7734 u28 28),Z2590,Z2590⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4382,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5713 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R Z7217 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u63 Z2840 63)⟩,⟨⟨(R u71 Z368 71),Z4955,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1470 u61 61),(R Z6193 u28 28),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2248,(R Z7450 u28 28),Z2248,Z2248⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z680,(R (R Z5255 u56 56) u120 120),Z680,Z680⟩,⟨Z1735,(R Z6806 u68 68),Z1735,Z1735⟩,⟨Z2463,(R Z7594 u28 28),Z2463,Z2463⟩,Z3598⟩,⟨⟨Z917,(R (R Z5491 u56 56) u120 120),Z917,Z917⟩,⟨Z1847,(R Z6877 u68 68),Z1847,Z1847⟩,⟨Z2632,(R Z7750 u28 28),Z2632,Z2632⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4542 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z1183 20),Z5741,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2069,(R Z7249 u28 28),Z2069,Z2069⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z431 65),Z5002,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1571 63),(R Z6729 u68 68),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2280,(R Z7491 u28 28),Z2280,Z2280⟩,Z3341⟩,⟨⟨(R u7 Z725 7),Z5275,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,(R Z6825 u68 68),Z1758,Z1758⟩,⟨Z2497,Z7631,Z2497,Z2497⟩,Z3658⟩,⟨⟨(R u20 Z982 20),(R Z5542 u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u109 Z1899 109),Z6914,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2657,(R Z7768 u28 28),Z2657,Z2657⟩,Z3883⟩⟩,⟨⟨⟨Z298,(R (R (R Z4610 u56 56) u107 107) u120 120),Z298,Z298⟩,⟨(R u121 Z1279 121),(R (R Z5776 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),Z7273,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3032 57)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5024 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u96 Z1650 96),(R Z6765 u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R u109 Z2344 109) u125 125),Z7516,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3441⟩,⟨⟨(R u96 Z794 96),(R (R Z5304 u56 56) u120 120),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1797,(R (R Z6841 u28 28) u68 68),Z1797,Z1797⟩,⟨(R u57 Z2522 57),Z7685,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3716⟩,⟨⟨(R Z1074 u117 117),(R Z5577 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1960,Z6991,Z1960,Z1960⟩,⟨Z2680,Z7813,Z2680,Z2680⟩,(R (R Z4110 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27324 ok27324)
