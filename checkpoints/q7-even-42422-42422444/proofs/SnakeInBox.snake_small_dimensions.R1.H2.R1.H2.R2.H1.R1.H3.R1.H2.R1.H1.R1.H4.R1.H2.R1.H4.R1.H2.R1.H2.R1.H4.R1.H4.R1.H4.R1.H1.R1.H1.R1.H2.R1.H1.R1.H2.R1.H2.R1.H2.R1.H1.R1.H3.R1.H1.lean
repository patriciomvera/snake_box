import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s37936 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 1117009263874179096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301325) (lf 954875276826345544) (lf 121510062301325) (lf 121510062301325)) (node (lf 9076870067985174806694) (lf 828747003226963980) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7526974222789667537028) (lf 918820090991050763) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 8412634117704157593628) (lf 16040468655) (lf 16040468655)) (node (lf 121510330785941) (lf 1035951066443415638) (lf 121510330785941) (lf 121510330785941)) (node (lf 1859795) (lf 7674521155976508391444) (lf 1859795) (lf 1859795))) (node (node (lf 954848892909928580) (lf 123151745286155) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576115739) (lf 8412670155297269645356) (lf 34638576115739) (lf 34638576115739)) (node (lf 1810525) (lf 96766955749396) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 7969930273233320935450) (lf 3482023) (lf 3482023))) (node (node (lf 990879889489084556) (lf 819740897712504856) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377247941) (lf 1008908577555349562) (lf 125908377247941) (lf 125908377247941)) (node (lf 8302034753247350751392) (lf 96768432144426) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3440961) (lf 8191210149419573297200) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 6862963500321660567580) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 126450683002952) (lf 6375989319) (lf 6375989319)) (node (lf 15235375275) (lf 1044925282898968588) (lf 15235375275) (lf 15235375275))) (node (node (lf 1695883) (lf 94562832187403) (lf 1695883) (lf 1695883)) (node (lf 97318457409680) (lf 8486484144393913319452) (lf 97318457409680) (lf 97318457409680)) (node (lf 65426780905495) (lf 1900661) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986798647) (lf 5903651740395191353366) (lf 7986798647) (lf 7986798647))) (node (node (lf 48930482233365) (lf 136348502523976) (lf 48930482233365) (lf 48930482233365)) (node (lf 4094124061) (lf 837769591081353270) (lf 4094124061) (lf 4094124061)) (node (lf 15101305037) (lf 104463671476246) (lf 15101305037) (lf 15101305037)) (node (lf 3227925) (lf 7969849211738563002400) (lf 3227925) (lf 3227925))) (node (node (lf 12819095707) (lf 94563771711512) (lf 12819095707) (lf 12819095707)) (node (lf 113263053914246) (lf 8043735281518988918842) (lf 113263053914246) (lf 113263053914246)) (node (lf 1859747) (lf 13289062470) (lf 1859747) (lf 1859747)) (node (lf 3440973) (lf 127557845844056) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221666949) (lf 102258473893899) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 8264961085922410414108) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223437) (lf 8486457149184428113996) (lf 6510223437) (lf 6510223437)) (node (lf 15906676941) (lf 1044931879968833548) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940557) (lf 100059853537291) (lf 14026940557) (lf 14026940557)) (node (lf 12416491669) (lf 9150404810258172526636) (lf 12416491669) (lf 12416491669)) (node (lf 53332287332425) (lf 101166881873968) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905775325369) (lf 1044943975268007958) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6862900449933387776138) (lf 981901273039798279) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015575691422) (lf 1035927976698970166) (lf 105015575691422) (lf 105015575691422)) (node (lf 123160269373598) (lf 114359544709146) (lf 123160269373598) (lf 123160269373598)) (node (lf 3178785) (lf 7010555471708161441828) (lf 3178785) (lf 3178785))) (node (node (lf 123705863954589) (lf 102260353220632) (lf 123705863954589) (lf 123705863954589)) (node (lf 120410416455883) (lf 123151745351744) (lf 120410416455883) (lf 120410416455883)) (node (lf 1062977070778040484) (lf 122058944790596) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3440987) (lf 8781623070961850581072) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1269899) (lf 125353386082328) (lf 1269899) (lf 1269899)) (node (lf 130303739076749) (lf 1008892084880932892) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 1035944469373567060) (lf 14698586323) (lf 14698586323)) (node (lf 1657385143260282928) (lf 8781541968785162420236) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 14161207443) (lf 981886979388424203) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 1116987273641459756) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 90169349013516) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105581) (lf 7453250302382673575962) (lf 2105581) (lf 2105581))) (node (node (lf 85837127537679366701088780) (lf 1008926169741606923) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13624729795) (lf 8265096208204882935862) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212121) (lf 96768029491236) (lf 123710025212121) (lf 123710025212121)) (node (lf 3440941) (lf 7453340383171314171946) (lf 3440941) (lf 3440941))) (node (node (lf 15235063971) (lf 5771952152) (lf 15235063971) (lf 15235063971)) (node (lf 100344827939109294114947140) (lf 1117009263874179136) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407277777095) (lf 15571026008) (lf 131407277777095) (lf 131407277777095)) (lf 3457381)))) (node (node (node (node (lf 286739) (lf 3473785) (lf 286739) (lf 286739)) (node (lf 100617059360931) (lf 126450683002904) (lf 100617059360931) (lf 100617059360931)) (node (lf 8707854109071898132676) (lf 1026932871938015304) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638249700) (lf 7969687071156861091852) (lf 15638249700) (lf 15638249700))) (node (node (lf 139275) (lf 981870486713761803) (lf 139275) (lf 139275)) (node (lf 12819226791) (lf 8043735265026314502172) (lf 12819226791) (lf 12819226791)) (node (lf 119311307415701) (lf 8412724223781565628506) (lf 119311307415701) (lf 119311307415701)) (node (lf 991349) (lf 7674539170375017906196) (lf 991349) (lf 991349))) (node (node (lf 47832447000599) (lf 136347495432203) (lf 47832447000599) (lf 47832447000599)) (node (lf 11584834534455803985946) (lf 1008900880974135340) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6241869853) (lf 108861583835156) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 8781650062872800903194) (lf 3178765) (lf 3178765))) (node (node (lf 2214846487) (lf 918820090991050776) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276964839618) (lf 918836583665827898) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9445746396616225063072) (lf 118758665027626) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3547567) (lf 1044949474571059248) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (node (lf 102815948431523) (lf 7822194192156302082076) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 1035947767908483144) (lf 14027448519) (lf 14027448519)) (node (lf 129757540335786) (lf 828755799320117260) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1433759) (lf 954857684640038923) (lf 1433759) (lf 1433759)) (node (lf 1499315) (lf 9150593952646429409308) (lf 1499315) (lf 1499315)) (node (lf 103367511432038389123694614) (lf 747680009367633942) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781943) (lf 7674566193072293806102) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 954875276826345483) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 8043618185729653817398) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 118757322850326) (lf 14832738461) (lf 14832738461)) (node (lf 3277079) (lf 1044949473497317408) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 1035922479140667416) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177349128326) (lf 8265123232001670463546) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13134604257418382426148) (lf 14899675230) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3375445) (lf 8191291221909447508030) (lf 3375445) (lf 3375445)))) (node (node (node (lf 188423) (lf 9060286488) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651596) (lf 7527109337371195686940) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123159329751244) (lf 8265123241897275113548) (lf 123159329751244) (lf 123159329751244)) (node (lf 909415) (lf 127555697999884) (lf 909415) (lf 909415))) (node (node (lf 1204243) (lf 100061329932299) (lf 1204243) (lf 1204243)) (node (lf 11946721428) (lf 7822257251347178405932) (lf 11946721428) (lf 11946721428)) (node (lf 48933972287513) (lf 127555160940592) (lf 48933972287513) (lf 48933972287513)) (node (lf 136904835801273) (lf 6272613645666841002010) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8043618172539877081226) (lf 1026937269984591883) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1441187619047702560) (lf 100061330079798) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1843297) (lf 91270202834976) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 7969849213937586257956) (lf 3260711) (lf 3260711))) (node (node (lf 123156108132508) (lf 1035930175722176536) (lf 123156108132508) (lf 123156108132508)) (node (lf 14698520779) (lf 954875276826345536) (lf 14698520779) (lf 14698520779)) (node (lf 1892455) (lf 118760544075846) (lf 1892455) (lf 1892455)) (node (lf 3277151) (lf 1071984269159415896) (lf 3277151) (lf 3277151)))) (node (node (node (lf 42334217805837) (lf 126450682494987) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 918820090991411228) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569875) (lf 8486484175180238897236) (lf 14698569875) (lf 14698569875)) (node (lf 958547) (lf 1044946173620207628) (lf 958547) (lf 958547))) (node (node (lf 1220629) (lf 9060286528) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 981879282807144492) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765561280206010400794) (lf 12349177868) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 7449862207) (lf 1044928582373425178) (lf 7449862207) (lf 7449862207))) (node (node (lf 88521223397525) (lf 1117012562409111563) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235375299) (lf 8412697182392592056374) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179297) (lf 114360215797796) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359031) (lf 1044943976610185258) (lf 3359031) (lf 3359031))) (node (node (lf 12013887651) (lf 126450682888216) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939107644646129676) (lf 126450683002944) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407143526599) (lf 7010429357724455305228) (lf 131407143526599) (lf 131407143526599)) (lf 3424615)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 1035947767908483096) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854107422429315212) (lf 981901273039798344) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960227) (lf 6272613637970259607564) (lf 16040960227) (lf 16040960227))) (node (node (lf 81605370723245044590002182) (lf 1035913683047514123) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477613) (lf 9150539909450900865052) (lf 4362477613) (lf 4362477613)) (node (lf 972894631594852500) (lf 9150612001129799385178) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 991351) (lf 7674566191972782178324) (lf 991351) (lf 991351))) (node (node (lf 819742003734659206) (lf 116553870278667) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911211163) (lf 8412697176895033917484) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820749) (lf 122055723565076) (lf 6241820749) (lf 6241820749)) (node (lf 3162383) (lf 828759099197227040) (lf 3162383) (lf 3162383))) (node (node (lf 4228112411) (lf 1026906483658555416) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276964839556) (lf 1026922976333332538) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15504023779) (lf 108863462883376) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 999903583229689918) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 9060401163) (lf 4630618117) (lf 4630618117)) (node (lf 12550791339) (lf 8412490002516081475612) (lf 12550791339) (lf 12550791339)) (node (lf 14966972619) (lf 1117015860944044104) (lf 14966972619) (lf 14966972619)) (node (lf 893005) (lf 7969759128750899150860) (lf 893005) (lf 893005))) (node (node (lf 2214731789) (lf 1008900883591462956) (lf 2214731789) (lf 2214731789)) (node (lf 12550856883) (lf 819749694476828716) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882133) (lf 936831193717538838) (lf 66526426882133) (lf 66526426882133)) (node (lf 206716307161204) (lf 828759098526138390) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 87421711769747) (lf 1008918475777507404) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341815) (lf 9150422830154240180278) (lf 4228341815) (lf 4228341815)) (node (lf 6510338135) (lf 90170288537626) (lf 6510338135) (lf 6510338135)) (node (lf 3522841) (lf 8781623044573571514400) (lf 3522841) (lf 3522841))) (node (node (lf 53328528777241) (lf 100060390408216) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933703852101) (lf 8412724206189379584058) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108474425541) (lf 108864402407486) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490133) (lf 7969903274725300846660) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1368199) (lf 116557292929048) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 8264979100320919928860) (lf 97318390292621) (lf 97318390292621)) (node (lf 123159329751184) (lf 8412724216084984234060) (lf 123159329751184) (lf 123159329751184)) (node (lf 16040911023) (lf 7674701295563557027852) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422740499) (lf 1008906378532012043) (lf 3422740499) (lf 3422740499)) (node (lf 34638307581975) (lf 94562832351276) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769369) (lf 127556100464702) (lf 66526963769369) (lf 66526963769369)) (node (lf 1121531562716496056) (lf 7674566195271317061658) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 15944730714125) (lf 119852807929867) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 1035927976699035702) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 107762877497376) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457321) (lf 7674737338654227218470) (lf 3457321) (lf 3457321))) (node (node (lf 2885984291) (lf 116553870213144) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 1026932871938015296) (lf 1679437) (lf 1679437)) (node (lf 65427854647335) (lf 114362765934666) (lf 65427854647335) (lf 65427854647335)) (lf 3408225))) (node (node (node (lf 95118293082253) (lf 774704900767711243) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449485359) (lf 1008892084880998428) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400632900) (lf 9150593983432754987092) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974899) (lf 1044949472155140108) (lf 974899) (lf 974899))) (node (node (lf 10182981046451145187332) (lf 112155286831115) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 9076653869361651925142) (lf 1116987273641525292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 114358605185036) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249018081) (lf 8191147086930162090010) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506572230805) (lf 1117015861950873696) (lf 121506572230805) (lf 121506572230805)) (node (lf 46734412161093) (lf 8486511180285328752694) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890961617) (lf 96768163708966) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359035) (lf 855785096081817648) (lf 3359035) (lf 3359035))) (node (node (lf 6778363941) (lf 1008918473160097816) (lf 6778363941) (lf 6778363941)) (node (lf 114912724082829) (lf 1035947767908483136) (lf 114912724082829) (lf 114912724082829)) (node (lf 135805726941351) (lf 7010438364923710062604) (lf 135805726941351) (lf 135805726941351)) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 3288653861) (lf 1035953265466703896) (lf 3288653861) (lf 3288653861)) (node (lf 6376005711) (lf 1117009263874179144) (lf 6376005711) (lf 6376005711)) (node (lf 15906660523) (lf 7969714092754625363980) (lf 15906660523) (lf 15906660523))) (node (node (lf 1433745) (lf 837764092583575563) (lf 1433745) (lf 1433745)) (node (lf 4362477585) (lf 1035913683047989276) (lf 4362477585) (lf 4362477585)) (node (lf 52232775720983) (lf 9933070356) (lf 52232775720983) (lf 52232775720983)) (node (lf 974951) (lf 1044939577087213588) (lf 974951) (lf 974951))) (node (node (lf 819742003734659206) (lf 125353386082376) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104466155389082) (lf 9150593961442522431532) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832853205) (lf 90170020102166) (lf 14832853205) (lf 14832853205)) (node (lf 3293455) (lf 855785095008075808) (lf 3293455) (lf 3293455))) (node (node (lf 10805829783) (lf 94562295316504) (lf 10805829783) (lf 10805829783)) (node (lf 56630687899719) (lf 8043699252721969889338) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892579) (lf 122057602613296) (lf 1892579) (lf 1892579)) (node (lf 3195211) (lf 972885284000301124) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000375941) (lf 94560952975371) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 819740898920677404) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 954875276960628812) (lf 16040845519) (lf 16040845519)) (node (lf 7315497005) (lf 828759097855049740) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436088337) (lf 1035922479140667403) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 8043600165833586163756) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348761) (lf 936833392740794394) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303956299993) (lf 127555698081814) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 120407060603027) (lf 1035940071326973963) (lf 120407060603027) (lf 120407060603027)) (node (lf 860289795624386718) (lf 100061330014262) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025195727) (lf 12349292570) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440925) (lf 7010528450110397169700) (lf 3440925) (lf 3440925))) (node (node (lf 53330676293657) (lf 102258876825624) (lf 53330676293657) (lf 53330676293657)) (node (lf 1663051) (lf 112155286896704) (lf 1663051) (lf 1663051)) (node (lf 130307766132901) (lf 108864805060676) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424599) (lf 7969930299621600002122) (lf 3424599) (lf 3424599)))) (node (node (node (lf 221195) (lf 119852807421963) (lf 221195) (lf 221195)) (node (lf 130303739125901) (lf 918820090991345692) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107603027) (lf 9150621000632472748108) (lf 6107603027) (lf 6107603027)) (node (lf 7449747505) (lf 7969876222341210996748) (lf 7449747505) (lf 7449747505))) (node (node (lf 12013707411) (lf 102263910105146) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 981879282807078956) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16644776148) (lf 81373255860236) (lf 16644776148) (lf 16644776148)) (node (lf 893021) (lf 6272640667264605274138) (lf 893021) (lf 893021))) (node (node (lf 51129505521685) (lf 125351037157387) (lf 51129505521685) (lf 51129505521685)) (node (lf 13356277955) (lf 8265060179407863906358) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738600517664) (lf 122056528871456) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260715) (lf 828759099868315690) (lf 3260715) (lf 3260715))) (node (node (lf 3422904355) (lf 126450682822680) (lf 3422904355) (lf 3422904355)) (node (lf 51132727140421) (lf 981901273039798336) (lf 51132727140421) (lf 51132727140421)) (node (lf 131407277777123) (lf 122059750096976) (lf 131407277777123) (lf 131407277777123)) (lf 3539297))) (node (node (node (lf 112710479093893) (lf 837755301926486044) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 7822338307344378200092) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400518164) (lf 1026940568519524438) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13651122103079349665842) (lf 8781650055176219508748) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10537312389) (lf 5771886603) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 8412634126500250615852) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253867162) (lf 84672327663636) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227907) (lf 7674701303260138422298) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682637) (lf 1117018059967332363) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681079912863791333380) (lf 918836583665762362) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709622460577) (lf 114360350015526) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522875) (lf 127555698294832) (lf 3522875) (lf 3522875))) (node (node (lf 11611185285) (lf 981901273039798296) (lf 11611185285) (lf 11611185285)) (node (lf 121509793849485) (lf 1117015860944044096) (lf 121509793849485) (lf 121509793849485)) (node (lf 9076870068535266394278) (lf 5903651734897633214476) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539313))))) (node (node (node (node (node (lf 155659) (lf 3408249) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 119852807929880) (lf 1368103) (lf 1368103)) (node (lf 130306155323533) (lf 112155958018120) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835916005) (lf 7010456379322219577356) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7527046280383705464964) (lf 954848888546885643) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 8486421093999130017820) (lf 11745452199) (lf 11745452199)) (node (lf 117112149942421) (lf 1117015860944044118) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859763) (lf 6125012668180596998164) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 125351036977163) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 8486457131592242069548) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321755) (lf 12349243412) (lf 6510321755) (lf 6510321755)) (node (lf 3514795) (lf 8191291202118238208026) (lf 3514795) (lf 3514795))) (node (node (lf 990878240020267148) (lf 837755296490422296) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289221) (lf 1026922976333267002) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746397716005191840) (lf 12349423658) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3473729) (lf 1044939578966261808) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 10994466657705893576714) (lf 774704902110019612) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731143) (lf 136347495612488) (lf 7449731143) (lf 7449731143)) (node (lf 130857723248842) (lf 8191102043237306908684) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1302663) (lf 94567328710700) (lf 1302663) (lf 1302663)) (node (lf 11879694480) (lf 9150566931048665137180) (lf 11879694480) (lf 11879694480)) (node (lf 103367511432038939215151174) (lf 792710508083281932) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 6272586621870053474326) (lf 7986667575) (lf 7986667575))) (node (node (lf 1261056275853262868) (lf 136347495497739) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 4362575917) (lf 7527109351664846848054) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 107762206408726) (lf 15101304989) (lf 15101304989)) (node (lf 3162391) (lf 8191210140623480274976) (lf 3162391) (lf 3162391))) (node (node (lf 14966579355) (lf 981879282806915096) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177349128326) (lf 8265096210403906191418) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1876069) (lf 13557497930) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 130857454469230) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221798021) (lf 102263909990424) (lf 13221798021) (lf 13221798021)) (node (lf 90671650296583557193433100) (lf 8412535038512355262492) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6510223433) (lf 9150539935839179931724) (lf 6510223433) (lf 6510223433)) (node (lf 15906676909) (lf 882806691430170636) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879587985) (lf 100064618414134) (lf 11879587985) (lf 11879587985)) (node (lf 12349489316) (lf 837764092986343468) (lf 12349489316) (lf 12349489316)) (node (lf 66526963769429) (lf 891809491094913072) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956185305) (lf 7674755344256643710998) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8043492070650799079562) (lf 981901273039798283) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356260913) (lf 1116992771199598646) (lf 35738356260913) (lf 35738356260913)) (node (lf 1008928926708908190) (lf 118757591285786) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211553) (lf 7969786163542802956324) (lf 3211553) (lf 3211553))) (node (node (lf 123705863938193) (lf 981886979388424216) (lf 123705863938193) (lf 123705863938193)) (node (lf 13893214411) (lf 125351037042752) (lf 13893214411) (lf 13893214411)) (node (lf 1044961022799544484) (lf 15570862148) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3473755) (lf 1044957173300052048) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1400971) (lf 125351036649483) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 1026906483658850332) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 1117009263874195540) (lf 14295916739) (lf 14295916739)) (node (lf 202317522141232) (lf 7674755338759085572108) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 12013756563) (lf 1026922976333217803) (lf 12013756563) (lf 12013756563)) (node (lf 135802505339063) (lf 918828887084433452) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765570287955625001034) (lf 91268860657676) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2105565) (lf 7674611231267590848538) (lf 2105565) (lf 2105565))) (node (node (lf 85837127663781805736280084) (lf 1026940568519524363) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14161600707) (lf 8412670160794827784246) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212113) (lf 12349374500) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457325) (lf 8191210146121038413866) (lf 3457325) (lf 3457325))) (node (node (lf 11476983971) (lf 119852807815192) (lf 11476983971) (lf 11476983971)) (node (lf 100344237589254090412032012) (lf 119852807929920) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407277777063) (lf 15571075166) (lf 131407277777063) (lf 131407277777063)) (lf 3506533)))) (node (node (node (node (lf 548883) (lf 3506553) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 136347495612440) (lf 127005875298467) (lf 127005875298467)) (node (lf 8117504253868195217548) (lf 1035940071326974024) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136355080093924) (lf 8191048000041778364428) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 90119) (lf 981870490002604060) (lf 90119) (lf 90119)) (node (lf 16040452263) (lf 8265096193911231774748) (lf 16040452263) (lf 16040452263)) (node (lf 121510330671253) (lf 8486511200076538052698) (lf 121510330671253) (lf 121510330671253)) (node (lf 958565) (lf 7969687075554907602964) (lf 958565) (lf 958565))) (node (node (lf 84022336846697872777953286) (lf 112159246352456) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11584825526706189451290) (lf 1035922479141011500) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510321749) (lf 111060607123476) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 6494001599448057430048) (lf 3195149) (lf 3195149))) (node (node (lf 4228128799) (lf 954848888546885656) (lf 4228128799) (lf 4228128799)) (node (lf 954875284410613892) (lf 102260353335354) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1859683) (lf 15570649130) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 8191327243009885143088) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 774704903586414620) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 1117012562409111624) (lf 14966989007) (lf 14966989007)) (node (lf 130857051963562) (lf 7010528436916257636364) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695903) (lf 94567060389932) (lf 1695903) (lf 1695903)) (node (lf 1532083) (lf 8486529180390187106332) (lf 1532083) (lf 1532083)) (node (lf 1777753) (lf 792716005641420822) (lf 1777753) (lf 1777753)) (node (lf 136356019617974) (lf 8191075027137100775446) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 50031738724379) (lf 112159246434380) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 8264979114614571089974) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 122055857782806) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 8781587015776552484896) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 1116987273641295896) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 8412697184591615311930) (lf 44535120453701) (lf 44535120453701)) (node (lf 13134604253569890156580) (lf 1900728) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391829) (lf 8191327250706466537534) (lf 3391829) (lf 3391829)))) (node (node (node (lf 319495) (lf 9328721944) (lf 319495) (lf 319495)) (node (lf 90673421238057828838834188) (lf 7822257242551085383708) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1008921229322190992) (lf 8412697194487219961932) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 909391) (lf 1071957875780075532) (lf 909391) (lf 909391))) (node (node (lf 1543675923) (lf 981884780365135883) (lf 1543675923) (lf 1543675923)) (node (lf 12349374612) (lf 8043618180232095678508) (lf 12349374612) (lf 12349374612)) (node (lf 66526426865689) (lf 1071953476190060592) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153058410315186392) (lf 828750302701420570) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1286173) (lf 1035944469373550603) (lf 1286173) (lf 1286173)) (node (lf 1441187619047604256) (lf 981884780365283382) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690051153) (lf 96767761055776) (lf 53332690051153) (lf 53332690051153)) (node (lf 3309863) (lf 8191291207615796346916) (lf 3309863) (lf 3309863))) (node (node (lf 123156108132496) (lf 1116994970222805016) (lf 123156108132496) (lf 123156108132496)) (node (lf 14698537163) (lf 112155958018112) (lf 14698537163) (lf 14698537163)) (node (lf 61029808365607) (lf 122059079008326) (lf 61029808365607) (lf 61029808365607)) (node (lf 3318163) (lf 1071984269562069086) (lf 3318163) (lf 3318163)))) (node (node (node (lf 80999653353768227677749252) (lf 136348502523928) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 954848888547246108) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 981901281160872082) (lf 9150566961834990714964) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 958515) (lf 8781559983183671934988) (lf 958515) (lf 958515))) (node (node (lf 46731190542357) (lf 4832362507) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642841255) (lf 1008900880974020652) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765570287405265141786) (lf 107761535320076) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 210014640652382) (lf 8781415875692177211418) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 88521223397517) (lf 1117012563684425818) (lf 88521223397517) (lf 88521223397517)) (node (lf 8338874188302428700867) (lf 8486484158687564480566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345490641) (lf 118758262374436) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408183) (lf 7674755355251759988778) (lf 3408183) (lf 3408183))) (node (node (lf 15235113123) (lf 136347495497752) (lf 15235113123) (lf 15235113123)) (node (lf 100344827939109294114897932) (lf 136347495612480) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407143526567) (lf 7969660049559096819724) (lf 131407143526567) (lf 131407143526567)) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 1117012562409111576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898083468) (lf 1008922871206674504) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960203) (lf 6493974566855176880140) (lf 16040960203) (lf 16040960203))) (node (node (lf 1187979) (lf 1116978478555529244) (lf 1187979) (lf 1187979)) (node (lf 401453) (lf 981870486714236956) (lf 401453) (lf 401453)) (node (lf 990909030104334484) (lf 9150621008329054142554) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147495) (lf 7969714097152671875092) (lf 8121147495) (lf 8121147495))) (node (node (lf 86871553228934) (lf 9060401224) (lf 86871553228934) (lf 86871553228934)) (node (lf 102816351084699) (lf 8486484153190006341676) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820701) (lf 15570468884) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 7674638256163890004000) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 1035913683047514136) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 1035930175722291258) (lf 1630279) (lf 1630279)) (node (lf 1876195) (lf 111062486171696) (lf 1876195) (lf 1876195)) (node (lf 3342663) (lf 127556101013566) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483200005) (lf 126452897726475) (lf 2483200005) (lf 2483200005)) (node (lf 12550758563) (lf 8486276978811053899804) (lf 12550758563) (lf 12550758563)) (node (lf 16040714443) (lf 1035953265466703944) (lf 16040714443) (lf 16040714443)) (node (lf 892973) (lf 8191120057635816423436) (lf 892973) (lf 892973))) (node (node (lf 3288473613) (lf 1008900880973791243) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 819749695013699628) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603545) (lf 1071939182538899478) (lf 48934106603545) (lf 48934106603545)) (node (lf 1693419988264583256) (lf 7010555464011580047382) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 102815008792731) (lf 1008918473160097803) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 100060390490166) (lf 4228341791) (lf 4228341791)) (node (lf 6376087639) (lf 91269800181786) (lf 6376087639) (lf 6376087639)) (node (lf 3277083) (lf 1044957170078826528) (lf 3277083) (lf 3277083))) (node (node (lf 53328528777233) (lf 918834384642424856) (lf 53328528777233) (lf 53328528777233)) (node (lf 1477229061188665412) (lf 9150593969139103825978) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 128108474425509) (lf 118760007204926) (lf 128108474425509) (lf 128108474425509)) (node (lf 3539285) (lf 7969930296323065118788) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1630343) (lf 116553869885451) (lf 1630343) (lf 1630343)) (node (lf 130304007577771) (lf 8412553052910864777244) (lf 130304007577771) (lf 130304007577771)) (node (lf 123159329734800) (lf 8486511192379956658252) (lf 123159329734800) (lf 123159329734800)) (node (lf 131407076245678) (lf 7969849200743446724620) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5570224147) (lf 1035927976698888203) (lf 5570224147) (lf 5570224147)) (node (lf 65424633159703) (lf 918828887084367916) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426767385) (lf 936857581996605510) (lf 66526426767385) (lf 66526426767385)) (node (lf 958573) (lf 7969714100451206758426) (lf 958573) (lf 958573))) (node (node (lf 51129237069837) (lf 123154362794070) (lf 51129237069837) (lf 51129237069837)) (node (lf 5033746499) (lf 1116992771199664182) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 108862389141536) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522857) (lf 7969885243834116915238) (lf 3522857) (lf 3522857))) (node (node (lf 2886000675) (lf 5771886616) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 1035940071326974016) (lf 44535388921925) (lf 44535388921925)) (node (lf 13208400242012121219142) (lf 118760812511306) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3440993))) (node (node (node (lf 112710479126669) (lf 819740897712504843) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154468903) (lf 1026906483658915868) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400632852) (lf 8486529211176512684116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811091) (lf 8781587004781436207116) (lf 811091) (lf 811091))) (node (node (lf 10537312403) (lf 116553870213131) (lf 10537312403) (lf 10537312403)) (node (lf 9076626847213796245654) (lf 7822338316140471222316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 118756651761676) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249009888) (lf 909828290133966874) (lf 17249009888) (lf 17249009888))) (node (node (lf 121506572230797) (lf 1117015860944044043) (lf 121506572230797) (lf 121506572230797)) (node (lf 55530505183301) (lf 9150611981338590085174) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709890961569) (lf 12349390886) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391803) (lf 891813893100847152) (lf 3391803) (lf 3391803))) (node (node (lf 11611185315) (lf 1026932871938015256) (lf 11611185315) (lf 11611185315)) (node (lf 121509793849541) (lf 1117012562409111616) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407143297191) (lf 7453160222693544607756) (lf 131407143297191) (lf 131407143297191)) (lf 3441009)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (node (lf 162730942447652) (lf 1117018059967332376) (lf 162730942447652) (lf 162730942447652)) (node (lf 7449747535) (lf 119852807929928) (lf 7449747535) (lf 7449747535)) (node (lf 15906463915) (lf 8191075021639542636556) (lf 15906463915) (lf 15906463915))) (node (node (lf 1695889) (lf 837764098019508268) (lf 1695889) (lf 1695889)) (node (lf 97318457409680) (lf 1116978477548617756) (lf 97318457409680) (lf 97318457409680)) (node (lf 48934106488855) (lf 10067288086) (lf 48934106488855) (lf 48934106488855)) (node (lf 974935) (lf 7969885233938512265236) (lf 974935) (lf 974935))) (node (node (lf 18143619768341) (lf 125353654517832) (lf 18143619768341) (lf 18143619768341)) (node (lf 102816283967642) (lf 8486529189186280128556) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832853197) (lf 91269531746326) (lf 14832853197) (lf 14832853197)) (node (lf 3326223) (lf 999900283084193824) (lf 3326223) (lf 3326223))) (node (node (lf 12819112095) (lf 94562832187416) (lf 12819112095) (lf 12819112095)) (node (lf 98530627489893313900199942) (lf 8265060181606887161914) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007363) (lf 15570698288) (lf 15504007363) (lf 15504007363)) (node (lf 3342667) (lf 999907981276201030) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074117765) (lf 94567328481304) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 7527091322972686172188) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 8043735291414593568844) (lf 1712209) (lf 1712209)) (node (lf 1941733) (lf 7453277316283856453644) (lf 1941733) (lf 1941733))) (node (node (lf 5436219409) (lf 1116987273641295883) (lf 5436219409) (lf 5436219409)) (node (lf 12416606373) (lf 8264961094718503436332) (lf 12416606373) (lf 12416606373)) (node (lf 66526426882121) (lf 909815093511405600) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956299961) (lf 1044939577221431318) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 120409073885339) (lf 1117004865827602443) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015844192430) (lf 981884780365217846) (lf 105015844192430) (lf 105015844192430)) (node (lf 123710025195679) (lf 107762474844186) (lf 123710025195679) (lf 123710025195679)) (node (lf 3473693) (lf 7969759141945038684196) (lf 3473693) (lf 3473693))) (node (node (lf 87045020344130017658339344) (lf 102259413696536) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 99739700883462732043010058) (lf 116553870278720) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108474179749) (lf 111063828348996) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490135) (lf 8191327257303536304202) (lf 3490135) (lf 3490135)))) (node (node (node (lf 352267) (lf 119856096296984) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 954848888547180572) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 981901273039814740) (lf 6107619411) (lf 6107619411)) (node (lf 7315529777) (lf 7453376395475658784780) (lf 7315529777) (lf 7315529777))) (node (node (lf 14161191059) (lf 918836583665713163) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091763) (lf 1008900880973955116) (lf 105015777091763) (lf 105015777091763)) (node (lf 16644833497) (lf 82472767504396) (lf 16644833497) (lf 16644833497)) (node (lf 892989) (lf 6494019610548032061466) (lf 892989) (lf 892989))) (node (node (lf 51129505521677) (lf 126450683002891) (lf 51129505521677) (lf 51129505521677)) (node (lf 13624713411) (lf 8412634131997808754742) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738600452128) (lf 15570567200) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309867) (lf 7969786166841337839658) (lf 3309867) (lf 3309867))) (node (node (lf 11208532131) (lf 136347495432216) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 1008922871206674496) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608643271) (lf 15570960464) (lf 128108608643271) (lf 128108608643271)) (lf 3375461))) (node (node (node (lf 112711552835717) (lf 85766202163211) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702699) (lf 918820091662532636) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237843) (lf 1035947767908483158) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023651) (lf 1071984264059142156) (lf 2023651) (lf 2023651))) (node (node (lf 117108525670533) (lf 119852807749639) (lf 117108525670533) (lf 117108525670533)) (node (lf 16644513974) (lf 8486421102795223040044) (lf 16644513974) (lf 16644513974)) (node (lf 999920078253801626) (lf 87970862596116) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3318163) (lf 7674728324857902694426) (lf 3318163) (lf 3318163))) (node (node (lf 121506572181645) (lf 1117019159478976523) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111747289283) (lf 954865381221597242) (lf 117111747289283) (lf 117111747289283)) (node (lf 141302345441441) (lf 118758396592166) (lf 141302345441441) (lf 141302345441441)) (node (lf 3350935) (lf 7305766433879904206896) (lf 3350935) (lf 3350935))) (node (node (lf 15369347237) (lf 1008922871206674456) (lf 15369347237) (lf 15369347237)) (node (lf 121510062301381) (lf 1035953265466703936) (lf 121510062301381) (lf 121510062301381)) (node (lf 8781695141208057757862) (lf 6051225687487578062860) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359091))))) (node (node (node (node (node (lf 286731) (lf 3424633) (lf 286731) (lf 286731)) (node (lf 6912663591) (lf 123151745466392) (lf 6912663591) (lf 6912663591)) (node (lf 121509793800333) (lf 981896874993221704) (lf 121509793800333) (lf 121509793800333)) (node (lf 136355080093924) (lf 7453178237092054122508) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 7527046286980976582794) (lf 85770967367708) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226795) (lf 9150503880653881835548) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237829) (lf 1035953265466703958) (lf 121510599237829) (lf 121510599237829)) (node (lf 1728691) (lf 6272586620770541846548) (lf 1728691) (lf 1728691))) (node (node (lf 47830433718291) (lf 126450682822667) (lf 47830433718291) (lf 47830433718291)) (node (lf 11584834534455804051498) (lf 9150539918246993887276) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6241869909) (lf 104463537258516) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 1044949473094664218) (lf 3547567) (lf 3547567))) (node (node (lf 990879889489035404) (lf 85766202163224) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125907840311429) (lf 1035930175722225722) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397716005126304) (lf 108863060230186) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3506497) (lf 7969903263730184568880) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 102816082665643) (lf 774704902646890524) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 1008926169741606984) (lf 7449862223) (lf 7449862223)) (node (lf 130857723248810) (lf 1044926382410612748) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1433735) (lf 918828891043889196) (lf 1433735) (lf 1433735)) (node (lf 11879678096) (lf 8412724189696705167388) (lf 11879678096) (lf 11879678096)) (node (lf 103367511432038939215151126) (lf 1071933684980760588) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 7010456384819777716246) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261056276323049494) (lf 136348770959432) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 4362575901) (lf 7822257256844736544822) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 108861718052886) (lf 14832804045) (lf 14832804045)) (node (lf 3211543) (lf 1044939577892519968) (lf 3211543) (lf 3211543))) (node (node (lf 12819095703) (lf 1008900880973791256) (lf 12819095703) (lf 12819095703)) (node (lf 126457193447558) (lf 8412670162993851039802) (lf 126457193447558) (lf 126457193447558)) (node (lf 55531981545509) (lf 13960151120) (lf 55531981545509) (lf 55531981545509)) (node (lf 3490125) (lf 8191237178713918963774) (lf 3490125) (lf 3490125)))) (node (node (node (lf 882795696851353733) (lf 9060220952) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 90673421238059478307651620) (lf 837755296893321244) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123709085573325) (lf 981896874993303628) (lf 123709085573325) (lf 123709085573325)) (node (lf 15906480301) (lf 909828289194442764) (lf 15906480301) (lf 15906480301))) (node (node (lf 14027071633) (lf 100064886849590) (lf 14027071633) (lf 14027071633)) (node (lf 12349489300) (lf 837764093523214380) (lf 12349489300) (lf 12349489300)) (node (lf 53332287332377) (lf 936845487368699952) (lf 53332287332377) (lf 53332287332377)) (node (lf 141303956185273) (lf 7969930271034297679894) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8043618172539944263818) (lf 1008922874092453972) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356162593) (lf 918834384642572342) (lf 35738356162593) (lf 35738356162593)) (node (lf 123160269275294) (lf 122056126218266) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244321) (lf 1044931881579446308) (lf 3244321) (lf 3244321))) (node (node (lf 88521290514576) (lf 1008908577555300376) (lf 88521290514576) (lf 88521290514576)) (node (lf 120410282221763) (lf 126450682888256) (lf 120410282221763) (lf 120410282221763)) (node (lf 1062975421309026468) (lf 111063962566726) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3490139) (lf 1071984268622544976) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1663115) (lf 125353654517784) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907620) (lf 1035913683047809052) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916691) (lf 8265123246295321624660) (lf 14295916691) (lf 14295916691)) (node (lf 202317387923504) (lf 7969903243938975268876) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 14161240211) (lf 1035930175722176523) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 954857684640268332) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955625000986) (lf 93467883945996) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1941725) (lf 7969759136447480545306) (lf 1941725) (lf 1941725))) (node (node (lf 85837127663781805736280076) (lf 1026940571136852058) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235342531) (lf 8486457137089800208438) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179345) (lf 104464611000356) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506477) (lf 1044939578563608618) (lf 3506477) (lf 3506477))) (node (node (lf 12013854883) (lf 123151745351704) (lf 12013854883) (lf 12013854883)) (node (lf 100344827885064449117683724) (lf 123151745466432) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 135805324288199) (lf 15973810286) (lf 135805324288199) (lf 135805324288199)) (lf 3539301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 1008926169741606936) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707800064226900869260) (lf 1117004865827602504) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16644907238) (lf 1044919785340747788) (lf 16644907238) (lf 16644907238))) (node (node (lf 253963) (lf 1008892087498440732) (lf 253963) (lf 253963)) (node (lf 16040583343) (lf 8412670146501176623132) (lf 16040583343) (lf 16040583343)) (node (lf 990910679573217476) (lf 9150593986731289870426) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 958549) (lf 6272613642368306118676) (lf 958549) (lf 958549))) (node (node (lf 84023517438318590189256710) (lf 112155286896651) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11584834533905444192282) (lf 1116987273641639980) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510321741) (lf 114359142055956) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 7453250305681208459296) (lf 3244301) (lf 3244301))) (node (node (lf 6375612447) (lf 85767678558232) (lf 6375612447) (lf 6375612447)) (node (lf 1026932878448541828) (lf 981886979388538938) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6913040483) (lf 12349472816) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 1044953872617635888) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 12550774955) (lf 8043555121041219354652) (lf 12550774955) (lf 12550774955)) (node (lf 16040730831) (lf 1026943867054456904) (lf 16040730831) (lf 16040730831)) (node (lf 1941613) (lf 7305676342096147333132) (lf 1941613) (lf 1941613))) (node (node (lf 1695919) (lf 94563771711499) (lf 1695919) (lf 1695919)) (node (lf 1466531) (lf 9150620974244193681436) (lf 1466531) (lf 1466531)) (node (lf 53332287348821) (lf 101165137043478) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 6272631657866327261206) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 112155958018059) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592315) (lf 8412553067204515938358) (lf 4362592315) (lf 4362592315)) (node (lf 53332690034775) (lf 15570485270) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424537) (lf 8191327234213792120864) (lf 3424537) (lf 3424537))) (node (node (lf 53328528793629) (lf 837769590141796376) (lf 53328528793629) (lf 53328528793629)) (node (lf 48933166964805) (lf 8486484160886587736122) (lf 48933166964805) (lf 48933166964805)) (node (lf 107598678076771388835266596) (lf 15973417070) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424597) (lf 1044953873557159998) (lf 3424597) (lf 3424597)))) (node (node (node (lf 581639) (lf 112159246352408) (lf 581639) (lf 581639)) (node (lf 90673421238059478307602444) (lf 837755298369716252) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912791199888) (lf 8486484170782192386124) (lf 114912791199888) (lf 114912791199888)) (node (lf 909359) (lf 7305766414088694906892) (lf 909359) (lf 909359))) (node (node (lf 1812111379) (lf 981884783653765174) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 8264979109117012951084) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 104465953628222) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058410315186360) (lf 7010483408616565243930) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 18143888236565) (lf 1117009263874179083) (lf 18143888236565) (lf 18143888236565)) (node (lf 1441187618913386528) (lf 1008906378532159542) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332690051105) (lf 12349341728) (lf 53332690051105) (lf 53332690051105)) (node (lf 3408169) (lf 8191327236412815376420) (lf 3408169) (lf 3408169))) (node (node (lf 123156108116112) (lf 4832362520) (lf 123156108116112) (lf 123156108116112)) (node (lf 14698504387) (lf 981896874993221696) (lf 14698504387) (lf 14698504387)) (node (lf 56631493189671) (lf 15570878534) (lf 56631493189671) (lf 56631493189671)) (lf 3342687))) (node (node (node (lf 81000833945388945089052676) (lf 136347495104523) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 85767678918684) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 8412724220483030745172) (lf 1744981) (lf 1744981)) (node (lf 974947) (lf 7969930265536739541004) (lf 974947) (lf 974947))) (node (node (lf 10182728842672787832836) (lf 9328721984) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7010591510958326464662) (lf 1026915279751938092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350171) (lf 108861046964236) (lf 122610379350171) (lf 122610379350171)) (node (lf 210014640652350) (lf 828759098794573850) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 121506840682651) (lf 1026943867054456843) (lf 121506840682651) (lf 121506840682651)) (node (lf 1613893) (lf 9150566945342316298294) (lf 1613893) (lf 1613893)) (node (lf 123710025113761) (lf 122056797306916) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424567) (lf 7969903260431649685546) (lf 3424567) (lf 3424567))) (node (node (lf 8338730055520019054755) (lf 954875276826345496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082885) (lf 1008926169741606976) (lf 114912724082885) (lf 114912724082885)) (node (lf 127008828350631) (lf 5682272791614206427148) (lf 127008828350631) (lf 127008828350631)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652230) (lf 1026943867054456856) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465227) (lf 1026937269984591944) (lf 5436465227) (lf 5436465227)) (node (lf 16040960171) (lf 7010483400919983849484) (lf 16040960171) (lf 16040960171))) (node (node (lf 1187975) (lf 1116978477548142603) (lf 1187975) (lf 1187975)) (node (lf 4362477613) (lf 1008892084881113116) (lf 4362477613) (lf 4362477613)) (node (lf 990910679573102740) (lf 9150621011627589025888) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8121147479) (lf 828759098391920660) (lf 8121147479) (lf 8121147479))) (node (node (lf 100065692762246) (lf 9328836680) (lf 100065692762246) (lf 100065692762246)) (node (lf 104466155454634) (lf 9150566939844758159404) (lf 104466155454634) (lf 104466155454634)) (node (lf 6241755165) (lf 84672461881366) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 7969786161343779700768) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 1116978477548142616) (lf 6375596055) (lf 6375596055)) (node (lf 47833655337027) (lf 1116994970222919738) (lf 47833655337027) (lf 47833655337027)) (node (lf 15369789635) (lf 114361021104176) (lf 15369789635) (lf 15369789635)) (node (lf 3457353) (lf 909834889216999492) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630683653) (lf 85763786211339) (lf 4630683653) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 6863008536317934354460) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972615) (lf 1117018059967332424) (lf 14966972615) (lf 14966972615)) (node (lf 7315693645) (lf 1044928581433901068) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957261) (lf 1026915279751708683) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 7527091331768779194412) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348809) (lf 765696606900404250) (lf 53332287348809) (lf 53332287348809)) (node (lf 206716307144792) (lf 7969786155846221561878) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 120407194837147) (lf 1026932874287022156) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911309487) (lf 918834384642506806) (lf 105015911309487) (lf 105015911309487)) (node (lf 6376087631) (lf 93468823470106) (lf 6376087631) (lf 6376087631)) (node (lf 3375389) (lf 1071984265401319456) (lf 3375389) (lf 3375389))) (node (node (lf 53330676293661) (lf 981884780365135896) (lf 53330676293661) (lf 53330676293661)) (node (lf 1477229061658452038) (lf 8486529196882861523002) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 125909316706469) (lf 122058542137406) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359063) (lf 1044949475913236548) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1138699) (lf 9060401176) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 8486340029205837201436) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 9150593979034708475980) (lf 1728595) (lf 1728595)) (node (lf 7449976913) (lf 8191210129628363997196) (lf 7449976913) (lf 7449976913))) (node (node (lf 10134659219) (lf 1116992771199516683) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 954857684640202796) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930389) (lf 936859781019861066) (lf 136904298930389) (lf 136904298930389)) (node (lf 958557) (lf 6272631660065350516762) (lf 958557) (lf 958557))) (node (node (lf 18143888187405) (lf 123151745466379) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570617411) (lf 7822338321638029361206) (lf 5570617411) (lf 5570617411)) (node (lf 53332287299617) (lf 114359947362336) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195179) (lf 1044943976341749798) (lf 3195179) (lf 3195179))) (node (node (lf 3422871587) (lf 119852807749656) (lf 3422871587) (lf 3422871587)) (node (lf 44535388921869) (lf 1117004865827602496) (lf 44535388921869) (lf 44535388921869)) (node (lf 13208400242012121219110) (lf 15570911306) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490145))) (node (node (node (lf 112711552868493) (lf 819740903416971292) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 1035913683047874588) (lf 7449468971) (lf 7449468971)) (node (lf 102762974708232082422267924) (lf 9150621005030519259220) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 811059) (lf 8191327223218675843084) (lf 811059) (lf 811059))) (node (node (lf 117108525670547) (lf 116557561364544) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 8043699245025388494892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 15570403340) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 936849887898239002) (lf 3162371) (lf 3162371))) (node (node (lf 88521223348365) (lf 1035953265466703883) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042054213) (lf 9150620988537844842550) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890896033) (lf 107763280150566) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473723) (lf 909828291610361904) (lf 3473723) (lf 3473723))) (node (node (lf 125905692565667) (lf 1117004865827602456) (lf 125905692565667) (lf 125905692565667)) (node (lf 130305886871749) (lf 1026943867054456896) (lf 130305886871749) (lf 130305886871749)) (node (lf 135805189808295) (lf 7674521151578461880332) (lf 135805189808295) (lf 135805189808295)) (lf 3457393)))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (node (lf 19864616998) (lf 1117019159478976536) (lf 19864616998) (lf 19864616998)) (node (lf 5302214727) (lf 123151745466440) (lf 5302214727) (lf 5302214727)) (node (lf 16040878251) (lf 8781370831999322030092) (lf 16040878251) (lf 16040878251))) (node (node (lf 1302667) (lf 94562295316491) (lf 1302667) (lf 1302667)) (node (lf 11879694508) (lf 8265123215508996046876) (lf 11879694508) (lf 11879694508)) (node (lf 47834326425623) (lf 13288513606) (lf 47834326425623) (lf 47834326425623)) (node (lf 974903) (lf 7969930269934786052116) (lf 974903) (lf 974903))) (node (node (lf 48929945346069) (lf 126452897726536) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575931) (lf 9150620983040286703660) (lf 4362575931) (lf 4362575931)) (node (lf 14832853149) (lf 96767089967126) (lf 14832853149) (lf 14832853149)) (node (lf 3178773) (lf 127555698163744) (lf 3178773) (lf 3178773))) (node (node (lf 14966595743) (lf 918828887084204056) (lf 14966595743) (lf 14966595743)) (node (lf 98531217785703672605851654) (lf 8412634134196832010298) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007331) (lf 12752191550) (lf 15504007331) (lf 15504007331)) (node (lf 3375437) (lf 936859785516154954) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221601413) (lf 100059182202891) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 7822239228152575868956) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 8265096220299510841420) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941709) (lf 7969786150348663422988) (lf 1941709) (lf 1941709))) (node (node (lf 10805715085) (lf 837769590141796363) (lf 10805715085) (lf 10805715085)) (node (lf 12416606357) (lf 8412535047308448284716) (lf 12416606357) (lf 12416606357)) (node (lf 48934106505241) (lf 936836691275677728) (lf 48934106505241) (lf 48934106505241)) (node (lf 136905775456473) (lf 7674737329858134196246) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120409073901723) (lf 116557292945492) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015844192414) (lf 1008906378532094006) (lf 105015844192414) (lf 105015844192414)) (node (lf 123160269373646) (lf 108861986488346) (lf 123160269373646) (lf 123160269373646)) (node (lf 3490077) (lf 1044928583044513828) (lf 3490077) (lf 3490077))) (node (node (lf 87046200935750735069642768) (lf 918836583665713176) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12175202411205714526218) (lf 5771952192) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130307497435301) (lf 114362363281476) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359067) (lf 8191327260602071187536) (lf 3359067) (lf 3359067)))) (node (node (node (lf 614411) (lf 123154362794008) (lf 614411) (lf 614411)) (node (lf 130304007577765) (lf 85767678853148) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839151171) (lf 1008922871206690900) (lf 5839151171) (lf 5839151171)) (node (lf 202317522370640) (lf 8191246158425383026700) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 10403111059) (lf 954865381221548043) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957927) (lf 1026915279751872556) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354476007636) (lf 84671790792716) (lf 136354476007636) (lf 136354476007636)) (node (lf 761917) (lf 828755800259641370) (lf 761917) (lf 761917))) (node (node (lf 51129237020685) (lf 136348502523990) (lf 51129237020685) (lf 51129237020685)) (node (lf 14161584323) (lf 9150503894947532996662) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738332016672) (lf 91270471270436) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375405) (lf 1044931881982099498) (lf 3375405) (lf 3375405))) (node (node (lf 11476967587) (lf 112155286896664) (lf 11476967587) (lf 11476967587)) (node (lf 51132727140365) (lf 1026937269984591936) (lf 51132727140365) (lf 51132727140365)) (node (lf 128108608643239) (lf 130855843250256) (lf 128108608643239) (lf 128108608643239)) (lf 3391845))) (node (node (node (lf 112711552966797) (lf 85771235622940) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 8043699236229295472668) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530437) (lf 1117012562409111638) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023635) (lf 5682272796012252938260) (lf 2023635) (lf 2023635))) (node (node (lf 14295474325) (lf 119852807749643) (lf 14295474325) (lf 14295474325)) (node (lf 1531963) (lf 8043735273822407524396) (lf 1531963) (lf 1531963)) (node (lf 990912328639266970) (lf 90169885884436) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326211) (lf 7674737332057157451802) (lf 3326211) (lf 3326211))) (node (node (lf 720662262378037388) (lf 1117019160754192486) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907840311491) (lf 102260353269818) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345375905) (lf 122056931524646) (lf 141302345375905) (lf 141302345375905)) (node (lf 3375425) (lf 7453340386469849055280) (lf 3375425) (lf 3375425))) (node (node (lf 125905692565637) (lf 1026937269984591896) (lf 125905692565637) (lf 125905692565637)) (node (lf 130306155323589) (lf 1117018059967332416) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076843046387410583718) (lf 6125012663782550487052) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391859))))) (node (node (node (node (node (lf 548875) (lf 3449251) (lf 548875) (lf 548875)) (node (lf 88859811120685952352403462) (lf 125351037157400) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886822541) (lf 1008918473160097864) (lf 130305886822541) (lf 130305886822541)) (node (lf 136355080093924) (lf 7674539165976971395084) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 7527046286980775231620) (lf 85767678558219) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 954848888681562140) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237781) (lf 1117019159478976598) (lf 121510599237781) (lf 121510599237781)) (node (lf 135255098540210) (lf 7010456383720266088468) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 47830836387863) (lf 136348502523968) (lf 47830836387863) (lf 47830836387863)) (node (lf 11584834534455804051482) (lf 981879282807259180) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241869901) (lf 107762072190996) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 8191327230915257237530) (lf 3383707) (lf 3383707))) (node (node (lf 2214846491) (lf 85766739034136) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 1116994970222854202) (lf 125908377182341) (lf 125908377182341)) (node (lf 9445746397715736690848) (lf 114360618450986) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3522881) (lf 7969930285327948841008) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 7527046286976412385308) (lf 11745468587) (lf 11745468587)) (node (lf 14027448523) (lf 1026940568519524424) (lf 14027448523) (lf 14027448523)) (node (lf 130857723052202) (lf 6494019602851450667020) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1695879) (lf 918828887084204043) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 8486511165991677591580) (lf 3959873587) (lf 3959873587)) (node (lf 103367511405016791359471638) (lf 909808496441638932) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130743) (lf 7674539171474529533974) (lf 16712130743) (lf 16712130743))) (node (node (lf 1261056276323049492) (lf 954875280248963148) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 4094009373) (lf 837769592020877366) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 114359276273686) (lf 14832803997) (lf 14832803997)) (node (lf 3227927) (lf 7969930276531855818784) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 1026915279751708696) (lf 14966579351) (lf 14966579351)) (node (lf 126457663250566) (lf 1026922976333447226) (lf 126457663250566) (lf 126457663250566)) (node (lf 13134604257418382426180) (lf 14497022040) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3539277) (lf 7969930293024530235454) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1105927) (lf 4295163915) (lf 1105927) (lf 1105927)) (node (lf 90673421184014633310388236) (lf 837755297430192156) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 123709085556881) (lf 1035940071327055948) (lf 123709085556881) (lf 123709085556881)) (node (lf 1957999) (lf 936849886958714892) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 954863182198259723) (lf 14027202705) (lf 14027202705)) (node (lf 101167016476820) (lf 7527109346167288709164) (lf 101167016476820) (lf 101167016476820)) (node (lf 66526426865737) (lf 972874284387729456) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956054201) (lf 6125039693076896153626) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 8043618171440365453450) (lf 1026937272333533268) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1441187619047702576) (lf 954863182198407222) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 122610177917086) (lf 90170691190816) (lf 122610177917086) (lf 122610177917086)) (node (lf 3227943) (lf 127555698196516) (lf 3227943) (lf 3227943))) (node (node (lf 1008894837821505680) (lf 1026922976333217816) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13758980291) (lf 136347495497792) (lf 13758980291) (lf 13758980291)) (node (lf 1062977070777794724) (lf 114362497499206) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3539291) (lf 1044957173836922968) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1155085) (lf 126452897726488) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907596) (lf 1116978477548437532) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569923) (lf 8412697198885266473044) (lf 14698569923) (lf 14698569923)) (node (lf 974965) (lf 8191264172823892541452) (lf 974965) (lf 974965))) (node (node (lf 7748434236364146507923) (lf 1116994970222805003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 94563771940908) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287955624935450) (lf 96766418878476) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 17181802716) (lf 8191120065332397817882) (lf 17181802716) (lf 17181802716))) (node (node (lf 85837127663780156267462668) (lf 1035947767908483083) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161633475) (lf 8265123229802647207990) (lf 14161633475) (lf 14161633475)) (node (lf 141302345490649) (lf 108862657576996) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522861) (lf 7453376411968333201450) (lf 3522861) (lf 3522861))) (node (node (lf 15235080355) (lf 125351037042712) (lf 15235080355) (lf 15235080355)) (node (lf 100344827939109294114947084) (lf 125351037157440) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608413863) (lf 6272559594774731063308) (lf 128108608413863) (lf 128108608413863)) (lf 3359079)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 1026940568519524376) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8707854109071898132620) (lf 116554004594760) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16644907236) (lf 8781343810401557757964) (lf 16644907236) (lf 16644907236))) (node (node (lf 385035) (lf 1008892084880637963) (lf 385035) (lf 385035)) (node (lf 1450033) (lf 8486457122796149047324) (lf 1450033) (lf 1450033)) (node (lf 990910679573217428) (lf 8486529214475047567450) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023543) (lf 7010483405318030360596) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279781031942) (lf 116557292929096) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911276699) (lf 8265123224305089069100) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321693) (lf 118757188632596) (lf 6510321693) (lf 6510321693)) (node (lf 3326221) (lf 8191120068630932701216) (lf 3326221) (lf 3326221))) (node (node (lf 2080595991) (lf 981870486713761816) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276495052932) (lf 1008908577555415098) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6778806339) (lf 107763951239216) (lf 6778806339) (lf 6778806339)) (node (lf 3227975) (lf 972881985465417790) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 9059893259) (lf 2483134469) (lf 2483134469)) (node (lf 11745452195) (lf 8264916049926136627228) (lf 11745452195) (lf 11745452195)) (node (lf 13893198023) (lf 1035951066443415624) (lf 13893198023) (lf 13893198023)) (node (lf 893029) (lf 7453250294686092181516) (lf 893029) (lf 893029))) (node (node (lf 7600842271574581133446) (lf 981879282806915083) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466515) (lf 6863008545114027376684) (lf 1466515) (lf 1466515)) (node (lf 48934106603593) (lf 909809595953266710) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988264583256) (lf 7453250300183650320406) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85232590957989897410068490) (lf 981896874993221643) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592311) (lf 8486340043499488362550) (lf 4362592311) (lf 4362592311)) (node (lf 6510338139) (lf 87971265249306) (lf 6510338139) (lf 6510338139)) (node (lf 3490073) (lf 1044953871543894048) (lf 3490073) (lf 3490073))) (node (node (lf 35736342732825) (lf 100059853537304) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933703852103) (lf 9150566947541339553850) (lf 48933703852103) (lf 48933703852103)) (node (lf 13134604257418382180388) (lf 107764890763326) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3473749) (lf 1044957172092092478) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1237127) (lf 112155286503435) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 8043618171436002656284) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322190992) (lf 9150566957436944203852) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16040911055) (lf 7453340366678639755276) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 1008906381149601846) (lf 1812127763) (lf 1812127763)) (node (lf 30239992635415) (lf 8412553061706957799468) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287234073) (lf 936853183950094398) (lf 53332287234073) (lf 53332287234073)) (node (lf 1153058410315055288) (lf 7453205266386399789082) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 18143888236557) (lf 119855827861590) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 1026920777310076982) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 104464342564896) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424553) (lf 127555698212902) (lf 3424553) (lf 3424553))) (node (node (lf 2617548835) (lf 112155286831128) (lf 2617548835) (lf 2617548835)) (node (lf 8043708269824413548682) (lf 1008918473160097856) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61029808136231) (lf 130855172161606) (lf 61029808136231) (lf 61029808136231)) (lf 3375457))) (node (node (node (lf 81000834017446539126980612) (lf 136348770959384) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 981870486714122268) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 8486511196778003169364) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 8191291194421656813580) (lf 974931) (lf 974931))) (node (node (lf 83418980732527781374738436) (lf 112159246352448) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 1035922479140896812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066955) (lf 111060070252556) (lf 122610245066955) (lf 122610245066955)) (node (lf 210014640521278) (lf 7674638252865355120666) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 86322065875085) (lf 1035951066443415563) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530236715075) (lf 8412724203990356328502) (lf 55530236715075) (lf 55530236715075)) (node (lf 141302345490593) (lf 15570599972) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522871) (lf 7969930282029413957674) (lf 3522871) (lf 3522871))) (node (node (lf 1351717) (lf 981896874993221656) (lf 1351717) (lf 1351717)) (node (lf 130306155323595) (lf 1026940568519524416) (lf 130306155323595) (lf 130306155323595)) (node (lf 135805726941383) (lf 6272568601973985820684) (lf 135805726941383) (lf 135805726941383)) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 1117015860944044056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 1035944469373550664) (lf 5436465223) (lf 5436465223)) (node (lf 15906660555) (lf 7453205258689818394636) (lf 15906660555) (lf 15906660555))) (node (node (lf 1302673) (lf 819749693805658123) (lf 1302673) (lf 1302673)) (node (lf 532529) (lf 1026906483659030556) (lf 532529) (lf 532529)) (node (lf 52232775721031) (lf 9150621013826612281444) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147447) (lf 1044931880505704468) (lf 8121147447) (lf 8121147447))) (node (node (lf 100066162565254) (lf 123154362794056) (lf 100066162565254) (lf 100066162565254)) (node (lf 104466155454618) (lf 8412724198492798189612) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101305051) (lf 87970996813846) (lf 15101305051) (lf 15101305051)) (node (lf 3260687) (lf 1044931881311010848) (lf 3260687) (lf 3260687))) (node (node (lf 10805829787) (lf 837764092583575576) (lf 10805829787) (lf 10805829787)) (node (lf 47834058006599) (lf 7822338323837052616762) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369789603) (lf 118759067680816) (lf 15369789603) (lf 15369789603)) (node (lf 3490121) (lf 936856486981271620) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630814725) (lf 85771235328024) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 819740898383806492) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 1117019159478976584) (lf 16040714439) (lf 16040714439)) (node (lf 7315693613) (lf 8781415867995595816972) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288604689) (lf 1026915282369413164) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 7822239236948668891180) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 909811794976522266) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956300009) (lf 1044931880639922198) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 102814874558611) (lf 1026932871938015243) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309471) (lf 954863182198341686) (lf 105015911309471) (lf 105015911309471)) (node (lf 105784551419033653416149022) (lf 96767358402586) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391773) (lf 6272640672762163413028) (lf 3391773) (lf 3391773))) (node (node (lf 35736342700049) (lf 1026920777309929496) (lf 35736342700049) (lf 35736342700049)) (node (lf 1477229061658452036) (lf 9150620990736868098106) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 130307766132933) (lf 15570812990) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408215) (lf 1044957172628963398) (lf 3408215) (lf 3408215)))) (node (node (node (lf 106507) (lf 119855827861528) (lf 106507) (lf 106507)) (node (lf 130303739125925) (lf 85766739329052) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 8486529206778466173004) (lf 5839167571) (lf 5839167571)) (node (lf 7449976881) (lf 8781505939988143390732) (lf 7449976881) (lf 7449976881))) (node (node (lf 10403094675) (lf 102258876825611) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 94563771875372) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15034163412) (lf 999913474338046032) (lf 15034163412) (lf 15034163412)) (node (lf 958525) (lf 6493992588950267789338) (lf 958525) (lf 958525))) (node (node (lf 33537319477269) (lf 125353386082390) (lf 33537319477269) (lf 33537319477269)) (node (lf 6644359235) (lf 8043699250522946633782) (lf 6644359235) (lf 6644359235)) (node (lf 12986944728738600517712) (lf 118757993938976) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244331) (lf 1044957170481479718) (lf 3244331) (lf 3244331))) (node (node (lf 6644097059) (lf 125351036977176) (lf 6644097059) (lf 6644097059)) (node (lf 42336231399437) (lf 116554004594752) (lf 42336231399437) (lf 42336231399437)) (node (lf 13208400242012120989734) (lf 118761215164496) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3514795))) (node (node (node (lf 95118293049477) (lf 837755296490422283) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 1116978477548503068) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726246480931749908) (lf 1008926169741606998) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 679987) (lf 8781623033578455236620) (lf 679987) (lf 679987))) (node (node (lf 14295408787) (lf 9060401216) (lf 14295408787) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 8265060173910305767468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999920078253867210) (lf 82473304375316) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195139) (lf 127555698114586) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682645) (lf 1117018060974129252) (lf 121506840682645) (lf 121506840682645)) (node (lf 55531042086981) (lf 102259413745722) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345441489) (lf 108862791794726) (lf 141302345441489) (lf 141302345441489)) (node (lf 3506491) (lf 972878686393663536) (lf 3506491) (lf 3506491))) (node (node (lf 15369281699) (lf 116554004594712) (lf 15369281699) (lf 15369281699)) (node (lf 112713566560397) (lf 1035951066443415616) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266394310) (lf 8781325796003048243212) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 19864616996) (lf 6715389547731715719196) (lf 19864616996) (lf 19864616996)) (node (lf 6375989323) (lf 125351037157448) (lf 6375989323) (lf 6375989323)) (node (lf 16040681643) (lf 7969732107153134878732) (lf 16040681643) (lf 16040681643))) (node (node (lf 1433739) (lf 94567060275244) (lf 1433739) (lf 1433739)) (node (lf 97318457409680) (lf 8412697168098940895260) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232641372183) (lf 14496473176) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 8191327227616722354196) (lf 7986798679) (lf 7986798679))) (node (node (lf 48930482233367) (lf 126450682888203) (lf 48930482233367) (lf 48930482233367)) (node (lf 4094124077) (lf 837769590544482358) (lf 4094124077) (lf 4094124077)) (node (lf 15101305045) (lf 12349259798) (lf 15101305045) (lf 15101305045)) (node (lf 3195157) (lf 7674701306558673305632) (lf 3195157) (lf 3195157))) (node (node (lf 10671579287) (lf 954857684640038936) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768159698950) (lf 9150503897146556252218) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859779) (lf 13154844740) (lf 1859779) (lf 1859779)) (node (lf 3391821) (lf 999913478834339920) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074183301) (lf 100064886702104) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 8043600157037493141532) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436448841) (lf 8412670172889455689804) (lf 5436448841) (lf 5436448841)) (node (lf 1941677) (lf 8191147079233580695564) (lf 1941677) (lf 1941677))) (node (node (lf 11879456909) (lf 837769595577647158) (lf 11879456909) (lf 11879456909)) (node (lf 12013838485) (lf 8486322023603420708908) (lf 12013838485) (lf 12013838485)) (node (lf 66526426882073) (lf 792723702222815268) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775456441) (lf 7969885235038023893014) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120409073868947) (lf 116554004594699) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015844126878) (lf 1026920777310011446) (lf 105015844126878) (lf 105015844126878)) (node (lf 1008928926708908190) (lf 111061009776666) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522845) (lf 828759099465662500) (lf 3522845) (lf 3522845))) (node (node (lf 87046201075363972919787536) (lf 954865381221548056) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12175256455500754599946) (lf 119852807815232) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1062977070778040516) (lf 118760409858116) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3391835) (lf 1044953874765119568) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1155211) (lf 123151744958475) (lf 1155211) (lf 1155211)) (node (lf 130304007577741) (lf 981870486714056732) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151123) (lf 1026937269984608340) (lf 5839151123) (lf 5839151123)) (node (lf 202317522370608) (lf 1044943974596919308) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 12013723795) (lf 102260353220619) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 1035922479140831276) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 87970325725196) (lf 1794139) (lf 1794139)) (node (lf 1711431637323710524) (lf 7010528444612839030810) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 85835946946058649289785356) (lf 136347495612427) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15235326147) (lf 8043735279319965663286) (lf 15235326147) (lf 15235326147)) (node (lf 12986944727638820388896) (lf 93469494558756) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3391789) (lf 127555698245674) (lf 3391789) (lf 3391789))) (node (node (lf 12013838499) (lf 116553870278680) (lf 12013838499) (lf 12013838499)) (node (lf 51132458639373) (lf 1035944469373550656) (lf 51132458639373) (lf 51132458639373)) (node (lf 135805726957799) (lf 122060286967896) (lf 135805726957799) (lf 135805726957799)) (lf 3424613))) (node (node (node (lf 6346382602072256233604) (lf 85770967253020) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 8265060165114212745244) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530389) (lf 1026943867054456918) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023603) (lf 6124994653782087483412) (lf 2023603) (lf 2023603))) (node (node (lf 14295408773) (lf 119856096297024) (lf 14295408773) (lf 14295408773)) (node (lf 34638710399027) (lf 8265096202707324796972) (lf 34638710399027) (lf 34638710399027)) (node (lf 999919527894007962) (lf 91269397528596) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3449251) (lf 7674755346455666966554) (lf 3449251) (lf 3449251))) (node (node (lf 990879889489084564) (lf 774704900767711256) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125908377182403) (lf 981886979388473402) (lf 125908377182403) (lf 125908377182403)) (node (lf 9445746397716005191888) (lf 15570616358) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3408193) (lf 7969849220534656024624) (lf 3408193) (lf 3408193))) (node (node (lf 15369281669) (lf 1035944469373550616) (lf 15369281669) (lf 15369281669)) (node (lf 114912724033677) (lf 1117019159478976576) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266164902) (lf 6272586616372495335436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p37936 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14410b421380a2084a108c051042108560288214846b018c11a500980c6402208cc04f0231020602f808080ff017c03f408580be0212089c04f02253f960308fe4828701840a1414180c205020a3c061028d0e9602983a4874f014c1d3502f86c240ba7ebc0511fad06ee3a281baa27719043734111809e044289cc0d5022b013c08a51378b3e00aa89ac3ff08991d8e3fb8762a26702f40e251318ae644be2bd86e68753014c1d4512d833a151a3acc63f04cd1cce3ac8732a2570314226512996520cb459d51278a622c1a3cdc77b0f3543fe13f90ff067d4496065811b021542d603081a32169448e13e829ea2430664057511f83b6080288ec0970136151a88dc4350c011c5e2998b7c81231c5c04851198872151a85ac0c7085602ba037d0b500dd445e51a832f1489445614082a2a227026c05682a2a2231a2419e479990221e62887c06304f602ba884c09b039542a604890a9021906460c880592211443604d80ad053d442e41286eaa213033c16890c0a20f026c1515105851a0cfa38dc71b0121440e24484dc8e231c4404847fd902e1ff433c4b27865e2c9a880c55312a9425605480a3212943fe04b82a2a1fb025c05482a2a1f70cc446b47cb81aa0b123adc7cb0eb543e605684508f271dec3c950f7817e0a8a85ad0b501211c4e3898090a1eb437c1a650a583b64292879c50308b614b427250f18342427a877d0d521db086c3a88808a1ab1a2486a50eb86460a441a650e9863a0cb41a350e7904a1dce40b8772a1cb1c9c3a247598fda1d62871c289067d438605f825b053542e602f80bf04b642e286fc8050f0143760f782c8a1b709f410750d98d62435e36f8803102e20523a8c7f70ea11ace34484590996141435947038e061ec286ac6910d61434e41287bf902e1efa868c297068d422686487718ee2208c8444805900e201238cc7190121433e07482c4a19b1eec3eb882a8f57205c3d5507b868e41ec3b850cb8d3614c437750c9854e0cc4183508fa11e2c52863c42d015d42860d0833ea137013c0d2909a8eab088c04890a10ea9431605580ad067d1d1e3ff8746a18706941708117809e045a860c049012242a408750bf90461dc2385c8110e1542f641086eea0171a2484188218dbe402c41050bb9fd21f6a85cc03b00fd42de048806d216b1c4440787088e2b1c5404850b381220e7438a878f8ffe1e3a858c353093e0e7a857c0cf214d42b603290ab884e02ba853d0a701211c9e3ff8726a1531c9c3ff8714a14f1c5c81e810a8e47203c39150a58512014416f820ea1471fb43995091812e42423c6c80f0f1942864088712a13f09fc19f509d8e8206f20a2c06102891d260cd833e8223035408847298e521fb43a4474b8e861c7e408871e8df71bec3a5509b85c2044284cc0bf053d052603080dd0291425e0288289212b076c107509380a20a240ed82108feb197c380c7010fe9424604c833e9fd71a443768feb0d5d423e2998b0c9fdb01840a4433d8d223fb219dc33d01520cea3b7c52509191c16382876ea11b07940f386868d6711cc3d886b30e071c0c405508b8a1e06c42ac50898efa0d22843c0730825421609581628e0f2004383882121071a4437746ff900a1bfc3c08346a0df0aa4162455b8dbe156c8378814a1031a9c17c86cea0ff06e44d3507da06200aa83dc7070ef941e63be8707104241d283bc1dd0076080283ac69d0ddd41ce3be876990461da2838c5570f5641be40b87d0a0db02b41a0506b8886155a834c51b0dcd419e08482d6a0cb1ce43d6c8070f591ef63de88230e691cbe381872ea0c71f143eb8776a0c3208c3de505f8dfe1db416b47a98f521ed641187b4a0bb14a403981c30301416e35184b90212129282cc5250c820e04204505789aa1bc436550558c7a146c1e48408a0a71bac32e90519042208c3f7504f8d5e41362ab8453900a201c3e944498892026c229504b8d3a0cbc16a50498d1a12bc22b8470a08f004c013838a83bf077c0ee831aa0370d8480d50458de2183a821c09b0156071a820c3af1b990e8602983a0a07f1e4481ec7ed0e5140ee2ed85e50d0d40e615582c2a06f0284053802aa06b18bc34585af20671b7c3ef8807103140c60ef81e10d0d40be029842f074140b606d846aa0571484207502981aa04020e6c521082507260e680970391409e32286e6a04b15b4811c42b08a1408630786090d4a1a1a80fc0c3054540761408652a037019421783cea03315f42ba86e6a02f15ac2b186e68a8301941ad90168747014c1ac83a28a7b1504055853ca02f0fb421383cea02b10a41d050138dbe0d1c40a88170efd40460ff81f70055403e322900d8a521b9a805c823102540260f18234a00f1a2435885a9200b200c3eec8170fb9400e2838639200309147ffc6df0ec61fdc40d4ffd8c8a3fee29086e69ff31a1433e819f03420bc27fbc0790dc61b8422381c3082601040c24ff58d0a03e41624ff38a0613927f8c0db01ca05fa7f7c6890d2218043238fed8d621bb47f5c8011fd3208c4104fe78d121a5425f86b29fcb03940a14fe38d0219f42fe85f70516083a7f0c6890d2e1aca7efc46308ca00aa7eec633052a19927edc2a706563f6618e83049faf078c14182169fab140c2968fd388b6138a7e8c6310a1a0f827e7c2950c660912357c6890d5d3f3621f844318a9) (ReplayFast.packedGroup 6 0x14ac8fc88250dde48a490088e4a45314ac34891f9104a1bbc19486eb0c8e0aac18b84f3062a48a411688b8a45318b431b8975244f164c3115225879224e2911c32902760c5c15888d3065e24128fcc5390a761b6c28b805900ae1cdc3b981671122487c472813b23f1487e02c805b061248061968904a3f320cc02a82ab062e0c6c14280af23be41740c0893900e218e445c47d386520c5a0b0d2011296130c07487d301d20584900894b0986486c903896700ba015c2ab852b23f2200c39b87730f121eac2398677243e1b6c1f389392443146c1e484f6a43f016402b805b02ce0c2c44888e5241b147490651f9a40247e44a5521d8e7a206290dc45508e6256c3d5853124331f442ab5201a40203f44489217836221a2906c13b09f148060b0869110d213442af845388a61aba0b0c16109a221a20b0d20112961a44357880310161f540b0920d24290586900894b0e6e03a402c80570aa6058490ac0fd1121484e2cb802aa423259c273c52f09cd483e02c805d08aa11842748966a40303a426192072402259a906d08b10d1482e3d8920990161aba903c05900ba46c422c92058f82480e3d68472a40303a4261869123ea10ec3d5847906da110482a8938a3ff1abc07486911066015440188010f563fa423986ef08aa0ca427e831701b20adc1e6802aa3fb15648fdc53112b547e626186b4a3ef0a1419f51f590061aba3e9c7d10fa61eac40284730cde1aba8f9c2970cc947c622091ef8c620f9a8f6c59300fa1b84116862904d237fc1e381fd03ea04dc01551eb81f6124a8f4c5970b2a00aa8dcc50f2371479e261847308e203a41b691e5830a104c0d5843b0abd478e23084f6a36314148d851e1a1be0d228efc1c3038202ba8eec0fd0591476e14a8248a3b30c8c48251d78c5a1b9a8e9c05900ba140428b851f23a5475602c805d0a4e14748e9c9672362252a8e8c3290691473e1168624a39b0f244b351cb8a3646ec49c51c98f8a13a286bd0d70d5d471e1168314a38b08b48e1c2ab062946ee02e80572375470628691bf8c7a24e28dec1f1049546ee22083e6a373016402b8325036a05928dbd0f30f8246d640286aea3670a9c198830ca363116427451af80be02f405751ad8a3613f281fc35907411c8e01e8080883f012424f841f207e043a035c02d009202c403587ed0e461c22035c15500d546ae2cc8622a35302cc1eb803100dd469e2918184a34b145c2908143002602028d1c19f01ba05028d0c6450821467e2788fe48b0f026c2cc91328b03161c3718580a33b038c1558140a337064c168810aa333035c0cb81690281465e10082ad058945461ac9150a2ab18ec8aa51958282051407284f6a32715dc373519181aa463e0d28112a31b06a42a2518b818e0a7a89bc5a1226d462621585448bd317a42f78686a30f0354089518580be060a8c1c5270dcd460613f82a086cb0d941b18686a2ff40640e4517d902a0e2a8bdc45909c545e615482c2a2ef031c15151758c7a18a2839d073068d45ce2c985bea243013c8905171815207128b7c0c3089945b606181c522d702a480f51698a4a1b9a8b3c33f22cb0d048b1c2b10635458608080d90585457e32987438b3218a2385c1bd00da1c2c3a1515d902a0e3a8adc5110dbd456621c9132a2af10d41d351558b2618a2386c7210e19454e2cc85fca2a310d41d0514f8a4a123a8a6c6c905f5452e15d8686a29316ec8a3c6c90c1d100613086e682f703040bd84010101451685f8812a2870d641c5514180520e3289fc6c909b544f68188200a1cb154424c81bd21ca043284ec711213944ce1468652a24b0aac18d43a3886e0e8a1cec34f073942c631f8264822306940884fd18f0e1b7a7e7c62f0f3d208e31e86e6903f16ec1c7481d81820ffc041481b818a071a40bc6df0f0e0d2240ac35f06ba1a1a408c03b04c2101c041480f851a0d02403c8190faa155a3ffc0c508951fde364860c85eb05d489942ed85da19fc17a406f80ae01ba0c8c2770321107e20f90b08fdb062489245ab8d1616aa2d6c68b0b59088e02d8222825b0164096412f80b204ba1cec04d073901ae02b806a877b01741de439b809a0e6a1cfc04d073d081e0258206821f0124087410d80920432085c04902150eee02e83ba80db015c03647eb88823f4223ac68d08e911e6346847888ef1a3423b44738d1a11ca1dfc05d077d1ac634486b08d6b1a2435a44718d1a11c23f4c3231f9d16be34585ae8b4f1a2c2d345a98d1616a23efc8070fd11ee640387b88edb201c3b6474f900e1d3a396c8070e591f5e40387de8f3f205c40a4789902e1e7a3afc8170ebd1cde40b87368df31ffc37c47218ffe1c82388c80f0e211bd640786f48f0f1e243c347798f121de23b3c7890ecd1d4e3c487528e7f1e2439f47318f121cc23eac7d70fa91f163eb87c48f771f5c3dd47b18fae1ec23d2c7d70f491e5e3eb87968e7b1f5c39e47e78fee1faa3d1c7f70f451e563fb87948fc31fdc3f04679904619e23e6c8230fcd1dee3bd87cc8f931fb43e446f790221bda36fc81f0dbd206640e86de902b205436f481390261b7a3fdc81b0dbd1bf640c86de8cf31fec33c400d8dfa003237cc6f900191bde37b800c8deb1bd400650db80a2436a80ac053202940960629024879f01941e7408780be021a041c05f0105083e028820e842f)) (q (ReplayFast.packedGroup 6 0x493c4b7850b0d1a22e492b89750c6e24141918295088649863fd925f8e02199292bc91f1f76252c927896f11720f8c31d925700ae016c221863305261994123875f0fe1399602e80571cca0ffc2218fb8a4bb0304041525b807a0fdc92cc35b0715495e0f792570b26170292bc1ef02c225ec16592558d8a1b9a927c91f1f76252c1f1816112f61bc492786e6a4a71a0c2e252518f622062927c91f1f76252c1f1805d2472015c316863d12720dc41f4924d8f421eb4824895aa497160c213912aa49347643fd52398a2224e431e921b82c225ec908c6f10dcd47968ec88b8a3ab0dd48e9d24712e941ae264886887c714041f1896f23a6148428b85230f8224e44b388910f5a0dc422c91cb08ed0f8e280805900ba015c260906b236247544b388910a3624e421e837107c61e843d68479239703ac434506b8a02017402b87c30f4641ac4b3851b127210f41b883e2a0d71efc3e884c10a0214bc8354fbb80b2017402b8e7112ce3eec28085250a3e24e44b7843d09ce1f0c3d191ee9f7739c44b3805d00ae12542478455241e256c3e087bf0d3614cc3dc87d1239612948f2896f0a7a140c2ab8fbb1cea10f41fb8938a3cb19f40b0897b0de21b3c0b0897b10d2042417c88d2a39712f44344e718a321184247416182c220ce40190d487cb04ec89241618f7e1e24419897500b2017431781610a02474c4b791cb2421058641989750c5e1efc3c487dd02c21a44356805d00ae0f944b791e51296483c249848f06da12ac3f585a70d5e24e42c588090c7a1c0448f860508861974323862307ee0fb473851e5906625d431787bf0f120584348868900b2017428584c323621e7c8dd86af12ce476449c880b079222e431e87d523ce0db482a91e5087622442ab855f0a56055c90d84f6a3cf1eac3ee85a70ce611c21f2c83312ea18bc3c4816100ba015c8f3893907ca252c91ac51124470ddc1f443e58f7e1e2402e8057241e124c1b683e5243f10fc48f51e7906625d431787bf0fba058402c805d0c7a479c4a5920f09260db42d3895b0b1619cc8fc8967079218a431184f7050e14e4329520f80b2017422a846112ce256c8fcc53309d5479e41989750c7a1efc02c805d2362259c1e49239106625d4348805d0f7e01648d8896712b612c435788011fd2115c31787ab0ee61f7402d84710b4e1b74289858b0cea2244311830b0c8e239491186ec906705848fc880310021d7c3b987ab0f7e3fa48f3896f23a618ec90f8939106649244b3920f1296164c91583c908aa4554311895b050e194c258842d08e20db482a520fa41e48d2924c05900ba46c4274894b08aa48d2923c63b0dcd20ce31d91d310661b9a922c461092520ce36e805900b6241492288b9106623948f6c32d061120ce419805500b2015c02d91ed045a22448aa85092399491636c86dd00ae016c8ed521fa3f2200c31d87bf23ce25bc8e9877302c2491436e85070a2a14444b388911296118490f848f11ca04ec373857b02fd49168fc880502c21a2431886fd120a0c8c18e9245117148fe0fd82c8a3cf47e440187bf0f12058491e894b23ce24e4318850b2375479e91f836d00ba47e440187bf00b205843c4923d129646c44b3850b0c76130c40587d50a36479c8ec88b923ca2244190924591ca07ec921c2ab0591479603e91e4a3cf47e440187bf02c21e2491e894b0a161a243cf91e70c6622e28f3c05d23f2200c3df805902c21e2491e894b2362259c28d850b0c76202c3ea87ab0ee61cdc02d9245112201f492191e711ca19dc18552458a16016402b921702c948fe02e91f910061efc02c81610f1248f44a591b112ce142c31d84c310023fa43d5847108aa48fc9158938a487146c03e813b030548ae28d86910b260f2427b922b0c45490632386eaa47f47e4401878900ba1faa91ec05900ba015c91b920f09ce259c28c849306da0e0448f8939087a0f8a91bc5010a0614344b3893908c248d61c08492a457191c29586eaa3f31a4448f91f90d5d47fe34085c10b7e010c1ae838aa3f312ec4ad41df85520b1a0b0c1610dba47e44b3922b129614442898939112247fc91b84550d0211a4233923512ea19040ef923b90061ad20efc0e9106601543b987ab243e11d4472836d0276171401f81df005548d691b845523fe48ac4a580e9246a200c3d5847524730dd448f523782c248ac4a58513112247e44b385010dba48d440188010ee63fa490f88e50276488c27c852b210548d635a91ffa45647fc4a5522b8d2203f435888912456200a919c3810b8948ae0b086dd00ae03a402c873702be24140d78868a3f30584284850524550586074805900ae058436d923302ce47e2919c7392017201486a416182c2402c905c891064a24128ffc4cb10d105860b0896701d21a2402c805d00ae204c40c90610e7a46c40b3922aa3f32244805c16112ce03a407e894b10d2132c9034161a41647e40b0896f0a2e03a4348900b246623944828325112204ec07e80f909f2252c434852b099647fa919c31d120948c6155922f845a0c6a805c68910321cf428b868900b2015c4098167217e224490f88e5244604ec805852b09f148b640286b0a4572244914c0fd1295482e0748691241547e6074869123f2482e22a84611296256c258920b08e547e60b0896f0a2e03a48fc84f7240318c491251f98d22) (q (ReplayFast.packedGroup 6 0x4972765c0e31fd9396602490a892f7010c01549758b3625be354868692cf067c06e811892b710bc72c42a58652088418a425f84be02fc041429d854a026414e494b8a5201f40c249399fd21baa482ca4b064a2dea472c58d0b51234e22b84ad08e522e62ea87cd0fb5157622b855c91231564434c7d51055157625690cb08e61eb441343e38de2147c37343918a3e12320b0c0d70281040e469839107c622e439e80570206224402c816502ce058490b896e82c3040c448816112f613548e5894a872322e41c8894b0d1a157446988188abb0e444a583e30db622e4081889100b2015c255886912b603ac22b816720ca11ca1c8c8b9020622440b0897b00b2015c1c886db07c612ac26a896f12b621a429881b12116059439b87d0872322e446988190aba1d943bb83909173040c448816112f6144c287894b12de13541f1439191a6016402b805b0d161a34335897512960c2c2c988e505560e440f781fb049622e21c8c2c90b8a12241c848d38206482a2aec103112218b431d863d12ea24e43458515103218fc19388b887e3148c908410382060f8a1f3c6352445040e1f38967120a12ac0b0897b00b201741f8896f09aa21a44ad894b0d36115c29991b10f821f143dc882b094a1bbc081810906520cb446988e50d4e0ac417c82f087e312ac02c805d0a0614bc27387bf0fa23e142ac43e782c225ec02c805d00ae14741f3855d0dce1bc44b7890507c612ac81a88e502763b2c4a5850b1dc2060470281ab07e21f448fe4ecb82c225ec28e855d0dce1bc44b7890507c640d4472813b0d8e016423084f909fa21a4218854503720674765503580b2016c18e832d06121dcc3bf83491f0b06e44344e65845a37fa48fc28506811576732863f0ab91e9e230848c8abb22e48ec868b0c5a0f9c31e89390f4e1d9c2ae86de8f4f22e4316805700b6092414a89048abb144491443e78a3a0f9c36c87a712de143428591c11272252c7388461246e12ac2498975120a247c434895b06da110c0dc869b0a62414c2ae86470fa21f741e485a70b16188a3d3c3e70a3a05844bd86f11f761b9c4a58511237d0f9e28e805900b60f9c37387a7120a060c0c2813b035623943b8c31d065a1dc418443e79f0a0f9a7ddc4d51ce10f9e316805d00ae18f449c921f07cd3e1631687a30c7625d431f868b249222e23d3c51d02c225ec02c805b0de225bc4828f85117201f449c863123761e7485f87a7027623947dcc31d23d93e160b0897b120a1bc44b7805700b618cc8ec829504921d743b2876720c21e9436f868b0d1a25d491e894a9dc314740b787a780b2017402d87a7079218f427e84fb1dc21a0431182870872194a3d3c54900b2017402b89390c6211041f387a50f4e206465c8cb7084e030422747a7a3ca241418e923111c90fc63c49201237648921f1c16112f6247c1f880e907c61bc44b787a71296142c2608f850fa21eac239845712b53e160b0897b07c61bc44b787a71296142c48f84c1088647ec2ab4e5986c20ea23d3c91f02c225ec1f186f112de110c3718391091a1184907896712b61efc281852f096a48621f1c3f101d2247c02c805d00ae39644b787a70a020f8c4a585250a4e146449c889112ce10f427387c30f8e1e8c39f83e70db6059a3d3c39102c225ec3d388b91f0a252c246867d0d961b9c32186089f0b39644b787a711720e4448f84c10dce19143218939089225d41b9843f1f651e9e8ec83911f0a252c3d391d29f0b476472c896f07e203a448f863323aa3e12732c63b12e9396672c88b923b239927b7c6430dcd396648f8e591cdb18fc3734e65923e39641c883f101d239944ba87a71cda252a3d3c48d241e1f0c3b187a69cdb18dc345923906ea494483584789ccb247c9238e598a3e0f8c4a5439187e205844bd83911cb222e43228e651296122c908896f072239944a5838112ea396445c836d07e2247c02c8057120a110c7b78fb90a1e224403e88690372133c70c8e6d1c12065c06281ca9f7318bc3458645103240d43cf873d03de1fc48dc866511220a3c03e826a9edf0c9490a4e658722396445c864507e203a448f8f6f12de142c2609207239a39927b7c3e3243539661f883911cb2252c31991d91edd3ec61fa86e69edf0db448f906b123e0fc407483e31f0a25bc34692391edd3e16346850b09823dbe92884789cb305844bd848b07023e144ba868b0c6e03f444888230de225bc482850f243a46e23d3c63700ae016c8de439187e224e41c887a70a2a48523d3c3f112720e44318848b06da017402b83e90f4e1cfc72c88b90c7e3dba72cc0e900b2015c72c8f85864e48527b7c6e702c225ec378896f120a46e490a4e5982ce48521c8c93906da247c02e805712961444926863107d10e261c4801707210fc61f8891f1f76252c927896f0982015c72c925b088639b41f684489cb30fc448f8fbb1296493c4b784c100ba399449c843d08923ee21f8c91f1f76252c927896f24ae13041f1805d00b639641b8893907e23db48d082511f0a0a5c48243f1923e3eec4a583e3249e25bc26092571cb20dd44ba863b08860dc449c805707e2104c213890508a203140c28e19036a22421f8c3f102c225ec02d8f6f04aa1b9c2e386c50595396648f8fbb1296493c4b784c100ba015c7d88e5908863ecc931c3f10891495e48f8fbb1296) (ReplayFast.packedGroup 6 0x110c88192c31a191e463c8878f207a1c54001810ca207152498d84432206029c04a8451058235a298dc0a7012a110c2288da4a207029c04a845122054c662c885c0a62f1494989c019001e403408053058f2e202a881c443108a440c9828dd6a623173c3298ddca207110c0f788452206376c9888d9526264c56307860d0b221712989c0a5012a183c321829ea623014410c8d788bff16342d345fb8bfe19ec2fd481f803a003c40f470d82aa1c32987c5b70dcd4c3634886eaa6170f243115305899a133c43552f989e6150a96fc64500fa104a96ac84509b54b3e1a08db29adb14643734d2f80a235f46b682191b31337666e8cfb19b2053c67c4cdd99ba337c0a88d2e99bb05540a68cdca58b028c04a81cb25c51c36036870d01dd2116051809525be211498286c925aa4b3c0e592c50756367c24492e325f14b1636492c4a59f4b14052809500a2007400783ab1ae6367c1c785bb05464b3a96ac0a3012a072c42293050d924b546a653098f561f44983c50b0ab14c1605180a70a8a378a981c04f1a594c0602983991b9949de31b9276a5ff014c97ecd090756341a97dc3751b3d4b8631790a8908b21149708ddea5f3110c42e52e788ae11c2785c6a705f24b2a422d2df01460254029804f039621146928d17075e4b52422d2df014602540e5884510ba15549708d58908b028c04a81cb108a0294973811d023e33ec1608d4704320a8c6a54845a5be028c04a8051009e072c4228d1b023e3522422c095014a0a8c05181cb00a2211442e8555052e3c2a97bc29706994bd614b88f6a5e7014c02883af1aed245e48b84ad0982244a48bc917095e254a978c2191b2d4bbe68e811d1a014bb697692ef12a6133c48952ef897212f448b52ed90ba212425a8854a5d7014c0278ddf1a56126c6e552e98936244a973c0a7014615146d452e59b4e047c68f52dfa5c24b7a971cd4d1a06013c394c11b1a3d043e1038729021d4b8605380a30a894b7e053809508a237627dbcd2b1f6e35627e5c0a3012a072a7dbc11b1a213d5e7ab8fb70b9e3f2a96ec32f20ea4b6e1a392d98f0e20b296bc51d027605fa96ac917109206e447452c9a5920e3a969c0a5012a0a8a968c51d0dcd219e433884907322152967cd6304323632966c64303f6494c16152cb80a2013c15482f2a593014c02892c78b2217f2962c0531b414b0e053809508a14b0630f86210bed4afe340868503d94af61588316a577067c08952b9886e0ea2884c0ab22114ade32787578b3217da13ac3f703a30d6c1e7402f805e09d40e8823d0df21d5c11152b589e23fb2959d08d041d4ac603f900d010504be270812e86d30da434352af812a024c1ad804100554ab61c3803f0b894aae0dc92a9a3c21ad2953c7ad0f014a960c091a701ae3fb2951d1df25394a860288211004202ba94fc8030fba169a3dec7bd02c94a6e31a929aa53b148c2c2529b86e6169a94cc19b20d54a5e317850b09824a561ba91e68abb142c2ae52938fe21992948c3c908214a3e3d287e2a4b317042df804324b14a363fd87a307d54a2e37186e10786103a944c2af01ee0b22943c64500fa099a942c637064607c4148824ca3cb0cbc8f25283807a021a3a1c06500c61d0a940c0e9059549fe147865ea4fb1f5c3f9527b9ebe392411d8f78a4f3144c0758ea0a4ef07c42d75275887e1972939c06500c2147427d48078882201a938c685058942a68548558a4df3fa437647b18f6211c2936c529081d49ae329862aa4d3191c37652678a123a1286cc6df0ef24322743c6911d0937b602f80630e0b190c3824de79bce3a1c1818deca0cf017c030852701fa060a79cc68906620cf26f6c05f00c237b47434f378142027403280610a8a13ea746c6971d0b1a2486c4de780c63a146f3814f02a23a326f3ce8500be018c6f3814d1c2137ee0f88dfa9daf1bf4756c8050d6937ee0318dfb1d5a0c0c6b24ead9e723ab41688f369dab11642394ec780ca018428c8e7c8d471a8c8334ea188ae12cc23947a98a261a8c08484b301d612943d484729bf7017c03180611bf63b5411d8ed69cfb118427e4dfd8dca06026f6cdfd05a239f475081551bd93a0e2ec86869bfb017c0308ec71d0605546fe52658ff61c0432e47f58fea1fea92bc7fb0fc2169a742c05f00c601846ff8ec902aa3a12928c267249f027c04982a28e0b07ec13442d785ae1c14358524d8ff61c04330505f8d060b22743c05f00c237a66f48e869d1f1a5c9264de99bd23a3c0a88e149d9b417c4134e879d0e3b32926c2d70d5e1c16382880ca493114420752478a5e139291ec70308e548e600f809d023148de38087faa407480c37e5229a4a211c2743ce8702aa380a6f4c14d029e37a270cc1511c31489614181e30421488e13e921a83d700f404141e983d207ac343521f8f7e1f442ac521b83b6084290cc545012e113a37ac04b039e1bd290bc5510aaa376290ac1a106220502907c6990dd93ec62908fb0a41710dc1d3520784f6093c900c1dd046947f601389751fbe04028fdc62f11c947b62d790050d6147961918348926b010c8ae490ba3ca242c1ba8934a3cb0ddc1b88918a3b30c8c14a9012a3ab197c8e9c7011011473686984e4a39718ac31e83cea3831e6c00651bf84fe0d02854c7d5103141ae0318285015d40d631e86249f0b0a241074ee18806)))) (q (q (ReplayFast.packedGroup 6 0x344c6e1893d02020dd41b8852312ae44ec4954d11809e348c1d58d271a2234b2697c03702ee014c0288d771ae635d41d58d791afe34462b885770d9233e43734d078aee15c43734d018032003c24381010a46137267cc0a7012a33e267ec5910b7d17463ca886b10121ad214cc49f10a900de0bb800f003a00dc1c584890ba200bc0278cf7093e24ac0538095089a10fc6864037853205dc01b8cfc99ff1c043c3865f0db60d1a01bc489006d33f66898d070b7633f40288cff04324b4c6804d078532344c8a381768ba3174414c8177003a003c244838b006f00dc36384d892a71c0c35a49478c920cbc90748ab8dce1b1c26e429991560a640bb80a7012a11440eb9192922f15e496148ab82ee22ac2448d02915700bc14c81770a5636ac68189171156161436184d891573d4445586e6922f0074007838b006e15ec455c6c309b90a660bb84850dc6251c68142799b420eb46cf41778532007400c800f02ee1484291851f071609e40808d0e85a71a5435742798032003c08080531a120eb4683417782ee4bb4687417785321b940bb80a7012a112c371931682ef0a640178d11115605dc13c88ab02ee0b4c48b83af092e0eb449e848b1b7905de051809502ee071a455c019001e148c28f8100853300bc02892d305321be468888ab1b2e35ec16082191ad522ae4a986fb0a56125c45592ec92a7014c295804f1b8e37246928dcd0a9e12644a988ab8afe1b144ae856189a6215214cc053009e0a646d08d1f1b4e0eb46cf81d70ac24b0a14cd2c325a600bc053809500a6013c4558d971b9234a42108195093e34bc2268d871062327c0288d7b009e34a40298dc9008e1b9c80c86c511ee355c4ae8299068a0b3c7f54d2f9bc222ae0178d2f25a622ac6cd8ddd092e4bd26eec0531b9922ae029804f11563644692849925e922ae04a80a7089a125c1d688ab25ea363a6c3c645083922ae21d81d705820ffc13588ab0dce1b144ae88f71fba474c86a4d2fa5a600bc029804f1a02342467b849f25e9344602991031a11158680c85608df737841d78dda85a7013c6ab8dd71a52154c24f895284f314ac029804f1aa6372490b8d250932254a0ebc0a7012a09e2017c02f03ae014c16986f91a221bec1608d6725a613ca688c6f91a220b046b580511af64b4c9784d118df201441d78d79058235a49698d0b8432365264ec70721a9251e00e800f1a15249e290838a8df3014c2b1cda11b4e0ebc6d24561a63e3532169c0a7012a0b4c22643bb9b9a0eb46e142d385a6075c01783bb0ad6158c41144f38432364220ec8f7052a22aa1ddc0a7014a02540298ddf1b52372c97583af075a37646e082c1083a0eec370917711ee11346cc83ff052a09ac455441d803a003c1fd848b07150eee0298dcb1bbe0eb46e083af1bb2029c04a86e704f30ff4226402f85a600bc2b880d38aee029c04a8823089900de2448036805f075c0178da905824b4c697402f83ae0b4c06985610ace00bc1d5801d001e09e46888d9e806f00dc98942798dce00dc6e186c9020b18ec307403789123d42017c2d30ace15843738da51bb61b2466c80d303ae36946ed86f9091236f41a7804f1a4e01446bc8095008e003c13c84df01fa0b040408d6919e200dc0e78057020a37442798d410c26186c0678ddd005e361a082c057069e011c20e83d7109a24ac1dd81052381241e6e883d719e1224e09d92bc8df31b2426c45cb9216249c1b9894681a7014c6e380d300a609e46e5441b8a0a3b5213cc0a70146151a069c0531b42373436482d31b9615a46a980b9009e34940c480511aee3274023903d04f2257434890d5100620047f486ef0dd609dc168841b21821c5400480d101a61d1c3fe85cb040d09e62558053009e34940288d7703ae36841698dcb0ad2354c0c480b91b9a1b247a984d904f2241c0d780fd112509e6029804f1a4a12ac0288d7703ae36841698dcb0ad2354c0c480b91b9a1b247a984d9091236e434a86af10023fa43da84a308ba014c0288d770df209e437546f980a6013c692810503ae014c6e5903d01721bac20d86f8a07b014c02e80591b8a13cc69e46f980a6013c692818900a235dc6d080470e2a0b046b38037039e1be27a9c047105e21ac42a869521aa20047f487b50dde1bac251827705a2106c22f90a69ea30074007838f0c820e2a688c4891a170e3c1c58641262533e62268cd98c82183a64cc01d001e0e3c89d838a85a74b5405380a305a615146ef49398d5e24e4400497785824c52169d03d108a0b4a37dc05300a23d4c9798f5083af075c2e8c0531a111736738854685a72174269897083af34440eb884525da136c68741d780a233fc0278cf71a06029c023931b19f6062498f8d0f0aca343497f8d13082e0eac05c86c905a60e6424e84a103ae17341aa805700ba016466c8d0b19f213cc13a45cd80a233fc052809504da0a8c680435583121c6437d835483af343c68186c900a233fc64c81cf03ae075467e87db100216ec2d586af12ed0d5610382cd05f507560eb81d50cf10b4e0288cff009e33dc64c80471062257416782d304ee0b4438a90c10f1e002c06880d3073e17442e6932085a7326419e42cf8b9e09e438a878f073e002c1ab835521820b4c16793218d5e19e4400531f823e4c7624d8854a63715a42b691039a1e0ebc686503d8a92) (q (ReplayFast.packedGroup 6 0x4b8c00d80a3012a1be4036849f1b5215a40e546f9805e03a42c292e30036367c1d589171b491066007930f071901b62c2802f01d24b8c48b8da525021614017841919d2015c37c80511ae612ac07492e30356006c0518095008e007400784171b5602d42dd881f071a0f4496281c50ad213540a58da911ee257403681950d6a1c2440687110f0e09b413b834a8833161401780e925c6028c04a84188df3161401780e925c6028c04a802d006a00cc6748d9f1ac6106620c88110dce15ec0e54585809e347c00d82990b0a1d1c6d286f900a2013c6d48569088621144b8877b119e0bb41948c9c8ef721144b8804f1a3e01446b982d1193916163a38da50036105c017804f1a3e032c0288d73014a028c0238d4d105e02e422185850e4e466c3f68d9d059a0d022c2c04f1a3e06240288d73008e00643a28715037a09dc139814b029a36742c28d828e8f029c04a84510e8e006c2bc856d1b4e36a424b88548e8f013c68f801b1a9a4c7c42a8da7093e15946d4472b814e025489a4419803a003c20284188e1b0fb422644a3812a007400780810716052c25146f783ae029c04a901908a117368988fca894711b40774419890a0e2a1dac51b081d05de34a84a30f76482201bc4431119006e029802f009e3494065801b02ee37241da8d530236062408687270e8a00dc20c8dc70ae21bdc05885cc8def15c42a48053009e34940c4811b037a05542e6cf5319d910662a48053009e34940c480cb0236043439387450e561dec05180950032003c05c81bd029605540a68ced1a7a020403f8143234a191426f86e70ace372c20c85368933016c0e986f6876b3f2c029804f1a4a032c0bb8dc9014a15e42b48dc71b9620c41da8053009e34940ca841900a235dc05280a304da02ec86082cd05a20d046d843b5a03e36420bbc053009e349408e8854803700bc029804f1a4a368401b83b51b8e006c6e4811d2082126425d83b11b9636e40bb85cc82a300b40a880ee8b9b04bc07480a701461b9c103c5cd1ea105de362886a825f0074007851f124d006e02983b51b8e00dc017804f1a4a032c6d0801d001e05dc084811b020e354c2b9857b0ad2372c38686e700361914321838d0c1e064200dc41900a2014c6bb80a5012a1e4c00d826d1a01006e428805100a635dc05280470036024438a90a30e8e081c6c2823505fa186c30a8dc51b9e04bc3748d3d062236c2428c05300b601746c2861b1b891e4e052809500a602ec680420783a609cc10385c90c1a4c02386c57b0ae61b2426a879282ef12ac02983b5006e368401780e90e1a147c26a886b0d2a21442b38dcb0a6605dc42b836d2489214602983b51b8e1b9c31e884d887e2132386c4d90e1a1b2437885210f2732640c8470b82aa1c2a1dac3b51bb91c364288053003a003c426838b06e236e21dac02f00a6013c69280370f26354c08d80cb01d2029c04a844d07a214841da8dc9095e214424a83ff19da00b4058870c876b00bc029804f1a4a046c21d8da109561b242e883b48f27014c0278d250ada15e46e584991b911c3e2df83b38d02124a01bc037005d05de3579305076500de029804f1a4a028c04a92ed1b92136c42292c31b8e00dc0e58d52806f046c2a9885c805f029c04a802f08a200dc0298177084336846cf83ab1b4905de01b8191005e44fc0bb439f80a60bd66a88d550756354a0c8c053020b3734069cdc30756376a059ccf1075633aa017c03702ee00bc05280a300a6013c0238d2f01a6064476a80b31b72354c6928d090af244bc0ca8dc705ea10646768031016a0f6c80f8d9104da01bc32c823b1b9e18546c240b39daa013c0598d231aa2127c8978d87020a370a059c0b30af2356c36485771daa06de373852b19f102ce1a783ab0842029c05280a3008e06dc4428d55032a127c17a8cf1203e36540598793073e172498840b380ae09b4059871a8323034c01b817700a636846cf8d4d075615e46d240d39a5e00dc0bb802f00a606340698da11b3e10841d5834f1b4a15c40c8870f1ea633a2387c70f014e0254023801900ae02c4018871b04ee09cc2268d9d1b060f44036814b029e161690a8d388323014c6d0804f1a3e127c21080a7014a1e4c1cf85c90b9e194c6d640d3806e05dc01780531daa06446848dcd12ee06ac29580d300a633b46dc85851b8e1b841ed82c108264b4c477826b1b220a5445249778d9206ac2958f530b0a1b844bb4f538aee40f43734d01853e36420c8c177006e3b5401781910a5606ac3708585207a06340278f531a5a33d40588d00a07b029c04a840308993d4e0bb8f5309aa00bc29581ab006e3b5467c81909ea705dc017804f1ea6127c26c86c91a593d4e0bb80371b0e136276ac019001e15c428f8523020206da0c8c02f02ee00dc3738577110a127c0c84885809e348c150c3ab1a4d064601b8177005e34bc3738577036e1b1c210818d0956257447b86910d5e20243808ed5032207320dbd2ff1a19064634488f7106212ac0528095008e21540d781b7110a0b3c96f816f1fd60a8420e81911a6d3b563448831005e10840c681770956011c495843f0c62215432e81b7059d33e637086e519f21612680c05702ee00dc017849f1b0e108469784ab008e32846898dc31a020eac6ed85770dce18b44ae82cf0d6a474c32e4d878032003c36486f109aa) (ReplayFast.packedGroup 6 0x326c05b84ab00da006c01792c3110a349c98184430d924b4c4b88d1d01a602ec446815702b21ad4401865b0f3d034e981804f00a2346c00e800f071a16ec10c8d188177003402780b72586349c9698d1d088601f414988b0816f02dc006806d0036341c0eb8d10816f0034036801b110a4c0c3648419005e006c036800d110a4c0c364812f01d21b9c82282fb016716ec019c2a9059100662928492801b006c00680b7005e01b4019811b01a603a405d84d90a3e124c230810d073e15a400c83ab1b82127c0c8894f0756029c04a801d001e24ac1e78dbb07aa13840598d3b02d6020200cc569014e028c00e80191bb236f424f894f032224ac1e78dd109c20f5c6a080b302d6050a0c8c19119b244ba086c0bb087615e42bb85651ab206dc0e340d389b602ee36481bf01a500ce05b801b0066043426d4033801a02dc036801b006621ac36480d310aa159424f8de28067003405b84ab003600bc074805300a21ab442a886709b2127c250851f09261abc33e8681100218047f49240801b02dc255806d005e0db400680330d9202ec08d8206839f115423840bb816e003405d81ce840f17441db40bb80da00cc05b9149122e00340528051017635e20eac50508b211c20e7c0a7012a35540eb8d0708a100ce00680b70066071e6ed81bf922e356a019c0b70066152426d80330a9200bc08d801b021b0a644224033805e046c05b806d00360074007885d00661b0426a92c910cd00ce017811b10d602dc255801b00a6014442a803310cd011e317865c8067127c25085fb0c8e24e2006c02f038e046c426802f038e046c221882f0172062400d80a500a20f440ea81bf19ea35fc1fb8dd5008e366c006803321c235ba023c11b04da0432006c01b06a601446bf802f0236062405c844303aa33d44178417019602940238d9b21c235bc0e7800d0f360ef20eac02d0e1506fe05b806d0d9206fc1c084d8837f00bc0e3811b016e01b4364886b0d12110c42e882f0172062400d841706da12ac0658047003a003c1c7886108da21541cc8395093e128424e86af1006200440687dd0f0e0a7c0ea8033040e0b3c37a833d0e3a1d0413b80ef037e055c1a342cf80a20e5a103c12f00a208646718d7d080e081a0eac051008e357496981d51ac209b41aa429f83de18bc2d741c7816e01b40e38fcb227e356a0e3c1c7016e01b4097829f0af60b3c24c8cf5080e173224cc6c90dce10662db860e859f02dc2bd812f003a003c1c682cf083233d2167c095001e020c32185cc853f014400e800f1a92356c9698d4b053e0e342dd82191a8d0a7e66f83f71ab61b2421d860f20b213620e3c01b087602dc03681c7053e0b3c26a84991ab6128c82c860e894701446a4801d001e0e342dd856c8933121400e800f0af615a424c838d261e37546f183d5093e24aa24cc067087618f481542cf9f960b3a1facd7f1b3608646b742cf803a003c6ad86c9059e0e342db8498859f10ec82c84a2853f02dc03681c7090a0b3c1fa829f07021b9c3638fcb0947183c6ad429f859e0a7a24cc00f003a0e340338d5b0b764b4c6a3826b1a960904458843d11490fd600e800f07ea107631d838c859f006c03680b7038e02d402b84170956029c0288047003a152426a841d1ab635fc65085691bc6065424f895d059e379424c83cf09be187c29b8d8b0f9209cc048441d816e01b40e38485083a15ec24c8419803a106220ec0b7003601b40e3801d090a019c00784a3071a16dc2dd86e70ace4b4c20e8d588947071c1c090451f6110761358d4b093e10720e3c06700a20074007838b1ea2071c1f988ab0946207c24c8d490adb351c96982191a95128e7a8801d00ce071c007838b07e622ac6ad84998af63ec20e3cf51003a003c1c5843b0146025424c902b0a5213740e386c91ab5126600e800f07163d442074397a5a635c2086c0b90312032c023810d052e06fa19ec0b90312105c08690a7037e06f41688325068d0a7e21f8443126104363a287410e4e1c441cb810c840f159c373410b88d61a1a083c155029a382205dcd69203e342a05bc02f016e006c08e931c816f006c08380b7072e215205bc107005e02ec6ab80511af6006c37c882f031201446bd80cb014a025402387ed0e4a042c85380b9016202dc6eb8cf31b2e1cac6df834f006a12646c48251053d042e0288d7b04da4b4c6cb40bb820e006c017856d1bae0eac20b8dbf0dee1bec05d82070196011c08590a70e4a015c02e80010e3e33cc6e983f7094502ee05280bb0af9081e00d856d1bae0eac6df8fcb025e00bc07480a7014606546ef820706791bee0288d7b0df3029405182cd05a24b3a37bc0511af60294136857da03e365a2b6c1070036029c04a84510ada0a646ef4107803600bc07480a3012a046c6ab81071b7e0eac6eb81cb038a15f42ba856d092a377c24f893d06e20dd449589570b0b19048064107805e046c6ab80a3012a072c097801b005e046c6ab86f71bae105c37d80511af602940518095008e007400781c502960cf4370901f0b6e365c1c6826d0176403c1e88407083a33cc0838057005a42da19ec01b1bae105c37d8c9f00a235ec01780cb00da1b9c96986c50ade365c6ef826d0176065424f883112ba196486082d1067901b6017858500da1be408e8da68df3013c68f406d809e347c01780e90b0a))) (q (ReplayFast.packedGroup 6 0x4b3c96152d598ba31c425d8c12a59f12c42638c1ca5930e842fd52c5818a4102961cc31095e320a95ecc63096a306295dc11305d94ad692083172557066c0bf52a584f6426294fc3170632018c9474b0d935612e4586529180c2018c18c4fa789a212dc26689e09e473c8c25f84d318393c8e4f284bb14093c7e78f8fa90aaa3c8a78fc5510a9e3c7a7c3c5531f0d3c867908fa70aa63eaa947c2b7057200aa8c2c06123094a060e58180a48305fc0c180bd039548ae14a8346a4530c5430e868681df03bc3a5c74b0379201e2868806a15f012485752278c061b4290cd2db0dd9485e299930ca42b475486a52138bfa17e4904c437074147e629884b7036d47ae09484e88ef712b43bd51d18652404a845c53121151ee63e087b920b5472e3dc87c0a38300e403f488d8a1e2232697c52f1a5d46ee19790caa34b2db41978bf2a33f1aa42ce8686a33714cc2978c82a27f1a0433e913ea327149403c83830825459621e8556a293297c2818a60a27f082c300513b8a6631fa89ac683062944be1b68492a00b401435751038a3211842468e7106b643d6020838ca1cb1a2476b50e185620cd418a5079a0f20d22860d0c10a1a143c54050d7a1ae2f3c28a8a60a1af14342878a58a183314428a8aa4a16f14642308043007e124a3e9d08302521f4a854c32f2025428e63485071881426e5af850316c1421e57e850315fd421684285030a122a2a842cc650a1e2a2237fc6ff0d61413682686b4a0b318dc3cf47b18f621f8a81ec513207941062949086922f0c8c48b503d8a0a142c54e500b80860e3a804c37723cd3f8628285110a1631227e5c0bd00fd35a60a18d6906313ec629886ea9ea714443fd45d3873212ec2e94f518a1629022e9c5d30d5d1f363e688008ba720243f385d29dab06ac8e84ed38b1a1a4c8034e9f8b8e17041c292129d3b1aa41794e198f0e43aa49cc5311271073e1b681ce9bbb1a349144dd98f661cc40934dd5835e43aa2d6c3e9251e16b26e9c03b010d37463238cfc8e3f147438f436986ce0da26e7c00d118529e66e78dd114f214345454dd18a1e145461e4dcf8a22142c2898a7e9b9700ec0404dc59792145452d4dc1836a205a6c5c32f0691361e06080809b0b401435a4d8386520d1a6bfc469027e13e26bec635005d1dee29893090ef535c629890a89ad3050c8b24d5d85620cdc18a4d59862a06840a14d55a06616a26a9c42708a135463528600942b06d40d78a149a831a6c29990bc9a7b21a42ab48ab9156298a69dc0ab0681114e22985589a5f14c463c4d278a4a0e0c8f54921801a2482474c00d11d1245e19789169a234c542e3484d8d2a2132685c285214134260128fec9a0343d43574cfd8d3a0cbc3764cf9a016209a678c6491fd533b60cf80dd0285338e062845099bf0db423b4cd98c0616444bb4ca18b1a18bc92b4c9f8c0633f264dc6c91a99326634c86490dd532068fd865f043217524bbc6a50bed1ea629987a892e314bc2988c5a92bb13144334957896e1334607494f8a66320249ec0eb0d651c1e38386ae9273432c434930692630e84300492b814a00aa493c0430825245e8f08fe0920b0e1447bc1fd0b89217634e832f10b923be324920e91a71e7c41948cf93a60e644ec48b98c5e1b7a458c27b054522ae0d889d690ff003443f48a5801a243a446c1b502c5221626084ad177921ae26084c3095a308a433c4c1095a2782430c69910bb081405b4857836a3c6242ad0e70dd921467498e9d0aa63a7a426c4b721ad211629192a490631344955482f8c7a48aa20fc18d21c9071e2159218832b065420f41518642071a069c63f01a503360668150903f146c94847a988ae1ea2408c45b23f1139e28184e68e4b18c48dd47098a3a1c922e6c5190e1107960f285cc82af068c0ab47ed8a524b7a3ddc0dd25751e4e19790748ef7142c46947478c76489a13bc1a304ed1d060d1919e82f700e40bd472b85064022393c5030a1a24ba392c13b09f51c7e09d871d89f21a1418d471188721c2e14380ae8e1304ec10346fb83b6083a37ccfff04911bde15882ee8deb1354367465b8ebe09222e8c1f10c6e23922e6c2dd042515f60ed82128adb18bc2d345618b2618ec2e044e1a3961892251c66523a61ad2250c2ab062d127606080848933241418e832114b5112e18e832114b9106628285130a2229f2083c1071c323b4a1dec51f091d0e7e4fc850913150e5e06380c30b010e5635483a486ab1aa42c885f6867b376c8208de080d7356c67a8d2d00d6344a167cc7506ee316214fc62f0b5e0a6693e865e84ef039495a426d83ba0802103c46109f1075e0d18160838f142484241bf8b3a00aa0dbc691127106462f092b882b3039427a8fec82af10c497c412f81ba426a086c63d0b3e0f1c31140d3845a099205bc6490dda209c3b687df05aa19d42ea40a78b1a47ec32488b880db00f403f40378c6a169a017c6930b1a4a7c358401b8c6a401a006c01b001a00bc0278d29075e0eb46938d2303ae4bb409790171a56125c01b921112b900de02785611a5100be027800d016e00bc7e58d16805f06ac05b800d003600bc07480a7012a013c00e800f00da336c0aa80d308962214693838b006e12140c240d3805e0034027806d19b605540d580b701d2029c04a80bb006e114469340bb8a520612036c00d009e) (q (ReplayFast.packedGroup 6 0x484aa07d02f0bf54ec609c93b0a81b09ec1408624a8170ca48884f879f0e3c52a04c291043d46068489180a80f0aac162540583423fb2694c35b0055343e6948d0ea80708146374d299a52500608d8d56a7ff0d9c1e753fd85e6463c17753a98b264ea2121c323048548ae191922aa73f1a6c9cf53fb88d6036c16253f9851208429fbd24909f94fd6098817f0332039a9f9c31d065a0d229f8c31d21914fbe18f90c8a7db0f1420453eb879a1d1a9f4cf2d1f560d147c552b581ea04dc95a53e7a0224f5c9f34b318d524f4c3434a05966228129f3c0f305894f961968b20a7c718e412653e186b24f5a9e5c1b921d53e9e9e58d629e473e9c79142438522090a9efc2f327bb038434353db8b821a0c2ca859705924f66079802aa7af0ab4157802a96870dfc5a153d385664f4a40ec03d10394f2e9e58d8ca7534ea431253d59f923eb43748fc6a7a70ad401553d1851608425c3cb8713be13446094b878996130c4f24b4381fa4f32502cb8706622d0a4b8c97114094f3e196831d0dde439c18453cda5120b24156802aa79708646b953c981fa0b2a9e3c5271fbe00ac07a848e99f314ac67c53c585960b2415482faa78707ec135531f80fa49b2961c68505dd2156196831d10aa0c22593c32d164d3f6696184c709862f02632c32d1fb1281662e853318c9280e5018a0d0a6628124aec95d263d05e60bc86e6a7832dec1988b3696630cbc1968b308e2f1c5c5bf40d981b2036c34353bf833a15129dec52923414eee28e84f6a0970a9c102904aa7730a5c96e53a98c7e07ec9d453b78d923e5a9dac32d11dd4eb621f93aca767141c6a04cc5998a4982422d1df015e01c442251ef887e47ba9d8c46909f14eb63189260a75309a413280712229459e3188e848e3b164c31f822d0c4a4ea409d851d0e3a0c6414681a922cd4ea69d693a8a75f13047d953ad8b2618fc116862900ca189403e8529120a4a1c1e38269050207d41518095018600ac09b8180a753164c31f822d0c4a18a421983cf06b607ec2e24cf999f24c324e9c32f1fd512be9d693a9099212bc4e953ad97ae2eec25e89d098c7318c2588c630996274a9d5c52b0afd4ea64e684b317790d0e1a19110983330649d484c90966308a4fbc4c709a627da631cbbb09762f5a60ccc63140212f460c53a993d612bc50553a7977a2ccc08489cca74b003444f53a3827613f29d0ca130a0e27d29cfc699190d4e7604c809706814e6e30785f6a7330d641d253978d5217e29cac45908ae2f8a9c9c34706520c549c8c221271f07c43f4538d88761992991d32310254e2e9aa824ca7130bec1615387a5b21bb28e6c69b0a66116c8e686ea90430cbc41088eea70b4e14282850718854e166358511189d4e0e2238445015d4e06293848e909b1a24426537f8a5e1a743c9832f104a42f43df86691fe54df62828b66a6f71a042319212837f166c0df5379a33e00aa9bbc1ef200d4dd609d8316a6e714cc3e9537186f6124a9b7c043071a4db60148200a19b1a6c0848793219a12923e9c80310021efc7f487d309c91c1e34887069b0b36142d44eada1963ab4413530186464c028dbc4b7236d4d169a28346a6d71d7c3bf46ff852a1bfa9b4c1ef26c948f691e86b4a6cf0bec162536585f640e29adc37706ea301a937d26f0fdd1f2617c935a8a6f0cbc1a3409181221f2429b53638d36116c29991cd0ddd4d861978b66a6bf1d3c10f4ebf821212f41cc8ebe9d6f1b2475b535d83e24d723cbc79724ed224644886eea6bb0a44122535b81fa0b129acc32325c54d5e2859086a24f14bc8934a038a5e14c450153558ece1f9237cc2950df14d4e285850318cd4d4639887d8a69f0a547ee934da67a0d1a9a5d27d0cc94d2610285d4a68f03f40c253458efe1d7c122453f886214fa9a1cbef06462c4273ec72d0f011f8e293813b1cf91e5e3f18797076d4d0609d92b48f73116c29687b921e50f8621f83e0a67f0a2c959531fa63e303c25c89dea6434c8460e84b313c94cf63808782a36f1a548db4cdf8a0a116416485c501d2337a99dc29126631b7c809876706524cc412253398372268a99bc0e102294cd606281cb266702ac22753318442470a997c29715a1472e3bf90ea9fab472c7ea52db8c66192496d524d852a0c8c9264e19864606e470c86dea65b0be4368532b85261992994c2930cbd4c9e2988c7ca48f0db498a44a38526128a8dac52f0a161a4426191b50f82209c923908302520ca425047f5852a1fd2992c2f920dd4c8e83084e4a64312bc2648a04a63f12d426789f6a63b03e40ff82c8a6372f8c1918b06a0e30dc421e84c120e2075298bc53119314c4e01e8182a0b7116c296905aa6230db40ea530f85be0c5248fc31b123e0c5a984c69918414c1614b865ea6070a4432f530185224b7297fc1db0bf9442e3cf910aa0930dc482452f9887614ac2ab52f58516083a979c5910b854b8e0dc834c9fc33f8497152ed82fe060c05e8082a5d70054014838aa5c74b8c286850318754b8e61e850718c925be2c8896ea5bf30042868c12a48f116492352cf89864b3a96dc2932429254e1498244816f1a7405b447592a611d2961cbdb099a2eea95ec50b0a0a2fb2924c4310a89255e02f8065012602849244849801a2122435d2c310d6255c95e4f2f9f7e3cbc2a98fc6a5ab4a3c18a52c3a5aa) (ReplayFast.packedGroup 6 0x143c2898ba2a937009c23391ad293613daa82c8ef14c941b637985450d4e41b2a81cbdb0a1e296aa80c25104fe0c6c0d080aea9ff143c2858a8ca9fb53f45d4850f149d53f6284850314a145268a4850f0a122fb2a7dd4f904524b529f6c46106f60e442bb93eca9f300ac09f929ea9ef0f0429c84f6a9eb143428a8a50a9e7164c013822d0572473c8aa831b086604fc1e754f180c601948aa48f78c860e1c47b54ef845a034ca76c26929d702fc0405387865a4e1c9f954e9a072501c01f8f4ea9cf0c9c287879ea9cb18bc32f51ed886644ca3c6c62f23d91e2e3c6878aa9c70ffc39154e1818609aa8f0c69723c1281e2658a06a9bf1aa417b53498c7e48a62cc86249e9f08b411982009d731a849a442d19e9e3ae41688f9286270c4c3a09228a9bb0caca6dc31d2025536621f9260a9af0a2495953b785de0bcc0d293df0225075e8d681d709ed479e9db8fb2a11b479c8fa42eb8d0e180484682eaa9ab08a418d5141802a4502175c28905d6083aa56c039010d4d2e1918346a09f0ab41614f438c8607ec98c4ea58c8617026a1c43f0cc91d2e292838109191d169a585ae8e130f24384446d83463d0a0dec8ef15bd062e024804d1a4903c634a852d209d033623681550a9200b40c5854902aa00b405880f10e421d140de818d193a06ac0748549019a02c4016815501de265428f86f109aa523c7dd85831a8610ac2a381a703523a92077c0cb031203ba0c5c0b1031652b40de40cd82aa02c406681870e95534e28b85230285534601d925c84a7094c14e54cf86620a9c18254cd8d2e1ac2a65c6410b8d532606b80db09f1531e2938492a98b192434c9052a987321c50e84b318e94b0e33e92c29dd3016c02c8ee8a9832e141988b40a97f10a41d354bd9fb60cac83d4f479e8e3de410c8f4ea977149424a51e599fa4b648f251538afe03142c14e938d1a144c3cf4e8ba2a6194a6f5cdeb1d16053c74951d3a3a61992a5ccd1d023e365a68ccd6b023e3462a5bc21504220b9c84654b580460e32a59c651045e1892a58c1e9046952be0d08311232952b63a2872101e1350e28f94ac9a2b34546a154ad8b061d0424754ab8bba1a1aa54c0c70899345608f8d14a94f18cc3178aeca94b18cc3188ae2a9471a5c34a8b48a943025c055844c8233038408c549f80d226aaa4ac0132929107601380130c7a1072a4ec2a7060d526e0d18140a933069c08b549780b601646ff5495804e0e32a49c63f07e15246553899303722992a47c6f10b113c8678f8f208507164430185c083c7078c141820ea91b519c10a80e101520462a45d241291306640bf4cff8c9223bc14b882919fe20b2883c281220e4072a32c63b28c9521e3708264a90b0f248d6548385160852381c70305a53ab625b8eaca903144c0758478a47b115c258923ca8ff03f48374dd99bb211e26c5c3251b1551f607e8e70a8f7192479c5479887e0dcc32e927d006d1f2615487c8a8ef192414c91faa8eb0ca410182eea8e70f3427b50bb91de42ec8fd547183f62562a37c3210f3d234e34483210a2a234a76bc6890a2a0c9476b546d808634a2a29c4b128a61ad206ec04f253e03740154ecd8d3a3b3483a50ab832e018406290aaa8d7191414e546982de050aa33d08d042551962c98624840f146410354638b32473aa30c69b1d9a432aa2fd2d927e55176286879e88bf032c22f84a4a68314749a0545b8772188a879c12b21e506de32381b688a7142c2618452a3a7474c35854598236356a16ac2a706560b52a2bc2b1238d5156343847f0591514e40187ab25cd4b2e35492caa8a31664a174c8186524712413c58d0c5e209441388290fba1f7c3808c80a26b473c1169134a8270a4c3199214a39f18fc8e7488d864a2232053c699014d4ef628e9412a74701f49de50858a3a4e8a81ed03d210924163228904a4671904919481f8c7a207a392c50d0e494ec628e93b0a857190ca1547a78a321e9a8fec02923f94b8615b8314a14f1a2c97047918092429a206c0490f21102e20686e5081541663459058a89f155c43486eea89b1a2c3cf544b8a0e1bf2a24c041208e0402a23c297202541262889048a88b01041c55443855e0b12a20c1ef0b5d47868f086b0a87f14bc83a543d8c4a1cac3004f4980c2017c7a4543b80be019420854398b2a0dfc2df492b813e24aaa1bc6830cf60bc29cfc691273d17c62f88686a86b116423b5433865a26b2a18c1a9067d4b7e96f850b0a22301aa17c6a90bf94ad694792b496870e1c5a1542da3ee066c0d08180a56b149c95a802aa857165c0fa85c0a64f036c0c1519b832e3fb2646d19b264e3232a14c19b02f9509e0158137253d1f4e29787d2a7cf07fc9f3542582d2508e250819b123d31560c2818101e63152a10c2a912e9507e094941ea5030ba43434b0d961a2c62394cd4d0e52340a7adc37f08c6124a62ac0610055310e62a8c710a1a310a62ac50b0a223152684cd0904693d26049809d250134a60328d289ca73d247bf82411ca53d0e0d483169e7704dc07981829c3f387c7ad8e3d047a3d0a70fce1f047209047184e1f9c3e08ec79d541f84423ee27a6cf4d1cea09047c54aaf865e0cb4557541d865a0c1aa0dcad50a162b6a8c4d18909f55066285855ea82f142c2868bc88537024c04f829aa82b030c0e5541381e604e40c154118cfa))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3457295ef0b261a24578866b264a2acc92a94830d0e0b144cd86c115ce042456883bd065e518457554838d162bb444f88a30d122bc43468ae52b5e2b8c15582af158a40447ad85190a3e149c5748aeb0892289409584411971495631d85610596494c92a4ca98d162bb431d868d15ca228c44f80ff19520afc9eb8cb386fe5512654c68d15ca266c07b889f11461a2c57695ef0b261a2457886870d4e1a94559811515ce2bbc08482051966520c65455ef8c761a1423184652022551424182c8ab5f190429295af070203fc07b91e9246616fc8088463091a57b636186e6abcb433c23955e3abca578aaf5c63d2019578eaf18ae4abd3143c51455e78c7655123fec2a70ff9579625684c51341578e26084cf133d24e62568938a4d3162c33692690c495786aad86812909577e7ae85f8abbb0cb486555db8a2242f28b2c50d22c9576623083c903ae124aaabc5932ab61904aa2881f00760954aab55d78bc6520aaead5d514460c7451055d586460c7c52255d3864e0c9456d53e180a64f82ae8c141028e068c27b4dbb9b7a0f546dd55cf86ca0e82ae6c015004a04028b8c09922e1572e012802925d63a7c1c755c981f203cc0df55c780824572ae2c0bd0109570e01e915cab83060401c817eab7f00fc01d8182a6f30aa4a109378ab7b47a40fd957682a30c8490e8150ab7707ec9e655b981ae050a6c3c0391b0d56de06b8197028556d605e95b380720202ad8c365074955f60fd92538dca55f492982c8ab5f14941c083b3092607dc0ff8fdea297452c366530b88d2119c808521fa7ae1a1a59ccb2716711396281852f243e139213ac62904d210cc13a50058c7a4c2a6a5d0050b5d35260148235050e04326a3cd471a9608646a455ad804a004c10042998c66192414c85d0a7174e2c2d455ab8c7e08b413455a988821972ad3c1ff248556966ed8d5b0aa6378aac8c0f92b21568e358829721d9417e9eb82c88b87417c2e155a186ee00daacfc383003156763718412ab3706bc1a487870a2a1b7aaccc1af2551565e28a86310df93d7e7c98f5f06063bdaacac36d2599564e9a6865eab2307e4921558f864a0c745274e218a263882901c51314dd38860759202847b08f47208e21047238d263dcc7b0a62322aac6cda71a3e04746815043a0861512ac5c67d0d0a0bc2ac4d3d10c49561e1cc85d6ab0b02a41085583970e3722ac0c7bb05e155fe322844ca4fb18bc2c6865d24fa169a386c0510e194b969728d4caafb0dfc1c3848b279955ee15780f3247d55e61589248aaef190c2e255758c8e51929b9c45b26e555ce31e8622a45b183ca074273a45a1e020e9c1d304e6088aab8c3311d1f0a9c08484bf1d1d55be197922aaadb12c4ab454418cfe19f407e94c705920db4a20527f8c7e4d24132864724fd55ae379900caad3115c1bb851108e14926906908508da4922ab3c32320b1559600980f325d9558e31f822d0c5155861718340aabf00ac2d082332ab5557607f90b72485556e1e49174aab307e407f82c8aaaf01fc0609054a58b4b14015555580f2552c962cfdf06f6531a062c095258a0314a36840eaaa71b8c370840908225546060807ea63f191498f5469991a1baa7aec6830cf60bba79ec0d728d126be4d7832f066226e211ecf3d1eba08f47a24f3d848208ec79e554f8dc60612a14c1a12851553632984330c51552e02f8079284d55261e195478c7a46aa887c3f703d51c360ed897a89db109c386441789da050a1cdc2bb12f5002e969910e800f105c0c4811f075e126c1cd800700150e6e08f83af0312126c1cd439d882e0eac1ce55458b261712aa1c44d0a421142aa0c63f04d51036063840ca5030d4c940871a8beb166434345f18bda17d434345eb8bd617c2940c79b077d44fe159913f233d431e15a80e12501103614090c6873710341cd54bd863a52f2a9fc5990c3e17e2a9ec5e70421043e28f8492800b000c002810e81bf037c9ee497b902a25ea741c0990136194a2efc5df1d054b3e0388184970f36fc1d58dd6899b2e1c96784d3099a27eaa9dc2c320de54e601f8100aa6f2f741968ba4aa6b54d459f8331170554d6197832d16595306a60832f065a2cbaa99caaf15620cc45614eab9fd62652754cea90a9e3aaaa98cb3d06622e02a97c5290811032e06587909cb34894911826880173964206800b073550ce18d81a1062926bea1989aeaa5b18e43cf552b9bd228ba902c459240a138aa94c32d065e2caaa93c0e302815496a928a87099229b2a92c4bd096629aa9f2c32f27c9092e31c824aaa470c9418e8a46aa43056c942551f95ca144c51253098d364c22a8ec323064a289292cd2590711536e19694daaa371d8c124551988ae12c42394deb8c8254620b1c8190e7a058a083c1071bd5546629283812875545e02f80630dc209a2a8ac1b90ef5544e28b86e6aa2318fc3a1550fa0c613a2a86c67f0d0617da8b1c63323b122fe19688be9ac3017c030817d013a024c0e585232309357e04f809d2a19255e320895699cf018c030916299c3357c6b08ce10472339a6b0c23b047a3582a86cd81067d22fe19788bea4d7028404f806500c649aa0cac0cf03294496244838e9b03018c03091249abf33946af82411b013a7e3208e9eaa1719fc16155098c8216fa1d9c52507020ecc9195507aa0e29442858a4aaa0f) (ReplayFast.packedGroup 6 0x596e2c99659a22e35b2391c483205910162028722acaf558c21991ceacab18c41b983e0abf7026cafd56538c7e16841158624aca308b43ac564f827e11a4073471180c61c42b26c0970156114297cd05525f24882b25d64b1e52153c797564b8aa23cbab24c5150a2229aab23cc090a2a29cab22c51513d9590e19d928f123d590628b853909f558fea03906f0675549ea9396070146146ca4d93d6ac7b031c228563b9e4630c425c89ea9c5b016c02b8e2cac7308b4a324163864a058ab1bcf231416308c2678c8280db103c0368408ac6b18c44095633845607b2b18c3c92a8d58beae78600ac5b1d2c3409232ac5708ac2d081eca0e314bc83856298c1a1582839c68b0c5e51ba825c22106113fce195907320950c1e3b987bf060e19dc7f95063a0c6139a844c32b2111589ea069176967f2cfc31a8b34ac4b110433254b5802252d205ac32d21bd01be05a806eac4710cc1e75621835e0d2267bc11f19ed437e1a490df21a9098e108922504fa098ab0fca450a122dfa88bc651235541e61979078882b445c1968331146d01be1ea841500dd454e8a981c50b0537062878dc0ac3b0cb440990bd217e19c483e561b9736143c52456198546098ab0bc1b927e558560da93f2aa0f540c1969506aa07540c289850b14c1584e131922507e958461968cfea70f06d49c3560f837206bc528560d8c5e27cab05c6210d0d582652b81b914e10b6e16d833aaba3574427e560781c6051aaf9c331219556de1989074ab6b110c21f8c48a60718cc98150098c6a4022003c0b9000d3ec634d8fb0a40b1414902549b878a526aa62c62f298947c634091f0ab07147caf954f78c8a41a2a71c251254941de12a9076a6e314949b854b38a2e53daa4bc59d2965478e28c91e2a83b05d4ada541182d256da8b9c63b22e5500602b94968293067c0a453df8182538a8fec02323f90ad615a93dea69f0c8c9a7524d8c6649322e9c6950ba516b631a85aca6af1a9449851f188ce5042251c633094541c62859070a33f0474a00507d863a507260cc9f7183141ae28691f09b7b15249ab4c258566467a60dcc1b0a623092385c6230c5210dc3854db9807e41f238cc04903261c621fbc03d06b60fdc1c64b87834241aa20bc1a301ae05c420b441f823e107a1d7cdb9170e0ebc1d68dbc9b73560c6dc83b11b8d58161448214ac0743742d7508d8a1a0ddc261908cac030ee4a9755ff8eaa0c2aafec28f2719513e298944ea8c30a5c6ecc68b24c11c860758dd8894b14c419890bc88bf0424a3044538a5e513a0ddc64918b903b63528cd9258e4c6414586fa806b115c34a84c30a161abc22988031002202c3d587b50faa546497384a508be155c01a8189023603b405c8721037557ee04b8544a0870674821546186620a9ca30526f836a49baafcd225062956a631895a8a60f06e42629306abef082c0f6525f8f260a5c92f8828abeb19244138c98a5b31a6c19690e925b21bbaaf9c4d5091d4c8e284812b264547568ea86b0abe3164491950518c924442804c5112011198637690510cc138863468e20ab5f0dd46df55458cae0d1aa8ac58d1d71520e31986fca6ff0c94a235321864a1bf2819c68b0b1a18d4819929aa4fb06bc7f390df27e53d561028f54a4df1e4c96c8d8aa4ab118485b913c92a718cc4a95125a2a611342bf51038c5e298a7ffc32700d214547ff824c85330a4c14c50a78d161a3460a4eb783f64f1275ac3c903ae11a40808d71808200e440f4d6d8c52188c69cc2870ca53176937865c981f192493e49f7981e12ec4fb4c0f98ba12fc2658c0e98bb277c25889e092bb25749908c1313f612f462e475580b61d52655c041224932a611981ec8da7078c8e1831b051206841a0452d8a5a2b940748ae715a2266c2598ca90da632b4568829d052e32aa656c2f922f132ae5738ab32272042475b8eb099531bc4a8a8aea8da72b445739081156644e4084829d052e3ad2296cad10a5a18b44cd80fd144a1b4ca8e81af195212ac26a8ae715d6143c6b84ca98a5a1b84840829d13360a5c5598ae72272042468e485785861b5e33f86ce8dab1204373452d8daa2bb44cd80fd144a1b5c230848115d22b9c284921115d606c429684b9214e547456846d7933603f451286d715a20a740d782971e2e0f8c0e447b9852e3de236bc0fd0daa289407b80ff1146227c30481bf0d4a1a1c9bc82ab057a4f5c56286d70f72051c69c47b9944a14649088aeb03922b4419d953310ad1b5e094812b15d2146427e8d6d078a1b0c88146d581ee03fc451889f23d217042e2837f09064f5c34386bf05851b4e344868b15e22bb431d86d3195256bc14194828da72b4492a868b15da18ec3468ae50d122bc4451889f0da655142b0924305062d0c1bf838723464f5c14e8ae7074a0b1c14b86c9198e330c24d8caa8da71a34572868b15da07fc451889f03ee3f7c92a81290d122bc436a86d30dae2b449928ab30f7239c41de8ae926fe2baa3dccab324aa04a43458aed0c761a34572868915e21354573896713362bac08487b9195a2ba43638d6ca4ab1a2c576863b0d1a2b943448af11146227caf7925501fe03dc65486470e8e5194ad795450ac2122c69486e70d6e07a2ad7c68b15da191c3a3868d15ca03dc31d868915e2227c0fb946d193e520e3248aeea4ab227c451868b15da)) (q (ReplayFast.packedGroup 6 0x10ec1da40f18a0603c2a45c26521ee09a2956c7bb29152b169568b7706462b12b49c96729155a3e07e968ead23037c17b562f8d021a14b1752ab83424aaab47c68526cd5a36ae682c8ad17050cadc95ad24853dfe53a85d1144900360068f7e8e2300343885661801a5982b2fc00d2cbd36e60068db8ac870034b21470b801a1c2aaf7c00d2bdd2e1e0068b86ab770034add557d801a55f282fc00d20bd4c2e006930aab7b0034ade55cb801a572a951c00d254506fe00681beab930034ae45253801a494a90fc00d243d4de60069378aaab0034aaa554b801a552a856c00d215925ee006897a873700341cd546d801a51b2962c00d258954060069500a9f70034a7d4b31801a2cc2a7cc00d29f147a600691e8a5ab003496a50ab801a42aaa13c00d284d4f6e00693daa56b003495a4d29801a34a262ac00d18a94f9e00693e6a78f00349e353d7801a4f5a5a1c00d16854e0e0069382a79b00349e653d3801a4f4a422c00d10894a3e006928e9d3f003474f5299801a4a628fec00d23f946be00691aea3bf00348ef50b5801a42d2808c00d202102be00680ae805700340154fdf801a3f7a7f1c00d1fc55a2614b9687864a06bc1a6568586ee2772acdc3252b355a0e89b91cead030beca03551daa3a295c1938ad0acfb14142888c04aceb0ddc5345673a05e1802b38c31d0642295ab1dc5130a2229a2b1bc1f112a5557e289850b14e14d369a69302a32b465427d51f58372279a43fc00d00fa252c3f693a32156060a3d8c51106ee21fc336866f0f6200da804d00923e948ee265923aa3d701f49d18183077247aaa1ec5992879480e2829202a8fb088431254738ec61f8431787e90b5208842c58624a7b3191403e8268a74b07bc656523ba01248ea956c31f063a2b42650c31d19414a7e060844c8bdf0dec1c192708627003423085190c76164c956929f22aa1d1c27e823304620c4c21c813f0056194c2f7837f06d54a7e006813b0fc60f3494f52ad870e4ab4249431988c204ec3f193a50c360c629d2c00d0a2e04ec84292d1079a15bcae0929ea67b021c993c0390076490a84cd40d21314ba68ac831129094b4e21c8544a2b318f41e4955b0c4e16648ac52a9a4421c2434092d2a41b147490640a3a8fa03f4051520d801a04ec954920d01f259c2969c51b0792556ca5784faa5970034b2f947300554aa692182ab02761c24adf922f25d949c6006838d290a04fcaaf52458d0e44de00691369d63564475851a186ee2eea8cdd0eb267a4c0a846d63b2c6d41a611095749f3318f48344f0b845214a403e8f0b06ba0d9c8d04f0b801a509c0158311264d3ac6006871f241a08a4b2f4e7fa33606123b7c37b0edd373e00680f927b11036006863f2ca208b4ab186270d0650cc20648b1818622c26ddc20b272d037e06f81129a37166431f862b0e563542490cdbb19d5138e1e984e29217242c164491d81fa477434294c68fef03f48ee8685091d003e00782c8812b0b04687405381d639fa028c4b325cd003e34283bc801b003c04a800d0d9224843fb8599001a1fdc04a800f0d9259cc19482fb0d52014c0288fee92330a5ca7249178a324912474c2c12bcd1fde04a800f0fee0032027c2191a350036969800d11d2014c0278917052e34749748d90922f23a414b8d9682ab415c26a867d077902966ad815519e902564748297014a02541518d9a922708843f4490b8d0a124a0bec08302f9230e68b811d19f5229607e9668913f01f4322826a90ff18d4846470389621c0c424c5132ce9028e2b492d6803b0aac9ba400f9b9e23a4007836d003a028c2e5887f109206bc6a640a3809e212426c92e4803b003c1b68dcf124223a405180951092072c0e2801d0b9703f493894c6803b06ac00688a50996007446185cb122e4e922e5c36d259a172c32290190fd900760068051009e0bb419492a90db60c8c44f92cb22f207ec48e81ef1da62462007c9131b9e242c78589210146025400e800f10920714a3f88a5071e132c26c8f989227373c4858f0b014602540e2947f11d2373c785804f001a0294029967d1226136480f8eb09e173c2c027884925ca367c24484d8acfb0a3c006967d052207ec44f4f0b809e1ca44244dcf9e16242a487c64718b9242eb408dce8b97242c2e5890ead0323a405280a306820254151832f052e3dc249cc1b5127159fe7a791c2acfb01447d350cfa19e106ab3dc51f0afd59e6284946eacef40143409220aceb12c4973567380a2013c17d82a929bd59c6342965f2a1b08cc18d531380824c4a407c22d245e0c6434182b10352203c8e74ca18d16328299fc4611fc917f6341867f0d0a17f499f950cacdf010c8cb566d8c4618a414394b09713110c2208b888e1f19041c085250e1d59ae8178746acd3149c24a52758c6249d2a95c59703b617027e1c68505913c7e79985551f851e2ea998f1f2a550de61c7838b0c824c621a7d1731e9d00c61ed803107560d3c1ce878b06f1381602b805d1c0942be02c90ae89df13bc21893fe95372a8c2998a9aa35344742c04189831246a25f5cbeb0a662fcab33c51f09293dfe7ef84929ef73dfc24d8f7aaccb0d3c8594eb19d623dda859c04d084642cab31c45b17b15986343965f88d2119c015542186ce50827b9c6951d093ac67b9849b1d6158f68bb80ad2c7959762c4819d0afd) (q (ReplayFast.packedGroup 6 0x144c2888a589ea33d445b0850f14795c9e289851115015c9601a8a5caa730b0c16295ad2a715a36156968ca5ff4bfc7f15723ae462d5428a8a3cae47144c2888a3aad672f4428a8a62a9ff53fcb598c6cae432aac28a8c569b97372c132571f83ee3f7ab8ec52701fa3d6c3fb848f08ca4042b8dc64522d15c662c89704ae2f14542848b56ae2b2a7c2838a80ae270c9c56e4c4b8a12312ab88c6910dd95c3e28b95d09ea3144c7a8570d87fa0e22b7ac5b52de9421e288850715f936f66de90870a0a2c3aa84c37d2a115be691296f8ae1703640805709807600fc0c257078b224b1c1ac9212ab770dfcadd570587025422b81cfdf09195c06319863115f55bfeb2f84f698833104629851118dd5bf6194922aa787190c9e156d38b2a5b4ab7dc29d07e95be6108827d04c9113e04c80ad089d56ee2c883872dd10d56214842d06a93cb6b6b95ba9e0f142428a8c4c9ceb39d4783814f1e5956269129588adef2b641938a5eadeb11f43435105834244126e5cdcb04cd5b4e2cb96d698bf09f4a5b4a07ada6281c62f56f386460c9451849ffade6318425f89feade7132c2588a08adbb140c2858c689883142c2868c409dab3b54449545d8c6a5172aead5d52dba0c841938ac2ade300a400b8200987f145461f513ba2763222b77c51118d95bb623085192ba2035c27e4a4d864a2932b75c4610d0d5ba67ef8b30adcf0cd419b80ae836f14ac0db51fd802e47f2b72c7bb09411f2e3e58112adc71a042cd848f2daf03fcb6b56e18a8a068c27e56df949a14cc52755818562560418b55c38812570c20756dd864a57528fad1f518592ea6282850b17515b6e6e78184a5af10a4ae74ed59daa4b5a01ac53100693ffe31c8ffeadb314249b956d781ee00aab6ac29121d1388622b8e20ada712fc25889fcada3144c2828a9eabbf1aa413f82812bbd0d4e1a990b2ad9f0ac418b87bb05ed5b2e105942ead8f166459856bf8a1a142c61f56bdacbe4de2b5dc0d505e55ad6319829529b55acea7f851315495ab61928e92ad3f035c08056499fbe1dbab1dc3c72aa5557e1949268a9f7557cb638a6a980b3014b4f8a6ea81758ecb248c00944b0f34ab148c58c8e502a43fc52910fd0d0e46296b106862f0c3178a571b021a2486a8803144a54745688e871d26539c28085150a122eec5e08bb9177e5574a7d832923863e6431e823327da53e2a7dd0d510023fa488888ef2d65289664094fa86875ac41a188c52d5a43544068787065e444432388050d1218bc3248a250dba5ada512d16326422894a318a74ad5b29cc192832f21aa444440686470c921e1c61985372d1f518c14a8aeca9f743544008fe9222223bc3239463178903be08d80ee918b5ac46c082ab118a5ac415596ad23ba07bc07e94fb06861a5c3c6836d2d1e531ab56d6b106861a5cb568bbf17765a0407486b313995ab686a88011fd233f4323880d0f0e251cb568c2928c655bc57456ad90023fa467e86470f2620343c38d810a665adc1918ae72ce30aacac8922f026e5a0aa7dc34317860cbcb5894fb0146309c64e8533183d53eeb5882ab06862f0c1978d81182a53ec61388c582762312a7dc6890a0a458c576911119fe191ca318c32a4931bccaf548c5803a247c0d4920c86875ac45a78b330c5e0d0c9248b3314720c9486a8e8710121404b4e96710a2a1c04aae8b45118a2acc98186470c925ad2462c8c52d961914813911127da0ca4a7d524994720c9431796bd168d0d0e5a796b12d5a0d0c051c4610b9a0aac051924886872d2c31783430d220aac07e91dd1d0e07bc283878d168a0db4b478018ad5b2d3cb5896ad168e18bc1a1801d2d760ca460c96bead9b04ec155801d1d6206a448f56adad622d3c31796ad06871a44599832315665b2c1a191d4ad97191c324946316a15b261908331287e14bc095830710495b1eaaf850f18255b162908588ad870f343114c1b983614bc2998c1ca93b01f429481808ed7042415383310ed61a8a766c3311fd242fca4e90748ed71dac7668773293b14aca4e8129040d4366095850921b15a5eb4b807d07a95b061109268ad7f33c47f586472d695ab6b568e86ad7b144c74356b38c8e5acab5dc5111d0d5ae62cc900518115ade14b8536ad6b2d44b188b44ad672ee4b188bc4aa8702acaa152038c5e3a1a8f5c52923d530469018c1114d55ac6b54833b0c1e5abe17d8f92ad5b2d1c2828b4a9823144c2848c10ad57193c32880aead534f9459993e506622dda95bc64f256e10bc8d55673ace646aa92bc68b24ad5a9e21a95cead4b143c74256a380863f7a3dec7bd09d15a867ef848e980b142428a8c04ad3f141c534569d9472143c5a640e781ce567c0155671947214245a54c07ace214542878c06ace329c42868a68aa47124c485846508c607e40f9802a9f3b548cb388b769f2f366c1a28d5a9f2b52544bd45d98bc617649db4e438332045a490c09b015607121edc6310c5e30221eac5271ce2123c2328e7e87a73e5c1ed83d507a6390a1edcf9507b63912483c921120e0f4c1ed8cee9f2f391c7ce83d71f2d39fe73f8182ad2f149c738848f092a1194231838d2d2e00f473f569b89b659a2962c52700fa060c09b91852b22490c0f992c4aaab0aac07e91c323ba02ec0ee9554ad3303f4a0355fdabfa1fb278ad4b91e295a5e989838cad2b) (ReplayFast.packedGroup 6 0x35aa6ebd54d0c4933ce04d8d6c806336fc6eb8dc9006233cabd8d02f0bc21d1ab72d0c32dc95ebe978901d2a9a167c81b52f18c4a189c03291369ad735ec9788d6aaf5b0104b8557ab80820e3a40dd01910355ea612a831a9ceb39d44c357a78b764db69b6838ea2770c8489d57a5804e005c08057a389b230646d357a19b020aacb30579f86ca40dcae743ab9b1e0eac6c8579d8082010c16552ff8856160a7e4c6810cfa4bfa641cc83099e12d45054c83942e12f46414fbf85921a142484f8d9f923e3432c8fbeaf370dac9eb459b8d06166c2ce9799adae0b12bcbc5130a0a2a8a814c2c3058a00fc81457958c923e8aa0cc5312be94d4637385b90c11458696681fb22c20b2a6eec443036203aca0c9351024d326e34687fb0fc20dd42d386731bb931166ad8c9b1aad1f363e686b094f731142848a7a9e0f3c1c54157938a1a141c28a8a9caf2328a428a8af289632f742588be6af1f5e3c28a850714595e3e513850915e9293ebc785150a0e293abc7cb990a122922ba1d743179a142452c578d973a1454529575994b614245ec56d1ada2319c2848a8caeaf14242838a7e92eb25d40df8b30ae2f5c5c51d8507147d2aee59a8515146d2ade55b850b15752906520850916cd2d6e5ad9756943f287cbac578b866223ba928c06300be4942bc4c13f0635402625890088837106c0ea91eb81d247aabc3c06300be09a2bbfc5132efd46861b991a0ae8714542838a5ea6a71a0c15782ad0b8a0df41c2802a99135d0c9a985051911590ea13964300554f36292838103ee07fc006490b9eb6242c1c393ccaf0b144457b57838a1a2e5abc0c27f1b955dfe2828a5eacc714245f85395a72a598abbec1f320bd5dee7ad9010aafb55f46f681fb142a48fc7ad838727ad5de615b82292eef0c6ca1995b8aeeb0df49eb4e9faa12404474f54cb8c824c54a65573787025a4ab16cdeb2c5a1d2c1c0973729755dce192832312fd31de54a850918ed5dc69eb9388aedf1ab49b2576d852e43a2b5bc80d0f0e5adabb5c32b21a15da62888478acdf5c7cb37576783f60ecabb2c1b115b55d8e1c087a695af0a4c56b576192965d4e44f88b127b15c7e2e5906706fe4f9ab8ec37f27ad03d607d80f523d1590e09b92ab2c8556661929598a12f425c0f191c2ada71fb4694931eacdf4f2407e966f0b9557f6afe889ea9130c741918ac6a8872b4c18f8b78a857110c62853db9bda190c2e0868317e92a9e2898aa6a4670c941918a289e5b045c4b3913929112fd698e93da82fb045c4b39139012e06640be4b5b864a0c7451a4a1f864a0c8c50f43b3a46637acb6983b294fb2d6c53e4a15a51256f4abb86832ab1171e6f68643287250ac2e383871e5922aea218a1511562fd2aefc27d2bbd0d0e3568342ace33604b3852c581fa4b12906c6ad2d613ac6939920c8f6349cc75844c389861ec2afac6992be9572e01095ca800b023c00253ed8a2e4fb2078c4b701e13a7ea848e9e96872d0cb49d0672e3d5766833971c9b7716746dd45ff8c5e17fa3fbc5270fed1c8e1ae8722a937146ca4d55098b2a5422702c0591c094dc6231937084eb09d431240c580e6031275ac51b1d694e2e31b938aaa770aa4a9d550180be5402076c60301d9572e00a95caa9f3146caec4005811a00129f6c6e127d941b60d4906ca9df4a44a7c54c38c7e53baa3cc63528f1075e28d81d693ff27fca6140dda5220372a3bc62f28ed4ea631f93a8abdf53c4af7557d9bda55f2adecded2b794b5694892d4a7cf4f9cb97458fa2725a4a1b7c36f0b1e169aa21ca63132206e4552516180824582526d4430229112e2258a4d2ea55d7e191831d132d5d76bae8ad5063e2deabaec323063a2b22baad755064a0c744c1575b930a0c9c4cc5759946e0c9c5584a5d95ae0c9c52e5757963e0c8451b5755930a0c844dc575388962df25a1d06716855d4656a832714b558beb178a59064e2b4ab17c323064a289a5aacb5516f20c8452c4c398cfa58ba5aac325063a2922204d02f081127b61ba837316aa27b40848c3896df1a1415e8b6eae9f477c0bf574d86ea0dcc4f6574b8d0e205424194449f270cbc7c9574980f20112897c1ef058244bc2d757479fca247a205c451081528f651e85130a0a28fa51ecb5f0a1228f2ba2c68516df4dc4ba24a21944214245654b6396c6142c5b75745855a5b5cacf93d6a6fb2e842818ba2a137426c285937cae874d4c6365663acc62f5aba0c48d092a5cfe23196d6ae7b4dcc194801d17b15cee0058314a3d70db48f55739ae72294c1928b82ae730c741908a62ae6f03dc2319010ae3f03f448e94c703fe5c7ab9ac13b123d5c560138114a64703948088fe380520d8c7f1513b88b614cc9914c4bae2a14546254aa78a222622547ca8f0a16144c5534a8f98de143c5474b5b8a0629fa521cb5b0a2a290a86cc32121b10d068e19433068134be697913aaddf1ab417d558d826e00aa7c7d58d135e3e3a09ec13d2dde13ec342846caddf04f427e4c7b88da247a61fd727187d253e63d852f129d5afeb5f96ef18a130fe61f8a8cae275bccb898a62ae675ccc519832314c95cce192832715bd5cc65b884c316c9593e15c964e96b35cc45ac851116c15cc6286850b16a95cbe16182cb01f24f5ab96cdcf05915cae6e793d705895ca601a8b7ca1bb373c86e4dc59b8a)))) (q (q (ReplayFast.packedGroup 6 0x2b82c32c1fb0c1a171ac2fc6310c5e2f42542d85f1546141c542585f8a2a14246274a87b0be2a1c22d8a88b0c75ec430758618d024c2c2e2516185f64582827c2130afa413ac2fc45908ae2a4ac2ec32b26fd616eaac82c303e65e62c2cc1b521113d6e28f8f5a961353c41c395e6934318ec10997bb2a55134658484d1096e2682584c9a5097e2c227aac3991ea95ecead697b2a3ab0a4c8ea4053840a04240294d01852e3402c2bc1bf28a9365604c84508feb18cc3fa43ab87563652c2ac22d2eed614e164863d0a521a1433f8683055e5dccb368079079239fac28c10b0b895c76370955328765c720a8c50902a14f5e320868327ae0e142e24749a1421d240c0584f8d1a2f72a15c43f285560ae556851518b159ee28f982b2cf5379ebfc80ad25f90dae1b5802a906f20fc41b8de710856136a5f82f4b09708aca7657cd8a3e5f3424a5849a83a361c2c45731a51203fcb985847857a5d2ac22c6250c4e167c1e7584381b200aac20c2ab248648bc0b795aaafa3530c01c95aaaf7f5efcbe8442bb07244742159806b07f0dfcb6b583d949e3f6cba1410b902a042ac1dc5930c7653c49f382c306b60d7433f966cb07344940559152b06f00e4080564981fe5924b6b42ed85da0c5a1b5d65f06d560d61969742ad874bc403191372d8600aab81c0f701fe00ac40a9702b0673b1c73896edadda5b5a053d0bb28ea029ac15d11d300d609e0dc982aae633b1cc1350a3a14614142888c4c959f19b46aa4a29887235b2399ca290a26142457e41878c5e061a0e9d3f115523f6a0c3c633159d04b634986972e61033e0c380cf025a1ccc0e94a299452141451658319702142c5bd582f8a222e8ab6ed6dd305b322c2828c6eac77360407f96d70c7a58eac15c1af145d5886319862f15b957863c39620aa6318d436f4b3f967e533c5c1863516f154a6a94953097f318e4a254aa9844204a4af04a6797f2299c0dc8aa8b05318d431b8ad2b04f44dcb754a6793b62fe45334b2f86460a5498190e90a6e192459758258a56608e323967698f704ec63d8eb0834b259c48f81a5062d1fd619187f4882f11b420b891e9a9f353c08f8d209f871b947e1848eb0430db4c0d581f8de6477c0c0581d8c7a14a404b807320ba103c1e48d08b03710549e08b270e0628122f4c5e923555c8eb918dc4b0331224c0443a392b60e8c3114217815a085a74cce991d76046c7925817a8b226bac09c81d3025605621f934eb02740648d35811886a1602c07c52b1d61587e80a82f4a25310542849129065e0cc4b0f580d9a0e15941f784f6942f285c4ca537b891e19f49bd5459a8b2344ac05c525104559d660d8db494d729acb3a8a72ad0b277cb4289e6b0135e94bd55807acba07142c446118b421842c02d5fb23295c0e07f9702ae3b0da40154db19b5e36c46d949a78c6618bc4d34387870e5c726d8c3ad1b61445e2cc9117240218a2bffcecd16f12c8e5918331065e2de2591cb23065a2cd2bfacf8109255dd61c297749aa7354c20857d786765ffa308d1370c22018c9785273a4e6597c27c5489a91239fabcbc6491439522604180971fd9510e4ed831d139534ee09d851d08ce0f3427e4b7d815a34ea30ec59f1a925fca308d1370c3a184404f97f496735224a214b2796720cc45938b7caeff16342d5436b879a0daaa76d4ed04c92a46bcb8c6b0a122a42bacd77f2eb15d4650284c727834f04196832f16493f367e697d69aff145c6bf5233a4665d42c01ca1d2176286ac00c9a92176269a935c68b0d1a27f24cfc99f134a15744d04bf9836206bc5fc4f818d0249ac7ef423b9f0208ec72a4a17942e06d44ed57fb8de21b3ab06c6312c195c8e19797229893143c624577385564f5c6a497fa9aab1a2c6aa575baee65d6ab1dc37b2c7645a2bffc9af2ffd04464b38111062d5ffe29e8a031f555ff62f18624addb0f34b7657fb8d065fcc9eb57f9846a375abfbc3cd2e1d263e21b842f0c550e7e1cf85130a0a263a0ddc69903755fd62cf92f1206e194abf9c3c722e95fc62cf862aa7ef4fdc27c4af98c6618c43178af8ae5f5cbc0f981f92e554d6e145862a98274d6c60957ef86e60dd457957ed86e60dd461e57eb878e4552902c52f2409102e02f80650126028420557e98b76182abf3c60d1b5535eebce93e09aeb35d46bd57e59b2e36541d88d8eafc716242c180c7085710ac22657e1a47e07ec3418ea4afbf1224a2453e384fa4aca686c06927c50eee19e91432fb90bd61dd8de085430bd415040a5814a344a17ac2f50236343297ec1d11ad9343697e8d0cafbb37846e183b11bb5494e013838e9217494c48557db842a0fd2becd1412f9d5a8ebea8389296a450407e87f72d46123abebcc0d088230c2beac5270a520e22a2cd4591a595f4e04d806cafa3277422089e4af9f084c1fa57cd8af20412be5c1f11ffd5f2634284632dae0b22be3d79d00ca0d6cbcc57c5889a0412176c7bb05d95f0e29e97bf14063ef2be0c4490ac55efe221843f13e15ef6817920b0e8d5eee0f195d728c95ee64f389e90532266a691d5ef12dd0a861508d229a4b282c2998a1285430a84692508d80860e32641cc8321195e669eb9798af6f183c6d54f238d4a136a641cf2319055ed6b4f831a84f309e46d34d79a05e48243154d759af20ec46ba57b384da4bc2aa6d43d0bc6) (q (ReplayFast.packedGroup 6 0x16a459a8bd2949329645bc8a48949700bc3178a4b172e61c486a8e87101a3714ba78aa70f0e37525cbd0d51d0e20346e285130f0e5db45cb4a4b8c5e00bc7438a4b149261c4ba781f12a99292e86a880d0f0e5db452c402f94965d340178a4b30e2141c28a826513ee4354401875f1d8e5a2c51682212c6d3b1e92180ff251261c46c0903905521ab4678c4612e6225d4173987e805f141c28a8265055200bc31f955905924a24a76961904565f24b7689752b52586c6788aa0805f4354406878710061f7428a82a90c6a60d4763802f0b5e169c2c596eb0d5207c45194ec786da0dcc7638461122e5bb46128f7e9497292cc38974d1b8a5d3c34881f1052218d48e983d90f19292eba685150a2237145258b79a1aa3b344064b3f8562530c5168a330d521664b754b358b161aa4b754abb8c8e4d224d9c515159d09964d98265146b58bcc388b5484cb1ab49b289b3146a575431f86970d62200c3c486dd0db627dc132920c94771924a8a4a35943e61c45ad49b3946a2aecb5b86ad147643549b2880d164657844d94abb946a1ab459a90d5157620046e2974326ca5ffa55dca35166a27dc86a8e87100660a43b9987116f22cfc79c947b0442191c9a48bd2946b5d3428a8abb146a5ade34b96b70d6128d635690d526ca203451a8ecd8f0e5db255dc6ad15761a5cba685151b8a5d0c358936510023b345224abb8c6a2aec7434c6584423192ba6c6351d0d591614997ca954f2a9cb22898a933b25fc28a899cad0b5d34b42574faf2214442898a2686330c642e6567f83f659fa939c51d24e529f6bc98a7cadc70054bbe565b8c76596aa93c2ab2a4d0ace2ce82b2ad9b140cbab53db83f64f6a50ac1fb1429171e0fd85c6a523167cbf9476f88c61dba3c5c33b0f150c4e9488312900f18c440340e7a6e2039a2ecc6a90bb1587618e961c894b1a6c25255558a465d3a710cd812d9912ce2598e208f7b14243de42758c7e09d2062c52901894ba68339554a5971674b71511da23a4b2a68dcd1b235542be97492a8831f063c857565b815a596aa93c0612a4d513e34d944eac9714acb255501817e540262fcc5f05ed2cb6bc68e8d1659530e11694c328925f440098017122e595c3418d59245d595eab19657079d417e01380f320bd5cb631f822d239e50ccb558dd6959f2b3c74256ff8c9249d2aa6d0d510121d44149821ea23b018403284fa872f0a8c88e839691ef164447b837f2df25534add56f99d8e11845984d299a525bfaa2dc8b12a9d4de69bc96f8a5ff18cc3188ad29acf14e41e591e28b134bfc2c443e1a4ea0f84323945a89e713cc6b3563384160bda07ac68101ea531aafbc527002603ec73f42b3856657da923d2eb1bcd1fae404870110061e243f54ab58c6618c455a4265887e1ab48e9828f04d6099403381e307d6491c1fa55a994de12ec54951958792401428d95631ada10e40559194aaf708b413a554d8456594c8aa864f079d522e59396a907325302a24d4c3007a56aa8b0c51507d13e3ec1e97169e170f248028d6d1d0610b403647eb8fd656a41dc91609af75eecb1949f78d5a27dc6548d7b1e163e3a9bcd2250412522a785c2a9263a37b42ca95772af64f6c5a1860d0d524de48be8f0b27b13e3e4fb8d7b055232a498e8ded0b2a55dc3568b431f1e61e4354917ca7af18349ed4f8f85524c746f685952af614a403e889f161a4f64ba9818104f645dc1519379263e025c0ac4d7b93ee37b465485952aee1ab49ed8b4327125dbcbdd867f0c1a4f5c7c78fef05f635ea9ebcca90d5a27dc6f6859527124f6cabb860d27ae5eecbb78b430d6a200c3d5867f06da37b4a2480e901f24f847f78b232ed24f02a24c6ad1d6d45863238746995332a4af34f8faea25aa2654c5930d5a27dc9e280410c8637b46548f8f0766612cc1f4f8fa78a4584a2486a930ed32a635689f70c1a3a924fbd5e70d5a27dc7c798791b02165492182ab27121aa440a8dcf041632a27c7c9f70d5a2d0c60c89f71f1e61e4354829d0d5a2d0caa64f8f9f1e579a2cac6830b2a165cb964f8f93ee1ab417d983a93ef3e3cc4286a930fa27dcc39924293ef61f44fb8f8f310a0a7435686a930fa553631d856109b25ec4aa6530fa44a4c3ac42d87d0d5a1834c41c4d9310330646f0587f853a18341fa587d9f1e61e41548d22b0f31ab4b145835ae86586c915978eac3760d45274f8faede1ab47c744f98a2e13e2845c4b921153e3e9c482af022a19fc19d82fb2bce1584584987909b230647c754f5a9ea586a0e8c0ad03a161463209850a667025c999586ba3ba61a492a5489b0d639fc01d9488a5430274049809f01424a841fa587ba3d25982c3cc5b12f5961de32085912f5a1712c3ac0992b6561ce2c997ad2bcd5866031805f0126027cb0c4b0d8c8218342e044d189a22c32ae2c5eb27a14ae6ae2849d0b1135de4ad92b90c4d13ce2798d769b830c946e05871afa2490ab39c5992ce52b8614b8ae0a68b0c8c9a24bfd83e22ff2c37c293048d61b631991d4ad170aac18d94332d154f5e9eb837d299561aeadf92ecaacb147409c9564a16707cc0fc82bb2cc12bce286850b15e50d5e1ab90b283d7020c0f5986a98a318c4628586b80762472c34cb432e3e5764b4982bb2de9422618e9088b0cf1a348b1412da1ca04b474242d78d2e0a9c16b4ae18526) (ReplayFast.packedGroup 6 0x4b9251acfdf248928860869035046600aa50fc3c9210927c629483c9200a1c2409e92d28fcf49a42d44717967e509a383c2a706191bfe34891d28d571a0408743f99fd6609438341bd855629ea096c6ad13e2168c09681bd055629ec1fc8dc4889707c480043f98d5a16646be955a837b0fe486a88011fd206f45ad844b064a0c74b6f8792889706f45ad86ff07f204b44f886ab193a1c5c22583210a66297a355d0d510023fa435685a306622dfc3f3864716f106f637f83f921aa20047f48691025a16644f886ad0b461aac51a81bd144233f20decb7f037a2912355c6ff07f2435440186ad025a27c42d186ab143e4444510c6470fcf551c9a481e324591bfe1fc8691025a16644f885a32baa1f9c51a81871d0e44a45108c9d0dfe1c5a3f3d5d507f24354406878710061aac50f90d087f304b42cc86ad13e2168c8028a430c8e118488893c130360dd490641bd8c5e499a096c6ad13e218f409681bd0de6409c3f382ab238a08b45aa8b7d2266189c13f83f92ca11f9e09689f10d5a06f437990270a0253dc34886b110023fa451b87e71cbe18bc74647e7837a27c409686ad0de653dc8138501146e1a4435888011fd220243f38a3b157d28de5ad9202837b04b435689f1037a0aac57b8e24837b1a4435888011fd220243f38a37037a28ec192831d128e295251dca3b2a0a23bc1908b84837b28dc4f8812d037a1ab419d85a30c0e2d0455fc6910d6220243f389f1147630fc888862f0c92598c7424a3b9476530251bc9f1025a06f4356833b0d221ac440185a30c0e1aacb578a1f96b610541968c4a8d571a2c59d8b1f146e18bcb3c41bd9ffa1ab431e91950d021684910852b202e159c64e905530666082096c6ad0d221ac440487e713e206f437988230a021aac74789f10d5a06f437988230a02602c317812c8d57287c90141bd8d5a168c3558dc5037a1ab42d1860706762d04aea81bd0d561a44358880d0f0e20047f488090e02480c8948b2f11de2afa5a0c2fb1f2506f635586ad0d221ac440187dd0b46181c4f89621168237140de4e8f94765cca0dec29d0d6220047f495d506763a1489481bd05263e0a355c9f10c7a1ab42908f0b0d0248842958c9d2966167c1d4858b0d221ac44008fe910061f742d1860706861aac3c98a1f24061b642d3836d20aa159417a46ab865227c431e86ad0a423c2c340948512ce1aaca3386910d62200c3ee85a30c0e2d0417d82d09cbf2d6c192831d2b1e0cbca1f8a509c4b61549b34dc5ad1635f617d94e899f338942e78e5e96832d042e88ab084cb074c80287790c8e0992678d37108c2245cacf927080f708b406995ab2522017c03d928f25aa2df4a804c3f8d2e1ac44008fe9148a30fca824c4b965218bc3489266837b2b0c0de8c3f8b3228d25cbccfd304a1e4a5bcd217164e44425aac22d06812cfe11992d48bdf11842f79054966b08940574b2d8a2641ca553c64728c52906520850f154d2bde11691c522b24aa2563cac70a0614245174ac7961e143c5164aa78a0628fa540c46114874014910864719f128d686a88030ee63ce4a678a278c8e088481a49f1944e18fc2d18a43005e07bc4f88691146a435440188010ee63fa431790070cea49a4525822116aa0c14a7a8ace944f168c5134a7b845a518c3288340949f5b04a674a4b8c7e0aac8e3822d2abd290e4f8802f03de289c31f869121aa28d45258803100244443b98fe90c8e18bc5218ed3200e3c1c934946304423e3a525c02f144e07cc0fc851713e218fc3568a3522223274323852b2d860abca649366948700bc0f786911d0e401c5aa858b133928d60fc83292cfe2c8a513c02f03de2be44f8962f159e140434890d510061f745138a352e865e3cb8b832f0dfd28d63568461225e5eda513cdc52e9e5c8c37f49f1805e18d40f790d510061f742d7837306852676155822d245e595ca19802702852646a0394e905565dda017c9f7005e20c45e88a81064a43544068787149227ca32bc6570a6d20c641889f7005e5ce4c389712906320c44fb802f1322126461f8c4b21aa3b1c4068ecd2f19264641886ad0c6200bc4fb8499148614549b2832f152e2cb47478990906327dc01786312d663dcc5f344998c623a1a132c82d19f900be1328a35005d09964ce802f04ca0aa4164849913e20c9419186dd2fa25d6c5158fe726e62cfc2e4883093e326746c0802f04ca0aa4164849901fe4a2436e97d1226e5d6c4188a5d1fce4dcc8fe96f92ded26760178f9d005e112cbaa8fe710121c0440187890fba575436e86db06e64a6c2c5863f07c1126624c802e90635474b9983731af9126624c98712eb648ec9194499aeaa48ec24c46958d2a402223bc37708ed056e5de93b3177d00be017899d0c5e4354743880d21ae1e1c0ad98711062143c57b8dd513e120c653f89892796289a0adc99d0c5e3a1c86b8501005e53d40ad832d14fe20c44c44a49835e4bda4ceca4b133a61c43178265055200bc4fb86ad21aa3a1c40187dd0ebe2a9c524968b27225e3a524d24301fe4a246c09039055233c24ceca4b0a3e00bc524815b8c5e292c13282a9005e3a1c284815b2ab218fc37382c929da545c11596ed149e29ecba1927d13dd056e86a880d0f0e200c3af87dd1d0e2a9c56380b502b606bc942899c958f26f46ea8ac6954f5d0c56981f10ba2))) (q (ReplayFast.packedGroup 6 0x4b440be84490a7a4bf41dd91091836343cbdf8fbc880b18ec2c986c50b7616149689243248d0e1e8848ce283a301fcaec811905f60b040e893db0809074602082bd0d7e1b142c2917c80ff046417d807f0d921b1c0e897e1023201fc17d86c70d821b2414e838709ae10140ff82bb19b645f2202c29d0b610e1e1c3847d2dea44820e8c4892fbe336c26b407f82320bec2c9863b00fe07ec75286bf0d8a3dbc0e8890b247e0abc08a84052a8209a4458940d11860a8c600809723391016202925b19e5074624597ac80ff18ec2c9811927320bec0e881ff03ee16ec15d82c111d228a40e48de72ff20264054884d00fe045c2364de792ba07240d288c31bce3a7cb27853d1406377a6f3d28308920eec2364a298c76164c3788cdb2a26496497e8a290e8e596c49095e10b0123a631d8593070205547389283089207246f3833d034a11b60529459130d074614e89a10b26046417d85610d7e1b14474846d03a235b64ae8d6a83a3490c31d859305921a14156966d2ff2336ca8981d091d30e1c1c0974b059116c6ae597ce88db010435f85b12e15046617d846d02325a4c4748f5505f60a742c9863b22e6579c1f886bf0d8a07fc0fb82bb12ba598434385850a7a35b40be844916fa4424a5c809518364fa44e6411985f60464236c6c922e5046647495e703fe07dca3382bb05f60464a5c94bf05ea1afc36285b30b721a1cb3086e708da5d1c04b954288db0cec74d411991d2579c0ff81f728ce0aec7aa82fb0b2618ec8b986bf0d8a1a1cb3086e708da0cecb5497f9013202a48b8807f02323f944618de9130d11b60d297470152025c055846d0ca601fc6b68521144207244ae8c1b01ca230c73a4d6da7fe35b2a5cd7dd075e1afcad854679fbe124274dcdb1082a26bca6093c1164e0e6407584c91d354486a3383f49ff70cec6d88ce12a65336e3208ffa809f351c08f8d19009e52e2120c11f1a3252e41208cda93c7278c4c39121025626eab00d34f133555de4bf934f13093d5691f81fb0d0655da600d243278609a466e828f044226044c294bd1305230e68784af2a4a06bc461499393263d544c64ae398022b8c5dc868d2cfa458a029c907168a29a46008c0b00a6300aaf4d6092b1706c40d78bc0a24326c44f289cd137661644c3419b815e44840cd958a9f371a9cbfd4425809a3682211c42508463e6a894c9e7225227a2270c65309c157862168652a0ff2b7483f8b16a23710e488d55a9a3ee427c1334f358b221aa41548603244e3ca4aa691790dc248344bd8c9e9e53180c3664f179e523cd432c8f16ab3f29dc57882911ffd56260fd9178ab0b1a9c154906f245a07dc8bc555f8a561bba9fcc2a90d4e0b1c83780f7255e45e2826c269116209aa426c099015a114419e4655a44a4fe418a45c58c86165c0fa85c4896f21348fc84b70caa4132aa8c197282950aea158441181133161b69600893b10fc662849d19464b4a204c409075528ae51685331455553635386f10d991bd635386f4aa7719042c98f0aaa2f164c6eb55158a360f24ae84fcb80763f2aa88ccc924c1541632395018b26401291bc6330c9248daa76c633246f48dc99454d98a6221a2a3dca43052a36f2434c55710d23262988d31122e551763249052a7ef076cac453d38b321cacbfe53b38a5e309a9d7c37d070a4f4a9b3d40d2f5d28962cf8a2530a93e3e3548f8ea5a71454a6c4f458c1e3d1295ec68b28b91bd637886f4a4cf57240f99660a267082c89942c785520b1c837922d03e645e213dd3d9113e0db413d91770fd91d1621d87449893312457f8513145d0b1e15492a924ce0b1cad692afa7fa424c90d82f10152044a954c2a922f241bc07c80f3223e4ff293ec58b2069274626784c113a1499eae6922da45a4fe4932d6bb27f948b617882ef2b0a461a6a9cd5308913d2e29e8a032f7e3d2a906c0250026009cb7484d6a407461c95651938aba2fa2377d39f0ddd323629e8c8d08923f3464184db1f79456664a850d18b144ce35386810d0a4eda7d9c68b0c5e3eca894c9e113ca1a7e345862f0d3d0e0e3b793c7070603ec24a50d7a29e0e342485085887e1d1264dc62f19353ece221864924c91a7e34f86491f6540a601d9550a013110c9d74fb38a62442a579caf32f0a2bfa28cc5191f65139622d84e49fcf4884802955b290a57ec0d1871094fb5e4c53e4fb388c24fda7c9c63d24420f245144c498a1657a253eca7d2d9a31224ecc5d113b13e3e74e80d527f93dfe1e196e694874af45214f73845628da766c22925c13b1e03b95f685d71aa4154953b2052036c74e82f10bc6179c2ee82ea9d1f18fca1091aa9d1b424c1794e5f9abe17747ae4e2581e65b4a6e2d3490c52193c9ff4d7d8892168c1c496852f7e3eca625c37506e62f2261fc63f2a225aacb394931815a0a34498437b8a4a4a441bd83c704aa10425c2c51117b52de60538c408e2f18f48c987170c7a0dec1e3952e924f14a403c892696b71ab417d85a32f6d2d0611593d880e718f4815862322ea01cc3884b3f9a761872597c681226e04e4a424a299452188a58fc3c700552afe03e863d0a525d4c9ec889f12960604113822b22ee035c151926d255e104a52ac4db2975291609b92f094872f642818bda93e3287c34089f0947718f4294943b27460f1cb974a378a3a4ec488e4095812a) (q (ReplayFast.packedGroup 6 0x5aa4040cd6f1eca08e47c1405380fe182417d80532732020405280430576056c1c4936d22ba191435d86c10dce0fec19e415b814a014c021807f058202049cc860905f605540be81f31fbe056c19e914f089105f617d82c102aa010cad68201022a07840be81998d8e1b0423e914a82fb0cf473893df02f9029603f808100a6182417d80a503320e24ae5821307ea0a74236848b92ba135c6f0446d8de23ff213ac01324a5066630482fb02aa0724164928916de045422494592f7e376a052d3990c120becc04981909160cf49ef80a5033209d4426844922ee0ff413542758c121bc4b8d846c83334e6430498193012122c14e8199109a5f6a0ccc29d2732182419e921107fa5f62052c1c9124240641fe912a8103014c03f82fb01020e24c0480a50086402c15d936d004e205432281150d761b043738ffd0a020724461890a814b60241c486092b96490c109833b07ea0a74a3582c90d0a1a0c157940d1f2609d408a901f2c0e538c2b8408180a601fc30482fb01020b0402181550392021c0f98fdf02b6435cb8a80a482b71b1c2428e6c814b0724738914f0a7a306c6028fb71215021ead697b9022a28a2040c07f0c120bec040924302aa5aa419d81c905922dbc0f28c0707ea3c9448591072b1652443248de48103014c17d82bd008203dc24584830102491435d8e6c8103014c241807f0c120bec14e852d07ea078ca5b809923823382029c07f0c120bec04386c70d82208426b815b05820aecad88053020a020408a81172b5a3ff4a50408189ae18240828d070af251644d0857d0c1202048e19077014902065be939d089a100c052405385760b0426b82fb0d8e014cb7289672932045408b90c301c25aa400995ad012e066427c8ffd010237a46da8a6f0a6629b2029d0a709ae014c7fe940b0b6215cc5144daf86d20f3a2b9c4d70ae639b26c3c31504fe0d02029c6092f7228a40298d19ad520cec6db4a298c125162029c57d09ae15e42b991711f9648441a0863d0c36014a2b8c6092d5237a474c898682b701fc04388210ae2490c26b82fb0d821b1c304815b14523004a4681e52b622682514d2430c123ff416482af022a26841d383a5015a026c00b82a3010255024d0c33b020a36dc2bc981682b718240ad948d042a084c8b880292dc626820add243214e135c6008ffd281616c431f95132262056a2b8c4d705f61b043638609057a5734ad88213145204142b88e6d180133ce1fa825322ee09fc18a4c018c125bea514c4d70c12429c51496fb1ffa502c2d898710c7e544c0add6a9067618241fa828f1e4a3e74b54815b035e404c3188a6882b72ee4c2f815a945345c44c9d01f07e9208617d80870d821b1c03f860909aa208416082bb122e56c44c98105089259348b4971b022e100c0be4993922e14f43048c1b14520cec4c94a29834a28a4b8d95230dca08b45aa91c701325e02514c1c90c122686a2c97b890430bec04384d500fe208448b92430c120eec16486850d062dbc24984490dca04144ad920b0c450eee19d853d0775264eb548fae90430bec04386c1057a03fc23f80f724891236a3583f4810f01fc30482fb010e123415d84950482208437881c929f6264c48588c32dca526408a90c301c25aa49109674921744a44c383251399208617d8609091a0aec12084951042242c4ae899329ee14f460d8fc693270bec304849529f6072485384490b62230cb72949921865aa47908daf182630b2485cffd12152086ad688212f7204540e488c29217429ca0585b11216264c4619499022e52842c04993ad520cec853940b0b6218247d68e431a0a260608e8d2c9217429ca0585b1034a242c46145b1930e26c44f489cd2c1a16c2485d17116a9208630495ad2de204541d282f52f72230c304892122e2194c41088e98a42208a410c9210356529ca8e90a7053a502c8958f8d095e205c36f832f0f0e43ac55944958922125433e86e30d95123630482fb24863efc164867f055e1b2c08a86f10392257419d88c3135e3eb21cbc40504836134a5c408780fe182417d82c1010e0904bd283a505ea0e5c378848c872f1824bd283a505ea0e5c246c95d080a01ecc38440586765aa47d643978c121b2c33d8ffd080a12343728517072e09ac01c8d87235202021cbd40d072d16c61928820891b3ff4304984908db5f8cb094405a83a45c431f9513072e09aa120c07f010e0af430482fb0f4e090437186f10d765c0c29e95b12ef20bd419d83bbad52306c7d742418f4e021c15e860905f61b2cb8d867d0722072429e84492972306c79988ab2b4a57d46174087a2720b0415e860905f609043d380870cfa56c482b82f50392306c29e852d1e6622ac0e881f11a31090614e86092b9a5f3a043c29d05820af430480ff07221e9c2468525039214f453e8087089252e4296951d183644a47a682411e6502960528993130107464cd89b1260227320bec1c9014a51644bf8981130a0466501930080ff046417d807f02fa1b2436386c127b61614c34829d25d6411c109839b07e905f603f811905f657642c9863b13420fc44ae817d03f64f6c55f93a90d8a089c96892fd01360a8c6b5417d80fe0bec31d83f10b260744aec8119080a15840ff81f7057605f437186bb07362054343964301ca5fe4054924082fb15840ff95d90c760fc44ae85930b0a) (ReplayFast.packedGroup 6 0x105e1d796a70afd01fe07e807f03c6575c2f385dd082e25743698572882f1a94343852310460ce629183390c5613bc92543398a46523c2bf816909de508c68d407f81fa35b429188230d4a01fc13bd2d70a460fc407c86a5292649742cc86870c02193c30a8651224a44ac1a081ed84ee37f203fc52307e21a94a47857f02d205d4295942300fe00a42ce81ed223618549ab407f86765aa46b580f901e603f4352979f00fe55042964163809e03f417d80530d4a0af430195c70d8a0a74889900f2b9e058ca5483ae82c7013c02982c1249e572417d829d01fa1a9415e86032b8e03e4079816303c6575c9a441638d4a444cae7924f053a354488a8097273a6104b15949306d65aa42a19674809f44e4160805305f6058c0108093013a027c6c081c5041e013c36481bfa49e0fd2027c021013e083c04e83390126586415183f51ad6180c027883f108621946fd883a82c70b0415e82fb00a61a940b186c9037e4a2407f985687770a748bb80c709f106fe0df97a52d1a1a941fa820f051602b41d08756837f5e94b4686a521b616649094163857a0bec02986a502c61b2c37186f1037e4b2cb8186872dd600a4241921303c65ddc12983ba837f014c17d86a50d961bc40df4253ac3e5f720dfc95d1bc1058e17d805322720b0415e86a50d8a058c94480ff037e1a1cb75973f082e14e4129980b0891094e352928901fe06fcb7586872e7e120c36a82530392118c1d7881d2fca179c6ba980b0432013c7a54253ac7a094c1d785e7257d14e617d8053057a0b0436281630d4a4a2407f81bf30161a1c24096eb0855105e20b8c1b0a7a14e411997768a730724b548f9d06763eac6a789e2882f1204c05842a82c70bec36280530c060b0415e86a52d1a5e94ae3853902c6257420b881d2c7a35ac0f18f852385105e4ae81c900a60bec30186a5057a571c16086c5227215f42b88417053a54742968f15052220da20bd02729ee105c43ccc1b1bbd15c64ae81c90afa36fc6ab958b14d5058e17d8053057a0b04362853902c614e430186a511d2571cbd285712942247c06b94d3307218663a085f48ae30ebc43c85e70bb60e8488d983882c70b0417d86c500a60af4352816311d210eca50891f01ae56e4a699513307218b429590250e825f8c34385dd1ad6351c257857124be26c22b8c1af2a49058e17d86c5057a21e441182bd00a60bec3018879291e508c09482c12d1a45c410781ab0d8a1b9c31690a701d2502c30c8d6b095e058c2b848798a2e105c2c08875a822508a30cc2fb0d8a0af430c916d2fc5186628b84172eee22c42c045398c061a94ae397a50a7207244ae8619103a40546ab884d867636c44d78415036254a240ec3af0bce0e848898d6a8c3325742b945398c061a9440e88e92b8e5e9419d8619085660e429c83a11b6226bc5939535278212f4ad74619af4a186240ec8e91f3a20dc85396a92f4a502c40e86e70c5a511a41bc9cd17862eec52b8bbd0c5e12ca40ec6a50c33145c81685f480a7014c40e8d610582493c950861900a52076029809d1b02027c19c801f022a0084109809300be018417d81c5103a20dca2c86c91a1e353c66e887510f20cac43e4821a49e4a8240ec2c100a6027c04982a325421866a7886088c2f024c04e81c5013e0ce400f81150022040441b88c30d9251622d8c1c9183614f47db89e5130e26c493789cc8afb27944c389df136227344f0832f1271021eb54833b010d15ceb54833b1b6515c6a928986891b343c10ac33b014a12f459341e5aba25f5a0cccdb3014b341408e8d20810f14f4b3a407f895e0a449808eb31ef62d22029c07f05f6182402980872732029402182c104825bc49b68201042a07840cc97d503ca19f486b42418576010c0f982410d8e1b048078f9484835f54b518383201e1aec8ae42158582010c30482fb2b5a4db4bdc8201022a08540f08198814b014c03f80a5010d08e60c295510305079619e86cb103a1bc41c38184814b5f5417d80a50592079460097612d461b1c73640a5afaa182417d82bd01fa571c1c495cb0d761b9c109848c810f014c03f860905f6029415d82c1010e090436386c12b62041424583f10af208e413091a6891757ac224423987e215e48d3840329a1021e03f8053014a0b0404381f303f208e4b7289672932045c86196a924e602a405595552ce908e6029807f014a0b04043848b05f608e4a4984d68917149ca9142398c12524c10a8238872f45aca0a423993ce27944f4941913c1021e03f8053014a0b0415d860905f656b4bdc8087022a0854360823909ae4424c35912d1836378a11cc609042a0fc40aa81c10af23464b7895ad123e5cd40b5846b0d0e18f430c86172386241c1948ae2842b344c4c08de0814b182417d891d014a122c378821524860b2433f82af03ca1b2c08a89a122ae0e9ca5f80ad13264a7210ac2fb0c122474052848b07e20af489c8239048211b436095b1020a0e5c10a809909f302b4abf43978c120414679833b1b6e530459395351b860e644f68ec08473029448e86091802078cb02821325c205f66db93c12a6a0dd46e140a5923a182417d80a50472490c0be4239814a247430482fb057a524c4ae84d730820e5a0bed49302b7257426b8404814b0a7430480a5059207941fa40a5853a182417d852d07ea084c0f1960525c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cdc9fa40818a460cec040841725ae070a040c5230101056e12e829c82ab013c17d80530d4a0b243428683037e17f40aa804505f6014c027924305920abc08a81bf02b6135c16485fd205e0b2434186850d4a524c14e83f503c64d6c959415b8bfa0bec35286cb05b61bc44ae815b1f5a5f744d7842919c612320dfc04505f61b1436481bf2faa208cb5141bf85f61b24362804f008a0b2492181e5037e25742b9820f05b607b2107c4290892338c8068403017507b66d995292a6a4f041ba9008837f013c022924305920abc08a805305f61b1436483f1037e07942f085e7055a1a0c6b082db03da403cc2941eda05e18fc315829d046a0264056844d2fca35d46b58219095e35941488aae83cb0bec36486c5009e011416486830d0a490c6b081e512ba15cc1d784492e9240341f7979a83cb0bec36486c5009e011416482af022a490c0df82db038736c44d7953527820854ad741bf8a460bec040d4930101011617d800f0d92014c36380450b32021e15d86a52296058c7e486fb015a573a022c08705f6003c364804f00a61a9416486850d0617f4022815586b240fc90980ad2565011615781150d0a05549218917003211240e4833b0a7a51640224087837e003c02982fb0d9217f41568683010e40bc14e83f503c64d6c107408785f6003c26b846d00a61a9402786c90d8e01fc0df8e6d010e490c15784d70d0a17f4817970f2c0e04543728501205e4adc8d583a10be6005c0e194eb07e9070e9219541051e337420a945924d65d54b0690131309021e1569171041e264a03fc6a50b865c1cae5820f051602b481f8cd8801f013c17d80530d4a003c15d807f0d961b8c043937b092a123c0ed80431f921194bcf408785f6014c352807f0d961bc437186e1001e0aec0278087038624d40a1d7dd25ae0bd2043c2bb0d4a5f8464f80ed03fe45f481795cf25ae5f4a03fc00f057607bc17d8053009e180c362807f0392050c738808703da079408a93370026009c86b41ed9ce2180c35281ed008620541c690d72e3645a4a35846504da101c1fe968b028e072429e8a03067626bcbeb878b04763d8a0f6ce710d4a52ec24884492f7e0ebcae780ab086a2df45019747135e3ea20f2cd0f097a133c5f28c7f18ee2a5414b868b0c5e4d7c9904087810e5b942d8414380fe072417d86c500a6180c00782bb009e070c0a188c3022a045c99b82752c9a40ec1d7414392ba180c35281ed2b5a5bc480581e50392094c96b964d1aae213448f8f990285094e1d7902f0bc2551a0f6c95d0c060794a7b8a7b2fad07960e48d7d1156355a0e1c95d039215cc2be96e5118501fe17d86c500a6180c007804f00fe39c4ac1966708c6147c02186e7071a0ff4b3d40a5852e2b5a03fc2fb0d8a014c301800f057607bc02786a5014a5b9453d96f1201601fc5be939d2b9e23a40e141d185224d120e1c44d075e601c0e8851704425a2a03fd6f1201656b40f784a12386088447481d100fe070ca5094d30c32454a0e8caf9214e5474a0588370f3e1b7c3bf876725ee06ac46187e91335070e1d785810e8240ea052c2fb0d8a014c301800f0576013c35281c32b5a5bc408a900b11d20292040c33b2d5202040cc843b275607420e1c2fb0d8a014c301800f0576013c35281f908da457405293370be9029619d81c3014a01fe490807f2256105a052c33b118626bc6d895cf25ae604203fc9210aea573c1d7400f809e0bec02986a52486003c36586e30de20b240e48685055e17f42478115205e257446181e4801f003c0e481bf055e045417d86c5009e490c16d807f12ba230c4d78db280ff07249218e711f8645a429e808708921234022c9af14065efc7d4400f837e013c00782af022a1a1417d86c500a6180c92186a5008a179ca6b92b3013202a405691710282230c4d7807f0a4211b4b6286e70876100c052407f8712070c22683ae808b0bec0df804f001e490c30b82af022a0ab434186850d8a014c30186a505b607b414e807f04a61b9431e92b908560e2402297f70055094e373966d2ce61484817861f08660e247fd929f075d01feaea96a90386148403f41ed801e0abc08a86830c06490c352846d0712070c0f694a10c7e589caa080c1187d07b634283af205e1784b87842b0dca59ca0e1cf9d2d52429c41b940b033258344d8898730ba26ea0dfc04f0591020619d96a903320202052c1991bd255da040d601139901fea5390a7106e0a7403f843b2c0202946b5407f8afe523cb2e852b035624848b891af03a2205c0528e532a3d013e17d8053057a0b04027807f0d921b1c07c80fd0d4a06fc0f686871fc60de426b84ab25e6020481686d30676070c21d8db72a6a4f04a4983750f2e54ca0e1c2530209020635280f907e206fc36981c32d520cec0404253a05e573c21a964123324a72040c1e32926020429641ed8d02572404f92b28387493ca3593e304fa097c151809b0386031c0f692a2837f058c0df95c882c71a1c7f1921280ff013c07e82c1057a0bec02986a500fe1b2c37086e30de24c647a4895d2b8e57243438fe324261b4c129840480ff0bec029804f01fa44e416082bd0d4a180c36295c702c601fc13b95d70bce17741d7848b0d4a1a1c07e95c7075e078c1f88339201e100c0f186d31ff509de03f80fd0c0635b429188230d4a03f4ae3852304ee) (ReplayFast.packedGroup 6 0x2ab45ff832d063a43443bf877d0fba1dcc7f4881d192e18bc83985a9305618f40f6481d83f658a240bc7970fee2ffc196831d0f2e43443be8fe90efe1dcc3ee8c970c5e16a431f81ec8fef18349ed4797963a2ffc14896d50efe1d7c196831d0fd208843cb94650c8e4e7c90c479797fe5b543bf875f0fd2088431982910f061c043ee831d192e12bc0cc85a90c8e49f462c478b8c8608b4a8b43d787ae46c23abc68d30ca31d2229c50308a51d0634596448e1304fc74f41c3852618cc1938c9703e235542c581c28df75a1c50e46d596aa471c146967089cb12e4272466dac7e3672330c7432d55195e2dd838886830aac1a0462b8556361a2f1c5e30516486a169c4590a0a0b4c40187ab0f7e54648f592e68c331b6c32b89d2896f14c425b46178a6234f47d8461588fa0e3a2afc1b10a1e157a036c63d00d917f601588152e3917d635292268be718cc99445eba7065b4a275c45b242e191c3748747077213aa2e1c1e328c916c6299803a8b1f164c4828af7045a473cab197eb25aa4a3c8f6922f286629ec7f296c68b0314bc448457d8f9200f4b4c457585f21a9cac04573a44e57e22b8c6a51e51150e32185930e3a08b4af3957b2ab6512229cc2a90d4e40e4a0381f71e6a48b2296d45f2bb9123617c86f4880b07ec4fb42ed8c9230da01dc2ed177a00ec67f8c2085db2ef4202803b06520cbc1968b4917160aa48e1922505d910165de803b261200f417c8c230d6220243a8840513ee07bc0fd940915cd101601e82f90809101e158930f2d9d00ee5de803b169212345c5832d080d00ee2468b8b065a0c7401d864719fa20b427cc78721a1123627c91c5091913e601d84f9091a24549ce828d0b320aacb9644f98a5a0ca4203c4f9080e307c317803b0c8e0a5c32f87f10fde1f747f486ed0cda4e942d4452d8562471c24644f9880e1012246c48d15cd12be31b9328891b101c60f86370076191c5de81f1091a308c35293290fe61fe4257874f0f0e2d2417c8291043648acb6a820306521bdc5c5448d880e1ab420244078076191c48a848d080e2b9c2779413184513be15486a90b22180c17c91791e5207dc0ff896f0dc259842df87232649125635495bb056245f2246c407091a12546118bbd15ce0a4c3528b490076191c01e83230c661b343788c1d0d3a0cbc8f292dd0aa61982257c3230fe21fe43af878712a648ac11083290656470c5c54495880e2b9c01d8647294661b2246c40715ce18cc01d86470c06308ca5191d4880f07ec7a1860313ee308a1eec63f269202960f19672807700ec5de840715ce0c8c14880a5169216640ae8c1f0d1618dc0f8832f24560744809877f0f0608843af8701206a4a1460183dd1fb902965de8b49184614dc3c08805299900ee5de86a90076308c202863b13ee1a44b3981ef0406568a01dc2a90d521664343891505f2122c57380a5053a18cc0ae8c1f03e23cfc246803b04010576b358cd8807733045de803f1fea00eca038e9514da38e45c5815d29b512362cc8029227e07746bc448b85f21664354906f2ca63a3c656803f3085105e01e86cc880f18fc2cc93492356078c817940f1aa2308c356840703f61012203c6ad13ee183a202cc23183e0d0c30790d510121c0420286470c9230842cc86a90bf217dc101902f235618fc573829303e243ba202c62f0cbe0a5c5de43df852e0f7a1f7c6850cfa58ca1efc29315b90ce65e3832d17290c3e0fe81f500550af629892d8857719ec3418c5f286d09de343903101c651b212fc28b296e17ac2f182dd0bf9094e370959c84830be401e423b8dc20a7487e800b04d108d658b81b515b9047e08f8d5a842b01cc4f8420f8a3618f48ca8f0a838718cc19381c3144e40020f6c67518ca49a209ec68d2bb501ce28e863d0792287c384813d0d02405c03941e5a2aa596c90041c3864e53b20dfc68d1ea5066634586390fba1d7c3cf927707be09320bec22112a5058e0fd8abe82ab0cec6ce4121a96a52548a0839a822f00ec2008200810f0c3c765408185260a5c4cc407f9a1e01fc8cf81211a2d01fe67b8cfa80a70a5c1498ad4809f353c6d94045844e09a201ec2fb00a61a9402780451ac200f4c3485910c0601fc15d808702c61a1c37186f1212a4c8c920407f8c0601fa01ec04f05f601146b080530102045c0aa92430079055608b8d610d4a0aec0aa80430482080488f81e102c50556a6384950d021b1c043403da3ba247494482ad0bfa0d648a8802b205e478c01e95f6822f1b1436487f72702229423180432bd60e32040c2fb00a61a940aa82bb126a020408b90970b32058a08bc2fb00a61a940aa82bb126a0204022804f022e135c36581430dc6163c0cc411786760bec02986a502aa0aec49a8081009e01143788523010e1a0408b817d037d045e08a93f5022d06feb5483f102b60cec75d8f83052e4e9a040c2fb0d921b1402981550576013c0228d6101025b9435281bf26822574af5844903860ebcbe195cf2212343a0e1c53d12ba21e20dfc3f10a46425c35281bf16fa4e7495595cf015e0a342cc8d50837f00748e184a104ae04dcb78846b0be90206352833b010225740df96a90332526408a8fab2762306a0dfc33b1b6654d4ad793c083330cec85396a9033227944dd89b113c2277c4f389cd0a160c7431784a48103148c0408115022e)) (q (ReplayFast.packedGroup 6 0x142c286854b23e62f223abc69d081e192441388ef065200743a4c331065e60c238fc19d28291bee31f826b216201dc7b945eb9b7a290c37d85eb06520cbca2b909a8bd7103c7f08163191201f432286d90dba56ac116965103de0a3c1a3877f0bd61df237dc501081e36f47f086450dce01f452186d90dba1bdc19686fb0a16140c14b90d119fe1e0c63487010cbe191c55f871f26911bee5218dbd0dee103c7f0832d0a021914373807d157e0a5c67f871f305a2aec37d471f844e1d249038f710d8a3e0a37dcdbd1486103c7f086f7065a058c644807d0c8a09a494381ef217660b42cc940d051e103c7f08163191245dc3f6836d053d1bde5d4937c8d972b242858acc8b2b1a7436e83310dda20943b994cf155243222c7d0111951103ea81840f1ea20cbc81e8a790dba434427bc77d1fd22e5a225d5570b26556c115882f070a597a207c40f14f240f43798f98881f163ca818297089653fc3538a79207a140417c84f70d9a3de437095df22ee43dc1e4840e8b1f0be422594ff09ee0bac99244f7951e163c624950309ee541c67f458f85322a3a27bca7915ee40f2225c501207a29e44ab844b0ae60be427b45738c821a9c64f8591070a4ebc34396612a5647c227bd503052e2a3c3248fa3220e3de2225c50114f2190437395030d4e180c36186c5151e33fc1949507056215cc37b42c78d4e0be416343838d4a1b2a11fc529263e42d427b41c38e3a163a01bc037047e2edc0e1807b83f6150a01bcc97038618bc5ff8037155a01ec63a85130d1a0c9411f8bb707060a5c8e891c280f7112c64b868b00f5112e2ca9767038501ee2ca81c317fe00dc5568325047e2edc64b862f0df62bdc03d8c930a125134412844a8df7325c11f8bb70562070c317859517fe00dc556832515ee471c64983290a1235046434595838616543458757192d165662c81c30c6200dcc15823f176e2ffc55683252c6a3fa4a61822d0c7e112c3c58593013250346e5444b83de070c5ff8037155a0c9411f8bb7192e292c6aa41c3806e2ab40e1851318ea14246498461305608fc5db897d2aba112c07b91371f25112e14e8bff163a0a54225860d1d2d112e01b8aad0386144c63a8509192660ac11f8bb712fa03a448b838119e1070e58e8bff006e2ab4192823f176e0a440e18c5900d218e414e844b0efe1d7c3cf8d0d194607bca56924288972ffc14880370df62ab20e1cb1d0386325c5ff8291006e2ab4192829d0c66112c0f783b318ea3a4c3bf86fa8897070c64b8bff052200dc5568325047e2edc4be82250d1a330465f8c7505824f32112c6332661070e5ff8291006e2ab42d1868b03e23ffc0e18c58806f089464a871f18b2110401b844b17fe2c7414a83230b2a325c3178dd88e3f089492442cf901e1c7a01bc595192e08944be86f32bd600dc1b682cf0c0b149c07e9522806f089464a8595192e18bc5ff8297047e2edc37995eb18b258943f78fe90fe21f7452580368b2b08fc5db871d163a18cc5ff83230c76089464a86f323061b9caf58c750a02316434687fb08821c047ee444b844a325411f8bb722b2140c4f88c9287af564415581371e765ea482f4225844a1fdc5ff823f176e0894155931d12fa2c7431983d718b2112c110859503de07dc0e88329284e1834a8445958c8218345fa444b87ae316411f8bb7044a0aac4be831b026e183474f43d7847e2edc1558bff07ae08848e1831b065204ec9158c930efa3fa43cb43d7844a18cc5ff83d7245607443be81ef1fd22d0c2ca8c750d1a47621ebc23f176e08944be8329102e12846498129026e0f5c3468c7501fa2d0c7ad901087af141c3198bff06460a5c11f8bb72896400c36f88130f5a07bc3b3906124862d0c8ed80e918ea0f5ca1a422597fe325c345822518b218d4225822107062c7419181f10522074480188171925112e1128c59047e2edc15591c306360ca4094813b1926141c9b18c86844b325c5ff95eb0dc218bc112832908962c740f8922b03a21dfc3be82210bd71f747f487e6889708fc5db82ab0a4625f4ac8807d1e760e0c9ec9287286607cc13f85ea870708fc1168bb6844b08fc5db8c9717fe25f400e91c30942324c1108233026e04cc1c18c750a0a112c58e9591044a17aa225c62f052e1a2c191844a8707148c4be8383190e14ccaf585670c0a378a40bc329047e2edc5ff8893065e2dd23cbcc870a661bba2cac23f176e141c2888c9318ea557c2e643058dc61b8403894e1259d08fe5ff897d065a1e5c0f7823f155a0c1458e81f1192e2d0c2ca8c750d1a458c2888b0d18b10c165ff832d063a0c143bf90d0860b1e5c0f7823f155a0c1464b862f0d162ffc196831d0fba1dcc3cf829721a21e0c3be87011fd2199431f8abf03da31641ec85a6860b08fc556879703de4f5a11fc14b047e60ac182877f102e2c7440e9073192d205e182877d1fd21dfc3af814b047e60ac62c879717fe0cb418e81f1052218e40348c9728de092433382212aea1bb2182d76d17fd08fe5ff832d063a434411f8c970d16052c3cb81ef05fa1dfc1828c75251218bcb3c8c930ce31184a8a43058efe08fc5968c96847f08fc40e8b1c847f1e5c0f78bff065a0c74b6a81f10efe1df464b87731fd20ecc63a8e93047e3ee4182812b0ce2324ca8286ec8f2f205c3cb43078a5e04ac1834817902e) (q (ReplayFast.packedGroup 6 0x31b4301874918dd1b2e0678323046e0a7414a86cb19920892365c1ef03e2158463645c58b8a2e8c36580cf0e8b0be42e046cb8c661b2a37bc1af13f51b2e6388323019e3a1a2e2c323019e18cc2e28e8718e1171614a8237019e0be414e8cc12d69170614a8323046e40e414e81ef198208922cac323052215ce19792188a971484291802e8a732cc4959450bac963c7c7974403880655fc92e4497adc214f2207c101007e40e216bc497007509ce2bc8386842754ac97a41ed85ae3882067c2130c7a07b40678237081e1b7413989f114860cbc34e850b191251ec3a4834724325b743bf86470b321d7c9c886248a1707b42078213019e08dc13989f10d3a290c19786dd0b0a1bcca3d874924325b74168c64702b909ce10981ed04e60b440f680cf0dba290c37b8c8906561a7414884f7a97a0b56834921885a307b4166833b05a2290c37b832b05aa4fc409481ed0426290c34e85a30c7a033c11b840f0a021b7414881f1053a48647a086472b7e5eca16aca4303da033c3b9877f2add0b460f6821304e709cc1e4863d0dba0cc42ca86472cee189c295822120ea439ca67427383da084c067983109ee55ba0e9c32b20f6074a0f6c213019e08dc20781ed213627c42e082d5052a0a741688b6303e2142c139863d0792445c19d832d1e810b46207850103da3d2410980cf046e426c4f886410b0a55ac59f82d10d8a4f9a285c0cf05aa07b414a821321361b6436e91fb0b1a1f749c587f100ce18f41e496950cc90b560f685c484e707b45b2850b16e107b6109840f04e60b54ab581ed0dee103c673821305f24c9407c80f3226e288432385391486033c36e8c8929d212bc8e187f9065213e20f6c2d51486084c0678237081e140436c82fd2daa0cb430e877f0efa1f743b98fe903da3d24ab582f9195a4f9c0f785a9191109ce280840f04263cdc2a5863d04e50b46365856084e7169cab5424d8c0615ca109c213049a310c06782911fc2103c1398b5921aa20343c3934b21d20ca43a24273849a310c3488213019e0a4436e82730a6d0936067821305223f8436e824d03de07c4b5f8cad16b20b441a387830e02158430185f30c923102126c0cf04260a447f08237081e140436c86dd2aca3d242d38b5905a20d1c0e8877f04421d7c3b9824d00ce0f943cb93f10252060c14e833b0f633d041608f708b4f1a9c17c82a922f241bc01f85a68eaf0ac409d889306360ca411081d08e931a84197864924311d1644987968d970f240f245c1964a142c59542d58c7a3f8211fc647095d04f603e881f0a960f2432290052ca6189c34086830cf6089ca42823f12f65502067c40f027a17043658c431fc2033c16a82d791260ca464e852b0f610b5609e85c10d961e5c109832d0c7e3f84621840f0dba435464e9111101a14ac32387872ca60d1c51b828f00ee07e413540cf8d963f8426f8213027a310c2e0840f02961b745ac86970d62200c40087730ed20b3c3cb832b05ae3f6c9f882d5019e4782167c13b045a0b3a365c13d0b821914ab5840e8bd7435405a832d100620340d587730f0e52741a3828f0252412c94345c1827a17042078dbd15e627c4365941b065a17ac2959823222117ae09e85c1081e36f457989f10d96506c1968c9c8b832c142858b18827b04f4a0d85c1156e1b7420785eb15e627c4365832b21a21dfc3b981d28b8317ac20785010d4e3d24656932505520be407c80f30b4f4abc17c82a912ea44ccb5e454b827211a4a42413d8bd61404207813d1e6e058c2a58e210b82169c3a4850b0e8a2e923a4c1630e8a2ec22d3c5c1081e04f42808f370a96388436c85a7081e60c43a2c07d277a191455f859503f207cc32396c28b83103c09e85011e6e152c0b18b630b82171659b850b16791706207813d0db2169e14b807d157e0f2440f81ef263e0db43a2454b80fa4ef43538cad05520be40f9897b2e5e0f149d1427b8b52169c0f7827a85a3103c194832b003a1e5a109d417170a2f3a09ec40f0a965afc321875716b204f464f8c41040a02dc38e8748827b1d5c5ac854b2d7e1714280840f1ede3cdc2e0813d0fce005c1ae881506b634a435b86a50d7641b427e896704260b4209ec69d081e1b7409c93b10a5648bc3a4813c8b83152cb5f8501081e3dbc96f84490b821f9e3f3838a8b831a0c1ac81fb0b811d5e2a596bf0a02103c79b82a90ead170632185c10d8a1b0c2b147e78c8601dc0fe87f68eaf1a9c2e28f6f0c861d5c09c87e730f601dc3fbd5e704d209ac020945a8b8b4bac2e247e783ea07f4c3d47578d4e1d5c0fa95bf0b2659823abc6a70eae45f4af34757a626579a2a5c54b0d4e140479b840f195a0aa417c875703de2de23cbc797305e2e6a3cbc50b2f051d5e3538cad264a0aa401f92668a97103c36e8b590d3a38843a4854b0a5604f69dc94170db21b745e7813d17b5152e5ac840f1c421d2419d85a30a964b7c22483891f523e9422197ec8a972d642078e210e921d5c620869d0a023cdc36c854b03de1e5c414870127621bec93f88b104a208acb6d801722391e5e2808f37081e1bb4323863f0b321becb2993490c4622c412883cd2db5152e5ac840f1c421d243ab8c410d4a1a742808f370c7e39b42cc854b10521bb432393490c461e2e0f183cd2a7e1b14b97454b8db21f8438085af0a965fb4609454b8db2) (ReplayFast.packedGroup 6 0x12046468d110dc210aa26ec645113e60dc1354475817e0bec06186a90582002c15585990ac2034c34384dd08aa0b040748d8107ea082cbe48d9b00a602041ef84cb08ea35bc0f88375265d161e4f381f11335137605f82c10016034c1a7cae11b35030e05f82fb0582002c155860d261e0fd205fd7a3018640e405f81dd007e0aac6c0973f2fce166c34397b703f658eca56983f0c7640e40fd868f03de002c1a797b1099a1acca8e8c05294a3a12266c2790842341c79143f39832073626c8fa0818703f4bd140bf80160aaca19831b2eee3cf4a0880fd017e306426c91871eee4b9404040bf8eb2002e14e800b207207ecbdb400b853a444c87e82ab1b020bec005874d0132030c05f8753062a0c6c19482e305c21c14307886503de0b040ad945910f202ec57b8d691fca1a1c2c585870b32189cc0183f3039a006426684dd1bc10fcec01836d04ea0fcc24784ab0d6a200c3ee85ab20a2286243cc29d1b020aac87e911305f61d3405f87530e0a183c18a82e110ca0b040fc81f302b60b7c171809910f200ac1b283691d165fc243cc0272c9e0f3c8af984490cb0a746c082ab21fa444c17d874d017e56aa3a9c22d05391d36b73973a8017444c87e80c722ee002c870472fa22652a2365c3270d95134e26981870e5e2b34149821f0e9a1d4c3af87f9170220c63f4906926051e563018f428e5f2e042698187171e0a5c4e2821f0ea61d443fc87832d0e29440b18b9b0c62350a269c1ef030e27dc5d98cad10610ede6c686c91b35061e0c388651061061e5c789c517022ec45d984d30d6a200c40581870e5e0edc1b683731736295407480fd2c1e049a1dbcbb3171e271426986b510121e541db86f3087e602c5cd4187938a134c5d8804f019e061c94a486597020be4432947f138a0724b078d4c90cb0be45c78bb1009e0dd46cf884d85f21a9c154979d22b920fe29990cc906f18fc2cc86250c46078c6a8842f06c24d5a418c03d2a520552417c6492429209e67c8e7a8bab175456048179faa416a407c3d110611fde15496ea8f9b536436c945c8def0a5ca6d43838c060e0a365c5150c721bf2359cc0d15e229dc5e380690522328cacf466f80fe30640838eaa8c5727d4a4f89948a7714ec27d46198702182a2f5ce9f071d17560f88b7288071664a3e41fdad56518a07ad705070237ac07a40c183025704060840283eb164cab181f503fa53cc1e6802a8b7f61145be913489ef08146b940ed8b2216fc81f80ec88f30cb486843f98d4e4cb20eac53317dd06de19491c52a69061e31786330c5a1b6c0db88b7134e2be458084cb0d221ac4401880d0f561efc3c39621052e340430c90d121d25a1c83f8abd0652061c51882a923860c5c0398133046204a45889383236233140ea41b78c6218bc36d81b70d221ac4406878717a20a5c86890e9065247145ce41b78c5e06dc34886b110121d441fc8bdd0cde2afa0dbc3f90baa1b6435a88030f561efc20d880d0f0e18bc0db847906da514c63c44798c5e25940e7894b035618aa0e7d3a3078e28ec1608b411b9d06de40187ab00fa1b640db80e908f20db440f41b790061eac03e86d9103e073c2949185027a06dc910441b88b2106a1fcc3f909ee175435a8809101a1d443c385eb0d2218bc3598a9f17de06bc31546b38c5e1ab4359893d01d2298c9e2866f852e07bc10f462b8c5e1b6c97b8bee8bd718bc35a880d0f0e275c31786db052e186486890e9136e0ca4a2b89c68bab18bc36d84cb0d221ac44eb880d052e1e1c87483471902271a27bc62f0db627f454686910d6220343c38a4917b90fe631785d509ee2bdc503953707f117563178af7138e175450383f88bab0cb44eb44f78db2132c2ea86b510061eac239866f09ed1756265862f01d62bdc1fc8a53065a440a27bc4cb0d5e200c3d5862f0db2115c27b836d0baa11e227bc45708aa132c31784f70bab03ac54b44f78d5e18bc40587d510061cdc36c862d0db64884a429055103e4be480b812900ce059c55243d38d261f342ea425da1aa20343c386db2a8a444205ac5212421013e5ed84f715fe013c05a82f92b1231b415482c303e607bc837803f0d4e251406785eb04ba444c127825b072e0c741928ba315160c54870972b2dce45dc1b4881520820f4c61e4397852e18bca26874d0efe086ca3a90d08223191c90c40b7a09e35ca027cb6117b602d427b8aff009e31b432181fb050602da027cbdb16c20cbc27b8aff019e2f6c5b082970c5e1a2ca6e8ba30d96013c127862a809f033c5ed8b61052e18bc34594dd17461b2c87e804f237e36da027d0fd016a0aac16182c90d9204444fd8397237e013a365cbdb052e00f46c645eb852e02d42e2c2f91b1902de6379403065e02da05ac5c518da31c405a8b5a8b8b31c427b840515fd02d66388bdb09ee2bfc2e287f717461b2c05a80cf1d0e13dc57f8635187a17ac37b8a8a8fef1b2c27b8aff0c7e2514067822d28ae0ca486a8e872222203432387872c72189c1a38c6d051e18d4b288c3d00ea3dfa365c4f715fe0c9418e8a8b174659c446294568b8b101463644f797b617145b086cb17460cac06784f718da1f9e345916289ef0a442e28b610d962e8c19583230d3a13da365c63305221b2c63886890b8a2d841918797819e42a2365c2950c6617145b08323019e1b2c8548b610d16)))) (q (q (ReplayFast.packedGroup 6 0x1a6c29887cc88eb0e0423a80188bff0a740408f7689c7141c22d8533298a326441287dd0f7e138c2ff487d85f24fe243cc439092d2196370904d2a9d213615483150942501c81c81dd244a04fc01f96bc83eb53c40fa47e38c824d4a2cac69d0b290f5e00f83d68c2b1a5cc364213abae084a23bc35d0c29011631f804486f7144423b41eb8c8a0dea042c1eb010919be191866e8ef707e4b3f453b8a0a45ea28bc5170a7516762ce96ca83430084b7140878342021a327c64f2a911d56223981c8b2f165c6bd47538c7e46523a6c52130190c4e18991e28e8b0e0447b4717b0c61832384c4cf1bb91c1631896248d670b74987466f8c66476a308c5990c21173602197a689670904b8f448d8c5e003a20bd40f0e8d0f6e202800e878b30c45ca8a77178e0b1e0da852c84bb1a9c17c92a8801f003c5e141d3965e3f9a007c1d304ba2d3c1a1832f186a003c61682c724de41d4539882b0afa1f5460a930713cd0b1e0078c2d04cb14c401d400f84ba0d0c61a8b4f065e0994539800f182a429c289937f0c5a02d41ed400f84ca09741a18c350de22d3c19784d519fe30cc352800f0d9d099612e8343186a074c2be81d30556429c60a825d169e0cbc34e81d319fe30cc53d8aed22c6165428285110c8e5ae4613425d83a6097413286f1078a0fc4316857d182a0b1c24685050a22309c7cc8c08878b097413281d305f21bd4aa69407057b0bac163426584ba074c1588c2d078a0be48fa8745280e2bb4074826514e60c9497b877f0e6e2234094922e84cb0be4a0380e90afa30543bd803a84bb074c1588c350d121a4438486b1185a1bcc1e2880d100a47d43a687870e0a43ac14b932115da474c539900f2855074e5c8832d063a074c1328c35193a097486f8e870a9a30b42e684b314e509960e98b9104ca1734539426583a609943788b91096623a41ed426583a62e4419691f505f20a5c2e681c91e3243fc78841d39722074c616803b052e0af20e9cb912d622d3c0e9866f065a09943528cff18650996378841683a718b41ed81d314e65844619859904ca309cb6480b51859074e1ed94a7063a524c61682972772074c9d945cd865a1734a5383db04ba30d417c87c9109a28ea2e6c31d065a173461a86910d6213e627c880c8b9b173433787528b9b1f2406786b2896719bc18e832d2c2230cc35485990b9a30d482b89e7007612cc60a45cda222234c7438647181214248028c26878b0ac4616891b019e140c287850d184e29cc60488930276173423087e32bd641b469383c5063607a495a448d8e2e1a24853848d18691c5e15486a90dee2e4438b8709065230d48b1937f0de20be49928cad15da29cc3668f8f0bc659c23a9c2f92a991c5e384857518691c2615886910e2e1d343828e850e122f0a3a6c6910d6220047f48689065244444778bc30c8e30cc8b1946315d91c5e34886b1101a1e1c4008fe905621b743a68717065244444778bc30c8e30ccb4783468e9b246c53996470a26142460a8c270d5a02fc678471792364dd418b8133062a309c2828507182a302438b823127051c261588323238e2bb2382d1c7294d19be17e832d063a19bc576829521d2564c3c08649100a30cc86a8599186a1bc4352829d0e0a420417c82a909aa33049db8c1522c64f4c954863d2e4d1c1619682fd067600f47b8466f8c1e19bc280851f0d67429c37b466f8c7e48422efc28f2ca1150e31887010f461f8494d83730a6b162c1f0412b8256543c7dc441b8f561efc20d44cd83de006a240c6a10c921652076c6a50c764adc076442b8d62200c404875f0e0220c21b5c461122e207ca7c816f29090d9e3178c5083b30c7436f87792c3a41f47dc853503b21d520fac1f50a85042eab280fd2ef5030e1e4863d222e146cb1881ff2ee64c2c2ef870909f901fea2c82e11b6d00c615580bf058a0bec9218d810c1e18342d985b912de5b94018831729be03942f1901106ce188a018c60f017e569c92181f70556360416282fb0c1a25bc2dd85b930c207ec06197b11fbe5b9435485c900160ca485283372ce644647f286470636187c60c84d90b4600c4aa98cdb039201fc0408a031f1500c660c84d91ba619bc40d8030818702fc921860f03ee569c6c082ab058a0bec306896f0b721aa406183670056509c07290a50636187cb3940c38c1e02fc92182ab1b020b1417d85b30c1a16ec2dc896f30c25ec435491552cb646ac2f1864f2d9e0ca418895552ad63fbc64640bf817e002c1558d810186034c0f981f9045a48bc1f280d7144a00aa061c0bf05563604061836b085627dc2c9863b021607bc01f930b03ee1204bd0868f1b561ac430685bb2076177c40184cd28ca1d7ca8e817c8903360469d93e688eb03f4b1d436b818602fc07482ab1b0210ac4fb85930c76042c01f930b03ee1a1c3478dab0d6218342dd903b0bbe200c1b584cd2a021eac07b80f30076266c572940b1d4110ae06180bf0016183c6d582ab05f60b041fa82e705be4c3c10588930b325e846b8802e81872b8400580c31b1a042e2c980bf05f60b042b095e70c1a010435497a104660aca061c60f1b3502fe15580bf01860bec35484750c1e10ac4b780db0b22042c240465ba4560c8c32d877e890302fc16084752bce183a215c0bf058211d430789f701860bec155896f0d5261a4af8848308fe) (q (ReplayFast.packedGroup 6 0xc84287869f0976003a0aec2c705a20cb419084b70a1e14c41838443097612d430b85570fa21efc879864702ba54045f9415d8c8e54040ae8bf0860f0b1c168832d064212dc0a582fd0a621a6c2a48307104a4c5c3758647078a05745e243078f7e43cc16382d1065a14c434d829f21161f3c7f486eb0c8e54045df42d18a1e432c41587d521160b44a278443053d0b46865882d0f0e0c844128307095612b425a9615177e5d8c5dd42c78a760b1c168453b8642143c29d95dd17a213bc3e8908b139d14ee190850f104a20b427787872c2a2f42168c56d0a1e052c29d8bb9088612d416886168adb0c8425b850f0a9230347e684b5289e0cb45ea44b78a1e12da29dc69b0a7615b46058649270e2ee22b6c53b0a1e110c25d84b5289e0cb45e9453b950612ec5344535888612d42ab44bb896a1f321fcd0670c090e5e19186370ebe5484a26439383e2074e9af878082ef011c07886a507f103c60e997550db626e41cb839301e2134c0238843052e18fc0bb88290e021654332865f137a10ec323900d157e043449396530d8e5caa0bbc1d32eaa0e5c1fc80f109a6011c42181770c8e122c4d689af0f1650fc4e1417781e205dc26941d393720e5c29a89c70d160fe402388430c5e0a5c0e984ef21521fc44d6865f0c8e122a1cbc9b9132e03c42698397135a12ec9804397932e5d7c1488535138e07c407884d3008e0be4154829d072e3cfc067850324aa270a0e9c0f109a6210c06785030a1a143c4e189bd1306118469381d28a6b0fe407884d30a6a26f428684410c62011c3018f43053a02044dc975f2a2114d61fc80470c065c641c980f109ad0fe64e480f109a612ec1c984ab01e2134c14f86990886517436c8868872703c426980470726260c28789b903925d540da83f9052e4bdc3bf878309de1c0429a89c687f30fe44d7833b1e4914d607884d3008e180c14f89c90886192433144ef8d163f3a1c9c4ef0726265c07884d3008e26e498089ad0f920be44df88670bfd13be07884d3097714c44e0439381e2134c1c985290a3a149c4de89c3137e41c414f439381e2134c023829f13720a5c7368393137e130422589c727b61b146d3444b888618bc94b9292872712cc07e969682ef3ec44e040f1808e1bc407889b92eaa5d7c2918e6c81e30a7c0bb89c7072626f4078863f0102265c0f8832a81e326f41b9863501e2011c1f889830a2a1fec92b87a30e0214d21c9c63d016a011a0bbc9b9053e03c402386f110860a5c0bb89bf03ba26f4290864107263dbc4cb86330fea476432489af09de27221c9c0470a260fc44c141dd8a224eb20bbc9b9052e0a7c07880470de2135425988b113061d2c4de863125a503c602386f10d1a26fc26a9081135e0cec6688ccd0d7e22aa023c0470c9227242cc81dd0d5203c44df81770fee270a0bbc177138103c602386491392166432380f1138e1c1440187bf0f5627044e5956d137a4014aa389c3077214cc29d41778a66272c0ee80f1008e19244e485990c8e270422d86a9053e12ec0bb8393273507764e580f116b6271a023c04701e2271c38288090e02272c348878d03ba12bc4cb404793961c14404870101e2271c023843b10023fa44e0921713860db482a89bd06e60a7a0eec9cb0e0a200c3ee80f1138e20047f489c1242e270c404870129ca0a3c023843b261a14ac0ee858b0f5607bc2d286fb130600bc4248a81137d0776317856d0b520db40f790550df600ba078c29f0e0a202438088030f7e270422589bd24ea191c3a383b901e2270c29985071fa503c64e589f70e0a202438089bd24ea191ca3281dd01e2134c4e088030f5641244df851f2dfe272431d859310023fa43c4884327d642dcb74884b0a5626bc841484b937a49d432396c30c6228dca648983122e14541b683e08897272c38288011fd2202438088431096270ca808647120a058c22549058be6265a425c9cb13821c144008fe910061efc29992170c8e1d1c1dc8fd30a7614244df9737130503c64e589c109761c1440587d50a6247e48b284430c8e26f4078950113851c1686a89ca8b2b0a5c382458783e609aa195c62f06e6421214fc29f13d6273414b90d51006202440687dd0ea21c043c390e9137602fc01882ab0592501c0f782fb0436080c195800f0c5e51dc48c85a913d2191c2c593968657273414b829f13d64354406878721d226ec15580bf059207bc34881fb0856266a14fc9cd10960a5c195899b0b0e26c435382f9055223146569325001e07bc0fc81f3014e27a42cc848b0d0e598432387231fbe0a7cb428a3b2e15161e166858713760aac8e38329139a29ec67f89e88b0f273414b831d2ed63fcca5e877d13d208847f48dd126910cae4e68297046e0a742c38595137627344d8832b11ef0cec2e2c2411ee116564e68297046e0a742e24587846e0a744e682970b0e17144d84587939a23dc16689cd046e165432382ab06460a5c35285990da655bc2fc877f0f06180c0078587033251cc31e89dc91ef12044f448c583f632b2461c3c9092e48823c5c63f25a21a949a4878b23551bfe029829d177618ec2e686ff0876110c21f804f1792148420446ff95aa18cc0298bbb0dfe180c5ef829d2f7a36441cc8bd68dff1bfc5f048b7899e132402748ab8de2135445548b18cfa22ae12086ce911b191cb3847cd8886) (ReplayFast.packedGroup 6 0x32b405f4035855200d401b82f9195a4c942ba86a723223a3201acadf006a1ab4303829d0526366a01ad0d510061d7c01a8bf715be0aa44fb81f703fe07bc14986332826191c31d946504422fa44a982470dba5ccc03393730a462fc479d96c2806b2b7c0b8803717d2152401a8bfb13ee07fc0fb8ead23f20ca432384a1025246dc5f893eb29dd05c617c9585195a4c9401f80e90d4e0be4154911f05de0ca40b8925523262f7a0b8c2a9195a4c9401f826d0636357435382f9223e0bcc2a4968b02e2480a2abc037163607b4647454586da03f4b01453b8d021194230846308aa595c763802a8a6b0c74bb544c38366134a1b5c51d0df65c2451b423585561b4a0d9c2ab0da900d601a86370d5a06cc86a88030fba03f49e281ef0b5e0db4b4d41b3a1aa200c3ee86370d22130c11b95d51d0a00d411a85a3036614d452c914906d649da29ad0d5101a1e1c40187dd006a5b5493b94fd29ea0dae1b6836a898700d411a85a3098643544068787046e1ab40d9853514b229fc9e589888a6b1bccc0544c3806a1a4431b86ad01fa490c0f786b110061f742d7836d09b6229201ac235046e14d4191831f098600d426997292eb9130e530972514b500d6155853506463f6435a88030f56033c01a804f17ca55a49b98bcf13e22fb201ac53506463f6435a80cf046a08dc01a8bd7236a4c6c26189f1179500d615580352e7a3ab229ac0cf0c6e3a1a27fc5290c7a54bc2098079086108d60f8814b046e168c11a83270c6e2b3c067802f21aa200c40687dd0f0e16a42c584d11502452211ac3270c6e04b45678ed32de2435428780cf0c6e200c40687dd0f0e16a42c584d1229208d45fb44d1872e43aa11ad0b72df106ce40781ef036618d411a84d1064e26ca268c235101e07bc0d984d114c20c8c14890d50332200a268c80f03de18d4769812d055214342618acf2466575419197330d224354354801b24aa19cc3e98a5e846b203c0f781b3025a1ab431a8ed3046a28bc519869121aa143426186a91d0a202c91987d524aa013489384d10ab108d631a880f03de145456795d3064a435440587d51332422c52e41b387a25c4c86081b314622b7411a83df07a21a241a6877f15f21e7a0d9c63907a243040d943a98bd20ea225bc04121ea49c41e481d689374b9424d44a9a9e2190c187984b005512961ac90f48937158c14f445d818e11243228d5288ab00a4207c63f0b4208ac207443580564a3ca6a443180ca2c7a207c6252c4618a21e2d2252b8a189a1daca67142d047e6f0811f1a590dee02f806300c23d7c93d889a86af390ca4c858286a7026487c4351899e110c2af4333ab4219cc1bd430786622182180c5bb12690b4645b8c2f098a305a163c32910c1085e1d283a70052085a111c00f0c5e295c5bb913b177d071e5d3832d17cd06ceb898e86835b0a7c25f803a834f16c461541a3852e275a0c7d2ef1b2d05a614b8a6282bb34c469b82191a65053e149932e829b035c8cc8169081d05060fd82c281a30aa483791fd30b5032e1928fd12d0d0326149804c80db56b473f404d809a25fc4cc81b513490136c13976514450126345984e80130c8428785310d361524036863108820574324864b0c9a0134403913b217a51bc4098819094a156c25c84b506660cb43db90bf0e7a1e940d98725009200240948301029e063c064906b08aa11741dc83bf09fe1e6c47d871a801314c4287806d0c6211042a4869b06420574325864d009a201c85e84a50ab612e41998813217e20643d281b30e4a192425a873d009251bc3db84ad095644ec0a582fd001241ac1f5816707720db4b32835101d2032c2548d2b077e11548d1879b092213fc4a0871a801314c4287806d0c6211042a4869b06420574325864d009a201c85e84a50ab612e41998813217e20643d281b30e4a192425a873d0092052c17e8069001234ac8d18d44819312a41ab867880131c643c8875b00120344111830a80930f440a582fd038e57ec0248545086210d4064814f07d659946e340c9819205048d18eff06a63bf20a0cec306a63af2064c49b0f223bf4064814080930f4419081a3034e0534753804901961e440b3800901a201a4aff414d829605340a7818f1d0256cc6fa404d80da0f44318844102ba19343258549058e14f40e384df05a206c40d981ad009a46342a28ccf0346069c1988cb9031e32c2026c431086a3354669805d009a4a02168c549058e01b41e881c70882052c8218cbc858f01b41e884410a9214c42248cd682bb14c434d905280db0c1c163863d0642143c17e85310d3601b416885990e86193c352815d0d1618bc8858647021a40d4311935707424b049e9848b07b90576036815d0a1e14c40078443096a513c2ab832d0fa21efc8798bee85a30b440ae83b50fa2422c50c868b0c5e44ec50843b585a20574190850f0f7e13bc8798c8e80db0c1c163863d02ba052c17e85490a360f241e2820f0d021a0c33d92212a2a230cafd9023087201b41da95c30c4e095494443c58792146c31e85990c9e1a947f3868508c2570c228964d30090c1e163863d05a2057419084b70a1e152401b8599060e146c1e496311fce191c33e868508c2570c435843b0c2d0c1e19084b70a1e14c418387d12116286c345862f227614d46154307864212dc28787bf09de43cc64842d182ba))) (q (ReplayFast.packedGroup 6 0x18c428381d90d1a32ec65780ef194d07f606984d10dc201dc09b86112ac5034e06984d102ae498c0b5807706c207f427a8a3720621adc35c850a83fb0d8426880d304aa4ea40b7817300ee01f40fe872700b209dc48188e312c62564196936284ef115412a86e100aa016c1ad81030d4a16646e28277001a137a1adc1ef0b920d9cbfa835b21190d9e34c872700b2016c26683670a6223c49e788da83fb01c403b8055026604dc0fe968323da47121b3c05d00ae16342d68377127e138c4a1436189a2034c12a93a902ae1b84038807700fa08dc044808b011a023c02a8059120224cc1b3896d0d160d844b0850703b2134c09981fd0206138c4aa43619202016402d93b1027613d451b92f109a640c4323868f10a9034e26881570dc205bc03b807d00aa016402d838b01a60d84480893306ce25b4269868b063a3ee43bc86df019e141c29d8961298e450451b40d380e201dc03e82cf026604dc11680d303fa1154308936686c30154268838b02ae498c0b5840f004e167c1e683611fda05242a2861f09361824ad2449b92ee1b14361849a8a8b43f4a43440f80aa13440ab86e100ee01f42a29487081e28dc88983ce881f01c403e840f2ca604d41e58661203915160b5817300ee08ac128862100563fc407186870d6e1a9c35286bb1fae3d1a1c5c07700fa4ea4af3856104560d6c36193c7071513ae7dc88da89bf257426b8d8889a305cc73642afa9260aba266c8f912b2237c496893f06ee144465043df9c4639e42e78e5c855f0fc431e83df07e2148c378805700b61334120940705960b14342867f055a0abc36694890b72465c08b97090ad24eec30d8ce4899b0fc402c805b09a2137c266861b1a69134626883f089bf148c378816b291e162494f44d180ba015c268861b19dd134602b805b19c9133602c805d1a7d0f7e1ef80fd07e2133431e8388899b1bc42db85bd0482542c36643df81fa0fc431684cd09a205bc26f83df053a13aa1efc05707bd13de423829110710f7e31d805307be0dd467544eb80ba015c02d8e3b0c36389a26fc05700b623ac4508911121a0c8c148951b037d13461f8824100b2016c268861b1db9134602c805d1de5133631e83f08933225c34e93ce8837235c98088bc87af19bc1cbd36b21d50c5627b88d083db040c0f6805700b638d430f882683db017402b8e688333518c081417195ee24ec31a81f512f100d600f802730b656b200ec01d006e21f400e8037195a4c9435382f9055207dc32a9264803b05c40f690d5100620043df8fe9033200d418a8329094200740948b1309d62c2a18ac03502e207b464e852b1d622c4c2998b0a806b00d486a880d0f0e5bf401a8171033227dc0f790d510061d7c154831483db07b486a431592260c520f6c171033200d414b82a9101a1e1c0b89733006a0d1c1948315044227dc401875f072e07bc3f4803482e31a440f6841b005e07bc1eb86b110023fa42028171188e292c00d43d783da106c20283d70069106e0f68405006a4354406878708362864b448aaa88374354406878710023fa4348864503da00d467382a9045a292c8e28af71aba4384194985522220b2432381ef0c4e401c1e186db015e0d1c03a85de83db07b486a880310021f747f48559258a101411b86ad0aae286463985050996106a0f6c40502e2321415490d510061f74202817103d90ee63488a4b099a61020f6ca09188e18d491d8c610a8a0fe20ccc1ed0332224c194980f19390e5e4d49689146506660cc8035161643544068787072e28646ea8aaa872f435440687871006134454c41ed83322c2c01a90d5100a20343c382a903da0e5c1dc88090ea20a440f8821e87731a2458d8a19052243ac91583232d0e06ac1948aab25d231cc2829482872f0aa401a90d503da201434483971636315c1918bf8872f0aa401a90d503da06644018b0b188e0c8c28390588333435440187dd006a0aa40b883b9033207b49b985330db2428c2838f07193a59bc62b83292882101a0ccc3b902e243544068787100a00d424c84df072e12fc0cc89a889bf18d431b8afa872f00d40cc8afb0d2a3b5c58180a31465066686a880d0f0e200c14890eb064607c41cb875703322a0a24cc6891636315c91586cb0652007455543b982e2435401a82a907725ccc24c81ed055218f41e4820f0d0219ec2d090af078a101c7ae449990061d7c26f93732d161b64284822114664d7455543b982e243544008fe910061efc01a82a9042a07b490b85330c8e327419483150942489409496cf102219ec1dc957283db20343c388030ebe2c4c647829106464e4a0b8d0d510023fa440187dd0d5a08dc0b881ed0932155c2acc62f149609ea24cc8011fd2223490b41ed82e243541548af703da2aacb6c8c8e83db05c457b90d510023fa434882a91496615416481ef0c5e401a0b8c03503da05c41ebcaab18ae5c84192849883db0aa486a855903f207cc11b8ce703da156c1fc852707ae00aca36835f2ac5156e35690a326e631a462686950aad1566164802f01d203f40f690a326e648f46344171a1aa20047f486910d5a08b452591c50c7e0ca475686ef222214ac29986472ce200bc0f781f900364bc46268d7f18a500d601a817103f6156443e80368ab300d40b881fb17f607bc5f4869b21aa20047f4862f1496401a0b8c2a90592) (q (ReplayFast.packedGroup 6 0x402c80570c3618840448e0b1e12498c78190990cb23bc2044c0890176498c02c80571c1902ee02c80570176498c6fc80bd1c12154404540bd80b2015c3648e008177109c6714089810e188430d800100b2015c0448e07011642647778f0501763b4405e817502f2443c74486c32cd23bec780846f2bc60a5447940bb80b2154478086c91de9022e00080448113021c3108001008a154c220808b011223c4297808da00a23f2045c8a7200a14bc457408980ae016c1eb4087810e016c02c8eeb28020004931829d1dc6196476d408780b2016c77394010002021c9318ee300b2016c022854f1dca1b0c7744087a802000402c805b0c2605e476480450aa6498c771404580b2015c02d890109a622cc001cfb90eea1d8c3374001811600040448e0500ae017402d8e2f000601147279091170d011602e808900ae0004022808d1cd50116000805700ba02240018e05220a393c0458045029237cc0438e6701f6127c72d80bb00ae017402d8d391c5d02ee02b805d0bc239a2046c0870119022e022800300020224043805700ba02b470281491be6399c8508e4f011610dc09a8e5a8117017402b81388113021c00180450002015c04580ad015610cc217833f017602240a48ecb02b2188434386a70d4a04bc0818fd7030a0f7a045c08700060114000808b01765004098805700b644147158191250e43f406b419180b6015ca0081491bde38cc80d8e2d026b127c07d40d79fda009c06b901f12960f3a098c2810eb102ee0009401000602ec87887588177000404381908117021c00180450002015c30f808b0d4e1a9419d810312b63f5c04483df029204d2045c003008a187c04591f701123b2c0ac960a8113021c000805900ae382c0448e0e8117187c00080552ca6022c294810d0176373c0c140bb821a594c0008055032e04c405d802b007e2afa09ac185025d022e0438003008a000480d83cf1b5e009c0458149280a04bc0fe81351201061607d80570dd2398424f8df6825f015c72a8e4d1be2127c4aa852f12a1022e04380030002016402b8e0b1c1e1ba470182db1c01021e022853c800701140008087011604bc29f8002825f016402b805b012e02ac0998dff293a4a6425040038002016402b805b00063992044c6e91c05000e04395eb0002052c044800300ae016c0c28311250e38cc7149415025e1b1c7088def083e38c20c2cecd026e000404395eb0c7a06143f696d3124e01044324185811614a41f6845d2ca1022e31e8055081a49b2043c1850116011400091c5285208b4a008087033a36bcb2886a7237d06769928b7c8323015c02d8e371c661ba471541858002015c02e805b045a38ba09cce6b011b1ba4733408b8002015c02d95ab045a0b047144045859e0114000805d00ae0f24677404581161474000805900ae016c0468139008a06046ff942d1c060d6c702805900ae11041e587ff1c0d04e6067805900b624cc269804f0c620c747dc868d228904d619684d2811b034c48040458c7e14740008055008a57ec09a86810b3e4eec310808c826b0114afd809b0132147431f81390002015402b813527760f34046822b0c3e00ac0c29199007e01041b595e703221a949ab868725660b7467441918c7e256c72c8190830b0f3402a80010a3a18fc046861f013602647368057259e08e41829335061e06144ad93f7032318240f641858d4a4d5c34392b305ba391c72586591c7102361348267011a08e209ac001026a18fcad4851d00ba015c23384f51c9e399c31180fb2406017402b8df3093e396c0c88e6881f723e419688de808b000409a863f00aa017402b805b008a1a0427884f51c5e399c3858623044e396c33095e11cc61eec0e58df31c2e127c88040458c7e04e409a851d000201540e58185008a5c2404681f3223a5b0c1e68878808b18fc135804505450236160972e81171474000805500e204d404581cb268d022e230808b27761474736863f00e204e404c808d298e08e4182858728d9023623093bb079a18fc28e80fb223a184411582691bae1a946dc408b8c7e01c409c813508c21474afd8157092e10e40e59653030a03ecb6140718a3a0604103819d0a31000603e82370112022c046808f00b2017402d8071000207f4480893312c2134c31885071f7207643bb8669239107f602c805d00ae016c13b4001800248c2038c00100fa147403881fd00fa016402d82cf01a609641b08ee31df20954128828528621bea1b0c05900b6110446d8fb90ef220b4aee892c84b301f412c844106b70cb446d425980b2016c771825925a23bd43628f0483fb498c999918881a7015402c805b11e2235c392879d217e01dc8d988c080ef4c9407985a680e3000403b807d126618c4167851d00e2240402a805900b6134c18e8fb9065a1de441693b502060f342cc80d324e6597c2958b312b6e2342069c63f00b2016c1159497196a3b7ca1886df040e033a038c90100aa016402e8cb709fa13ec234846108ce14ac06784352c3a134a000c4d10dc2034c0008135027201c403b86110c4618a41158711146d0006069816b02de01f411b814b00b2017402b805b03fa0524000827781de1e7483588f111b624bc8318fb881df016402d90bf01de23f47dc88e081df418402c805d09cd0006044800101160234047805900ba2404499896109a6) (ReplayFast.packedGroup 6 0x2254192921d1212000444a832500b2015c022407380022254484805900ae25a42848325008a000444a850900b2017439a906109d2116c4af404582ca06bc43640018002017402c80450eba418403980bd12d101ce02287630f061d7485f8001121203c445d8323010e016402d8fb911ce0a543198073127606fc4a68d830631011600080f11176011448440f181f20b3c00080fb127603e402e805712d203c428387c30f461c744bc863507d20dcc49140fb81f20004043890900fa058c4bc80fb12d203c43e087c30fae1c04ad581ef0c5e47ec9828119954e040a07dc07d00aa04ec82e949d1c0a50040e083c1166903e6000890900aa017402b88e701761ddc3e280f112d20cb407c893b00fa0f2409e8e4f220a381207cc00112be000448480bb217e0c7407c894d0d1a1444b1a40f9800202ec3bb87c501e225a402c805b12121a6c9e7852b0ee61dfc3bc882d063a118443693f321d21dac9da81ab051e23540818c2506d503c6000805900ba02f6408895e81772424044c05900b63ee2043c001011222ec04388d512e6242402a805900b621b40dc80bb12d202f43b888e6817b0f94ac882292cbe55e205dc00112e6242443681b900b213944af40838646015c02d808281130004484832312e6015c02d886d05224b8c3bf875f0cdd021e000890912e6021c45d93010a62257a043c00112120cbc0028969059a016471088e7211206e44364001855e0002041c6330df101de197800580b2017427390d3287d000e19788ca800301dc001805700b60aac00086a7264a0be4ac08337000a0c6c79e8e28800b1a9c17c958100b2017418880871de5000600182ab000200f416240018006020c09982ab00ee001400080e901fa509479e805d00ae016c29e8089017606e47088e1b1c2e0c4430f8e150dd2387205dc83d065e03c2044c8b311a225544b085332601020e00182ab034a1b4c03b80050002015402c805d00ae1284a11831b123e0ca49ce82330afa022407480f301f2373c05d80f1017a3b3c6fc8431010503c64cf8119107902f6352810300b206e468a86c1062902ee02c805d06d234fa044d2ab28521b943719327256101de001805500ee022a002c003000a022447e808b855631ea044c0051182240402e8847102e23e2002c9010006017435382f9000a23f4a0387c9108e03a447984c524090016158805500b2017402b851d26ea04ec19b83351de6380418d83cb235e08cc31095c12cc1000e00282f9000a000c02c805d00ae391407d8ef2800b000c000805d00ae016c19d80050112226445e832f1ec2393c14a92a51ef90226000800500b2016c7dc8779105a022446895dd1191022602c805b1f721de441687750ec6011445991bb1159011602b805b0cdd001602c889d11ae2404460831f21921de441695f311f1000e0008059008a14ac0028003113a235c460831f2192439cadb4003800a0114295800100b2015c02d80890006106a044c05900b6126444c4005800a01140ab80878d4e015402c8057264a03cc17c82a9195a38041b4901120ed0016022815700b2016c002808705f23b72043c8d700b2016c19d88c106623b7a002c04502ae000402c805b0116001444c8087067622f41978ede810f016402d86a701e206e41488ec90e3e3b6a002c52b00b2016c9e7832d0d321a7434d8edf067606a419f82891dba3b6417080051d450116000804500b6022405d808700ae38cc0b58f0f017a235c0dc8840817b016c05d8089010e015c719816f017a4c9419d88c106623d8a05ec0010176021c02b805b011238cc0b58f0f02360cb405e411b916622740dc88388177000402c805b017622cc44e88991f721dcc3bf9617107102ee02b805b0176134c46b852f11c219bc3b287a50e4a0f2446d40bb8002011405d852f00b2016c18f83090eea1e8c05e88fd07921c9447840bd80b2016c18f83090ee61dfcb6a40bb8112021c06980bb017a03ee0b793248177034c05d80bc81a70cbc87d40bd91820cb445e40bb80ae016c17c8e288113021c000861f0e56022405d8045017a034ca07810312b63d5a069c61b02e61b9c310909902d6342c36186b70d8a03ec04c80a9045e443c0ac868701c63b2c27f80d327d23c6c2aa8f9e81f71cac9008fa6817b000430f80890176015c73c8e6f0cb20a7471f40bb8c42187c04384270002593422480bb08a102260008087011202f4b26842702b2035c3528d952961035e3248102817b02f4044861b0002021c14e8001008a342c02b80d701f6154c32c8e131c8205b4af640fb80ae035c2a786591c79035e02b86e91ca102f604486210c36000430f808702e605bc0b592630dce011484c80bd02d605bc07d80d70d863c5a07dc54f1d223c4c27b811d0f763aa206bcf270cb23e1a05ec61b0c42187c84c872b0aa615443dd80bd1f0e2144762811b09ed02f636186c70d7254fcbca81028113022404340bb81324014684408980ae0004022861b0c3e022465280bb087602f470e854d0a6222b492688f8817b000430d8045011202ec21386210c3e1cac02b816d215650b42278e571a9240149ab814912b6061205dc61f00ae39cc2a785531cee38740b686e70d8639ea044c001008a188430d861f02e605ac93186e7213202242a985511f821b0c7e240899e563c5c2a786c31e61021e043861f010e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a4479833311e1020e0398001080a240c86a880301061f743178691055219d417f900704f613bc0f788f10a2247744794083800243544008fe910061dcc31786910552015402c805b22220c3447786470cea040c747965321ba401a039c00100b2016c46086970d62200c3b98073113a1014481812d0366235c069870680e7000446086970d62200c3b9875f0d5a016402b805b0c660a4c9f7824726d2235a022c9f70001000e4fb8902800300040748087017623cc4238083008a02f43b287a50faa000c48188eb06a201cc48088f109aa0e04b334003810e020c05e87670ff21d843eb8003113a18cc19381f101f216a425787410a12162c323808d11e1000604380bb11e6020c001889d064e0114000805500b2015c06b890109aa02f43b2873d02ce142428a88fd11e21e9c2308e710e961dbc25b40d7810e020c001889d064e016402b850f02ce1cec3b180bd810e020c001889d064e015c02d86330526092205dc087108e020c001889d064e016402b851301d6059c39c87ad24f223e2043c0870006020c192804500b2015c41c81af0176225c6c5877f0e6e46e40b2815f1166142428980e9115e3eec45440bb8106000c0438839035e0c94022805900ae0be405d88b30dea3e6c45484ab115a144c075845708e641940b240bb8006021c41c808323721cfc3ec908b1159021e041832500b2015c02d8291010e0e5c12486d902ca1cf43c290ea810f021c04181af107a0a4402b805b065e18cc32d408781060c9400180450002015402c805700b61a9c14a866f053a1d8c3c1834706520be41548eed05e20bbc8d1884d19d9020e000887b000621c402b805b0522020c439832f01761b6432d4083817a000443d800310e20a4404388830d1a011402e805b05f20a740418f751eb2033c30d9210817b000443d808711061a3400188710a02020a05dc00110f6000c438808711061a3404140878002021c447887b000621c4148832300ae016c33787630f064b8c41a4087800221ec00188710522011402b805b0de2147c26a908110e60cbc8eb865a800b21dc28488e08007000c05e805900ba021c4b080050e6a41844088954800b000c04380bd000a25842848901064a016402b8165035e217a043c005017a0114000805900ba021c2c980bb11fa142406b91b10f8a20ac462846d0f2a267446081032f16235a06bc0bd11fa0114378805911e623e426a91cd0706035a05dc087000a03ec05d80f1008a1bc4736851f127d03c607d8509064a016402e80570d1a46c422c90610f7a06bcb1a80f081f70c94022863f0de202f4000805900b603ec4a1868d0a261b9c290892f2c6a42fc7dc88e103f661c207dc3e30089021e00280bd010e258c05e88fd064a18fc02286f11cda02d428f892f0236250a043c0450de20014001805900ba015c043811d11f20c9407d8e6d0a3e252422c87bd035e218a07dc3250a12016402b811b01f61cfc0b28e6d035e147c429411d8a120114378805900ba015c40887c30f4639b428f80bb12060f9c47940bb80b2017422d850900ae016c192812b26c647343de83290c8e06bc89a8176810f021c284805900ae0c9405d87c70e7e05940d780f18c7e011405a884e8177016402e91b10c7e01143788e6d016a147c494400581e21f1400280ba81e302f40008077111102ee00088730c7e000c447887b017a01143bb882b017633f41168647016a16fa077cb7d3089001605e8001111201dc3e2800480ef016402e8811110d00163bb8004800702f4000805900ba000c43d888909ce01dc3e388730ef2001605d80bd008a00040784003817a0114000800306420c9446b88fd05564714c2a8329264a001446040038a1e02f402c805d00ae000c47e84e70f8e1cfc0b281b1108d000e05e80450002016402e91b9036a1cd439e906101de1e14273800301e3231417c89908007000c1a440bd800202f4078887b023a2bdc46b800911f1047607880bd000221ec47887250c621e843ce87a30fae3fa485f811d11ae07d45259871120607bc2d4411d8a1e016402d8321061619ac3fd411b80ba015c31a8377037e1e8c8b040fb8d1654c2078c05900b602f407891b90e6a42fc7dc8fe90e761e8c39f850f064a0114000805500ba015c83580f901f62bdc5cb88e3117a164c126875281f7236c0fa893681f31a2c45c40f1817a000402e805701e22bdc440906b0f3a3fa48e283290002432c44340f1817a000443b80bb0ee61dfc9f981b9106902f631f804501e202f448040f18c7e011400080f115ee07d405e893312da18d444783250a2a1a2c02c805d00ae1fec36f87a30e7e0fa40b3836d06ee03a448b804e81e318fc02280f1017a134a078c05900b63ee43b9877f2ed902f637895128177000402c805b10ee3ee443d4087808a23c4236890080e7017402b851523dd011604388bb00e6000444a80450a2a24ec289894d12be1a6c230890900b2016c57b922111ce14ac9e7408780e6000444a80450a262534230851512761b64484805500ae016c14a866f0eba1d9c85f87f90176239c85783c906264e342f740459212000444a832500b2015c02d8087117619bc3b2873d0089021e03989090002225419280bd010e05c447380bb0ee61dfc23c40bd80aa1a2c3468979129a61940fd85c72afa28543a28b090b2e60fa043c9090002) (q (ReplayFast.packedGroup 6 0x1ec4d54019803221bc02a805703fe07dc15580bf00620b148b9849505f5015e155805880ab015415580372f2e015c0f78059817e0b2202bc2930cbe1fbc7f4920f0652470c11087f10ebe1fa44ed401980aa21bc0e189ab00b626544ed801914265404aab86470702015c500401990de070c4d5805500b6276c4ca85930c82142402c85c114020ecc1c095ef0582006202dc5930c82011c10a8a0114260166282868d05260aac4ed83230dfa08943d681ef19bd015e34685130fe9015643786330c6226ac0e189f4808f03f402389f500aa286c14f89db278a0a5c0f7832a80ab011c4fa863101fa149c4378b432d2655f414f85bb1356042c570829d087e276c19193a12a21011e4ed8297009600c407a80468097282c34d89db02ee510c19692d9243214acc118d24808f183c4ed82970016366a022c74113e9006e0f8863706460a443c387672daa0d1c12282a502ed001e0a38145004e02a405584e0800b047c6e6829f1b6e3e5c467400380960872000c0011066021c002801b000e20343c387bf0ebe000c02c805d00ae016c02280a30cde22bc40888ac808b000c02b805b0cde21c4b44883880370014116800700021ab402a91c5055648bcaac943300364d94c20903925120b8c99f92448037001400381f3008e501c15581ef245e4714194822d10023fa43df8073027e011403b808900020154aac81f31fbe1a1c2cc81030d26162c0f7801b210624bc299892c81130004202805900ba51c4408896280ef0154aac8fdf0d0e1664081858b000210143ee86ad00b600641b686190b56003cad88f6907322562022c2e3008901ce0239407045a0aaca199559238a0154b418a35051a5582023c2ab00aa03f451296d6800b001c39b800300021ab402a805900ae01dc2028073000a07cc0fc8fdf011203a407e8877008e0c94046408983de1dcc04487dd0002015404781eb16b60064b63836d2efe040a047c77301121efc3ee805900ba236c31a88df0b5e20441b6891711c1001600086ad25124f14001800100b2015c07480fd005e21dc3388325000a059a046c1af02bd01de03b877301121d7c001805700e64a1444c40898006016402d80ee80ef1d7c001800100ae016c4fb81ef00e6090c44c40738ee60222022d6ef0001001e0008077008a001c039840512910226044800280e70004001800700ee2d6c4008fe9008a1dcc02c805b0d223ee415488dd238e08b4046400790023fa403b80450f7e1dcc02c805d236201cc05d80bd000e258c001800100aa016402d81f303f23ee45ad88e128ae0ac41168329245e4a44015813710b222242659598800f18fc00086ad00aa2bdc0f981f929ee597ca42922101a6526c8d195270de648841e4808f00ba016ca5985670ad615bc1d4902b20ee3db47578f671ed6001c78640d3879218fc00086ad263e405cab540bd8ee6000c000805900b61a447dc88db045a02343bd40bb80ba01643df91b10ee6000c000805b017600bc49782cf09d502ee02e80590f7e46c43b980030002016c05d89631f722d6c47082b1045a6104bbb924281772bdc55f80bb0d0a3ad416440bb8792146ca4295d103ae038c1644073808a101400040458f7e015402c805d0176164c02281ef017a46c403988a7115e146ca80955b050e480410a80c32a7501ce0f7875f00e502f63af800300ae016c12188a881771d7c0018057017602f494288a8817b02ec3af800300ae4a1402e80590f7e46c43b9800300b6229c4578fb911320854438862f2d5902ee3af800300ae016c33788b480ef20047f4800100061a2403b80d30a22035c05d89f7116a0c8ca9640bb8ebe07bc05e88b500ba01643df91b10ebe07bc05e88af07a21dcc001805b1f72226405d88710c625ab205dc0550175035e02e80590f7e034c8d883d10ee6035c001800100b2016c4fb802f12c60b3c077cfb911c5035e02e80590f7e034c8d8877301ae000c000805500b2016c20281f9036e258cb888fb90c8e238cb41822d05565e2206bc0590ee6000c000805b080a1a447dc88e3045a515c046c3290119034e3af8001129227dc0f780bd080a22a205ec00300ae016c191824a80ef0f444008fe90f121dcc3af80030002015c02d8635017a01dc09688c71fb633f446e864701a622a419191bc81a718fc1169135059e03ba03bc0010f1202f431a880d0f0e1efc3b9800300aa016402d8fb911ba0ac403b80d31d0e14544418d3b02763b5418d82331b9d034e0018323064a22a4167888280ef000431a88011fd2201400186891286512c191832511520ee403b40bd80ba015c31a92348177559469d9010811b1bb447786472692040a041c6a901b2508401540738c66015c02d986e8007000402b805b00e62274319829321aa200c3af824703de07c40014073800201cc02a808310f6023446b832105521014481869121aa18bc74296a51006234c28085090a2624043ee88f11cda23f447993ed0ce21184c2d912f25110236039800128ae0ca488886470c920662041c0730002021c4008fe90106515c194911111de0462041c08311ad021e86a800081070004039805500b2017402d82a9080a240c34890d50c5e200c3b987bf01060c2c36e808703de07cc0fc8ed3200e040c2c586730d5213a4b3088fc810f000403990d510061eac3ee840512060aa416491dd157e) (ReplayFast.packedGroup 6 0x59240178019023e24848b783f4800b0084014808f23ba15849ef90f507fa45fc8b480052226031c11d40458066005c15482e7008a0844010802903ce023c2418686808b489400b80330d660b9c020800d067a001c17c82a9013e02a4056827d041220546e796d700564f7c0b097ab22fa306402280db04c646b44fb8e1f0a8e423c7e34033800e00ca032c92b0421001e00b82f9001a0b04032867d0cf61aa417197e9010a001c19e809b000a0eecb13409b870e40641de970c800f005c17c82c100ca19f435482e3010a5fa4347867b06da12ac26c848509b6023404d80070af6208a003c1ef05520b34a2c80190146269c31981f31296471c7c980e7000e41dc03540a39a9628640d1882e813712acbf481ef06da026ca2c80192c1a1ad46a5880913e61c040d18d4281374dbc2bd8e6c810b026c0fd85bd002e0be403286a92fd219ec160800d1d06028419e84d9090a136c38780850dce15ecaa78d5b28b2344c0668cf481433a0caf0842d09da596204dc1fb0b7a005c17c80650d525fa417182c1001a0a7404d833d0142604cab584488137005c17c80650d525fa417184d9090a136c04d86e68143003419e917f0009019615480a10b6a1a1c05085b500860aa40fb80d31abe598400b806505f25fa405185bd05820db400691ff0736136460c80e5067a0fec1ff818322fe041c04a898d00320e7ca29898a81a7005c03282f92fd2028405181f70b6a010c15482f724364f4404f80a9015a598426c8c190a8e4f52051c1f70b6a010c154837f01460bdc90d809f1fbe487a051c1f70552357c7ef86868143005c17c80652fd2010c160800d0552205449a838d011a02841fb83ed067a11f489e90310d0e039c31087590576002c87840a18552019400b82f9008620541c682c10142080413681e122e902861548935008620541c68525011a5fa40f9805d2e361914b5080e70956136c1e28d072262159c17b931f28b20ca4a5780190146189a032c043055201948ae8065002e0034050804305f20804307859c8143005c032808d00860b0415481f31f2a0aa402e800d01420b7c19482f9229e136c25586452e3644c4822807f0bf60064051c6471fd5028617c914f09b64dc400682a929be083429c971b04be177404dc5671bc636dc3748de4811b010c01094b50402191492840658552348c2da800d0b7650bc10685f70b7a023403180650142457a046c5b5001a16ec2fb81f7055225ec82385b5001a16eca17820d002e0b7c0fd85bd05f20aa44b784d901ca0cf4250835507da1cac8af40178552005c3548e9d05e2082c6af82c30e1a026c0468275060216d42fa954d2419026e10586a905521c34046830107e5023615495bb0069005e154801705e21a9ca8597e91b55005e6d5860d05521a9c17990931959003600680a301a602341ac839505525e7c0218016811b0d6404683950552007c009903f2732482480a80ad0136431417b82f10bda54f417c96e9071e306426c8f4322463e32069c00d06b20e5415480d727ba034a06bc00d0b324e62051c00d004a028c069d03f0156044a05ec2f909b1028e81f808d06b20e5415490c505ee082c1d2408d811a168481f8233131d02366c08359072a0234009841d01460e8cb74903f0c9e450a051c41d00260d642cc85931aee09d47a79288811f009400a85eb25d502366c082a9005625ec00bc041006500360478029004e0aa40118363002e028c4ba83a7015a084405592bb013652fc1b286a7011a5f7426c84db0a3e003416082a307e9023604782a9011a0d92051c08f0552028c1b2808d1b55028e15482e306c9023e051808f05f2035c01880bd1abe035cb73843701a6023c16f82f9072a0e9426c84db242636ecb6b86aa81af02f486283a081a7034c05583a081a7023c80a97dd017a0be41d080ad00620cfa05ec39505520e841d280ab017a050c2f385db2d2102f61d080ab011e0be41ca84d909b602f406f91870d5502f604782f909b20e8405083a5241240541ca82a905ee179c2f8820b00ba44346cd8ddb0cb2379205dc01907ea163c30740a381360e82047c3a51b560e54154903b0bb6179c15a92c3231e3a72046c6a70bca1832044c439277d021e914803680ef1bc426a88b1072101d656c9339161d01ce149829715b10176aac8fde80b707cc105822b257d01661db8d96809718cc0da94e72395011e6608f110f3e0724b3780ce808b0fb4a22401b84ae09b200cc01b140200640bb89db065a510c14b90d100961e1c4fa86310089006e00d801902ee276c196944314161a6c67f829721a2486401b92d90efe191c2958d250ee64d24a0f82068037006400d89db13560a44025401b93b600640bb89ab2daa1e1c3bf8291065a510c4fa86390036286c0228a01008e2654315851528de196c33382d4808b1a348ad401b93ea276c00c817713565b543bf85a32ace006c2888a008037286c0238995008a26aa00cc2ab00b2016c02e863d0032286c4d581f1052618bc34582ab13b60c8c00d82250fca1fe42809277260a3f74373836d0c8e10ec12993272f65017600c8a1b135607c4149868b13ea3ffc4ca80471402276c28883230449016e00c8a1b0c5e0aac8e3832900aa07bcc0194631416191c34d86ed10521c0498289da80ab0aac8e3822d21626104ad5827f054601d4c3840198032))) (q (ReplayFast.packedGroup 6 0x7dc80890370c1a024c6f597c480bf021400b84ab000e0be4010805f0d6a200c3ee800509b2245c28f8035001a182c08297cd0aca341c6ad8de3077601ac03f9459029205fc8148cdd1456366c1a28a630ba22992035c00705f2182c00b80850956017c35a880d0f0e200c3ee817700d636dc046832d13310236b6a89d913ad01ae042800702ee00140068105006a005c0108d0705f21364be684ab00be1ad440687870a3e124c2328917059a0b8486294051b9a030446790292daa01aa042c0170956001c17c802100be1ad4406878710061f7400284d90a3e124c2328463008200d40f7800d1b02101c00e90112a460ca430581052f9a341c03f862d3002239491589d680bf00140108017000e0be426c851f006a017c306829d069d017e24981f303f23e02020c67d0081013614e865305160fd2022c5f70d02010608784d8806b001c17c93c4802f001c00282f9004200341d782f5002e36fc01a9667183100d616093150dc21b941dd8d8f0c1e27dc7b78ae0802f00140068021000e0be401a80172cce30646e4401785ea0ebc1608017262a183c397864313ee2b846c84035800a003417a83af000e0be41d680350582005c98a860f0e5e190c4fb8ae11b2d00d61d68005001a0bd41d78021000e0be415493c5006a148430780310c1a3d540ff81f70b7216cc66d86a9053a4064a1d96611b2e020404a8149218e05fc2fe4035800e001400682f5075e008417c82a9006a148c8c2860f00621834a508f5503fe07dc2dc85b30d5225bc97690192cc23fc47f64035800e001400682f5075e0be4307860d0e5e52847aa85b90b661aa46cb881b0102037c04a4021800e0be4002800d006a008416083af05ea10ec02081c91906355c1da860f1eaa128c0264041806a0014006800700420ebc17c844905ea183c2dc956a804300d4002800d075e001c17c8035000a003401082f4806b001c17c84da8043112400bd4cb0c1d001e002800d084209e400382731a99001e8bc906f007e001400682790842001c674817b002e008481480fd09ad00868bc8005001a108413c906f000e33a4010803f02f6005c154814100fa0d4c01a4021807e05ec22480178aee341c2008ee0800f008400b8005001a108413c917920de008468383bb1b1a001c03381ab0a460604030856501e603f401f842505521eec26c86a72a9a097443e93fd046e07ccae480830bc636b413884231b3e347c0c48da2804341bc00380fd000a003426b8278800f001c002800d0842008401a9589231603246c64035804241bc002800d084236ac8bb8d8d08920324304840b01a20baa010c01720de5edc353954d11560af200bc005001a108413c91791a0e16e46d54007800a003413c8421013202b400383531a0e55fc2268005001a09e421085770552336ca9c86f52f6d001e0568099000a00342108451015a0264002800d04f21084683957f089a00140068279084215dc2c2825d2f6d0016002800d0552001c35480170b22008417c82e5258e18042dd85b712de205401880352e96120cbd681632ad653c46e782b30c3e0a1c3278755015e067c28b8722806b005c003800d0d52001401082e501664b1a010c5910d520aa44b7906f05522054ac484832f5a45e49f385bb1b02357c14d837a802f001c3548005001a0aa400b8021006a077c02080d52b8e120c3438e5f12e900d601a80168043008401ac2f90c1d008602186a90552205418085d9006a44fc046802a802f001c00680051b560b94a284007800e21f4154801705920aa40038609000a0084174881505c2005c1b6800d03de010c49a808d071a149402281f300ba5c6cb5080dd0f761a1c379857b0ace12ac2c5948502fe356c6f18db7010a1ba402f408580322fac0d78a9a80bf1ad4401880d0fba1e1c2d581c703aa174c1a290e9176901160218609227a09b4ad6868108ee0cf41fe80a125e100868378017800e1824002801705ca36aa00bc0070c1236ac00280070c12003415482e905822054ae38cab21ea03f419e83fd22d24f7c3798445088e08ec1fa4007800e008400b82c10ac1005e0038005002e00841728eb7053a01142da83f4808b008415482c9000a431c17481f7073602740894021800e36aa00bc2f91b55001e30685bb1959001600b82f9000a18340028007002e0be415486a900424f1402f94df041617740224033902a00ca022c0410552183cb0c983f0089017e17c93c500821aa41548d5f05be183c2c8962b0e8a011640a8dcf2e1500ceb6b95c680430a74019800d002e001c00280210552477435485c905f20b3440a95c712de27dc0188ae129e2373c105913f05660fbc146861f220a50c42798d1d1b2636640ca815c804301043548021301204042c880d88043010435482a901ee120c01082f71abe25d2010c6a9055252aa002c007002e0be400682a9000a1aa42ce881500420b24020837923ba1224b6b806300be024c04e829b038a08f408f883a804320547a193c52b8e43d4b6b86452f0d001600382a9000a008424482c88043001405e8016800b001c00b82f9001a0aa419e800505c60b7cc40802123ba357c340835f0592010407b96d703d247a407b835f27be357c87a83fd04d245fc05f811f230202ea010d6eb0d0e1c8c1644005801a0cf4003801705f20aa40198045000a0cf4c4091dd1042) (q (ReplayFast.packedGroup 6 0x2d741c98b7300bb579c1be838529e2001cbb8405b90521c04982404d848259ba024c6c50d8e3782020c007005d00ce324858d0c5e0f4c41782191da500be5dd802f17be00cc5f0804117ba163402486f10c9251e45e48521204e0a6456a4049809201045ee802f17be2cdc4308299278206cc56a40499776013c22180cf00822f74317802f17be06ec7d98329278247149194041805e2f7c59b820500822f240178bdf17765bfc3f987df166e1a84324958717ad01060178bdf0c92010456a8b37052617cc10287f30e9e0872020c8f5038600bc5ef8b37060e2dea019c0410d5a10140194041805e2f7c96d8ad4805f01245ee8041005d01260208be1080a01045f08b370d2e1ac4404870115aa27dc37f829303de17cc87786470406105a020cbbb0092013c221804117ba18bc0268ad500a607c4332935f0fe501360208bdd0092013c59b869d1776110c317805b009a11241c48c4b1f6a27448f3405b80822f74024804f166e1a745dd84430c5e2f6429790530c8e518c9e089d108a5013657b96312782243a024c6f10082013431f949300b61944a898a5b17ba18bc0248b3717b243645bd82ab16a9016e41b804d80822f743788bbb15aa014c0f8832b11d22f22022c6f1048215c2020c60301d900e62c885c30bf100d617d8f7880672f74017cb5b17c1008eb5481548003000484e401f8002024200bc0010e2500460008714801b2e24269400b8e6648acbac400780160be4003803100160be4003860d001600341608005053e0be400382a90d521664343860f03f607fc0fb94f12bde0a740a781e52cc213640c78369218e11aa006c01100160be400382a90c1a1aa4006401180160be4003860d000a2b1400582f9000e1aa4307814f0e2e27dc31d943d178e2bc419c86472699003630782c92bce164cba580d902c60ecc75a985080170aa4161800b007e41ba005c007001a18340028007002e178c0ed800b05521aa42ee86872cc23f7c9fd8007002e178c15486a9001a0da400387470c1d002e0318011003e008c005934900c9002e03080631b02357c46c88ed11460a6c148800a802f41bc006800705523e3c306400d85521a9c1629265001a45e40f982a9000e178c00b8d810916195200bc00d22f207cc15482c50d4e001c00b809d0152025c055921b0bba1a1c02e819b1ff200bc1308dfd05d500be0069179002e027415482c5007e07cc00380a92436177404185e30c45005e35382a9002e438c178401785521f2a006c29d000a053c6c6400b9dda3d641818f70800f001400681ef0552005c3568007001600840fd82c5001e02fc3178ed31f3a2b3c01787b911da295c5e2851301a22eea017c021217243f41278e4902c2427c77b8f5f02a6291a005c00500160a5c00b800d008207ec007862f03de3b4c003829f21aa485440686470f0e5a1c8748a7528c6291a005c017000a003402081fb001e18bc0f78ed3000e1a244768bc50d2243543548599200e200401d90b31fd2292c1114007800a00d40058017000a001c34888ed001a07bc0fd800f0c5e3b4c803878d178a162c1b686a921660fe401d81ad177e2eec8d082d31771002e00b80070d5a51fc63181cc800f005c356800d000e001414b800b20de3de4010803f01e602fc927911321fa07cc84f92bb244609f4b5e88448017005c356800d000e148c00281ef05520b04017829d02b643f412d800b03f61b9c8d38183213e003c2bd901f0c5e3b4c1ea827d0f76537c4ff8de0805f0a5c6cd4017800a005c0178033052e2f1a019c017005e00146cd90fd00160ce484f8db6805f1a9c17c86d12a9a1f2426b4017805e001400b8a76805f001400681ef053e052c00b8bc7052e0c940d781d30699005e17c954d002d00ae317868b052e032a006c00d055201041648cad000a02fcb0c802b1f3a00cc01c83f5220e37942b0800f05da43540178803021a13bcb6b8eb5182100e69bc826304221914c3a4033801a0aa4020962b0c7e4de2015c2a923ba32b4c41400d855232b400691dd310500360068005053e010465682a9059203a47a1800f0d1602fc31780450a96001414f8cad05520b24074800f0d1602fc3178045005e19148fe96190d52166406c868700b600ccb6b802b09ba00e4b138412808b3e745e38a7706722e5414b81af2b26566c0a88647181a58c46154041800a00d614e814f1b35008614e814f1ef1005e00282f9053e0724af48f1c801b32b4003c4db19063782002c00705f200840068035002e001468383bb0aca0b043068de30c7e01041fa8de505be1ba46db4041885a0132006c6a9000e00d400b82c105f20aa42cc945509b10016003803505820be4002800d020a183c98a89f70c862b8414e83aa806b005c010800705f2001400682a9006a017c0208d07020a451c7aa81ff03ee25bc2c8829d0756020402286e70af60a84070811309b2027423196e8808b147c26c4041800e0be431d860f001a0014010803500be18ec37286e10c5a001c17c8017008207bc25581050b3a15e41dd8117008a469c216806b285e3a2c340858b01320a34143810f089a55fc8e1874d069e57546c296d121c901ae17c820305ca516400c863f0d6a0204876405f800e00d400b802105f2001400684d90a3e124c231846500d6182c02f810503e607e4a918d07206e024cabf406b83fe) (ReplayFast.packedGroup 6 0xbe465686a703de029a035cb3b058e471201dc03b00c7563c5bf832114bd00ee03d803b00f6011a02ecaa3064a2fca027c03b008f0c9c1928ad8807728b41918a5e804b0174166812d00760094b59804717a21a5c8b3402580760b3409686970d1218f45f38025096201043578457100620043b98fe9009e5ce45c19535149e1ff2027c2cd025a00ec5f380250082115c2588a630a261a5c35788030f5611cc074870306da0aac921937317de2bdc82a9029103d009616686ad00ba4d94012804f216e2bdc100404f859a0174356804e80bb00ec166812d17ce2e0cab889d6804b16840128233056e018caad8d58809f0bec4c84047ae260aac0db8a7b20a22fea01dc03b065e0b3409686970d62444440686470f0e011c1a396f32e720c94a318aaa808f05a4197832521a100ee19790508057078c914402387620022010c227281a1d62007c007140a0552006c0090c1a5ec48a68db08013011c003802100121bc4035829f010600eca8986e70a3e003435286cf0956003c52b8a8714de20fc51c400f800e002401086f100d61b9c28f951300760a7c0078b3317761ea45df400f80420034011800f00121bc403586e70a0200ac14f400d80120084378806b0dce147c01d829f008e001c0468bc514ea2d440068c16808f002403583f10041008e0048045004100360d79279254e362a004c007001a023c5e080230012003c0238a570a1e013c0de951c809f00ec298868b16661a7401086a500d618bc038910a808f00345e08b3316ee00ec22f829e801300345e0802314ae011c5bb80090075011e010808f00d6327c14186030d4a425cb834023801a008c06780470081008e0118020808f00345e0808f00421a9402396a90676013c01d8241110a0f74298855d289e3e44074805d0112252a027c021029e0a742e24047801a2f0414f84c5004206cc0a7829d00b10036006804f14e20c94023869d011e0084352806b052e15cc038c647014a48a2027c00d008e013c0488071065e476457586f7098501c6023832f019e00842be824102a9013e010868b0d1a003c259804e801b011c14f81b9001a099483c400d853e06e4023869d065e008436e8323001a5474562857d01162b9457484c50b010036047800d037a3e72006c047063a0a7c0dc832f012201ac928829706961e0c3be87011fd24c14332943f0c8e06cc006813d1719011e0238071064a0c7451c81b3164101c65a6829f037201c40488095168e1a343cf877f25ed02565a6829f037201c4023808f0042025404b8a390f2a00ac00740978afa008204acb4d053e06e4590852d007501c60238b4d019e5a742868503168a2d2c01d807d00e214b409d8b20808f0a74559829506462d34048829f03724d643bf8083008d02460478091004218bc319800f0f2a2aca048c6db011e0084352832f0d3a0244a538603029e044401c4091811e12343ca8020811f023c007862f011a2d44617808f001e2f14048832f0d1600846e08a75004715f412080228123033c0468b51178a0cbc047800f0d1630bc34e87e715de18bc6e0944714ea0c745c98e21053e30a40dc82d10b01023e0468c2f007614c40108b51178a46ec937882514ea1eac25982412602033c60b8aef095a5654973408d811a001c047809110c22cca048c08d19fe023e0038329238a5aa2046c08d0b920084047809106460a5434c8649053a48dc04a85f31982332490587ef0d92330c7f48cc705ae1baa04ad4ed053a332a048c08f19fe0cbc0038ab2811f172401080071666081412080b6811b0234003808f01290236166808d10c20ca419796a9238608b4568408d811a0244003809596664f9467f4091811a023e280806b0042001c37386f1019e15f4b4e408d8d32081432485f30fe61fbc3b687df1fd23ae42eb8c990cea0b6424f803a80d718ec03586091b56020e120802080d718ec035802101060904042cd810556501c81c859b2b9200fc00d97b4810718ec01086a500d618fc120807f800e0aac36994e920720d048e196f1126101ae31f829d029e001c01096a911ed01765dc844117810086010869100d6017436e800700fe2b14155808b0d6202141918083177d021602e806b004201fc34886b1000e2b14155808b0dba2ba4041d373007501fe003806b004210140d996b080d7017401080072a3a04b41ed405d80420174003834280cb17cc834895280bb0084003840513ee07bc02e8ad116661a5cc3694cd0c8e200ca32875f02f9017601090d509f227dc0f78405000e1a44197842b156500865e3800716a60a5c34e832f10c200dc0358a77064a15cc86886470efe16643b9802128ca08847ed8b9500ca473c57881d103de0172010c00716a62f1c1978861006e0a5c0358a77064a166434e85730c8e183cb5891cf05f60082035c007178e01ac191831d15e206cc5ca406b800e2d4c5e3829725ba14ac03f806b2d6101fe5e3800716a60cbc868877f0ee61a7414b85730c8e4b74295946504423f6c5ca806b9d62069a032c0650c662bc2032c9250c5e18c400781c31819018e15b950c80c307bc4fb405f800e08dc14e8ae11e8a17545fe8237053a183c003832f1f064d9419d405d8efa3fa402f8cfd0c8e251c01b87830e020a54319863b245215841108fdb006201745ca8d43173d017e3c18701000e0a543198b531a86)))) (q (q (ReplayFast.packedGroup 6 0x2afc005931f078e01f41b6852912d607bc021946d0b5e1f6c85f804f16da0a9c198830d025238940c1404f8d525b1c06c80e5030500be013800b044e08ac3f88055263e0f1c1e1807d104a18bc294896b0cbe0a3c44f804318fa315434d91df28d1009e3f8862f0016009c58a807d0c8a099c14780150cbd009e3f8863d00d1004e3f8800b0026009c03e8b150b46017a013c02f00aa009c370800b0a5225ac93680632516013c11880af0266607a027c0270dc256ac0278b1480c756ac58a83c7004e1b844b5800b00c608cc034c015095d018e3798ff72b1a417202ac36d0c5e10ec2a0865d181e191caa38036805f002c31795fd162a0154119802f0c8e192408680370c9e018c21d932a80c7009c370896b0016094c82084ff2a965b9c15c938880ab009c370804f802a00be9818bf2802b191c32480868027009c370800b0fe218bc294802f002a004c493970900f256fc021843b018a04cc208865d215a191c3248231010d00be01386e100161fc42d1896b005e2c541369291251e0c6c09b823f25e100be01386e10c5e25ac005807d045a5944948828f251e197c91786471489009eaf5800a804b0dd4004401d8c8e100a005c025000e002c5518bf305f600640d7800f1a9a0aac43a94068017009c0038009005e002c54f8b6917de283c63381af099203ac0938e7d1b15002e013800700120074005839f13aa27e44da832f0fce268c31f804f0982283423689ef0c6a150c0df404f8016007401389f9073e326c004400b804e001c004800b14be010459d8375099203aca4087b30e62048c0848be2801700240138007001628fc51e8b5f035e0dd426487208017009c004832f009e06e40d78a9d15121bc426480550a021064813873300160176148839280ab007464d404f865e0024013801d06921e04396804f1512132409281091525013e0138009009e132425e8c5a809f007419783490f021cb40138127024a03ac0848c5a804f009c14e807300663632023ca0f13aa02044da89a300730e4cab74027804e09046d54027800e009c049809d1abe360491c88ff1116216c0e288bf035e353c6224027800e00bc00e80270c5a1b84322860904821a942cd88ab0d9e29f40e48039008e293439440478a7a001c00497df08fe1a1c155833b1b5236746cf8d2f06e62c8a01cca0f13aa5efca304027804e00e424395ec807300bc01c81f3004e0b0415f8047009e1b8c35b9702809f001c004802f003a1b3c37391390d4a140428f81c925ca283c4f790331421009e0178039008e07e40f98fdf2b060724013848f09221b8c02786bf0241013e36b82c4804f3f7cac18007001209043619799280e58fc29e8027022a1b9c3948485141e27bc4d78a0306e63e92023c1f3008e5d1412082c4808f011cb24403980660b2c16180ff055a5e6401c876f008f1b0cb8d4039858619fc16588ab0072011c24386c31cd9011e16182ad10ae1b8cba040398012122425297c08067001c01e402f806607ec321802f2afa0ecc9448cb301fe12a2017c03303f637b401c87e30586001c017879505f500be00e8025006600e401780070012190c40e80b5008e2a8464587091421011e0198643016a011c52f8bed0e122752023c6490d32007414b857319fe4d8451f8709136900be003802e807300cc012801d00720024003804f008e00be6358b5f005e1e5414b874918d1013e01981fb004a00743188c4f16ae2f34c388795052e2e647f98c4c808f1a3400e879f104a00cc0238795009631345ab89471799012e346843f06e20774946828f00ce4f0a023c025003a2a8c6278bf3052e4b4a01cc419187614545444033804a00cc0238a8500725d0a023c033000e00240128047162a46945f99815189d011e019829d00120074039803915b24bfc52f8bcd00d2127201cc07300660a740038009003a00e4023832f065a28fc55c8b57156a2ca403492d3267a328a023d0d119fe1e0c38097011a86313201cc0090c06011422495b51f1100ce14e8025007200ccbac8bf300e6011a019c02500721404320829d000e00240198b1515c24694548934f070210ec204403380e6007401c85010c820a74003803324222b1c5208481129e4ee2019c603263201147bc82c1006500e614e8009004a007401c8ad917e601cc319804700821a3491b926117e2110c0228bec808f0edcb164039853a001c012803900962b8402382fb1981012e320829d0096013c57e8cff0702327c589404f8522458c67f8cc91982180c364962d18d1012e003832f065a2ae459482410b8100e63208007004a1a340238039065e28fc55c804b016a2d9a01cc025000e1a34023801d30ce2ae40398cff0d3a15cc58986470c061a9401c4047962a46948b14025800e04b4012403b844218b432392288067033c3878a7c804b1a44003802516d22cec4fb840503de10ac55c4025804a101403989f703de1a4435888090ea2087a00ec03b003a0c945f78033008e0172019d0d5003a0c9419380630db62b644008fe90d22292c9bb8054803b297c0238aa300762a7c09690d510121c040318323145a2464019864728c60072023c047009e018c155806b05f229ea035c03b1322018a023c04715420c945f84047808e297c035885d147d01ae01d8047153e018c1558070808f018c155803b064a011c5f7806b00e3) (q (ReplayFast.packedGroup 6 0x200c3d596ef053a004400580531ef1002e3568005080a53c4b77801900161a4435888030f56004491980310d6220343c393c100a60d1a008c6ad080a27dc0ff977300320024263801501860042005d6ef000a27dca7884050d5a00243488041098e1abc40187ab0016005c00cd3e70c3a00c4a84401783fe5dcc020801501864e54bac95e4802b164c107860d26220002008d0cf0001002e3488009000a010426386af10121c0440187890ebe5bbc4fb81ef080a1ab4004829d25fe002c569829300ca3de40188b38801718ec2c9851106e20f82002c6ad05f65eda001c63b042600aa000c00300022fc400a8bed000a0022000c0090006275400a8bed099e0004008800b070601242fa400b802a002c00880010966135a00ac01d0006002c00880010de2002400b85230afe14ac00a843f0031005e00e8003002e2fc400086f10016148c4ea8007167600245f194bf06ae3afa00ec00900060004008801717e2001c59d86a10de2275400584ab09aa2f8c020939502120e6425387b70f56412400cc5851799005e0008045002100560008011008a000c5f880030002001c59d86a100165174319949315b100460018bef00160044bea800700062cec5f189d50212000400582411e5a347a008c0030012000400582410b964bec020400d88420022002c4bb17c5000e000800b000a01340018011000e0014588829100120004633829d008e132402c4005801a000400594930009003600180070022007c5b4400580060044633868d052e001c5b4869d000a033c006831d0dee52f401d8572802300040028045001612cc00a832f0d3a033c3ca801700222c3a00bc32f019e4c04c338970802b001c0008005008a2d9c3ca8ab90c662d7c067868d1c3226d2002c0070002002c0028015119a2dac67f8329065a2ca41558317263a04dc8f480171572058c9ed8141247e56f435f9846802f001c00a800116d619244da80050016466c0dc8b670c760fc200ac001000a001c005885d002a2c4c0b18c4d001212cc31890a318d2005c18e804a802b0004002885d00164c0431d83f1129d0016003800316d221746474003800e0054002800b000606cc59440158d16000c00c8ab90c6e07c4191800516524cec1558291001600541948317238604dc110938f0ec21d9c3eb87f90b5e19941b683d9087608cc27f8b56802b000c00c8ab90522005200cc00b0002168c12e40058002168c005800504ba000c002832d05fa002c34585a306762ae431b829103e25b548ec877f0a021d7c942829d00ce3d043d8806c800b00240018005136a000c002801d16ce0bf4000833b063a0cb400581b9099e4fcc3bf92bd16ae403c6ce86c71b65000e001801900e600e200ac32300ba0d1a001c00b002a00640008af5004200242be97ef210e000a010c019000218bc00a8af500e60a7419782cd0d16168c005833b15963e0c7b886f70d92421cb5188a4802b002c00c862f00021a2c31e83f1201a01cc00a8323009a1e5a00ac001002a191c00c8073059a168c3248b130d4a166491491ab0442078ca5e953f15961b1403f40158c5e005200cc0010016524c00c862f0d16002c00f82970dee005432396710012168c5d0844b030d007e000800b065e007a00cc00b00020cbc00c801f81fa0904336401d8002524c00540198002002ca4980ce802f002c0d98bac802b016c67e4003852e18d4197869d087e350c62e925f0fe21fcc3fc864d0c961f743c4874f0f0e0dbcb2a83eb00060d2c1df818d01621e6400b40118a92268c583912700ea12e4448400d801606cc5d54001801a0054003800116761a5ca6688090ea210144fb8073053a2b640f7821b0c2a18cc10182050c8e474c5f887470876503c00485bb205e0eaa000c297001a0054003800b21aa200c404880d0ebe1c043c390e900022ca438e8ab900c220c2000c297001a4354406878710121d4400188010f6a1da47f488030f561a4400a80070016052c4a3832f19fa1e4cab785370696192c32686db0dba06348e985530172007c00880010f1e1a8c08484bf05f619dc253839d08e2002c202971f15f90056003801900e6008400a4019800e007400c4021800e00765ad800c8033001c0068bef16d253344068787002a4d0c29b401596d20034a66880d0f0e2fbc00a8535175500560d9800a8027435440187731e720074a67400d8026002c010984103de0054648800d189e00bc6358377270a006463e80510f5e1f84013402f801600840199698804f00346278015192218d42d74021800e0bec0074015801a313c005801303f62d0c63593850c621a3400a8baf0dee2fca00ac1fb00ad004e58a800d189e002421f800717e646949a7400d8026324400a9173001a00c45d7400d8016004c648816305fa187400a9173001225ac5f9832d27ce001419d800c802b004c648800b00120df44b593e7000a0bea009c0130fba18bc0058009002a2c5401085af06da0dd46358009000a00f42e540218b4607bc02f4015801625ac00a81ef157d005603e863d0b5216bc2c5836d004200ba009c7f10c5e25ac0058027002619143f6843b0cba0054113802f839e21fa009cb1500262ebc3bf96d517e5009e0098baf06da009c110802f162a0c7c0f8927726aa254a017c02704421fc402a8013175e18bc005931f0c4208ac0178649006e) (ReplayFast.packedGroup 4 0x148c26b4009800a0024304401b8d0211fcb85400980020aac36482c3280e00fc35e86c30b7216cc373868708f65c2a002c2ab000e0694019801b00120004a03800505560b0c6c0860920421a942cd83008013000400d82ab1b4e367c01180091b42369421486090d4a573a00dc2ab058607ec2dd829d00064b940408d8c8007000400380030afa01dc0e4401989120c0200bd709003500261d68008802b12f40044013896a0022005c591010900161ae80048003002c0038000801f10f4004400185f60004007401180520682005c007017e5a02002c4832f55000e1559407029a508a000c007000a002c4fb80010b765a4c0ff94f103ee3f7c20286ad0c1a004434886b1100a000c5588a23002600c4aea4013880a27dc0fb863b0d12565c0098ad308ea2b0a001c6ad080a0a74149800280230014202829d0d5a0a5c001c2fb1b190006002800b0d5a101434886b1053a000417d87b88003202438088030f120a748b9836d0c7650e42c9970500124bfc0088ad307c25bfc3f592750a0e2b7c56d86470002000c6b392c880230a4c01a400badde1ab46d5860d000a002cb7789f70c7600242dd97b10022341c13c4011800a27dcbd885bb2dde0032005c00500165bbc4fb86ad001211246d585bb0c1a5ec4210400b800a1014a7886910d62))) (q (ReplayFast.packedGroup 3 0x26bc00a8da709aa4f0400b9535004a36ac6cf85cd1ffa195a00bc00b000e000c00281fb001b0a74a9982931b19002e0038d9d0013000c19d4005800240e4378800700121a942b886cf09aa00149e09535004a358c6cf81f107123ff4a994009800e40e4002948b1b42085c1d391131f4d0016003903902a9000e0198dab00020aac00286c90586501c01f86bd0032360400380090006006c343903b0b36002c006969f1a0e593448f40038002002430180050d920aac16194070d7a006400186c3000e08d46c0857d2b921a1c00e86e7002e0d048e180ad051a30e2004c001000a1b2415582c30d8600242be9351003b) (q (ReplayFast.packedGroup 2 0x2c9c009800f1b56369c361801501fa172cb3793c920ce149c8078011255a340c16297c72f3a4f8411b9183022e056c2248d1f1b1a368c0c58ce91b4a064c137802d00dd005600189af000a54a420a81c903623532007c005000654a4593801309ae369a005c00f16450016000800b000e00143788003164e) (ReplayFast.packedGroup 1 0x4120800700123674003800f00064b340a08ded2eea0012001c0030019001600180052a5211240058da4801f000400180052a52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37936 : (runProg 6 (evenMask 217) (s37936,get4 s37936 0) p37936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [57] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6229 := (m.poolC false [10, 54] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h28 h52 h56 h63 h64 h68 h76 h84 h90 h94 h96 h100 h107 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37936 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z913 u84 84),(R Z4866 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1965,(R Z5653 u100 100),Z1965,Z1965⟩,⟨Z2665,(R Z6922 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z295,Z4079,Z295,Z295⟩,⟨(R u71 Z1165 71),Z5006,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2169,(R Z5797 u107 107),Z2169,Z2169⟩,⟨(R u121 Z2961 121),Z7048,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4443 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1459,Z5271,Z1459,Z1459⟩,⟨Z2348,(R (R Z6737 u4 4) u68 68),Z2348,Z2348⟩,⟨Z3335,Z7388,Z3335,Z3335⟩⟩,⟨⟨(R Z702 u94 94),(R Z4736 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1755,(R Z5514 u96 96),Z1755,Z1755⟩,⟨Z2502,(R (R Z6818 u4 4) u68 68),Z2502,Z2502⟩,⟨Z3616,Z7702,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z4923,Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R (R Z5675 u100 100) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2764 117),(R Z6957 u52 52),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4207 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5031,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2209,(R (R (R Z6021 u4 4) u52 52) u68 68),Z2209,Z2209⟩,⟨(R u57 Z3033 57),Z7173,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z559,(R Z4506 u100 100),Z559,Z559⟩,⟨(R u62 Z1510 62),(R Z5419 u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2388 126),(R (R Z6755 u4 4) u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3415,Z7457,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4775 u76 76) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5543,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z6841 u4 4) u28 28) u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3674,(R (R Z7764 u28 28) u52 52),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3995 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,Z4959,Z1088,Z1088⟩,⟨(R u56 Z2044 56),Z5712,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z2815 126),(R Z6990 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4319 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u90 Z1328 90),Z5220,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2253,(R Z6493 u28 28),Z2253,Z2253⟩,⟨Z3107,(R Z7276 u52 52),Z3107,Z3107⟩⟩,⟨⟨Z646,Z4557,Z646,Z646⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5438 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z6774 u4 4) u68 68),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3469,Z7513,Z3469,Z3469⟩⟩,⟨⟨Z788,(R (R Z4817 u76 76) u107 107),Z788,Z788⟩,⟨Z1899,(R (R Z5591 u96 96) u100 100),Z1899,Z1899⟩,⟨(R Z2608 u122 122),(R (R Z6860 u4 4) u68 68),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3737,Z7845,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4026 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,(R Z4984 u96 96),Z1121,Z1121⟩,⟨(R u121 Z2115 121),(R Z5756 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7021,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4391,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,(R Z5245 u96 96),Z1373,Z1373⟩,⟨Z2310,(R (R Z6717 u4 4) u68 68),Z2310,Z2310⟩,⟨(R u126 Z3201 126),Z7337,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z674,Z4623,Z674,Z674⟩,⟨(R u65 Z1698 65),Z5466,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2481,(R (R Z6795 u4 4) u68 68),Z2481,Z2481⟩,⟨Z3530,Z7654,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1945,(R Z5615 u96 96),Z1945,Z1945⟩,⟨Z2645,(R (R (R Z6879 u4 4) u52 52) u68 68),Z2645,Z2645⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z954,(R (R Z4871 u76 76) u107 107),Z954,Z954⟩,⟨Z1971,(R Z5657 u100 100),Z1971,Z1971⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6928,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z302 7),Z4091,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),Z5013,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2177,Z5817,Z2177,Z2177⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7063,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z503,(R Z4463 u96 96),Z503,Z503⟩,⟨(R Z1471 u61 61),(R Z5278 u107 107),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u62 Z2358 62),(R (R Z6741 u4 4) u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3372,Z7396,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z710 7),(R Z4740 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1759 u100 100),(R Z5521 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2506,(R (R Z6825 u4 4) u68 68),Z2506,Z2506⟩,⟨Z3620,(R Z7725 u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1054,Z4927,Z1054,Z1054⟩,⟨(R u71 Z2010 71),(R Z5682 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6972 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4215,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5040,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2215,Z6181,Z2215,Z2215⟩,⟨(R u121 Z3059 121),Z7197,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z599,Z4515,Z599,Z599⟩,⟨Z1553,Z5423,Z1553,Z1553⟩,⟨(R u126 Z2394 126),(R (R Z6760 u4 4) u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3427,(R Z7481 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),(R Z4779 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1817 u107 107),Z5559,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2582 u52 52),(R (R (R Z6845 u4 4) u28 28) u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3707,Z7788,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4002 u76 76) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1100,Z4968,Z1100,Z1100⟩,⟨(R (R Z2077 u100 100) u120 120),Z5725,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z6999 u28 28) u52 52),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z387,(R Z4335 u107 107),Z387,Z387⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5225,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2257,(R Z6525 u52 52),Z2257,Z2257⟩,⟨Z3117,Z7295,Z3117,Z3117⟩⟩,⟨⟨Z651,Z4567,Z651,Z651⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5445 u100 100) u107 107),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2454,(R (R Z6780 u4 4) u68 68),Z2454,Z2454⟩,⟨Z3503,Z7535,Z3503,Z3503⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4821 u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u117 Z1905 117),(R Z5598 u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2613,(R (R Z6865 u4 4) u68 68),Z2613,Z2613⟩,⟨Z3754,(R Z7851 u52 52),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z267,(R Z4031 u76 76),Z267,Z267⟩,⟨(R Z1127 u94 94),(R Z4991 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2128 121),Z5763,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2936 57),(R Z7025 u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z440,(R (R Z4422 u96 96) u100 100),Z440,Z440⟩,⟨Z1377,(R Z5250 u100 100),Z1377,Z1377⟩,⟨(R Z2320 u61 61),(R (R (R Z6721 u4 4) u28 28) u68 68),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u63 Z3231 63),(R Z7341 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z679,Z4643,Z679,Z679⟩,⟨(R u65 Z1704 65),Z5482,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2487,(R (R Z6801 u4 4) u68 68),Z2487,Z2487⟩,⟨Z3572,(R Z7671 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4844 u76 76) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1949,(R (R Z5620 u96 96) u107 107),Z1949,Z1949⟩,⟨Z2651,Z6892,Z2651,Z2651⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R Z4878 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1975,(R Z5664 u100 100),Z1975,Z1975⟩,⟨(R u117 Z2746 117),Z6934,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z317 7),Z4103,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z1193 20),Z5019,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2186 u122 122),Z5826,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7077,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4475 u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1487,Z5286,Z1487,Z1487⟩,⟨(R u62 Z2365 62),(R (R Z6745 u4 4) u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3382,(R Z7434 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z719 7),(R Z4745 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1764 u100 100),(R Z5526 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2535 121),(R (R Z6832 u4 4) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,(R Z7738 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3939 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1064 117),Z4931,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2018 71),(R Z5691 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6978,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4226,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1274 121),(R Z5209 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2245,Z6213,Z2245,Z2245⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7238 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z626,Z4526,Z626,Z626⟩,⟨(R u63 Z1566 63),Z5429,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2407 63),(R (R Z6765 u4 4) u68 68),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3439,Z7485,Z3439,Z3439⟩⟩,⟨⟨Z771,(R (R Z4801 u76 76) u100 100),Z771,Z771⟩,⟨Z1829,Z5566,Z1829,Z1829⟩,⟨Z2589,(R (R Z6849 u4 4) u68 68),Z2589,Z2589⟩,⟨Z3713,Z7804,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4010 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,Z4972,Z1105,Z1105⟩,⟨(R (R Z2081 u100 100) u120 120),Z5732,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u117 Z2864 117),Z7004,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u1 Z401 1),Z4343,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1358,(R (R Z5235 u96 96) u100 100),Z1358,Z1358⟩,⟨Z2261,(R Z6593 u52 52),Z2261,Z2261⟩,⟨(R Z3121 u122 122),Z7302,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z657,(R Z4591 u107 107),Z657,Z657⟩,⟨(R u1 Z1666 1),(R Z5449 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,(R (R Z6785 u4 4) u68 68),Z2461,Z2461⟩,⟨Z3512,Z7613,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4828 u76 76) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,(R Z5602 u96 96),Z1924,Z1924⟩,⟨Z2633,(R (R Z6869 u4 4) u68 68),Z2633,Z2633⟩,Z3759⟩⟩,⟨⟨⟨Z287,Z4055,Z287,Z287⟩,⟨(R u7 Z1139 7),(R Z4995 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2157,Z5772,Z2157,Z2157⟩,⟨(R u57 Z2941 57),(R Z7029 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4427 u96 96),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1390,(R Z5256 u100 100),Z1390,Z1390⟩,⟨Z2334,(R (R Z6726 u4 4) u68 68),Z2334,Z2334⟩,⟨(R u126 Z3302 126),Z7350,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z685,Z4666,Z685,Z685⟩,⟨Z1723,Z5489,Z1723,Z1723⟩,⟨Z2491,(R (R Z6807 u4 4) u68 68),Z2491,Z2491⟩,⟨Z3589,(R Z7688 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u20 Z877 20),(R Z4852 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1954,(R Z5627 u96 96),Z1954,Z1954⟩,⟨Z2657,Z6908,Z2657,Z2657⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z971 20),(R Z4889 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1986 7),(R Z5670 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2752 117),Z6942,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u71 Z321 71),Z4199,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 Z1202 56),(R Z5024 u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2196,(R (R Z5957 u4 4) u68 68),Z2196,Z2196⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7143 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4490 u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5296,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2380 126),(R (R Z6750 u4 4) u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3388,(R Z7444 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4771 u76 76) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1773,Z5534,Z1773,Z1773⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6836 u4 4) u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3663,(R Z7744 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3983 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R Z4954 u100 100),Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z5708 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2792 62),(R Z6982 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4235,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),Z5214,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2249,Z6273,Z2249,Z2249⟩,⟨Z3103,(R (R Z7255 u28 28) u52 52),Z3103,Z3103⟩⟩,⟨⟨Z632,Z4535,Z632,Z632⟩,⟨(R Z1600 u96 96),(R (R Z5434 u96 96) u107 107),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2429,(R (R (R Z6769 u4 4) u28 28) u68 68),Z2429,Z2429⟩,⟨Z3454,Z7503,Z3454,Z3454⟩⟩,⟨⟨Z777,(R (R Z4813 u76 76) u96 96),Z777,Z777⟩,⟨Z1871,(R (R Z5587 u96 96) u100 100),Z1871,Z1871⟩,⟨Z2599,(R (R Z6856 u4 4) u68 68),Z2599,Z2599⟩,⟨Z3719,Z7833,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4019 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,(R Z4980 u96 96),Z1112,Z1112⟩,⟨(R u57 Z2089 57),Z5745,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u56 Z2888 56),Z7012,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4376 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),(R Z5239 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R Z6713 u4 4) u68 68),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R u62 Z3191 62),Z7320,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z665,(R Z4599 u107 107),Z665,Z665⟩,⟨(R u65 Z1689 65),Z5457,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2477 u64 64),(R (R Z6790 u4 4) u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3522,(R Z7633 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4833 u76 76) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1935,(R Z5609 u96 96),Z1935,Z1935⟩,⟨Z2640,(R (R Z6875 u4 4) u68 68),Z2640,Z2640⟩,Z3764⟩⟩,⟨⟨⟨Z291,Z4068,Z291,Z291⟩,⟨(R u7 Z1148 7),Z5002,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2162,(R Z5790 u107 107),Z2162,Z2162⟩,⟨(R (R u57 Z2948 57) u61 61),Z7035,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4435 u96 96) u107 107),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u90 Z1424 90),Z5262,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2344 u125 125),(R (R Z6732 u4 4) u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3321,Z7365,Z3321,Z3321⟩⟩,⟨⟨Z693,Z4687,Z693,Z693⟩,⟨Z1735,(R Z5510 u96 96),Z1735,Z1735⟩,⟨Z2498,(R (R Z6813 u4 4) u68 68),Z2498,Z2498⟩,⟨Z3596,(R (R Z7695 u28 28) u52 52),Z3596,Z3596⟩⟩,⟨⟨(R u90 Z907 90),(R Z4860 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1959,(R Z5636 u96 96),Z1959,Z1959⟩,⟨Z2661,Z6917,Z2661,Z2661⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R (R Z4868 u76 76) u107 107),Z917,Z917⟩,⟨Z1966,(R (R Z5654 u100 100) u107 107),Z1966,Z1966⟩,⟨Z2694,Z6923,Z2694,Z2694⟩⟩,⟨⟨Z296,Z4083,Z296,Z296⟩,⟨(R u71 Z1167 71),Z5007,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2171,(R Z5800 u107 107),Z2171,Z2171⟩,⟨(R u121 Z2962 121),Z7055,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z493,(R Z4447 u96 96),Z493,Z493⟩,⟨Z1461,Z5272,Z1461,Z1461⟩,⟨(R u62 Z2351 62),(R (R (R Z6738 u4 4) u28 28) u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3337,Z7389,Z3337,Z3337⟩⟩,⟨⟨(R Z703 u94 94),(R Z4737 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1756,(R Z5515 u96 96),Z1756,Z1756⟩,⟨Z2503,(R (R (R Z6819 u4 4) u28 28) u68 68),Z2503,Z2503⟩,⟨Z3617,(R Z7703 u52 52),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1046 u53 53),(R Z4924 u96 96),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1996 7),(R (R Z5678 u100 100) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6968,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4208 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5034,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2210,Z6057,Z2210,Z2210⟩,⟨(R u57 Z3034 57),Z7176,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R Z4507 u100 100),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨(R u62 Z1515 62),Z5420,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2390 126),(R (R Z6756 u4 4) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3422,Z7458,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z746 71),(R Z4776 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1814 u100 100),Z5544,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2560,(R (R (R Z6842 u4 4) u28 28) u68 68),Z2560,Z2560⟩,⟨Z3675,(R (R Z7768 u28 28) u52 52),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3996 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1097,Z4960,Z1097,Z1097⟩,⟨(R u56 Z2047 56),Z5715,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z2816 126),(R Z6993 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4322 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5222 u96 96),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2254,Z6505,Z2254,Z2254⟩,⟨Z3114,Z7278,Z3114,Z3114⟩⟩,⟨⟨Z647,Z4559,Z647,Z647⟩,⟨Z1608,(R Z5441 u96 96),Z1608,Z1608⟩,⟨(R Z2451 u127 127),(R (R Z6775 u4 4) u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3470,Z7518,Z3470,Z3470⟩⟩,⟨⟨Z799,(R Z4818 u76 76),Z799,Z799⟩,⟨(R u117 Z1900 117),(R (R Z5592 u96 96) u100 100),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2610 u122 122),(R (R (R Z6861 u4 4) u52 52) u68 68),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3738,(R Z7846 u52 52),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4027 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),(R Z4985 u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2117 121),(R Z5759 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z7022,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4399,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1374,(R Z5247 u100 100),Z1374,Z1374⟩,⟨(R Z2316 u61 61),(R (R Z6718 u4 4) u68 68),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3202 126),Z7338,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z675,Z4627,Z675,Z675⟩,⟨(R u65 Z1700 65),Z5467,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2482,(R (R (R Z6796 u4 4) u28 28) u68 68),Z2482,Z2482⟩,⟨Z3531,Z7657,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4841 u76 76) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1946,(R (R Z5617 u96 96) u107 107),Z1946,Z1946⟩,⟨Z2646,(R (R (R Z6881 u4 4) u52 52) u68 68),Z2646,Z2646⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z958,(R (R Z4874 u76 76) u107 107),Z958,Z958⟩,⟨Z1972,(R Z5658 u100 100),Z1972,Z1972⟩,⟨(R (R Z2716 u84 84) u100 100),Z6929,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z307 7),Z4092,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u71 Z1174 71),Z5014,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2180,Z5818,Z2180,Z2180⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7064,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z514,(R Z4470 u100 100),Z514,Z514⟩,⟨(R Z1472 u61 61),(R Z5280 u107 107),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2360 62),(R (R Z6742 u4 4) u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3373,Z7412,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z713 7),(R Z4741 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1760 u100 100),(R (R Z5523 u100 100) u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2507,(R (R (R Z6827 u4 4) u52 52) u68 68),Z2507,Z2507⟩,⟨Z3632,Z7727,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),(R Z4928 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2012 71),(R Z5685 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6973,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4218 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5042,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2242,Z6189,Z2242,Z2242⟩,⟨(R (R Z3069 u107 107) u127 127),Z7199,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z609,(R Z4518 u107 107),Z609,Z609⟩,⟨Z1554,Z5424,Z1554,Z1554⟩,⟨Z2401,(R (R Z6761 u4 4) u68 68),Z2401,Z2401⟩,⟨Z3430,Z7482,Z3430,Z3430⟩⟩,⟨⟨Z758,(R Z4782 u76 76),Z758,Z758⟩,⟨Z1819,Z5560,Z1819,Z1819⟩,⟨(R Z2584 u52 52),(R (R (R (R Z6846 u4 4) u28 28) u52 52) u68 68),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3708,Z7791,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4004 u76 76) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1101,Z4969,Z1101,Z1101⟩,⟨(R Z2078 u100 100),Z5726,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7000 u28 28),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4339,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5227,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2258,Z6529,Z2258,Z2258⟩,⟨(R Z3118 u122 122),(R Z7297 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z652,Z4571,Z652,Z652⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5446 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2456,(R (R Z6782 u4 4) u68 68),Z2456,Z2456⟩,⟨Z3505,Z7558,Z3505,Z3505⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z4824 u76 76),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u117 Z1911 117),(R (R Z5599 u96 96) u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2626,(R (R Z6866 u4 4) u68 68),Z2626,Z2626⟩,⟨Z3756,(R Z7852 u52 52),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z268,(R Z4042 u76 76),Z268,Z268⟩,⟨(R Z1128 u94 94),(R Z4992 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2131 u107 107),Z5766,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z2937 57),Z7026,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z453,(R (R Z4423 u96 96) u100 100),Z453,Z453⟩,⟨Z1378,(R Z5251 u100 100),Z1378,Z1378⟩,⟨(R Z2321 u61 61),(R (R Z6723 u4 4) u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7342,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z680,Z4644,Z680,Z680⟩,⟨Z1706,Z5483,Z1706,Z1706⟩,⟨Z2488,(R (R Z6802 u4 4) u68 68),Z2488,Z2488⟩,⟨Z3574,Z7673,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4847 u76 76) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1950,(R (R Z5623 u96 96) u107 107),Z1950,Z1950⟩,⟨Z2652,Z6897,Z2652,Z2652⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R Z4881 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1976,(R Z5665 u100 100),Z1976,Z1976⟩,⟨(R u117 Z2748 117),Z6935,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4114,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5021 u107 107),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2187 u122 122),Z5830,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3020 57),Z7078,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4478 u100 100) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1490,Z5287,Z1490,Z1490⟩,⟨(R u62 Z2367 62),(R (R (R Z6746 u4 4) u52 52) u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3384,Z7439,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),(R Z4746 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,(R Z5527 u100 100),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6833 u4 4) u68 68),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3651,(R (R Z7739 u28 28) u52 52),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3955,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u117 Z1067 117),Z4932,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2019 71),(R Z5693 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6979,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4227,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R Z5210 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2246,Z6229,Z2246,Z2246⟩,⟨(R (R Z3094 u28 28) u64 64),Z7239,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z628,Z4527,Z628,Z628⟩,⟨(R u63 Z1569 63),(R (R Z5431 u96 96) u100 100),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u63 Z2413 63),(R (R Z6766 u4 4) u68 68),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3446,(R Z7486 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z773,(R Z4802 u76 76),Z773,Z773⟩,⟨(R (R Z1842 u4 4) u52 52),Z5570,(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨Z2590,(R (R Z6852 u4 4) u68 68),Z2590,Z2590⟩,⟨Z3715,Z7808,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4011 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1106,Z4973,Z1106,Z1106⟩,⟨(R (R Z2082 u100 100) u120 120),Z5733,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7005,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z402 1),Z4351,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1361,(R Z5236 u96 96),Z1361,Z1361⟩,⟨Z2262,Z6633,Z2262,Z2262⟩,⟨(R u62 Z3188 62),Z7303,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z661,(R Z4594 u107 107),Z661,Z661⟩,⟨(R u1 Z1672 1),(R Z5452 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,(R (R Z6786 u4 4) u68 68),Z2463,Z2463⟩,⟨Z3515,Z7614,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4829 u76 76) u96 96) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,(R Z5603 u96 96),Z1925,Z1925⟩,⟨(R Z2634 u52 52),(R (R Z6870 u4 4) u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3760⟩⟩,⟨⟨⟨Z288,Z4063,Z288,Z288⟩,⟨(R u7 Z1141 7),(R Z4996 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2159,Z5774,Z2159,Z2159⟩,⟨(R u57 Z2945 57),Z7030,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4431 u96 96),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1391,Z5258,Z1391,Z1391⟩,⟨Z2336,(R (R Z6727 u4 4) u68 68),Z2336,Z2336⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7356 u28 28),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨Z687,Z4667,Z687,Z687⟩,⟨Z1724,Z5497,Z1724,Z1724⟩,⟨Z2493,(R (R (R Z6808 u4 4) u28 28) u68 68),Z2493,Z2493⟩,⟨Z3591,(R Z7690 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u90 Z895 90),(R Z4853 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1955,(R Z5630 u96 96),Z1955,Z1955⟩,⟨Z2658,Z6911,Z2658,Z2658⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z4892 u76 76),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u7 Z1987 7),(R (R Z5672 u100 100) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2755 117),Z6943,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z322 71),Z4200,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5027 u107 107),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2198,(R (R Z5961 u4 4) u68 68),Z2198,Z2198⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7154,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z547,(R Z4492 u100 100),Z547,Z547⟩,⟨(R (R Z1498 u94 94) u125 125),Z5298,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2382 126),(R (R Z6751 u4 4) u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3390,(R Z7450 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4772 u76 76) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1787,Z5535,Z1787,Z1787⟩,⟨(R u121 Z2547 121),(R (R (R Z6837 u4 4) u52 52) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3670,(R Z7751 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3984 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,Z4955,Z1079,Z1079⟩,⟨Z2030,Z5709,Z2030,Z2030⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6986,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4247,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1316 90),Z5215,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2250,Z6325,Z2250,Z2250⟩,⟨Z3104,(R Z7263 u52 52),Z3104,Z3104⟩⟩,⟨⟨Z635,Z4547,Z635,Z635⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5435 u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2431,(R (R Z6771 u4 4) u68 68),Z2431,Z2431⟩,⟨Z3455,Z7508,Z3455,Z3455⟩⟩,⟨⟨Z779,(R (R Z4814 u76 76) u100 100),Z779,Z779⟩,⟨Z1893,(R (R Z5588 u96 96) u100 100),Z1893,Z1893⟩,⟨Z2602,(R (R Z6857 u4 4) u68 68),Z2602,Z2602⟩,⟨Z3722,Z7837,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4020 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R Z4981 u96 96),Z1114,Z1114⟩,⟨(R u57 Z2095 57),(R Z5753 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u56 Z2894 56),Z7016,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u65 Z422 65),Z4379,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1368,(R Z5240 u96 96),Z1368,Z1368⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R Z6714 u4 4) u68 68),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R u62 Z3192 62),Z7332,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z667,(R Z4603 u107 107),Z667,Z667⟩,⟨(R u65 Z1692 65),Z5458,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2478 u64 64),(R (R (R Z6791 u4 4) u52 52) u68 68),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3524,Z7639,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4836 u76 76) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,(R Z5610 u96 96),Z1937,Z1937⟩,⟨Z2642,(R (R (R Z6876 u4 4) u52 52) u68 68),Z2642,Z2642⟩,Z3775⟩⟩,⟨⟨⟨Z292,(R Z4071 u96 96),Z292,Z292⟩,⟨(R u71 Z1158 71),(R Z5003 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2163,(R Z5791 u107 107),Z2163,Z2163⟩,⟨(R u121 Z2955 121),(R Z7036 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z484,(R Z4437 u96 96),Z484,Z484⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5263,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R Z2345 u125 125),(R (R Z6733 u4 4) u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3326,Z7372,Z3326,Z3326⟩⟩,⟨⟨Z696,Z4703,Z696,Z696⟩,⟨Z1743,(R Z5511 u96 96),Z1743,Z1743⟩,⟨Z2499,(R (R Z6814 u4 4) u68 68),Z2499,Z2499⟩,⟨Z3613,Z7698,Z3613,Z3613⟩⟩,⟨⟨(R u90 Z908 90),(R Z4861 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1961,(R Z5638 u96 96),Z1961,Z1961⟩,⟨Z2662,Z6918,Z2662,Z2662⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z926 20),(R (R Z4869 u76 76) u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1968,(R Z5655 u100 100),Z1968,Z1968⟩,⟨(R (R Z2713 u100 100) u120 120),Z6926,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z297,(R Z4086 u107 107),Z297,Z297⟩,⟨(R u71 Z1169 71),Z5010,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2173,(R Z5802 u107 107),Z2173,Z2173⟩,⟨(R u121 Z2963 121),Z7056,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z497,(R Z4451 u96 96),Z497,Z497⟩,⟨(R Z1469 u61 61),Z5275,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 Z2354 62),(R (R Z6739 u4 4) u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3339,(R Z7390 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4738 u76 76) u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1757,(R Z5516 u96 96),Z1757,Z1757⟩,⟨Z2504,(R (R Z6822 u4 4) u68 68),Z2504,Z2504⟩,⟨Z3618,Z7719,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1051,(R Z4925 u100 100),Z1051,Z1051⟩,⟨(R u7 Z1997 7),(R Z5680 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6969 u52 52),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4210,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5036,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2212,Z6097,Z2212,Z2212⟩,⟨(R u121 Z3046 121),Z7179,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R Z4508 u100 100),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨(R u62 Z1516 62),Z5421,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2391 126),(R (R Z6757 u4 4) u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3424,(R Z7459 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z748 71),(R Z4777 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5545,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2570,(R (R (R Z6843 u4 4) u28 28) u68 68),Z2570,Z2570⟩,⟨Z3677,Z7773,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z3998 u76 76) u96 96),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1098,(R Z4966 u96 96),Z1098,Z1098⟩,⟨Z2058,(R Z5717 u107 107),Z2058,Z2058⟩,⟨(R u126 Z2818 126),(R Z6995 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4324 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5223 u100 100),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2255,Z6513,Z2255,Z2255⟩,⟨Z3115,Z7283,Z3115,Z3115⟩⟩,⟨⟨Z649,Z4564,Z649,Z649⟩,⟨Z1614,(R Z5443 u100 100),Z1614,Z1614⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z6776 u4 4) u68 68),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3471,(R Z7520 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4819 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1902,(R (R Z5593 u96 96) u100 100),Z1902,Z1902⟩,⟨(R Z2611 u122 122),(R (R Z6863 u4 4) u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3739,(R Z7848 u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4028 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u94 94),(R Z4986 u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2119 121),Z5761,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z7023,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4403,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,(R Z5248 u100 100),Z1375,Z1375⟩,⟨(R Z2318 u61 61),(R (R Z6719 u4 4) u68 68),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3207 126),Z7339,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z676,Z4628,Z676,Z676⟩,⟨(R u65 Z1701 65),Z5468,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2485,(R (R Z6797 u4 4) u68 68),Z2485,Z2485⟩,⟨Z3533,(R Z7658 u52 52),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4842 u76 76) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1947,(R (R Z5618 u96 96) u107 107),Z1947,Z1947⟩,⟨Z2647,(R (R (R Z6883 u4 4) u52 52) u68 68),Z2647,Z2647⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,(R Z4876 u76 76),Z961,Z961⟩,⟨Z1973,(R Z5661 u100 100),Z1973,Z1973⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6930 u52 52),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z308 7),Z4094,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),Z5015,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2183 u122 122),Z5821,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7070,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z515,(R Z4471 u100 100),Z515,Z515⟩,⟨(R Z1473 u61 61),(R Z5283 u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 Z2362 62),(R (R Z6743 u4 4) u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3375,Z7428,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4742 u76 76) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1761 u100 100),(R Z5524 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2509 57),(R (R (R Z6829 u4 4) u28 28) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,(R Z7728 u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1058 117),Z4929,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2013 71),(R Z5687 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2772,Z6975,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z332 71),(R Z4219 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5049,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2243,(R Z6193 u28 28),Z2243,Z2243⟩,⟨Z3071,Z7203,Z3071,Z3071⟩⟩,⟨⟨Z621,(R Z4519 u107 107),Z621,Z621⟩,⟨(R u63 Z1557 63),Z5425,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2402,(R (R (R Z6762 u4 4) u52 52) u68 68),Z2402,Z2402⟩,⟨Z3434,Z7483,Z3434,Z3434⟩⟩,⟨⟨Z762,(R Z4799 u76 76),Z762,Z762⟩,⟨Z1820,Z5561,Z1820,Z1820⟩,⟨Z2585,(R (R (R Z6847 u4 4) u28 28) u68 68),Z2585,Z2585⟩,⟨Z3710,(R Z7792 u52 52),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4006 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1102,(R Z4970 u107 107),Z1102,Z1102⟩,⟨(R (R Z2079 u100 100) u120 120),Z5727,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7002,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4340,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,Z5228,Z1341,Z1341⟩,⟨Z2259,(R Z6533 u28 28),Z2259,Z2259⟩,⟨(R Z3119 u122 122),Z7298,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z653,Z4583,Z653,Z653⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5447 u100 100),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2458,(R (R (R Z6783 u4 4) u28 28) u68 68),Z2458,Z2458⟩,⟨Z3509,Z7561,Z3509,Z3509⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R (R Z4826 u76 76) u96 96) u100 100),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u117 Z1914 117),(R Z5600 u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2629,(R (R (R Z6867 u4 4) u52 52) u68 68),Z2629,Z2629⟩,Z3757⟩⟩,⟨⟨⟨Z269,(R Z4043 u76 76),Z269,Z269⟩,⟨(R u7 Z1135 7),(R (R Z4993 u100 100) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z5768,Z2136,Z2136⟩,⟨(R u57 Z2939 57),Z7027,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4424 u96 96) u100 100),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1388,(R Z5252 u100 100),Z1388,Z1388⟩,⟨Z2325,(R (R Z6724 u4 4) u68 68),Z2325,Z2325⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7343 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z682,Z4651,Z682,Z682⟩,⟨Z1712,Z5486,Z1712,Z1712⟩,⟨Z2489,(R (R Z6803 u4 4) u68 68),Z2489,Z2489⟩,⟨Z3575,Z7674,Z3575,Z3575⟩⟩,⟨⟨Z859,(R Z4849 u76 76),Z859,Z859⟩,⟨Z1951,(R Z5625 u96 96),Z1951,Z1951⟩,⟨Z2655,Z6901,Z2655,Z2655⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),(R Z4883 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1981 7),(R Z5666 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2749 117),Z6937,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z319 71),Z4115,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u56 Z1197 56),(R Z5022 u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2188 u122 122),Z5845,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3021 57),(R Z7118 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4480 u100 100) u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5290,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 Z2368 62),(R (R Z6748 u4 4) u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3385,Z7440,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),(R Z4749 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1767,(R Z5530 u100 100),Z1767,Z1767⟩,⟨(R u121 Z2541 121),(R (R Z6834 u4 4) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3656,(R Z7742 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3975 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1070,Z4952,Z1070,Z1070⟩,⟨(R u71 Z2021 71),(R Z5696 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2789 62),(R Z6980 u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4231,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),Z5211,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2247,Z6245,Z2247,Z2247⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7244,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z629,Z4530,Z629,Z629⟩,⟨Z1590,(R Z5432 u96 96),Z1590,Z1590⟩,⟨(R u63 Z2415 63),(R (R Z6767 u4 4) u68 68),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3451,(R Z7488 u52 52),Z3451,Z3451⟩⟩,⟨⟨Z774,(R Z4805 u76 76),Z774,Z774⟩,⟨(R (R Z1843 u4 4) u52 52),Z5572,(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨Z2596,(R (R Z6853 u4 4) u68 68),Z2596,Z2596⟩,⟨Z3716,(R Z7810 u52 52),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4014 u76 76) u107 107),Z194,Z194⟩,⟨Z1108,Z4974,Z1108,Z1108⟩,⟨Z2083,Z5736,Z2083,Z2083⟩,⟨(R u56 Z2881 56),Z7006,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u65 Z415 65),Z4363,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),(R Z5237 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2280,Z6653,Z2280,Z2280⟩,⟨(R u62 Z3189 62),Z7308,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z663,(R Z4595 u107 107),Z663,Z663⟩,⟨(R u1 Z1674 1),Z5454,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2472,(R (R Z6788 u4 4) u68 68),Z2472,Z2472⟩,⟨Z3519,(R Z7616 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4830 u76 76) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1928,(R Z5606 u96 96),Z1928,Z1928⟩,⟨(R Z2635 u52 52),(R (R (R Z6872 u4 4) u52 52) u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3762⟩⟩,⟨⟨⟨Z289,Z4064,Z289,Z289⟩,⟨(R u7 Z1145 7),(R Z4997 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2160,Z5781,Z2160,Z2160⟩,⟨(R u57 Z2946 57),Z7031,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z473,(R Z4432 u96 96),Z473,Z473⟩,⟨Z1392,Z5260,Z1392,Z1392⟩,⟨Z2339,(R (R (R Z6729 u4 4) u52 52) u68 68),Z2339,Z2339⟩,⟨Z3317,(R Z7357 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z689,Z4675,Z689,Z689⟩,⟨Z1726,Z5501,Z1726,Z1726⟩,⟨Z2495,(R (R Z6810 u4 4) u68 68),Z2495,Z2495⟩,⟨Z3594,(R Z7691 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z897,(R Z4857 u76 76),Z897,Z897⟩,⟨Z1956,(R Z5632 u96 96),Z1956,Z1956⟩,⟨Z2659,Z6912,Z2659,Z2659⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R Z4896 u76 76),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52)⟩,⟨(R u7 Z1990 7),(R (R Z5673 u100 100) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2758 117),Z6945,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4203 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5029,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2204,(R (R Z6001 u4 4) u68 68),Z2204,Z2204⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7163,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z550,(R Z4494 u100 100),Z550,Z550⟩,⟨(R u62 Z1504 62),Z5305,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2384 126),(R (R Z6753 u4 4) u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3412,(R (R Z7451 u28 28) u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z740 71),(R Z4773 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1788,Z5536,Z1788,Z1788⟩,⟨(R u121 Z2548 121),(R (R (R Z6839 u4 4) u28 28) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3671,(R Z7754 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3991 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,Z4956,Z1082,Z1082⟩,⟨Z2041,Z5710,Z2041,Z2041⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6988,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4315,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1317 90),Z5216,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2251,Z6329,Z2251,Z2251⟩,⟨Z3105,Z7273,Z3105,Z3105⟩⟩,⟨⟨Z641,(R Z4554 u107 107),Z641,Z641⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5436 u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z6772 u4 4) u68 68),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3456,(R Z7510 u52 52),Z3456,Z3456⟩⟩,⟨⟨Z780,(R Z4815 u76 76),Z780,Z780⟩,⟨(R Z1894 u53 53),(R (R (R Z5589 u96 96) u100 100) u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2605,(R (R Z6858 u4 4) u68 68),Z2605,Z2605⟩,⟨Z3733,Z7843,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4022 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,(R (R Z4982 u96 96) u107 107),Z1115,Z1115⟩,⟨(R u57 Z2097 57),(R Z5754 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z7019,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4383,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1369,(R Z5241 u96 96),Z1369,Z1369⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z6715 u4 4) u68 68),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u62 Z3193 62),(R Z7333 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z670,(R Z4614 u107 107),Z670,Z670⟩,⟨(R u65 Z1694 65),Z5462,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2479 u64 64),(R (R Z6793 u4 4) u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3527,(R Z7641 u52 52),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4838 u76 76) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1939,(R Z5611 u96 96),Z1939,Z1939⟩,⟨Z2643,(R (R Z6877 u4 4) u68 68),Z2643,Z2643⟩,Z3776⟩⟩,⟨⟨⟨Z293,(R Z4072 u96 96),Z293,Z293⟩,⟨(R u71 Z1161 71),Z5004,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2164,(R Z5794 u107 107),Z2164,Z2164⟩,⟨(R u121 Z2956 121),Z7037,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4439 u96 96),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1447,Z5269,Z1447,Z1447⟩,⟨(R Z2346 u125 125),(R (R Z6734 u4 4) u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3327,Z7378,Z3327,Z3327⟩⟩,⟨⟨(R Z699 u94 94),Z4704,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1744,(R (R Z5512 u96 96) u107 107),Z1744,Z1744⟩,⟨Z2500,(R (R Z6815 u4 4) u68 68),Z2500,Z2500⟩,⟨Z3614,Z7699,Z3614,Z3614⟩⟩,⟨⟨Z909,(R Z4862 u76 76),Z909,Z909⟩,⟨Z1962,(R Z5641 u96 96),Z1962,Z1962⟩,⟨Z2663,Z6919,Z2663,Z2663⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z943,(R (R Z4870 u76 76) u107 107),Z943,Z943⟩,⟨Z1969,(R Z5656 u100 100),Z1969,Z1969⟩,⟨(R (R Z2714 u84 84) u120 120),Z6927,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z298,(R Z4087 u107 107),Z298,Z298⟩,⟨(R u71 Z1171 71),(R Z5012 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2175,(R Z5809 u107 107),Z2175,Z2175⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7059,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z500,(R Z4462 u96 96),Z500,Z500⟩,⟨(R Z1470 u61 61),(R Z5277 u107 107),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u62 Z2356 62),(R (R Z6740 u4 4) u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3341,Z7392,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4739 u76 76) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,(R Z5519 u96 96),Z1758,Z1758⟩,⟨Z2505,(R (R Z6824 u4 4) u68 68),Z2505,Z2505⟩,⟨Z3619,Z7723,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),Z4926,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2007 71),(R Z5681 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6971,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4211,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),Z5037,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2213,Z6145,Z2213,Z2213⟩,⟨(R u121 Z3048 121),Z7183,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),Z4514,(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R u62 Z1520 62),(R Z5422 u107 107),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2393 126),(R (R Z6759 u4 4) u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3425,Z7479,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),(R Z4778 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5553 u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2581 u52 52),(R (R (R Z6844 u4 4) u28 28) u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3679,Z7787,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3999 u76 76) u96 96),Z88,Z88⟩,⟨Z1099,(R Z4967 u100 100),Z1099,Z1099⟩,⟨Z2071,(R Z5720 u107 107),Z2071,Z2071⟩,⟨Z2825,(R Z6996 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z370 71),Z4331,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5224,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2256,Z6517,Z2256,Z2256⟩,⟨Z3116,Z7294,Z3116,Z3116⟩⟩,⟨⟨Z650,Z4566,Z650,Z650⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5444 u100 100),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z6779 u4 4) u68 68),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3501,(R (R Z7529 u28 28) u52 52),Z3501,Z3501⟩⟩,⟨⟨(R Z806 u76 76),(R Z4820 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u117 Z1903 117),(R (R Z5596 u96 96) u100 100),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2612 u122 122),(R (R Z6864 u4 4) u68 68),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3741,(R Z7849 u52 52),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z247,(R Z4030 u76 76),Z247,Z247⟩,⟨(R Z1126 u94 94),(R Z4989 u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2126 121),Z5762,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2933 57),Z7024,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z436,Z4415,Z436,Z436⟩,⟨Z1376,(R (R Z5249 u100 100) u107 107),Z1376,Z1376⟩,⟨(R Z2319 u61 61),(R (R Z6720 u4 4) u68 68),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7340,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z677,Z4631,Z677,Z677⟩,⟨(R u65 Z1703 65),Z5481,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2486,(R (R Z6799 u4 4) u68 68),Z2486,Z2486⟩,⟨Z3534,Z7667,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4843 u76 76) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1948,(R (R Z5619 u96 96) u107 107),Z1948,Z1948⟩,⟨Z2649,Z6889,Z2649,Z2649⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R Z4877 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1974,(R (R Z5663 u100 100) u107 107),Z1974,Z1974⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6931,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4095,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1182,Z5016,Z1182,Z1182⟩,⟨(R Z2185 u122 122),Z5823,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3018,Z7073,Z3018,Z3018⟩⟩,⟨⟨Z519,(R Z4474 u100 100),Z519,Z519⟩,⟨Z1485,Z5285,Z1485,Z1485⟩,⟨(R u62 Z2364 62),(R (R Z6744 u4 4) u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3380,Z7431,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z716 7),(R Z4743 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1762 u100 100),(R Z5525 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2515 57),(R (R Z6831 u4 4) u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3645,(R Z7737 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3895 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1062 117),Z4930,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2016 71),(R Z5688 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6976,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4223,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5208,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2244,Z6209,Z2244,Z2244⟩,⟨(R (R Z3092 u52 52) u64 64),Z7232,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z625,Z4523,Z625,Z625⟩,⟨(R u63 Z1560 63),Z5426,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u63 Z2404 63),(R (R Z6764 u4 4) u68 68),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3437,(R Z7484 u52 52),Z3437,Z3437⟩⟩,⟨⟨Z770,(R (R Z4800 u76 76) u96 96),Z770,Z770⟩,⟨Z1823,Z5564,Z1823,Z1823⟩,⟨(R Z2586 u52 52),(R (R Z6848 u4 4) u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3712,(R Z7794 u52 52),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4007 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,Z4971,Z1103,Z1103⟩,⟨(R Z2080 u120 120),Z5730,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u117 Z2863 117),Z7003,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4342,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1355,Z5229,Z1355,Z1355⟩,⟨Z2260,Z6581,Z2260,Z2260⟩,⟨(R Z3120 u122 122),Z7301,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z654,(R Z4590 u107 107),Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z5448 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,(R (R Z6784 u4 4) u68 68),Z2459,Z2459⟩,⟨Z3510,(R (R Z7595 u28 28) u52 52),Z3510,Z3510⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4827 u76 76) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1919,(R Z5601 u96 96),Z1919,Z1919⟩,⟨Z2632,(R (R Z6868 u4 4) u68 68),Z2632,Z2632⟩,Z3758⟩⟩,⟨⟨⟨Z270,(R Z4044 u76 76),Z270,Z270⟩,⟨(R u7 Z1137 7),(R Z4994 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,Z5769,Z2151,Z2151⟩,⟨(R u57 Z2940 57),Z7028,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z462,(R Z4426 u96 96),Z462,Z462⟩,⟨Z1389,(R Z5253 u100 100),Z1389,Z1389⟩,⟨Z2332,(R (R Z6725 u4 4) u68 68),Z2332,Z2332⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7348,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z683,Z4655,Z683,Z683⟩,⟨Z1715,Z5488,Z1715,Z1715⟩,⟨Z2490,(R (R (R Z6804 u4 4) u52 52) u68 68),Z2490,Z2490⟩,⟨Z3579,Z7678,Z3579,Z3579⟩⟩,⟨⟨Z864,(R Z4851 u76 76),Z864,Z864⟩,⟨Z1953,(R Z5626 u96 96),Z1953,Z1953⟩,⟨Z2656,Z6905,Z2656,Z2656⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R Z4887 u76 76),Z969,Z969⟩,⟨(R u7 Z1984 7),(R Z5667 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2751 117),Z6940,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4195,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5023 u107 107),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2194,Z5855,Z2194,Z2194⟩,⟨(R u57 Z3022 57),(R Z7126 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4486 u100 100),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5292,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2377 126),(R (R Z6749 u4 4) u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3386,(R Z7442 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z733 71),(R Z4770 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1770,Z5532,Z1770,Z1770⟩,⟨(R u121 Z2542 121),(R (R Z6835 u4 4) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3658,(R Z7743 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3976 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R Z4953 u96 96),Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R Z5700 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2790 62),Z6981,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4232,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),Z5212,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,Z6269,Z2248,Z2248⟩,⟨Z3102,(R Z7246 u52 52),Z3102,Z3102⟩⟩,⟨⟨Z631,Z4531,Z631,Z631⟩,⟨Z1591,(R Z5433 u96 96),Z1591,Z1591⟩,⟨Z2423,(R (R Z6768 u4 4) u68 68),Z2423,Z2423⟩,⟨Z3452,Z7489,Z3452,Z3452⟩⟩,⟨⟨Z775,(R Z4807 u76 76),Z775,Z775⟩,⟨(R (R Z1844 u4 4) u52 52),Z5579,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨Z2598,(R (R (R Z6854 u4 4) u52 52) u68 68),Z2598,Z2598⟩,⟨Z3718,(R Z7830 u52 52),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4018 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1109,(R (R Z4979 u96 96) u100 100),Z1109,Z1109⟩,⟨(R u57 Z2086 57),Z5738,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u56 Z2882 56),Z7008,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4371 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),(R (R Z5238 u96 96) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6677,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R u62 Z3190 62),Z7309,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z664,(R Z4598 u107 107),Z664,Z664⟩,⟨(R u1 Z1675 1),Z5456,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2475 u64 64),(R (R Z6789 u4 4) u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3521,(R Z7630 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4832 u76 76) u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1931,(R (R Z5608 u96 96) u107 107),Z1931,Z1931⟩,⟨(R Z2638 u52 52),(R (R Z6874 u4 4) u68 68),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3763⟩⟩,⟨⟨⟨Z290,Z4067,Z290,Z290⟩,⟨(R u7 Z1146 7),(R Z5000 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2161,(R Z5789 u107 107),Z2161,Z2161⟩,⟨(R u57 Z2947 57),Z7033,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4434 u96 96) u107 107),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1393,Z5261,Z1393,Z1393⟩,⟨(R Z2342 u125 125),(R (R Z6731 u4 4) u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3319,(R (R Z7360 u28 28) u52 52),Z3319,Z3319⟩⟩,⟨⟨Z691,Z4686,Z691,Z691⟩,⟨Z1729,(R (R Z5509 u96 96) u100 100),Z1729,Z1729⟩,⟨Z2497,(R (R Z6811 u4 4) u68 68),Z2497,Z2497⟩,⟨Z3595,(R Z7693 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4859 u76 76) u107 107),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1957,(R Z5633 u96 96),Z1957,Z1957⟩,⟨Z2660,Z6916,Z2660,Z2660⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),Z4922,(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52)⟩,⟨(R u7 Z1992 7),(R (R Z5674 u100 100) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2761 117),Z6955,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4206 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5030,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2207,(R (R Z6013 u4 4) u68 68),Z2207,Z2207⟩,⟨(R u57 Z3032 57),Z7167,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z553,(R Z4495 u100 100),Z553,Z553⟩,⟨(R u62 Z1509 62),(R Z5418 u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2386 126),(R (R (R Z6754 u4 4) u28 28) u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3413,Z7456,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z742 71),(R Z4774 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1791,Z5540,Z1791,Z1791⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z6840 u4 4) u28 28) u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3672,(R Z7760 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3992 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1083,Z4958,Z1083,Z1083⟩,⟨(R u56 Z2042 56),Z5711,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6989,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4316,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1322 90),Z5217,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2252,Z6357,Z2252,Z2252⟩,⟨Z3106,Z7274,Z3106,Z3106⟩⟩,⟨⟨Z644,(R Z4555 u107 107),Z644,Z644⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5437 u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2449 u107 107),(R (R Z6773 u4 4) u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3458,(R Z7512 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z783,(R Z4816 u76 76),Z783,Z783⟩,⟨(R Z1897 u53 53),(R (R Z5590 u96 96) u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2607 u122 122),(R (R Z6859 u4 4) u68 68),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3735,(R Z7844 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4023 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1118,(R Z4983 u96 96),Z1118,Z1118⟩,⟨(R u57 Z2099 57),(R Z5755 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z7020 u52 52),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4387 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,(R Z5242 u96 96),Z1372,Z1372⟩,⟨Z2295,(R (R Z6716 u4 4) u68 68),Z2295,Z2295⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7334,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z673,(R Z4615 u107 107),Z673,Z673⟩,⟨(R u65 Z1695 65),Z5465,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2480 u64 64),(R (R Z6794 u4 4) u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3528,(R (R Z7650 u28 28) u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4839 u76 76) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1942,(R Z5612 u96 96),Z1942,Z1942⟩,⟨Z2644,(R (R Z6878 u4 4) u68 68),Z2644,Z2644⟩,Z3778⟩⟩,⟨⟨⟨Z294,(R Z4074 u100 100),Z294,Z294⟩,⟨(R u71 Z1163 71),Z5005,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2166,(R Z5796 u107 107),Z2166,Z2166⟩,⟨(R u121 Z2957 121),Z7040,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4440 u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1448,Z5270,Z1448,Z1448⟩,⟨(R Z2347 u125 125),(R (R Z6735 u4 4) u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3333,Z7383,Z3333,Z3333⟩⟩,⟨⟨(R Z701 u94 94),(R Z4734 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1746,(R Z5513 u96 96),Z1746,Z1746⟩,⟨Z2501,(R (R (R Z6816 u4 4) u52 52) u68 68),Z2501,Z2501⟩,⟨Z3615,Z7701,Z3615,Z3615⟩⟩,⟨⟨(R u90 Z910 90),(R Z4863 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1963,(R Z5645 u96 96),Z1963,Z1963⟩,⟨Z2664,Z6920,Z2664,Z2664⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37936 ok37936)
