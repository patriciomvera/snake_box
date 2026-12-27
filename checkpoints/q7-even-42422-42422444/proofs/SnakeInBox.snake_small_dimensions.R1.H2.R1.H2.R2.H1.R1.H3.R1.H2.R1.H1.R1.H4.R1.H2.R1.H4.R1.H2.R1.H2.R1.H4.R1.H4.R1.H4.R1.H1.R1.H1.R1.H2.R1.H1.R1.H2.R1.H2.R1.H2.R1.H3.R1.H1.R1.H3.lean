import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s18195 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130522262853320712) (lf 155653) (lf 155653)) (node (lf 1532083) (lf 936853188446388286) (lf 1532083) (lf 1532083)) (lf 136354006204616) (lf 3490133)) (node (node (lf 1140957193) (lf 1130512369127571492) (lf 1140957193) (lf 1140957193)) (lf 17248428193) (lf 9445746397716005126304) (lf 116560715481146)) (node (node (lf 15944730714125) (lf 6493974564656153624584) (lf 15944730714125) (lf 15944730714125)) (lf 44535120437257) (lf 679987) (lf 9150566931048665137180)) (node (node (lf 11611185285) (lf 891797393312530452) (lf 11611185285) (lf 11611185285)) (lf 14966989007) (lf 3260685) (lf 8412634141893413404744))) (node (node (node (lf 1409359877) (lf 1130525561656688652) (lf 1409359877) (lf 1409359877)) (node (lf 101717107957927) (lf 8560226106682844512324) (lf 101717107957927) (lf 101717107957927)) (lf 1810525) (lf 3457393)) (node (node (lf 11879587985) (lf 1130512369530224682) (lf 11879587985) (lf 11879587985)) (lf 14161600707) (lf 130307766132933) (lf 136353133035596)) (node (node (lf 6375612447) (lf 8560145008904202862600) (lf 6375612447) (lf 6375612447)) (lf 119311039013061) (lf 2040055) (lf 8265060173910305767468)) (node (node (lf 7046733833) (lf 127555697704980) (lf 7046733833) (lf 7046733833)) (lf 941365585509941392) (lf 3277079) (lf 8043735291414593568844))) (node (node (node (lf 9664798852) (lf 138001058545686) (lf 9664798852) (lf 9664798852)) (lf 16711622839) (lf 15101305037) (lf 3416479)) (node (node (lf 1237015) (lf 138002669437008) (lf 1237015) (lf 1237015)) (lf 112713432342661) (lf 135255501324454) (lf 8043555121041219354652)) (node (node (lf 14966841503) (lf 747674506507747340) (lf 14966841503) (lf 14966841503)) (lf 181424519471170) (lf 761917) (lf 109963377180726)) (node (node (lf 26941055131685) (lf 7969930276531855818784) (lf 26941055131685) (lf 26941055131685)) (lf 51133264076869) (lf 3309867) (lf 8412724220483030745172))) (node (node (node (lf 112711552835717) (lf 1130494776672829472) (lf 112711552835717) (lf 112711552835717)) (lf 1564735) (lf 122610177917086) (lf 1277980)) (node (node (lf 10404369013426501148690) (lf 1130531064315183192) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 13490512067) (lf 1941613) (lf 8412616103305648078876)) (node (node (lf 2886000675) (lf 6494001588452941152268) (lf 2886000675) (lf 2886000675)) (lf 114912724082885) (lf 3219847) (lf 8265060181606887161914)) (node (node (lf 1062946280693907596) (lf 7969885243834116915238) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1540282755513466902) (lf 3162439) (lf 138001460928574)))) (node (node (node (node (lf 548883) (lf 1130485979237498892) (lf 548883) (lf 548883)) (node (lf 12282388627) (lf 999906881764573252) (lf 12282388627) (lf 12282388627)) (lf 52233044189211) (lf 3391835)) (node (node (lf 2214731785) (lf 1130496976098770982) (lf 2214731785) (lf 2214731785)) (lf 140749837828256) (lf 1876195) (lf 136351925076026)) (node (node (lf 51129505521677) (lf 8560027915313891016712) (lf 51129505521677) (lf 51129505521677)) (lf 48933703852041) (lf 2023635) (lf 125354795368476)) (node (node (lf 161631833481250) (lf 1044919782924828692) (lf 161631833481250) (lf 161631833481250)) (lf 1712209) (lf 3211535) (lf 8412670170690432434248))) (node (node (node (lf 2483134469) (lf 137999849668628) (lf 2483134469) (lf 2483134469)) (node (lf 135802102669479) (lf 8191327255104513048646) (lf 135802102669479) (lf 135802102669479)) (lf 6241869853) (lf 3252619)) (node (node (lf 1543675923) (lf 1130531061228175402) (lf 1543675923) (lf 1543675923)) (lf 46734412161093) (lf 1062977070778040516) (lf 136353669906516)) (node (node (lf 4228112407) (lf 8560172030501967134728) (lf 4228112407) (lf 4228112407)) (lf 119310502109321) (lf 1693419988130267224) (lf 116559775957036)) (node (node (lf 1342104577746755618) (lf 1044953867785797652) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 1728595) (lf 3277083) (lf 9150539935839179931724))) (node (node (node (lf 13422952585) (lf 1130514567211335702) (lf 13422952585) (lf 13422952585)) (lf 33539064422427) (lf 14832738461) (lf 3359103)) (node (node (lf 10604437650) (lf 1130512370872401982) (lf 10604437650) (lf 10604437650)) (lf 125908377247941) (lf 1908841) (lf 9150359765465805717532)) (node (node (lf 10625756950164884652048) (lf 855760899175251980) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 120410416455883) (lf 2056413) (lf 8412697182392592056374)) (node (node (lf 26941055082509) (lf 7969786163542802956324) (lf 26941055082509) (lf 26941055082509)) (lf 119311307530437) (lf 3424567) (lf 9150611997831264501844))) (node (node (node (lf 918828891648401540) (lf 1130507970812559392) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819325111) (lf 53332689952801) (lf 112161729380396)) (node (node (lf 120409073901723) (lf 8559919828922833928200) (lf 120409073901723) (lf 120409073901723)) (lf 44535120453701) (lf 7315693645) (lf 8043699236229295472668)) (node (node (lf 11476967587) (lf 8560081960708442816524) (lf 11476967587) (lf 11476967587)) (lf 112713566560397) (lf 3482023) (lf 8265096210403906191418)) (node (node (lf 11879702695) (lf 7969786166841337839658) (lf 11879702695) (lf 11879702695)) (lf 8120901717) (lf 3342663) (lf 1130485978969063432)))) (node (node (node (node (lf 1335429) (lf 1130494775330652172) (lf 1335429) (lf 1335429)) (node (lf 12349489316) (lf 999913478834339920) (lf 12349489316) (lf 12349489316)) (lf 50033349713947) (lf 3440993)) (node (node (lf 5436088337) (lf 1130512369261789222) (lf 5436088337) (lf 5436088337)) (lf 5033746499) (lf 1859747) (lf 123158724870216)) (node (node (lf 120957017759898) (lf 8560036922513145774088) (lf 120957017759898) (lf 120957017759898)) (lf 119310502125765) (lf 2056371) (lf 7822257251347178405932)) (node (node (lf 3288653861) (lf 999889283538255892) (lf 3288653861) (lf 3288653861)) (lf 12396644407632368042000) (lf 3326223) (lf 8412697192288196706376))) (node (node (node (lf 11074084997) (lf 138001997414420) (lf 11074084997) (lf 11074084997)) (node (lf 135802505322647) (lf 8560289168072744091736) (lf 135802505322647) (lf 135802505322647)) (lf 6241820749) (lf 3449251)) (node (node (lf 12013723795) (lf 1130512369932877872) (lf 12013723795) (lf 12013723795)) (lf 112713432342723) (lf 1062977070777794724) (lf 125359358771296)) (node (node (lf 10805829783) (lf 7969930263337716285448) (lf 10805829783) (lf 10805829783)) (lf 128107132035209) (lf 136904835801273) (lf 125355869110316)) (node (node (lf 102816082665643) (lf 8560172038198548529174) (lf 102816082665643) (lf 102816082665643)) (lf 679955) (lf 3244321) (lf 8412724216084984234060))) (node (node (node (lf 9887652997286160605188) (lf 1130493676758532122) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 11584834533905444192282) (lf 794719) (lf 3539327)) (node (node (lf 1269787) (lf 1130525565012131902) (lf 1269787) (lf 1269787)) (lf 8412670172896167502018) (lf 8121032777) (lf 9150404801462079504412)) (node (node (lf 10805829789) (lf 936825693675880460) (lf 10805829789) (lf 10805829789)) (lf 119860593524939) (lf 140754267504860) (lf 123157516910646)) (node (node (lf 97318390292645) (lf 828759099599880230) (lf 97318390292645) (lf 97318390292645)) (lf 118761551708356) (lf 3440955) (lf 125358956118106))) (node (node (node (lf 1302673) (lf 1130517866417356832) (lf 1302673) (lf 1302673)) (lf 860289795624386718) (lf 123710025179345) (lf 1409068)) (node (node (lf 981886983952629915) (lf 792708304429285384) (lf 981886983952629915) (lf 981886983952629915)) (lf 48933703852103) (lf 15906676909) (lf 9150503880653881835548)) (node (node (lf 12013854883) (lf 693636807732150292) (lf 12013854883) (lf 12013854883)) (lf 121509793800333) (lf 3178761) (lf 9150566947541339553850)) (node (node (lf 12819226791) (lf 1044936280431722544) (lf 12819226791) (lf 12819226791)) (lf 66526963769429) (lf 3260747) (lf 1130494775062216712)))) (node (node (node (node (lf 1597603) (lf 1130507969470382092) (lf 1597603) (lf 1597603)) (node (lf 1499191) (lf 7674737355146901635140) (lf 1499191) (lf 1499191)) (lf 122610245001371) (lf 3457381)) (node (node (lf 14026940557) (lf 1130500274902138922) (lf 14026940557) (lf 14026940557)) (lf 13624713411) (lf 107598678076773038304280612) (lf 116561923440716)) (node (node (lf 1302559) (lf 936849886690279432) (lf 1302559) (lf 1302559)) (lf 114912455614601) (lf 1126035161941164210) (lf 9150422824656682041388)) (node (node (lf 7046832167) (lf 999895880608120852) (lf 7046832167) (lf 7046832167)) (lf 114912724066449) (lf 3277077) (lf 9150593976835685220424))) (node (node (node (lf 13221798021) (lf 1130493676490096662) (lf 13221798021) (lf 13221798021)) (lf 9076626847213796245654) (lf 14832853205) (lf 3187075)) (node (node (lf 945853788618670227) (lf 1130525564072607792) (lf 945853788618670227) (lf 945853788618670227)) (lf 125907840311491) (lf 15637995687) (lf 136354743648356)) (node (node (lf 12819095707) (lf 675616911396077580) (lf 12819095707) (lf 12819095707)) (lf 8560262138234951729288) (lf 2056411) (lf 102266795671606)) (node (node (lf 102266259734699) (lf 6494001599448057430048) (lf 102266259734699) (lf 102266259734699)) (lf 14698569923) (lf 3309863) (lf 9150611993433217990732))) (node (node (node (lf 112710479126669) (lf 138001058578458) (lf 112710479126669) (lf 112710479126669)) (lf 1126002723126591642) (lf 1008928926708908190) (lf 112160655638556)) (node (node (lf 50031738707987) (lf 1130517869235929162) (lf 50031738707987) (lf 50031738707987)) (lf 8412670172895966150788) (lf 16712016101) (lf 102265050841116)) (node (node (lf 1008894837821505680) (lf 7969687071156861091852) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 42336231399437) (lf 2105569) (lf 8412616119798322495546)) (node (node (lf 130304007577765) (lf 972878685722574886) (lf 130304007577765) (lf 130304007577765)) (lf 6376071191) (lf 3350935) (lf 136354475212896))) (node (node (node (lf 1695903) (lf 1130500274499485732) (lf 1695903) (lf 1695903)) (lf 12819243169) (lf 141302345441489) (lf 1490998)) (node (node (lf 18143888236565) (lf 972852292208459784) (lf 18143888236565) (lf 18143888236565)) (lf 48933166964745) (lf 663601) (lf 116558702215196)) (node (node (lf 1351717) (lf 891795194289242132) (lf 1351717) (lf 1351717)) (lf 8707854107422429315212) (lf 3326217) (lf 9150611983537613340730)) (node (node (lf 11879702701) (lf 7969885249331675054128) (lf 11879702701) (lf 11879702701)) (lf 136903762026697) (lf 3244369) (lf 1130507969201946632))))) (node (node (node (node (node (lf 286725) (lf 1130525561388253192) (lf 286725) (lf 286725)) (node (lf 1466531) (lf 891820490707484740) (lf 1466531) (lf 1466531)) (lf 136354476007624) (lf 3359063)) (node (node (lf 2214731789) (lf 1130514568150859812) (lf 2214731789) (lf 2214731789)) (lf 140750240546992) (lf 9445746396616225063072) (lf 123157785346106)) (node (node (lf 18143888187405) (lf 8560009900915381501960) (lf 18143888187405) (lf 18143888187405)) (lf 48933166948361) (lf 1666395640378834994) (lf 8412724189696705167388)) (node (node (lf 15369347237) (lf 936833390257324052) (lf 15369347237) (lf 15369347237)) (lf 13893198023) (lf 3293453) (lf 112163608428616))) (node (node (node (lf 2483101701) (lf 137998775795732) (lf 2483101701) (lf 2483101701)) (node (lf 105015777091751) (lf 8560262135479863541828) (lf 105015777091751) (lf 105015777091751)) (lf 6510321755) (lf 3482023)) (node (node (lf 14027071633) (lf 1130514568553513002) (lf 14027071633) (lf 14027071633)) (lf 15235342531) (lf 130307766132901) (lf 123159530176596)) (node (node (lf 2080595991) (lf 7305793433487435923464) (lf 2080595991) (lf 2080595991)) (lf 128107132035269) (lf 16712130743) (lf 112161729380396)) (node (node (lf 7046832137) (lf 1044943972181000212) (lf 7046832137) (lf 7046832137)) (lf 1008921229322190992) (lf 3293463) (lf 8265096220299510841420))) (node (node (node (lf 109960827576452) (lf 1130507970141470742) (lf 109960827576452) (lf 109960827576452)) (lf 2039993) (lf 15101304989) (lf 3441021)) (node (node (lf 2080563219) (lf 138003608961118) (lf 2080563219) (lf 2080563219)) (lf 125908377215173) (lf 127558517047462) (lf 8264916049926136627228)) (node (node (lf 8191210140627843104918) (lf 765688905285664780) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 181425459003467) (lf 1711431637323710524) (lf 9150485880549023481910)) (node (node (lf 26941055131661) (lf 6494001601647080685604) (lf 26941055131661) (lf 26941055131661)) (lf 48933972254741) (lf 3326251) (lf 123159530176596))) (node (node (node (lf 112711552966797) (lf 1130496975696117792) (lf 112711552966797) (lf 112711552966797)) (lf 4228341815) (lf 1843297) (lf 136349911810076)) (node (node (lf 102814874558611) (lf 630578715964833800) (lf 102814874558611) (lf 102814874558611)) (lf 13893181639) (lf 893029) (lf 109961632350236)) (node (node (lf 3422904355) (lf 8560036924712169029644) (lf 3422904355) (lf 3422904355)) (lf 130306155323595) (lf 3227907) (lf 8412634134196832010298)) (node (node (lf 1062944631225090188) (lf 7969930279830390702118) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1777753) (lf 3211591) (lf 138003608412254)))) (node (node (node (node (lf 548899) (lf 1130488178260787212) (lf 548899) (lf 548899)) (node (lf 12550824099) (lf 936857586492899398) (lf 12550824099) (lf 12550824099)) (lf 51133398212635) (lf 3440987)) (node (node (lf 3288473609) (lf 1130500274633703462) (lf 3288473609) (lf 3288473609)) (lf 1597507) (lf 15369789635) (lf 112163608428616)) (node (node (lf 33537050976269) (lf 6494001586253917896712) (lf 33537050976269) (lf 33537050976269)) (lf 57729796874249) (lf 2023603) (lf 9150611967044938924060)) (node (node (lf 11745419427) (lf 972865486348091412) (lf 11745419427) (lf 11745419427)) (lf 5436448841) (lf 3244303) (lf 116561655005256))) (node (node (node (lf 4630618117) (lf 138000118136852) (lf 4630618117) (lf 4630618117)) (node (lf 105015642841255) (lf 8560262136579375169606) (lf 105015642841255) (lf 105015642841255)) (lf 6510321749) (lf 3375481)) (node (node (lf 1812111379) (lf 138001058758704) (lf 1812111379) (lf 1812111379)) (lf 55531042054213) (lf 1062977070778040484) (lf 123159932829786)) (node (node (lf 6375596055) (lf 7674737322161552801800) (lf 6375596055) (lf 6375596055)) (lf 128106595131529) (lf 206716307144808) (lf 8265123224305089069100)) (node (node (lf 163830185680930) (lf 1044957166320730132) (lf 163830185680930) (lf 163830185680930)) (lf 696403) (lf 3293467) (lf 8412697194487219961932))) (node (node (node (lf 109960827576452) (lf 1130517865746268182) (lf 109960827576452) (lf 109960827576452)) (lf 34638576050203) (lf 1826911) (lf 3383707)) (node (node (lf 12215050386) (lf 1130514569895690302) (lf 12215050386) (lf 12215050386)) (lf 117111747289221) (lf 8121032805) (lf 7527091322972686172188)) (node (node (lf 10625756950164884652048) (lf 882782497342128140) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 120410282221763) (lf 2105581) (lf 119858981978166)) (node (node (lf 90673421238059478307651620) (lf 8560081973902582349860) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 121510599237829) (lf 3522871) (lf 136353669906516))) (node (node (node (lf 918828892453732493) (lf 1130511269347491872) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819325103) (lf 12986944728738600517712) (lf 116559775957036)) (node (node (lf 120409073868947) (lf 675614712372822024) (lf 120409073868947) (lf 120409073868947)) (lf 48933166964805) (lf 7315693613) (lf 8265060165114212745244)) (node (node (lf 12013838499) (lf 936849886958714892) (lf 12013838499) (lf 12013838499)) (lf 130306155323589) (lf 3514795) (lf 116560715481146)) (node (node (lf 12819243183) (lf 936849888971980842) (lf 12819243183) (lf 12819243183)) (lf 6510288969) (lf 3162443) (lf 1130488177992351752)))) (node (node (node (node (lf 1597573) (lf 1130496974353940492) (lf 1597573) (lf 1597573)) (node (lf 1507506) (lf 1044949475108126800) (lf 1507506) (lf 1507506)) (lf 12765570287955625000986) (lf 3490145)) (node (node (lf 9731940489) (lf 1130514568285077542) (lf 9731940489) (lf 9731940489)) (lf 5570650179) (lf 1876069) (lf 125357748158536)) (node (node (lf 990879889489084556) (lf 828759097586614280) (lf 990879889489084556) (lf 990879889489084556)) (lf 128106595147973) (lf 1859795) (lf 8043618180232095678508)) (node (node (lf 2617548809) (lf 792724797103849492) (lf 2617548809) (lf 2617548809)) (lf 114912858317001) (lf 3178773) (lf 119860189937736))) (node (node (node (lf 13221568645) (lf 138003608223764) (lf 13221568645) (lf 13221568645)) (lf 135801968320663) (lf 6241820701) (lf 3473785)) (node (node (lf 14161207443) (lf 1130514568956166192) (lf 14161207443) (lf 14161207443)) (lf 117111478853827) (lf 15638225063) (lf 1835104)) (node (node (lf 12819112095) (lf 8560226073697495678984) (lf 12819112095) (lf 12819112095)) (lf 128107668906121) (lf 1153058410315186360) (lf 9150611975841031946284)) (node (node (lf 102815948431523) (lf 7969930271034297679894) (lf 102815948431523) (lf 102815948431523)) (lf 14698586323) (lf 3277089) (lf 123158993305676))) (node (node (node (lf 9887797112474236461060) (lf 1130494776270176282) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 105015911276699) (lf 778331) (lf 94568469331996)) (node (node (lf 50029725442067) (lf 1130514570432561222) (lf 50029725442067) (lf 50029725442067)) (lf 7822338331541218279556) (lf 991337) (lf 7527109337371195686940)) (node (node (lf 15100813471) (lf 972854491231715340) (lf 15100813471) (lf 15100813471)) (lf 119860593516738) (lf 778303) (lf 9150611981338590085174)) (node (node (lf 97318390292621) (lf 8560081975002093977638) (lf 97318390292621) (lf 97318390292621)) (lf 120960574963908) (lf 3506491) (lf 9150612001129799385178))) (node (node (node (lf 1433745) (lf 1130525562998865952) (lf 1433745) (lf 1433745)) (lf 12819308721) (lf 123710025179297) (lf 136350985551916)) (node (node (lf 981886983818403986) (lf 891787497707831304) (lf 981886983818403986) (lf 981886983818403986)) (lf 57729796874311) (lf 15906480301) (lf 8043735265026314502172)) (node (node (lf 15235080355) (lf 720658405899026452) (lf 15235080355) (lf 15235080355)) (lf 130305886822541) (lf 3211529) (lf 8412724206189379584058)) (node (node (lf 855780697969082534) (lf 8560145030894435418160) (lf 855780697969082534) (lf 855780697969082534)) (lf 66526426865737) (lf 3293515) (lf 1130496974085505032)))) (node (node (node (node (lf 106663500726404) (lf 1130511268005314572) (lf 106663500726404) (lf 106663500726404)) (node (lf 34638307581975) (lf 7969885260326791331908) (lf 34638307581975) (lf 34638307581975)) (lf 9224371956933029675210) (lf 3506533)) (node (node (lf 10805715081) (lf 138001058709546) (lf 10805715081) (lf 10805715081)) (lf 14161584323) (lf 107598678076773038304034852) (lf 123158993305676)) (node (node (lf 2214846491) (lf 972878683709308936) (lf 2214846491) (lf 2214846491)) (lf 128107668906183) (lf 991349) (lf 8412616112101741101100)) (node (node (lf 7046750217) (lf 1044931877552914452) (lf 7046750217) (lf 7046750217)) (lf 123709085556881) (lf 3162391) (lf 125357748158536))) (node (node (node (lf 4899020805) (lf 1130494776001740822) (lf 4899020805) (lf 4899020805)) (lf 9076653869361651826838) (lf 14832853197) (lf 3219847)) (node (node (lf 1243008891726479364) (lf 138001461477438) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 125908377182403) (lf 15235342503) (lf 2031736)) (node (node (lf 14966579355) (lf 693631310173995020) (lf 14966579355) (lf 14966579355)) (lf 1663051) (lf 2056379) (lf 7822320307239519846454)) (node (node (lf 102266125508770) (lf 8560036935707285307424) (lf 102266125508770) (lf 102266125508770)) (lf 14698569875) (lf 3457321) (lf 8265123246295321624660))) (node (node (node (lf 112711552868493) (lf 1130507970409906202) (lf 112711552868493) (lf 112711552868493)) (lf 4094124077) (lf 123160269373598) (lf 116558702215196)) (node (node (lf 10404224882845128286226) (lf 1130525565817438282) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8412670172896167501956) (lf 15638241481) (lf 9150422815860589019164)) (node (node (lf 1335331) (lf 7969714092754625363980) (lf 1335331) (lf 1335331)) (lf 51132727140421) (lf 3162371) (lf 109963645616186)) (node (node (lf 130304007577741) (lf 1044936279760633894) (lf 130304007577741) (lf 130304007577741)) (lf 5973270551) (lf 3547567) (lf 137998105485324))) (node (node (node (lf 1695919) (lf 138001058660388) (lf 1695919) (lf 1695919)) (lf 12416589985) (lf 123709622460577) (lf 136351656640566)) (node (node (lf 18143888236557) (lf 999873890375335944) (lf 18143888236557) (lf 18143888236557)) (lf 57729259986953) (lf 1657384043480219696) (lf 9150539909450900865052)) (node (node (lf 6778363941) (lf 936831191234035732) (lf 6778363941) (lf 6778363941)) (lf 8707854109071898083468) (lf 3178765) (lf 7822338331533634011208)) (node (node (lf 97318457409680) (lf 7969930285327948841008) (lf 97318457409680) (lf 97318457409680)) (lf 1117015867454554312) (lf 3342673) (lf 1130512367248523272))))) (node (node (node (node (node (lf 548869) (lf 1130531058946473992) (lf 548869) (lf 548869)) (node (lf 1466515) (lf 936856486981271620) (lf 1466515) (lf 1466515)) (lf 1117015867454554312) (lf 3490135)) (node (node (lf 3288473613) (lf 1130517866685792292) (lf 3288473613) (lf 3288473613)) (lf 140750240546976) (lf 6778806339) (lf 125356808634426)) (node (node (lf 33537319477269) (lf 6125057697579801018376) (lf 33537319477269) (lf 33537319477269)) (lf 57729259970569) (lf 2056439) (lf 123155772080156)) (node (node (lf 15369281669) (lf 972862187813158932) (lf 15369281669) (lf 15369281669)) (lf 14966972619) (lf 3326221) (lf 8043735289215570313288))) (node (node (node (lf 4630585349) (lf 137999044263956) (lf 4630585349) (lf 4630585349)) (node (lf 105015777091735) (lf 7969930297422576746566) (lf 105015777091735) (lf 105015777091735)) (lf 6241869909) (lf 3359091)) (node (node (lf 14027202705) (lf 1130517867088445482) (lf 14027202705) (lf 14027202705)) (lf 8338874188302428700867) (lf 128108474179749) (lf 125358553464916)) (node (node (lf 4228112411) (lf 7674728314962298044424) (lf 4228112411) (lf 4228112411)) (lf 114912455598217) (lf 2023607) (lf 9150503889449974857772)) (node (node (lf 1333122667527831560) (lf 972891874627551252) (lf 1333122667527831560) (lf 1333122667527831560)) (lf 1008921229322158224) (lf 3162395) (lf 8412670172889455689804))) (node (node (node (lf 109960827576452) (lf 1130511268676403222) (lf 109960827576452) (lf 109960827576452)) (lf 1531963) (lf 14832804045) (lf 3506557)) (node (node (lf 1252030385236402194) (lf 138004280049768) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 117111478853765) (lf 135255501095078) (lf 8412490002516081475612)) (node (node (lf 1318945) (lf 792710503452540940) (lf 1318945) (lf 1318945)) (lf 181425458995266) (lf 2105595) (lf 112162400469046)) (node (node (lf 59926672416811) (lf 8560036937906308562980) (lf 59926672416811) (lf 59926672416811)) (lf 102762974726248130400632900) (lf 3391789) (lf 9150593983432754987092))) (node (node (node (lf 774704907479523460) (lf 1130500274231050272) (lf 774704907479523460) (lf 774704907479523460)) (lf 4228309023) (lf 53332690051153) (lf 102266124582956)) (node (node (lf 120407060603027) (lf 6124949611188743929864) (lf 120407060603027) (lf 120407060603027)) (lf 113263121064130) (lf 893005) (lf 9150485866255372320796)) (node (node (lf 6644129827) (lf 7969759128750899150860) (lf 6644129827) (lf 6644129827)) (lf 114912724082829) (lf 3293443) (lf 112162668904506)) (node (node (lf 1062946280693858444) (lf 8191327237512327004198) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6510288981) (lf 3227975) (lf 1130480481410842632)))) (node (node (node (node (lf 1161964990027153412) (lf 1130491476795719692) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12550824083) (lf 936859785516154954) (lf 12550824083) (lf 12550824083)) (lf 52232909905947) (lf 3490139)) (node (node (lf 5435957257) (lf 138001058676774) (lf 5435957257) (lf 5435957257)) (lf 4765294659) (lf 15369789603) (lf 116561655005256)) (node (node (lf 88521223397517) (lf 828753600028393480) (lf 88521223397517) (lf 88521223397517)) (lf 57730333745161) (lf 2056419) (lf 7527091331768779194412)) (node (node (lf 12282290339) (lf 1044923081459761172) (lf 12282290339) (lf 12282290339)) (lf 6510223437) (lf 3260687) (lf 9150539933640156676168))) (node (node (node (lf 4630683653) (lf 138000520839188) (lf 4630683653) (lf 4630683653)) (node (lf 105015642841239) (lf 8560262138778398425162) (lf 105015642841239) (lf 105015642841239)) (lf 6510321741) (lf 3408249)) (node (node (lf 1812127763) (lf 1130507971886301232) (lf 1812127763) (lf 1812127763)) (lf 55531042086981) (lf 1044961022799544484) (lf 1785946)) (node (node (lf 6375858207) (lf 7969885227341442498568) (lf 6375858207) (lf 6375858207)) (lf 128107668971721) (lf 206716307144792) (lf 119858310889516)) (node (node (lf 163831125213227) (lf 882806692101259286) (lf 163831125213227) (lf 163831125213227)) (lf 6107603027) (lf 3178785) (lf 119860458373196))) (node (node (node (lf 1155085) (lf 1130525562327777302) (lf 1155085) (lf 1155085)) (lf 32439015923739) (lf 6510338139) (lf 3408255)) (node (node (lf 12215107735) (lf 1130517868430622782) (lf 12215107735) (lf 12215107735)) (lf 125907840311429) (lf 860261) (lf 8412535038512355262492)) (node (node (lf 1297089471455674384) (lf 891789696731086860) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 981897982156300482) (lf 2105565) (lf 9150566945342316298294)) (node (node (lf 90673421184014633310388236) (lf 7969930278730879074340) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 990910679573217476) (lf 3359035) (lf 8412724223781565628506))) (node (node (node (lf 918828892453707908) (lf 1130512368859136032) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819325087) (lf 12986944728738600517664) (lf 123156845821996)) (node (node (lf 837756402579759250) (lf 693629111150739464) (lf 837756402579759250) (lf 837756402579759250)) (lf 57729259987013) (lf 7315497005) (lf 8412634117704157593628)) (node (node (lf 15235063971) (lf 1044936278015803404) (lf 15235063971) (lf 15235063971)) (lf 114912724033677) (lf 3547567) (lf 8412697184591615311930)) (node (node (lf 11745452199) (lf 936849889374634032) (lf 11745452199) (lf 11745452199)) (lf 8120967257) (lf 3195211) (lf 1130491476527284232)))) (node (node (node (node (lf 1335443) (lf 1130500272888872972) (lf 1335443) (lf 1335443)) (node (lf 1458340) (lf 999917876880851032) (lf 1458340) (lf 1458340)) (lf 12765561280206010400794) (lf 3514795)) (node (node (lf 10805715085) (lf 1130517866820010022) (lf 10805715085) (lf 10805715085)) (lf 6644392003) (lf 59930162520133) (lf 1638472)) (node (node (lf 120956816408716) (lf 8560081958509419560968) (lf 120956816408716) (lf 120956816408716)) (lf 119311039013063) (lf 1859763) (lf 8412553061706957799468)) (node (node (lf 7046750245) (lf 1044926379994693652) (lf 7046750245) (lf 7046750245)) (lf 123709085573325) (lf 3195157) (lf 9150566955237920948296))) (node (node (node (lf 11074117765) (lf 1130488178931875862) (lf 11074117765) (lf 11074117765)) (lf 7010591510958326464662) (lf 6241755165) (lf 3506553)) (node (node (lf 12013756563) (lf 1130517867491098672) (lf 12013756563) (lf 12013756563)) (lf 125907571876035) (lf 16577798343) (lf 136354475212896)) (node (node (lf 14966595743) (lf 8191327221019652587528) (lf 14966595743) (lf 14966595743)) (lf 8560262142083443769540) (lf 1153058410315055288) (lf 8043618185729653817398)) (node (node (lf 837765199746654370) (lf 7969714100451206758426) (lf 837765199746654370) (lf 837765199746654370)) (lf 14295916739) (lf 3211559) (lf 9150593979034708475980))) (node (node (node (lf 9887797121270329483268) (lf 1130496975293464602) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1126004372998078634) (lf 6376087583) (lf 102265050841116)) (node (node (lf 50031738724379) (lf 1130517868967493702) (lf 50031738724379) (lf 50031738724379)) (lf 8412634141899923931268) (lf 860233) (lf 7822257242551085383708)) (node (node (lf 10805813393) (lf 999876089398591500) (lf 10805813393) (lf 10805813393)) (lf 1679437) (lf 25636356158) (lf 7822320309438543102010)) (node (node (lf 95119232770189) (lf 882806693175001126) (lf 95119232770189) (lf 95119232770189)) (lf 120960776315076) (lf 3522875) (lf 136354072559706))) (node (node (node (lf 1695889) (lf 1130494776941264932) (lf 1695889) (lf 1695889)) (lf 12819308705) (lf 123710025113761) (lf 109963377180726)) (node (node (lf 981886983952621714) (lf 909801896485748744) (lf 981886983952621714) (lf 981886983952621714)) (lf 44535120453641) (lf 130307430383788) (lf 8265096193911231774748)) (node (node (lf 12013887651) (lf 738672804676943892) (lf 12013887651) (lf 12013887651)) (lf 8707854109071898132676) (lf 3227913) (lf 123157785346106)) (node (node (lf 1450033) (lf 7305793455477668479024) (lf 1450033) (lf 1450033)) (lf 123709622493385) (lf 3342667) (lf 1130500272620437512)))) (node (node (node (node (lf 1089541) (lf 1130512367516958732) (lf 1089541) (lf 1089541)) (node (lf 1396149973036711974) (lf 8560181070686570725444) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 9224371956933029675162) (lf 3285391)) (node (node (lf 11879456905) (lf 1130507971483648042) (lf 11879456905) (lf 11879456905)) (lf 15235326147) (lf 128108474425541) (lf 125358016593996)) (node (node (lf 2214846487) (lf 1044936277747367944) (lf 2214846487) (lf 2214846487)) (lf 119310502125705) (lf 958565) (lf 109962706092076)) (node (node (lf 3288637449) (lf 108863999754260) (lf 3288637449) (lf 3288637449)) (lf 123709085524113) (lf 3211543) (lf 9150611991234194735176))) (node (node (node (lf 4899086345) (lf 1130496975025029142) (lf 4899086345) (lf 4899086345)) (lf 9076653868811560468630) (lf 14832853149) (lf 3375485)) (node (node (lf 1243039678052057092) (lf 138001998348358) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 117111747322053) (lf 16577519783) (lf 7527046286976412385308)) (node (node (lf 12819095703) (lf 720652908340871180) (lf 12819095703) (lf 12819095703)) (lf 50032947060803) (lf 893021) (lf 8043681236124437119030)) (node (node (lf 102266259726498) (lf 8560081971703559094304) (lf 102266259726498) (lf 102266259726498)) (lf 981901281160872082) (lf 3195179) (lf 8412697198885266473044))) (node (node (node (lf 95118293049477) (lf 1130525562596212762) (lf 95118293049477) (lf 95118293049477)) (lf 4094124061) (lf 1008928926708908190) (lf 123155772080156)) (node (node (lf 10404368998033204142098) (lf 1130525566220091472) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1630279) (lf 16712016073) (lf 7822320292945868685340)) (node (node (lf 2617548835) (lf 8560009903114404757516) (lf 2617548835) (lf 2617548835)) (lf 44535388872717) (lf 3187075) (lf 9150485882748046737466)) (node (node (lf 130303739076749) (lf 8560145025396877279270) (lf 130303739076749) (lf 130303739076749)) (lf 6375923735) (lf 3227973) (lf 137998776573974))) (node (node (node (lf 113261375897744) (lf 1130507971080994852) (lf 113261375897744) (lf 113261375897744)) (lf 17248493745) (lf 9445746397716005191888) (lf 109963645616186)) (node (node (lf 33537319477275) (lf 1044909887320129544) (lf 33537319477275) (lf 33537319477275)) (lf 48933703852101) (lf 958547) (lf 8412697168098940895260)) (node (node (lf 11611185315) (lf 999881586956746772) (lf 11611185315) (lf 11611185315)) (lf 14027448523) (lf 3195149) (lf 8043699260418551283784)) (node (node (lf 3959873587) (lf 8191327243009885143088) (lf 3959873587) (lf 3959873587)) (lf 123159866671304) (lf 3391829) (lf 1130514566271811592))))) (node (node (node (node (node (lf 286739) (lf 137998104690700) (lf 286739) (lf 286739)) (node (lf 12550856883) (lf 972885284000301124) (lf 12550856883) (lf 12550856883)) (lf 1794139) (lf 3359067)) (node (node (lf 5435957261) (lf 1130525563267301412) (lf 5435957261) (lf 5435957261)) (lf 140750240481440) (lf 6778806307) (lf 1523770)) (node (node (lf 33537319477261) (lf 6493992579054663139336) (lf 33537319477261) (lf 33537319477261)) (lf 57730333810761) (lf 2023651) (lf 9150593952646429409308)) (node (node (lf 1026915284114751620) (lf 999883785980035092) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14966972615) (lf 3162383) (lf 8265096218100487585864))) (node (node (node (lf 1409392645) (lf 137999446966292) (lf 1409392645) (lf 1409392645)) (node (lf 101717107859607) (lf 8560226107782356140102) (lf 101717107859607) (lf 101717107859607)) (lf 6241869901) (lf 3391859)) (node (node (lf 1204243) (lf 1130525563669954602) (lf 1204243) (lf 1204243)) (lf 1613893) (lf 130307497435301) (lf 1736788)) (node (node (lf 6375596059) (lf 7969876220142187741192) (lf 6375596059) (lf 6375596059)) (lf 128107668906181) (lf 2039929) (lf 8043735273822407524396)) (node (node (lf 1400875) (lf 1044949469739221012) (lf 1400875) (lf 1400875)) (lf 1008921229187940496) (lf 3195163) (lf 116561923440716))) (node (node (node (lf 13422895236) (lf 1130512368188047382) (lf 13422895236) (lf 13422895236)) (lf 34638710399003) (lf 14832803997) (lf 3539325)) (node (node (lf 100066162565266) (lf 1130511271360757822) (lf 100066162565266) (lf 100066162565266)) (lf 125907571875973) (lf 135255098441894) (lf 94568469331996)) (node (node (lf 1297054836638056464) (lf 101164465160204) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 113813212455107) (lf 2056429) (lf 116560447045686)) (node (node (lf 24741897609229) (lf 7969759141945038684196) (lf 24741897609229) (lf 24741897609229)) (lf 102762974726248130400632852) (lf 3359031) (lf 125358553464916))) (node (node (node (lf 918820095555379332) (lf 138001058627616) (lf 918820095555379332) (lf 918820095555379332)) (lf 1432179320012849182) (lf 53332690018337) (lf 109962706092076)) (node (node (lf 120409073885339) (lf 6493884492663606050824) (lf 120409073885339) (lf 120409073885339)) (lf 1646665) (lf 892973) (lf 7822338307344378200092)) (node (node (lf 11208532131) (lf 7969786150348663422988) (lf 11208532131) (lf 11208532131)) (lf 130305886871749) (lf 3318163) (lf 8043735281518988918842)) (node (node (lf 11879702699) (lf 8560262118987189125158) (lf 11879702699) (lf 11879702699)) (lf 5973385289) (lf 3293511) (lf 137997836255240)))) (node (node (node (node (lf 1204357) (lf 1130493675819008012) (lf 1204357) (lf 1204357)) (node (lf 12416606373) (lf 972891881070067792) (lf 12416606373) (lf 12416606373)) (lf 52232909840411) (lf 3318163)) (node (node (lf 3288604689) (lf 1130507971215212582) (lf 3288604689) (lf 3288604689)) (lf 5033730115) (lf 1859779) (lf 119860189937736)) (node (node (lf 87971467575436) (lf 7969741112153366380552) (lf 87971467575436) (lf 87971467575436)) (lf 114912455614661) (lf 2056403) (lf 7527109346167288709164)) (node (node (lf 100067236438178) (lf 891802890870751252) (lf 100067236438178) (lf 100067236438178)) (lf 6510223433) (lf 3293455) (lf 8265123239698251857992))) (node (node (node (lf 9463472261) (lf 138001460477972) (lf 9463472261) (lf 9463472261)) (node (lf 105015642742935) (lf 8560262142076933308496) (lf 105015642742935) (lf 105015642742935)) (lf 6510321693) (lf 3424633)) (node (node (lf 10403111059) (lf 1130511270421233712) (lf 10403111059) (lf 10403111059)) (lf 97926090784102505085681668) (lf 1062975421309026468) (lf 136354072559706)) (node (node (lf 10805829787) (lf 8560181037701221892104) (lf 10805829787) (lf 10805829787)) (lf 119311039013001) (lf 136905775456473) (lf 123156845821996)) (node (node (lf 163831125205026) (lf 936849887629803542) (lf 163831125205026) (lf 163831125205026)) (lf 745555) (lf 3211553) (lf 9150566957436944203852))) (node (node (node (lf 42334217805837) (lf 1130491477735243802) (lf 42334217805837) (lf 42334217805837)) (lf 11584834534455804051482) (lf 6510338139) (lf 3441023)) (node (node (lf 100066162565266) (lf 1130522266477199422) (lf 100066162565266) (lf 100066162565266)) (lf 125908377182341) (lf 8121032805) (lf 100066027552796)) (node (node (lf 1297089471455658000) (lf 909804095509004300) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 113263389532354) (lf 1941725) (lf 8412724203990356328502)) (node (node (lf 90673421238059478307602444) (lf 8560262117887677497380) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 120960776315090) (lf 3391803) (lf 123159932829786))) (node (node (node (lf 18119639056) (lf 1130514567882424352) (lf 18119639056) (lf 18119639056)) (lf 12819292335) (lf 12986944727638820388896) (lf 125355869110316)) (node (node (lf 981871590655615122) (lf 747672307484491784) (lf 981871590655615122) (lf 981871590655615122)) (lf 40136939708425) (lf 15906676941) (lf 112160655638556)) (node (node (lf 11476983971) (lf 8560262104693537964044) (lf 11476983971) (lf 11476983971)) (lf 130306155323533) (lf 3383707) (lf 119859250413626)) (node (node (lf 12819226795) (lf 972878686393663536) (lf 12819226795) (lf 12819226795)) (lf 8120901705) (lf 3244363) (lf 1130493675550572552)))) (node (node (node (node (lf 1597587) (lf 138001058463756) (lf 1597587) (lf 1597587)) (node (lf 1507492) (lf 1044953873154637912) (lf 1507492) (lf 1507492)) (lf 122610245066907) (lf 3391845)) (node (node (lf 11879456909) (lf 1130525563401519142) (lf 11879456909) (lf 11879456909)) (lf 13356277955) (lf 107598678076773038304280644) (lf 136352864600136)) (node (node (lf 120957017759884) (lf 882806691161735176) (lf 120957017759884) (lf 120957017759884)) (lf 128107132035271) (lf 1728691) (lf 102266124582956)) (node (node (lf 3288653833) (lf 891809487940616212) (lf 3288653833) (lf 3288653833)) (lf 123709085556937) (lf 3227925) (lf 123158724870216))) (node (node (node (lf 13221601413) (lf 1130491477466808342) (lf 13221601413) (lf 13221601413)) (lf 9076653869361651925142) (lf 15101305051) (lf 3539321)) (node (node (lf 14161240211) (lf 1130522265537675312) (lf 14161240211) (lf 14161240211)) (lf 117111747289283) (lf 16577798311) (lf 1867876)) (node (node (lf 10671579287) (lf 8560262102494514708488) (lf 10671579287) (lf 10671579287)) (lf 8560226109437932765320) (lf 1153058409375531192) (lf 8412553067204515938358)) (node (node (lf 95669055742114) (lf 936849887898239002) (lf 95669055742114) (lf 95669055742114)) (lf 14295916691) (lf 3227943) (lf 125358016593996))) (node (node (node (lf 95118293082253) (lf 1130500273828397082) (lf 95118293082253) (lf 95118293082253)) (lf 1126004372998078618) (lf 123160269373646) (lf 109961632350236)) (node (node (lf 50031738740763) (lf 1130525565549002822) (lf 50031738740763) (lf 50031738740763)) (lf 8412670170696942895236) (lf 8121032777) (lf 8412553052910864777244)) (node (node (lf 15100813469) (lf 1044912086343385100) (lf 15100813469) (lf 15100813469)) (lf 44535388921869) (lf 2105593) (lf 8043681238323460374586)) (node (node (lf 97318390243469) (lf 936849888703545382) (lf 97318390243469) (lf 97318390243469)) (lf 6376071239) (lf 3277119) (lf 125359358771296))) (node (node (node (lf 1433759) (lf 1130496975964553252) (lf 1433759) (lf 1433759)) (lf 17248542905) (lf 123709890961617) (lf 112162400469046)) (node (node (lf 1286173) (lf 936823494652624904) (lf 1286173) (lf 1286173)) (lf 57730333745223) (lf 860241) (lf 8412670146501176623132)) (node (node (lf 15235113123) (lf 792716001010696212) (lf 15235113123) (lf 15235113123)) (lf 8707854109071898132620) (lf 3260681) (lf 125356808634426)) (node (node (lf 401453) (lf 7969876242132420296752) (lf 401453) (lf 401453)) (lf 136904298930389) (lf 3178833) (lf 138001058430984)))) (node (node (node (node (lf 872488965) (lf 1130517865075179532) (lf 872488965) (lf 872488965)) (node (lf 1396149973036711958) (lf 7969930296323065118788) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 9224362949183415074970) (lf 3408241)) (node (node (lf 14026940553) (lf 1130511270018580522) (lf 14026940553) (lf 14026940553)) (lf 13624729795) (lf 128108474425509) (lf 1671244)) (node (node (lf 4228128799) (lf 7969849198544423469064) (lf 4228128799) (lf 4228128799)) (lf 128106595147913) (lf 958549) (lf 8043699245025388494892)) (node (node (lf 7046832165) (lf 114361557975060) (lf 7046832165) (lf 7046832165)) (lf 1008921229322191048) (lf 3227927) (lf 136352864600136))) (node (node (node (lf 1188989885118226436) (lf 1130500273559961622) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 1515703) (lf 15101305045) (lf 3391869)) (node (node (lf 1243039678521843716) (lf 138002266783818) (lf 1243039678521843716) (lf 1243039678521843716)) (lf 125907840344261) (lf 135255501324486) (lf 7822194192156302082076)) (node (node (lf 14966579351) (lf 738667307118788620) (lf 14966579351) (lf 14966579351)) (lf 1486237360156401730) (lf 892989) (lf 8412616117599299239990)) (node (node (lf 1417261) (lf 936849888300892192) (lf 1417261) (lf 1417261)) (lf 1744981) (lf 3244331) (lf 119860995244116))) (node (node (node (lf 112710479093893) (lf 1130493677161185312) (lf 112710479093893) (lf 112710479093893)) (lf 4094009373) (lf 123160269275294) (lf 125354795368476)) (node (node (lf 10404369013426501156891) (lf 1044953868658344024) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 179225227747394) (lf 136355080077512) (lf 8043681221830785957916)) (node (node (lf 2885984291) (lf 7969732107153134878732) (lf 2885984291) (lf 2885984291)) (lf 51132458639373) (lf 3195139) (lf 8043699252721969889338)) (node (node (lf 1062946280693907620) (lf 7969876236634862157862) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1540282755513466950) (lf 3342661) (lf 137999716098084))) (node (node (node (lf 1187857) (lf 1130511269615927332) (lf 1187857) (lf 1187857)) (lf 17248493729) (lf 9445746397716005191840) (lf 112162668904506)) (node (node (lf 51129505521691) (lf 6125039683181291503624) (lf 51129505521691) (lf 51129505521691)) (lf 57729796874309) (lf 811091) (lf 119857237147676)) (node (node (lf 15369281699) (lf 1044917583901540372) (lf 15369281699) (lf 15369281699)) (lf 14027448519) (lf 3244301) (lf 8265060189303468556360)) (node (node (lf 1499315) (lf 8560262124484747264048) (lf 1499315) (lf 1499315)) (lf 136354476007636) (lf 3473749) (lf 1130517864806744072))))))
set_option maxRecDepth 524288 in
private def p18195 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa1a43ac4510aa9165629d8594904f04e41384595837606e400a8077150515be09b8a9288ab07f4131824e83df07d4130852b03de18ac22a856e8ae7165431d857288b7116c3f54825833a21d2405c827104a201c07c880a904b040c07d8824904f209c427810110192a6609e8a9895231634037487f83ea07ba2b0c1ab0abb01bc55b85bc83df117457a808f03de158403785870aba15ec585801d005e00c40198abf15222bbc0c8880f10fe0d6402a4aef96022bbc4094b0b83de010411f8a8a8ac307bc58584f90ac12c2e4558b098a1a14142634a6b806229aa2b0c53914d2236404f8319009107be22e8af5032e023c0f787f300de16242b085bd03ee05840d54b03837e06aa0f7c53b03de06e455f81d516052bfe29c88a314d2228257ac45d15fe09d457a4af18a720d445788355003e014a583c161031116de31485b6960b022c04287e4960706440cb87ee960307240e1887695ff09d457f8041013e13e44384aff8062064442f4afd8b622be6314857495eb065c3f6445d915614ec57a8af9027a089413a827100f6031c549885310c2046c2a48539002e0d4c4148111112603e437f806f081e161c44b855d08ba16b4231814a95f322ac57a853910762be408e812b10c2225c23a8afa95eb01fc57a4af9915601bc2c3855d0b5a2be413a886095f713e444a4af98a720534231845708a2225a57bc09300812bd604580850fe22a6c4084af38c961732578c53914d20d4440e836511a92bbe0e0880e949314ec2888505026609d411c82708afb18ec2be46258a06150c52486248c9315542a18a490c912bb646a8ae511b92bae01a806495d318ec2de4ae782ae0a22572c38715a92b8e08d80fb00de014c570c5870c7215ea56fc04315bb15240178114953b0df454e4adb8b1601ba56cc06f05be162c2f3c6290bc916e62dc860f0bcd2a7629c8a9c95af15141444ad58a721182569c1ef03792b4608d811d10ae2a4c41f4acf8522103c1a24aad94d2235a455c8ab155a2b3252cc03114b12b362888212956b0df403e4aad957e2a440f885490a7614e41118275151609c40c780790232050409c80110032056c0b3811306a62ab44328857102a21e444c88b9116603ec20781c70d812ab65568ab515a607040e1880e956b2b544414aad8a92044c29c881310ee215443188a3114e072407d840f0d8122ae0f88aad02ce2ad42a288ab02660a22462c8c500dd2996314859e918b163453280c4915707c45658aad006a14ec138807d045e22ac2868505159a12fc1bf82e3008a2b240d188c4959b12e442088bd09f20f74460838111852b2627c87fe8b3718e42cd4aad955a07c42888acd031d2b1e0f88ab58446063a556c54703e22b1c0ef85390022005400c8aa315a201c403c8119028204cc034806506a60d5407b8aad027a2b22556c0151546056c008854703e22b1c0ef8acf156a2b5442b88b9116602b42078343155a03722d4c61d0b512b560ce81c115a601043fe4ad38a721cb40d585bd0ac21624037808f109e103c4394ab590f2214442f8887156a220a568c1f10a7609c41118acb008221ec455819d0fed2b3e2a381f1158e077c29d8acf04e2088c1178840959f005455180190a7201e40a0813d06a620fc41c8835109221340e0840f0e592b26564883c959b088c1084acb8a8a02541444ac990c6226442a88a711462ad604780ad081e2ad2563c53b02de06f2562c12301892b0e0868aa6958318ec2d34abf8a8e14ec0f081e503de2aea55ec1e5157705a40de4ab9870a11822f0c6390bc12ade31d8588956b0374559c5a715631584557c58900dd2ab62d4861d0be12aae0a38aa980de2a3654685ac954f14ec29c80f0954b02b403785870b1215742b085ad0b4e052422680dc954704e45414aa1828e02ec2d78a9f8c761652548c53b15212a761b283508acf159c2dc4a9b805e010254cc225018d2a5e0f5809703f52a562dc806f0ace163a549c53b0a722a3a548c1ef03712a3e05780f4951b18e42c34a8b8a762a26038807304e12a1e0f8862182ce063a2b4c5690c412a160198324950714ec29c80f495030e1c2304a3b947614aa53fc2bd0b9711141e6456d8ada172a53ec17102e614622b5c56b0c6929ee315856f8ade19242aa452383fe084a120c5230aae090429a45c78c96171a306c43b0aa1174e30686150ba5181e325860694f3055c24146038c96180a53bc1ef036918460f681b6874f18bc3188610873f0e7c03a83a694eb147c1f383ab078929ce007801705a529c612b825902d229be0f781b694db02740204a6b8666011a534c383053e0d4a17bc2f712620bcc49642f7860e24cc17b892a84b314ec12c4a6780ea01e40ac4307860e0bc44974a658c3a1682531c38305c92986051832f008514de2ab853694bf026c0204a5d81360ca40214a5b88820dea52cc3310089295e279855094ab0e041d24a53813a0112528c32b0089293e1c083a500e2117222dc7fd081e200a1a6c2990699115e22d807908ad11d609a847507021172192c09f064a010a1a6c36106fa0d32526c18502fe006a525c4490aa12926325863c948f146c2958499148b18b430bc6410c2d290e2878a4189e628fe2208550947b108c2094a3b8c5628e63258648946f02dc0774a358a26142425f452d8a3614b2519c3b5076e006a294c51b0a51) (ReplayFast.packedGroup 6 0x206e07f88ab0a8a205e0a282868fbb234409f88428e6b161c0374149953a232a07fc7dd029204f440b8b2101fe225c468885d1036229c125873490732ab446d47359036229c0b08734906b18ec2de81ae903701dc29d81bd08bb05a40c9888681ff052409e881b01fe117403b819703262aea07fc81b164203fc429819710ad206e5518149026204f440d855310d1206e3ee811900de03fc2c386390af6052409e855300ee14ec44e81b903a606fc59888188bef154c44e40ff8fba0464037858b0c5217942c4863b0bda16f42d385870c7215ec0a48131027a01e429c80ff14d20d441a98355051617dc14c8389153a20d440d881d01f62bc240dc2df00760bbc571881a906b21b4593886a8bef01e429c8149027a04c408c806f0b1218ec2d385bd0bda03fc1a9828b14d2162c31485e50bee21c4436882385ea0b7a2fbc149026214e403c813d023201bc2c4863b0b4e16f42f680ff06a20d5453485870c7217dc2a988cd119211a417a839081ff046429c853b0aea154c4478a930fc2232c207876f03560d0c1a28249049a03fa2bac5390a7615d443447dd829204c409e8817164201dc29c853b0112022c040808d109e21a44398865101a21c40e98a9d10c615d6437824b081e1dba0a4c14900ee14ec41d8575107a06f40b48193107115d60a4883b102e21342ba8b21106a1f7408c80770a7214ec4118849081e1dbc2a98249049a210c5248837011201bc2c4863b0b4e16f42f681ab06860d1407fc4ed00120a4c14a862501fe0372411c575164220d403c853914d20d4c423828b0532211401282ef05be178c31d855f001a02ac4114817829204fc41d8197107e2c8441a81411086064c41c8b1b107a092c2ba8135106e022439ac1190abb15740d7457580ee14ec0ad8161037a20f20a4c5110a0a03040a48575102e098411e8b21032e1cd4427885904f6215a39ac193032e086c08c873510ca2c8c42f888d849621ee1338b2d0bad1cd60c98197043604d439a8829918609ec45c473580ee1cd41258abb04f6226c58d887a8e6b14e429d84530e69205e2ba8149102e21a40cb88bb04f622b240bc077018205242ba8a49032e219c13988648c4f04d40a088688a07190431385028b43217409a884e8aeb05244308135112e01dc0608a4908bb154c4474149829215d422e8273111911760a48575028a222c22e8ad68aeb022408c8aa9023202240a685750282065c22888b88aeb050413988c30aea064c43d4575964221640448119102e2a920a4c1491546046404485a1162d05260a280c11642050c0a48853111e15d407c88288aeb15d44088b2110a6022408c80770a76156c1258889037a074c0b48825111515d659088530112046403b853b01f6051c2ad85b3049618744448581037206fc00f80508ab702b459a80da8293022408c814901ee2aaa0a4c21b1526030459b81490ab6007c011881910fa2bac0cb8b1e8ab72c8442d80ad028a03040a1808900f2152429c8545007e15c431c855b001a0a2c1a984571196120c1478291118e2324188c31105c9052659b8b21028a03040a185390aea115c23181488aeb01c400e801f004a206459d88c682932c8442d8089023200fc2ba86290b622cf40a44a9380ee14ec0ad816115252cde0a280c11642050c29c82e71672233459b88c70606233c2388456966f2c840a280c1166e050a59ec0f9105d2cee1b68066966f01e429c845708e2233c1ed8b3711912ce6173807905ea0c0446488c7166f0a5c1724b358a72169c31d85af1667052423184569663007c07d8050965f029c46245a18b422cb630e8a90965714e44658a6907ba2322594c0770c412c9e17782de964b154c453485f90c62c6c42f4b2380e201dc044808110be20340eb81fa964303445514a8d80de2a340a64b1f915a086c41f48278a76183e0f588268b83183c2e04abb8a7621e455d8898963705a458d45dd8c5217722f4c5d90bd1074e29d81d303712b86570806e963b008404480f90ae700fc2b980ba902f03dc07d8aeb102d2c6e29d81d103752b1e0b38ac696330224040886510be2bac4064b17815a031258ac24b03512c4e21183af16231134209452b8a3614aa587c5470a762c360f281e303ce06f2585c53b157d173e32085ce9603022408e8147018a29942d845838b82183c2c14aeb812e075c5754ad182f20852551caa303dd2afe0b781ed03792a8e288823f042515962e0800d0c1e1592545c1e9031d28ee295864b8a8618b4320863e8b77188c2dd41ef83de192c31846518a22010401882148c97098c33c46318a761a1a2b5c56b0c0117360f48620874f0e9c23645c9832221f20f7c53b0d0e19e45668b010a72151429d824303de1f8442d86bb0d5a172414388ad025e03d4078800f02ae297c35987f9089e068c51d85548b932afc0fe827b0b92093c2e685d50c96176c31586510a5a17461ec85548b93152412d825d0ce219840eb811683df090c58085390a1a141429d8275151609cc2e48139154603c4138800f0d761ab407b81f10082146c26084c903de219456887f501122aaa2e4c1fd0a92044442b866104ba202c127803515ee17443f58631032e172410e4b018a220852304c6410c112bd622986ac8c5f18c4317458f8b1e01ba55fc85b0ade210a55bc279157d17f632085fc952706f444e4a8382ae)) (q (ReplayFast.packedGroup 6 0x13e446e8a9d06fa117441042958a7229a446b806f0b1618a42f28b090b1218ec2de800903d20a5446e855b1045037622988a71616225c2ba81e701b90cf6229833d0112022c414887283a7079c0e9433d88a6236c19e88d10c4e092644b82491155189e22985d7849215d219ec453024a01bc2c4863b0b4e16f42f6833d1616229c12587e310890cf6229812500de162431d85bd112e0cf4453824b02c206ba19ec453112e0494037833d0aeb065c45c433d8b1218ec2af85870c7215ec229853b03ce074c0dc81bd104206fc0ad801f05270a4c028833d01a7034c006445d838611722b2c8cd04e6230222ec5d705250d0e464827311790a561be80a500f90a4e00f805484cf0a4441140dd8a762c2c06e424d832e22d20a4c1971161050e4598197112503fe00582de81bb06f422e889680d7025c5654009954614e429d80dd026604d40a480ff0012213c4684009829214e429d876f01fe037409981310496210c00483d9119d002606e813300f20024046806b01fe092c4668143119103fe07f80dd026a04cc585882a829301ac06e813501fe2c2c13381331036092c318414380e20c5423d83a480d7037409a8133026203fc58585390a7601ac415884f10aa2342035c0dd026a04cc004808d0102022c0a48143109a103c03588b88287154c06fc821153a2372035c0ff16160024040808d01ba04d406f81330292092c0988143015a0a44207882100d6221c0a88aea829323444668819081e05220a1c83310122a7442540df914e204c452840f153a228a06ec0090116022443280dd04e6219a06ec00901120204406808d10e22a7443780ff1616218c29c853b10d20374125828f0ede21ac19e836d0ec903760048089010220340468871153a03fc585886301162c842a488690aea092c439813f106e02b40358111163101ae011815f0aca06ba004caa3028603fc585811900d600240988133026a01bc2c4863b0b4e16f42f6824d01ba037c3ee424d8a72189c534882b107602b4070825d049609343f088cb068a0d0c0058293052a10d442c81aa8c4f211c45088c9015a092c070400980d604640048141027e20c43138ab301bf037406f80ad0496210a313c1190c4e01ba418c0f71082050c0048141027e01ac08c853900de161c2c486390c7615c42d385bd0bda20c4534883b015a0384125886911962cdc1a28005007d20ee42188490b420d120e2c2731135002607f81c5028601ac585811900de0024139883b0a7229a408c806f0b1218ec2f685870c7215c4035885b068a22fa42dc0790516001417282e7007d20ee0a188bc8013162431d85ed0b4e046429c883b01be0374004882b049623245348345119520ee415883b0a7214ec427c24b0edd20ae592889c8b231644037406b828603fc58581190a7201ac0988133026a206c133824b00de162431d85a70b7a17b44158a691066213c05680da909f1f8c426c55311b51f8e214824b081e10442d081ad035e0d043f1825f10b520ce426840f109120ae2a988d680d701ac08c806f0b1218ec2d385bd0c4e2114419806b0c4e161c31c85ad0282046429c824b166621a2313c5870c7216b407f8b0b105501ae41980d501ee050c08c80710a7201bc2c385890c7218ec2d685bd0bda21044188a69109e189c43785a1068206b41aa804f037e01ac406484f823214e422b8463029920c643680f91061210607f8b0b023201bc2c386390b5a050c0e288a1109e2bac43b81a1097222a2419c11900de161c31c85ad106621040a38872908320cc42081190a72103c4618a6910de2a9442448c3828604644368aa5108d20ce2298832908303fc0a18b0b04ce046409e881b049601bc42085890c76169c2de884581b6001c0d74841828604f4420883390e603e441948418aa6206e29c88c911a229a420788ca84cf2bfc20788a682872a8c13381428fbb02b441e42678fba099c0a2881a8287210408c806f04ce046429c85870c7216b40a18b330c4d050e2c386390b5a1f740e28b210232050c139814710cd1f761338119018204f43ee806f0b1218ec2f68845159e232a422c11904ce01bc03c853906a6211414c88c69083099c42081450262206e099881b10ab0f74421484190aa050442a813d038a09cc42083dd11852156133883b967a21a2415c85510c5175e1aa83508b1b00dc032426781fe2c2c08c806f0b0e18e42d68aa304ce20ec431885501fe2c2c07c882a84cf2a8c08c806f0b1218ec2de824b04ce06a40df8a4884cf2a8c12580ff023201bc2c6861d0bae01dc0ad8267031d29260e2885f80e201dc0fd485d851a0b7a133c21904cd216e0b2816310b313b431248558232051a427c0ff1616218c59088550232204c07d8146908b162c31485e505162c9a41fc219031d206e31388d1026621ca124c2731185071607f81c5049222ac45645a18496156e00581ae84932c840e2885701fe2c2c44c824b023209244328553117204fc41f855b01f220b2124c1350aa622e20e2c81b164203fc585811911561684313886910b61f8444e88d10262210c03780ad0b122cac31d840f0b4e16f42f680e101ba0d0c1a2824d049210d40058295052607140d545a181fe22ac2a28287026a206c07f8b0b16420464037858d0c3a175c2a985a1114e092c133821916520674443483b826a2c920e2c1c50c49) (ReplayFast.packedGroup 6 0x19420b2c03114d9012e584802900ee0024288850d0a0a14ec02587fd1126161c11e8849043615ec45183450379012e584802900ee1524288850d0a0a14ec2c3823d067a04d402581d3037a044c1a280090fe21fa43f682dd0fc9012e014833d026a14442828587047a2c24038804b02ca0c6414985110a0a08f42a4853b022615d4125880b0db115d64448813107a218c16ec21b01f61b3a0b2c04b026a01c4286850502ca00bc16e84c0867b14442828587047a2c2401480770a1a14ec19e81bd010e0d161a284c0867b2c94125833d0ae9161e014813f1612021c038850d0a0a012418f84c082cb15242a3853b06ee044c2c3824b0aea162c10d889510c20594408458b8a7620dc42581651011161e45288631112204c41e835701f6086c365416581f60d5c369404b80121fcc1258164805300a4004804b0fd500a6014800900961fe21a2c09d00220b7618f804481bf0dfc03e404b809614ec0f380df037900a629d804b03ce06f458d81d3037206fc09280df00121ff4014808701b3029406c40df813a0152043c0090aa6200a02ac011008100a600487ff0fde1f940148357010e2b8402a404b8a1a14140258aa30b0e0712025c0090a72012c55183451612162c3fc809d117609ec06f846102c700243fc82dd0a72206c0b18319008a00bc56e880b0dfd037e1c380de8b1714e42c585531502236a2c5c24b0a22141411e85390a7615ec2cc876f0af614e4230858a8b330e1c19ec33d0b17103c419821b112d15ee12585758a761ce20b2c0090a761fc40b287e8868b14e444e8b0915022c92149c02f0089012e0258aa30b1615d40258aa316122b9416e858b013a14e414988691036058c18c8adf0af61bfc07d881882c7234443485490a721514240816311990a4e57282dd15460d141258ae505ba14e429d876f081e013c439863b0b1201bc041809110422bb418c857a81bf2c2416e837f0b3215142a4848101be234443988dd05260244558804e81bf14e420780df0aa6058c4344599909a232a2c5c0090a721434282853b0ff2092c3b7845b0b0f2b942634295852a031a2bac0c9052b003c52f424d80121fb404887fe8097012c14a80090fe6228c29c824d00de20ac23a85751149093600487f3013a22742c586290bca154c126829105be0b9c021800f0191012e02582948af700bc529404b90c6228c025806f012222941c0882a809700243f9809d0b1618a42f285f7114e09341c08291114a0b7c17382e9113e00cc0254575810e204c2b2c02f15ed156e30e859888bb01bc2c586290b3e20fc062441184c619f21a2c553068900260048aa2881717842b8439183861c4a1a2c53910710d0e29d85390edd0a5629c84611055002600485390d59037e06f8295067b154c1494295919a0dfc46442938a7214ec42788a6849b229c1c388a0838b049409388d082c711a43e741438bc6037631d85ec81af079c03e40d385220d1201ec387098d002600480dd007a034c03f80890116023406b814303d609e443880d9870201f2069c0dd0a720024069846081af14e4466847510d1034e01e80dd070e034c46480d7116222ac0cb889081af00f406e83870686034e01e80dd0702034c46680d7116a22ac0cb889481af00f406e83810aca034e01e80d302c622ac27c88ac81a700f406e8385038a035c069807500f6099c2f181fb0c7606fc2de81ac81af058c06e838500f600f4004853b01aa036406b88cb04e209e410c822f10de2c0442440d781ae0926037858b0c52179413341c5919609cc45f40d3807a034c0b18b0b11562272069c03d02c62c2c069416381ba0e1c58440d3838a227201ec0dd001214e40698089011a00f40b1847515ca21b20b2c21b0e71058e2258aec81bf0e041c388d4807b03740698089011a022c0a1807f001200f406f814983d201f201ec0dd070a00f20a1c53910ca11d445a403d81a60234040808b01ba0e0446c88b5103e0a440e988a5009e18ec2f1803d05bd013e2d385bd0bda013a069c53901ba002455c80d281ff0c041c840d381a6049406e80090a7201bc2c4863b0b4e16f42f680ff009e2a0446940ff81ba002429c846101a6049403785890c76169c2de85ed009e162c31485e5049603741c088d905ea03fc0d481bf028613e4459414380ea01ec0fd404f84960494208840b0b420d040d781ad06aa13b4003815f02ca058c0df80db01ee097c02786250fb61f7c036c03500d9037e16e8b0881a70374069853900122ae2069c12501ba002429c806f0b1618a42f280d31616228c12480df00122b5206fcb0b0702099c45240d3824a037406f80d3028603740a480090a722a044484149801214e45408148828704940a180090a720934445829300f61182149c53b037a05a4412424d80de162c31485e5001214e4133846107020932069c06f01ba002429d81e71636074c0dc81bd037e056c0698ae511a6162431d855f0b0e18e42bd8881103a008c14940d380de162431d855f0b0e18e42bd82950046064c44988110522034a14ac5890c76157c2c386390af6220c4078291003e034e069805081bf0494037858b0c52179400485391146037c124ca811141037e004853904ce22941c0846081bb114c19e80dd01be23442eb824881bf037c092824b0529037e040808d01bd0a5629c806f0b0e18e42bd82951172))) (q (q (ReplayFast.packedGroup 6 0x20960f381d1036b05a40da48218996126c522852a903f15a43194583814602544a8433f881e0cfa0d4c1c300a2160c0d4481d83e2063a40dc0a9015a24ea40cc0390035205624785250a31204e09b80af019d076e0ed8811812e01a2407c269040e0952406c263101729ec29648098892018c08b480583d609c2401c2890bb6120a400c43f0c8d1ffe21f83cc8ffb0af41ea47fb84861fe610082128fef0ecc53f42db87660f32168c2d100260b6a3fac09900d11fce28a84ae8fe3161c2a247ef884611b23f6c43907660f3a3f5c5fd0c2e125c27f83c48fd30ecc1e947e7830608523f2c20104291f8e21b85390c8d1f862ac815705091f7e1308256891b123400d47dd8c6a14b23edc48d0916006a237c3f1078a0a9c08b837b028a0e24237476787660e423afc4e10aa11ce632585288e6b080412a471382d206da369cb130c161946317852c8c8f15642a84645812a01f2321c43b08350c4614b83108c8300dc033463f8206014231ec443022d102e01282ef05be102c01f463b8c7627e418189f48c770bbc17c89f68c7300bc0334631826e02bc076462989e60de220bc417146d189e0f581fa8c4b02d410080ec864f02740198a50818b04a410d80c485b3129416a82d9064e10e41e74623830e080c109461d81da03c405b83908c3307ec03d83a0865f0cbc0244615814a07ea22fc38108bd0a8e15182a10a31184e14e82d285030a042a8460583fe0842300c263035d17ee09f80ce8bef09f42a845f5953217b600780408bd716fc53280868bcb11142a845e18496049406d45df84da01f22edc1eb028203622ecc37f05c90c4e18982e483bb07742a845d795e614122eac01905a9172601880408b8b04f406645bd8afe165c05d45b9852e0b521b6c09906da01a214ec29d0536146211dc03503ba0dcc0344235846a142c11d45b38b720b7a07fc08d01fd169e0558b1c85ef132417b45a58a7629c2183c309060d0f1e28f83c6878b147c1e2449b8a3a126a24bc51d092d126628e84988a1b190428645a18c821712006c6290019165e31485968b3f18e439a45998c7217aa2cac5db0ba9162e30a86128b13185430245878c2a18022bdc6230c3115d62ec85fa8ac717642ef455f8c3a16ca22dc63b08b5150e32385428a8b19142a1450d8c7e150a282c63d0a8511d63218542801b158c006445b8abe003220fc0ad1589095e29d8256883b14e420e441b8a72107a1c8c5390835095629d825486af0a7c53143458062294a19ec09f14b10c960198a5c85bb0024400429580121fd2149c0090fd9093600487e8847b00243f341f380121faa0e2c009100906ee2d881468373156451f40c78262031a0b1c1310529021e092821b162d01be2ec85f4807b18e42d24029807a00a400485390a7601bc09780f5001e297c3fc812f154e03dc561856f00121fd43f48b050fca1f9c0948027010e2b840284087801206fc0e185950fe500f601e80290ade14e428885050a7601bc09780f5002a2a2c13d823680df1514142802901a208fc0f7404b82760362021c0090fed00f6014856f0a22141411e80d103dd00a655180430052012c01e88ad00121fe404d8b0b113a232c2a4854703a6010443e81df005e2b7401981c1105e20640b188c6807b00243fc809b1616151c01e40438096010c28881d30429010e037804b00121fd429c8043010d058e1bc810106b21af2037c04b00522c2c2a380a100de00f60e9803d014207a40fd406f801209ec3fb404b8a8a012c143405582ce061a027c07100ea1182025c04f0052002402587f8809f013c00487fd009600a2027c02900aa012c0928b0b03d2002429c853b0fe61fb4125876f009e18ec2c485e300de01fc126808301b21f9409f87e902c61fec0048b0b0fe6092c0f484b9100a14ec286854703f613340eb84ab0eed058e14880090a720b7c17383db149e11c440040558012071402a87f9119621a4468809d081e058c46480d30bda18ec2c4806f01062a6c40c40558052021c025c165013a07a4585854703f600f654d81e28053012c01e802910a6215c00487eb03a60644428403d805200f4025888f115a00243fc81d30b91010e23a81b8807b00a402580430a7211d401e82dd037215940e9809b0a8e14ec02a403d8a7211d401e8afb0a7211d40dc81d3068906e60048ac8807b07cc09a80090a1a14143fa809b007a01f2021c04b0052002402187fd112622cc0e98324808700a402580430526151c29d81b900e6021c0e9805583ca01540dd42dd801214ec3fa809b03a60b74008802f161e06ea16ec00900821fd2021c04b00860a4e19e8086808700a40258043052620aa021c0090fea226402182dc868b13e40c888848373151c29d8abd03710c960c888828527092c01485470a760784192829303861c5a192c0090a7214ec22d83910fc9010e12580a30a7211d400485470a76143c3fa88b9081e074c0ef88790e26071c40a802f00d2010c1928a6114fe20b445788b707861d9a16ec2dd067b00bc52f42dd8a9214e42a3853b03c20ddc16e824b05260cf445a88dd0386103c38942938a8e078429c853b102a208420782930e250cf629c853b06ae1c3c3af81c3081e22e216ec54703c214e444c8813114e229420783570e3e0a4e57781d38062297a025c0290a8a0a1a014caa30052012c00487f900e2) (ReplayFast.packedGroup 6 0x27ce4ee821293e30a5c4ee495b87da256a11cc239016614624eec203040a006a4edc2bb13a10db601b836c924327cc490819713b91eee22887ba93a3213c10a82030035247648e89f1032e276a46ac44711a9211603188448f77114c3dd491388a2114c355490d921a27440cd89128c5311243144a51887a0e42469c42711a524360cc81a31219177e272864a84d709ac2ef4a4f8886191a524c3e90d4d28fe51f86a6946f28dc3544a4587d219aa51fc3e70d2928de1f386968e271c4c39a47fd88861ff24d8c42508621eb23f8c4250fe126b62ac84f50aa112b62568504873726b429889b0872b0e6c1ca807c8da7080436944918922006a369c6d30d651f7e22987de94570adc1e949f980720b5446ec019030d1f7e316862b0c1228e43ef841290eb237424c464f90ea194432746d3842a169407389f90d5a169406883ed0da520c60fb81a484b320c4294420d841a09623f8c2ab0fe123461c988d08c370ab4453861b093528762258886940f098439a46078d5a181c35349f98ff61aea4fac38d0f8b134c305c1f7117d181e227842b07e21944305864f0f8a15540688261117912b63038412858f0b1c256434f870a0d3a4f7c2a914e9276624484ac937b044408a809500d126ee008801905a51e1e3bd842d0f0d1f161d68b10839707dc0e547998f320f941f689ba8417082c12a47998f8a0fa43cc47c58f8a0fbc3c3491b85ca130a3ccc3e70f31223e4ec888f123526ee1f5878c93730b8426149b5888e0f4c4cdc517076a0edc526821492e7082c12b40e38036038c12c495b87de1a42105c20b041a006a4acc1e7036d2456273872c9223055414348cf89de233a20ac0d108292426217842d0ddd240627284e70e451cc627384e30e6123fe21784230dfd124629284910a31096612c8a6f04ad0e9e1d3852c906f0a9c1e947b58a3620da383c7b50de210b438347b5886a10bc3da47df8aaa03443ef48f189d614323c1c2ad05561e0a29dc53b14951fc61d687b68b130ab43f544b1812a0192255c3dd12a9123625884ab059a1232183c58b0b12161c1d58451060d1ede28f87f08f47081c13482568deb1bd427584e90e451bd639884ed0f6d1bae37587a30dce10b437a47a3885e10d43d146eb886210ac21986ea8f5300d403346fb8df610d43d448dd948a14a246dc7eb10850e0e14f8383069d236629084c691af035437048d594660f3a469c4530c910b2e22282cb07a51ce6271873891a30e6403e446f889218b431a85fd0b1611ba051c3a50146044a30dc5870c3513462688528919f0afc42548cd846e04dc05780ee9197028c1d2473989961ce2183c3c507be0ba423542f785ee0c1a415c82b1235222e271864a910b0aac4104863865a0c5426142d980720b620d4c86303510926046824890fb0e24442485985f621f2186c88b0619049e093885890530294414440583d6101231fc0270c7d20f621f883c90e7112443948c9826203222d4c0af0b5117d604e85f4805314e429d80f3002e03c403c8353027200a220bc13b082d0c461c38310918f0e34235447d87ea11f2428c15710a1230e1fa83b30ffd22fe27d881f0a5122f610082568dd31094374489d89ca138c3db46e9886610c437443f38cb6195c1f98662905b227441689b4911310fc1e7488585ea225a17bc88505ed0c1e4428933060e24da442c889110922ee26a84d30f3918e6049863891731af436282ad0d7d22de21b88b587661072459c2970bb122c612c82708c2305bc308485581362152119c4c3097e08cc06748af813a2152456c049008e01d4455c01305c922a622283d2914f10941d683c4914b128426f48a3922224540c88908914311c42038458913f09ec4fd489d820603e44ac489b89de292a44cc477074911e61b083a088ef11e423b8550912f225c1808305144d225e50c830b14391f761ef85890fb921f6179887c912b0e2c47b4893928222460cb8944911f065c4f7430d911e286c1868a1c911f0c0c1828a2a91170bbc17d82f91445222617c82f505f628ba443ca7b0a5522164428309061628aa442ca25061a289a441c11d029922062b5852890fb0bb44924879891212aa43bc4df0a0f122425740dd81ba16d2262c1931399130e2628507098521ce279806306f521c616484de87f70f241fd486f888e0f4a436c4390aa121ae25082d4909313ac424486989e21542433c3ab0789102e146840a90cb23fc0cc890090c7066c0d189b890c3266c478819b1325216e27881830fe71fcc1084855866601222d5c0410022063a2d4c1370191160621e8116805f00bc42a41a9937a065c4dd40db94fa063a001c24b0386000c06d8001000e06a2001c5ab0b5217042c08b150006014242cc40f01c1215e13a825490ab024c02248538a761542428c4430901212e244884a909f081410a484d89e6018c0f042b5856a0b1c00d45338a42155c299484b89b612a2424c17b0935211e28b8212908b11241bb48438c5a14a2420c5430b2a115241ec3f5079920ee1f488369073145c10a464b8a36192c269852a906f194423a463792e224e407d89728adb087c296856d0c6d20ce06a85d7049d20c62b583c68fe31fc41e2482f8a361ce2416c10112b505de01b806882eb05d40bb8518880b0284099807c869b0d3420e83cb08ee1012415ca070602283a414c37f0741)) (q (ReplayFast.packedGroup 6 0x104e268819911dd08b611685c5082616bc11685c50826241a2e2c22d033e06840ca890a8b5f0664482458585ea0ba4494457d813a01221e3c3ab07d20f1a07dc82d01f5135e1fa888889a3066c0d18992895314e421b8550893b13cc525448d8a16145425f447787ea29fa20bc4c905f6225a209c19b034606844e1440f8bce0b7a0a5c5e902950ee6277848c872b13bc254420b802e0ee43218a9b072106ce1ca81b304150e5600d80eb12e50d9604b806686c323fc38284290f9d0c8612f842f0a190c46271882e861f06c412a42d989c62082123c247082509be1b2809906fa0e8211ec15708fd08ae28c84c714fa08aa11cc0110ba908ae0f8822b031d08c6278818310f108be18089f6845b228c11681970326272a116c9c5033a274a112c08b152106de29c886c829f00d43fa414b823e02442c84145888a0f52090c51f0866143207dc953130a03ec4c54109903e13ea026c19712c500a6011803e803f020c014801f004e0efc231814f0b62165c05f401f828a16140148559087e042424183f507ee04840db8559028a12042418311009a18f411e801f045a020c231814b0b5e15f41128050845b046c08e89830b522a8c4bd42258ab20514240848306220f8c153866309ae134431686171092197c2a884a1134e0bd44d141b7887e161401481450212156424183f507ee0484240831111e623dc17988fd009a18f444a88710cb10486026863d0cad04262c2804d0c7a00a42ac8109036e007c112822d023604841b085a9130d08b62ac80830b0a00a4026863d028a04240db843f003e089423f83f507ee1b941f1838908c6052c2d7857d00a6014427687c4844b08b40a2855908e2089420b897102362882116c11d144106de0a2822d08e208940db88f3061e195a116c43f08fe23ec1fa83f7079222cc47983dd11d616a447688b7064208b436f4109828a013431e80290ab2118c08485a9082e11c41b08083029616b4041859e836f23e41ed88ea8213020c01484630b0a04240db422d881e23d2112c43f08e204fc1e783b70191042608d8108836f0b9c459808308c623b44c082f9130a11c44c3812102132aa40a54029828a156407b80fb02061d7c08482e7116611dc0148417130a0be44c0402988ee1d7c08482e7116616140db80f701f600a40818559087e0f2423882d91302261c17d8989044a0f744b84225827a17140648225045e08b4118826f001e005c11c8395093a0b521b0c121023a25f216cc0f701f600a408185a905ce22cc45282d912ee0bec0d1899d04e6265a16cc13910d60e441b0837d05321c6c16c897492ef26ac1ee89a292eb25d41ee8997033a263a4bac999033a2642452c13905ce25e417d897f10d60e441b0837d05321c6c16c8977033a25d2435c0f101de214c007801706d621aa23bc75f021205142c280f701f600a4081855911da105c1fb847705ce13544524417887e105a40bc52709bd18761388073074106de0a28559036e0a1220bc47f082e0f3a0dbc58501ee03ec014810905ce1d7c0a28559087e118c54c847f07922a3440b85f70e360dac03d807906fa0e4430e80ef002a003c00b80b505aa095427881b6902f156440b4aa589661462546c0fb0206020c4c3812115192a6607b8559028a10fc3af810905ce161407d802907021c6c1434029805207ca38dc55106d602941d04637803e00fa084c1030b0a156421f823d02121542120c4e709c61c6a084c63711120fd41f1824109c2041c08487b4910701c403c83a08c6f05140418585020603ec07b804d0ab210fc23183c9076e11fc20b88ed003e00fc2bb855f1106053431b8119019109063af810301f603dc0a28559087e1e7c1fb824108fe0f3c54c829b082e17644c0897107b626123afc1450ab210fc24183f70ebe1aea452c8a511f92a8e17a89789527003c54949839302260c17a88ec953b07f4127475f8b0a040c0a28559087e120c11e83e3020e04243af87b4953704ec0764a99827e03322c2c1450ab210fc0198585013e120c1fa80469527005c16a4585828a156421f8033150a011419484828ac7158c2c2432f813e0cba0f6c16f03da063a540c077019d1fbe0fa84fa889b11343f7456b8ad614b2327c3ed0c9d09661d583e904b119b633683f10cd529ee52286728e9f1dcc131874e94eb08fc2914a7184ba1432302c23f0c09183629c860c94df00e428145d38ba6104a536c12f01d922d621c88b4876302a41d883e0918f10b44634a6981aa2c4a1efc3ab07bd2886044814715fa00fa428c2ef14410e9e21583f1074d207e40f852a8c53018c31448298ab2214231fc31710510d36041863e85b710e416d432186420d32531c11f10f528a61808025007d23c628e88f093df109c23a49e9886227ba4f3c2050425276e0bc849a939329ec29443bb889e1552186c30d124e0eec49b49c7946228a417d89348f0f142428580b880070214001463d82ae18f23bfc787085610c43bf4967859e276a4b2c12f01e9257e4e789370326279a40ac18513e507260ff8814838f0aec1da83d2838307044f48967038e27220e0c95f038207244b2495f92be070c4e34a6186ae130a52fc033008d297609c80f48a070a6400d440d8b9e140c206824e94b3096c22a4a5386960dd21ddc2ed12590d3e21e83bb01ca294c1a7841a94a710f420e80e50035) (ReplayFast.packedGroup 6 0xc7c416895700fa07ac0f8831d1289099e0078046825702bc49c80290bb602944a4814904362502050c0a1070e2554057893902560dfc4a880ad165d028600b82e5065e238c1338941014225140d1831484cf0cbc471819704cd0cbe18c895109f2099e4a280a1815e24e405380a103d207ac0f389411292250c58385670b460312050c0af1272029c014807d00fe028449e811d118902ce0f48015107d02c60cb8266815f0d1419780b1128a079c0f48943128202bc0a588e3155e02240a640af815e24ec19780b1128a07ac4a481e71286092c0f4894102c220d2058c33d1282101447180b10166201c0d18957096e2a92202c32f00e617b21a2c32f00f602bc49d811b024a24f44a48673080a07c444988e2865f0d144a4832f07ae25021ecc27312890f5e19e87c512890e160cb88e2868b00a41a2807f015a01f44a883810cb10d16057893b024a09841978941016200541a2894302c2092c2ae434584ae06f2197c5f5065d0cce25d84bd0a310cbe00a818e865b11844aa4329819224e2000c129015a000401fc03f15f22b6a01fc0ad007e0bd4185894d062b12e44ab4001825202b400088c485d315c42cf827d929204a449c812505d1065601480c8831b253427b895706660c520b1c94b129a0a3417380ad00520e1432d893d02c620840f58949023e2b620b1c94d1296238c056840a829b196c49e413d866202940244135867a2512096c089007d0336066812d0f8a2522066c0ad0b1e159c2c885e90052208c1ee800b1272033410c81890fe9046604f8048808b06540cc893f068a2512014c029129204f40a0893912aa01141ec8952808b06344718135008a2532014c16312a202b413e893d02322a442af8029127204fc4aa8469029900a6014894102c62544056811906272b6c2db821b0312001c462418d805225040c6816312a202b409a894d023201e456d8af91452252c14b831284fb00a44a0886b11c6065c32e40ad811a0244056418d8336255a09ac16312a2063447182f5026a24e4098893d0122046456d8af9000b179c01f800505bd063613e816312a204d449c8119026224f40488adb0bce04fc4aa818d062b0f5c4a9413582c625440148941023204d449e809107ba25540a0813b1292206c10d88c4831b0b9c194885d129504d609a84aa82c700a44a0818d11c60c544ab8163062a255c014831d8332250218ac18d11c60cc413ec071009106360148941031a25244a38273112106360c68957023201e4038827d127204fc0988955127a022418e85ad06290c7608c859e862b05342318467074a0cb44a9427d8052250403c807100ee201c13e8087127604ec0cb8955032625141ec83dd127e18544a9894d03b20c5444c427d8052250410d80770b46159c0c98197127e251430a81d1160e250a0c6c029033625020bac175037905c6047808b015b24f433988e2808b01e4038831d11560112014c07100ee00a42d5840f02e202b4014417180ee063c0088071008200a2056c071015a12e44a68071043219cc49e866d01220632056c0c112ae0cbc4a2819f0b9224fa014c171015a255c25c817312aa050409a8029127905ce1ee894c815b238c03b81a1034624fc4a389450c42089c1118939015a09ec49e4171927204f44a4813f0cb100a6056895711c6022408c807900e201dc4038897043218840c78947127e004400c817302e212e425b819d0a3225344a28adb08162be44a5802905ce0be417a895312a20f24169827d03f6290c1d24897815a255c4718089031a116e25c894c831b04641ee89550276206c462416f83462512056c8e301122524056893b027619620adc1d103f502b647180ad02ce225a056c0ad023201dc22e40c382ce24fc49c81f107ba25540a0815b08b605bc4a780c312a202940ce894482df06340b7817103e2050402784191161116e49f893907ba25540ad801100fa0e041c28951129e030c133c04111c5030e148802304ce09242f180c308b5228e09e80ce912f068449f489583da17d41974871870a2552197c939065e2544436c4f712ad0cbe04e832f12a6012418c83db129919ce4a3867312ae074c49f819f10d9058e0b1894490d7250443581910cb921b613d894490d7074c49f486583d213e44a248618346255a416c09d128a0c7c4ab8199033e25044a38ac7127d208604e807c903f0bd417c895108e2254a40cc24501ee03b23fac947044e250214ec29d1031103e4a38227127100ce0198091081e1fd456d440f8522103a3fac11d023624e4174c5a9127500ce174894b00660b9c02347c584e6251a3afc93f0e37067c4a246738cb6251404d80490662198a336c95106620122331c4f912a119764a2865b84f6251a2fac227128d16ce1118946867b06640c8819712ae24fc47184f9067a25420a5c14b12ae058e0ca8165127d052e2be82e7064e252c18f894d051a16cc193894b013a2c1c146821902c624f44a385f512920124173833105be052c4a846598aa6255202bc057022d195e32b892705ea287a32bc2e905de24c2321c65b0cba0fc433145d5834606744e741478112051a2e2c66d0ce50706224837481f7070407d86c681d303a445e404d809a1714473819911c917160cd81a312c101364b4804d11d116be486891c835306a443289028827218420988fd032e2652268c0b501d9)))) (q (q (q (ReplayFast.packedGroup 6 0x386271888481bf00540078186806300c402340dd84ba1ed206cc48909b60b1a06bc4330dbd034e1cb8a5a819b032435a83e50d5103261f683e90d45030e49a8553123d02ce32b8301125902c615e8144815f13c425740ad875e1f7a025c2c30095029e1f187ec8143174410f407f84fe2022037c50b0a1221bc10a82a713b5012e20183ce808b0eac1568431078900fe15e84028067060410a402989e62112005c54d022d001653a85cc8003000400589410b66028400280730066238c0c78a87127e06844ab84b901862532005c3d70003028449c800500fe2524094800106262502000c00b128a00044a4803311c6173449f8023000a028449c80a512a204a403f803e8017000401988e3033a065c005893f02ce2502005c00500e600cc4718197031e2502000c949008a250410c80a1127204a4002807f0b3e2b6c2d68a650002028449c8129000a01fc01988e3001600a42c1893d083e298c49d8819028d0006019800111c5011610c80a112722524094800500fe2b6c46285b7000e0622002c005008a0cf44a04045800a198c002803311c6218422d804503e2252403d8005096e062c037894f019a252c146804a80df0a44025c1710066238c0058029100e067449f89470096252c17782df0bce032456d81291271012e107829c808b00140b8803311c600a4403804512a22ad44a7804b129a0a440d1819d12ae24fc4a38ac70c42089c11082290966252449c851902522b6c2f382df07ba0b9c17c82ef12aa254c4a5881f0a620fea025c04512a200a406f404589f200164a2804b12ae001402284b9128101164a28045128601bc4a880ad015e2b6c2db8b070b1e17040b080a703d606bc1318948815f251c4a2827304f9029e2c785c10161011601988e303260112037c9450096255c00284b91282012c4ab800506fe0c5c40380d30052035c4a1806f0c7e0d540b081fb03d602cc4a4836306d6253c4a5828f068217bc2f985b70b82180458340058096255c4a680a7000a02bc1d0806f01b20d5401988e301660d8c1b5894f12960bbc1a0814305bd0366148828d129e03344a540af8646252c146803311c60c8c4a5802505ce0b7c2f48579015d034e1d0806f074a13cc32340cd864611e2002c951129a00cc47182f5015a251c13d8273127a252408f82e9000a2b6a053c94d01a6254401988e3128e09cc13e80cd0492029a069c07b001600a406c895507ba0ca205cc1ed0b9a078a059c8070bee251a057c12d0299012e01988e3001600a4403819b0342250449f8947029217340b38229158e0884025829d129602bc205894c815f25241c38658808b251449f81e702b500ce022894d0066255c0578951150a252c176828d05be179c339893d001600a426180b30062059c00d848f097e08cc29289390b9a04744a2817115b502ce01980450986255c49f80b3112a1c6a059c03312ae02bc4a88a85127e01144a6894b05da0a3416f85e315d2027c4a1875f02be07a4058cb0303f502be019886c814f21c44a74045808a00cc4ab837f09ee2542022c03312ae002c4038045128a06640cf8941127e251c018816700360a841078332808b00cc4ab8673127a00a404e80d7104205244a181eb128205840a58949008a24e408f8319043625440c480ad152900ce0198945014e198a019c57d064e029c4a88673127a0c7c4a6818d006625540b1894e814f0cc408c40a180160652000c9470432089c111893900022522037c3a108820e92025c089127a05c432e400b80de2504093895501422534057893900520f6c4a9800b015a05c409a8951128a01ec238812b03ce11644a18b0701ba02e2005c0af127201bc4a0800b023a04a449e89490ce6238c0cb82791289002e057893900de25044a3800b129202844a683db12a60f640c881970332038449f400b815e24e403789410436029c0378941024e2554059893b0142253456d85e70b6e0cf40c489450016057402582df127e254417a816511c5029e053894500e601bc4a0800f0161029e037894103ce250c54a8b0680df049c4aa80a703d225140b880af127207c44a481290b2201bc05c807b0052118205cc0b3127602844a684070832034c4a740a7815e24e40938955026a029c00a845d0252252400a80b8826b00a403f80ad00fa0e044a84127815e24e4050817281c3238c5358956816702cc4a08135024e01ec050894d0166250405789390246029c01481e703d6250c4a4824b04360f741ed8b07027a25544a985b5015a2b044a888a101c1049e09380b3128204d405789390166250409e8947043609cc4a4413d815e24e40918b2e824f02844a680af127200a403f80ad00fa25441c084aa8167005405981f1017316cc0c740b3815e03443c380150172255c05980ad02e225444a28a8b027a082411b88e304f6022449e40b3929202cc093894302de091455f416f815e24e4091887a824f02bc49c8123111902ce05789390246029c00b801500520864059894502e2063c0f68aaf00f6250c560824b01c2101c1a9894f024e0cb205cc0d1014202bc2648787091a12fc28980b8816f02d405b8332814302bc49c80a102de25044a3821b12920f64133838482df099c47180a10432005425c8a8b02de255a133c0a1043202bc49c801505c6252410d894104ce063c18c886512a10b8e133802905c6) (ReplayFast.packedGroup 6 0x145c44440c188721fa205fc51707a502e627481ba812f0fa42b58433012d02de423886e816b148429a40ab887e11f204bc3e910cd025612d825d0d91023e047893310a2289a049c0390c45023e43e8227125d022e22383d4811310dc21f83bc810f133445d40858a3a147c3e4408387ea10fc1ea406794660f4a028c28d15b100f617080b7003500ee37386f10dd20842014c3710c81009e09c825309a1008603880790749001e37d843308621bc2002c25f0e21000e4cf80290ff2001431889b70156148c10b8213040a000c4f68aeb104a17344b589eb13ae0584003885f019d001e0138205037e06044ee828b001a15fc1a6803a8007084c10280050a46000c4518a008007084c10282170a46267c01487f9000a18c44db8007007a25ac080800313d62a040da40078426081410b852300521fe40028631136e267c0c08007019e01c40988041137e169c48c400580521fe44d78021000a025402889ed0a46085c1098035007a1ea40df81d5010e27ac4db81230aca2464045808304962abc57481ac80a300140148aeb042d001610b899f12d6009c01089af015200a43fc8005037e084c1028a6d136e040403389ed010a0142033c02100521fe40028213040a29b44db8523037e26bc0ec81d1017227ac4eb8279026a2802002c99f12d6009c01089af015200a403389ed000a275c13c8a01018a167454f80bb020226dc097808880cf008401487f903ea019c0b481b514ee01cc03b81590ab20a0a044c6250425019e4b5899f004200a43fc89eb00ce04044db8a6d016a084a033c1c3010a267c01389af015201462de8050807b00a401a809300c900864cf89af137e00a43fc8523042e084c01e896b006a024c575806713da021c04789b701f2159448c8021017e020e0cb8125140100f608e80a9004e040c0418aa080531fe44cf80f7007a084c4df8205005226bc044896b017a009c04180bf140102262b280888053022401e87f90aca00a40874089807a26fc07b899f123200840448097140202fc06089ae817f047c0548aa0812f00f41098205042e1fe404b80bd821e045c21e8a5c812f024c04b89ed0a462a1c4eb8213040a145428587f9006a00f4144854b0a9a155c0888a5d13ba02f40c181991426137c17084c6817b00d4311806905720d2c0e0409783ae2a5a049c8c100e6025c04989ed1232148c10985170a16036c0cb89d6810f03cc21d820b13b9020615881ea807b084c10282170a2e148c07b899f02ae054406789af015200f44db810d12d6009c05d85970ab615fc2bb8087123202fc040821b00a202f40df8a0f018e21bc1fe408783a6085a01ec217007a074c48c403d933e02a410b852301ee008405d85930b3600f40938a01010e17844eb81ed13d5049e13c89ed032e049654389d68183148c0608126818f05ac01c89f1030e282c25282fb142502f618180bd0072281205fc96b123202044cf802701ee0b9c05f8813018e043a05fc919133e26bc05485728053160409b4007842e0b9c0c08007008e2462003c213042e060429187f913ba0a2c10282e702fa001c1df8183133e008405f8a0b05de281428182d1141a0d540148631136e00ec4cf80ab01f217ec05d8a110b26166419f40bf80422774145820513e2204c14f80cf119228144db8a0d027e26fc15480ab142203e419f80bb0ab617c205ec2f90606282c4f88a04800f001c4cf403b819e04c44df400785ce011c48c8021000e02fc05e80f7015202ac4d78631136d001e0df82e7008e246401085970afe00ec4df800712d6020402880f7020229b44db4007837e0b9c0238007123100ee2cb857f037e0b9c0238919069a25ac003c1d503ae27ac4f6803b032e275c5438a01000e049409489b7102626ba003c08b044a15842ad800701790a3e05283a484fb256c34b426786ee16341ba424f849e1ee42768732849f13ac2748724849314742718a70847b173c304824f0a0228f211bc6cb09d21b32119c38d09f508a62e98a9c82eb142c288851702e903b6076841a81e702d4079418989d206220cac3e70329089e179858484170d2c1054147823a051a0ffc01503fd088e1fa87fc8007049400141718ab205c2110c4f30c19087e2228a2a8437020431b421988721d9a09bc137151d084628f883a841313b44fa41ff801e0d3a0f8c4e90c3507ae21d8a52829b053451b41e9852e0a841e941e788a21e3a0f1c03705320da416a40b38166195c17c82f105d62492059c0b303c60c0c17e892a83c728641848922816702cc50d40538aae014a0e5c331065621ca0e4cad1093506ee21682ad07e2236a0d0c6d309e614ea07ecb1301fa1132016c3ab07e210ac29683a70c5a18ac31a85fd0c06162c1e3886707c20ec4235802d023a02ec04885970375067e26e8532832b10ac18341918ab2110c40187e0831b10a406a84ac8317110c53c4189886216220b9c51b147505c6221823c82df14fc3f7828882cb097c273847482c707f441940b3816628920aec4e70395056e28e851f0f1105361f783e90d19014e12182110a1614d2015c02b055e158c029413b84be097438c40ed81da03cc09d839082970a8c1724149802a00644dd83b905ad050e2ac8852827b00d408a413582c217ac58a412d83fe0724248412b8fb6060c0574127842626bc10280ca8233060c2a789670a0d)) (q (ReplayFast.packedGroup 6 0xa14457804314ae189c109807104022012192c325086a109c36043258d7a10a438f415b82b61ef421486f6807f1fb401f80c086471c8c39489e90e390b8e171842b08661c12188c31108620c7e21587b280670fa44408032807714f401d4033830600cc43341c7838e02fc16789d0863b1f34214870280670a9c01941198232060c01987e7038e0b3c4ee431989de085443b82b913b90c260f28a4d06110b161628212862f0b244da4315816e0aec17e4313950e07b439a41df842e024c05b417582ea077a188c7a7085a1f0a178c2f10e110c3e3bb812b824a1d92019c84f025602bc28a8032858b145c162430983ca0ee2183c9671369062e2ac818a818f111c06341ff802e07fa181c549022d079624581e4810b146c04241498022052217ec815042d0bee12f8728800b0bec12e800485f71b5412d86be85f3279c06542f585ea097c12d86d885eb1c5c12e86c685e70fa434042f189a61bbc09286f885db1a7c21a8660843f145c10f42eb8a2a142c26342a1854220f2174c0cf05220852171c7c3085e1be2170c179106e126a16cc423085e1bf210fc21f05890b2e36684290e910b1e36b84290ed90b1616589dc85670f8c24180cc85531b3c219874685470a8c37f84270ddd0a8e21484350f5909e64848279086a1eca150c2c5053f28cc26b429d853a1b5c12f8714853b096c12e86c484770fb43584083857a04fa02bc3f5088e031c44480830ab2055c31e850f0422154402b823a851b078c112c1d7102108761fa87ec831b0ebc229818c81b3061406c420d891a0b844ee4061844a10d410e405b887613cc1bd837500c2016c1a4826b036500ee374803b086a10a43d041ab83561be421886ee835710cc21a87a68077150437481ab007506ee12e811e80fb0c3c03e41b588a206d20d6c28d037504e609c81ad0f6106ee0dd86f681d703ac1064027804e084a148c2c505662772146c43308621bb2145c203042909e6484870484db0fd43fb425389de21e20e4c1c903bd0946260824b85ca01ec0c74241888e071c06383cf076e293211ec04f0901089e20b885912460bfc49542258dfa109c376421d88521eaa10dc4ef0c1908460c5836d0c79082e273871c840b01dc136871283fb0f4403381e7887e100a0f2c2b90729078e01a811683ab122426041d187da1da20e4c7a903c1070e35883f10d4906fe00c8013030d06ee21a87a4836b114c3e641ad88621f020d5c4270de506660aa811082c7081c13488cd0f4500b6228802c82bf0fa4352415b8866109437e4139885a10ac3d2412f926e257c2ea8a8b13fd036e0ab84430ab2036c2418261071200740fa81088253097413183bb089e035411e864c8247097c478411584b623c206bc45303cd02861318a3915e6155422580a11539003600686968143034445a400d810e19d433e800d01ae098c34984e30142045208fc0d508522102050c1fd0a5618ac51c85c70141045629489c9105e18b422585cf153a034420488b50f2500360068122803b1564541400d81ae111c33a853f0d2619f412d800d07c60452006c26303fa111c2658529139218b4315844b0c2e173c2e384530f260ecc3f688b5043221bc068829903c60a9c12881170936125c0e4815f03560c9424289dd0b7e0074006856d043a064c05484df11f90456063808b02f2054206bc79f010e1e2c08a80d707d214a4316811f0f1614a431684e302421b8a08fc7890dc204e40904115810e053433e80d70f361a34271882f08561d04131840101b61e5a06bc1230f3e021c06b867d022a0f8c33a826301b61e6208ac79b0f161d0413189c9089614fc294862d0a821fac12d85390f061c7424e84f30ab204a43cb40d7822a035c3a1875d0dca098c12e816281af021c097811501ae056c08f81990cea1a4c13180d709c614145798a9d0d1e03541f941998eb205ae2718172823f035c08f816b105e14a4131862d0b9e2a74271819882d70c443ac412f822a048e33e825d0dc50456043879f02d604541f1879902e2112c33a8411110d047e39f812f062104560ad81ad0a52045408f82630a5218b42e7815b153a048c3c2880d08121ce2091c1fd02b620343c985290c5a17f44538425081a12540b9411f8eaa047c3ab41158c5a18242fe87890f2210941d688a7105e04541538123048106b60ad873f025e1ce20c8c157032205c20b5c69702d6104433a416b82d628741f181710f31036e06d888682d71e6c3ad87930f1614ac316825b0a8214fc3f583ad054e05ac31686090e3a048e22481228333235c3c840d781ae066436e416382b61e343ce87430eba1e5437280d709c6058a097c73b084a1cf208ac62f0c5a056c08a850d025e1e144f7877a833310cc214878482d71a343498697024e1a2a0b0c0391465054615382d8827f0f4c05f83b7076a06040be801a8273138c3cd4137891a084a08ac4e509c61e02086c10d022904d626f8087142d03be07780df0fc904c61f48650825f1094218877c8253018c21d862d08de185c3f583a909fe0a9c1c8849910e60d240bc828f03c9049e26581258312210a091c0630c52045419d841481af109406b411f884a1ce2087c389089620a2086c965022d040e2ab80b4820313bc0dc40f98ab22b9a079c4df0459036e2258170817f02fc10a40cf842a145c43740c7842a145c1e740c5842a) (ReplayFast.packedGroup 6 0x137c0b48167002203ec00f827508e6215c4908219053a192c1658263058d00660138243002601ac0bf808709be0064001808907aa018421f812e8113009c0358243002605fc26f813280d70a2c009406194460c3405789368027004c34a401b926a068c0cd89fd15162792009c003004e01ac04482430206021c0e28013007228cc00d8889079e04bc2a684450b72064a00dc0030026009c035803914660f2c04482430206021c0e280d709c2061c27983e3028214a4316861705c208fc54982d5052e29bc261831301da0184325865f04ba1a12009c003004e01ac044823f0036004c10a850b0a2a0944246401b8006009c427806b0112006c14b81a88207040c2698140820701ac001802705760b3c4e884a714660b240448243038a035c444812f073e024c51740d7804e090c00184030796191a044c243064e137a035c06b107201ac0138243000604b405f406b804e090c00180c1020604c40078013030a021c09a83d1028a0f54044839f025e035c0354135820604ce00180270486100c21f823f03d228d41e94131946607f2096c1e707a1040e01382430006137c0c282e51466100c1e840278556009a04dc5a90469024e1c7838b0d35009e10b8003013600e409680270126026e001809b087e04ca04dc09b042d035e04b8937060228ba05ac457016602d204dc0030136040c09780d7007204b40818134825f04c413e412d857627ca07dc4df030e015400c832f044d035e001809b025d009e01382168137100c293814080d709f406b84571461009e001806b013606040be89f3002e0a6451987ff07ee15640c18027010e0714096831914c1026e03580fb000605f40c089f3053228cc09b809b0a9e04fa09bc2db079a172c1a8854d14ce0a2207dc17d06ae29d41098a8b05d501ae07d818102fa060c001806b02ca151c2a584f315260b54519812d052e0c640b781370206137c261413787ee137c09b416f81f601ac0b2854b0006151c0c0818309e62a4c0be8a33025a0c640b7810309be16ba0b7c0fb00d60594279854b0006151c0c08183152605f4519812d06320b5414b816f11b2100a0b2c00302ca2b344004165830205f40c1809b0206137c10989f1091901ae001806b0a9e04ce42383d280d703ec0be80030266156421f880105120a0c0a1850f156e01ac56987ff039211ec1ba413381f605f4001812f0137100c2ab809b050601dc53381330c8a07843fc8ad281f705f40fc80fb14ea084c0c7850b0a2a1302098c95b05f104be42383d081f7060c40b814081c3021c09740b581ae285204dc2430aae0a2204bca23143e0c2c4934073951620741434053845e27ea021c90f13be0c044f140298f3220aa001c029000600c445681a88053000c0178a3f055600c452f8049048608543f2828b10ee01cc038809b013a100426f81bd09e2189407d4003800628fc04b80530c0a0a2c021812f0006025c0298043147e0b7426f8141005202d408081ab12021f9419f40b585c61f9417a817309be1384480817510ed00a6001809700a6137c244828b147e0b7405a82150fca142c01440b58006025c0298141008628fc2948635032a1a5204bca3f000605e404b83410086237c0a086610d2a1a9c219813101c2059435b81830ce1025e04b8003147e0b7426480b509be060c0808141120206ac51f8529105e18b42fe832304be198205ac0970ab2000c05a4097947e000c171833d06820d140c1820b00860b3415381410cc2025c353404389a6010a1a2c003067a0d040bc86bb0d2a1a9c07086b68683090c29b433d867a137c0c182e3147e082c0a084c90a5218d40cac6a7032a1aca19fc2f5105d0cf6001815284171b8c38e820b0f3e097c325400387c6000c20041f18d4e1adc35681f10d3d0cee46e82d686331734543828285a70b4c1cf829705ed0b365118937061a0c04517839f03ca1762057c3010bb228ba014c0af09e200a432340a58ab2120c23f80a511060e0430e828682eb0b3418c4029961a00dc1b8802906ca184c03981748667097c33242ef816612d40a541598c76065c4ef82ef13c101de039807702b10cc6184839e865f01ec48d4227830e07ec00c80751235023e113808e865b00e410b432b926e17544ff41a9891a085200fc1a9003e0132052c0a50c310b9621f84a307a6143c32341e987a607a4284851305ca130403d8620865300c452f80be864f0aec16784a513a10b1622987d2856f0adc16242f987d61ad2155c031042d0a160188a5f042a145c1e84193861a0bdc1cf836b0bc905be28a8212816b090c05a414182821aec121819e8283050435d83e302a7090c081414180061aea021c4d50f3d009e08c84de8007155c12180b50d2a29d412187f900861acc0a982430aae010c1c7800305120a1440280270282008445a89131421000e1c78a671196000a0a9c3fd0087155c12180b507ee1a9c121853309b2010c44e86b7048614cc26c83f700860b440d584c914ea0be42ab87830736054c3c184d907ee0b4423988551412245c264886707ba17fc501857b0972126c0c989d482a713243c187eb0c3e1a5434f83ab071605bc3db4043848614cc26c86b709c6110412185330aae0c9c239885502a6010c52b82130a2e080431282f5083a0eac19484330f6e0aac34a43298dc61fc437f4327848614cc53a85570512))) (q (q (ReplayFast.packedGroup 6 0x9e21081730f6a133c11d401789c206dc00b823b002e14b434281b50c5a202c4068609004e1d3a025c2150096000a01dc03b00a61bac2ac84f5095100ee01d80538dea192c002829d09960962006c053001a1c2c38086d10de2147413188d2801b003428e8077031a1d3203bc11f0d5d003600687530fa60b1427e826301aa08a203ac3330ca900be0d982b1005d01ae27381f70399018609e89bc8063111c0188059021a018403880f503310186034817700c100d601a822480c300d4067405981be213a02bc057000500c6183844700610126024872880a7014c38084270de1014e21a84290f5d012e06c84db0419012612d864a808f0c6c263404381ba0454329403989a60c3c3b540378d0a062433f4027846e009c39b4019866a0ce41be801880670b6418e403182fe06140338a33009500be2798735036603a40d888d103d500a604d8256803f007c21984290e4d009e534874880470fa40e84021899604aa00fc6bf084a1b0200dc29107a1006604f83a2802f13ac27486bd0e1e1c3439081290e3d004612d85d714b1003e04a813b0db5003638587d30ef206ec3a9400b82ae0a4c005801d10fe0a52005c11b023a07cc2b7824c800700340018031008e012401787e5001e055404e800b017a0a1a006c003001a00441218017089200641fe815701f21f8453a87f90c1e044200cc2b7016d005e00180110486005c07c844302ae085c146863c802f000c0088243001a0ff405b8533079214bc22385570486084c2888551016e0cb44f88515062a085c0ef81d904560a0a008c00d000600442018157088603e43f08401016e148c08b8111065a209c52782b703b5004600680030802004418b8003001a1004008821f042a100c223863d047e137c04381c5149e0dcc1b781e9011e1a52008c003001a1004201863d0ab2055c2238011136a04640e3818506da01a4253848100e201d40db84608023000c0068401088e100c0ab863d0ab208fc26f8087038a293c00880370472076c03980f303ba27e2008c447019e030409f81e3029e08f4034400d82a60034008801b002e0ae417e4017801a006401c80030022006c15b82d705320a5c14d8191025e005c34a82f70042117c4e38a511225006e008800d0006006c0ab85591012084200dc019047e000c0088449002e003409782dd0046007c44d830902fe09fc08880e508ae244c00d8a30803f00e400f833a80471124404827f14ad007e01c8449079e2354284851302ce130200cc0170022094c00180c7029a003400b81490c0a0382008c003001a00441208017003200e40a682dd094e293c16980528033000c0068011048218144dd8017042a142c24681d5052e092a008c01105a208e40638161079d005e00b800d09be129410b4017801a137c2528175001a137c25080030482053416e8a4f0992005c3bf814d00861a5c019868c802f000c11f84df0482003453980cb0942053416e8a4f073e129407b8093126226cc4e689a5004602a405d85970b62051c0ce889f13810036006801f002e12241ca40178006003400f89d90306022c0a680170032062c0214019873e01ac0b840178006006418685d90462276400b81e5029e18f4198401f94ea000c045801f03161e64006802705fa01642a58029038207ac1ab80b480b3000c045801f03161e6416e800d113600a601480030116007c0c58027001a216c3cc80428053000c013801f0116062c01440278006022c00f818b0f32003407b80270a9609fc43b8183030a083c005806103820d5c059805880c30b74034804300ea0bba013c0030116007c0c5879905ba003444d800d0006022c00f818b0f320b74013806110d2010a030c0270006022c00f818b0f3200342a7887700a7060c021c68b0d2e1a441048666804f0034001808b003e062c3cc82dd016612e402180270aa2128c04984c51261009e0458799016612e402184b505ba153c43b8183041e1b4c0a5807b00ea01e41c381fb04e2030c0cb8052803f0034001808b003e055c2218559032205c411f8381029a0b74080886911060e8404c811302e2110c0ab846101ce029200fca750006022c00680f7004e007c02cc6970d1a00b4348402780060e7c277844900c2216c3f982fd093e1b4c01388470549007e001808b0f320b741cf8449001a13bc2a880610bee09dc13f887702fe002c02c83a514aa01ec0c781590185003626f8003011600342ac8799003e000c045800d0ab21e6426f854b0a9a0184186869480c30e7c1ab837f06f201641d2402780420e7c00b834b04de0d1c07a80a2801b000c045814d05ba009c525800d03160dbc31e400d804e000c045814d0342137c03b8019001a0184302407780ee018626f8003004e0684045814d05ba112452b8087037e018453a800c80ef009c001808b029a137c0d08605001a0c341bf828f010e0caa013c003004e05c40c5806b87020e8404c863c804f000c045814d073e137c00fc6950033025c00c82ff060224da00cc931060a28ba008c44708920b42001c003004e090c008828503ce0ca2009c07300ee063a008c6950006009c009824300d605fc0b6816709be006411c844500220f3c28484c08023000c009806b02fe006411c8445004e090c26f8087038a05f411f820307c60f2406b84e106ce0dcc0a085290c5a185c1708403010e) (ReplayFast.packedGroup 6 0x124c0f84017804a0014011818102fa05e40098017088e054403340178a4e0334012801301ee005a011c025000a004c24980230886009c27a8142804f110c0ab81e30ab218f40348035004d008e293802500261b4c01683e300461fb4018402380261b4c29384930dea1714011825b0622192a016c0130da6149c01284930dea00140bc85290c5a185c24d82a7005a0304018402d8a5218b400986d309261bd41888039005e04540938722804b149c0098025007e000c01d80cd007e000c01d802c807f018c2ac8a4102ae0c0a01dc449010500b6279844900060ffc01681cb05ba1544404828104fe21340f6888e805b13cc22488e1142e01fc2a840258926004c224835500060b9c293802d08c615640ab8057072e1cc441482b3089614a431686330c56185c2dd86030ce2221c130801d03ea21240bd8875034a121401288bf01fe17e42f385dd05be0f7c157402d8026000c01683e3019200de15e808a805b124c39880130da6149c295862d0c2e1124001802d057a0ba402c806f007e02c4454810d0a26017c02a84c706361302016c4930e62004c369852b0c5a03dc0178037007604540168774807710ac3594037802603dc016872e805f1ca430587470f861dac40684650091009e54489108027133c013852b0026000c33080450076080401782bd006e0d8405686ac806f000c2798051006d00be01786070d6500be00184f304420144040805b058200bc13b87f880a308040018393073209ac074807c8077004c0138661008a19e429586350b1618b402883610076222a028c52b0c560144343825d01410146171852b0c5a09243434045800613cc295862d088215645208a430fc6050c0f78477008a035434340458ede1efc2198248806f020402d40278ce214ac31684930e62198412f851d0642185c0098355006e0914022884902f6006c0138a46808b198424987310006004c022804787ea02c2022c52b0c5a097c09086a6806f1984295862d024610a4249873104be048428e8321000618ac0098037008a0d843e180a10ea101160018559072e01141318887089602ac3534045855208743a54037806e1dac1368774806f14ac316876f085223c438b40218042108c21486c280431cac21786c08027133c0028179008a14fc2a0849300060b9c01b80210a56291c316863509fe185c2c587b30e8a126c327845107da0994235846d00261f72022c4930042138c13c8172806f133c010852b0c6a162c359801b0055008634f84cf000613a400281790a5618b430b849b054e0ab401b8173004205f40c0829f0d4d008600182f5040208142d280211186010e17d86f8806f06ac46182a2804f121c03a402181de03c2009c09100a1001601084cf0042004c002800305d203dc29380cd002f1a9c092802d0f650016025889d01b6000c0ab85590c0a001410a863d0a22080c02e8a4f00e6076c00e8261110e112c43188288027012c01080270fca00dc025889d004e14ac31985690c5a001428d8279002e004c0b9403b8036198430482490eea03f43b7401b87da1aca009c0030c0a085428b850b0a2a080c00d8291017e153c2a68b0d002618e401d81f504661a0c12e87048077011c116401b8036085201bc89d0dd614ac31685270a36005c01b864304921dd405c876a806f00e406e82f0804f000c3f28027009614ac31681ab14920bc4124803880571144463402180961ada002c60509a6000c01082e900090086010802b006e00ec34c852b0c5a185c01b884909d605ec2d080430a820d7c0fb81ce808714ac316803709d618cc2b4811500521f943b4403b8a5618b430b8849055a001418f80f70a5618b408a87e5005a1d8201bc66b0a4e171409286688057008401d804b038604e401586f502e6096c3f287628057008402584ed02e6096c10487e50ee500a60fb8232804300a429586330b7618b42d0861700060b9c010804300a605ec4248a47090a00dc00280f7008a150406d81f7034a073c01583e3117d00ae1ad808d00550116021852b0c5a185c424800502f60454340804300421a64295862d0b4207dc084838906ba20a4035844b034e281c44340378096010c029852b0c5a00840bd8a47090e185c4248463055a001402283c100ee14ac31680370cee2034087860a80ef0f042a0824500eb14ac31985bb0c5a16840fb860b02ba06940d780ff0aea170a022c52b0c5a012c08a804480a7012c352804b00a610c434e40538a5618b40108005009605cc12d804581b60f8c3f28036808700ec3358669148a049201dc04b0cdd00a6001802787ea0312010c04b0de9001629387e50009005e13c86ef14e21d92007c20704d2203c3088028801b24043da400792b209cc12a4005800a012c00b82150d12145c0078085049e001c2a285870a86165400686a90cf6098c22a86490d72034422586a1004203340224021886e107200bc04b000a0854101851700060a84127800f002e147435c40178e0e1414344800d014219ea002c2150096005c37a8511004e133c29586330ad218b42d086170dea00ec0028a7b05e605ec42481f704b60f0c27d81cf06ba1a62002c6f5000a10844d686ea800b1ed400288db0042097412d88b8804f0a740d6815f0f69005e10a804b0006145c10182a1052202fc1e8854d08420f8c00b8027053a01d429680430c59)) (q (ReplayFast.packedGroup 5 0x233c26d84d30a5618b42fe80230a360bd4005884b0a9e018406886870ce2004433c400b854e0ad40ff83ff001e115c51888a70f750026018800100060014467802300190006018804b003a006c3f184a3094e005c33085390012134c0018013001624040b9806d02fe001400f820f0002169417a400180020414085895d12de074c13d847b00420132000c0011352041c4c681d304f611ec2098021807a0cda00fc96d0216268200dc00f0062005c00e800909a6000c009800b120205cc29582f5040202b2005c55909de110410d82bf01a60e5c03284b1090201c40054009809605e4001855909a614ac31985bb003e13bc0dc821b001220c400d401f809605fc0098003053e06aa00ec0270061005e01880270062005c02584d30a5618cc2b489010ce207dc27d83891052112c4438261003a00d431e40178006233c0184013830a012a007c02d0d7600bc3e8800f0d76134c295862f004e004c28d8915002e1cb412d84750006015c46789b10f7d005e35d84d30a5618cc2b480270e5a1f3c0148003119e1eb2007c7d1004e004c00786d30edd003e0138013002e1dbc0258201001e000c0c2817f09460c4c4dc80e2802f0d0c5274013805a1aec0098017003e2454325401f803e00bc01c801f0066056c0238002803f0a8c00f80170c95007e00980170a7a177c273871e802729d401380130fa1006e0108325008e007a00bc01700361f4200bc017006e1f5200bc017004a004a01bc7fb002f00dc12e8017005a1dc200bc03704ba006c00b876c806f006c37e802d002e1c0200dc6ff004e097c39640198706006200bca7500250016524801b07c6000c00286b70586266c3ff4005806e134c0b580410d5a001401b84d30a7e0ebc57a852b110e00fc00b868680830f8c3f68a48806f292405380370d5a109c34f4037806e010452482230005010602086ad08521982020c00307c629243fb82ec806f00dc1b083e30fda008a01bc02307c61fb44ad83ed07c6008c3558427006e1a6a007c23f001d00a62728028807f14ac3168609048e05ca015c02b07f21aea01dc2c3018100ae1fa86b3005600c4467869e806300bc35b402b87c6134c29486350b1600aa00ac01501d5008e1888a75004600140188039919e000a011c02d004500c63eb842b0f8d00be53a8004805b090c0cf8002804b08fc01240278306012a005c04f00150096292816280471f2c21587d8802f081c056400b9572099a002c4cf0006004c01280050046060400b85590886009c1f1818b03220e74020863d03ba075c0054027802600940028023002e00b402b8179004d00b60ab84430ab214e40ee8580804f) (q (ReplayFast.packedGroup 2 0xec4898457005628c2003c031004e00c400084d30a5618b42fe8003009600140bf800900161b4c0218007054e0ad44538015001d001e02586d3119e01b40bf800509b6134c29382010da61fe41ff80070032288c4b789a913fe28b41ac810b03ee1af2005c0090a7e00c453a80010a4e000c025817f000a) (ReplayFast.packedGroup 0 0x5a1aec01880070006000426984db000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18195 : (runProg 6 (evenMask 217) (s18195,get4 s18195 0) p18195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [43, 51] [57] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h20 h28 h55 h56 h63 h64 h74 h76 h84 h90 h94 h96 h107 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u119 := (R u55 Z2825 55)
  have u53 := (R u63 (R u56 (R u55 Z2827 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2830 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2833 55) 56) 63)
  have u23 := (R u63 (R u56 (R u55 Z2834 55) 56) 63)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4033 u12 12) u53 53) u76 76) u117 117)
  have u67 := (R (R (R (R Z4034 u12 12) u53 53) u76 76) u117 117)
  have u5 := (R (R (R (R Z4035 u12 12) u53 53) u76 76) u117 117)
  have u69 := (R (R (R (R Z4036 u12 12) u53 53) u76 76) u117 117)
  have u43 := (R (R (R (R (R Z4872 u12 12) u53 53) u76 76) u107 107) u117 117)
  have u115 := (R (R (R (R (R Z4894 u12 12) u51 51) u53 53) u76 76) u117 117)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s18195 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6016,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z7736 u28 28),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R (R Z2292 u76 76) u107 107),Z3713⟩,⟨⟨(R u7 Z335 7),Z6376,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u96 Z1652 96),Z2504,(R (R Z4816 u12 12) u76 76)⟩,⟨⟨Z657,Z6782,Z657,Z657⟩,Z1831,(R u57 Z2947 57),Z5034⟩,⟨⟨(R u90 Z907 90),(R Z7061 u74 74),(R u90 Z907 90),(R u90 Z907 90)⟩,(R u71 Z2012 71),Z3376,Z5657⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6092,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1369,Z7810,Z1369,Z1369⟩,Z2348,Z3829⟩,⟨⟨(R u71 Z368 71),Z6468,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u65 Z1700 65),Z2598,(R (R Z4857 u12 12) u76 76)⟩,⟨⟨(R u7 Z714 7),Z6854,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1855,(R u121 (R u115 Z3046 115) 121),Z5261⟩,⟨⟨(R u20 Z986 20),(R (R Z7135 u28 28) u74 74),(R u20 Z986 20),(R u20 Z986 20)⟩,(R Z2079 u120 120),Z3427,Z5709⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z6196 u28 28),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,(R u96 Z1427 96),(R u126 Z2388 126),Z3875⟩,⟨⟨Z493,(R Z6552 u28 28),Z493,Z493⟩,Z1751,(R (R u115 Z2661 115) u119 119),Z4929⟩,⟨⟨(R u71 Z751 71),(R Z6888 u74 74),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R (R Z1894 u5 5) u39 39) u53 53),(R u62 Z3193 62),(R (R Z5450 u53 53) u117 117)⟩,⟨⟨Z1077,Z7479,Z1077,Z1077⟩,Z2147,Z3524,Z5768⟩⟩,⟨⟨⟨Z292,Z6300,Z292,Z292⟩,Z1553,(R (R Z2453 u107 107) u127 127),(R (R (R (R Z4747 u12 12) u53 53) u76 76) u117 117)⟩,⟨⟨(R Z625 u5 5),Z6696,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u115 Z1794 115),Z2772,Z4996⟩,⟨⟨(R u1 Z823 1),Z6960,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1951,Z3320,Z5535⟩,⟨⟨(R Z1126 u94 94),Z7614,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R u43 Z2212 43) u59 59),Z3642,Z5918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6036,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1277 121),(R Z7745 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2299,Z3735⟩,⟨⟨(R u7 Z339 7),Z6404,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u96 (R Z1658 u94 94) 96),(R u121 (R u115 Z2535 115) 121),(R (R Z4824 u12 12) u76 76)⟩,⟨⟨Z667,Z6804,Z667,Z667⟩,Z1836,(R u121 Z2956 121),(R (R Z5043 u53 53) u117 117)⟩,⟨⟨(R (R (R Z943 u3 3) u23 23) u51 51),(R Z7066 u74 74),(R (R (R Z943 u3 3) u23 23) u51 51),(R (R (R Z943 u3 3) u23 23) u51 51)⟩,Z2030,Z3384,Z5666⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6120 u74 74),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1376,Z7827,Z1376,Z1376⟩,(R u62 Z2358 62),Z3854⟩,⟨⟨(R u1 Z389 1),Z6488,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1723,(R Z2607 u122 122),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),Z6861,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1859,(R (R Z3092 u59 59) u64 64),(R (R Z5273 u53 53) u117 117)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z7168 u74 74),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,Z2083,Z3446,Z5715⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z6212,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,Z1455,(R u126 Z2394 126),Z3880⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z6576,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,Z1755,Z2666,Z4935⟩,⟨⟨(R Z780 u12 12),(R Z6892 u74 74),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1899,(R u126 Z3198 126),Z5482⟩,⟨⟨Z1088,Z7518,Z1088,Z1088⟩,Z2164,Z3575,Z5777⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6316,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1580 96),Z2463,(R (R Z4773 u12 12) u76 76)⟩,⟨⟨Z641,Z6729,Z641,Z641⟩,Z1819,(R u62 Z2789 62),Z5004⟩,⟨⟨(R u65 Z843 65),Z6990,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1957,Z3335,Z5544⟩,⟨⟨(R u71 Z1161 71),Z7639,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u43 Z2245 43),Z3651,Z5964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6052,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z7760 u28 28),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,Z2313,Z3760⟩,⟨⟨(R u7 Z343 7),Z6424,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u1 Z1672 1),(R u121 (R u115 Z2548 115) 121),(R (R Z4842 u12 12) u76 76)⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z6816,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,Z1846,(R u121 Z2960 121),Z5225⟩,⟨⟨(R u20 Z971 20),(R Z7092 u74 74),(R u20 Z971 20),(R u20 Z971 20)⟩,(R Z2052 u39 39),Z3390,Z5681⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6144 u74 74),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1386,Z7849,Z1386,Z1386⟩,(R u62 Z2365 62),Z3861⟩,⟨⟨(R u65 Z427 65),Z6508,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1739,(R Z2612 u122 122),(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R u71 Z736 71),Z6874,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1863,Z3117,(R (R Z5299 u53 53) u117 117)⟩,⟨⟨Z1051,Z7270,Z1051,Z1051⟩,(R u57 (R u43 Z2099 43) 57),Z3471,Z5732⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6240,(R Z268 u5 5),(R Z268 u5 5)⟩,(R Z1473 u61 61),(R u63 (R u43 Z2407 43) 63),Z3886⟩,⟨⟨Z599,Z6592,Z599,Z599⟩,Z1759,(R u56 Z2683 56),Z4964⟩,⟨⟨(R u96 Z787 96),(R Z6896 u74 74),(R u96 Z787 96),(R u96 Z787 96)⟩,(R (R Z1921 u69 69) u117 117),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z5490 u53 53) u117 117)⟩,⟨⟨Z1103,(R Z7578 u28 28),Z1103,Z1103⟩,(R (R Z2186 u74 74) u122 122),Z3593,(R (R Z5824 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6332,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1605 u127 127),Z2485,(R (R (R (R Z4780 u12 12) u53 53) u76 76) u117 117)⟩,⟨⟨(R Z649 u69 69),(R Z6737 u74 74),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1823,(R u126 Z2816 126),Z5010⟩,⟨⟨(R u65 Z851 65),(R Z7037 u74 74),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1968,Z3351,Z5564⟩,⟨⟨(R u71 Z1172 71),(R Z7695 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2254,Z3666,Z5980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6068,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1341,Z7798,Z1341,Z1341⟩,Z2336,Z3780⟩,⟨⟨(R u71 Z364 71),Z6452,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u65 Z1692 65),Z2582,(R (R Z4849 u12 12) u76 76)⟩,⟨⟨Z705,(R Z6843 u28 28),Z705,Z705⟩,Z1851,(R (R u121 Z2964 121) u122 122),Z5233⟩,⟨⟨(R u20 Z977 20),(R Z7125 u74 74),(R u20 Z977 20),(R u20 Z977 20)⟩,Z2069,Z3417,Z5691⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6180,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1391,(R u126 Z2380 126),Z3866⟩,⟨⟨(R Z436 u74 74),Z6524,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1744,(R u115 Z2649 115),(R (R Z4892 u12 12) u76 76)⟩,⟨⟨(R u71 Z745 71),(R Z6884 u74 74),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1868,(R u126 (R u121 Z3156 121) 126),(R (R Z5427 u53 53) u117 117)⟩,⟨⟨(R (R Z1073 u69 69) u117 117),Z7412,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R u121 Z2126 121),Z3505,Z5741⟩⟩,⟨⟨⟨Z288,(R Z6256 u28 28),Z288,Z288⟩,(R Z1498 u94 94),(R Z2449 u107 107),(R (R Z4740 u12 12) u76 76)⟩,⟨⟨Z618,Z6656,Z618,Z618⟩,Z1763,(R u115 Z2694 115),(R (R Z4975 u53 53) u117 117)⟩,⟨⟨(R Z806 u76 76),Z6928,(R Z806 u76 76),(R Z806 u76 76)⟩,Z1931,(R u126 (R u96 Z3306 96) 126),Z5526⟩,⟨⟨Z1115,(R Z7593 u28 28),Z1115,Z1115⟩,(R u43 Z2196 43),Z3613,(R (R Z5848 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6360,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u96 Z1640 96),Z2497,(R (R (R (R Z4809 u12 12) u53 53) u76 76) u117 117)⟩,⟨⟨Z653,(R Z6744 u74 74),Z653,Z653⟩,Z1827,(R u56 (R u55 Z2888 55) 56),(R (R Z5017 u53 53) u117 117)⟩,⟨⟨Z864,(R Z7046 u74 74),Z864,Z864⟩,Z1975,Z3359,Z5575⟩,⟨⟨(R u96 Z1210 96),Z7714,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2282,Z3691,Z5996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6020,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z7741 u28 28),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R (R Z2293 u76 76) u107 107),Z3716⟩,⟨⟨(R u7 Z336 7),Z6380,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u96 (R Z1654 u94 94) 96),Z2506,(R (R Z4819 u12 12) u76 76)⟩,⟨⟨Z663,Z6791,Z663,Z663⟩,Z1833,(R (R (R u57 Z2948 57) u59 59) u61 61),Z5036⟩,⟨⟨(R u90 Z908 90),(R Z7063 u74 74),(R u90 Z908 90),(R u90 Z908 90)⟩,(R u71 Z2016 71),Z3378,(R (R Z5659 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6104 u74 74),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1372,Z7813,Z1372,Z1372⟩,(R u62 Z2351 62),Z3830⟩,⟨⟨(R u71 Z369 71),Z6472,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u65 Z1701 65),Z2599,(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),Z6856,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1856,(R u121 Z3048 121),(R (R Z5264 u53 53) u117 117)⟩,⟨⟨(R u20 Z989 20),(R Z7156 u74 74),(R u20 Z989 20),(R u20 Z989 20)⟩,(R Z2080 u120 120),Z3428,Z5710⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z6200,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R u96 (R u90 Z1433 90) 96),(R u126 Z2390 126),Z3876⟩,⟨⟨(R u43 Z506 43),(R Z6560 u28 28),(R u43 Z506 43),(R u43 Z506 43)⟩,Z1752,(R (R u115 Z2662 115) u119 119),Z4930⟩,⟨⟨Z754,(R Z6889 u74 74),Z754,Z754⟩,(R (R (R Z1895 u5 5) u39 39) u53 53),(R (R u62 (R Z3194 u61 61) 62) u64 64),Z5452⟩,⟨⟨Z1079,Z7490,Z1079,Z1079⟩,Z2151,Z3525,(R (R Z5770 u53 53) u117 117)⟩⟩,⟨⟨⟨Z293,Z6304,Z293,Z293⟩,(R u63 Z1566 63),Z2454,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z631,(R Z6713 u74 74),Z631,Z631⟩,(R u115 Z1797 115),(R u62 (R u56 Z2783 56) 62),(R (R Z4998 u53 53) u117 117)⟩,⟨⟨(R u1 Z828 1),Z6969,(R u1 Z828 1),(R u1 Z828 1)⟩,Z1953,Z3321,Z5536⟩,⟨⟨(R Z1127 u94 94),Z7623,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2242,Z3644,Z5942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6040,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 Z1279 121),(R Z7749 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2304,Z3737⟩,⟨⟨(R u7 Z340 7),Z6408,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1659,(R u121 Z2541 121),(R (R Z4838 u12 12) u76 76)⟩,⟨⟨Z669,Z6807,Z669,Z669⟩,Z1837,(R u121 Z2957 121),Z5045⟩,⟨⟨(R u115 Z956 115),(R Z7078 u74 74),(R u115 Z956 115),(R u115 Z956 115)⟩,(R u56 Z2042 56),Z3385,(R (R Z5668 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6124 u74 74),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1378,Z7828,Z1378,Z1378⟩,(R u62 Z2360 62),Z3858⟩,⟨⟨(R u1 Z392 1),(R Z6496 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1726,(R Z2608 u122 122),(R (R Z4876 u12 12) u76 76)⟩,⟨⟨(R u7 Z723 7),Z6864,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1860,(R (R (R Z3093 u28 28) u59 59) u64 64),Z5285⟩,⟨⟨(R (R (R Z1046 u5 5) u23 23) u53 53),(R Z7170 u74 74),(R (R (R Z1046 u5 5) u23 23) u53 53),(R (R (R Z1046 u5 5) u23 23) u53 53)⟩,(R u57 (R u43 Z2086 43) 57),Z3447,Z5726⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z6216,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,Z1461,Z2401,Z3881⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z6580,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,Z1756,(R u56 Z2677 56),Z4955⟩,⟨⟨(R Z782 u32 32),(R Z6893 u74 74),(R Z782 u32 32),(R Z782 u32 32)⟩,Z1902,(R u126 Z3201 126),(R (R Z5484 u53 53) u117 117)⟩,⟨⟨Z1098,Z7520,Z1098,Z1098⟩,Z2173,Z3579,(R (R Z5784 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6320,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u96 Z1581 96),(R Z2475 u64 64),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨Z644,(R Z6731 u74 74),Z644,Z644⟩,Z1820,(R u62 Z2790 62),Z5005⟩,⟨⟨(R u65 Z845 65),(R Z6996 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1962,Z3337,(R (R Z5547 u53 53) u117 117)⟩,⟨⟨(R u71 Z1163 71),(R Z7647 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u43 Z2247 43),Z3661,Z5968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6056,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z7761 u28 28),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,(R Z2318 u61 61),Z3762⟩,⟨⟨(R u71 Z361 71),Z6428,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u1 Z1677 1),Z2560,(R (R Z4843 u12 12) u76 76)⟩,⟨⟨(R Z702 u94 94),(R Z6829 u28 28),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1847,(R u121 Z2961 121),Z5227⟩,⟨⟨(R u20 Z973 20),(R Z7096 u74 74),(R u20 Z973 20),(R u20 Z973 20)⟩,Z2057,Z3412,(R (R Z5683 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6160 u74 74),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1387,(R u62 Z2367 62),Z3862⟩,⟨⟨(R u65 Z428 65),Z6512,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1740,(R u115 Z2643 115),(R (R (R (R Z4885 u12 12) u53 53) u76 76) u117 117)⟩,⟨⟨(R u71 Z739 71),Z6876,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1864,(R Z3119 u122 122),Z5301⟩,⟨⟨Z1054,Z7283,Z1054,Z1054⟩,(R u121 Z2115 121),Z3472,(R (R Z5734 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6244,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1485,(R u63 (R u43 Z2413 43) 63),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z606,Z6632,Z606,Z606⟩,Z1760,(R u56 (R u20 Z2684 20) 56),Z4968⟩,⟨⟨(R u96 Z794 96),(R Z6897 u74 74),(R u96 Z794 96),(R u96 Z794 96)⟩,(R (R Z1923 u69 69) u117 117),(R u63 (R u55 Z3231 55) 63),Z5497⟩,⟨⟨Z1105,Z7586,Z1105,Z1105⟩,(R (R Z2187 u74 74) u122 122),Z3595,Z5826⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6340,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u96 Z1637 96),Z2487,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R Z650 u69 69),(R Z6741 u74 74),(R Z650 u69 69),(R Z650 u69 69)⟩,Z1824,(R u126 Z2818 126),Z5013⟩,⟨⟨(R u65 Z853 65),(R Z7038 u74 74),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1969,Z3352,Z5566⟩,⟨⟨(R Z1177 u119 119),Z7703,(R Z1177 u119 119),(R Z1177 u119 119)⟩,Z2256,Z3668,Z5984⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6072,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1358,Z7799,Z1358,Z1358⟩,Z2342,Z3782⟩,⟨⟨(R u71 Z365 71),(R Z6456 u28 28),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u65 Z1694 65),Z2586,(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R u7 Z707 7),(R Z6844 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1852,(R u62 (R u57 Z2966 57) 62),Z5252⟩,⟨⟨(R u20 Z980 20),(R Z7126 u74 74),(R u20 Z980 20),(R u20 Z980 20)⟩,Z2071,Z3422,(R (R Z5694 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z6184,(R u20 Z157 20),(R u20 Z157 20)⟩,Z1392,(R u126 Z2382 126),Z3868⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z6536 u28 28),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,Z1746,(R u115 Z2655 115),(R (R (R (R Z4899 u12 12) u53 53) u76 76) u117 117)⟩,⟨⟨(R u71 Z746 71),(R Z6885 u74 74),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1871,(R u126 (R u121 Z3157 121) 126),Z5444⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z7421,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u121 Z2128 121),Z3512,Z5761⟩⟩,⟨⟨⟨Z289,Z6260,Z289,Z289⟩,(R u62 Z1509 62),(R (R Z2450 u107 107) u127 127),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R Z620 u5 5),Z6664,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1764,(R u115 Z2695 115),Z4977⟩,⟨⟨Z811,Z6942,Z811,Z811⟩,Z1935,Z3317,(R (R Z5528 u53 53) u117 117)⟩,⟨⟨Z1118,(R Z7595 u28 28),Z1118,Z1118⟩,(R u43 Z2198 43),Z3620,Z5878⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6364 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u96 Z1649 96),Z2498,(R (R Z4811 u12 12) u76 76)⟩,⟨⟨Z654,(R Z6745 u74 74),Z654,Z654⟩,Z1828,(R (R u56 Z2904 56) u64 64),Z5019⟩,⟨⟨(R u20 Z877 20),(R Z7048 u74 74),(R u20 Z877 20),(R u20 Z877 20)⟩,Z1976,Z3372,Z5653⟩,⟨⟨(R (R Z1231 u84 84) u120 120),Z7723,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R Z2289 u107 107),Z3696,Z6004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6024,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z7743 u28 28),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R Z2294 u76 76),Z3722⟩,⟨⟨(R u7 Z337 7),Z6384,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u96 (R Z1655 u94 94) 96),(R u57 Z2515 57),(R (R Z4820 u12 12) u76 76)⟩,⟨⟨Z664,Z6793,Z664,Z664⟩,Z1834,(R u121 Z2954 121),(R (R Z5038 u53 53) u117 117)⟩,⟨⟨(R u90 Z910 90),(R Z7064 u74 74),(R u90 Z910 90),(R u90 Z910 90)⟩,(R u71 Z2018 71),Z3380,Z5664⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6108 u74 74),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1373,Z7823,Z1373,Z1373⟩,(R u62 Z2354 62),Z3833⟩,⟨⟨(R u71 Z370 71),Z6476,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1706,Z2602,(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),Z6858,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1857,(R u121 (R u115 Z3059 115) 121),Z5266⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R Z7163 u74 74),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,(R Z2081 u120 120),Z3441,Z5711⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6204,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,Z1447,(R u126 Z2391 126),Z3878⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z6564 u28 28),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,Z1753,(R (R u115 Z2664 115) u119 119),Z4931⟩,⟨⟨Z758,(R Z6890 u74 74),Z758,Z758⟩,(R (R (R Z1897 u5 5) u39 39) u53 53),(R u126 Z3195 126),(R (R Z5460 u53 53) u117 117)⟩,⟨⟨Z1080,Z7499,Z1080,Z1080⟩,Z2157,Z3528,Z5772⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6308,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u63 Z1572 63),Z2456,(R (R Z4770 u12 12) u76 76)⟩,⟨⟨Z632,Z6718,Z632,Z632⟩,(R (R Z1813 u67 67) u107 107),(R u62 (R u56 Z2786 56) 62),Z5000⟩,⟨⟨(R u1 Z830 1),Z6978,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1954,Z3325,(R (R Z5538 u53 53) u117 117)⟩,⟨⟨(R Z1128 u94 94),Z7627,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u43 Z2243 43),Z3645,Z5956⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6044,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u121 Z1280 121),(R Z7754 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2308,Z3739⟩,⟨⟨(R u7 Z341 7),(R Z6412 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u1 Z1663 1),(R u121 Z2542 121),(R (R Z4839 u12 12) u76 76)⟩,⟨⟨Z680,(R Z6808 u28 28),Z680,Z680⟩,Z1838,(R u121 Z2958 121),Z5211⟩,⟨⟨(R u115 Z958 115),(R Z7080 u74 74),(R u115 Z958 115),(R u115 Z958 115)⟩,(R u56 Z2044 56),Z3386,Z5670⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6128 u74 74),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1379,Z7838,Z1379,Z1379⟩,(R u62 Z2362 62),Z3859⟩,⟨⟨(R u1 Z398 1),Z6500,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1729,(R Z2610 u122 122),(R (R (R (R Z4879 u12 12) u53 53) u76 76) u117 117)⟩,⟨⟨(R u7 Z725 7),Z6865,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1861,(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R Z5288 u53 53) u117 117)⟩,⟨⟨(R (R (R Z1047 u5 5) u23 23) u53 53),(R Z7249 u28 28),(R (R (R Z1047 u5 5) u23 23) u53 53),(R (R (R Z1047 u5 5) u23 23) u53 53)⟩,(R u57 Z2089 57),Z3469,(R (R Z5728 u53 53) u117 117)⟩⟩,⟨⟨⟨Z247,Z6224,Z247,Z247⟩,Z1464,(R u43 Z2402 43),Z3882⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z6584,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,Z1757,(R u56 (R u20 Z2679 20) 56),Z4960⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z6894 u74 74),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,(R Z1919 u69 69),(R u126 Z3202 126),Z5486⟩,⟨⟨Z1099,Z7557,Z1099,Z1099⟩,(R Z2183 u122 122),Z3589,Z5817⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6324,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1582 96),(R Z2477 u64 64),(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R Z646 u69 69),(R Z6732 u74 74),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1821,(R u62 Z2792 62),Z5006⟩,⟨⟨(R u65 Z847 65),(R Z6999 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1963,Z3339,Z5560⟩,⟨⟨(R u71 Z1167 71),(R Z7692 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u43 Z2248 43),Z3663,Z5972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6060,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z7763 u28 28),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,(R Z2320 u61 61),Z3763⟩,⟨⟨(R u71 Z362 71),Z6432,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u1 Z1678 1),Z2566,(R (R (R (R Z4845 u12 12) u53 53) u76 76) u117 117)⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z6837,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,Z1849,(R u121 Z2962 121),Z5229⟩,⟨⟨(R u20 Z974 20),(R Z7105 u74 74),(R u20 Z974 20),(R u20 Z974 20)⟩,Z2058,Z3413,Z5685⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6172,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1388,(R u62 Z2368 62),Z3863⟩,⟨⟨(R u65 Z430 65),Z6516,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1741,(R u115 Z2647 115),(R (R Z4887 u12 12) u76 76)⟩,⟨⟨(R u71 Z740 71),Z6878,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1865,(R Z3120 u122 122),Z5423⟩,⟨⟨(R Z1070 u69 69),Z7303,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u121 Z2117 121),Z3500,Z5736⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6248,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1495 u94 94),(R u63 Z2417 63),(R (R Z4737 u12 12) u76 76)⟩,⟨⟨Z609,Z6636,Z609,Z609⟩,Z1761,(R u56 (R u20 Z2685 20) 56),Z4969⟩,⟨⟨(R u96 Z798 96),(R Z6898 u74 74),(R u96 Z798 96),(R u96 Z798 96)⟩,Z1924,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z5522⟩,⟨⟨Z1108,(R Z7589 u28 28),Z1108,Z1108⟩,(R (R Z2188 u74 74) u122 122),Z3596,(R (R Z5833 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6352,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u96 Z1638 96),Z2489,(R (R Z4801 u12 12) u76 76)⟩,⟨⟨(R Z651 u69 69),(R Z6742 u74 74),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1825,(R (R Z2821 u117 117) u120 120),Z5014⟩,⟨⟨(R u65 Z854 65),(R Z7039 u74 74),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1971,Z3353,(R (R Z5568 u53 53) u117 117)⟩,⟨⟨Z1182,Z7705,Z1182,Z1182⟩,Z2279,Z3670,Z5988⟩⟩⟩,⟨⟨⟨⟨Z35,Z6076,Z35,Z35⟩,⟨(R (R Z1363 u28 28) u59 59),Z7801,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,Z2344,Z3823⟩,⟨⟨(R u71 Z366 71),Z6460,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u65 Z1695 65),Z2589,(R (R Z4853 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z6846 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1853,(R u62 (R u57 Z2970 57) 62),(R (R Z5254 u53 53) u117 117)⟩,⟨⟨(R u20 Z982 20),(R (R Z7130 u28 28) u74 74),(R u20 Z982 20),(R u20 Z982 20)⟩,Z2074,Z3424,Z5696⟩⟩,⟨⟨⟨(R u20 Z160 20),Z6188,(R u20 Z160 20),(R u20 Z160 20)⟩,Z1393,(R u126 Z2384 126),Z3873⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z6544 u28 28),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,Z1749,(R u115 Z2659 115),Z4926⟩,⟨⟨(R u71 Z748 71),(R Z6886 u74 74),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1876,(R u62 Z3191 62),Z5446⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z7442,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R Z2131 u107 107),Z3519,Z5762⟩⟩,⟨⟨⟨Z290,Z6284,Z290,Z290⟩,(R u62 Z1510 62),(R Z2451 u127 127),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R Z621 u5 5),Z6680,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1765,(R u115 Z2700 115),Z4992⟩,⟨⟨(R u1 Z814 1),Z6944,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1937,Z3318,Z5530⟩,⟨⟨Z1121,Z7603,Z1121,Z1121⟩,(R u43 Z2207 43),Z3635,Z5886⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6368,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u96 Z1650 96),Z2501,(R (R Z4814 u12 12) u76 76)⟩,⟨⟨Z655,(R Z6746 u74 74),Z655,Z655⟩,Z1829,(R u57 Z2936 57),Z5030⟩,⟨⟨(R u90 Z895 90),(R Z7050 u74 74),(R u90 Z895 90),(R u90 Z895 90)⟩,(R u71 Z2007 71),Z3373,Z5655⟩,⟨⟨(R u57 Z1248 57),Z7727,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2290 u76 76) u107 107),Z3708,Z6008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6032 u74 74),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1274 121),(R Z7744 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2295,Z3733⟩,⟨⟨(R u7 Z338 7),Z6392,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u96 (R Z1656 u94 94) 96),(R u57 Z2516 57),(R (R (R (R Z4822 u12 12) u53 53) u76 76) u117 117)⟩,⟨⟨Z666,Z6795,Z666,Z666⟩,Z1835,(R u121 Z2955 121),Z5040⟩,⟨⟨(R Z913 u84 84),(R Z7065 u74 74),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u71 Z2021 71),Z3382,Z5665⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6112 u74 74),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1375,Z7825,Z1375,Z1375⟩,(R u62 Z2356 62),Z3835⟩,⟨⟨Z387,Z6484,Z387,Z387⟩,Z1712,Z2605,(R (R (R (R Z4864 u12 12) u53 53) u76 76) u117 117)⟩,⟨⟨(R u7 Z720 7),Z6859,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1858,Z3071,Z5269⟩,⟨⟨Z1023,(R Z7165 u74 74),Z1023,Z1023⟩,(R Z2082 u120 120),Z3443,(R (R Z5713 u53 53) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z6208,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,Z1450,(R u126 Z2393 126),Z3879⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z6572,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,Z1754,(R (R u115 Z2665 115) u119 119),(R (R Z4933 u53 53) u117 117)⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z6891 u28 28) u74 74),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,Z1898,(R u126 Z3197 126),(R (R Z5469 u53 53) u117 117)⟩,⟨⟨Z1082,Z7508,Z1082,Z1082⟩,Z2159,Z3572,(R (R Z5775 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z6312 u28 28),(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z1574 u23 23) u32 32),Z2461,(R (R Z4772 u12 12) u76 76)⟩,⟨⟨Z635,Z6720,Z635,Z635⟩,Z1818,(R u62 (R u56 Z2787 56) 62),Z5002⟩,⟨⟨(R u65 Z840 65),Z6988,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1956,Z3326,Z5543⟩,⟨⟨(R u71 Z1158 71),Z7628,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u43 Z2244 43),Z3649,(R Z5960 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6048,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z1316 90),(R Z7759 u28 28),(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2310,Z3756⟩,⟨⟨(R u7 Z342 7),Z6416,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u1 Z1666 1),(R u121 (R u115 Z2547 115) 121),(R (R Z4841 u12 12) u76 76)⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z6814,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,Z1845,(R u121 Z2959 121),Z5224⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z7088 u74 74),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u56 Z2047 56),Z3388,Z5680⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6136 u74 74),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1384,Z7844,Z1384,Z1384⟩,(R u62 Z2364 62),Z3860⟩,⟨⟨(R u65 Z424 65),Z6504,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1734,(R Z2611 u122 122),(R (R Z4881 u12 12) u76 76)⟩,⟨⟨(R u71 Z733 71),Z6867,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1862,Z3105,(R (R Z5294 u53 53) u117 117)⟩,⟨⟨(R (R (R Z1049 u5 5) u23 23) u53 53),(R Z7252 u28 28),(R (R (R Z1049 u5 5) u23 23) u53 53),(R (R (R Z1049 u5 5) u23 23) u53 53)⟩,(R u57 (R u43 Z2095 43) 57),Z3470,Z5730⟩⟩,⟨⟨⟨Z267,Z6236,Z267,Z267⟩,(R Z1470 u61 61),(R u63 Z2404 63),Z3883⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z6588,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,Z1758,(R u20 Z2681 20),(R (R Z4962 u53 53) u117 117)⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z6895 u74 74),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,(R (R Z1920 u69 69) u117 117),(R u126 Z3207 126),Z5488⟩,⟨⟨Z1102,Z7562,Z1102,Z1102⟩,(R (R Z2185 u74 74) u122 122),Z3591,(R (R Z5819 u53 53) u117 117)⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23) u39 39),Z6328,(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23) u39 39),(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23) u39 39)⟩,(R u96 Z1584 96),(R Z2480 u64 64),(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R Z647 u69 69),(R Z6735 u74 74),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1822,(R u126 Z2815 126),(R (R Z5008 u53 53) u117 117)⟩,⟨⟨(R u65 Z849 65),Z7032,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1966,Z3341,(R (R Z5562 u53 53) u117 117)⟩,⟨⟨(R u71 Z1169 71),(R Z7693 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u43 Z2250 43),Z3665,Z5976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6064 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z7764 u28 28),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,Z2334,Z3776⟩,⟨⟨(R u71 Z363 71),Z6440,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1689 65),Z2581,(R (R Z4847 u12 12) u76 76)⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z6840 u28 28),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,Z1850,(R u121 Z2963 121),(R (R Z5231 u53 53) u117 117)⟩,⟨⟨(R u20 Z976 20),(R Z7121 u74 74),(R u20 Z976 20),(R u20 Z976 20)⟩,Z2067,Z3415,(R (R Z5689 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6176,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1390,(R u126 Z2377 126),Z3864⟩,⟨⟨(R u65 Z431 65),Z6520,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1743,(R u115 Z2648 115),(R (R (R (R Z4890 u12 12) u53 53) u76 76) u117 117)⟩,⟨⟨(R u71 Z742 71),Z6879,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1867,(R Z3123 u122 122),Z5425⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z7357 u28 28),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u121 Z2119 121),Z3501,(R (R Z5739 u53 53) u117 117)⟩⟩,⟨⟨⟨Z287,Z6252,Z287,Z287⟩,(R Z1496 u94 94),(R (R Z2448 u107 107) u127 127),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z615,Z6644,Z615,Z615⟩,Z1762,(R u20 Z2686 20),Z4973⟩,⟨⟨(R u96 Z800 96),(R Z6899 u74 74),(R u96 Z800 96),(R u96 Z800 96)⟩,Z1928,(R u126 (R u96 Z3303 96) 126),Z5524⟩,⟨⟨Z1114,(R Z7592 u28 28),Z1114,Z1114⟩,(R u43 Z2194 43),Z3610,(R (R Z5839 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6356,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u96 Z1639 96),Z2491,(R (R Z4802 u12 12) u76 76)⟩,⟨⟨Z652,(R Z6743 u74 74),Z652,Z652⟩,Z1826,(R u56 (R u55 Z2884 55) 56),Z5015⟩,⟨⟨(R u65 Z856 65),(R Z7042 u74 74),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1974,Z3355,(R (R Z5573 u53 53) u117 117)⟩,⟨⟨(R u56 (R u20 Z1195 20) 56),Z7708,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,Z2280,Z3689,(R Z5992 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6084,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1364 u28 28) u59 59),Z7808,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,Z2346,Z3827⟩,⟨⟨(R u71 Z367 71),Z6464,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u65 Z1698 65),Z2590,(R (R (R (R Z4855 u12 12) u53 53) u76 76) u117 117)⟩,⟨⟨(R u7 Z713 7),Z6852,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1854,(R u62 (R u57 Z2971 57) 62),Z5260⟩,⟨⟨(R u20 Z983 20),(R (R Z7132 u28 28) u74 74),(R u20 Z983 20),(R u20 Z983 20)⟩,(R Z2077 u120 120),Z3425,(R (R Z5703 u53 53) u117 117)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z6192,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,(R u96 (R u90 Z1421 90) 96),(R u126 Z2386 126),Z3874⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z6548 u28 28),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,Z1750,(R (R u115 Z2660 115) u119 119),Z4927⟩,⟨⟨(R u71 Z749 71),(R Z6887 u74 74),(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1893 u5 5) u39 39),(R u62 Z3192 62),Z5448⟩,⟨⟨Z1076,(R Z7448 u28 28),Z1076,Z1076⟩,Z2136,Z3521,(R (R Z5764 u53 53) u117 117)⟩⟩,⟨⟨⟨Z291,Z6296,Z291,Z291⟩,(R u62 Z1520 62),(R (R Z2452 u107 107) u127 127),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R Z623 u5 5),Z6693,(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R (R Z1788 u3 3) u39 39) u51 51),(R (R Z2718 u84 84) u120 120),Z4994⟩,⟨⟨(R u1 Z817 1),Z6955,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1942,Z3319,Z5534⟩,⟨⟨(R Z1124 u94 94),Z7608,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R u43 Z2210 43) u59 59),Z3641,Z5898⟩⟩,⟨⟨⟨Z334,Z6372,Z334,Z334⟩,(R u96 Z1651 96),Z2503,(R (R Z4815 u12 12) u76 76)⟩,⟨⟨Z656,Z6780,Z656,Z656⟩,Z1830,(R u57 Z2945 57),(R (R Z5032 u53 53) u117 117)⟩,⟨⟨(R u90 Z899 90),(R Z7051 u74 74),(R u90 Z899 90),(R u90 Z899 90)⟩,(R u71 Z2010 71),Z3375,Z5656⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),Z7728,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R (R Z2291 u76 76) u107 107),Z3712,Z6012⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18195 ok18195)
